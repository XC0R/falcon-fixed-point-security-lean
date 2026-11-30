/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.OutOfRange
public import FalconPrecision.Q64.TargetG
public import FalconPrecision.Exec.RefVec

/-! # The call count of a signing attempt and full histories in the box

`ffsX_count`, `signX_count`: with no range checks, `ffsX` on a tree of depth `L` makes `2^(L+1)`
sampler calls and returns `some`, in every lawful monad (sampler `countS`: answers from a stream
at the current count). `isSome_of_follows_run`: a computation following `nx` that runs under the
stream handler `implW` from count `s₀` to `s₁` has a call after every stream prefix of length in
`[s₀, s₁)`. `next_isSome_of_lt`: for every `E` meeting `CallEmbedSpec` and every in-range hash,
`E.next` is `some` after every history of length below `2048` (`exec` at `implW`, `trace`).
`inBox_snoc`: an answer within `y` of the next centre keeps a history in the box.
`inBox_extend`: every history in the box of length at most `2048` extends to a full history of
the attempt in the box (answers rounded from the next centre).

At every size `2^(L+1)` (`2^(L+2)` calls per attempt): `next_isSome_of_ltG`, `inBox_snocG`,
`inBox_extendG`; the statements named above are their Falcon-1024 instances. -/

@[expose] public section

open OracleSpec OracleComp FalconPrecision.Exec FalconPrecision.Errors.FFTRec

universe u v

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- A sampler answering call `s` by `w s` and counting the calls. -/
def countS {m : Type → Type v} [Monad m] (w : ℕ → ℤ) (_σ _t : Fx 64) : StateT ℕ m ℤ :=
  fun s => pure (w s, s + 1)

theorem countS_run {m : Type → Type v} [Monad m] (w : ℕ → ℤ) (σ t : Fx 64) (s : ℕ) :
    (countS (m := m) w σ t).run s = pure (w s, s + 1) := rfl

/-- **`ffsX`'s call count**: with no range checks, `2^(L+1)` calls and a `some` result. -/
theorem ffsX_count (C : Choices) (hr : C.rchk = none) {m : Type → Type v} [Monad m]
    [LawfulMonad m] (w : ℕ → ℤ) {L : ℕ} (T : CTree 64 L) :
    ∀ (t0 t1 : Out L → Cx 64) (s : ℕ), ∃ X : SampX L,
      (ffsX C (countS (m := m) w) T t0 t1).run s = pure (some X, s + 2 ^ (L + 1)) := by
  induction T with
  | leaf σ =>
    intro t0 t1 s
    refine ⟨⟨fun _ => w s, fun _ => w (s + 1), fun _ => Cx.ofInt (w s),
      fun _ => Cx.ofInt (w (s + 1))⟩, ?_⟩
    simp only [ffsX, StateT.run_bind, countS_run, pure_bind, StateT.run_pure]
    rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro t0 t1 s
    obtain ⟨X1, h1⟩ := ih1 (splitW C L t1).1 (splitW C L t1).2 s
    obtain ⟨X0, h0⟩ := ih0 (splitW C L (updW C t0 t1 (mergeW C L X1.c0 X1.c1) ℓ)).1
      (splitW C L (updW C t0 t1 (mergeW C L X1.c0 X1.c1) ℓ)).2 (s + 2 ^ (L + 1))
    simp only [ffsX, hr, chkX, Bool.and_self, ↓reduceIte]
    rw [StateT.run_bind, h1, pure_bind]
    dsimp only
    rw [StateT.run_bind, h0, pure_bind]
    dsimp only
    rw [StateT.run_pure, Nat.add_assoc, ← two_mul, ← pow_succ']
    exact ⟨_, rfl⟩

/-- **`signX`'s call count**: for an in-range hash and no range checks, `2^(logn+1)` calls. -/
theorem signX_count (C : Choices) (hr : C.rchk = none) {m : Type → Type v} [Monad m]
    [LawfulMonad m] (w : ℕ → ℤ) {logn : ℕ} (T : CTree 64 logn) (k : RawKey logn)
    (c : ZPoly logn) (hc : ∀ i, |c i| < 12289) (s : ℕ) :
    ∃ X, (signX C (countS (m := m) w) T k c).run s = pure (X, s + 2 ^ (logn + 1)) := by
  obtain ⟨X, hX⟩ := ffsX_count C hr (m := m) w T (targetX C k.f k.F c).1
    (targetX C k.f k.F c).2 s
  exact ⟨_, by rw [signX_eq_mapP C _ T k c hc, StateT.run_map, hX, map_pure]⟩

/-- The stream handler: SamplerZ calls answered by `countS w`, auxiliary queries by `failure`. -/
def implW (w : ℕ → ℤ) :
    QueryImpl (FalconGame.spec aux Falcon.CallP) (StateT ℕ (OptionT ULift.{u, 0}))
  | .inl _ => failure
  | .inr _ => fun s => pure (w s, s + 1)

/-- **Calls along a stream run**: a computation following `nx` from the stream prefix of length
`s₀`, whose run under `implW w` from count `s₀` ends at count `s₁`, has a call after every stream
prefix of length in `[s₀, s₁)`. -/
theorem isSome_of_follows_run {nx : List ℤ → Option Falcon.CallP} (w : ℕ → ℤ) {α : Type}
    {oa : OracleComp (FalconGame.spec aux Falcon.CallP) α} {h : List ℤ} (hf : Follows nx oa h) :
    ∀ (s₀ : ℕ), h = (List.range s₀).map w → ∀ (x : α) (s₁ : ℕ),
      (simulateQ (implW.{u} w) oa).run s₀ = pure (x, s₁) →
      ∀ j, s₀ ≤ j → j < s₁ → (nx ((List.range j).map w)).isSome = true := by
  induction hf with
  | pure y h _ =>
    intro s₀ _ x s₁ hrun j hj hj1
    rw [simulateQ_pure, StateT.run_pure] at hrun
    have := congrArg (fun z : OptionT ULift.{u, 0} (α × ℕ) => z.run.down) hrun
    have := (Prod.mk.inj (Option.some.inj this)).2
    omega
  | query_bind q k h hn _ ih =>
    intro s₀ hh x s₁ hrun j hj hj1
    have hstep : (simulateQ (implW.{u} w) ((liftM (OracleSpec.query
        (spec := FalconGame.spec aux Falcon.CallP) (.inr q)) : OracleComp _ ℤ) >>= k)).run s₀ =
        (simulateQ (implW.{u} w) (k (w s₀))).run (s₀ + 1) := by
      erw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [hstep] at hrun
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [← hh, hn]; rfl
    · exact ih (w s₀) (s₀ + 1) (by rw [List.range_succ, List.map_append, hh]; rfl) x s₁ hrun j
        hj hj1

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- **Every short history is followed by a call** at size `2^(L+1)`: for every `E` meeting
`CallEmbedSpecG` and every in-range hash, `E.next` is `some` after every history of length below
`2^(L+2)`. -/
theorem next_isSome_of_ltG {Nc : ℕ} {E : CallEmbedG L S SP check64}
    (hE : CallEmbedSpecG.{u} Nc check64 E) (C : Choices) (hA : AdmN (L + 1) C)
    (hR : C.rchk = none) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (c : ZPoly (L + 1)) (hc : ∀ i, |c i| < 12289) (h : List ℤ) (hl : h.length < 2 ^ (L + 2)) :
    (E.next C δq k c h).isSome = true := by
  have hx := hE.exec []ₒ (m := StateT ℕ (OptionT ULift.{u, 0})) C hA hR δq
    (implW (fun j => h.getD j 0)) (countS fun j => h.getD j 0) (fun _ _ _ _ _ => rfl) k c
  obtain ⟨X, hX⟩ := signX_count C hR (m := OptionT ULift.{u, 0}) (fun j => h.getD j 0)
    (storeC C.x C.xn k.raw S.σq) k.raw c hc 0
  rw [← hx] at hX
  have hw : (List.range h.length).map (fun j => h.getD j 0) = h :=
    List.ext_getElem (by simp) fun j h1 h2 => by simp [List.getElem?_eq_getElem h2]
  have := isSome_of_follows_run (fun j => h.getD j 0) (hE.trace []ₒ C δq k c) 0 rfl X _ hX
    h.length (Nat.zero_le _) (by rw [Nat.zero_add]; exact hl)
  rwa [hw] at this

/-- **The box step** at size `2^(L+1)`: an answer within `y` of the next centre keeps a history in
the box. -/
theorem inBox_snocG {E : CallEmbedG L S SP check64} {C : Choices} {δq : ℕ → ℚ}
    {k : Key64G L S SP C.x C.xn δq check64} {c : ZPoly (L + 1)} {y : ℝ} {h : List ℤ}
    (hh : InBoxG E C δq k c y h) {z : ℤ}
    (hz : |(z : ℝ) - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0| < y) :
    InBoxG E C δq k c y (h ++ [z]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · have ht : tbarAtG E C δq k c (h ++ [z]) j = tbarAtG E C δq k c h j := by
      rw [tbarAtG, tbarAtG, List.take_append_of_le_length hj.le]
    rw [ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
    exact hh j hj
  · rw [tbarAtG, List.take_left' rfl, List.getD_eq_getElem?_getD,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    exact hz

/-- **Full extension in the box** at size `2^(L+1)`: for every `E` meeting `CallEmbedSpecG` and
every in-range hash, a history in the box of length at most `2^(L+2)` extends to a full history of
the attempt in the box. -/
theorem inBox_extendG {Nc : ℕ} {E : CallEmbedG L S SP check64}
    (hE : CallEmbedSpecG.{u} Nc check64 E) (C : Choices) (hA : AdmN (L + 1) C)
    (hR : C.rchk = none) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (c : ZPoly (L + 1)) (hc : ∀ i, |c i| < 12289) {y : ℝ} (hy : 1 / 2 < y) (h : List ℤ)
    (hh : InBoxG E C δq k c y h) (hl : h.length ≤ 2 ^ (L + 2)) :
    ∃ h' : List ℤ, h'.length = 2 ^ (L + 2) ∧ h'.take h.length = h ∧ RunHistG E C δq k c h' ∧
      InBoxG E C δq k c y h' := by
  have step : ∀ (a : ℕ) (g : List ℤ), InBoxG E C δq k c y g → ∃ g' : List ℤ,
      g'.length = g.length + a ∧ g'.take g.length = g ∧ InBoxG E C δq k c y g' := by
    intro a
    induction a with
    | zero => exact fun g hg => ⟨g, rfl, List.take_length, hg⟩
    | succ a ih =>
      intro g hg
      let t := ((E.next C δq k c g).map Falcon.CallP.tbar).getD 0
      have hg1 : InBoxG E C δq k c y (g ++ [round t]) := inBox_snocG hg (by
        rw [abs_sub_comm]; exact (abs_sub_round t).trans_lt hy)
      obtain ⟨g', h1, h2, h3⟩ := ih _ hg1
      refine ⟨g', by rw [h1, List.length_append, List.length_singleton]; omega, ?_, h3⟩
      have hle : g.length ≤ (g ++ [round t]).length := by simp
      calc g'.take g.length = (g'.take (g ++ [round t]).length).take g.length := by
            rw [List.take_take, min_eq_left hle]
        _ = g := by rw [h2, List.take_left' rfl]
  obtain ⟨h', h1, h2, h3⟩ := step (2 ^ (L + 2) - h.length) h hh
  refine ⟨h', by omega, h2, fun j hj => next_isSome_of_ltG hE C hA hR δq k c hc _ ?_, h3⟩
  rw [List.length_take]
  omega

end Size

variable {check64 : Check64}

/-- **Every short history is followed by a call**: for every `E` meeting `CallEmbedSpec` and every
in-range hash, `E.next` is `some` after every history of length below `2048`. -/
theorem next_isSome_of_lt {E : CallEmbed64 check64} (hE : CallEmbedSpec.{u} check64 E)
    (C : Choices) (hA : AdmN 10 C) (hR : C.rchk = none) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (hc : ∀ i, |c i| < 12289) (h : List ℤ)
    (hl : h.length < 2048) : (E.next C δq k c h).isSome = true :=
  next_isSome_of_ltG ((callEmbedSpec_eq E).mp hE) C hA hR δq k c hc h hl

/-- **The box step**: an answer within `y` of the next centre keeps a history in the box. -/
theorem inBox_snoc {E : CallEmbed64 check64} {C : Choices} {δq : ℕ → ℚ}
    {k : Key64 C.x C.xn δq check64} {c : ZPoly 10} {y : ℝ} {h : List ℤ}
    (hh : InBox E C δq k c y h) {z : ℤ}
    (hz : |(z : ℝ) - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0| < y) :
    InBox E C δq k c y (h ++ [z]) :=
  inBox_snocG (E := E.toG) hh hz

/-- **Full extension in the box**: for every `E` meeting `CallEmbedSpec` and every in-range hash,
a history in the box of length at most `2048` extends to a full history of the attempt in the
box. -/
theorem inBox_extend {E : CallEmbed64 check64} (hE : CallEmbedSpec.{u} check64 E)
    (C : Choices) (hA : AdmN 10 C) (hR : C.rchk = none) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (hc : ∀ i, |c i| < 12289) {y : ℝ}
    (hy : 1 / 2 < y) (h : List ℤ) (hh : InBox E C δq k c y h) (hl : h.length ≤ 2048) :
    ∃ h' : List ℤ, h'.length = 2048 ∧ h'.take h.length = h ∧ RunHist E C δq k c h' ∧
      InBox E C δq k c y h' := by
  obtain ⟨h', h1, h2, h3, h4⟩ :=
    inBox_extendG ((callEmbedSpec_eq E).mp hE) C hA hR δq k c hc hy h hh hl
  exact ⟨h', h1, h2, h3, h4⟩

end FalconPrecision.Q64
