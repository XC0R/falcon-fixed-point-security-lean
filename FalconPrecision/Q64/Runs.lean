/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Embed
public import FalconPrecision.Exec.RefVec

/-! # The calls of a signing attempt by call index

Tapes: `untape L` inverts `tapeOf L` (`untape_tapeOf`, `tapeOf_untape`), `padTape` completes a
history to a tape (`tapeOf_padTape`). Leaves and leaf inputs by call index: `CTree.leafσ`,
`LTree.leafσ` (calls of `T1` before those of `T0`, two per leaf), `RunT.leafIns` (the inputs `t0`,
`t1` of every leaf of a run in call order), the node step `VOps.leafIns_run_lt`/`_ge`.

Calls with answers: `ExactCalls n oa f` (exactly `n` calls on every path, result `f` of the
answers), `ExactCalls.bind`, `nextOf_map`, `nextOf_bind_of_count`. `ffsE_ret`: with no range
checks, `ffsE` makes `2^(L+1)` calls and returns the outputs of the conditioned runs.

`ffsE_next`, `next_embedE`, `embedE_call`: the call after the first `i` answers of a tape `(z0, z1)`
has the stored and true leaves of call `i`, the exact centre `Re tᵢ` (leaf input `i` of `opsE.run`
on the true tree at the exact target) and the executable centre `Re t̄ᵢ` (leaf input `i` of
`(opsX C).run` on the stored tree at `targetX`). `VOps.leafIns_causal`: leaf input `i` of a
conditioned run depends only on the first `i` answers, over every arithmetic. `σs`, `σt`, `σs_eq`,
`σt_eq`: the leaves of a call as functions of its index; `σs_range`: the stored leaves in
`[1.298280334, 1.8205]`. `CB.leafD`: `|σ̃/σ − 1| ≤ r/(σ̃ − r)` for a leaf ball of centre `σ̃`,
radius `r` holding `σ`.

At every size `2^(L+1)`: `next_embedEG`, `embedE_callG`; the statements named above are their
Falcon-1024 instances. -/

@[expose] public section

open OracleSpec OracleComp FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp
  FalconPrecision.Errors.FFTRec FalconPrecision.Errors.Fixed FalconPrecision.Exec

namespace FalconPrecision.Exec

/-! ## Tapes -/

theorem evensZ_ilv {L : ℕ} (a b : Fin (2 ^ L) → ℤ) : evensZ (ilv a b) = a := by
  funext i
  simp only [evensZ, ilv]
  split_ifs with h
  · exact congrArg a (Fin.ext (by dsimp only; omega))
  · exfalso; omega

theorem oddsZ_ilv {L : ℕ} (a b : Fin (2 ^ L) → ℤ) : oddsZ (ilv a b) = b := by
  funext i
  simp only [oddsZ, ilv]
  split_ifs with h
  · exfalso; omega
  · exact congrArg b (Fin.ext (by dsimp only; omega))

/-- The answers `(z0, z1)` of a tape (the inverse of `tapeOf L` on lists of length `2^(L+1)`). -/
def untape : (L : ℕ) → List ℤ → (Fin (2 ^ L) → ℤ) × (Fin (2 ^ L) → ℤ)
  | 0, w => (fun _ => w.getD 0 0, fun _ => w.getD 1 0)
  | L + 1, w =>
    (ilv (untape L (w.drop (2 ^ (L + 1)))).1 (untape L (w.drop (2 ^ (L + 1)))).2,
      ilv (untape L (w.take (2 ^ (L + 1)))).1 (untape L (w.take (2 ^ (L + 1)))).2)

theorem untape_tapeOf : ∀ (L : ℕ) (z0 z1 : Fin (2 ^ L) → ℤ), untape L (tapeOf L z0 z1) = (z0, z1)
  | 0, z0, z1 => by
    have e : ∀ z : Fin (2 ^ 0) → ℤ, (fun _ => z ⟨0, by norm_num⟩) = z := fun z =>
      funext fun i => congrArg z (Fin.ext (by have h : i.1 < 1 := i.2; change 0 = i.1; omega))
    exact Prod.ext (e z0) (e z1)
  | L + 1, z0, z1 => by
    have hA := tapeOf_length L (evensZ z1) (oddsZ z1)
    simp only [untape, tapeOf]
    rw [List.take_left' hA, List.drop_left' hA, untape_tapeOf L, untape_tapeOf L,
      ilv_evensZ_oddsZ, ilv_evensZ_oddsZ]

theorem tapeOf_untape : ∀ (L : ℕ) (w : List ℤ), w.length = 2 ^ (L + 1) →
    tapeOf L (untape L w).1 (untape L w).2 = w
  | 0, w, h => by
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rfl
    · exact absurd h (by simp)
  | L + 1, w, h => by
    have h1 : (w.take (2 ^ (L + 1))).length = 2 ^ (L + 1) := by
      rw [List.length_take, h, pow_succ 2 (L + 1)]; omega
    have h0 : (w.drop (2 ^ (L + 1))).length = 2 ^ (L + 1) := by
      rw [List.length_drop, h, pow_succ 2 (L + 1)]; omega
    simp only [untape, tapeOf, evensZ_ilv, oddsZ_ilv]
    rw [tapeOf_untape L _ h1, tapeOf_untape L _ h0, List.take_append_drop]

/-- A history completed by zeros to a tape, as answers `(z0, z1)`. -/
def padTape (L : ℕ) (h : List ℤ) : (Fin (2 ^ L) → ℤ) × (Fin (2 ^ L) → ℤ) :=
  untape L (h ++ List.replicate (2 ^ (L + 1) - h.length) 0)

theorem tapeOf_padTape (L : ℕ) {h : List ℤ} (hh : h.length ≤ 2 ^ (L + 1)) :
    (tapeOf L (padTape L h).1 (padTape L h).2).take h.length = h := by
  rw [padTape, tapeOf_untape L _ (by rw [List.length_append, List.length_replicate]; omega),
    List.take_left' rfl]

/-! ## Leaves and leaf inputs by call index -/

/-- The leaf of call `i` (call order of `tapeOf`: `T1`'s calls before `T0`'s, two per leaf). -/
def CTree.leafσ {f : ℕ} : {L : ℕ} → CTree f L → ℕ → Fx f
  | _, .leaf σ, _ => σ
  | _, @CTree.node _ L _ T0 T1, i =>
    if i < 2 ^ (L + 1) then T1.leafσ i else T0.leafσ (i - 2 ^ (L + 1))

/-- The leaf of call `i` (call order of `tapeOf`: `T1`'s calls before `T0`'s, two per leaf). -/
def _root_.FalconPrecision.Errors.HopB.LTree.leafσ : {L : ℕ} → LTree L → ℕ → ℝ
  | _, .leaf σ, _ => σ
  | _, @LTree.node L _ T0 T1, i =>
    if i < 2 ^ (L + 1) then T1.leafσ i else T0.leafσ (i - 2 ^ (L + 1))

theorem CTree.leafσ_ok {f : ℕ} {σlo : ℚ} {Λq : ℕ → ℚ} : ∀ {L : ℕ} (T : CTree f L),
    T.Ok σlo Λq → ∀ i, σlo ≤ (T.leafσ i).toRat ∧ (T.leafσ i).toRat ≤ 18205 / 10000
  | _, .leaf _, h, _ => h
  | _, @CTree.node _ L _ T0 T1, h, i => by
    rw [CTree.leafσ]
    split_ifs
    · exact leafσ_ok T1 h.2.2 i
    · exact leafσ_ok T0 h.2.1 _

/-- The leaf inputs of a run in call order (`t0`, `t1` at each leaf; `T1`'s before `T0`'s). -/
def RunT.leafIns {V : Type} : {L : ℕ} → RunT V L → List V
  | _, .leaf _ t0 t1 _ _ => [t0, t1]
  | _, .node _ _ _ r1 _ _ r0 _ => r1.leafIns ++ r0.leafIns

theorem RunT.leafIns_length {V : Type} : ∀ {L : ℕ} (r : RunT V L),
    r.leafIns.length = 2 ^ (L + 1)
  | _, .leaf _ _ _ _ _ => rfl
  | _, @RunT.node _ L _ _ _ r1 _ _ r0 _ => by
    rw [RunT.leafIns, List.length_append, leafIns_length r1, leafIns_length r0,
      pow_succ 2 (L + 1)]
    ring

namespace VOps

variable {V : Type} [Inhabited V] (O : VOps V)

/-- Leaf input `i < 2^(L+1)` of a run at a node is leaf input `i` of its `T1` run. -/
theorem leafIns_run_lt {L : ℕ} {ℓ : Out (L + 1) → V} {T0 T1 : GTree V L}
    {t0 t1 : Out (L + 1) → V} {z0 z1 : Fin (2 ^ (L + 1)) → ℤ} {i : ℕ} {d : V}
    (hi : i < 2 ^ (L + 1)) :
    (O.run (.node ℓ T0 T1) t0 t1 z0 z1).leafIns.getD i d =
      (O.run T1 (O.split L t1).1 (O.split L t1).2 (evensZ z1) (oddsZ z1)).leafIns.getD i d := by
  have hl : i <
      (O.run T1 (O.split L t1).1 (O.split L t1).2 (evensZ z1) (oddsZ z1)).leafIns.length := by
    rw [RunT.leafIns_length]; exact hi
  simp only [run, RunT.leafIns, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hl]

/-- Leaf input `i ≥ 2^(L+1)` of a run at a node is leaf input `i − 2^(L+1)` of its `T0` run. -/
theorem leafIns_run_ge {L : ℕ} {ℓ : Out (L + 1) → V} {T0 T1 : GTree V L}
    {t0 t1 : Out (L + 1) → V} {z0 z1 : Fin (2 ^ (L + 1)) → ℤ} {i : ℕ} {d : V}
    (hi : 2 ^ (L + 1) ≤ i) :
    (O.run (.node ℓ T0 T1) t0 t1 z0 z1).leafIns.getD i d =
      (O.run T0 (O.split L (O.upd t0 t1 (O.merge L
          ((O.run T1 (O.split L t1).1 (O.split L t1).2 (evensZ z1) (oddsZ z1)).outs O).1
          ((O.run T1 (O.split L t1).1 (O.split L t1).2 (evensZ z1) (oddsZ z1)).outs O).2) ℓ)).1
        (O.split L (O.upd t0 t1 (O.merge L
          ((O.run T1 (O.split L t1).1 (O.split L t1).2 (evensZ z1) (oddsZ z1)).outs O).1
          ((O.run T1 (O.split L t1).1 (O.split L t1).2 (evensZ z1) (oddsZ z1)).outs O).2) ℓ)).2
        (evensZ z0) (oddsZ z0)).leafIns.getD (i - 2 ^ (L + 1)) d := by
  have hl : (O.run T1 (O.split L t1).1 (O.split L t1).2 (evensZ z1) (oddsZ z1)).leafIns.length ≤
      i := by rw [RunT.leafIns_length]; exact hi
  simp only [run, RunT.leafIns, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hl, RunT.leafIns_length]

/-- **Causality**: leaf input `i` of a conditioned run depends only on the first `i` answers. -/
theorem leafIns_causal {V : Type} [Inhabited V] (O : VOps V) {L : ℕ} (T : GTree V L) :
    ∀ (t0 t1 : Out L → V) (z0 z1 z0' z1' : Fin (2 ^ L) → ℤ) (i : ℕ) (d : V),
      (tapeOf L z0 z1).take i = (tapeOf L z0' z1').take i →
      (O.run T t0 t1 z0 z1).leafIns.getD i d = (O.run T t0 t1 z0' z1').leafIns.getD i d := by
  induction T with
  | leaf σ => intro _ _ _ _ _ _ _ _ _; rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro t0 t1 z0 z1 z0' z1' i d hz
    have hA := tapeOf_length L (evensZ z1) (oddsZ z1)
    have hA' := tapeOf_length L (evensZ z1') (oddsZ z1')
    change (tapeOf L (evensZ z1) (oddsZ z1) ++ tapeOf L (evensZ z0) (oddsZ z0)).take i =
      (tapeOf L (evensZ z1') (oddsZ z1') ++ tapeOf L (evensZ z0') (oddsZ z0')).take i at hz
    by_cases hi : i < 2 ^ (L + 1)
    · have hl : i ≤ (tapeOf L (evensZ z1) (oddsZ z1)).length := by rw [hA]; omega
      have hl' : i ≤ (tapeOf L (evensZ z1') (oddsZ z1')).length := by rw [hA']; omega
      rw [VOps.leafIns_run_lt O hi, VOps.leafIns_run_lt O hi]
      refine ih1 _ _ _ _ _ _ i d ?_
      rwa [List.take_append_of_le_length hl, List.take_append_of_le_length hl'] at hz
    · have hge : 2 ^ (L + 1) ≤ i := by omega
      have h1 := congrArg (List.take (2 ^ (L + 1))) hz
      rw [List.take_take, List.take_take, min_eq_left hge, List.take_left' hA,
        List.take_left' hA'] at h1
      have h0 := congrArg (List.drop (2 ^ (L + 1))) hz
      rw [List.drop_take, List.drop_take, List.drop_left' hA, List.drop_left' hA'] at h0
      have he := congrArg (untape L) h1
      rw [untape_tapeOf, untape_tapeOf, Prod.mk.injEq] at he
      rw [VOps.leafIns_run_ge O hge, VOps.leafIns_run_ge O hge, he.1, he.2]
      exact ih0 _ _ _ _ _ _ _ d h0

end VOps

/-! ## The exact and executable operations as `Errors.FFSamp` and `Exec.Sign` -/

theorem opsE_split {L : ℕ} (t : Out (L + 1) → ℂ) : opsE.split L t = splitE t := by
  simp only [VOps.split, memo_eq]; rfl

theorem opsE_merge {L : ℕ} (a b : Out L → ℂ) :
    opsE.merge L a b = mergeL a fun o => zeta L o * b o := by
  simp only [VOps.merge]; exact memo_eq (L + 1) _

theorem opsE_upd {L : ℕ} (t0 t1 z ℓ : Out L → ℂ) :
    opsE.upd t0 t1 z ℓ = Errors.FFSamp.upd t0 t1 z ℓ := by
  simp only [VOps.upd, memo_eq]; rfl

theorem opsX_split (C : Choices) {L : ℕ} (t : Out (L + 1) → Cx 64) :
    (opsX C).split L t = splitW C L t := rfl

theorem opsX_merge (C : Choices) {L : ℕ} (c0 c1 : Out L → Cx 64) :
    (opsX C).merge L c0 c1 = mergeW C L c0 c1 := rfl

theorem opsX_upd (C : Choices) {L : ℕ} (t0 t1 z ℓ : Out L → Cx 64) :
    (opsX C).upd t0 t1 z ℓ = updW C t0 t1 z ℓ := rfl

/-! ## Leaf balls -/

/-- A leaf ball of centre `σ̃ = b.c.re` and radius `r < σ̃` holding `σ`:
`|σ̃/σ − 1| ≤ r/(σ̃ − r)`. -/
theorem CB.leafD {f : ℕ} {b : CB f} {σ : ℝ} {r : ℚ} (h : b.Holds (σ : ℂ)) (hr : b.r = some r)
    (hlt : (r : ℝ) < b.c.re.toReal) : |b.c.re.toReal / σ - 1| ≤ r / (b.c.re.toReal - r) := by
  have hd : |σ - b.c.re.toReal| ≤ r := by
    have hre : ((σ : ℂ) - b.c.toC).re = σ - b.c.re.toReal := by simp [Cx.toC]
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans (h r hr)
  obtain ⟨hl, _⟩ := abs_le.1 hd
  have hσ : 0 < σ := by linarith
  have hr0 : (0 : ℝ) ≤ r := (abs_nonneg _).trans hd
  rw [div_sub_one hσ.ne', abs_div, abs_of_pos hσ, abs_sub_comm]
  calc |σ - b.c.re.toReal| / σ ≤ r / σ := div_le_div_of_nonneg_right hd hσ.le
    _ ≤ r / (b.c.re.toReal - r) := div_le_div_of_nonneg_left hr0 (by linarith) (by linarith)

end FalconPrecision.Exec

namespace FalconPrecision.Q64

/-! ## Calls with answers -/

/-- `oa` makes exactly `n` calls along every path and returns `f` of its `n` answers. -/
inductive ExactCalls {α : Type} : ℕ → OracleComp specC α → (List ℤ → α) → Prop
  | pure {x : α} {f : List ℤ → α} (hx : f [] = x) : ExactCalls 0 (pure x) f
  | query_bind (q : Falcon.CallP) (k : ℤ → OracleComp specC α) {n : ℕ} {f : List ℤ → α}
      (h : ∀ z, ExactCalls n (k z) fun w => f (z :: w)) :
      ExactCalls (n + 1)
        ((liftM (OracleSpec.query (spec := specC) q) : OracleComp specC ℤ) >>= k) f

/-- Only the values at the `n`-answer lists matter. -/
theorem ExactCalls.congr {α : Type} {n : ℕ} {oa : OracleComp specC α} {f f' : List ℤ → α}
    (h : ExactCalls n oa f) (hf : ∀ w, w.length = n → f w = f' w) : ExactCalls n oa f' := by
  induction h generalizing f' with
  | pure hx => exact .pure ((hf [] rfl).symm.trans hx)
  | query_bind q k _ ih =>
    exact .query_bind q k fun z => ih z fun w hw => hf (z :: w) (by simp [hw])

/-- Calls add along `>>=`; the result is read from the two blocks of answers. -/
theorem ExactCalls.bind {α β : Type} {n m : ℕ} {oa : OracleComp specC α} {f : List ℤ → α}
    {g : α → OracleComp specC β} {F : List ℤ → List ℤ → β} (h : ExactCalls n oa f)
    (hg : ∀ w, w.length = n → ExactCalls m (g (f w)) (F w)) :
    ExactCalls (n + m) (oa >>= g) fun v => F (v.take n) (v.drop n) := by
  induction h generalizing F with
  | pure hx =>
    rw [pure_bind, Nat.zero_add]
    have e : (fun v : List ℤ => F (v.take 0) (v.drop 0)) = F [] := funext fun v => by simp
    rw [e, ← hx]
    exact hg [] rfl
  | query_bind q k _ ih =>
    rw [bind_assoc, Nat.add_right_comm]
    exact .query_bind q _ fun z =>
      ih z (F := fun w => F (z :: w)) fun w hw => hg (z :: w) (by simp [hw])

/-- A map does not change the calls. -/
theorem nextOf_map {α β : Type} (f : α → β) (oa : OracleComp specC α) :
    nextOf (f <$> oa) = nextOf oa := by
  funext h
  induction oa using OracleComp.inductionOn generalizing h with
  | pure x => rw [map_pure, nextOf_pure, nextOf_pure]
  | query_bind q k ih =>
    rw [map_bind]
    cases h with
    | nil => rw [nextOf_query_nil, nextOf_query_nil]
    | cons z h => rw [nextOf_query_cons, nextOf_query_cons, ih]

/-- **The call after `h` in a bind**: that of `oa` while `|h| < n`, else that of the continuation at
`oa`'s result on the first `n` answers, after the remaining ones. -/
theorem nextOf_bind_of_count {α β : Type} {n : ℕ} {oa : OracleComp specC α} {f : List ℤ → α}
    (ho : ExactCalls n oa f) (g : α → OracleComp specC β) (h : List ℤ) :
    nextOf (oa >>= g) h =
      if h.length < n then nextOf oa h else nextOf (g (f (h.take n))) (h.drop n) := by
  induction ho generalizing h with
  | pure hx => rw [pure_bind]; simp [hx]
  | query_bind q k _ ih =>
    cases h with
    | nil => rw [bind_assoc, nextOf_query_nil, nextOf_query_nil]; simp
    | cons z h =>
      rw [bind_assoc, nextOf_query_cons, nextOf_query_cons, ih z h]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.take_succ_cons,
        List.drop_succ_cons]

/-! ## `ffsE` along a tape -/

/-- The `ffsE` output at the answers `z = (z0, z1)`: the exact `Samp` (outputs of `opsE.run` on
`U`) and the executable merges (outputs of `(opsX C).run` on `T`). -/
noncomputable def runE (C : Choices) {L : ℕ} (T : CTree 64 L) (U : LTree L)
    (t0 t1 : Out L → Cx 64) (e0 e1 : Out L → ℂ) (z : (Fin (2 ^ L) → ℤ) × (Fin (2 ^ L) → ℤ)) :
    Samp L × (Out L → Cx 64) × (Out L → Cx 64) :=
  (⟨z.1, z.2, ((opsE.run U.toG e0 e1 z.1 z.2).outs opsE).1,
      ((opsE.run U.toG e0 e1 z.1 z.2).outs opsE).2, ((opsE.run U.toG e0 e1 z.1 z.2).outs opsE).1,
      ((opsE.run U.toG e0 e1 z.1 z.2).outs opsE).2⟩,
    (((opsX C).run T.toG t0 t1 z.1 z.2).outs (opsX C)).1,
    (((opsX C).run T.toG t0 t1 z.1 z.2).outs (opsX C)).2)

/-- **`ffsE` along a tape**: with no range checks, `2^(L+1)` calls, and the result `some` of the
conditioned runs' outputs at the answers. -/
theorem ffsE_ret (C : Choices) (hR : C.rchk = none) {L : ℕ} (T : CTree 64 L) :
    ∀ (U : LTree L) (h : LeafRel T U) (t0 t1 : Out L → Cx 64) (e0 e1 : Out L → ℂ),
      ExactCalls (2 ^ (L + 1)) (ffsE C T U h t0 t1 e0 e1)
        fun w => some (runE C T U t0 t1 e0 e1 (untape L w)) := by
  induction T with
  | leaf σb =>
    intro U h t0 t1 e0 e1
    cases U with
    | leaf σ =>
    simp only [ffsE]
    exact .query_bind _ _ fun z0 => .query_bind _ _ fun z1 => .pure rfl
  | @node L ℓh T0 T1 ih0 ih1 =>
    intro U h t0 t1 e0 e1
    cases U with
    | node ℓ U0 U1 =>
    simp only [ffsE, hR, chkX, Bool.and_self, ↓reduceIte]
    rw [show 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + (2 ^ (L + 1) + 0) by ring]
    refine (ExactCalls.bind (ih1 U1 h.2 _ _ _ _) (F := fun w1 w0 =>
      some (runE C (.node ℓh T0 T1) (.node ℓ U0 U1) t0 t1 e0 e1 (untape (L + 1) (w1 ++ w0))))
      fun w1 hw1 => ?_).congr fun v _ => by simp only [List.take_append_drop]
    dsimp only
    refine (ExactCalls.bind (ih0 U0 h.1 _ _ _ _) (F := fun w0 _ =>
      some (runE C (.node ℓh T0 T1) (.node ℓ U0 U1) t0 t1 e0 e1 (untape (L + 1) (w1 ++ w0))))
      fun w0 hw0 => ?_).congr fun v hv => by
        simp only [List.take_of_length_le (show v.length ≤ 2 ^ (L + 1) by omega)]
    dsimp only
    refine .pure ?_
    rw [untape, List.take_left' hw1, List.drop_left' hw1]
    simp only [runE, LTree.toG, CTree.toG, VOps.run, RunT.outs, evensZ_ilv, oddsZ_ilv, opsE_split,
      opsE_upd, opsE_merge, opsX_split, opsX_upd, opsX_merge, joinE, mergeE]

/-- **The call after `i` answers of a tape** in `ffsE` (no range checks): stored and true leaves
of call `i`, exact centre `Re tᵢ` and executable centre `Re t̄ᵢ` (leaf inputs `i` of the conditioned
runs). -/
theorem ffsE_next (C : Choices) (hR : C.rchk = none) {L : ℕ} (T : CTree 64 L) :
    ∀ (U : LTree L) (h : LeafRel T U) (t0 t1 : Out L → Cx 64) (e0 e1 : Out L → ℂ)
      (z0 z1 : Fin (2 ^ L) → ℤ) (i : ℕ), i < 2 ^ (L + 1) →
      ∃ q, nextOf (ffsE C T U h t0 t1 e0 e1) ((tapeOf L z0 z1).take i) = some q ∧
        q.σbar = (T.leafσ i).toReal ∧ q.σ = U.leafσ i ∧
        q.t = ((opsE.run U.toG e0 e1 z0 z1).leafIns.getD i 0).re ∧
        q.tbar = (((opsX C).run T.toG t0 t1 z0 z1).leafIns.getD i default).re.toReal := by
  induction T with
  | leaf σb =>
    intro U h t0 t1 e0 e1 z0 z1 i hi
    cases U with
    | leaf σ =>
    have hi2 : i < 2 := hi
    simp only [ffsE]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨_, nextOf_query_nil _ _, rfl, rfl, rfl, rfl⟩
    · rw [show (tapeOf 0 z0 z1).take 1 = [z0 ⟨0, by norm_num⟩] from rfl, nextOf_query_cons,
        nextOf_query_nil]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | @node L ℓh T0 T1 ih0 ih1 =>
    intro U h t0 t1 e0 e1 z0 z1 i hi
    cases U with
    | node ℓ U0 U1 =>
    have hA := tapeOf_length L (evensZ z1) (oddsZ z1)
    have hB := tapeOf_length L (evensZ z0) (oddsZ z0)
    have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    have hlen : ((tapeOf L (evensZ z1) (oddsZ z1) ++ tapeOf L (evensZ z0) (oddsZ z0)).take
        i).length = i := by
      rw [List.length_take, List.length_append, hA, hB]
      omega
    rw [show tapeOf (L + 1) z0 z1 =
      tapeOf L (evensZ z1) (oddsZ z1) ++ tapeOf L (evensZ z0) (oddsZ z0) from rfl]
    simp only [ffsE, hR, chkX, Bool.and_self, ↓reduceIte]
    rw [nextOf_bind_of_count (ffsE_ret C hR T1 U1 h.2 _ _ _ _), hlen]
    by_cases hi1 : i < 2 ^ (L + 1)
    · have hle : i ≤ (tapeOf L (evensZ z1) (oddsZ z1)).length := by rw [hA]; omega
      rw [ite_eq_left hi1, List.take_append_of_le_length hle]
      obtain ⟨q, hq, h1, h2, h3, h4⟩ := ih1 U1 h.2 (splitW C L t1).1 (splitW C L t1).2
        (splitE e1).1 (splitE e1).2 (evensZ z1) (oddsZ z1) i hi1
      refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
      · rw [h1, CTree.leafσ, ite_eq_left hi1]
      · rw [h2, LTree.leafσ, ite_eq_left hi1]
      · rw [h3, LTree.toG, VOps.leafIns_run_lt opsE hi1, opsE_split]
      · rw [h4, CTree.toG, VOps.leafIns_run_lt (opsX C) hi1, opsX_split]
    · have hge : 2 ^ (L + 1) ≤ i := by omega
      have hl0 : ((tapeOf L (evensZ z0) (oddsZ z0)).take (i - 2 ^ (L + 1))).length <
          2 ^ (L + 1) := by
        rw [List.length_take, hB]
        omega
      rw [ite_eq_right hi1, List.take_take, min_eq_left hge, List.take_left' hA, List.drop_take,
        List.drop_left' hA, untape_tapeOf]
      dsimp only
      rw [nextOf_bind_of_count (ffsE_ret C hR T0 U0 h.1 _ _ _ _), ite_eq_left hl0]
      let R1 := runE C T1 U1 (splitW C L t1).1 (splitW C L t1).2 (splitE e1).1 (splitE e1).2
        (evensZ z1, oddsZ z1)
      obtain ⟨q, hq, h1, h2, h3, h4⟩ := ih0 U0 h.1
        (splitW C L (updW C t0 t1 (mergeW C L R1.2.1 R1.2.2) ℓh)).1
        (splitW C L (updW C t0 t1 (mergeW C L R1.2.1 R1.2.2) ℓh)).2
        (splitE (Errors.FFSamp.upd e0 e1 (mergeE R1.1) ℓ)).1
        (splitE (Errors.FFSamp.upd e0 e1 (mergeE R1.1) ℓ)).2 (evensZ z0) (oddsZ z0)
        (i - 2 ^ (L + 1)) (by omega)
      refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
      · rw [h1, CTree.leafσ, ite_eq_right hi1]
      · rw [h2, LTree.leafσ, ite_eq_right hi1]
      · rw [h3, LTree.toG, VOps.leafIns_run_ge opsE hge]
        simp only [opsE_split, opsE_upd, opsE_merge]
        rfl
      · rw [h4, CTree.toG, VOps.leafIns_run_ge (opsX C) hge]
        simp only [opsX_split, opsX_upd, opsX_merge]
        rfl

/-! ## The call embedding by call index -/

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- **The call after `i` answers of a tape** in the call embedding at size `2^(L+1)` (no range
checks, `|cᵢ| < q`): the stored leaf, the true leaf, the exact centre `Re tᵢ` (leaf input `i` of
`opsE.run` on the true tree at the exact target) and the executable centre `Re t̄ᵢ` (leaf input `i`
of `(opsX C).run` on the stored tree at `targetX`) of call `i`. -/
theorem next_embedEG {C : Choices} (hR : C.rchk = none) (δq : ℕ → ℚ)
    (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) (hc : ∀ i, |c i| < 12289)
    (z0 z1 : ZPoly (L + 1)) {i : ℕ} (hi : i < 2 ^ (L + 2)) :
    ∃ q, (embedEG L S SP check64).next C δq k c ((tapeOf (L + 1) z0 z1).take i) = some q ∧
      q.σbar = ((storeC C.x C.xn k.raw S.σq).leafσ i).toReal ∧
      q.σ = (KeyBP.trueTree S.σ k.1.1.toGood.1).leafσ i ∧
      q.t = ((opsE.run (KeyBP.trueTree S.σ k.1.1.toGood.1).toG (t0E k.1.1.toGood.1.toKey c)
        (t1E k.1.1.toGood.1.toKey c) z0 z1).leafIns.getD i 0).re ∧
      q.tbar = (((opsX C).run (storeC C.x C.xn k.raw S.σq).toG (targetX C k.raw.f k.raw.F c).1
        (targetX C k.raw.f k.raw.F c).2 z0 z1).leafIns.getD i default).re.toReal := by
  dsimp only [embedEG]
  unfold signEG
  rw [ite_eq_left hc, nextOf_map]
  exact ffsE_next C hR _ _ _ _ _ _ _ z0 z1 i hi

/-- **A call of the call embedding** at size `2^(L+1)` (no range checks), read on every tape
extending its history. -/
theorem embedE_callG {C : Choices} (hR : C.rchk = none) {δq : ℕ → ℚ}
    {k : Key64G L S SP C.x C.xn δq check64} {c : ZPoly (L + 1)} {h : List ℤ} {q : Falcon.CallP}
    (hq : (embedEG L S SP check64).next C δq k c h = some q) (z0 z1 : ZPoly (L + 1))
    (hz : (tapeOf (L + 1) z0 z1).take h.length = h) :
    q.σbar = ((storeC C.x C.xn k.raw S.σq).leafσ h.length).toReal ∧
      q.σ = (KeyBP.trueTree S.σ k.1.1.toGood.1).leafσ h.length ∧
      q.t = ((opsE.run (KeyBP.trueTree S.σ k.1.1.toGood.1).toG (t0E k.1.1.toGood.1.toKey c)
        (t1E k.1.1.toGood.1.toKey c) z0 z1).leafIns.getD h.length 0).re ∧
      q.tbar = (((opsX C).run (storeC C.x C.xn k.raw S.σq).toG (targetX C k.raw.f k.raw.F c).1
        (targetX C k.raw.f k.raw.F c).2 z0 z1).leafIns.getD h.length default).re.toReal := by
  have hc : ∀ i, |c i| < 12289 := by
    by_contra hc
    have e : (embedEG L S SP check64).next C δq k c h = none := by
      dsimp only [embedEG]; unfold signEG; rw [ite_eq_right hc, nextOf_pure]
    rw [e] at hq; cases hq
  have hl :=
    (embedE_specG.{0} (S := S) (SP := SP) (check64 := check64) le_rfl).calls C δq k c h q hq
  obtain ⟨q', hq', h1, h2, h3, h4⟩ := next_embedEG hR δq k c hc z0 z1 hl
  rw [hz, hq] at hq'
  obtain rfl := Option.some.inj hq'
  exact ⟨h1, h2, h3, h4⟩

/-- The stored leaf of call `i` of a `Key64G` (`1` past the `2^(L+2)` calls). -/
noncomputable def σsG (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (i : ℕ) : ℝ :=
  if i < 2 ^ (L + 2) then ((storeC C.x C.xn k.raw S.σq).leafσ i).toReal else 1

/-- The true leaf of call `i` of a `Key64G` (`1` past the `2^(L+2)` calls). -/
noncomputable def σtG (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (i : ℕ) : ℝ :=
  if i < 2 ^ (L + 2) then (KeyBP.trueTree S.σ k.1.1.toGood.1).leafσ i else 1

/-- The stored leaf of a call is `σsG` at its index. -/
theorem σs_eqG {C : Choices} (hR : C.rchk = none) {δq : ℕ → ℚ}
    {k : Key64G L S SP C.x C.xn δq check64} {c : ZPoly (L + 1)} {h : List ℤ} {q : Falcon.CallP}
    (hq : (embedEG L S SP check64).next C δq k c h = some q) : q.σbar = σsG C δq k h.length := by
  have hl :=
    (embedE_specG.{0} (S := S) (SP := SP) (check64 := check64) le_rfl).calls C δq k c h q hq
  rw [σsG, ite_eq_left hl]
  exact (embedE_callG hR hq _ _ (tapeOf_padTape (L + 1) hl.le)).1

/-- The true leaf of a call is `σtG` at its index. -/
theorem σt_eqG {C : Choices} (hR : C.rchk = none) {δq : ℕ → ℚ}
    {k : Key64G L S SP C.x C.xn δq check64} {c : ZPoly (L + 1)} {h : List ℤ} {q : Falcon.CallP}
    (hq : (embedEG L S SP check64).next C δq k c h = some q) : q.σ = σtG C δq k h.length := by
  have hl :=
    (embedE_specG.{0} (S := S) (SP := SP) (check64 := check64) le_rfl).calls C δq k c h q hq
  rw [σtG, ite_eq_left hl]
  exact (embedE_callG hR hq _ _ (tapeOf_padTape (L + 1) hl.le)).2.1

/-- **The stored leaves in range** at size `2^(L+1)`: `σsG` in `[S.σlo, 1.8205]` at every call. -/
theorem σs_rangeG (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64) :
    ∀ i < 2 ^ (L + 2), (S.σlo : ℝ) ≤ σsG C δq k i ∧ σsG C δq k i ≤ 18205 / 10000 := by
  intro i hi
  have hok : (storeC C.x C.xn k.raw S.σq).Ok S.σlo S.Λq :=
    storeB_centreP C.x C.xn k.raw S.σq ▸ CTree.ok_of_okB _ (check_ok C.x C.xn k.1.1.2).ok
  obtain ⟨h1, h2⟩ := CTree.leafσ_ok _ hok i
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  rw [σsG, ite_eq_left hi, Fx.toReal_eq_toRat]
  push_cast at h2' ⊢
  exact ⟨h1', h2'⟩

end Size

variable {check64 : Check64}

/-- **The call after `i` answers of a tape** in the call embedding (no range checks, `|cᵢ| < q`):
the stored leaf, the true leaf, the exact centre `Re tᵢ` (leaf input `i` of `opsE.run` on the true
tree at the exact target) and the executable centre `Re t̄ᵢ` (leaf input `i` of `(opsX C).run` on
the stored tree at `targetX`) of call `i`. -/
theorem next_embedE {C : Choices} (hR : C.rchk = none) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (hc : ∀ i, |c i| < 12289) (z0 z1 : ZPoly 10)
    {i : ℕ} (hi : i < 2048) :
    ∃ q, (embedE check64).next C δq k c ((tapeOf 10 z0 z1).take i) = some q ∧
      q.σbar = ((storeC C.x C.xn k.raw σ1024q).leafσ i).toReal ∧
      q.σ = (KeyBP.trueTree σ1024 k.1.1.toGood.1).leafσ i ∧
      q.t = ((opsE.run (KeyBP.trueTree σ1024 k.1.1.toGood.1).toG (t0E k.1.1.toGood.1.toKey c)
        (t1E k.1.1.toGood.1.toKey c) z0 z1).leafIns.getD i 0).re ∧
      q.tbar = (((opsX C).run (storeC C.x C.xn k.raw σ1024q).toG (targetX C k.raw.f k.raw.F c).1
        (targetX C k.raw.f k.raw.F c).2 z0 z1).leafIns.getD i default).re.toReal := by
  rw [embedE_next_eq]
  exact next_embedEG (S := params1024) (SP := falcon1024S) hR δq k c hc z0 z1 hi

/-- **A call of the call embedding** (no range checks), read on every tape extending its history. -/
theorem embedE_call {C : Choices} (hR : C.rchk = none) {δq : ℕ → ℚ}
    {k : Key64 C.x C.xn δq check64} {c : ZPoly 10} {h : List ℤ} {q : Falcon.CallP}
    (hq : (embedE check64).next C δq k c h = some q) (z0 z1 : ZPoly 10)
    (hz : (tapeOf 10 z0 z1).take h.length = h) :
    q.σbar = ((storeC C.x C.xn k.raw σ1024q).leafσ h.length).toReal ∧
      q.σ = (KeyBP.trueTree σ1024 k.1.1.toGood.1).leafσ h.length ∧
      q.t = ((opsE.run (KeyBP.trueTree σ1024 k.1.1.toGood.1).toG (t0E k.1.1.toGood.1.toKey c)
        (t1E k.1.1.toGood.1.toKey c) z0 z1).leafIns.getD h.length 0).re ∧
      q.tbar = (((opsX C).run (storeC C.x C.xn k.raw σ1024q).toG (targetX C k.raw.f k.raw.F c).1
        (targetX C k.raw.f k.raw.F c).2 z0 z1).leafIns.getD h.length default).re.toReal := by
  rw [embedE_next_eq] at hq
  exact embedE_callG (S := params1024) (SP := falcon1024S) hR hq z0 z1 hz

/-- The stored leaf of call `i` of a `Key64` (`1` past the `2048` calls). -/
noncomputable def σs (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (i : ℕ) : ℝ :=
  if i < 2048 then ((storeC C.x C.xn k.raw σ1024q).leafσ i).toReal else 1

/-- The true leaf of call `i` of a `Key64` (`1` past the `2048` calls). -/
noncomputable def σt (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (i : ℕ) : ℝ :=
  if i < 2048 then (KeyBP.trueTree σ1024 k.1.1.toGood.1).leafσ i else 1

theorem σs_eq_σsG (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (i : ℕ) :
    σs C δq k i = σsG (S := params1024) (SP := falcon1024S) C δq k i := rfl

theorem σt_eq_σtG (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (i : ℕ) :
    σt C δq k i = σtG (S := params1024) (SP := falcon1024S) C δq k i := rfl

/-- The stored leaf of a call is `σs` at its index. -/
theorem σs_eq {C : Choices} (hR : C.rchk = none) {δq : ℕ → ℚ} {k : Key64 C.x C.xn δq check64}
    {c : ZPoly 10} {h : List ℤ} {q : Falcon.CallP}
    (hq : (embedE check64).next C δq k c h = some q) : q.σbar = σs C δq k h.length := by
  rw [embedE_next_eq] at hq
  exact σs_eqG (S := params1024) (SP := falcon1024S) hR hq

/-- The true leaf of a call is `σt` at its index. -/
theorem σt_eq {C : Choices} (hR : C.rchk = none) {δq : ℕ → ℚ} {k : Key64 C.x C.xn δq check64}
    {c : ZPoly 10} {h : List ℤ} {q : Falcon.CallP}
    (hq : (embedE check64).next C δq k c h = some q) : q.σ = σt C δq k h.length := by
  rw [embedE_next_eq] at hq
  exact σt_eqG (S := params1024) (SP := falcon1024S) hR hq

/-- **The stored leaves in range**: `σs` in `[1.298280334, 1.8205]` at every call. -/
theorem σs_range (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) :
    ∀ i < 2048, 1298280334 / 10 ^ 9 ≤ σs C δq k i ∧ σs C δq k i ≤ 18205 / 10000 := by
  intro i hi
  have h := σs_rangeG (S := params1024) (SP := falcon1024S) C δq k i hi
  rw [show ((params1024.σlo : ℚ) : ℝ) = 1298280334 / 10 ^ 9 by
    rw [show params1024.σlo = 1298280334 / 10 ^ 9 from rfl]; norm_num] at h
  exact h

end FalconPrecision.Q64
