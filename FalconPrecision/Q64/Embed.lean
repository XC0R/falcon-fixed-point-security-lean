/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.TargetG

/-! # The call embedding

`embedE check64 : CallEmbed64 check64` and `embedE_spec : CallEmbedSpec check64 (embedE check64)`.

A signing attempt `signE` runs ffSampling on both trees with one answer `z` per SamplerZ call
(`ffsE`): the executable side is `signX`'s (`ffsX` on the stored tree `storeC … σ1024q`,
executable target `targetX`, checks `chkX C.rchk`), the exact side is `signTP`'s (`ffsT` on the
true tree at the exact target `t0E`, `t1E`); each call (`callE`) carries the true leaf `σ`, the
exact centre `t`, the stored leaf `σ̄` and the executable centre `t̄`. The attempt is a
computation on SamplerZ calls only (`specC`), lifted to `FalconGame.spec aux Falcon.CallP` by
`liftC`; `next` is `nextOf`, the call the computation makes after the answers `h`.

`exec` holds for every `C` (the checks are those of `signX`); `exact` uses `C.rchk = none` (the
checks of `signX` are then `true`, as in `signTP`, which has none); neither uses `AdmN 10 C`.

At every size `2^(L+1)`: `signEG`, `embedEG`, `embedE_specG` (at most `Nc ≥ 2^(L+2)` calls per
attempt); `embedE` is `embedEG` at `L = 9` (`embedE_toG`). Falcon-512: `embedE512`, `embedE512_spec`
(`Q64.Embed512`). -/

@[expose] public section

open OracleSpec OracleComp FalconPrecision.RenyiPath FalconPrecision.Errors.HopB
  FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec FalconPrecision.Exec

namespace FalconPrecision.Q64

universe u

/-- SamplerZ calls only. -/
@[reducible] def specC : OracleSpec Falcon.CallP := fun _ => ℤ

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- A computation on SamplerZ calls as one on `FalconGame.spec aux Falcon.CallP` (VCVio's
`liftComp` at `aux + specC`, stated at the target type). -/
def liftC {α : Type} (oa : OracleComp specC α) : OracleComp (FalconGame.spec aux Falcon.CallP) α :=
  liftComp oa (aux + specC)

/-- A world on `FalconGame.spec aux Falcon.CallP` runs a lifted computation by its SamplerZ
calls. -/
theorem simulateQ_liftC {m : Type → Type*} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (FalconGame.spec aux Falcon.CallP) m) {α : Type} (oa : OracleComp specC α) :
    simulateQ impl (liftC oa) =
      simulateQ (QueryImpl.restrictRight (spec₁ := aux) (spec₂ := specC) impl) oa :=
  QueryImpl.simulateQ_liftComp_right_eq_of_apply impl _ (fun _ => rfl) oa

/-- The call `oa` makes after the answers `h` (`none`: it has returned). -/
def nextOf {α : Type} (oa : OracleComp specC α) : List ℤ → Option Falcon.CallP :=
  OracleComp.construct (C := fun _ => List ℤ → Option Falcon.CallP) (fun _ _ => none)
    (fun q _ ih h => match h with
      | [] => some q
      | z :: h => ih z h) oa

theorem nextOf_pure {α : Type} (x : α) (h : List ℤ) :
    nextOf (pure x : OracleComp specC α) h = none := by
  rw [nextOf, OracleComp.construct_pure]

theorem nextOf_query_nil {α : Type} (q : Falcon.CallP) (k : ℤ → OracleComp specC α) :
    nextOf ((liftM (OracleSpec.query (spec := specC) q) : OracleComp specC ℤ) >>= k) [] =
      some q := by
  rw [nextOf, OracleComp.construct_query_bind]

theorem nextOf_query_cons {α : Type} (q : Falcon.CallP) (k : ℤ → OracleComp specC α) (z : ℤ)
    (h : List ℤ) :
    nextOf ((liftM (OracleSpec.query (spec := specC) q) : OracleComp specC ℤ) >>= k) (z :: h) =
      nextOf (k z) h := by
  rw [nextOf, nextOf, OracleComp.construct_query_bind]

/-- A lifted computation follows its own calls. -/
theorem follows_liftC {α : Type} (oa : OracleComp specC α) :
    ∀ (nx : List ℤ → Option Falcon.CallP) (h0 : List ℤ), (∀ h, nx (h0 ++ h) = nextOf oa h) →
      Follows (aux := aux) nx (liftC oa) h0 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro nx h0 hn
    rw [liftC, liftComp_pure]
    exact .pure x h0 (by rw [← List.append_nil h0, hn, nextOf_pure])
  | query_bind q k ih =>
    intro nx h0 hn
    rw [liftC, liftComp_bind, liftComp_liftM_query]
    refine .query_bind q _ h0 (by rw [← List.append_nil h0, hn, nextOf_query_nil]) fun z =>
      ih z nx _ fun h => ?_
    rw [List.append_assoc, List.singleton_append, hn, nextOf_query_cons]

/-- A computation with at most `S` calls along every execution makes no call after `S` answers. -/
theorem nextOf_length {α : Type} (oa : OracleComp specC α) :
    ∀ (S : ℝ), PathSum (fun _ => 1) oa S → ∀ (h : List ℤ) (q : Falcon.CallP),
      nextOf oa h = some q → (h.length : ℝ) + 1 ≤ S := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro S _ h q hn
    rw [nextOf_pure] at hn
    exact absurd hn (by simp)
  | query_bind t k ih =>
    intro S hS h q hn
    cases h with
    | nil =>
      have := (hS.inv_query (0 : ℤ)).nonneg fun _ => zero_le_one
      simp only [List.length_nil, Nat.cast_zero]
      linarith
    | cons z h =>
      rw [nextOf_query_cons] at hn
      have := ih z (S - 1) (hS.inv_query z) h q hn
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-! ## ffSampling on both trees -/

/-- At every leaf of a stored and a true tree: the true leaf `σ` in `[1.2778, 1.825]` and
`|σ̄/σ − 1| ≤ 2⁻⁴²` (`Falcon.CallP`'s conditions). -/
def LeafRel : {L : ℕ} → CTree 64 L → LTree L → Prop
  | _, .leaf σb, .leaf σ => (12778 / 10000 ≤ σ ∧ σ ≤ 1825 / 1000) ∧ |σb.toReal / σ - 1| ≤ 1 / 2 ^ 42
  | _, .node _ T0 T1, .node _ U0 U1 => LeafRel T0 U0 ∧ LeafRel T1 U1

theorem LeafRel.of_close {σlo : ℚ} {Λq : ℕ → ℚ} {σl : ℝ} {hlo : 12778 / 10000 ≤ σl}
    {Λ : ℕ → ℝ} (hσ : σl ≤ σlo) (hΛ : ∀ L, 0 ≤ Λq L ∧ (Λq L : ℝ) ≤ Λ L) {δ : ℕ → ℝ} :
    {L : ℕ} → (T : CTree 64 L) → (h : T.Ok σlo Λq) → (U : LTree L) →
      Close δ (T.toFTreeP (hlo := hlo) hσ hΛ h) U → LeafRel T U
  | _, .leaf _, _, .leaf _, hc => hc
  | _, .node _ T0 T1, h, .node _ U0 U1, hc =>
    ⟨of_close hσ hΛ T0 h.2.1 U0 hc.2.1, of_close hσ hΛ T1 h.2.2 U1 hc.2.2⟩

/-- A SamplerZ call with the true leaf `σ`, the exact centre `t`, the stored leaf `σ̄` and the
executable centre `t̄`. -/
noncomputable def callE (σb : Fx 64) (σ t tb : ℝ)
    (h : (12778 / 10000 ≤ σ ∧ σ ≤ 1825 / 1000) ∧ |σb.toReal / σ - 1| ≤ 1 / 2 ^ 42) :
    Falcon.CallP :=
  ⟨σ, σb.toReal, t, tb, h.1, (div_pos_iff_of_pos_right (b := σ) (by linarith [h.1.1])).1
    (by linarith [(abs_le.1 h.2).1, (by norm_num : (1 : ℝ) / 2 ^ 42 < 1)]), h.2⟩

/-- **ffSampling on both trees with one answer per call**: executable values on the stored tree `T`
in the order and with the checks of `ffsX` (inputs `t0`, `t1`), exact values on the true tree `U`
as `ffsT` (inputs `e0`, `e1`). Output: the exact-side `Samp` (`z0`, `z1` as `ffsT`) and the
executable merges (`c0`, `c1` as `ffsX`); `none` when a check fails. -/
noncomputable def ffsE (C : Choices) :
    {L : ℕ} → (T : CTree 64 L) → (U : LTree L) → LeafRel T U → (t0 t1 : Out L → Cx 64) →
      (e0 e1 : Out L → ℂ) →
      OracleComp specC (Option (Samp L × (Out L → Cx 64) × (Out L → Cx 64)))
  | _, .leaf σb, .leaf σ, h, t0, t1, e0, e1 =>
    (liftM (OracleSpec.query (spec := specC) (callE σb σ (e0 ()).re (t0 ()).re.toReal h)) :
      OracleComp specC ℤ) >>= fun z0 =>
    (liftM (OracleSpec.query (spec := specC) (callE σb σ (e1 ()).re (t1 ()).re.toReal h)) :
      OracleComp specC ℤ) >>= fun z1 =>
    pure (some (Samp.leaf z0 z1, fun _ => Cx.ofInt z0, fun _ => Cx.ofInt z1))
  | _, @CTree.node _ L ℓh T0 T1, .node ℓ U0 U1, h, t0, t1, e0, e1 =>
    if chkX C.rchk (L + 1) t1 then
      ffsE C T1 U1 h.2 (splitW C L t1).1 (splitW C L t1).2 (splitE e1).1 (splitE e1).2 >>=
        fun r1 =>
        match r1 with
        | none => pure none
        | some s1 =>
          if chkX C.rchk L s1.2.2 &&
              chkX C.rchk (L + 1) (updW C t0 t1 (mergeW C L s1.2.1 s1.2.2) ℓh) then
            ffsE C T0 U0 h.1 (splitW C L (updW C t0 t1 (mergeW C L s1.2.1 s1.2.2) ℓh)).1
                (splitW C L (updW C t0 t1 (mergeW C L s1.2.1 s1.2.2) ℓh)).2
                (splitE (Errors.FFSamp.upd e0 e1 (mergeE s1.1) ℓ)).1
                (splitE (Errors.FFSamp.upd e0 e1 (mergeE s1.1) ℓ)).2 >>= fun r0 =>
              match r0 with
              | none => pure none
              | some s0 =>
                if chkX C.rchk L s0.2.2 then
                  pure (some (joinE s0.1 s1.1, mergeW C L s0.2.1 s0.2.2,
                    mergeW C L s1.2.1 s1.2.2))
                else pure none
          else pure none
    else pure none

/-- The executable side of an `ffsE` output as an `ffsX` output. -/
def sampXOf {L : ℕ} (r : Samp L × (Out L → Cx 64) × (Out L → Cx 64)) : SampX L :=
  ⟨r.1.z0, r.1.z1, r.2.1, r.2.2⟩

/-- **The executable side is `ffsX`**: in every world `impl` answering a call by `samp σ̄ t̄`. -/
theorem ffsE_exec (C : Choices) {m : Type → Type*} [Monad m] [LawfulMonad m]
    (impl : QueryImpl specC m) (samp : Fx 64 → Fx 64 → m ℤ)
    (himpl : ∀ (σ t : Fx 64) (q : Falcon.CallP), q.σbar = σ.toReal → q.tbar = t.toReal →
      (impl q : m ℤ) = samp σ t) {L : ℕ} (T : CTree 64 L) :
    ∀ (U : LTree L) (h : LeafRel T U) (t0 t1 : Out L → Cx 64) (e0 e1 : Out L → ℂ),
      Option.map sampXOf <$> simulateQ impl (ffsE C T U h t0 t1 e0 e1) = ffsX C samp T t0 t1 := by
  induction T with
  | leaf σb =>
    intro U h t0 t1 e0 e1
    cases U with
    | leaf σ =>
    simp only [ffsE, ffsX, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, map_bind,
      map_pure]
    rw [himpl σb (t0 ()).re (callE σb σ (e0 ()).re (t0 ()).re.toReal h) rfl rfl]
    refine congrArg _ (funext fun z0 => ?_)
    rw [himpl σb (t1 ()).re (callE σb σ (e1 ()).re (t1 ()).re.toReal h) rfl rfl]
    rfl
  | @node L ℓh T0 T1 ih0 ih1 =>
    intro U h t0 t1 e0 e1
    cases U with
    | node ℓ U0 U1 =>
    simp only [ffsE, ffsX]
    by_cases h1 : chkX C.rchk (L + 1) t1 = true
    · simp only [h1, ↓reduceIte, simulateQ_bind, map_bind]
      rw [← ih1 U1 h.2, bind_map_left]
      refine congrArg _ (funext fun r1 => ?_)
      rcases r1 with _ | s1
      · simp only [simulateQ_pure, map_pure, Option.map_none]
      · simp only [Option.map_some, sampXOf]
        by_cases h2 : (chkX C.rchk L s1.2.2 &&
            chkX C.rchk (L + 1) (updW C t0 t1 (mergeW C L s1.2.1 s1.2.2) ℓh)) = true
        · simp only [h2, ↓reduceIte, simulateQ_bind, map_bind]
          rw [← ih0 U0 h.1, bind_map_left]
          refine congrArg _ (funext fun r0 => ?_)
          rcases r0 with _ | s0
          · simp only [simulateQ_pure, map_pure, Option.map_none]
          · simp only [Option.map_some, sampXOf]
            by_cases h3 : chkX C.rchk L s0.2.2 = true
            · simp only [h3, ↓reduceIte, simulateQ_pure, map_pure, Option.map_some]
              rfl
            · simp only [h3, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, map_pure,
                Option.map_none]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, map_pure,
            Option.map_none]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, map_pure, Option.map_none]

/-- **The exact side is `ffsT`**: without checks (`C.rchk = none`), `ffsE` (its calls relabelled
by `canonE` on `.inr`) and `ffsT` make the same relabelled calls, with the same exact-side
output. -/
theorem sameQ_ffsE_ffsT (C : Choices) (hR : C.rchk = none) {L : ℕ} (T : CTree 64 L) :
    ∀ (U : LTree L) (h : LeafRel T U) (hU : U.InRange) (t0 t1 : Out L → Cx 64)
      (e0 e1 : Out L → ℂ),
      SameQ (fun r s => r.map Prod.fst = some s)
        (simulateQ (QueryImpl.restrictRight (spec₁ := aux) (spec₂ := specC) canonE)
          (ffsE C T U h t0 t1 e0 e1))
        (simulateQ canonE (ffsT (aux := aux) U hU e0 e1)) := by
  induction T with
  | leaf σb =>
    intro U h hU t0 t1 e0 e1
    cases U with
    | leaf σ =>
    simp only [ffsE, ffsT, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      QueryImpl.restrictRight]
    exact .query_bind _ _ _ fun z0 => .query_bind _ _ _ fun z1 => .pure _ _ (by rfl)
  | @node L ℓh T0 T1 ih0 ih1 =>
    intro U h hU t0 t1 e0 e1
    cases U with
    | node ℓ U0 U1 =>
    simp only [ffsE, ffsT, hR, chkX, Bool.and_self, ↓reduceIte, simulateQ_bind]
    refine (ih1 U1 h.2 hU.2 _ _ _ _).bind fun r1 s1 hr => ?_
    rcases r1 with _ | p1
    · exact absurd hr (by simp)
    obtain rfl : p1.1 = s1 := Option.some.inj hr
    simp only [simulateQ_bind]
    refine (ih0 U0 h.1 hU.1 _ _ _ _).bind fun r0 s0 hr0 => ?_
    rcases r0 with _ | p0
    · exact absurd hr0 (by simp)
    obtain rfl : p0.1 = s0 := Option.some.inj hr0
    simp only [simulateQ_pure]
    exact .pure _ _ rfl

/-- One SamplerZ call per leaf input: `2^(L+1)` calls. -/
theorem ffsE_pathN (C : Choices) {L : ℕ} (T : CTree 64 L) :
    ∀ (U : LTree L) (h : LeafRel T U) (t0 t1 : Out L → Cx 64) (e0 e1 : Out L → ℂ),
      PathSum (fun _ => 1) (ffsE C T U h t0 t1 e0 e1) (2 ^ (L + 1)) := by
  induction T with
  | leaf σb =>
    intro U h t0 t1 e0 e1
    cases U with
    | leaf σ =>
    simp only [ffsE]
    exact .query_bind _ _ fun _ => .query_bind _ _ fun _ =>
      .pure _ (by norm_num)
  | @node L ℓh T0 T1 ih0 ih1 =>
    intro U h t0 t1 e0 e1
    cases U with
    | node ℓ U0 U1 =>
    simp only [ffsE]
    split_ifs
    · refine (PathSum.bind (ih1 U1 h.2 _ _ _ _) (T := 2 ^ (L + 1)) fun r1 => ?_).weaken
        (le_of_eq (by ring))
      rcases r1 with _ | s1
      · exact .pure _ (by positivity)
      · dsimp only
        split_ifs
        · refine (PathSum.bind (ih0 U0 h.1 _ _ _ _) (T := 0) fun r0 => ?_).weaken
            (le_of_eq (by ring))
          rcases r0 with _ | s0
          · exact .pure _ le_rfl
          · dsimp only
            split_ifs <;> exact .pure _ le_rfl
        · exact .pure _ (by positivity)
    · exact .pure _ (by positivity)

/-! ## The call embedding at every size -/

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- The stored tree of a `Key64G` and its true tree meet `LeafRel` (`check`'s `Close`). -/
theorem leafRel_keyG {C : Choices} {δq : ℕ → ℚ} (k : Key64G L S SP C.x C.xn δq check64) :
    LeafRel (storeC C.x C.xn k.raw S.σq) (KeyBP.trueTree S.σ k.1.1.toGood.1) :=
  LeafRel.of_close S.hσl S.hΛ _
    (storeB_centreP C.x C.xn k.raw S.σq ▸ CTree.ok_of_okB _ (check_ok C.x C.xn k.1.1.2).ok) _
    k.1.1.toGood.2.close

/-- **One signing attempt on both trees** at size `2^(L+1)`: `pure none` unless `|cᵢ| < q`; else
`ffsE` on the stored tree `storeC … S.σq` at the executable target `targetX` and on the true tree
at `S.σ` at the exact target `t0E`, `t1E`; the integers `z = (z0, z1)`, or `none` when a check
fails. -/
noncomputable def signEG (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (c : ZPoly (L + 1)) : OracleComp specC (Sig (L + 1)) :=
  if ∀ i, |c i| < 12289 then
    (fun r => r.map fun s => (s.1.z0, s.1.z1)) <$>
      ffsE C (storeC C.x C.xn k.raw S.σq) (KeyBP.trueTree S.σ k.1.1.toGood.1)
        (leafRel_keyG k) (targetX C k.raw.f k.raw.F c).1 (targetX C k.raw.f k.raw.F c).2
        (t0E k.1.1.toGood.1.toKey c) (t1E k.1.1.toGood.1.toKey c)
  else pure none

variable (L S SP check64) in
/-- **The call embedding at size `2^(L+1)`**: `signEG` lifted; the next call is
`nextOf (signEG …)`. -/
noncomputable def embedEG : CallEmbedG L S SP check64 where
  sign _ C δq k c := liftC (signEG C δq k c)
  next C δq k c := nextOf (signEG C δq k c)

/-- One SamplerZ call per leaf input: `2^(L+2)` calls per attempt. -/
theorem signE_pathNG (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (c : ZPoly (L + 1)) : PathSum (fun _ => 1) (signEG C δq k c) (2 ^ (L + 2)) := by
  unfold signEG
  split_ifs
  · rw [map_eq_bind_pure_comp]
    exact (PathSum.bind (ffsE_pathN C _ _ _ _ _ _ _) (T := 0) fun _ => .pure _ le_rfl).weaken
      (le_of_eq (by ring))
  · exact .pure _ (by positivity)

/-- **The call embedding at size `2^(L+1)` meets its specifying hypotheses** with at most `Nc`
calls per attempt, for every `Nc ≥ 2^(L+2)`. -/
theorem embedE_specG {Nc : ℕ} (hN : 2 ^ (L + 2) ≤ Nc) :
    CallEmbedSpecG.{u} Nc check64 (embedEG L S SP check64) where
  exec := by
    intro ιA aux m _ _ C _ _ δq implF samp hsamp k c
    dsimp only [embedEG]
    rw [simulateQ_liftC]
    unfold signEG signX
    by_cases hc : ∀ i, |c i| < 12289
    · simp only [hc, implies_true, ↓reduceIte, simulateQ_map]
      rw [← ffsE_exec C (QueryImpl.restrictRight (spec₁ := aux) (spec₂ := specC) implF) samp
        (fun σ t q => hsamp σ t q), Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => ?_)
      rcases r with _ | r <;> rfl
    · simp only [hc, ↓reduceIte, simulateQ_pure]
  exact := by
    intro ιA aux m _ _ _ _ C _ hR δq implE hE k c
    let : MeasurableSpace (Sig (L + 1)) := ⊤
    have h := dist_canonE implE implE (fun _ => rfl) hE fun q => hE _
    have e : simulateQ canonE ((embedEG L S SP check64).sign aux C δq k c) =
        simulateQ canonE (signTP (aux := aux) (fun j => (δq j : ℝ)) k.1.1.toGood c) := by
      dsimp only [embedEG]
      rw [simulateQ_liftC]
      unfold signEG signTP
      by_cases hc : ∀ i, |c i| < 12289
      · simp only [hc, implies_true, ↓reduceIte, simulateQ_map]
        refine (sameQ_ffsE_ffsT C hR _ _ _ k.1.1.toGood.2.close.inRange _ _ _ _).map_eq _ _
          fun r s hrs => ?_
        rcases r with _ | r
        · exact absurd hrs (by simp)
        · obtain rfl : r.1 = s := Option.some.inj hrs
          rfl
      · simp only [hc, ↓reduceIte, simulateQ_pure]
    refine (distEq_simulateQ implE _ h _).trans (Eq.trans ?_ (distEq_simulateQ implE _ h _).symm)
    rw [← QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := fun t => simulateQ implE (canonE t))
      (fun _ => rfl), ← QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := fun t => simulateQ implE (canonE t)) (fun _ => rfl), e]
  trace := by
    intro ιA aux C δq k c
    dsimp only [embedEG]
    exact follows_liftC (signEG C δq k c) _ [] fun _ => rfl
  calls := by
    intro C δq k c h q hq
    dsimp only [embedEG] at hq
    have := nextOf_length (signEG C δq k c) _ (signE_pathNG C δq k c) h q hq
    have : h.length + 1 ≤ 2 ^ (L + 2) := by exact_mod_cast this
    exact (Nat.lt_of_succ_le this).trans_le hN

end Size

/-! ## The call embedding at Falcon-1024 -/

variable {check64 : Check64}

/-- The stored tree of a `Key64` and its true tree meet `LeafRel` (`check1024`'s `Close`). -/
theorem leafRel_key64 {C : Choices} {δq : ℕ → ℚ} (k : Key64 C.x C.xn δq check64) :
    LeafRel (storeC C.x C.xn k.raw σ1024q) (KeyBP.trueTree σ1024 k.1.1.toGood.1) :=
  leafRel_keyG (S := params1024) (SP := falcon1024S) k

/-- **One signing attempt on both trees** at Falcon-1024 (`signEG` at `L = 9`, `params1024`,
`falcon1024S`): `pure none` unless `|cᵢ| < q`; else `ffsE` on the stored tree `storeC … σ1024q`
at the executable target `targetX` and on the true tree at the exact target `t0E`, `t1E`. -/
noncomputable def signE (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64)
    (c : ZPoly 10) : OracleComp specC (Sig 10) :=
  signEG (L := 9) (S := params1024) (SP := falcon1024S) C δq k c

variable (check64) in
/-- **The call embedding** at Falcon-1024: `embedEG` at `L = 9`, `params1024`, `falcon1024S`. -/
noncomputable def embedE : CallEmbed64 check64 :=
  (embedEG 9 params1024 falcon1024S check64).to1024

/-- The `next` of a call embedding at `L = 9` as a Falcon-1024 one. -/
theorem CallEmbedG.to1024_next (E : CallEmbedG 9 params1024 falcon1024S check64) :
    E.to1024.next = E.next := rfl

theorem embedE_next_eq :
    (embedE check64).next = (embedEG 9 params1024 falcon1024S check64).next :=
  CallEmbedG.to1024_next (embedEG 9 params1024 falcon1024S check64)

theorem embedE_toG : (embedE check64).toG = embedEG 9 params1024 falcon1024S check64 := by
  rw [embedE, CallEmbedG.to1024_toG]

theorem signE_pathN (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) :
    PathSum (fun _ => 1) (signE C δq k c) 2048 :=
  (signE_pathNG (S := params1024) (SP := falcon1024S) C δq k c).weaken (by norm_num)

/-- **The call embedding meets its specifying hypotheses.** -/
theorem embedE_spec : CallEmbedSpec.{u} check64 (embedE check64) := by
  rw [callEmbedSpec_eq, embedE_toG]
  exact embedE_specG (by norm_num)

end FalconPrecision.Q64
