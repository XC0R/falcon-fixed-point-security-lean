/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Target

/-! # The restricted Rényi MGF of a stopped run

The stop rule `stopImpl y` with budget `W` charges a SamplerZ call `q` the weight
`stopW (.inr q) = (t̄ − t)²/σ̄²` and an auxiliary query `0` (`stopW`). `tsum_stopRun_le`: if every
query `t` that `oa` makes satisfies `G` (`AllQueriesSatisfy`) and every `t` in `G` has
`M_a(implF t ‖ implM t) ≤ exp(c·stopW t)`, the non-stopped outputs of the stopped run under
`implF` (law `P`) against `oa` under `implM` (law `Q`) have `Σₓ P{some x}^a·Q{x}^(1−a) ≤ exp(c·W)`:
the chain rule (`RenyiHybrid.renyiMGF_bind_le`) along the stopped run, whose path sum is at most
`W` by construction. `renyiMGF_stopRun_le`: the same as a Rényi MGF of `P` pulled back along
`some`. `stopRun_none_le_of_potential`: along a computation following a call sequence, the
stopping probability is at most any potential on histories that is at least `1` where the budget
stops a call and does not increase in mean over one answer. -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory InformationTheory
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- The stop rule's weight: `(t̄ − t)²/σ̄²` per SamplerZ call, `0` per auxiliary query. -/
noncomputable def stopW : ιA ⊕ Falcon.CallP → ℝ :=
  Sum.elim (fun _ => 0) fun q => (q.tbar - q.t) ^ 2 / q.σbar ^ 2

/-- A stopped run of `pure x` returns `x`. -/
theorem stopRun_pure {α : Type} (W y : ℝ) (x : α) :
    stopRun (aux := aux) W y (pure x) = pure (some x) := by
  simp [stopRun]

/-- An auxiliary query passes through the stop rule. -/
theorem stopRun_inl {α : Type} (W y : ℝ) (x : ιA)
    (k : (FalconGame.spec aux Falcon.CallP).Range (.inl x) →
      OracleComp (FalconGame.spec aux Falcon.CallP) α) :
    stopRun W y (liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) (.inl x)) >>=
        k) =
      liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) (.inl x)) >>= fun u =>
        stopRun W y (k u) := rfl

/-- A query lifted into the stop rule's monad keeps the state. -/
theorem run_liftM_query (S : ℝ) (t : ιA ⊕ Falcon.CallP) :
    ((liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) t) :
      StateT ℝ (OptionT (OracleComp (FalconGame.spec aux Falcon.CallP))) _).run S).run =
      liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) t) >>= fun u =>
        pure (some (u, S)) := rfl

/-- A SamplerZ call under the stop rule: stop when the budget is below its weight; else make the
call, stop when the answer leaves the box, else go on with the remaining budget. -/
theorem stopRun_inr {α : Type} (W y : ℝ) (q : Falcon.CallP)
    (k : (FalconGame.spec aux Falcon.CallP).Range (.inr q) →
      OracleComp (FalconGame.spec aux Falcon.CallP) α) :
    stopRun W y (liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) (.inr q)) >>=
        k) =
      if W < stopW (ιA := ιA) (.inr q) then pure none else
        liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) (.inr q)) >>= fun z =>
          if y ≤ |((show ℤ from z) : ℝ) - q.tbar| then pure none else
            stopRun (W - stopW (ιA := ιA) (.inr q)) y (k z) := by
  rw [stopRun, simulateQ_bind, simulateQ_spec_query]
  simp only [stopImpl, stopW, Sum.elim_inr]
  by_cases h : W < (q.tbar - q.t) ^ 2 / q.σbar ^ 2
  · simp only [bind_assoc, StateT.run_bind, StateT.run_get, pure_bind, h,
      ↓reduceIte, StateT.run_failure, failure_bind, OptionT.run_failure, map_pure,
      Option.map_none]
  · simp only [bind_assoc, StateT.run_bind, StateT.run_get, pure_bind, h,
      ↓reduceIte, StateT.run_set, OptionT.run_bind, Option.elimM, map_bind]
    erw [run_liftM_query]
    simp only [Sum.elim_inr, bind_pure_comp, bind_map_left, Option.elim_some, map_bind]
    congr 1
    funext z
    split_ifs
    · simp only [StateT.run_failure, OptionT.run_failure, pure_bind, Option.elim_none, map_pure,
        Option.map_none]
    · simp only [StateT.run_pure, OptionT.run_pure, pure_bind, Option.elim_some, stopRun]

variable {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m]

/-- The pullback along `some` of a law on `Option α` (discrete), at a point. -/
theorem comap_some_singleton {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ρ : @Measure (Option α) ⊤) (x : α) :
    (@Measure.comap α (Option α) _ ⊤ some ρ) {x} = ρ {some x} := by
  rw [Measure.comap_apply _ (Option.some_injective α)
    (fun _ _ => MeasurableSpace.measurableSet_top) ρ (measurableSet_singleton x),
    Set.image_singleton]

/-- The pullback along `some` has at most the total mass. -/
theorem comap_some_univ_le {α : Type} [MeasurableSpace α] (ρ : @Measure (Option α) ⊤) :
    (@Measure.comap α (Option α) _ ⊤ some ρ) Set.univ ≤ ρ Set.univ := by
  rw [Measure.comap_apply _ (Option.some_injective α)
    (fun _ _ => MeasurableSpace.measurableSet_top) ρ MeasurableSet.univ]
  exact measure_mono (Set.subset_univ _)

/-- The pullback along `some` of `δ_none` is `0`. -/
theorem comap_some_dirac_none {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] :
    (@Measure.comap α (Option α) _ ⊤ some (@Measure.dirac (Option α) ⊤ none)) = 0 := by
  refine Measure.ext_of_singleton fun z => ?_
  rw [comap_some_singleton, @Measure.dirac_apply' _ ⊤ _ _ trivial]
  simp

/-- The pullback along `some` of `δ_{some x}` is `δ_x`. -/
theorem comap_some_dirac_some {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (x : α) :
    (@Measure.comap α (Option α) _ ⊤ some (@Measure.dirac (Option α) ⊤ (some x))) =
      Measure.dirac x := by
  refine Measure.ext_of_singleton fun z => ?_
  rw [comap_some_singleton, @Measure.dirac_apply' _ ⊤ _ _ trivial,
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  by_cases hz : x = z <;> simp [Set.indicator, hz]

/-- The zero measure has Rényi MGF `0`. -/
theorem renyiMGF_zero_left {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {a : ℝ} (ha : 1 < a) (ν : Measure α) [IsFiniteMeasure ν] :
    renyiMGF a 0 ν = 0 := by
  rw [RenyiHybrid.renyiMGF_eq_tsum ha]
  simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < a)]

omit [LawfulMonad m] in
/-- **The chain rule for the non-stopped part, one step.** -/
theorem renyiMGF_comap_bind_le {β α : Type} [Countable β] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {a : ℝ} (ha : 1 < a) (mf mm : m β) (g : β → m (Option α))
    (h : β → m α) {B : ℝ≥0∞}
    (hB : ∀ u, renyiMGF a (@Measure.comap α (Option α) _ ⊤ some
      (@evalDist m _ (Option α) ⊤ (g u))) 𝒟[h u] ≤ B) :
    renyiMGF a (@Measure.comap α (Option α) _ ⊤ some (@evalDist m _ (Option α) ⊤ (mf >>= g)))
        𝒟[mm >>= h] ≤
      @renyiMGF β ⊤ a (@evalDist m _ β ⊤ mf) (@evalDist m _ β ⊤ mm) * B := by
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace (Option α) := ⊤
  have : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
  have e : (@Measure.comap α (Option α) _ ⊤ some (@evalDist m _ (Option α) ⊤ (mf >>= g))) =
      (𝒟[mf]).bind fun u => @Measure.comap α (Option α) _ ⊤ some
        (@evalDist m _ (Option α) ⊤ (g u)) := by
    have : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩
    refine Measure.ext_of_singleton fun x => ?_
    rw [comap_some_singleton, evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton _) Measurable.of_discrete.aemeasurable,
      Measure.bind_apply (measurableSet_singleton _) Measurable.of_discrete.aemeasurable]
    simp_rw [comap_some_singleton]
  rw [e, evalDist_bind_of_discrete]
  exact RenyiHybrid.renyiMGF_bind_le ha _ _ _ _
    (fun _ => (comap_some_univ_le _).trans (evalDist_apply_univ_le_one _))
    (fun _ => evalDist_apply_univ_le_one _) hB

/-- **The stopping probability under a potential.** Along a computation following `nx`, with call
laws `μ q`: if on histories meeting `I` the potential `Φ` is at least `1` where the budget stops
the next call, and otherwise at least the mean over one answer of `Φ` after it (`1` on a box
exit), and in-box answers keep `I` with the budget charged, the stop rule fires with probability
at most `Φ h`. -/
theorem stopRun_none_le_of_potential {nx : List ℤ → Option Falcon.CallP}
    (implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m) (μ : Falcon.CallP → Measure ℤ)
    (hμ : ∀ q, @evalDist m _ ((FalconGame.spec aux Falcon.CallP).Range (.inr q)) ⊤
      (implF (.inr q)) = μ q)
    (y : ℝ) (Φ : List ℤ → ℝ≥0∞) (I : List ℤ → ℝ → Prop)
    (hfire : ∀ h W q, I h W → nx h = some q → W < stopW (ιA := ιA) (.inr q) → 1 ≤ Φ h)
    (hstep : ∀ h W q, I h W → nx h = some q → ¬W < stopW (ιA := ιA) (.inr q) →
      ∫⁻ z, (if y ≤ |(z : ℝ) - q.tbar| then 1 else Φ (h ++ [z])) ∂μ q ≤ Φ h)
    (hinv : ∀ h W q, I h W → nx h = some q → ¬W < stopW (ιA := ιA) (.inr q) → ∀ z : ℤ,
      |(z : ℝ) - q.tbar| < y → I (h ++ [z]) (W - stopW (ιA := ιA) (.inr q)))
    {α : Type} {oa : OracleComp (FalconGame.spec aux Falcon.CallP) α} {h : List ℤ}
    (hf : Follows nx oa h) {W : ℝ} (hI : I h W) :
    @evalDist m _ (Option α) ⊤ (simulateQ implF (stopRun W y oa)) {none} ≤ Φ h := by
  let : MeasurableSpace (Option α) := ⊤
  induction hf generalizing W with
  | pure x h _ =>
    rw [stopRun_pure, simulateQ_pure, evalDist_pure, @Measure.dirac_apply' _ ⊤ _ _ trivial]
    simp
  | query_bind q k h hn _ ih =>
    erw [stopRun_inr]
    split_ifs with hq
    · rw [simulateQ_pure, evalDist_pure, Measure.dirac_apply_of_mem (Set.mem_singleton none)]
      exact hfire h W q hI hn hq
    · let : MeasurableSpace ((FalconGame.spec aux Falcon.CallP).Range (.inr q)) := ⊤
      have : DiscreteMeasurableSpace ((FalconGame.spec aux Falcon.CallP).Range (.inr q)) :=
        ⟨fun _ => trivial⟩
      rw [simulateQ_bind, simulateQ_spec_query, evalDist_bind_of_discrete,
        Measure.bind_apply MeasurableSpace.measurableSet_top Measurable.of_discrete.aemeasurable,
        hμ q]
      refine le_trans (lintegral_mono fun z => ?_) (hstep h W q hI hn hq)
      split_ifs with hz
      · rw [simulateQ_pure, evalDist_pure, Measure.dirac_apply_of_mem (Set.mem_singleton none)]
      · exact ih z (hinv h W q hI hn hq z (not_le.1 hz))

variable [∀ t, Countable (aux t)]

/-- **Stopped-run bound** `exp(c·W)` on the restricted MGF (pulled back along `some`). -/
theorem renyiMGF_stopRun_le {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {a : ℝ} (ha : 1 < a)
    (implF implM : QueryImpl (FalconGame.spec aux Falcon.CallP) m) {c : ℝ} (hc : 0 ≤ c)
    (G : ιA ⊕ Falcon.CallP → Prop)
    (hB : ∀ t, G t →
      @renyiMGF _ ⊤ a (@evalDist m _ ((FalconGame.spec aux Falcon.CallP).Range t) ⊤ (implF t))
        (@evalDist m _ ((FalconGame.spec aux Falcon.CallP).Range t) ⊤ (implM t)) ≤
          ENNReal.ofReal (Real.exp (c * stopW t)))
    (y : ℝ) (oa : OracleComp (FalconGame.spec aux Falcon.CallP) α) (hG : AllQueriesSatisfy oa G)
    {W : ℝ} (hW : 0 ≤ W) :
    renyiMGF a (@Measure.comap α (Option α) _ ⊤ some
        (@evalDist m _ (Option α) ⊤ (simulateQ implF (stopRun W y oa))))
        𝒟[simulateQ implM oa] ≤ ENNReal.ofReal (Real.exp (c * W)) := by
  let : MeasurableSpace (Option α) := ⊤
  induction oa using OracleComp.inductionOn generalizing W with
  | pure x =>
    rw [stopRun_pure, simulateQ_pure, simulateQ_pure, evalDist_pure, evalDist_pure,
      comap_some_dirac_some, renyiMGF_self, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hc hW))
  | query_bind t k ih =>
    obtain ⟨hGt, hGk⟩ := (allQueriesSatisfy_query_bind_iff t k G).1 hG
    have hBt := hB t hGt
    rcases t with x | q
    · rw [stopRun_inl, simulateQ_bind, simulateQ_spec_query, simulateQ_bind,
        simulateQ_spec_query]
      refine (renyiMGF_comap_bind_le ha _ _ _ _ fun u => ih u (hGk u) hW).trans ?_
      simp only [stopW, Sum.elim_inl, mul_zero, Real.exp_zero, ENNReal.ofReal_one] at hBt
      exact (mul_le_mul_of_nonneg_right hBt zero_le).trans_eq (one_mul _)
    · rw [stopRun_inr]
      split_ifs with hq
      · rw [simulateQ_pure, evalDist_pure, comap_some_dirac_none, renyiMGF_zero_left ha]
        exact zero_le
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        refine (renyiMGF_comap_bind_le ha _ _ _ _
          (B := ENNReal.ofReal (Real.exp (c * (W - stopW (ιA := ιA) (.inr q)))))
          fun u => ?_).trans ?_
        · split_ifs
          · rw [simulateQ_pure, evalDist_pure, comap_some_dirac_none, renyiMGF_zero_left ha]
            exact zero_le
          · exact ih u (hGk u) (by linarith)
        · refine (mul_le_mul_of_nonneg_right hBt zero_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring

/-- **Stopped-run bound** on the restricted sum. With `P` the law of the stopped run under `implF`
and `Q` the law of `oa` under `implM`: `Σₓ P{some x}^a·Q{x}^(1−a) ≤ exp(c·W)`. -/
theorem tsum_stopRun_le {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {a : ℝ} (ha : 1 < a)
    (implF implM : QueryImpl (FalconGame.spec aux Falcon.CallP) m) {c : ℝ} (hc : 0 ≤ c)
    (G : ιA ⊕ Falcon.CallP → Prop)
    (hB : ∀ t, G t →
      @renyiMGF _ ⊤ a (@evalDist m _ ((FalconGame.spec aux Falcon.CallP).Range t) ⊤ (implF t))
        (@evalDist m _ ((FalconGame.spec aux Falcon.CallP).Range t) ⊤ (implM t)) ≤
          ENNReal.ofReal (Real.exp (c * stopW t)))
    (y : ℝ) (oa : OracleComp (FalconGame.spec aux Falcon.CallP) α) (hG : AllQueriesSatisfy oa G)
    {W : ℝ} (hW : 0 ≤ W) :
    ∑' x, @evalDist m _ (Option α) ⊤ (simulateQ implF (stopRun W y oa)) {some x} ^ a *
        𝒟[simulateQ implM oa] {x} ^ (1 - a) ≤ ENNReal.ofReal (Real.exp (c * W)) := by
  have h := renyiMGF_stopRun_le ha implF implM hc G hB y oa hG hW
  rw [RenyiHybrid.renyiMGF_eq_tsum ha] at h
  simpa only [comap_some_singleton] using h

end FalconPrecision.Q64
