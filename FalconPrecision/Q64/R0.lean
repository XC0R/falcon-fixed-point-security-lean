/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.SamplerHS
public import FalconPrecision.Q64.TargetG

/-! # `R0`: `HS` and `HBudget`'s first conjunct give `H0`

`pathSum_embed64`: an experiment on `Key64`s and its embedding make the same number of signing
attempts. `lawZ_sum_one`, `samplerZ_univ`: SamplerZ with shift rejection is a probability measure
in range (the fuel cut included). `eps_nonneg_of_HS`: `HS` forces `ε_S ≥ 0`. `sampler_hopEps`:
along executions with at most `N` SamplerZ calls, SamplerZ against an ideal sampler at
`exp(N·ε)`. `thresh_general`: the threshold step for every `θ ≥ θ₀`, order `a > 1` and `R > 0`.
`r0 : R0 …` for every value of every parameter.

At every floor or SamplerZ range: `eps_nonneg_of_HSG`, `sampler_hopEpsG`; the Falcon-512 `R0` is
`r0_512` (`Q64.R0_512`). -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory InformationTheory LatticeCrypto FalconPrecision.RenyiPath
  FalconPrecision.Errors.HopB FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- **Embedding keeps the attempt count.** -/
theorem pathSum_embed64 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) {α : Type}
    {oe : OracleComp (specK64 P n aux δq check64) α} {K : ℝ}
    (h : PathSum (wK64 P n δq check64) oe K) :
    PathSum (wKS1024 P n δq) (embed64 P n δq check64 oe) K := by
  have h1 := pathSum_simulateQ_impl (embed64Impl P n δq check64) (w := wKS1024 P n δq) (c := 1)
    zero_le_one (fun t => by
      rcases t with x | kc <;> exact pathSum_query _ (by simp [wKS1024, wK64])) h
  rwa [one_mul] at h1

/-- **SamplerZ's law sums to one** (shift rejection, `σ̄` in range, the fuel cut included). -/
theorem lawZ_sum_one {sm : ℚ} (hsm : SminOk sm) (S : SampChoices) (hS : S.shiftRej = true)
    (σ t : Fx 64) (hσ : inRangeB (sampS sm) σ = true) :
    ∑' y, ENNReal.ofReal (lawZ (sampS sm) S σ t y) = 1 := by
  have h0 := (lawZ_closeP hsm S hS σ t hσ).1
  obtain ⟨hσb, hr0, hr1⟩ := sampIn_bounds hσ t
  set s := t.toInt .floor
  set r := t.toRat - s
  set A := accZ (sampS sm) S σ.toRat r with hAd
  obtain ⟨hAlo, -⟩ := accZ_boundsP hsm S hS hσb.1 hσb.2 hr0 hr1 s
  obtain ⟨hAs1, -, -, -⟩ := AsZP_mem hsm S hσb.1 hσb.2 s r
  have hA0 : (0 : ℝ) < A := by rw [hAd]; nlinarith
  have hlaw : ∀ y, lawZ (sampS sm) S σ t y = (if y = s then (1 - A) ^ 128 else 0) +
      (1 - (1 - A) ^ 128) / A * wZz (sampS sm) S σ.toRat r (y - s) := fun y => rfl
  set F := candC.image fun p : ℕ × Bool => s + zOf p.1 p.2
  have hF : ∀ y ∉ F, lawZ (sampS sm) S σ t y = 0 := fun y hy => by
    have hys : y ≠ s := fun h => hy (Finset.mem_image.2 ⟨(0, false), by simp [candC], by
      simp [zOf, h]⟩)
    rw [hlaw, wZz_outP sm S σ.toRat r (not_mem_candC hy)]
    simp [hys]
  rw [tsum_eq_sum (s := F) fun y hy => by rw [hF y hy]; simp,
    ← ENNReal.ofReal_sum_of_nonneg fun y _ => by exact_mod_cast h0 y, Finset.sum_image
      (candC_inj s), ← ENNReal.ofReal_one]
  congr 1
  have hsum : ∀ p : ℕ × Bool, (lawZ (sampS sm) S σ t (s + zOf p.1 p.2) : ℝ) =
      (if p = (0, false) then ((1 - A) ^ 128 : ℝ) else 0) +
        (1 - (1 - A) ^ 128) / A * (wZ (sampS sm) S σ.toRat r p.1 p.2 : ℝ) := fun p => by
    rw [hlaw, add_sub_cancel_left, wZz_zOf]
    simp only [add_zOf_eq_self]
    push_cast
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun p _ => hsum p, Finset.sum_add_distrib,
    Finset.sum_ite_eq' candC (0, false) (fun _ => ((1 - A) ^ 128 : ℝ)), ← Finset.mul_sum,
    ← accZ_candCP sm S σ.toRat r]
  simp only [candC, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
    Nat.ofNat_pos, ↓reduceIte]
  field_simp
  ring

/-- **SamplerZ is a probability measure** in range (shift rejection). -/
theorem samplerZ_univ {m : Type → Type*} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] {sm : ℚ} (hsm : SminOk sm) (S : SampChoices)
    (hS : S.shiftRej = true) (ub : ℕ → m ℕ) (hub : UnifBits ub) (σ t : Fx 64)
    (hσ : inRangeB (sampS sm) σ = true) : 𝒟[samplerZ (sampS sm) S ub σ t] Set.univ = 1 := by
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ]
  simp_rw [samplerZ_law (sampS sm) S (tab_okB _) ub hub σ t]
  exact lawZ_sum_one hsm S hS σ t hσ

/-- **`HS` at `sampS sm` forces `ε_S ≥ 0`**: SamplerZ and `D_{σ̄,t̄}` are probability measures, so
`R_a ≥ 1`. -/
theorem eps_nonneg_of_HSG {sm : ℚ} (hsm : SminOk sm) {aS εS : BaseBits → ℝ}
    (hHS : HSG.{u} (sampS sm) aS εS) {m : Type → Type u}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (SC : SampChoices) (hS : SC.shiftRej = true) (ub : ℕ → m ℕ) (hub : UnifBits ub)
    (ha : 1 < aS SC.base) : 0 ≤ εS SC.base := by
  set σ₀ : Fx 64 := ⟨3 * 2 ^ 63⟩
  set t₀ : Fx 64 := ⟨0⟩
  have hin : inRangeB (sampS sm) σ₀ = true := by
    have h2 := hsm.2
    simp only [inRangeB, Bool.and_eq_true, σ₀, Fx.toRat]
    norm_num [sampS, falcon512S]
    linarith
  have h := hHS SC hS ub hub σ₀ t₀ hin
  have hσ0 : 0 < σ₀.toReal := sampS_σ_pos hsm hin
  have := isProbabilityMeasure_discreteGaussianMeasure σ₀.toReal t₀.toReal hσ0
  have hR := measure_rpow_div_renyiDiv_le ha 𝒟[samplerZ (sampS sm) SC ub σ₀ t₀]
    (discreteGaussianMeasure σ₀.toReal t₀.toReal) MeasurableSet.univ
  rw [samplerZ_univ hsm SC hS ub hub σ₀ t₀ hin, ENNReal.one_rpow, measure_univ, one_div,
    ENNReal.inv_le_one] at hR
  have h1 := hR.trans h
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
  exact Real.one_le_exp_iff.1 h1

/-- **`HS` forces `ε_S ≥ 0`**: SamplerZ and `D_{σ̄,t̄}` are probability measures, so `R_a ≥ 1`. -/
theorem eps_nonneg_of_HS {aS εS : BaseBits → ℝ} (hHS : HS.{u} aS εS) {m : Type → Type u}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (SC : SampChoices) (hS : SC.shiftRej = true) (ub : ℕ → m ℕ) (hub : UnifBits ub)
    (ha : 1 < aS SC.base) : 0 ≤ εS SC.base :=
  eps_nonneg_of_HSG sminOk1024 hHS SC hS ub hub ha

section Hop

variable [∀ t, Countable (aux t)] {m : Type → Type*} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m]

/-- **The sampler hop** at the SamplerZ parameters `SP` from a per-call bound `R_a ≤ exp ε`
(`ε ≥ 0`): along executions with at most `N` SamplerZ calls, SamplerZ against an ideal sampler
`sampI` at `exp(N·ε)`. -/
theorem sampler_hopEpsG (SP : SampParams) {a ε : ℝ} (ha : 1 < a) (hε : 0 ≤ ε) (S : SampChoices)
    (implA : QueryImpl aux m) (ub : ℕ → m ℕ) (sampI : Fx 64 → Fx 64 → m ℤ)
    (hZ : ∀ σ t, inRangeB SP σ = true →
      renyiDiv a 𝒟[samplerZ SP S ub σ t] (discreteGaussianMeasure σ.toReal t.toReal) ≤
        ENNReal.ofReal (Real.exp ε))
    (hI : ∀ σ t, inRangeB SP σ = true →
      𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal)
    {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oz : OracleComp (specZP SP aux) α) {N : ℝ}
    (hN : PathSum (Sum.elim (fun _ => 0) fun _ => 1) oz N) {s : Set α} (hs : MeasurableSet s) :
    𝒟[simulateQ (implZP SP implA (samplerZ SP S ub)) oz] s ^ (a / (a - 1)) /
        ENNReal.ofReal (Real.exp (N * ε)) ≤
      𝒟[simulateQ (implZP SP implA sampI) oz] s := by
  have hM := renyiMGF_simulateQ_le_path ha (implZP SP implA (samplerZ SP S ub))
    (implZP SP implA sampI) (c := (a - 1) * ε) (mul_nonneg (by linarith) hε) _
    (fun x => by
      cases x with
      | inl x => exact FalconGame.aux_le ha implA _ _ (fun _ => rfl) (fun _ => rfl) _ _ x
      | inr p =>
        refine le_of_le_of_eq ?_ (by rw [Sum.elim_inr, mul_one])
        change renyiMGF a 𝒟[samplerZ SP S ub p.1.1 p.1.2] 𝒟[sampI p.1.1 p.1.2] ≤ _
        rw [hI _ _ p.2]
        exact FalconGame.renyiMGF_le_of_renyiDiv_le ha (hZ _ _ p.2)) hN
  refine le_trans ?_ (measure_rpow_div_renyiDiv_le ha
    𝒟[simulateQ (implZP SP implA (samplerZ SP S ub)) oz]
    𝒟[simulateQ (implZP SP implA sampI) oz] hs)
  refine ENNReal.div_le_div_left ?_ _
  rw [renyiDiv_eq_rpow ha]
  refine (ENNReal.rpow_le_rpow hM (inv_nonneg.2 (by linarith))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  have ham : a - 1 ≠ 0 := by linarith
  congr 2
  field_simp

/-- **The sampler hop** from a per-call bound `R_a ≤ exp ε` (`ε ≥ 0`): along executions with at
most `N` SamplerZ calls, SamplerZ against an ideal sampler `sampI` at `exp(N·ε)`. -/
theorem sampler_hopEps {a ε : ℝ} (ha : 1 < a) (hε : 0 ≤ ε) (S : SampChoices)
    (implA : QueryImpl aux m) (ub : ℕ → m ℕ) (sampI : Fx 64 → Fx 64 → m ℤ)
    (hZ : ∀ σ t, inRangeB falcon1024S σ = true →
      renyiDiv a 𝒟[samplerZ falcon1024S S ub σ t] (discreteGaussianMeasure σ.toReal t.toReal) ≤
        ENNReal.ofReal (Real.exp ε))
    (hI : ∀ σ t, inRangeB falcon1024S σ = true →
      𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal)
    {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oz : OracleComp (specZP falcon1024S aux) α) {N : ℝ}
    (hN : PathSum (Sum.elim (fun _ => 0) fun _ => 1) oz N) {s : Set α} (hs : MeasurableSet s) :
    𝒟[simulateQ (implZP falcon1024S implA (samplerZ falcon1024S S ub)) oz] s ^ (a / (a - 1)) /
        ENNReal.ofReal (Real.exp (N * ε)) ≤
      𝒟[simulateQ (implZP falcon1024S implA sampI) oz] s :=
  sampler_hopEpsG falcon1024S ha hε S implA ub sampI hZ hI oz hN hs

end Hop

/-- **The threshold step** (arithmetic): with `x^(a/(a-1))/R ≤ y`, every `θ ≥ θ₀` and
`c_S ≥ (R·θ₀^(-1/(a-1)))^((a-1)/a)`, success `> c_S·θ` before is success `> θ` after. -/
theorem thresh_general (θ : ℝ≥0∞) {a θ₀ R : ℝ} (ha : 1 < a) (hθ₀ : 0 < θ₀) (hR : 0 < R)
    {cS x y : ℝ≥0∞} (hc : ENNReal.ofReal ((R * θ₀ ^ (-1 / (a - 1))) ^ ((a - 1) / a)) ≤ cS)
    (hθ : ENNReal.ofReal θ₀ ≤ θ) (hxy : x ^ (a / (a - 1)) / ENNReal.ofReal R ≤ y)
    (hx : cS * θ < x) : θ < y := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  set p : ℝ := a / (a - 1) with hp
  have hp0 : 0 < p := div_pos ha0 ha1
  set K : ℝ := (R * θ₀ ^ (-1 / (a - 1))) ^ ((a - 1) / a) with hK
  have hB : 0 < R * θ₀ ^ (-1 / (a - 1)) := mul_pos hR (Real.rpow_pos_of_pos hθ₀ _)
  have hK0 : 0 < K := Real.rpow_pos_of_pos hB _
  have hc0 : cS ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hK0) hc).ne'
  have hθ0 : θ ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hθ₀) hθ).ne'
  have hfin : cS * θ ≠ ⊤ := (hx.trans_le le_top).ne
  have hθt : θ ≠ ⊤ := fun h => hfin (by rw [h, ENNReal.mul_top hc0])
  have hct : cS ≠ ⊤ := fun h => hfin (by rw [h, ENNReal.top_mul hθ0])
  set θr := θ.toReal
  set c := cS.toReal
  have hθr : θ₀ ≤ θr := by
    have := ENNReal.toReal_mono hθt hθ; rwa [ENNReal.toReal_ofReal hθ₀.le] at this
  have hθr0 : 0 < θr := lt_of_lt_of_le hθ₀ hθr
  have hcK : K ≤ c := by
    have := ENNReal.toReal_mono hct hc; rwa [ENNReal.toReal_ofReal hK0.le] at this
  have hKp : K ^ p = R * θ₀ ^ (-1 / (a - 1)) := by
    rw [hK, ← Real.rpow_mul hB.le, show (a - 1) / a * p = 1 by rw [hp]; field_simp,
      Real.rpow_one]
  have hθp : θr ^ p = θr * θr ^ (1 / (a - 1)) := by
    rw [show p = 1 + 1 / (a - 1) by rw [hp]; field_simp; ring, Real.rpow_add hθr0, Real.rpow_one]
  have h01 : θ₀ ^ (-1 / (a - 1)) * θ₀ ^ (1 / (a - 1)) = 1 := by
    rw [← Real.rpow_add hθ₀, show -1 / (a - 1) + 1 / (a - 1) = 0 by ring, Real.rpow_zero]
  have key : R * θr ≤ (c * θr) ^ p := by
    rw [Real.mul_rpow (hK0.le.trans hcK) hθr0.le, hθp]
    have h1 : K ^ p ≤ c ^ p := Real.rpow_le_rpow hK0.le hcK hp0.le
    have h2 : θ₀ ^ (1 / (a - 1)) ≤ θr ^ (1 / (a - 1)) :=
      Real.rpow_le_rpow hθ₀.le hθr (by positivity)
    rw [hKp] at h1
    calc R * θr = R * θ₀ ^ (-1 / (a - 1)) * (θr * θ₀ ^ (1 / (a - 1))) := by
          rw [show R * θ₀ ^ (-1 / (a - 1)) * (θr * θ₀ ^ (1 / (a - 1))) =
            R * θr * (θ₀ ^ (-1 / (a - 1)) * θ₀ ^ (1 / (a - 1))) by ring, h01, mul_one]
      _ ≤ c ^ p * (θr * θr ^ (1 / (a - 1))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hθr0.le) (by positivity)
            (hB.le.trans h1)
  have hE : θ * ENNReal.ofReal R < x ^ p := by
    calc θ * ENNReal.ofReal R = ENNReal.ofReal (R * θr) := by
          rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_toReal hθt, mul_comm]
      _ ≤ ENNReal.ofReal ((c * θr) ^ p) := ENNReal.ofReal_le_ofReal key
      _ = (cS * θ) ^ p := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            ENNReal.ofReal_mul (hK0.le.trans hcK), ENNReal.ofReal_toReal hct,
            ENNReal.ofReal_toReal hθt]
      _ < x ^ p := ENNReal.rpow_lt_rpow hx hp0
  exact ((ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hR).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 hE).trans_le hxy

/-- **`R0`**: `HS` and `HBudget`'s first conjunct give `H0`, for every value of every parameter
(`2048·K ≤ 2⁷⁵` SamplerZ calls along every execution, `ε_S ≥ 0` from `HS`). -/
theorem r0 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ)
    (check64 : Check64) : R0.{u} lam N₀ aS εS cS η₁ Wtail D check64 := by
  intro hHS hB ιA aux _ m _ _ _ _ C hC δq K hK implA sampI hI ub hub α _ _ _ oe hoe s hs θ hθ
    hwin
  obtain ⟨ha2, hcS⟩ := hB.1 C.samp.base
  have ha : 1 < aS C.samp.base := by linarith
  have hε := eps_nonneg_of_HS hHS C.samp hC.shiftRej ub hub ha
  have hN := pathSum_execZ1024 C δq (pathSum_embed64 C.x C.xn δq check64 hoe)
  rw [exec64_eq, exec_factor1024] at hwin ⊢
  have hhop := sampler_hopEps ha hε C.samp implA ub sampI (hHS C.samp hC.shiftRej ub hub) hI _ hN hs
  have hK' : (2048 : ℝ) * K ≤ 2 ^ 75 := by
    have : (K : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hK
    linarith
  have hxy := (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hK' hε))) _).trans hhop
  have hθ' : ENNReal.ofReal ((2 : ℝ) ^ (-((lam : ℝ) - 2))) ≤ θ := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]; exact hθ
  exact thresh_general θ ha (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _) hcS hθ' hxy hwin

end FalconPrecision.Q64
