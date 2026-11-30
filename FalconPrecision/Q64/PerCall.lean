/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Target

/-! # Per-call Rényi MGF bounds of `theorem2`

`theorem2`'s two per-call bounds (`FalconGame.theorem2`, inline there), as lemmas.
`renyiMGF_scale_le`: the σ hop, `M_a(D_{σ̄,t} ‖ D_{σ,t}) ≤ exp(a(a+1)K/2·(1/σ̄² − 1/σ²)²)`,
`K = (1/2 + 2⁻¹⁹)/τlo²`, under `theorem2`'s leaf conditions at order `a`;
`renyiMGF_scale_callP`: at a `Falcon.CallP` for `a ≤ 1023` (`CallP.hleaf1023`, `τlo = 3/10`).
`renyiMGF_shift_le`: the centre hop, `M_a(D_{σ̄,t̄} ‖ D_{σ̄,t}) ≤ exp((a − 1)·κ₂·(t̄ − t)²)` for
`σ̄ ≥ σlo ≥ 1.277`; `renyiMGF_shift_callP`: the same at a call with `σ̄ ∈ [σlo, σ̄max]`, in the stop
rule's weight `(t̄ − t)²/σ̄²`. `sq_inv_sub_le`: `|σ̄/σ − 1| ≤ D` and `σ ≥ 1.2778` give
`(1/σ̄² − 1/σ²)² ≤ ((10000/12778)²(1/(1 − D)² − 1))²`, the per-call term of `s1Att D`. -/

@[expose] public section

open MeasureTheory InformationTheory LatticeCrypto
open scoped ENNReal

namespace FalconPrecision.Q64

/-- **The σ hop per call** (`theorem2`'s first hop). -/
theorem renyiMGF_scale_le (σ σbar t a τlo : ℝ) (hσ : 0 < σ) (hσbar : 0 < σbar) (ha : 1 < a)
    (hτlo : 1 / 4 ≤ τlo)
    (hleaf : τlo ≤ 1 / σ ^ 2 ∧ 1 / σ ^ 2 ≤ (1000 / 1277) ^ 2 ∧
      τlo ≤ 1 / σ ^ 2 + a * (1 / σbar ^ 2 - 1 / σ ^ 2) ∧
      1 / σ ^ 2 + a * (1 / σbar ^ 2 - 1 / σ ^ 2) ≤ (1000 / 1277) ^ 2) :
    renyiMGF a (discreteGaussianMeasure σbar t) (discreteGaussianMeasure σ t) ≤
      ENNReal.ofReal (Real.exp (a * (a + 1) * ((1 / 2 + 1 / 2 ^ 19) / τlo ^ 2) / 2 *
        (1 / σbar ^ 2 - 1 / σ ^ 2) ^ 2)) := by
  refine (FalconGame.renyiMGF_le_of_renyiDiv_le ha
    (NumK.renyiDiv_scale_le_falcon σ σbar t a τlo hσ hσbar ha hτlo ⟨hleaf.1, hleaf.2.1⟩
      hleaf.2.2)).trans (le_of_eq ?_)
  have : a - 1 ≠ 0 := by linarith
  congr 2
  field_simp

/-- **The σ hop at a SamplerZ call**, orders `1 < a ≤ 1023`. -/
theorem renyiMGF_scale_callP (q : Falcon.CallP) {a : ℝ} (ha : 1 < a) (ha' : a ≤ 1023) :
    renyiMGF a (discreteGaussianMeasure q.σbar q.t) (discreteGaussianMeasure q.σ q.t) ≤
      ENNReal.ofReal (Real.exp (a * (a + 1) * ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) / 2 *
        (1 / q.σbar ^ 2 - 1 / q.σ ^ 2) ^ 2)) :=
  renyiMGF_scale_le _ _ _ _ _ (by linarith [q.hσ.1]) q.hσbar ha (by norm_num)
    (q.hleaf1023 a (by linarith) ha')

/-- **The centre hop per call** (`theorem2`'s second hop). -/
theorem renyiMGF_shift_le (σlo σbar t tbar a : ℝ) (hσlo : 1277 / 1000 ≤ σlo) (hσbar : σlo ≤ σbar)
    (ha : 1 < a) :
    renyiMGF a (discreteGaussianMeasure σbar tbar) (discreteGaussianMeasure σbar t) ≤
      ENNReal.ofReal (Real.exp ((a - 1) * (κ₂ a σlo * (tbar - t) ^ 2))) := by
  have hσlo0 : 0 < σlo := lt_of_lt_of_le (by norm_num) hσlo
  have hσbar0 : 0 < σbar := lt_of_lt_of_le hσlo0 hσbar
  have hT := NumTail.falcon_tail σbar (hσlo.trans hσbar)
  have h := Lemma4.renyiDiv_shift_le σbar t (tbar - t) a hσbar0 ha hT.1
  rw [add_sub_cancel] at h
  refine (FalconGame.renyiMGF_le_of_renyiDiv_le ha h).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by linarith))))
  have hσ2 : σlo ^ 2 ≤ σbar ^ 2 := pow_le_pow_left₀ hσlo0.le hσbar 2
  have hd : 0 < 2 * (a - 1) := by linarith
  have h1 : a * (tbar - t) ^ 2 / (2 * σbar ^ 2) ≤ a * (tbar - t) ^ 2 / (2 * σlo ^ 2) := by
    gcongr
  have h2 : a * (a + 1) * (tbar - t) ^ 2 * ThetaTail.M σbar / (2 * (a - 1)) ≤
      a * (a + 1) * (tbar - t) ^ 2 * (1 / 2 ^ 30) / (2 * (a - 1)) := by
    have : 0 ≤ a * (a + 1) * (tbar - t) ^ 2 := by positivity
    gcongr
    exact hT.2
  have e : κ₂ a σlo * (tbar - t) ^ 2 = a * (tbar - t) ^ 2 / (2 * σlo ^ 2) +
      a * (a + 1) * (tbar - t) ^ 2 * (1 / 2 ^ 30) / (2 * (a - 1)) := by
    unfold κ₂; ring
  rw [e]
  linarith

/-- **The centre hop at a SamplerZ call** with a stored leaf in `[σlo, σ̄max]`, in the stop
rule's weight: `M_a(D_{σ̄,t̄} ‖ D_{σ̄,t}) ≤ exp((a − 1)·κ₂·σ̄max²·(t̄ − t)²/σ̄²)`. -/
theorem renyiMGF_shift_callP {σlo σmax a : ℝ} (hσlo : 1277 / 1000 ≤ σlo) (ha : 1 < a)
    (q : Falcon.CallP) (ht : σlo ≤ q.σbar ∧ q.σbar ≤ σmax) :
    renyiMGF a (discreteGaussianMeasure q.σbar q.tbar) (discreteGaussianMeasure q.σbar q.t) ≤
      ENNReal.ofReal (Real.exp ((a - 1) * κ₂ a σlo * σmax ^ 2 *
        ((q.tbar - q.t) ^ 2 / q.σbar ^ 2))) := by
  have hκ : 0 ≤ κ₂ a σlo := by
    unfold κ₂
    exact add_nonneg (div_nonneg (by linarith) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
        (by linarith))
  refine (renyiMGF_shift_le σlo q.σbar q.t q.tbar a hσlo ht.1 ha).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hσ0 : 0 < q.σbar := q.hσbar
  have h1 : (q.tbar - q.t) ^ 2 ≤ σmax ^ 2 * ((q.tbar - q.t) ^ 2 / q.σbar ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ0.le ht.2 2) (sq_nonneg _)
  calc (a - 1) * (κ₂ a σlo * (q.tbar - q.t) ^ 2)
      ≤ (a - 1) * (κ₂ a σlo * (σmax ^ 2 * ((q.tbar - q.t) ^ 2 / q.σbar ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hκ) (by linarith)
    _ = (a - 1) * κ₂ a σlo * σmax ^ 2 * ((q.tbar - q.t) ^ 2 / q.σbar ^ 2) := by ring

/-- **The per-call term of `s1Att`.** -/
theorem sq_inv_sub_le (σ σbar D : ℝ) (hD0 : 0 ≤ D) (hD1 : D < 1) (hσ : 12778 / 10000 ≤ σ)
    (hσbar : 0 < σbar) (h : |σbar / σ - 1| ≤ D) :
    (1 / σbar ^ 2 - 1 / σ ^ 2) ^ 2 ≤ ((10000 / 12778) ^ 2 * (1 / (1 - D) ^ 2 - 1)) ^ 2 := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hlo : (1 - D) * σ ≤ σbar := by
    have := (le_div_iff₀ hσ0).1 (by linarith : 1 - D ≤ σbar / σ); linarith
  have hhi : σbar ≤ (1 + D) * σ := by
    have := (div_le_iff₀ hσ0).1 (by linarith : σbar / σ ≤ 1 + D); linarith
  have hD' : 0 < 1 - D := by linarith
  set u : ℝ := 1 / σ ^ 2 with hu
  set X : ℝ := 1 / (1 - D) ^ 2 - 1 with hX
  have hu0 : 0 < u := by positivity
  have huU : u ≤ (10000 / 12778) ^ 2 := by
    have : (12778 / 10000 : ℝ) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by norm_num) hσ 2
    rw [hu, div_le_iff₀ (by positivity)]
    nlinarith [this]
  have hX2 : 2 * D ≤ X := by
    have : 1 + 2 * D ≤ 1 / (1 - D) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hD' 2)]
      nlinarith [mul_nonneg (mul_nonneg hD0 hD0) hD'.le]
    rw [hX]; linarith
  have hv1 : 1 / σbar ^ 2 ≤ u * (1 / (1 - D) ^ 2) :=
    calc 1 / σbar ^ 2 ≤ 1 / ((1 - D) * σ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
      _ = u * (1 / (1 - D) ^ 2) := by rw [hu]; field_simp
  have hv2 : u * (1 / (1 + D) ^ 2) ≤ 1 / σbar ^ 2 :=
    calc u * (1 / (1 + D) ^ 2) = 1 / ((1 + D) * σ) ^ 2 := by rw [hu]; field_simp
      _ ≤ 1 / σbar ^ 2 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ hσbar.le hhi 2)
  have hw : 1 - 1 / (1 + D) ^ 2 ≤ 2 * D := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hD0 (mul_nonneg hD0 hD0)]
  have hX0 : 0 ≤ X := by linarith
  have hb1 : 1 / σbar ^ 2 - u ≤ u * X := by rw [hX, mul_sub, mul_one]; linarith [hv1]
  have hb2 : u - 1 / σbar ^ 2 ≤ u * X := by
    have := mul_le_mul_of_nonneg_left (hw.trans hX2) hu0.le
    rw [mul_sub, mul_one] at this
    linarith [hv2]
  have hUX : u * X ≤ (10000 / 12778) ^ 2 * X := mul_le_mul_of_nonneg_right huU hX0
  exact sq_le_sq' (by linarith) (by linarith)

end FalconPrecision.Q64
