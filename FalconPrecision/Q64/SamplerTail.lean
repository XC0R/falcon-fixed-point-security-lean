/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SamplerCloseP

/-! # Weights of `D_{σ̄,t̄}` around the SamplerZ candidates, sharp

For `σ̄ ∈ [1.298280334, σmax]`, `t̄ = s + r`, `r ∈ [0, 1)`: `gauss_div_mono`:
`exp(-A/σ̄²)/σ̄ ≤ exp(-A/σmax²)/σmax` for `A ≥ 2`; `pair_weight_le`: the two candidates `s - i`,
`s + i + 1` have mass at most `wQ i`; `mass_candC_sharp`: the `38` candidates have mass at least
`1 - mbarQ` (`mbarQ = 641/2⁹⁰`; both tails as geometric series, the normaliser `Θ ≥ 2.5066·σ̄`);
`exp_kS_le_eu`: `exp(-i²kS) ≤ eu i`. All stored constants are on the `2⁻⁹⁰` grid.

At every floor: `pair_weight_leG` (pair weights `w` checked at a floor `sl`), `compl_candC_sharpG`,
`mass_candC_sharpG` (`σ̄ ∈ [1.277833697, σmax]`, the range of `falcon512S`); `Q64.SamplerHS512` uses
them at Falcon-512. -/

@[expose] public section

open MeasureTheory LatticeCrypto
open scoped ENNReal

namespace FalconPrecision.Exec

/-- Numerators over `2⁹⁰` of upper ends of `exp(-i²kS)`. -/
def euN : List ℕ :=
  [1237940039285380274899124224, 1064583550911517360056696832, 677049118215838714224174462,
   318435065631865108760036708, 110759727334608101762518718, 28490702234272536003743096,
   5419818127217224140866547, 762476663392902661042165, 79328397723307343778180,
   6103670665323207872709, 347307199330971870459, 14614930783800813433, 454820491727743314,
   10467514409939308, 178158847654935, 2242495117090, 20874491296, 143701261, 731587]

/-- Numerators over `2⁹⁰` of the pair weights. -/
def wN : List ℕ :=
  [760809788444504997192930809, 760809788444504997192930809, 258094226042508682303109907,
   114162107625342301911414886, 37546794781626565865197686, 9179977627367656236324724,
   1668091570923515635451468, 225208302062809516533117, 22584019413608714161124,
   1681628423980735418294, 92945381539154483918, 3811995195743783899, 115975160112042116,
   2616572937925803, 43765354198540, 542551244365, 4983745479, 33913851, 170929]

/-- Upper ends of the exponents `x` of the candidates of `i`, as naturals. -/
def nxN : List ℕ :=
  [1, 2, 3, 4, 6, 7, 10, 12, 15, 18, 21, 25, 29, 33, 38, 42, 48, 53, 59]

/-- Upper end of `exp(-i²kS)`. -/
def eu (i : ℕ) : ℚ := euN.getD i 0 / 2 ^ 90

/-- Upper end of the mass of the two candidates of `i`. -/
def wQ (i : ℕ) : ℚ := wN.getD i 0 / 2 ^ 90

/-- Upper end of `x` for the candidates of `i`. -/
def nx (i : ℕ) : ℕ := nxN.getD i 0

/-- Upper end of the mass off the `38` candidates. -/
def mbarQ : ℚ := 641 / 2 ^ 90

/-- The lower constant of the normaliser: `Θ ≥ cTh·σ̄`. -/
def cTh : ℚ := 25066 / 10000 * (1 - 1 / 2 ^ 38)

theorem exp_kS_le_eu {i : ℕ} (hi : i ≤ 18) : Real.exp (-((i ^ 2 : ℕ) * (kS : ℝ))) ≤ eu i := by
  refine (exp_kS_pow_le i).trans ?_
  have h : ((eHi ^ i) ^ i : ℚ) ≤ eu i := by
    interval_cases i <;> norm_num [eu, euN, eHi, eLo, List.getD_cons_succ, List.getD_cons_zero]
  exact_mod_cast h

/-- **`exp(-A/σ²)/σ` is increasing** on `[1.2778, σmax]` for `A ≥ 2`. -/
theorem gauss_div_mono {A σ : ℝ} (hA : 2 ≤ A) (h1 : 12778 / 10000 ≤ σ) (h2 : σ ≤ 18205 / 10000) :
    Real.exp (-(A / σ ^ 2)) / σ ≤ Real.exp (-(A / (18205 / 10000) ^ 2)) / (18205 / 10000) := by
  have hσ0 : 0 < σ := by linarith
  have h3 : 2 * (18205 / 10000 + σ) ≤ A * (18205 / 10000 + σ) :=
    mul_le_mul_of_nonneg_right hA (by linarith)
  have h4 : σ * (18205 / 10000) ^ 2 ≤ 18205 / 10000 * (18205 / 10000) ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have hk : (18205 / 10000 - σ) / σ ≤ A / σ ^ 2 - A / (18205 / 10000) ^ 2 := by
    have e : A / σ ^ 2 - A / (18205 / 10000) ^ 2 - (18205 / 10000 - σ) / σ =
        (18205 / 10000 - σ) * (A * (18205 / 10000 + σ) - σ * (18205 / 10000) ^ 2) /
          (σ ^ 2 * (18205 / 10000) ^ 2) := by
      field_simp; ring
    have : 0 ≤ (18205 / 10000 - σ) * (A * (18205 / 10000 + σ) - σ * (18205 / 10000) ^ 2) /
        (σ ^ 2 * (18205 / 10000) ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have he : Real.exp (-(A / (18205 / 10000) ^ 2)) =
      Real.exp (-(A / σ ^ 2)) * Real.exp (A / σ ^ 2 - A / (18205 / 10000) ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hx : 18205 / 10000 / σ ≤ Real.exp (A / σ ^ 2 - A / (18205 / 10000) ^ 2) := by
    have e : 18205 / 10000 / σ = (18205 / 10000 - σ) / σ + 1 := by field_simp; ring
    rw [e]
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 hk)
  rw [div_le_div_iff₀ hσ0 (by norm_num), he]
  have hE := Real.exp_pos (-(A / σ ^ 2))
  have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hσ0).1 hx) hE.le
  linarith

theorem exp_weight_le {σ x A : ℝ} (hσ : 0 < σ) (h : 2 * A ≤ x ^ 2) :
    Real.exp (-x ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(A / σ ^ 2)) := by
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg σ]

theorem exp_div_kS (x : ℝ) :
    Real.exp (-(x / 2 / (18205 / 10000) ^ 2)) = Real.exp (-(x * (kS : ℝ))) := by
  congr 2; push_cast [kS]; ring

theorem pair_weight_check {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ 18) :
    (((eHi ^ i) ^ i + (eHi ^ i) ^ (i + 1)) / (cTh * (18205 / 10000)) : ℚ) ≤ wQ i := by
  interval_cases i <;> norm_num [wQ, wN, cTh, eHi, eLo, List.getD_cons_succ, List.getD_cons_zero]

theorem pair_weight_check01 {i : ℕ} (hi : i ≤ 1) :
    (2 / (1298280334 / 10 ^ 9 * cTh) : ℚ) ≤ wQ i := by
  interval_cases i <;> norm_num [wQ, wN, cTh, List.getD_cons_succ, List.getD_cons_zero]

/-- **The two candidates of `i`** (at `s - i` and `s + i + 1`) have mass at most `w i`, at
`σ̄ ≥ sl ≥ 1.277833697`, for weights `w` meeting the checks at `sl` (`i ≤ 1`) and `σmax`
(`i ≥ 2`). -/
theorem pair_weight_leG {sl : ℚ} {w : ℕ → ℚ} (hw0 : ∀ i ≤ 1, 2 / (sl * cTh) ≤ w i)
    (hw : ∀ i, 2 ≤ i → i ≤ 18 →
      ((eHi ^ i) ^ i + (eHi ^ i) ^ (i + 1)) / (cTh * (18205 / 10000)) ≤ w i)
    {σ : ℝ} (hsl : 1277833697 / 10 ^ 9 ≤ (sl : ℝ)) (hσ1 : (sl : ℝ) ≤ σ) (hσ2 : σ ≤ 18205 / 10000)
    (s : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {i : ℕ} (hi : i ≤ 18) :
    discreteGaussianPMF σ (s + r) (s + zOf i false) + discreteGaussianPMF σ (s + r) (s + zOf i true)
      ≤ w i := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hΘ, -⟩ := theta_mem (c := (s : ℝ) + r) (by linarith : 1277833697 / 1000000000 ≤ σ)
  set Θ := discreteGaussianSum σ ((s : ℝ) + r)
  have hc : (cTh : ℝ) = 25066 / 10000 * (1 - 1 / 2 ^ 38) := by norm_num [cTh]
  have hΘ' : σ * cTh ≤ Θ := by rw [hc]; linarith
  have hcT : (0 : ℝ) < cTh := by rw [hc]; norm_num
  have hΘ0 : 0 < Θ := lt_of_lt_of_le (mul_pos hσ0 hcT) hΘ'
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  simp only [discreteGaussianPMF, discreteGaussianWeight, zOf, Bool.false_eq_true, ↓reduceIte]
  push_cast
  rw [← add_div]
  rcases le_or_gt i 1 with hi1 | hi2
  · have hW' : (2 : ℝ) / (sl * cTh) ≤ w i := by
      exact_mod_cast (hw0 i hi1)
    calc _ ≤ (2 : ℝ) / Θ := by
          refine div_le_div_of_nonneg_right ((add_le_add (Real.exp_le_one_iff.2 ?_)
            (Real.exp_le_one_iff.2 ?_)).trans (by norm_num)) hΘ0.le <;>
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
      _ ≤ 2 / (sl * cTh) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) hcT)
            (hΘ'.trans' (mul_le_mul_of_nonneg_right hσ1 hcT.le))
      _ ≤ _ := hW'
  · have hi2' : (2 : ℝ) ≤ i := by exact_mod_cast hi2
    have hA1 : (2 : ℝ) ≤ (i : ℝ) ^ 2 / 2 := by nlinarith
    have hA2 : (2 : ℝ) ≤ ((i : ℝ) ^ 2 + i) / 2 := by nlinarith
    have m1 := gauss_div_mono hA1 (by linarith) hσ2
    have m2 := gauss_div_mono hA2 (by linarith) hσ2
    rw [exp_div_kS] at m1 m2
    have k1 : Real.exp (-((i : ℝ) ^ 2 * (kS : ℝ))) ≤ ((eHi : ℝ) ^ i) ^ i := by
      have := exp_kS_pow_le i; push_cast at this; exact this
    have k2 : Real.exp (-(((i : ℝ) ^ 2 + i) * (kS : ℝ))) ≤ ((eHi : ℝ) ^ i) ^ (i + 1) := by
      have := (exp_mul_kS_mem (i ^ 2 + i)).2
      rw [← pow_mul, show i * (i + 1) = i ^ 2 + i by ring]; push_cast at this ⊢; exact this
    have hchk' : (((eHi : ℝ) ^ i) ^ i + ((eHi : ℝ) ^ i) ^ (i + 1)) / (cTh * (18205 / 10000)) ≤
        w i := by
      have := (Rat.cast_le (K := ℝ)).2 (hw i hi2 hi); push_cast at this; exact this
    have hcT' : (cTh : ℝ) ≠ 0 := hcT.ne'
    have hσ0' : σ ≠ 0 := hσ0.ne'
    calc _ ≤ (Real.exp (-((i : ℝ) ^ 2 / 2 / σ ^ 2)) +
          Real.exp (-(((i : ℝ) ^ 2 + i) / 2 / σ ^ 2))) / (σ * cTh) := by
          refine div_le_div₀ (by positivity) ?_ (mul_pos hσ0 hcT) hΘ'
          rcases le_or_gt r (1 / 2) with hr | hr
          · exact add_le_add (exp_weight_le hσ0 (by nlinarith)) (exp_weight_le hσ0 (by nlinarith))
          · rw [add_comm (Real.exp (-((i : ℝ) ^ 2 / 2 / σ ^ 2)))]
            exact add_le_add (exp_weight_le hσ0 (by nlinarith)) (exp_weight_le hσ0 (by nlinarith))
      _ = (Real.exp (-((i : ℝ) ^ 2 / 2 / σ ^ 2)) / σ +
          Real.exp (-(((i : ℝ) ^ 2 + i) / 2 / σ ^ 2)) / σ) / cTh := by field_simp
      _ ≤ (((eHi : ℝ) ^ i) ^ i / (18205 / 10000) + ((eHi : ℝ) ^ i) ^ (i + 1) / (18205 / 10000)) /
            cTh :=
          div_le_div_of_nonneg_right (add_le_add (m1.trans (by gcongr)) (m2.trans (by gcongr)))
            hcT.le
      _ = (((eHi : ℝ) ^ i) ^ i + ((eHi : ℝ) ^ i) ^ (i + 1)) / (cTh * (18205 / 10000)) := by
          field_simp
      _ ≤ _ := hchk'

/-- **The two candidates of `i`** (at `s - i` and `s + i + 1`) have mass at most `wQ i`. -/
theorem pair_weight_le {σ : ℝ} (hσ1 : 1298280334 / 10 ^ 9 ≤ σ) (hσ2 : σ ≤ 18205 / 10000) (s : ℤ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {i : ℕ} (hi : i ≤ 18) :
    discreteGaussianPMF σ (s + r) (s + zOf i false) + discreteGaussianPMF σ (s + r) (s + zOf i true)
      ≤ wQ i :=
  pair_weight_leG (sl := 1298280334 / 10 ^ 9) (fun _ hi => pair_weight_check01 hi)
    (fun _ h2 hi => pair_weight_check h2 hi) (by norm_num) (by push_cast; exact hσ1) hσ2 s hr0 hr1
    hi

theorem tsum_ofReal_geom_le {f : ℕ → ℝ} {a ρ : ℝ} (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : ∀ k, f k ≤ a * ρ ^ k) : ∑' k, ENNReal.ofReal (f k) ≤ ENNReal.ofReal (a / (1 - ρ)) := by
  calc ∑' k, ENNReal.ofReal (f k) ≤ ∑' k, ENNReal.ofReal a * ENNReal.ofReal ρ ^ k :=
        ENNReal.tsum_le_tsum fun k => by
          rw [← ENNReal.ofReal_pow hρ0, ← ENNReal.ofReal_mul ha]
          exact ENNReal.ofReal_le_ofReal (hf k)
    _ = ENNReal.ofReal (a / (1 - ρ)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv,
        ENNReal.ofReal_mul ha, ENNReal.ofReal_inv_of_pos (by linarith),
        ENNReal.ofReal_sub _ hρ0, ENNReal.ofReal_one]

theorem tsum_shift_right (s : ℤ) (n : ℕ) (f : ℤ → ℝ≥0∞) :
    ∑' y, (if s + n ≤ y then f y else 0) = ∑' k : ℕ, f (s + n + k) := by
  rw [← Function.Injective.tsum_eq (g := fun k : ℕ => s + n + k) (fun a b h => by
    simp only at h; omega) (fun y hy => ?_)]
  · exact tsum_congr fun k => ite_eq_left (by omega)
  · have : s + n ≤ y := by by_contra h; simp [h] at hy
    exact ⟨(y - s - n).toNat, by simp only; omega⟩

theorem tsum_shift_left (s : ℤ) (n : ℕ) (f : ℤ → ℝ≥0∞) :
    ∑' y, (if y ≤ s - n then f y else 0) = ∑' k : ℕ, f (s - n - k) := by
  rw [← Function.Injective.tsum_eq (g := fun k : ℕ => s - n - k) (fun a b h => by
    simp only at h; omega) (fun y hy => ?_)]
  · exact tsum_congr fun k => ite_eq_left (by omega)
  · have : y ≤ s - n := by by_contra h; simp [h] at hy
    exact ⟨(s - n - y).toNat, by simp only; omega⟩

theorem weight_geom {σ d x : ℝ} (hσ : 0 < σ) (hd : 19 ≤ d) (k : ℕ) (hx : x ^ 2 = (d + k) ^ 2) :
    Real.exp (-x ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (-d ^ 2 / (2 * σ ^ 2)) * Real.exp (-(19 / σ ^ 2)) ^ k := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : -d ^ 2 / (2 * σ ^ 2) + k * -(19 / σ ^ 2) = -(d ^ 2 + 38 * k) / (2 * σ ^ 2) := by
    field_simp; ring
  rw [e, hx]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

theorem mbar_check :
    ((((eHi ^ 19) ^ 19 + (eHi ^ 19) ^ 20) / (cTh * (18205 / 10000))) / (1 - (eHi ^ 19) ^ 2) : ℚ) ≤
      mbarQ := by
  norm_num [mbarQ, cTh, eHi, eLo]

/-- **The mass off the candidates**: `D_{σ̄,t̄}` charges `ℤ` minus the `38` candidates with at most
`mbarQ`, at every `σ̄ ∈ [1.277833697, σmax]`. -/
theorem compl_candC_sharpG {σ : ℝ} (hσ1 : 1277833697 / 10 ^ 9 ≤ σ) (hσ2 : σ ≤ 18205 / 10000)
    (s : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discreteGaussianMeasure σ ((s : ℝ) + r)
      ((candC.image fun p : ℕ × Bool => s + zOf p.1 p.2 : Finset ℤ) : Set ℤ)ᶜ ≤
        ENNReal.ofReal mbarQ := by
  have hσ0 : 0 < σ := by linarith
  set F := candC.image fun p : ℕ × Bool => s + zOf p.1 p.2
  set ν := discreteGaussianMeasure σ ((s : ℝ) + r)
  set Θ := discreteGaussianSum σ ((s : ℝ) + r)
  obtain ⟨hΘ, -⟩ := theta_mem (c := (s : ℝ) + r) (by linarith : 1277833697 / 1000000000 ≤ σ)
  have hc : (cTh : ℝ) = 25066 / 10000 * (1 - 1 / 2 ^ 38) := by norm_num [cTh]
  have hΘ' : σ * cTh ≤ Θ := by rw [hc]; linarith
  have hcT : (0 : ℝ) < cTh := by rw [hc]; norm_num
  have hΘ0 : 0 < Θ := lt_of_lt_of_le (mul_pos hσ0 hcT) hΘ'
  set ρ := Real.exp (-(19 / σ ^ 2))
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρe : ρ ≤ ((eHi : ℝ) ^ 19) ^ 2 := by
    have h1 : ρ ≤ Real.exp (-(38 / 2 / (18205 / 10000) ^ 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [show (38 : ℝ) / 2 = 19 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hσ0.le hσ2 2)
    rw [exp_div_kS] at h1
    have h2 := (exp_mul_kS_mem 38).2
    rw [show (38 : ℕ) = 19 * 2 by rfl, pow_mul] at h2
    push_cast at h2
    exact h1.trans h2
  have hE1 : ((eHi : ℝ) ^ 19) ^ 2 < 1 := by
    have : ((eHi ^ 19) ^ 2 : ℚ) < 1 := by norm_num [eHi, eLo]
    exact_mod_cast this
  have hρ1 : ρ < 1 := hρe.trans_lt hE1
  set eR := Real.exp (-(20 - r) ^ 2 / (2 * σ ^ 2))
  set eL := Real.exp (-(19 + r) ^ 2 / (2 * σ ^ 2))
  have hq : ∀ y : ℤ, ν {y} = ENNReal.ofReal
      (Real.exp (-((y : ℝ) - (s + r)) ^ 2 / (2 * σ ^ 2)) / Θ) := fun y => by
    rw [discreteGaussianMeasure_singleton]; rfl
  have hR : ∑' k : ℕ, ν {s + (20 : ℕ) + k} ≤ ENNReal.ofReal (eR / Θ / (1 - ρ)) := by
    simp_rw [hq]
    refine tsum_ofReal_geom_le (div_nonneg (Real.exp_pos _).le hΘ0.le) hρ0 hρ1 fun k => ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (weight_geom hσ0 (by linarith) k (by push_cast; ring))
      hΘ0.le
  have hL : ∑' k : ℕ, ν {s - (19 : ℕ) - k} ≤ ENNReal.ofReal (eL / Θ / (1 - ρ)) := by
    simp_rw [hq]
    refine tsum_ofReal_geom_le (div_nonneg (Real.exp_pos _).le hΘ0.le) hρ0 hρ1 fun k => ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (weight_geom hσ0 (by linarith) k (by push_cast; ring))
      hΘ0.le
  have hsplit : ν (F : Set ℤ)ᶜ ≤ ∑' y, ((if s + (20 : ℕ) ≤ y then ν {y} else 0) +
      (if y ≤ s - (19 : ℕ) then ν {y} else 0)) := by
    rw [← Measure.tsum_indicator_apply_singleton ν _ (Finset.measurableSet F).compl]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ (F : Set ℤ)ᶜ
    · rw [Set.indicator_of_mem hy]
      rcases not_mem_candC (s := s) (y := y) hy with h | h
      · rw [ite_eq_right (by push_cast; omega), ite_eq_left (by push_cast; omega), zero_add]
      · rw [ite_eq_left (by push_cast; omega), ite_eq_right (by push_cast; omega), add_zero]
    · rw [Set.indicator_of_notMem hy]; exact zero_le
  rw [ENNReal.tsum_add, tsum_shift_right, tsum_shift_left] at hsplit
  refine hsplit.trans ((add_le_add hR hL).trans ?_)
  rw [← ENNReal.ofReal_add (div_nonneg (div_nonneg (Real.exp_pos _).le hΘ0.le) (by linarith))
    (div_nonneg (div_nonneg (Real.exp_pos _).le hΘ0.le) (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm : eR + eL ≤ Real.exp (-(361 / 2 / σ ^ 2)) + Real.exp (-(380 / 2 / σ ^ 2)) := by
    rcases le_or_gt r (1 / 2) with h | h
    · rw [add_comm (Real.exp _)]
      exact add_le_add (exp_weight_le hσ0 (by nlinarith)) (exp_weight_le hσ0 (by nlinarith))
    · exact add_le_add (exp_weight_le hσ0 (by nlinarith)) (exp_weight_le hσ0 (by nlinarith))
  have m1 := gauss_div_mono (A := 361 / 2) (by norm_num) (by linarith) hσ2
  have m2 := gauss_div_mono (A := 380 / 2) (by norm_num) (by linarith) hσ2
  rw [exp_div_kS] at m1 m2
  have k1 : Real.exp (-(361 * (kS : ℝ))) ≤ ((eHi : ℝ) ^ 19) ^ 19 := by
    have := (exp_mul_kS_mem 361).2; rw [← pow_mul]; push_cast at this; exact this
  have k2 : Real.exp (-(380 * (kS : ℝ))) ≤ ((eHi : ℝ) ^ 19) ^ 20 := by
    have := (exp_mul_kS_mem 380).2; rw [← pow_mul]; push_cast at this; exact this
  have hchk : ((((eHi : ℝ) ^ 19) ^ 19 + ((eHi : ℝ) ^ 19) ^ 20) / (cTh * (18205 / 10000))) /
      (1 - ((eHi : ℝ) ^ 19) ^ 2) ≤ mbarQ := by
    have := (Rat.cast_le (K := ℝ)).2 mbar_check; push_cast at this; exact this
  have hcT' : (cTh : ℝ) ≠ 0 := hcT.ne'
  have hσ0' : σ ≠ 0 := hσ0.ne'
  have heH : (0 : ℝ) ≤ eHi := by norm_num [eHi, eLo]
  have hS : eR / Θ + eL / Θ ≤ (((eHi : ℝ) ^ 19) ^ 19 + ((eHi : ℝ) ^ 19) ^ 20) /
      (cTh * (18205 / 10000)) := by
    calc eR / Θ + eL / Θ = (eR + eL) / Θ := by ring
      _ ≤ (Real.exp (-(361 / 2 / σ ^ 2)) + Real.exp (-(380 / 2 / σ ^ 2))) / (σ * cTh) :=
          div_le_div₀ (by positivity) hm (mul_pos hσ0 hcT) hΘ'
      _ = (Real.exp (-(361 / 2 / σ ^ 2)) / σ + Real.exp (-(380 / 2 / σ ^ 2)) / σ) / cTh := by
          field_simp
      _ ≤ (((eHi : ℝ) ^ 19) ^ 19 / (18205 / 10000) + ((eHi : ℝ) ^ 19) ^ 20 / (18205 / 10000)) /
            cTh :=
          div_le_div_of_nonneg_right (add_le_add (m1.trans (by gcongr)) (m2.trans (by gcongr)))
            hcT.le
      _ = _ := by field_simp
  calc eR / Θ / (1 - ρ) + eL / Θ / (1 - ρ) = (eR / Θ + eL / Θ) / (1 - ρ) := by ring
    _ ≤ ((((eHi : ℝ) ^ 19) ^ 19 + ((eHi : ℝ) ^ 19) ^ 20) / (cTh * (18205 / 10000))) /
          (1 - ((eHi : ℝ) ^ 19) ^ 2) :=
        div_le_div₀ (div_nonneg (add_nonneg (pow_nonneg (pow_nonneg heH _) _)
          (pow_nonneg (pow_nonneg heH _) _)) (mul_nonneg hcT.le (by norm_num))) hS
          (by linarith) (by linarith)
    _ ≤ _ := hchk

/-- **The mass off the candidates**: `D_{σ̄,t̄}` charges `ℤ` minus the `38` candidates with at most
`mbarQ`. -/
theorem compl_candC_sharp {σ : ℝ} (hσ1 : 1298280334 / 10 ^ 9 ≤ σ) (hσ2 : σ ≤ 18205 / 10000)
    (s : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discreteGaussianMeasure σ ((s : ℝ) + r)
      ((candC.image fun p : ℕ × Bool => s + zOf p.1 p.2 : Finset ℤ) : Set ℤ)ᶜ ≤
        ENNReal.ofReal mbarQ :=
  compl_candC_sharpG (by linarith) hσ2 s hr0 hr1

/-- **The mass of the candidates**: at least `1 - mbarQ`, at every `σ̄ ∈ [1.277833697, σmax]`. -/
theorem mass_candC_sharpG {σ : ℝ} (hσ1 : 1277833697 / 10 ^ 9 ≤ σ) (hσ2 : σ ≤ 18205 / 10000)
    (s : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 - mbarQ ≤ ∑ p ∈ candC, discreteGaussianPMF σ ((s : ℝ) + r) (s + zOf p.1 p.2) := by
  have hσ0 : 0 < σ := by linarith
  have := isProbabilityMeasure_discreteGaussianMeasure σ ((s : ℝ) + r) hσ0
  have hc := compl_candC_sharpG hσ1 hσ2 s hr0 hr1
  set F := candC.image fun p : ℕ × Bool => s + zOf p.1 p.2
  have hpos : ∀ y, 0 ≤ discreteGaussianPMF σ ((s : ℝ) + r) y :=
    discreteGaussianPMF_nonneg σ _ hσ0
  have hS0 : 0 ≤ ∑ y ∈ F, discreteGaussianPMF σ ((s : ℝ) + r) y :=
    Finset.sum_nonneg fun y _ => hpos y
  have hμF : discreteGaussianMeasure σ ((s : ℝ) + r) (F : Set ℤ) =
      ENNReal.ofReal (∑ y ∈ F, discreteGaussianPMF σ ((s : ℝ) + r) y) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => hpos y]
    simp_rw [← discreteGaussianMeasure_singleton]
    rw [sum_eq_tsum_indicator, Measure.tsum_indicator_apply_singleton _ _
      (Finset.measurableSet F)]
  have h1 := measure_add_measure_compl (μ := discreteGaussianMeasure σ ((s : ℝ) + r))
    (Finset.measurableSet F)
  rw [measure_univ, hμF] at h1
  have hm0 : (0 : ℝ) ≤ mbarQ := by norm_num [mbarQ]
  rw [← Finset.sum_image (candC_inj s)]
  by_cases hm1 : (mbarQ : ℝ) ≤ 1
  · have h2 : ENNReal.ofReal (1 - mbarQ) + ENNReal.ofReal mbarQ ≤
        ENNReal.ofReal (∑ y ∈ F, discreteGaussianPMF σ ((s : ℝ) + r) y) +
          ENNReal.ofReal mbarQ := by
      rw [← ENNReal.ofReal_add (by linarith) hm0, sub_add_cancel, ENNReal.ofReal_one, ← h1]
      exact add_le_add le_rfl hc
    exact (ENNReal.ofReal_le_ofReal_iff hS0).1
      (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h2)
  · linarith

/-- **The mass of the candidates**: at least `1 - mbarQ`. -/
theorem mass_candC_sharp {σ : ℝ} (hσ1 : 1298280334 / 10 ^ 9 ≤ σ) (hσ2 : σ ≤ 18205 / 10000)
    (s : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 - mbarQ ≤ ∑ p ∈ candC, discreteGaussianPMF σ ((s : ℝ) + r) (s + zOf p.1 p.2) :=
  mass_candC_sharpG (by linarith) hσ2 s hr0 hr1

end FalconPrecision.Exec
