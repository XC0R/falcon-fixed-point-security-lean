/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Target
public import FalconPrecision.Q64.ApproxExp48
public import FalconPrecision.Q64.SamplerTab
public import FalconPrecision.Q64.SamplerTail

/-! # `HS`: the Rényi divergence of SamplerZ to `D_{σ̄,t̄}` per call, sharp

`renyiDiv_le_split`: for a law `p` on a finite set `F` against a discrete Gaussian `q`, a pointwise
bound `(p/q)^a ≤ 1 + a(p/q - 1) + (a - 1)G` on `F` and `q(F) ≥ 1 - m` give
`R_a ≤ exp(m + Σ_F q·G)` (the mass off `F` at first order). `ga_le`: `G` per candidate, at second
order above `1` and, below `1`, at first order (`lin`) or second order. `cand_ratio`: the ratio
`p/q` of one candidate from the table ratios `tauLo`, `tauHi` and BerExp at `2⁻⁴⁸`.
`hs_bound`, `hs_core`: the bound `R_a(samplerZ ‖ D_{σ̄,t̄}) ≤ exp ε` for every `σ̄` in range and
every `t̄` from a table's numerals `HSCert` meeting `HSCert.Ok`. `hs1024`: `HS aSCert εSCert` with
`a_S = 8192`, `ε_S = 1800/2⁹⁰` (79-bit table) and `a_S = 1280`, `ε_S = 6500/2⁹⁰` (72-bit table).

At every floor `sm` (`SminOk sm`), with the pair weights `w` and exponent bounds `n` as parameters:
`HSCert.OkG`, `hs_boundG`, `hs_coreG`; `hs512` (`Q64.SamplerHS512`) is the Falcon-512 instance.
`sampIn_bounds` (the bounds of `σ̄` in range and `t̄ = ⌊t̄⌋ + r`) and `add_zOf_eq_self` are shared
with `Q64.R0`. -/

@[expose] public section

open MeasureTheory InformationTheory LatticeCrypto FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

/-- **Split bound** of the Rényi divergence: support `F = φ(I)`, first order off `F`. -/
theorem renyiDiv_le_split {a : ℝ} (ha : 1 < a) (μ : Measure ℤ) {σ c : ℝ} (hσ : 0 < σ)
    {ι : Type*} (I : Finset ι) (φ : ι → ℤ) (hφ : Set.InjOn φ I) (p : ℤ → ℝ) (G : ι → ℝ)
    {m X : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hμ : ∀ y, μ {y} = ENNReal.ofReal (p y))
    (hpF : ∀ y, y ∉ I.image φ → p y = 0) (hp1 : ∑ j ∈ I, p (φ j) ≤ 1)
    (hq : 1 - m ≤ ∑ j ∈ I, discreteGaussianPMF σ c (φ j))
    (hG : ∀ j ∈ I, (p (φ j) / discreteGaussianPMF σ c (φ j)) ^ a ≤
      1 + a * (p (φ j) / discreteGaussianPMF σ c (φ j) - 1) + (a - 1) * G j)
    (hX : m + ∑ j ∈ I, discreteGaussianPMF σ c (φ j) * G j ≤ X) :
    renyiDiv a μ (discreteGaussianMeasure σ c) ≤ ENNReal.ofReal (Real.exp X) := by
  classical
  have := isProbabilityMeasure_discreteGaussianMeasure σ c hσ
  set q := discreteGaussianPMF σ c
  have hqp : ∀ y, 0 < q y := discreteGaussianPMF_pos σ c hσ
  have ha0 : 0 ≤ a := by linarith
  have hterm : ∀ y, μ {y} ^ a * discreteGaussianMeasure σ c {y} ^ (1 - a) =
      ENNReal.ofReal (p y ^ a * q y ^ (1 - a)) := fun y => by
    rw [hμ, discreteGaussianMeasure_singleton, ENNReal.ofReal_rpow_of_nonneg (hp0 y) ha0,
      ENNReal.ofReal_rpow_of_pos (hqp y), ← ENNReal.ofReal_mul (Real.rpow_nonneg (hp0 y) _)]
  have hnn : ∀ y, 0 ≤ p y ^ a * q y ^ (1 - a) := fun y =>
    mul_nonneg (Real.rpow_nonneg (hp0 y) _) (Real.rpow_nonneg (hqp y).le _)
  have hM : renyiMGF a μ (discreteGaussianMeasure σ c) =
      ENNReal.ofReal (∑ j ∈ I, p (φ j) ^ a * q (φ j) ^ (1 - a)) := by
    rw [RenyiShift.renyiMGF_eq_tsum_of_pos ha0 _ _
      (fun y => (discreteGaussianMeasure_singleton_pos σ c hσ y).ne')
      (fun y => measure_ne_top _ _)]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := I.image φ) fun y hy => by
        rw [hpF y hy, Real.zero_rpow (by linarith), zero_mul, ENNReal.ofReal_zero],
      ← ENNReal.ofReal_sum_of_nonneg fun y _ => hnn y, Finset.sum_image hφ]
  have hpt : ∀ j ∈ I, p (φ j) ^ a * q (φ j) ^ (1 - a) ≤
      q (φ j) + a * (p (φ j) - q (φ j)) + (a - 1) * (q (φ j) * G j) := fun j hj => by
    have hqj := hqp (φ j)
    have e : p (φ j) ^ a * q (φ j) ^ (1 - a) = q (φ j) * (p (φ j) / q (φ j)) ^ a := by
      rw [Real.div_rpow (hp0 _) hqj.le, Real.rpow_sub hqj, Real.rpow_one]
      field_simp
    have h1 := mul_le_mul_of_nonneg_left (hG j hj) hqj.le
    have e2 : q (φ j) * (1 + a * (p (φ j) / q (φ j) - 1) + (a - 1) * G j) =
        q (φ j) + a * (p (φ j) - q (φ j)) + (a - 1) * (q (φ j) * G j) := by
      field_simp
    rw [e]; linarith
  have hS : ∑ j ∈ I, p (φ j) ^ a * q (φ j) ^ (1 - a) ≤ 1 + (a - 1) * X := by
    refine (Finset.sum_le_sum hpt).trans ?_
    have e : ∑ j ∈ I, (q (φ j) + a * (p (φ j) - q (φ j)) + (a - 1) * (q (φ j) * G j)) =
        (1 - a) * ∑ j ∈ I, q (φ j) + a * ∑ j ∈ I, p (φ j) +
          (a - 1) * ∑ j ∈ I, q (φ j) * G j := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have h1 := mul_le_mul_of_nonpos_left hq (by linarith : 1 - a ≤ 0)
    have h2 := mul_le_mul_of_nonneg_left hp1 ha0
    have h3 := mul_le_mul_of_nonneg_left (by linarith : ∑ j ∈ I, q (φ j) * G j ≤ X - m)
      (by linarith : (0 : ℝ) ≤ a - 1)
    linarith
  have hS0 : 0 ≤ 1 + (a - 1) * X := (Finset.sum_nonneg fun j _ => hnn (φ j)).trans hS
  rw [renyiDiv_eq_rpow ha, hM]
  have hinv : (0 : ℝ) ≤ (a - 1)⁻¹ := inv_nonneg.2 (by linarith)
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hS) hinv).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hS0 hinv]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + (a - 1) * X) ^ (a - 1)⁻¹ ≤ Real.exp ((a - 1) * X) ^ (a - 1)⁻¹ :=
        Real.rpow_le_rpow hS0 (by linarith [Real.add_one_le_exp ((a - 1) * X)]) hinv
    _ = Real.exp X := by
        rw [← Real.exp_mul]; congr 1; field_simp

/-- First-order (`lin`) or second-order charge of a deficit `β`. -/
noncomputable def gB (lin : Bool) (a β : ℝ) : ℝ := if lin then β else a / 2 * (17 / 16) * β ^ 2

/-- First-order (`lin`) or second-order charge of an absolute deficit `γ`. -/
noncomputable def gG (lin : Bool) (a γ : ℝ) : ℝ := if lin then γ else a / 2 * 17 * γ ^ 2

theorem gG_nonneg (lin : Bool) {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) : 0 ≤ gG lin a γ := by
  cases lin <;> simp only [gG, Bool.false_eq_true, ↓reduceIte] <;> positivity

/-- **Pointwise charge** of `t ↦ t^a` at a ratio `t ∈ [0, 1 + η]` with `1 - t ≤ β + γ`. -/
theorem ga_le (lin : Bool) {a u ua t η β γ : ℝ} (ha : 2 ≤ a) (ht0 : 0 ≤ t) (htη : t ≤ 1 + η)
    (hηu : 1 + η ≤ u) (hη : 0 ≤ η) (hua : u ^ (a - 2) ≤ ua) (htβ : 1 - t ≤ β + γ)
    (hγ : 0 ≤ γ) :
    t ^ a ≤ 1 + a * (t - 1) + (a - 1) * (max (a / 2 * ua * η ^ 2) (gB lin a β) + gG lin a γ) := by
  have hu : 1 ≤ u := by linarith
  have hgG := gG_nonneg lin (a := a) (by linarith) hγ
  have ha1 : 0 ≤ a - 1 := by linarith
  rcases le_or_gt 1 t with h1 | h1
  · have hc := rpow_le_chi2 ha ht0 (htη.trans hηu) hu
    have hk : u ^ (a - 2) * (t - 1) ^ 2 ≤ ua * η ^ 2 :=
      mul_le_mul hua (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
        ((Real.rpow_nonneg (by linarith) _).trans hua)
    have h2 : a * (a - 1) / 2 * u ^ (a - 2) * (t - 1) ^ 2 ≤
        (a - 1) * (max (a / 2 * ua * η ^ 2) (gB lin a β) + gG lin a γ) := by
      have h3 : a / 2 * ua * η ^ 2 ≤ max (a / 2 * ua * η ^ 2) (gB lin a β) + gG lin a γ := by
        linarith [le_max_left (a / 2 * ua * η ^ 2) (gB lin a β)]
      have h4 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ a * (a - 1) / 2)
      have h5 := mul_le_mul_of_nonneg_left h3 ha1
      nlinarith
    linarith
  · have hm : gB lin a β + gG lin a γ ≤ max (a / 2 * ua * η ^ 2) (gB lin a β) + gG lin a γ := by
      linarith [le_max_right (a / 2 * ua * η ^ 2) (gB lin a β)]
    have hm' := mul_le_mul_of_nonneg_left hm ha1
    cases lin
    · have hc := rpow_le_chi2 ha ht0 h1.le le_rfl
      rw [Real.one_rpow, mul_one] at hc
      have hsq : (t - 1) ^ 2 ≤ (β + γ) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 htβ) (by linarith : 0 ≤ β + γ + (1 - t))]
      have hY : (β + γ) ^ 2 ≤ 17 / 16 * β ^ 2 + 17 * γ ^ 2 := by
        nlinarith [sq_nonneg (β / 4 - 4 * γ)]
      have h4 := mul_le_mul_of_nonneg_left (hsq.trans hY) (by positivity : 0 ≤ a * (a - 1) / 2)
      simp only [gB, gG, Bool.false_eq_true, ↓reduceIte] at hm' ⊢
      linarith
    · have hc := Real.rpow_le_self_of_le_one ht0 h1.le (by linarith : 1 ≤ a)
      simp only [gB, gG, ↓reduceIte] at hm' ⊢
      have h4 := mul_le_mul_of_nonneg_left htβ ha1
      linarith

/-- `u^(a-2) ≤ ua` from `ua·(1 - (a - 2)(u - 1)) ≥ 1`. -/
theorem rpow_le_of_bern {a u ua : ℝ} (ha : 2 ≤ a) (hu : 1 ≤ u) (h1 : (a - 2) * (u - 1) < 1)
    (h2 : 1 ≤ ua * (1 - (a - 2) * (u - 1))) : u ^ (a - 2) ≤ ua := by
  have hy := Real.add_one_le_exp (-((a - 2) * (u - 1)))
  have he : u ^ (a - 2) ≤ Real.exp ((a - 2) * (u - 1)) := by
    calc u ^ (a - 2) ≤ Real.exp (u - 1) ^ (a - 2) :=
          Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp (u - 1)])
            (by linarith)
      _ = Real.exp ((a - 2) * (u - 1)) := by rw [← Real.exp_mul, mul_comm]
  have hE : Real.exp ((a - 2) * (u - 1)) * (1 - (a - 2) * (u - 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hy (Real.exp_pos ((a - 2) * (u - 1))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  have hpos : 0 < 1 - (a - 2) * (u - 1) := by linarith
  refine he.trans ?_
  nlinarith

theorem wZ_lower {P0K PiK E g α tlo : ℝ} (hP0 : 0 < P0K) (hE : 0 < E) (hα0 : 0 ≤ α)
    (hα2 : g * (1 - 1 / 2 ^ 48) - 1 / 2 ^ 62 ≤ α) (ht1 : tlo * (P0K * E) ≤ PiK) (htlo : 0 ≤ tlo) :
    tlo * (P0K * E) * (g * (1 - 1 / 2 ^ 48) - 1 / 2 ^ 62) ≤ PiK * α := by
  have hPi0 : 0 ≤ PiK := (mul_nonneg htlo (mul_nonneg hP0.le hE.le)).trans ht1
  rcases le_or_gt 0 (g * (1 - 1 / 2 ^ 48) - 1 / 2 ^ 62) with h | h
  · exact mul_le_mul ht1 hα2 h hPi0
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htlo (mul_nonneg hP0.le hE.le)) h.le).trans
      (mul_nonneg hPi0 hα0)

/-- **One candidate's ratio** `t = p/q` (`p = λ·wZ/A* + ρ`, `q = ws/A*`, `ws = P0K·E·g`,
`wZ = PiK·α`): from BerExp at `2⁻⁴⁸` and the table ratios. -/
theorem cand_ratio {P0K PiK E g α As lam lamlo lamhi tlo thi ρ ρm t : ℝ}
    (hP0 : 0 < P0K) (hE : 0 < E) (hg : 0 < g) (hAs : 0 < As) (hα0 : 0 ≤ α)
    (hα1 : α ≤ g * (1 + 1 / 2 ^ 48)) (hα2 : g * (1 - 1 / 2 ^ 48) - 1 / 2 ^ 62 ≤ α)
    (ht1 : tlo * (P0K * E) ≤ PiK) (ht2 : PiK ≤ thi * (P0K * E)) (htlo : 0 ≤ tlo)
    (hl1 : lamlo ≤ lam) (hl2 : lam ≤ lamhi) (hll : 0 ≤ lamlo)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρm * (P0K * E * g / As))
    (ht : t = (lam * (PiK * α) / As + ρ) / (P0K * E * g / As)) :
    0 ≤ t ∧ t ≤ lamhi * thi * (1 + 1 / 2 ^ 48) + ρm ∧
      1 - t ≤ (1 - lamlo * tlo * (1 - 1 / 2 ^ 48)) + lamlo * tlo * (1 / 2 ^ 62) / g := by
  have hPE : 0 < P0K * E * g := mul_pos (mul_pos hP0 hE) hg
  have hq : 0 < P0K * E * g / As := div_pos hPE hAs
  set v := PiK * α / (P0K * E * g) with hv
  have htv : t = lam * v + ρ / (P0K * E * g / As) := by
    rw [ht, hv]; field_simp
  have hPi0 : 0 ≤ PiK := (mul_nonneg htlo (mul_nonneg hP0.le hE.le)).trans ht1
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg hPi0 hα0) hPE.le
  have hvu : v ≤ thi * (1 + 1 / 2 ^ 48) := by
    rw [hv, div_le_iff₀ hPE]
    calc PiK * α ≤ (thi * (P0K * E)) * (g * (1 + 1 / 2 ^ 48)) :=
          mul_le_mul ht2 hα1 hα0 (hPi0.trans ht2)
      _ = _ := by ring
  have hvl : tlo * (1 - 1 / 2 ^ 48) - tlo * (1 / 2 ^ 62) / g ≤ v := by
    have hk := wZ_lower hP0 hE hα0 hα2 ht1 htlo
    rw [hv, le_div_iff₀ hPE]
    have e : (tlo * (1 - 1 / 2 ^ 48) - tlo * (1 / 2 ^ 62) / g) * (P0K * E * g) =
        tlo * (P0K * E) * (g * (1 - 1 / 2 ^ 48) - 1 / 2 ^ 62) := by field_simp
    linarith
  have hρq : ρ / (P0K * E * g / As) ≤ ρm := (div_le_iff₀ hq).2 hρ
  have hρq0 : 0 ≤ ρ / (P0K * E * g / As) := div_nonneg hρ0 hq.le
  have hlam0 : 0 ≤ lam := hll.trans hl1
  refine ⟨by rw [htv]; exact add_nonneg (mul_nonneg hlam0 hv0) hρq0, ?_, ?_⟩
  · rw [htv]
    have h1 : lam * v ≤ lamhi * v := mul_le_mul_of_nonneg_right hl2 hv0
    have h2 : lamhi * v ≤ lamhi * (thi * (1 + 1 / 2 ^ 48)) :=
      mul_le_mul_of_nonneg_left hvu (hll.trans (hl1.trans hl2))
    linarith
  · rw [htv]
    have h1 : lamlo * v ≤ lam * v := mul_le_mul_of_nonneg_right hl1 hv0
    have h2 := mul_le_mul_of_nonneg_left hvl hll
    have e : lamlo * (tlo * (1 - 1 / 2 ^ 48) - tlo * (1 / 2 ^ 62) / g) =
        lamlo * tlo * (1 - 1 / 2 ^ 48) - lamlo * tlo * (1 / 2 ^ 62) / g := by ring
    linarith

/-- The `γ` charge of the two candidates of `i`, on `ℝ`. -/
noncomputable def gamR (lin : Bool) (a lt e X : ℝ) : ℝ :=
  if lin then 2 * lt * (1 / 2 ^ 62) * (5 / 8) * e
  else 2 * (a / 2) * 17 * lt ^ 2 * (1 / 2 ^ 124) * (5 / 4) * e * X

/-- **The `γ` charge of one candidate**: `q·gG(γ) ≤ gamR/2`, `γ = lt·2⁻⁶²/g`. -/
theorem gam_le (lin : Bool) {a P0K E g As lt e X : ℝ} (ha : 0 ≤ a) (hP0 : 0 < P0K) (hE : 0 < E)
    (hg : 0 < g) (hAs : 0 < As) (hlt : 0 ≤ lt) (hPA : P0K ≤ 5 / 8 * As) (hEu : E ≤ e)
    (hX : 1 ≤ 2 * g * X) :
    P0K * E * g / As * gG lin a (lt * (1 / 2 ^ 62) / g) ≤ gamR lin a lt e X / 2 := by
  have hk : P0K * E ≤ 5 / 8 * As * e := mul_le_mul hPA hEu hE.le (by positivity)
  cases lin
  · simp only [gG, gamR, Bool.false_eq_true, ↓reduceIte]
    have e1 : P0K * E * g / As * (a / 2 * 17 * (lt * (1 / 2 ^ 62) / g) ^ 2) =
        a / 2 * 17 * lt ^ 2 * (1 / 2 ^ 124) * (P0K * E / (As * g)) := by field_simp
    have hk2 : P0K * E / (As * g) ≤ 5 / 8 * e * (2 * X) := by
      rw [div_le_iff₀ (mul_pos hAs hg)]
      have h1 : 0 ≤ 5 / 8 * e := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hX (mul_nonneg h1 hAs.le)]
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left hk2 (by positivity : (0 : ℝ) ≤ a / 2 * 17 * lt ^ 2 *
      (1 / 2 ^ 124))
    linarith
  · simp only [gG, gamR, ↓reduceIte]
    have e1 : P0K * E * g / As * (lt * (1 / 2 ^ 62) / g) = lt * (1 / 2 ^ 62) * (P0K * E / As) := by
      field_simp
    have hk2 : P0K * E / As ≤ 5 / 8 * e := by rw [div_le_iff₀ hAs]; linarith
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left hk2 (by positivity : (0 : ℝ) ≤ lt * (1 / 2 ^ 62))
    linarith

/-- The numerals of one table's bound: order `a`, table ratios, `V`, `λ`, `η`, `β`, `u`,
`u^(a-2)`, the branch per `i` and the contribution `C i` of the two candidates of `i`. -/
structure HSCert where
  a : ℕ
  tlo : ℕ → ℚ
  thi : ℕ → ℚ
  vlo : ℚ
  vhi : ℚ
  lamlo : ℚ
  lamhi : ℚ
  eta : ℕ → ℚ
  beta : ℕ → ℚ
  u : ℚ
  ua : ℚ
  lin : ℕ → Bool
  C : ℕ → ℚ

/-- The `γ` charge of the two candidates of `i`. -/
def gamQ (lin : Bool) (a lam t e : ℚ) (n : ℕ) : ℚ :=
  if lin then 2 * lam * t * (1 / 2 ^ 62) * (5 / 8) * e
  else 2 * (a / 2) * 17 * (lam * t) ^ 2 * (1 / 2 ^ 124) * (5 / 4) * e * (27182818286 / 10 ^ 10) ^ n

/-- The fuel mass `8·(3/5)^128` charged to the pair `i = 0`. -/
def rho0 (i : ℕ) : ℚ := if i = 0 then 8 * (3 / 5) ^ 128 else 0

/-- `gB` on `ℚ`. -/
def gBQ (lin : Bool) (a β : ℚ) : ℚ := if lin then β else a / 2 * (17 / 16) * β ^ 2

/-- The conditions on `HSCert` (all on `ℚ`) under which it bounds `R_a` by `exp ε`, at the pair
weights `w` and exponent bounds `n` of a stored-leaf floor. -/
structure HSCert.OkG (d : HSCert) (w : ℕ → ℚ) (n : ℕ → ℕ) (ε : ℚ) : Prop where
  ha : 2 ≤ d.a
  tlo : ∀ i ≤ 18, 0 ≤ d.tlo i ∧ d.tlo i ≤ 1
  vhi : ∀ i ≤ 18, d.thi i * (1 + 1 / 2 ^ 48) ≤ d.vhi
  vlo : d.vlo ≤ (1 - 1 / 2 ^ 48) * (1 - mbarQ - ∑ i ∈ Finset.range 19, w i * (1 - d.tlo i)) -
    1 / 2 ^ 62 * (5 / 4) * ∑ i ∈ Finset.range 19, d.tlo i * eu i
  vlo45 : 4 / 5 ≤ d.vlo
  vhi0 : 0 ≤ d.vhi
  vhi35 : 3 / 5 * d.vhi ≤ 1
  lamhi : 1 ≤ d.lamhi * d.vlo
  lamlo : d.lamlo * d.vhi ≤ 1 - (3 / 5) ^ 128
  lamlo0 : 0 ≤ d.lamlo
  eta : ∀ i ≤ 18, d.lamhi * d.thi i * (1 + 1 / 2 ^ 48) + rho0 i ≤ 1 + d.eta i ∧ 0 ≤ d.eta i ∧
    1 + d.eta i ≤ d.u
  beta : ∀ i ≤ 18, 1 - d.lamlo * d.tlo i * (1 - 1 / 2 ^ 48) ≤ d.beta i ∧ 0 ≤ d.beta i
  u : ((d.a : ℚ) - 2) * (d.u - 1) < 1
  ua : 1 ≤ d.ua * (1 - ((d.a : ℚ) - 2) * (d.u - 1))
  C : ∀ i ≤ 18, w i * ((d.a : ℚ) / 2 * d.ua * d.eta i ^ 2) +
      gamQ (d.lin i) d.a d.lamlo (d.tlo i) (eu i) (n i) ≤ d.C i ∧
    w i * gBQ (d.lin i) d.a (d.beta i) + gamQ (d.lin i) d.a d.lamlo (d.tlo i) (eu i) (n i) ≤
      d.C i
  sum : mbarQ + ∑ i ∈ Finset.range 19, d.C i ≤ ε

/-- The conditions on `HSCert` at Falcon-1024's floor (`wQ`, `nx`). -/
abbrev HSCert.Ok (d : HSCert) (ε : ℚ) : Prop :=
  d.OkG wQ nx ε

theorem nx_check {i : ℕ} (hi : i ≤ 18) :
    ((i : ℚ) + 1) ^ 2 / (2 * (1298280334 / 10 ^ 9) ^ 2) - (i ^ 2 : ℕ) * kS ≤ nx i := by
  interval_cases i <;> norm_num [nx, nxN, kS, List.getD_cons_succ, List.getD_cons_zero]

theorem gBQ_cast (lin : Bool) (a β : ℚ) : ((gBQ lin a β : ℚ) : ℝ) = gB lin a β := by
  cases lin <;> simp [gBQ, gB]

theorem gamQ_cast (lin : Bool) (a lam t e : ℚ) (n : ℕ) :
    ((gamQ lin a lam t e n : ℚ) : ℝ) = gamR lin a (lam * t) e ((27182818286 / 10 ^ 10) ^ n) := by
  cases lin <;> simp only [gamQ, gamR, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring

theorem sum_candC (f : ℕ × Bool → ℝ) :
    ∑ p ∈ candC, f p = ∑ i ∈ Finset.range 19, (f (i, false) + f (i, true)) := by
  rw [candC, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]

theorem exp_le_nx {x : ℚ} {n : ℕ} (hx : x ≤ n) :
    Real.exp x ≤ (27182818286 / 10 ^ 10 : ℝ) ^ n := by
  calc Real.exp x ≤ Real.exp (n * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact_mod_cast hx)
    _ = Real.exp 1 ^ n := Real.exp_nat_mul 1 n
    _ ≤ _ := (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n).trans_eq
        (by norm_num)

/-- The candidate `(i, b)` is the centre's floor `s` exactly at `(0, false)`. -/
theorem add_zOf_eq_self (s : ℤ) (p : ℕ × Bool) : s + zOf p.1 p.2 = s ↔ p = (0, false) := by
  obtain ⟨i, b⟩ := p
  constructor
  · intro h; cases b <;> simp [zOf] at h ⊢ <;> omega
  · intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [zOf]

/-- **The per-call bound** at `σ̄ ∈ [sm, σmax]`, `t̄ = s + r`, from a table's numerals at pair
weights `w` and exponent bounds `n` checked at the floor `sm`: the law of `samplerZ (sampS sm)` (the
fuel cut included) against `D_{σ̄,t̄}`. -/
theorem hs_boundG (d : HSCert) {w : ℕ → ℚ} {n : ℕ → ℕ} {ε : ℚ} (hd : d.OkG w n ε) {sm : ℚ}
    (hsm : SminOk sm) (hw0 : ∀ i ≤ 1, 2 / (sm * cTh) ≤ w i)
    (hw : ∀ i, 2 ≤ i → i ≤ 18 →
      ((eHi ^ i) ^ i + (eHi ^ i) ^ (i + 1)) / (cTh * (18205 / 10000)) ≤ w i)
    (hn : ∀ i : ℕ, i ≤ 18 → ((i : ℚ) + 1) ^ 2 / (2 * sm ^ 2) - (i ^ 2 : ℕ) * kS ≤ n i)
    (S : SampChoices) (hS : S.shiftRej = true)
    (htau : ∀ i ≤ 18,
      (d.tlo i : ℝ) * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)) ≤
          pdtZ (falcon512S.tab S.base) i ∧
        (pdtZ (falcon512S.tab S.base) i : ℝ) ≤
          d.thi i * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)))
    {σq r : ℚ} (hσ1 : sm ≤ σq) (hσ2 : σq ≤ falcon512S.σmax) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s : ℤ) (μ : Measure ℤ)
    (hμ : ∀ y, μ {y} = ENNReal.ofReal
      ((((if y = s then (1 - accZ (sampS sm) S σq r) ^ 128 else 0) +
        (1 - (1 - accZ (sampS sm) S σq r) ^ 128) / accZ (sampS sm) S σq r *
          wZz (sampS sm) S σq r (y - s) : ℚ)) : ℝ)) :
    renyiDiv d.a μ (discreteGaussianMeasure σq ((s : ℝ) + r)) ≤ ENNReal.ofReal (Real.exp ε) := by
  have hσ1' : falcon512S.σmin ≤ σq := le_trans hsm.1 hσ1
  obtain ⟨-, hσr2⟩ := σq_real hσ1' hσ2
  have hsmR : (1277833697 / 10 ^ 9 : ℝ) ≤ sm := by
    have := (Rat.cast_le (K := ℝ)).2 hsm.1; push_cast at this; linarith
  have hσsm : (sm : ℝ) ≤ σq := by exact_mod_cast hσ1
  have hsm0 : (0 : ℚ) < sm := by linarith [hsm.1]
  have hσ0 : (0 : ℝ) < σq := by linarith
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hσq0 : (0 : ℚ) < σq := by exact_mod_cast hσ0
  have hc0 : 1 / 2 ≤ sm / σq := by
    rw [le_div_iff₀ hσq0]; norm_num [falcon512S] at hσ2 ⊢; linarith [hsm.1]
  have hc1 : sm / σq ≤ 1 := by rw [div_le_one hσq0]; exact hσ1
  have hc0' : (1 / 2 : ℝ) ≤ ((sm / σq : ℚ) : ℝ) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]; exact Rat.cast_le.2 hc0
  have ha2 : (2 : ℝ) ≤ d.a := by exact_mod_cast hd.ha
  obtain ⟨hAs1, hAs2, -, hK⟩ := AsZP_mem hsm S hσ1 hσ2 s r
  set As := AsZP sm S σq s r with hAsd
  have hAs0 : 0 < As := by linarith
  obtain ⟨P0K, hP0Kd⟩ : ∃ x : ℝ, x = (pdtZ (falcon512S.tab S.base) 0 : ℝ) /
      2 ^ ((falcon512S.tab S.base).w + 1) := ⟨_, rfl⟩
  obtain ⟨PiK, hPiKd⟩ : ∃ f : ℕ → ℝ, ∀ i, f i = (pdtZ (falcon512S.tab S.base) i : ℝ) /
      2 ^ ((falcon512S.tab S.base).w + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨E, hEd⟩ : ∃ f : ℕ → ℝ, ∀ i, f i = Real.exp (-((i ^ 2 : ℕ) * (kS : ℝ))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hgd⟩ : ∃ f : ℕ → Bool → ℝ, ∀ i b, f i b = ((sm / σq : ℚ) : ℝ) *
      Real.exp (-(xOf falcon512S σq r i b : ℝ)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨α, hαd⟩ : ∃ f : ℕ → Bool → ℝ, ∀ i b, f i b =
      (accW falcon512S true (xOf falcon512S σq r i b) (sm / σq) : ℝ) / 2 ^ 64 :=
    ⟨_, fun _ _ => rfl⟩
  have hK2 : (0 : ℝ) < 2 ^ ((falcon512S.tab S.base).w + 1) := by positivity
  have hP0 : 0 < P0K := by
    rw [hP0Kd]; refine div_pos ?_ hK2
    have h2 : (0 : ℝ) < 2 ^ (falcon512S.tab S.base).w := by positivity
    have := (le_div_iff₀ h2).1 (pdt0_mem S.base).1
    linarith [mul_pos (by norm_num : (0 : ℝ) < 35949 / 100000) h2]
  have hPA : P0K ≤ 5 / 8 * As := by
    have e : K0ZP sm S σq = P0K * ((sm / σq : ℚ) : ℝ) := by rw [hP0Kd]; rfl
    rw [e] at hK
    have := mul_le_mul_of_nonneg_left hc0' hP0.le
    linarith
  have hE0 : ∀ i, 0 < E i := fun i => by rw [hEd]; exact Real.exp_pos _
  have hg0 : ∀ i b, 0 < g i b := fun i b => by
    rw [hgd]; exact mul_pos (by linarith) (Real.exp_pos _)
  have hws : ∀ i b, wsZP sm S σq r (zOf i b) = P0K * E i * g i b := fun i b => by
    rw [wsZP, exp_split, hP0Kd, hEd, hgd]; ring
  have hwZ : ∀ i b, (wZ (sampS sm) S σq r i b : ℝ) = PiK i * α i b := fun i b => by
    rw [hPiKd, hαd]
    simp only [wZ, hS, sampS_tab, accW_sampS, xOf_sampS, sampS_σmin]
    push_cast; ring
  have hα : ∀ i b, α i b ≤ g i b * (1 + 1 / 2 ^ 48) ∧
      g i b * (1 - 1 / 2 ^ 48) - 1 / 2 ^ 62 ≤ α i b := fun i b => by
    rw [hαd, hgd]; exact accW_mem48 (xOf_nonneg hσ1' hσ2 hr0 hr1 i b) hc0 hc1
  have hα0 : ∀ i b, 0 ≤ α i b := fun i b => by rw [hαd]; positivity
  have hPi : ∀ i ≤ 18, (d.tlo i : ℝ) * (P0K * E i) ≤ PiK i ∧ PiK i ≤ d.thi i * (P0K * E i) :=
    fun i hi => by
      obtain ⟨h1, h2⟩ := htau i hi
      rw [mul_assoc] at h1
      rw [mul_assoc (d.thi i : ℝ)] at h2
      rw [hPiKd, hP0Kd, hEd, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right h1 hK2.le, div_le_div_of_nonneg_right h2 hK2.le⟩
  have hq : ∀ i b, discreteGaussianPMF (σq : ℝ) ((s : ℝ) + r) (s + zOf i b) =
      P0K * E i * g i b / As := fun i b => by
    have := DZP_eq hsm S hσ1 hσ2 s r (zOf i b)
    rw [hws] at this; exact this
  have hqs : ∀ i b, 0 < P0K * E i * g i b / As := fun i b =>
    div_pos (mul_pos (mul_pos hP0 (hE0 i)) (hg0 i b)) hAs0
  have htl : ∀ i ≤ 18, (0 : ℝ) ≤ d.tlo i ∧ (d.tlo i : ℝ) ≤ 1 := fun i hi => by
    obtain ⟨h1, h2⟩ := hd.tlo i hi
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hEu : ∀ i ≤ 18, E i ≤ eu i := fun i hi => by rw [hEd]; exact exp_kS_le_eu hi
  have hm1 := mass_candC_sharpG (hsmR.trans hσsm) hσr2 s hr0' hr1'
  have hm2 := (mass_candC hσ1' hσ2 s hr0 hr1).2
  have hW : ∀ i ≤ 18, P0K * E i * g i false / As + P0K * E i * g i true / As ≤ w i :=
    fun i hi => by rw [← hq, ← hq]; exact pair_weight_leG hw0 hw hsmR hσsm hσr2 s hr0' hr1' hi
  set A := accZ (sampS sm) S σq r with hAd
  have hA : (A : ℝ) = ∑ p ∈ candC, PiK p.1 * α p.1 p.2 := by
    rw [hAd, accZ_candCP sm S σq r]; exact Finset.sum_congr rfl fun p _ => hwZ p.1 p.2
  have hvhi : ∀ i ≤ 18, (d.thi i : ℝ) * (1 + 1 / 2 ^ 48) ≤ d.vhi := fun i hi => by
    have := (Rat.cast_le (K := ℝ)).2 (hd.vhi i hi); push_cast at this; exact this
  have hAhi : (A : ℝ) ≤ As * d.vhi := by
    rw [hA]
    have h1 : ∀ p ∈ candC, PiK p.1 * α p.1 p.2 ≤
        d.vhi * (P0K * E p.1 * g p.1 p.2 / As) * As := fun p hp => by
      have hi := candC_le hp
      obtain ⟨-, h2⟩ := hPi p.1 hi
      have hPi0 : 0 ≤ PiK p.1 := by rw [hPiKd]; positivity
      calc PiK p.1 * α p.1 p.2 ≤ (d.thi p.1 * (P0K * E p.1)) * (g p.1 p.2 * (1 + 1 / 2 ^ 48)) :=
            mul_le_mul h2 (hα p.1 p.2).1 (hα0 _ _) (hPi0.trans h2)
        _ = (d.thi p.1 * (1 + 1 / 2 ^ 48)) * (P0K * E p.1 * g p.1 p.2 / As) * As := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hvhi p.1 hi)
            (hqs _ _).le) hAs0.le
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : ∑ p ∈ candC, P0K * E p.1 * g p.1 p.2 / As ≤ 1 := by
      rw [← Finset.sum_congr rfl fun p _ => hq p.1 p.2]; exact hm2
    have h3 : (0 : ℝ) ≤ d.vhi := by exact_mod_cast hd.vhi0
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h3) hAs0.le
    linarith
  have hAlo : As * d.vlo ≤ (A : ℝ) := by
    rw [hA, sum_candC (fun p => PiK p.1 * α p.1 p.2)]
    have hlow : ∀ i ∈ Finset.range 19,
        As * (1 - 1 / 2 ^ 48) * (P0K * E i * g i false / As + P0K * E i * g i true / As) -
          As * (1 - 1 / 2 ^ 48) * (w i * (1 - d.tlo i)) -
            As * (1 / 2 ^ 62 * (5 / 4)) * (d.tlo i * eu i) ≤
          PiK i * α i false + PiK i * α i true := fun i hi => by
      have hi' : i ≤ 18 := by simp only [Finset.mem_range] at hi; omega
      obtain ⟨ht0, ht1⟩ := htl i hi'
      obtain ⟨h1, -⟩ := hPi i hi'
      have l1 := wZ_lower hP0 (hE0 i) (hα0 i false) (hα i false).2 h1 ht0
      have l2 := wZ_lower hP0 (hE0 i) (hα0 i true) (hα i true).2 h1 ht0
      have hw := hW i hi'
      have k1 : (1 - d.tlo i) * (P0K * E i * g i false / As + P0K * E i * g i true / As) ≤
          w i * (1 - d.tlo i) := by
        rw [mul_comm (w i : ℝ)]; exact mul_le_mul_of_nonneg_left hw (by linarith)
      have k2 : (d.tlo i : ℝ) * (P0K * E i) ≤ d.tlo i * (5 / 8 * As * eu i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPA (hEu i hi') (hE0 i).le
          (mul_nonneg (by norm_num) hAs0.le)) ht0
      have e1 : ∀ b, (d.tlo i : ℝ) * (P0K * E i) * (g i b * (1 - 1 / 2 ^ 48) - 1 / 2 ^ 62) =
          As * ((1 - 1 / 2 ^ 48) * (d.tlo i * (P0K * E i * g i b / As))) -
            1 / 2 ^ 62 * (d.tlo i * (P0K * E i)) := fun b => by field_simp
      rw [e1] at l1 l2
      have k3 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hAs0.le (by norm_num) :
        (0 : ℝ) ≤ As * (1 - 1 / 2 ^ 48))
      linarith
    have hSum := Finset.sum_le_sum hlow
    have hv := (Rat.cast_le (K := ℝ)).2 hd.vlo
    push_cast at hv
    have e2 : ∑ i ∈ Finset.range 19,
        (As * (1 - 1 / 2 ^ 48) * (P0K * E i * g i false / As + P0K * E i * g i true / As) -
          As * (1 - 1 / 2 ^ 48) * (w i * (1 - d.tlo i)) -
            As * (1 / 2 ^ 62 * (5 / 4)) * (d.tlo i * eu i)) =
        As * (1 - 1 / 2 ^ 48) * ∑ i ∈ Finset.range 19,
          (P0K * E i * g i false / As + P0K * E i * g i true / As) -
        As * (1 - 1 / 2 ^ 48) * ∑ i ∈ Finset.range 19, (w i : ℝ) * (1 - d.tlo i) -
        As * (1 / 2 ^ 62 * (5 / 4)) * ∑ i ∈ Finset.range 19, (d.tlo i : ℝ) * eu i := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
    have hm1' : 1 - (mbarQ : ℝ) ≤ ∑ i ∈ Finset.range 19,
        (P0K * E i * g i false / As + P0K * E i * g i true / As) := by
      rw [← sum_candC (fun p => P0K * E p.1 * g p.1 p.2 / As),
        ← Finset.sum_congr rfl fun p _ => hq p.1 p.2]
      exact hm1
    rw [e2] at hSum
    have k4 := mul_le_mul_of_nonneg_left hm1' (mul_nonneg hAs0.le (by norm_num) :
      (0 : ℝ) ≤ As * (1 - 1 / 2 ^ 48))
    have k5 := mul_le_mul_of_nonneg_left hv hAs0.le
    linarith
  have hv45 : (4 / 5 : ℝ) ≤ d.vlo := by
    have := (Rat.cast_le (K := ℝ)).2 hd.vlo45; push_cast at this; exact this
  have hv35 : (3 / 5 : ℝ) * d.vhi ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 hd.vhi35; push_cast at this; exact this
  have hvhi0 : (0 : ℝ) ≤ d.vhi := by exact_mod_cast hd.vhi0
  have hAv := mul_le_mul hAs1 hv45 (by norm_num) hAs0.le
  have hAv2 := mul_le_mul_of_nonneg_right hAs2 hvhi0
  have hA0 : (0 : ℝ) < A := by linarith
  have hA1 : (A : ℝ) ≤ 1 := by linarith
  have hA0q : (0 : ℚ) < A := by exact_mod_cast hA0
  set ρF : ℚ := (1 - A) ^ 128 with hρF
  have hρF0 : (0 : ℝ) ≤ ρF := by rw [hρF]; push_cast; exact pow_nonneg (by linarith) _
  have hρF1 : (ρF : ℝ) ≤ (3 / 5) ^ 128 := by
    rw [hρF]; push_cast; exact pow_le_pow_left₀ (by linarith) (by linarith) 128
  set lam : ℝ := (1 - ρF) * As / A with hlam
  have hlh : (1 : ℝ) ≤ d.lamhi * d.vlo := by
    exact_mod_cast hd.lamhi
  have hll : (d.lamlo : ℝ) * d.vhi ≤ 1 - (3 / 5) ^ 128 := by
    have := (Rat.cast_le (K := ℝ)).2 hd.lamlo; push_cast at this; exact this
  have hll0 : (0 : ℝ) ≤ d.lamlo := by exact_mod_cast hd.lamlo0
  have hlam1 : lam ≤ d.lamhi := by
    rw [hlam, div_le_iff₀ hA0]
    have hlh0 : (0 : ℝ) ≤ d.lamhi := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hAlo hlh0
    have h2 := mul_le_mul_of_nonneg_right hlh hAs0.le
    have h3 := mul_nonneg hρF0 hAs0.le
    linarith
  have hlam2 : (d.lamlo : ℝ) ≤ lam := by
    rw [hlam, le_div_iff₀ hA0]
    have h1 := mul_le_mul_of_nonneg_left hAhi hll0
    have h2 := mul_le_mul_of_nonneg_right hll hAs0.le
    have h3 := mul_le_mul_of_nonneg_right hρF1 hAs0.le
    linarith
  have hLeq : ∀ y, ((((if y = s then ρF else 0) + (1 - ρF) / A * wZz (sampS sm) S σq r (y - s) :
      ℚ)) : ℝ) = lam * (wZz (sampS sm) S σq r (y - s) : ℝ) / As +
        (if y = s then (ρF : ℝ) else 0) := fun y => by
    rw [hlam]; push_cast; field_simp; split_ifs <;> ring
  set F := candC.image fun p : ℕ × Bool => s + zOf p.1 p.2 with hF
  have hLout : ∀ y, y ∉ F → ((((if y = s then ρF else 0) +
      (1 - ρF) / A * wZz (sampS sm) S σq r (y - s) : ℚ)) : ℝ) = 0 := fun y hy => by
    have hys : y ≠ s := fun h => hy (Finset.mem_image.2 ⟨(0, false), by simp [candC], by
      simp [zOf, h]⟩)
    rw [wZz_outP sm S σq r (not_mem_candC hy)]
    simp [hys]
  have hlaw : ∀ p : ℕ × Bool, ((((if s + zOf p.1 p.2 = s then ρF else 0) +
      (1 - ρF) / A * wZz (sampS sm) S σq r (s + zOf p.1 p.2 - s) : ℚ)) : ℝ) =
        lam * (PiK p.1 * α p.1 p.2) / As + (if s + zOf p.1 p.2 = s then (ρF : ℝ) else 0) :=
    fun p => by rw [hLeq, add_sub_cancel_left, wZz_zOf, hwZ]
  have hlaw0 : ∀ y, 0 ≤ ((((if y = s then ρF else 0) +
      (1 - ρF) / A * wZz (sampS sm) S σq r (y - s) : ℚ)) : ℝ) := fun y => by
    have hw0 : 0 ≤ wZz (sampS sm) S σq r (y - s) := by
      unfold wZz wZ; split_ifs <;> positivity
    have hκ : (0 : ℚ) ≤ 1 - ρF := by
      have : (ρF : ℝ) ≤ 1 := hρF1.trans (by norm_num)
      exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - ρF)
    have hρ : (0 : ℚ) ≤ ρF := by exact_mod_cast hρF0
    exact Rat.cast_nonneg.2 (add_nonneg (by split_ifs <;> simp [hρ])
      (mul_nonneg (div_nonneg hκ hA0q.le) hw0))
  have hs0 : s ∈ F := Finset.mem_image.2 ⟨(0, false), by simp [candC], by simp [zOf]⟩
  have hite : ∑ p ∈ candC, (if s + zOf p.1 p.2 = s then (ρF : ℝ) else 0) = ρF := by
    simp_rw [add_zOf_eq_self]
    rw [Finset.sum_ite_eq' candC (0, false) (fun _ => (ρF : ℝ))]
    simp [candC]
  have hu : ((d.a : ℝ) - 2) * (d.u - 1) < 1 := by
    exact_mod_cast hd.u
  have hua : 1 ≤ (d.ua : ℝ) * (1 - ((d.a : ℝ) - 2) * (d.u - 1)) := by
    exact_mod_cast hd.ua
  have heta : ∀ i ≤ 18, (d.lamhi : ℝ) * d.thi i * (1 + 1 / 2 ^ 48) + rho0 i ≤ 1 + d.eta i ∧
      (0 : ℝ) ≤ d.eta i ∧ 1 + (d.eta i : ℝ) ≤ d.u := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := hd.eta i hi
    refine ⟨?_, by exact_mod_cast h2, by exact_mod_cast h3⟩
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have hbeta : ∀ i ≤ 18, 1 - (d.lamlo : ℝ) * d.tlo i * (1 - 1 / 2 ^ 48) ≤ d.beta i := fun i hi => by
    have := (Rat.cast_le (K := ℝ)).2 (hd.beta i hi).1; push_cast at this; exact this
  have hu1 : (1 : ℝ) ≤ d.u := by linarith [(heta 0 (by norm_num)).2.1, (heta 0 (by norm_num)).2.2]
  have hupow : (d.u : ℝ) ^ ((d.a : ℝ) - 2) ≤ d.ua := rpow_le_of_bern ha2 hu1 hu hua
  have hua0 : (0 : ℝ) ≤ d.ua := (Real.rpow_nonneg (by linarith) _).trans hupow
  set G : ℕ × Bool → ℝ := fun p => max ((d.a : ℝ) / 2 * d.ua * (d.eta p.1 : ℝ) ^ 2)
    (gB (d.lin p.1) d.a (d.beta p.1)) +
      gG (d.lin p.1) d.a ((d.lamlo : ℝ) * d.tlo p.1 * (1 / 2 ^ 62) / g p.1 p.2) with hG
  have hρ : ∀ i b, (if s + zOf i b = s then (ρF : ℝ) else 0) ≤
      (rho0 i : ℝ) * (P0K * E i * g i b / As) := fun i b => by
    split_ifs with h
    · have hz : zOf i b = 0 := by linarith
      have hi0 : i = 0 := by cases b <;> simp [zOf] at hz <;> omega
      have hb : b = false := by cases b <;> simp [zOf] at hz <;> first | rfl | omega
      subst hi0; subst hb
      have hDs := DZ_s_ge hσ1' hσ2 s hr0 hr1
      have e : DZ σq s r s = P0K * E 0 * g 0 false / As := by
        rw [← hq]; simp [DZ, zOf]
      rw [← e]
      simp only [rho0, ↓reduceIte]
      push_cast
      have := mul_le_mul_of_nonneg_left hDs (by positivity : (0 : ℝ) ≤ 8 * (3 / 5) ^ 128)
      linarith
    · exact mul_nonneg (by unfold rho0; split_ifs <;> norm_num) (hqs i b).le
  refine renyiDiv_le_split (by linarith) μ hσ0 candC (fun p => s + zOf p.1 p.2) (candC_inj s)
    _ G (m := mbarQ) (X := ε) hlaw0 hμ hLout ?_ ?_ ?_ ?_
  · refine le_of_eq ?_
    rw [Finset.sum_congr rfl fun p _ => hlaw p, Finset.sum_add_distrib, hite,
      ← Finset.sum_div, ← Finset.mul_sum, ← hA, hlam]
    field_simp
    ring
  · exact hm1
  · intro p hp
    have hi := candC_le hp
    rw [hlaw, hq]
    obtain ⟨ht0, htu, htl'⟩ := cand_ratio hP0 (hE0 p.1) (hg0 p.1 p.2) hAs0 (hα0 p.1 p.2)
      (hα p.1 p.2).1 (hα p.1 p.2).2 (hPi p.1 hi).1 (hPi p.1 hi).2 (htl p.1 hi).1 hlam2 hlam1
      hll0 (by split_ifs <;> simp [hρF0]) (hρ p.1 p.2) rfl
    exact ga_le (d.lin p.1) ha2 ht0 (htu.trans (heta p.1 hi).1) (heta p.1 hi).2.2
      (heta p.1 hi).2.1 hupow (htl'.trans (by linarith [hbeta p.1 hi]))
      (div_nonneg (mul_nonneg (mul_nonneg hll0 (htl p.1 hi).1) (by norm_num)) (hg0 p.1 p.2).le)
  · have hpair : ∀ i ∈ Finset.range 19,
        discreteGaussianPMF (σq : ℝ) ((s : ℝ) + r) (s + zOf i false) * G (i, false) +
          discreteGaussianPMF (σq : ℝ) ((s : ℝ) + r) (s + zOf i true) * G (i, true) ≤ d.C i :=
      fun i hi => by
        have hi' : i ≤ 18 := by simp only [Finset.mem_range] at hi; omega
        rw [hq, hq]
        simp only [hG]
        set M := max ((d.a : ℝ) / 2 * d.ua * (d.eta i : ℝ) ^ 2) (gB (d.lin i) d.a (d.beta i))
        have hM0 : 0 ≤ M := (mul_nonneg (mul_nonneg (by positivity) hua0) (sq_nonneg _)).trans
          (le_max_left _ _)
        have hx : ∀ b, 1 ≤ 2 * g i b * (27182818286 / 10 ^ 10 : ℝ) ^ n i := fun b => by
          have hxq : xOf falcon512S σq r i b ≤ n i := by
            have h1 : ((zOf i b : ℚ) - r) ^ 2 / (2 * σq ^ 2) ≤
                ((i : ℚ) + 1) ^ 2 / (2 * sm ^ 2) :=
              div_le_div₀ (by positivity) (zOf_sub_sq hr0 hr1 i b).2 (by positivity [hsm0])
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsm0.le hσ1 2) (by norm_num))
            rw [xOf_eq]; linarith [hn i hi']
          have hX := exp_le_nx hxq
          rw [hgd]
          have hex : Real.exp (-(xOf falcon512S σq r i b : ℝ)) * Real.exp (xOf falcon512S σq r i b)
              = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have h1 := mul_le_mul_of_nonneg_left hX (Real.exp_pos (-(xOf falcon512S σq r i b :
            ℝ))).le
          have h2 : 0 ≤ Real.exp (-(xOf falcon512S σq r i b : ℝ)) *
              (27182818286 / 10 ^ 10 : ℝ) ^ n i := by positivity
          have h3 := mul_le_mul_of_nonneg_right hc0' h2
          linarith
        have hlt : (0 : ℝ) ≤ d.lamlo * d.tlo i := mul_nonneg hll0 (htl i hi').1
        have g1 := gam_le (d.lin i) (a := d.a) (by positivity) hP0 (hE0 i) (hg0 i false) hAs0
          hlt hPA (hEu i hi') (hx false)
        have g2 := gam_le (d.lin i) (a := d.a) (by positivity) hP0 (hE0 i) (hg0 i true) hAs0
          hlt hPA (hEu i hi') (hx true)
        have hC1 := (Rat.cast_le (K := ℝ)).2 (hd.C i hi').1
        have hC2 := (Rat.cast_le (K := ℝ)).2 (hd.C i hi').2
        rw [Rat.cast_add, gamQ_cast] at hC1
        rw [Rat.cast_add, Rat.cast_mul, gBQ_cast, gamQ_cast] at hC2
        push_cast at hC1 hC2
        have hW0 : (0 : ℝ) ≤ w i := (add_pos (hqs i false) (hqs i true)).le.trans (hW i hi')
        have hWM : (w i : ℝ) * M ≤ d.C i - gamR (d.lin i) d.a (d.lamlo * d.tlo i) (eu i)
            ((27182818286 / 10 ^ 10) ^ n i) := by
          rw [mul_max_of_nonneg _ _ hW0]
          exact max_le (by linarith) (by linarith)
        have k1 := mul_le_mul_of_nonneg_right (hW i hi') hM0
        linarith
    have hsum := (Rat.cast_le (K := ℝ)).2 hd.sum
    push_cast at hsum
    rw [sum_candC]
    dsimp only
    linarith [Finset.sum_le_sum hpair]

/-- Falcon-1024's pair weights and exponent bounds meet their checks at every floor
`sm ≥ 1.298280334`. -/
theorem floor1024_ok {sm : ℚ} (hsm1 : 1298280334 / 10 ^ 9 ≤ sm) :
    (∀ i ≤ 1, 2 / (sm * cTh) ≤ wQ i) ∧
      ∀ i : ℕ, i ≤ 18 → ((i : ℚ) + 1) ^ 2 / (2 * sm ^ 2) - (i ^ 2 : ℕ) * kS ≤ nx i := by
  have hc : (0 : ℚ) < cTh := by norm_num [cTh]
  refine ⟨fun i hi => le_trans ?_ (pair_weight_check01 hi), fun i hi => le_trans ?_ (nx_check hi)⟩
  · exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hc)
      (mul_le_mul_of_nonneg_right hsm1 hc.le)
  · exact sub_le_sub_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr)) _

/-- **The per-call bound** at `σ̄ ∈ [sm, σmax]`, `t̄ = s + r`, from a table's numerals: the law of
`samplerZ (sampS sm)` (the fuel cut included) against `D_{σ̄,t̄}`. -/
theorem hs_bound (d : HSCert) {ε : ℚ} (hd : d.Ok ε) {sm : ℚ} (hsm : SminOk sm)
    (hsm1 : 1298280334 / 10 ^ 9 ≤ sm) (S : SampChoices) (hS : S.shiftRej = true)
    (htau : ∀ i ≤ 18,
      (d.tlo i : ℝ) * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)) ≤
          pdtZ (falcon512S.tab S.base) i ∧
        (pdtZ (falcon512S.tab S.base) i : ℝ) ≤
          d.thi i * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)))
    {σq r : ℚ} (hσ1 : sm ≤ σq) (hσ2 : σq ≤ falcon512S.σmax) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s : ℤ) (μ : Measure ℤ)
    (hμ : ∀ y, μ {y} = ENNReal.ofReal
      ((((if y = s then (1 - accZ (sampS sm) S σq r) ^ 128 else 0) +
        (1 - (1 - accZ (sampS sm) S σq r) ^ 128) / accZ (sampS sm) S σq r *
          wZz (sampS sm) S σq r (y - s) : ℚ)) : ℝ)) :
    renyiDiv d.a μ (discreteGaussianMeasure σq ((s : ℝ) + r)) ≤ ENNReal.ofReal (Real.exp ε) :=
  hs_boundG d hd hsm (floor1024_ok hsm1).1 (fun _ h2 hi => pair_weight_check h2 hi)
    (floor1024_ok hsm1).2 S hS htau hσ1 hσ2 hr0 hr1 s μ hμ

/-- SamplerZ's inputs: `σ̄` in range gives `sm ≤ σ̄ ≤ σmax`, and `t̄ = ⌊t̄⌋ + r` with
`r ∈ [0, 1)`. -/
theorem sampIn_bounds {sm : ℚ} {σ : Fx 64} (hσ : inRangeB (sampS sm) σ = true) (t : Fx 64) :
    (sm ≤ σ.toRat ∧ σ.toRat ≤ falcon512S.σmax) ∧ 0 ≤ t.toRat - t.toInt .floor ∧
      t.toRat - t.toInt .floor < 1 := by
  have hσb := hσ
  simp only [inRangeB, Bool.and_eq_true, decide_eq_true_eq] at hσb
  have hs : t.toInt .floor = ⌊t.toRat⌋ := toInt_floor_eq t
  exact ⟨hσb, by rw [hs]; exact sub_nonneg.2 (Int.floor_le _),
    by rw [hs]; linarith [Int.lt_floor_add_one t.toRat]⟩

/-- **The per-call bound** of `samplerZ (sampS sm)` with shift rejection from a table's numerals
at pair weights `w` and exponent bounds `n` checked at the floor `sm`, at every `σ̄` in range and
every `t̄`. -/
theorem hs_coreG (d : HSCert) {w : ℕ → ℚ} {n : ℕ → ℕ} {ε : ℚ} (hd : d.OkG w n ε) {sm : ℚ}
    (hsm : SminOk sm) (hw0 : ∀ i ≤ 1, 2 / (sm * cTh) ≤ w i)
    (hw : ∀ i, 2 ≤ i → i ≤ 18 →
      ((eHi ^ i) ^ i + (eHi ^ i) ^ (i + 1)) / (cTh * (18205 / 10000)) ≤ w i)
    (hn : ∀ i : ℕ, i ≤ 18 → ((i : ℚ) + 1) ^ 2 / (2 * sm ^ 2) - (i ^ 2 : ℕ) * kS ≤ n i)
    {m : Type → Type*} [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (S : SampChoices) (hS : S.shiftRej = true)
    (htau : ∀ i ≤ 18,
      (d.tlo i : ℝ) * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)) ≤
          pdtZ (falcon512S.tab S.base) i ∧
        (pdtZ (falcon512S.tab S.base) i : ℝ) ≤
          d.thi i * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)))
    (ub : ℕ → m ℕ) (hub : UnifBits ub) (σ t : Fx 64) (hσ : inRangeB (sampS sm) σ = true) :
    renyiDiv d.a 𝒟[samplerZ (sampS sm) S ub σ t]
        (discreteGaussianMeasure σ.toReal t.toReal) ≤ ENNReal.ofReal (Real.exp ε) := by
  obtain ⟨hσb, hr0, hr1⟩ := sampIn_bounds hσ t
  have htR : t.toReal = ((t.toInt .floor : ℤ) : ℝ) + ((t.toRat - t.toInt .floor : ℚ) : ℝ) := by
    rw [Fx.toReal_eq_toRat]; push_cast; ring
  rw [Fx.toReal_eq_toRat σ, htR]
  exact hs_boundG d hd hsm hw0 hw hn S hS htau hσb.1 hσb.2 hr0 hr1 _ _
    (fun y => samplerZ_law (sampS sm) S (tab_okB _) ub hub σ t y)

/-- **The per-call bound** of `samplerZ falcon1024S` with shift rejection from a table's
numerals, at every `σ̄` in range and every `t̄`. -/
theorem hs_core (d : HSCert) {ε : ℚ} (hd : d.Ok ε) {m : Type → Type*} [Monad m]
    [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m] (S : SampChoices)
    (hS : S.shiftRej = true)
    (htau : ∀ i ≤ 18,
      (d.tlo i : ℝ) * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)) ≤
          pdtZ (falcon512S.tab S.base) i ∧
        (pdtZ (falcon512S.tab S.base) i : ℝ) ≤
          d.thi i * pdtZ (falcon512S.tab S.base) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)))
    (ub : ℕ → m ℕ) (hub : UnifBits ub) (σ t : Fx 64) (hσ : inRangeB falcon1024S σ = true) :
    renyiDiv d.a 𝒟[samplerZ falcon1024S S ub σ t]
        (discreteGaussianMeasure σ.toReal t.toReal) ≤ ENNReal.ofReal (Real.exp ε) :=
  have h := floor1024_ok (sm := falcon1024S.σmin) (by norm_num [falcon1024S, sampS, falcon512S])
  hs_coreG d hd sminOk1024 h.1 (fun _ h2 hi => pair_weight_check h2 hi) h.2 S hS htau ub hub σ t hσ

/-- Numerators over `2⁹⁰` of the `η_i`, 72-bit table. -/
def etaN72 : List ℕ :=
  [8797142449641, 8797178192843, 8797303101951, 8797511738385, 8797807608817, 8798162749232,
   8798633139104, 8798716816518, 8793305896431, 8683234317243, 8451858008562, 0, 0, 0, 0, 0, 0, 0,
   0]

/-- Numerators over `2⁹⁰` of the `β_i`, 72-bit table. -/
def betaN72 : List ℕ :=
  [8797667389087, 8797709682739, 8797818884189, 8798000432018, 8798250819555, 8798598010814,
   8798986026322, 8799916827992, 8806498300870, 8917896506554, 9150755515436, 62002018722562,
   1823073745089974, 26141589744315757, 2116412030514181893, 56515108220289534363,
   32831658562892465944877, 429310829163234009822757, 4046231152292184772262490]

/-- Numerators over `2⁹⁰` of the contributions `C i`, 72-bit table. -/
def CN72 : List ℕ :=
  [27, 27, 9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2384, 2774, 559]

/-- Numerators over `2⁹⁰` of the `η_i`, 79-bit table. -/
def etaN79 : List ℕ :=
  [8797134967615, 8797176878778, 8797302753902, 8797512540031, 8797806253912, 8798183728662,
   8798644605319, 8799186982652, 8799794094026, 8799930831501, 8797054637751, 8682032045672,
   8707367810406, 0, 0, 0, 0, 0, 0]

/-- Numerators over `2⁹⁰` of the `β_i`, 79-bit table. -/
def betaN79 : List ℕ :=
  [8798888886096, 8798925011787, 8799033247221, 8799213645355, 8799466189443, 8799791046367,
   8800188575090, 8800660676842, 8801224118258, 8802414007279, 8806772901229, 8923434267215,
   8899893350093, 539620929524942, 18429681416482555, 3052422618049968825, 60696647861977892744,
   36699557444892255522341, 4046231152292185983850310]

/-- Numerators over `2⁹⁰` of the contributions `C i`, 79-bit table. -/
def CN79 : List ℕ :=
  [168, 168, 57, 26, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 130, 559]

/-- The 72-bit table's numerals (order `1280`). -/
def cert72 : HSCert where
  a := 1280
  tlo := tauLo .b72
  thi := tauHi .b72
  vlo := 1237940039285375875803185689 / 2 ^ 90
  vhi := 1237940039285384674520002206 / 2 ^ 90
  lamlo := 1237940039285375875278246241 / 2 ^ 90
  lamhi := 1237940039285384673995062760 / 2 ^ 90
  eta i := etaN72.getD i 0 / 2 ^ 90
  beta i := betaN72.getD i 0 / 2 ^ 90
  u := 1237940039285389073615940742 / 2 ^ 90
  ua := 1237940039296625034990736370 / 2 ^ 90
  lin i := i == 18
  C i := CN72.getD i 0 / 2 ^ 90

/-- The 79-bit table's numerals (order `8192`). -/
def cert79 : HSCert where
  a := 8192
  tlo := tauLo .b79
  thi := tauHi .b79
  vlo := 1237940039285375875810667715 / 2 ^ 90
  vhi := 1237940039285384675741499215 / 2 ^ 90
  lamlo := 1237940039285375874056749232 / 2 ^ 90
  lamhi := 1237940039285384673987580734 / 2 ^ 90
  eta i := etaN79.getD i 0 / 2 ^ 90
  beta i := betaN79.getD i 0 / 2 ^ 90
  u := 1237940039285389074829955725 / 2 ^ 90
  ua := 1237940039357451708413313330 / 2 ^ 90
  lin i := i == 18
  C i := CN79.getD i 0 / 2 ^ 90

theorem cert72_tlo : ∀ i ≤ 18, 0 ≤ cert72.tlo i ∧ cert72.tlo i ≤ 1 := by
  intro i hi
  interval_cases i <;> norm_num [cert72, tauLo, tauLoN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_vhi : ∀ i ≤ 18, cert72.thi i * (1 + 1 / 2 ^ 48) ≤ cert72.vhi := by
  intro i hi
  interval_cases i <;> norm_num [cert72, tauHi, tauHiN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_vlo : cert72.vlo ≤ (1 - 1 / 2 ^ 48) *
    (1 - mbarQ - ∑ i ∈ Finset.range 19, wQ i * (1 - cert72.tlo i)) -
    1 / 2 ^ 62 * (5 / 4) * ∑ i ∈ Finset.range 19, cert72.tlo i * eu i := by
  norm_num [cert72, Finset.sum_range_succ, mbarQ, wQ, wN, tauLo, tauLoN, eu, euN,
      List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_eta : ∀ i ≤ 18,
    cert72.lamhi * cert72.thi i * (1 + 1 / 2 ^ 48) + rho0 i ≤ 1 + cert72.eta i ∧
    0 ≤ cert72.eta i ∧ 1 + cert72.eta i ≤ cert72.u := by
  intro i hi
  interval_cases i <;> norm_num [cert72, tauHi, tauHiN, rho0, etaN72, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert72_beta : ∀ i ≤ 18, 1 - cert72.lamlo * cert72.tlo i * (1 - 1 / 2 ^ 48) ≤ cert72.beta i ∧
    0 ≤ cert72.beta i := by
  intro i hi
  interval_cases i <;> norm_num [cert72, tauLo, tauLoN, betaN72, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert72_C : ∀ i ≤ 18, wQ i * ((cert72.a : ℚ) / 2 * cert72.ua * cert72.eta i ^ 2) +
      gamQ (cert72.lin i) cert72.a cert72.lamlo (cert72.tlo i) (eu i) (nx i) ≤ cert72.C i ∧
    wQ i * gBQ (cert72.lin i) cert72.a (cert72.beta i) +
      gamQ (cert72.lin i) cert72.a cert72.lamlo (cert72.tlo i) (eu i) (nx i) ≤ cert72.C i := by
  intro i hi
  interval_cases i <;> norm_num [cert72, wQ, wN, gBQ, gamQ, tauLo, tauLoN, eu, euN, nx, nxN,
    etaN72, betaN72, CN72, List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_sum : mbarQ + ∑ i ∈ Finset.range 19, cert72.C i ≤ 6500 / 2 ^ 90 := by
  norm_num [cert72, Finset.sum_range_succ, mbarQ, CN72, List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_ok : cert72.Ok (6500 / 2 ^ 90) where
  ha := by norm_num [cert72]
  vlo45 := by norm_num [cert72]
  vhi0 := by norm_num [cert72]
  vhi35 := by norm_num [cert72]
  lamhi := by norm_num [cert72]
  lamlo := by norm_num [cert72]
  lamlo0 := by norm_num [cert72]
  u := by norm_num [cert72]
  ua := by norm_num [cert72]
  tlo := cert72_tlo
  vhi := cert72_vhi
  vlo := cert72_vlo
  eta := cert72_eta
  beta := cert72_beta
  C := cert72_C
  sum := cert72_sum

theorem cert79_tlo : ∀ i ≤ 18, 0 ≤ cert79.tlo i ∧ cert79.tlo i ≤ 1 := by
  intro i hi
  interval_cases i <;> norm_num [cert79, tauLo, tauLoN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_vhi : ∀ i ≤ 18, cert79.thi i * (1 + 1 / 2 ^ 48) ≤ cert79.vhi := by
  intro i hi
  interval_cases i <;> norm_num [cert79, tauHi, tauHiN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_vlo : cert79.vlo ≤ (1 - 1 / 2 ^ 48) *
    (1 - mbarQ - ∑ i ∈ Finset.range 19, wQ i * (1 - cert79.tlo i)) -
    1 / 2 ^ 62 * (5 / 4) * ∑ i ∈ Finset.range 19, cert79.tlo i * eu i := by
  norm_num [cert79, Finset.sum_range_succ, mbarQ, wQ, wN, tauLo, tauLoN, eu, euN,
      List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_eta : ∀ i ≤ 18,
    cert79.lamhi * cert79.thi i * (1 + 1 / 2 ^ 48) + rho0 i ≤ 1 + cert79.eta i ∧
    0 ≤ cert79.eta i ∧ 1 + cert79.eta i ≤ cert79.u := by
  intro i hi
  interval_cases i <;> norm_num [cert79, tauHi, tauHiN, rho0, etaN79, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert79_beta : ∀ i ≤ 18, 1 - cert79.lamlo * cert79.tlo i * (1 - 1 / 2 ^ 48) ≤ cert79.beta i ∧
    0 ≤ cert79.beta i := by
  intro i hi
  interval_cases i <;> norm_num [cert79, tauLo, tauLoN, betaN79, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert79_C : ∀ i ≤ 18, wQ i * ((cert79.a : ℚ) / 2 * cert79.ua * cert79.eta i ^ 2) +
      gamQ (cert79.lin i) cert79.a cert79.lamlo (cert79.tlo i) (eu i) (nx i) ≤ cert79.C i ∧
    wQ i * gBQ (cert79.lin i) cert79.a (cert79.beta i) +
      gamQ (cert79.lin i) cert79.a cert79.lamlo (cert79.tlo i) (eu i) (nx i) ≤ cert79.C i := by
  intro i hi
  interval_cases i <;> norm_num [cert79, wQ, wN, gBQ, gamQ, tauLo, tauLoN, eu, euN, nx, nxN,
    etaN79, betaN79, CN79, List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_sum : mbarQ + ∑ i ∈ Finset.range 19, cert79.C i ≤ 1800 / 2 ^ 90 := by
  norm_num [cert79, Finset.sum_range_succ, mbarQ, CN79, List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_ok : cert79.Ok (1800 / 2 ^ 90) where
  ha := by norm_num [cert79]
  vlo45 := by norm_num [cert79]
  vhi0 := by norm_num [cert79]
  vhi35 := by norm_num [cert79]
  lamhi := by norm_num [cert79]
  lamlo := by norm_num [cert79]
  lamlo0 := by norm_num [cert79]
  u := by norm_num [cert79]
  ua := by norm_num [cert79]
  tlo := cert79_tlo
  vhi := cert79_vhi
  vlo := cert79_vlo
  eta := cert79_eta
  beta := cert79_beta
  C := cert79_C
  sum := cert79_sum

/-- The orders of `HS`: `1280` (72-bit table), `8192` (79-bit table). -/
noncomputable def aSCert : BaseBits → ℝ
  | .b72 => 1280
  | .b79 => 8192

/-- The per-call bounds of `HS`: `6500/2⁹⁰` (72-bit table), `1800/2⁹⁰` (79-bit table). -/
noncomputable def εSCert : BaseBits → ℝ
  | .b72 => 6500 / 2 ^ 90
  | .b79 => 1800 / 2 ^ 90

/-- **`HS`** at `a_S = 1280`, `ε_S = 6500/2⁹⁰` (72-bit table) and `a_S = 8192`,
`ε_S = 1800/2⁹⁰` (79-bit table): per SamplerZ call at Falcon-1024 with shift rejection, every `σ̄`
in range and every `t̄`, `R_{a_S}(samplerZ ‖ D_{σ̄,t̄}) ≤ exp ε_S` on uniform bits, the fuel cut
included. -/
theorem hs1024 : HS.{u} aSCert εSCert := by
  intro m _ _ _ _ SC hS ub hub σ t hσ
  rcases hb : SC.base with _ | _
  · rw [show aSCert .b72 = ((cert72.a : ℕ) : ℝ) by norm_num [aSCert, cert72],
      show εSCert .b72 = (((6500 / 2 ^ 90 : ℚ)) : ℝ) by norm_num [εSCert]]
    exact hs_core cert72 cert72_ok SC hS (fun i hi => by rw [hb]; exact tau_mem .b72 hi) ub hub σ t
      hσ
  · rw [show aSCert .b79 = ((cert79.a : ℕ) : ℝ) by norm_num [aSCert, cert79],
      show εSCert .b79 = (((1800 / 2 ^ 90 : ℚ)) : ℝ) by norm_num [εSCert]]
    exact hs_core cert79 cert79_ok SC hS (fun i hi => by rw [hb]; exact tau_mem .b79 hi) ub hub σ t
      hσ

end FalconPrecision.Q64

