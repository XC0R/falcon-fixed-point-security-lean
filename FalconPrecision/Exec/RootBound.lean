/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.HybridTree

/-! # The root factor bound of ePrint 2026/1531 eq. (40)

The root factor of the true tree of a raw key is `k̂ = g10/g00 = (Ĝĝ⋆ + F̂f̂⋆)/(f̂f̂⋆ + ĝĝ⋆)`
(`RawKey.trueTree`). Without the Suggested check `‖k̂‖∞ ≤ γroot` (ePrint 2026/1531 Table 5, §8.6,
p. 43) the paper bounds it by eq. (40), `√2·γF,G·γhybrid/√q`, from the Yes checks
`‖F̂‖∞, ‖Ĝ‖∞ ≤ γF,G` (§8.4) and `αhybrid ≤ γhybrid` (§8.5): by Cauchy–Schwarz
`|g10| ≤ γF,G·(|f̂| + |ĝ|) ≤ γF,G·√2·√g00`, and `g00 ≥ q/αhybrid²` (eq. (7)).

* `RawKey.norm_g10_div_g00_sq_le`: with `fG - gF = q` (`ntruB`), `HybridLe α` and
  `‖F̂‖, ‖Ĝ‖ ≤ BF` at every slot, `‖g10/g00‖² ≤ 2·BF²·α²/q`;
  `RawKey.norm_g10_div_g00_le` (`0 < α`): eq. (40), `‖g10/g00‖ ≤ √2·BF·α/√q`.
* `RawKey.root_le512`: Falcon-512 (`α = 4`, `BF = 3500`, p. 19): `‖g10/g00‖ ≤ 178.61` (eq. (40):
  `178.601…`). `RawKey.root_le1024`: Falcon-1024 (`α² ≤ 2¹⁹/q`, `BF = 7365`, ePrint 2026/2431 §3.3,
  p. 8): `‖g10/g00‖ ≤ 613.71` (`613.70006…`).

Not proved here: that any key satisfies `ntruB`, `HybridLe` or the `‖F̂‖, ‖Ĝ‖` bounds; anything
about the computed (stored) root factor (`Exec.ExpandErrTree`). -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.HopB ComplexConjugate

namespace FalconPrecision.Exec

/-- **The root factor bound, squared** (ePrint 2026/1531 eq. (40), p. 43): for a raw key with
`fG - gF = q`, `HybridLe α` and `‖F̂‖, ‖Ĝ‖ ≤ BF` at every slot, `‖g10/g00‖² ≤ 2·BF²·α²/q`. -/
theorem RawKey.norm_g10_div_g00_sq_le {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true)
    {α BF : ℝ} (hk : k.HybridLe α) (hF : ∀ o, ‖fftZ k.F o‖ ≤ BF)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ BF) (o : Out logn) :
    ‖k.g10 o / k.g00 o‖ ^ 2 ≤ 2 * BF ^ 2 * α ^ 2 / 12289 := by
  have hu := k.fgNormSq_pos hn o
  have hq : 12289 / k.fgNormSq o ≤ α ^ 2 := (le_max_right _ _).trans (hk o)
  have h10 : ‖k.g10 o‖ ≤ BF * (‖fftZ k.f o‖ + ‖fftZ k.g o‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have m1 := mul_le_mul_of_nonneg_right (hG o) (norm_nonneg (fftZ k.g o))
    have m2 := mul_le_mul_of_nonneg_right (hF o) (norm_nonneg (fftZ k.f o))
    linarith [m1, m2]
  have hab : (‖fftZ k.f o‖ + ‖fftZ k.g o‖) ^ 2 ≤ 2 * k.fgNormSq o := by
    have e : 2 * k.fgNormSq o - (‖fftZ k.f o‖ + ‖fftZ k.g o‖) ^ 2 =
        (‖fftZ k.f o‖ - ‖fftZ k.g o‖) ^ 2 := by unfold RawKey.fgNormSq; ring
    linarith [e, sq_nonneg (‖fftZ k.f o‖ - ‖fftZ k.g o‖)]
  have h1 : ‖k.g10 o‖ ^ 2 ≤ BF ^ 2 * (2 * k.fgNormSq o) := by
    have := pow_le_pow_left₀ (norm_nonneg _) h10 2
    rw [mul_pow] at this
    exact this.trans (mul_le_mul_of_nonneg_left hab (sq_nonneg BF))
  have h2 : 12289 ≤ α ^ 2 * k.fgNormSq o := by rwa [div_le_iff₀ hu] at hq
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * BF ^ 2 * k.fgNormSq o)
  rw [k.g00_eq_fgNormSq, norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le, div_pow,
    div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  linarith [h1, h3]

/-- **The root factor bound** (ePrint 2026/1531 eq. (40), p. 43): for a raw key with `fG - gF = q`,
`HybridLe α` at `0 < α` and `‖F̂‖, ‖Ĝ‖ ≤ BF` at every slot, `‖g10/g00‖ ≤ √2·BF·α/√q`. -/
theorem RawKey.norm_g10_div_g00_le {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true)
    {α BF : ℝ} (hα : 0 < α) (hk : k.HybridLe α) (hF : ∀ o, ‖fftZ k.F o‖ ≤ BF)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ BF) (o : Out logn) :
    ‖k.g10 o / k.g00 o‖ ≤ √2 * BF * α / √12289 := by
  have hBF : 0 ≤ BF := (norm_nonneg _).trans (hF o)
  have e : (√2 * BF * α / √12289) ^ 2 = 2 * BF ^ 2 * α ^ 2 / 12289 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [e]
  exact k.norm_g10_div_g00_sq_le hn hk hF hG o

/-- **Falcon-512's root factor bound** (eq. (40) at `γhybrid = 4`, `γF,G = 3500`, ePrint 2026/1531
p. 19: `178.601…`): `ntruB`, `HybridLe 4` and `‖F̂‖, ‖Ĝ‖ ≤ 3500` give `‖g10/g00‖ ≤ 178.61`. -/
theorem RawKey.root_le512 {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true)
    (hk : k.HybridLe 4) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 3500) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 3500)
    (o : Out logn) : ‖k.g10 o / k.g00 o‖ ≤ 17861 / 100 :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1
    ((k.norm_g10_div_g00_sq_le hn hk hF hG o).trans (by norm_num))

/-- **Falcon-1024's root factor bound** (eq. (40) at `γhybrid² ≤ 2¹⁹/q`, `γF,G = 7365`, ePrint
2026/2431 §3.3, p. 8: `613.70006…`): `ntruB`, `HybridLe α` with `α² ≤ 2¹⁹/q` and
`‖F̂‖, ‖Ĝ‖ ≤ 7365` give `‖g10/g00‖ ≤ 613.71`. -/
theorem RawKey.root_le1024 {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true) {α : ℝ}
    (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365) (o : Out logn) : ‖k.g10 o / k.g00 o‖ ≤ 61371 / 100 := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1
    ((k.norm_g10_div_g00_sq_le hn hk hF hG o).trans ?_)
  have m := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2 * 7365 ^ 2 / 12289)
  linarith [m]

end FalconPrecision.Exec
