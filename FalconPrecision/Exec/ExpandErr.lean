/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.Check64
public import FalconPrecision.Exec.HybridTree
public import FalconPrecision.Errors.LDLFx

/-! # Errors of the executable key expansion at 64 fraction bits

Per-operation and per-step errors of `expandC P 64` (`Exec.KeyExpand`), the stored tree at 64
fraction bits (`storeC P 0`), against exact ffLDL⋆ (`ffldl`). Every rounding is bounded by
`2⁻⁶⁴` (`RMode.e ≤ 1`), so the bounds hold for every rounding rule `P.rm`, `P.rc`; the tables
enter through `twOkN P.rc N` (within `0.7072·2⁻⁶⁴`, `tws_errN`, `fftW_errN`).

Operations: `Cx.divR_err` (both division modes: `(‖z‖ + 2)·2⁻⁶⁴`), `Cx.normSqR_err`, and the
imaginary parts: a diagonal value is real exactly (`Cx.divR_im`, `xhalf_add_err`). FFT:
`fftC_err` (`fftC P 64 = fftW (cOf P)`). Root: `xgram_sq_err` (`g00`, `g11`), `xgram10_err`,
`xgram00_rel` (relative error of `g00` from `(‖ĝ‖ + ‖f̂‖)² ≤ 2·g00`), `xrootL_err` (the root factor
`g10/g00`), `xrootD_ntru_err` (`D11 = q²/g00`), `xrootD_plain_err` (`D11 = g11 - |g10|²/g00`).
Inner step (ePrint 2026/1531 Alg. 5 l. 8-11 on a split pair `x̂, ŷ` of computed real values):
`xhalf_add_err` (`D̂00 = (x̂ + ŷ)/2` within `2⁻⁶⁴`), `xsplit_hm_err` (`D̂11` within `εH` of the
harmonic mean `hm x̂ ŷ`, through `g_err` of `LDLFx`), `xsplit_factor_err` (the factor against the
exact `ζ·(x - y)/(x + y)`, through `xratio_rel`), `xleaf_err` (the leaf `σ/√D` relative to the
exact one). With `Exec.ExpandErrTree` they give, for the executable computation, the counterpart
of the root and step premises of `tree_rel` (`LDLTree`), at that file's constants;
`falcon512_leaf`'s `hroot` (`2⁻⁴⁵`) and `hstep` (`2⁻³⁵`) are not met at these constants.

Not proved here: the tree bounds (`Exec.ExpandErrTree`); the exact bounds the root lemmas take as
hypotheses (`‖f̂‖`, `‖F̂‖`, the root factor bound of ePrint 2026/1531 eq. (40)); anything about the
balls of `expandB` (`check`'s radius tests); word sizes (unbounded `Int`); `n > 0`. -/

@[expose] public section

namespace FalconPrecision.Exec

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFTDef FalconPrecision.Errors.HopB
  FalconPrecision.Errors.LDL ComplexConjugate

theorem RMode.rdiv_zero (r : RMode) {d : ℤ} (hd : 0 < d) : r.rdiv 0 d = 0 := by
  simp [RMode.rdiv, RMode.pick, compareOfLessAndEq, hd]

theorem Fx.m_pos {f : ℕ} {x : Fx f} (h : 0 < x.toReal) : 0 < x.m := by
  rw [Fx.toReal] at h
  exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).1 h

namespace Cx

theorem toC_of_im {z : Cx 64} (h : z.im.m = 0) : z.toC = (z.re.toReal : ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  change (z.im.m : ℝ) / 2 ^ 64 = 0
  simp [h]

theorem divR_im (rm : RMode) (dm : DivMode) {z : Cx 64} {d : Fx 64} (hz : z.im.m = 0)
    (hd : 0 < d.m) : (z.divR rm dm d).im.m = 0 := by
  cases dm
  · simp [Cx.divR, Fx.div, hd, hz, RMode.rdiv_zero rm hd]
  · change rm.rdiv (z.im.m * _) (2 ^ 64) = 0
    rw [hz, zero_mul]
    exact RMode.rdiv_zero rm (by positivity)

/-- **Division error**: `(‖z‖ + 2)·2⁻⁶⁴` in both modes. -/
theorem divR_err (rm : RMode) (dm : DivMode) (z : Cx 64) {d : Fx 64} (hd : d.m ≠ 0) :
    ‖(z.divR rm dm d).toC - z.toC / d.toReal‖ ≤ (‖z.toC‖ + 2) / 2 ^ 64 := by
  have hu : ∀ e : ℝ, e ≤ (1 : ℝ) → e / 2 ^ 64 ≤ 1 / 2 ^ 64 := fun e he =>
    div_le_div_of_nonneg_right he (by positivity)
  have hz0 : 0 ≤ ‖z.toC‖ / 2 ^ 64 := by positivity
  cases dm with
  | direct =>
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := (Fx.div_err rm z.re d hd).trans (hu _ rm.e_le_one)
    have h2 := (Fx.div_err rm z.im d hd).trans (hu _ rm.e_le_one)
    simp only [Cx.divR, Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, toC_re, toC_im]
    rw [add_div]
    linarith [h1, h2]
  | invMul =>
    set i := (Fx.ofInt 1 : Fx 64).div rm d
    have hi : |i.toReal - 1 / d.toReal| ≤ 1 / 2 ^ 64 := by
      have := (Fx.div_err rm (Fx.ofInt 1) d hd).trans (hu _ rm.e_le_one)
      rwa [Fx.toReal_ofInt, Int.cast_one] at this
    have h1 : ‖(z.divR rm .invMul d).toC - z.toC * (i.toReal : ℂ)‖ ≤ 2 / 2 ^ 64 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have a1 := Fx.mul_err1 rm z.re i
      have a2 := Fx.mul_err1 rm z.im i
      simp only [Cx.divR, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, toC_re, toC_im, mul_zero, sub_zero, zero_add]
      linarith [a1, a2]
    have h2 : ‖z.toC * (i.toReal : ℂ) - z.toC / d.toReal‖ ≤ ‖z.toC‖ * (1 / 2 ^ 64) := by
      rw [show z.toC * (i.toReal : ℂ) - z.toC / d.toReal =
          z.toC * ((i.toReal - 1 / d.toReal : ℝ) : ℂ) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (z.toC * (i.toReal : ℂ)) _
      _ ≤ 2 / 2 ^ 64 + ‖z.toC‖ * (1 / 2 ^ 64) := add_le_add h1 h2
      _ = _ := by ring

theorem normSqR_err (rm : RMode) (z : Cx 64) :
    |(z.normSqR rm).re.toReal - ‖z.toC‖ ^ 2| ≤ 2 / 2 ^ 64 := by
  have a1 := abs_le.1 (Fx.mul_err1 rm z.re z.re)
  have a2 := abs_le.1 (Fx.mul_err1 rm z.im z.im)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Cx.normSqR, Fx.toReal_add, toC_re, toC_im]
  rw [abs_le]
  constructor <;> linarith [a1, a2]

end Cx

theorem xsq_norm_sub_le {z w : ℂ} {E : ℝ} (h : ‖z - w‖ ≤ E) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * ‖w‖ * E + E ^ 2 := by
  have h1 := (abs_norm_sub_norm_le z w).trans h
  have hE : 0 ≤ E := (norm_nonneg _).trans h
  rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring, abs_mul]
  have h2 : |‖z‖ + ‖w‖| ≤ 2 * ‖w‖ + E := by
    rw [abs_of_nonneg (by positivity)]; linarith [(abs_le.1 h1).2]
  nlinarith [mul_le_mul h1 h2 (abs_nonneg _) hE]

/-! ## FFT -/

theorem fftC_eq_fftW (P : XChoices) : ∀ (L : ℕ) (a : Fin (2 ^ L) → ℤ),
    fftC P 64 L a = fftW (cOf P) L a
  | 0, _ => rfl
  | L + 1, a => by
    simp only [fftC, fftW, fftC_eq_fftW P L]
    rfl

/-- **FFT error of key expansion** (`fftW_errN` on `fftC P 64 = fftW (cOf P)`). -/
theorem fftC_err (P : XChoices) {N : ℕ} (htw : twOkN P.rc N = true) (B : ℝ) {L : ℕ}
    (hL : L ≤ N) (a : Fin (2 ^ L) → ℤ) (ha : ∀ o, ‖fftZ a o‖ ≤ B) (o : Out L) :
    ‖(fftC P 64 L a o).toC - fftZ a o‖ ≤ 4 ^ L * (7072 / 10000 / 2 ^ 64 * B + 4 / 2 ^ 64) := by
  rw [fftC_eq_fftW]
  exact fftW_errN (cOf P) rfl htw B L hL a ha o

/-! ## The root -/

/-- `‖ĝ‖² + ‖f̂‖²` (`g00`; `g11` from `Ĝ`, `F̂`): real, within `2E(‖ĝ‖ + ‖f̂‖) + 2E² + 4·2⁻⁶⁴`. -/
theorem xgram_sq_err (rm : RMode) (gc fc : Cx 64) (g f : ℂ) {E : ℝ} (hg : ‖gc.toC - g‖ ≤ E)
    (hf : ‖fc.toC - f‖ ≤ E) :
    ((gc.normSqR rm).add (fc.normSqR rm)).im.m = 0 ∧
      |((gc.normSqR rm).add (fc.normSqR rm)).re.toReal - (‖g‖ ^ 2 + ‖f‖ ^ 2)| ≤
        2 * E * (‖g‖ + ‖f‖) + 2 * E ^ 2 + 4 / 2 ^ 64 := by
  refine ⟨by simp [Cx.add, Cx.normSqR, Fx.add], ?_⟩
  have a1 := abs_le.1 (Cx.normSqR_err rm gc)
  have a2 := abs_le.1 (Cx.normSqR_err rm fc)
  have s1 := abs_le.1 (xsq_norm_sub_le hg)
  have s2 := abs_le.1 (xsq_norm_sub_le hf)
  simp only [Cx.add, Fx.toReal_add]
  rw [abs_le]
  constructor <;> linarith [a1, a2, s1, s2]

/-- The relative error of `g00` (slot-correlated: `(‖ĝ‖ + ‖f̂‖)² ≤ 2·g00`, `κ²·lo ≥ 2`). -/
theorem xgram00_rel {g f : ℂ} {E κ lo ρ s : ℝ}
    (hs : |s - (‖g‖ ^ 2 + ‖f‖ ^ 2)| ≤ 2 * E * (‖g‖ + ‖f‖) + 2 * E ^ 2 + 4 / 2 ^ 64)
    (hlo : 0 < lo) (hG : lo ≤ ‖g‖ ^ 2 + ‖f‖ ^ 2) (hκ0 : 0 ≤ κ) (hκ : 2 ≤ κ ^ 2 * lo)
    (hE : 0 ≤ E) (hρ : 2 * E * κ + (2 * E ^ 2 + 4 / 2 ^ 64) / lo ≤ ρ) :
    |s - (‖g‖ ^ 2 + ‖f‖ ^ 2)| ≤ ρ * (‖g‖ ^ 2 + ‖f‖ ^ 2) := by
  set S := ‖g‖ ^ 2 + ‖f‖ ^ 2
  have hS : 0 < S := hlo.trans_le hG
  have ht : ‖g‖ + ‖f‖ ≤ κ * S := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (‖g‖ - ‖f‖), mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ κ ^ 2 * S)]
  have h1 : 2 * E * (‖g‖ + ‖f‖) ≤ 2 * E * κ * S := by
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * E)]
  have h2 : 2 * E ^ 2 + 4 / 2 ^ 64 ≤ (2 * E ^ 2 + 4 / 2 ^ 64) / lo * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  linarith [hs, h1, h2, mul_le_mul_of_nonneg_right hρ hS.le]

/-- `Ĝ·conj ĝ + F̂·conj f̂` (`g10`) within `2(BF·Ef + Bf·EF + EF·Ef) + 8·2⁻⁶⁴`. -/
theorem xgram10_err (rm : RMode) (Gc gc Fc fc : Cx 64) (G g F f : ℂ) {BF Bf EF Ef : ℝ}
    (hG : ‖Gc.toC - G‖ ≤ EF) (hg : ‖gc.toC - g‖ ≤ Ef) (hF : ‖Fc.toC - F‖ ≤ EF)
    (hf : ‖fc.toC - f‖ ≤ Ef) (hGB : ‖G‖ ≤ BF) (hFB : ‖F‖ ≤ BF) (hgB : ‖g‖ ≤ Bf)
    (hfB : ‖f‖ ≤ Bf) :
    ‖((Gc.mul rm gc.conjg).add (Fc.mul rm fc.conjg)).toC - (G * conj g + F * conj f)‖ ≤
      2 * (BF * Ef + Bf * EF + EF * Ef) + 8 / 2 ^ 64 := by
  have one : ∀ (Xc xc : Cx 64) (X x : ℂ), ‖Xc.toC - X‖ ≤ EF → ‖xc.toC - x‖ ≤ Ef → ‖X‖ ≤ BF →
      ‖x‖ ≤ Bf → ‖(Xc.mul rm xc.conjg).toC - X * conj x‖ ≤ BF * Ef + Bf * EF + EF * Ef +
        4 / 2 ^ 64 := by
    intro Xc xc X x h1 h2 h3 h4
    have h := norm_prod_err (x := X) (y := conj x) (Cx.mul_err rm Xc xc.conjg)
    rw [Cx.toC_conjg, ← map_sub, Complex.norm_conj, Complex.norm_conj] at h
    have hE : 0 ≤ EF := (norm_nonneg _).trans h1
    have hX : ‖Xc.toC‖ ≤ BF + EF := by linarith [norm_le_norm_add_norm_sub' Xc.toC X]
    nlinarith [mul_le_mul hX h2 (norm_nonneg _) (by linarith [norm_nonneg Xc.toC]),
      mul_le_mul h1 h4 (norm_nonneg _) hE]
  rw [Cx.toC_add, show ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by
    ring]
  refine (norm_add_le _ _).trans ?_
  linarith [one Gc gc G g hG hg hGB hgB, one Fc fc F f hF hf hFB hfB]

theorem xdiv_pos_half {d : Fx 64} {G ρ : ℝ} (hd : |d.toReal - G| ≤ ρ * G) (hG : 0 < G)
    (hρ : ρ ≤ 1 / 2) : G / 2 ≤ d.toReal := by
  nlinarith [(abs_le.1 hd).1]

/-- **Root factor** `g10/g00`: within `2(E/lo + Λρ) + (Λ·hi + E + 2)·2⁻⁶⁴`. -/
theorem xrootL_err (rm : RMode) (dm : Cx.DivMode) (zc : Cx 64) (dc : Fx 64) (z : ℂ) (G : ℝ)
    {E ρ Λ lo hi : ℝ} (hz : ‖zc.toC - z‖ ≤ E) (hd : |dc.toReal - G| ≤ ρ * G) (hlo : 0 < lo)
    (hG : lo ≤ G) (hGh : G ≤ hi) (hρ : ρ ≤ 1 / 2) (hΛ : ‖z / G‖ ≤ Λ) :
    ‖(zc.divR rm dm dc).toC - z / G‖ ≤ 2 * (E / lo + Λ * ρ) + (Λ * hi + E + 2) / 2 ^ 64 := by
  have hG0 : 0 < G := hlo.trans_le hG
  have hd2 := xdiv_pos_half hd hG0 hρ
  have hd0 : 0 < dc.toReal := by linarith [hd2, hG0]
  have hE : 0 ≤ E := (norm_nonneg _).trans hz
  have hρ0 : 0 ≤ ρ :=
    le_of_mul_le_mul_right (by linarith [abs_nonneg (dc.toReal - G)]) hG0
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  have hzn : ‖z‖ = ‖z / G‖ * G := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hG0.le, div_mul_cancel₀ _ hG0.ne']
  have h1 := Cx.divR_err rm dm zc (Fx.m_pos hd0).ne'
  have hzc : ‖zc.toC‖ ≤ Λ * hi + E := by
    have := norm_le_norm_add_norm_sub' zc.toC z
    nlinarith [mul_le_mul hΛ hGh hG0.le hΛ0, hzn]
  have e : zc.toC / (dc.toReal : ℂ) - z / G =
      (zc.toC - z) / (dc.toReal : ℂ) + z / G * ((G - dc.toReal : ℝ) : ℂ) / (dc.toReal : ℂ) := by
    have : (dc.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd0.ne'
    have : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG0.ne'
    push_cast; field_simp; ring
  have h2 : ‖(zc.toC - z) / (dc.toReal : ℂ)‖ ≤ 2 * (E / lo) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd0.le, div_le_iff₀ hd0,
      mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hlo]
    linarith [mul_le_mul hz (hG.trans (by linarith [hd2] : G ≤ 2 * dc.toReal)) hlo.le hE]
  have h3 : ‖z / G * ((G - dc.toReal : ℝ) : ℂ) / (dc.toReal : ℂ)‖ ≤ 2 * (Λ * ρ) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hd0.le,
      Real.norm_eq_abs, abs_sub_comm, div_le_iff₀ hd0]
    have k := mul_le_mul hΛ hd (abs_nonneg _) hΛ0
    nlinarith [mul_nonneg (mul_nonneg hΛ0 hρ0) (by linarith [hd2] : 0 ≤ 2 * dc.toReal - G)]
  calc _ ≤ ‖(zc.divR rm dm dc).toC - zc.toC / (dc.toReal : ℂ)‖ +
        ‖zc.toC / (dc.toReal : ℂ) - z / G‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖zc.toC‖ + 2) / 2 ^ 64 + (2 * (E / lo) + 2 * (Λ * ρ)) := by
        rw [e]; exact add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3))
    _ ≤ _ := by
        have : (‖zc.toC‖ + 2) / 2 ^ 64 ≤ (Λ * hi + E + 2) / 2 ^ 64 :=
          div_le_div_of_nonneg_right (by linarith [hzc]) (by positivity)
        linarith [this]

/-- **Root `D11 = q²/g00`** (ntru mode): real, within `2ρ·q²/G + (q² + 2)·2⁻⁶⁴`. -/
theorem xrootD_ntru_err (rm : RMode) (dm : Cx.DivMode) (dc : Fx 64) (G : ℝ) {ρ : ℝ}
    (hd : |dc.toReal - G| ≤ ρ * G) (hG : 0 < G) (hρ : ρ ≤ 1 / 2) :
    ((Cx.ofInt (12289 ^ 2) : Cx 64).divR rm dm dc).im.m = 0 ∧
      |((Cx.ofInt (12289 ^ 2) : Cx 64).divR rm dm dc).re.toReal - 12289 ^ 2 / G| ≤
        2 * ρ * (12289 ^ 2 / G) + (12289 ^ 2 + 2) / 2 ^ 64 := by
  have hd2 := xdiv_pos_half hd hG hρ
  have hd0 : 0 < dc.toReal := by linarith [hd2, hG]
  refine ⟨Cx.divR_im rm dm rfl (Fx.m_pos hd0), ?_⟩
  have h1 := (Complex.abs_re_le_norm _).trans (Cx.divR_err rm dm (Cx.ofInt (12289 ^ 2)) (d := dc)
    (Fx.m_pos hd0).ne')
  rw [Cx.toC_ofInt, Complex.sub_re, Complex.div_ofReal_re, Cx.toC_re, Complex.norm_intCast] at h1
  have e : ((12289 ^ 2 : ℤ) : ℂ).re = 12289 ^ 2 := by norm_num
  rw [e] at h1
  have h2 : |(12289 : ℝ) ^ 2 / dc.toReal - 12289 ^ 2 / G| ≤ 2 * ρ * (12289 ^ 2 / G) := by
    rw [div_sub_div _ _ hd0.ne' hG.ne', abs_div, abs_of_pos (mul_pos hd0 hG), div_le_iff₀
      (mul_pos hd0 hG), show (12289 : ℝ) ^ 2 * G - dc.toReal * 12289 ^ 2 =
        12289 ^ 2 * (G - dc.toReal) by ring, abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
    have : 2 * ρ * (12289 ^ 2 / G) * (dc.toReal * G) = 12289 ^ 2 * (2 * ρ * dc.toReal) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (dc.toReal - G)]) (by norm_num)
  have h3 : |(((12289 ^ 2 : ℤ)) : ℝ)| = 12289 ^ 2 := by norm_num
  rw [h3] at h1
  calc _ ≤ |((Cx.ofInt (12289 ^ 2) : Cx 64).divR rm dm dc).re.toReal - 12289 ^ 2 / dc.toReal| +
        |(12289 : ℝ) ^ 2 / dc.toReal - 12289 ^ 2 / G| := abs_sub_le _ _ _
    _ ≤ _ := by linarith [h1, h2]

/-- **Root `D11 = g11 - |g10|²/g00`** (plain mode): real, within
`E11 + 2((2Λ + E10/lo)·E10 + 2·2⁻⁶⁴/lo) + 2·B11·ρ + (hi·B11 + (2Λ·hi + E10)·E10 + 3)·2⁻⁶⁴`. -/
theorem xrootD_plain_err (rm : RMode) (dm : Cx.DivMode) (g11c g10c : Cx 64) (dc : Fx 64)
    (g11 G : ℝ) (z : ℂ) {E10 E11 ρ lo hi Λ B11 : ℝ} (h11 : |g11c.re.toReal - g11| ≤ E11)
    (h11i : g11c.im.m = 0) (hz : ‖g10c.toC - z‖ ≤ E10) (hd : |dc.toReal - G| ≤ ρ * G)
    (hlo : 0 < lo) (hG : lo ≤ G) (hGh : G ≤ hi) (hρ : ρ ≤ 1 / 2) (hΛ : ‖z‖ ≤ Λ * G)
    (hN : ‖z‖ ^ 2 / G ≤ g11) (hB : g11 ≤ B11) :
    (g11c.sub ((g10c.normSqR rm).divR rm dm dc)).im.m = 0 ∧
      |(g11c.sub ((g10c.normSqR rm).divR rm dm dc)).re.toReal - (g11 - ‖z‖ ^ 2 / G)| ≤
        E11 + 2 * ((2 * Λ + E10 / lo) * E10 + 2 / 2 ^ 64 / lo) + 2 * B11 * ρ +
          (hi * B11 + (2 * Λ * hi + E10) * E10 + 3) / 2 ^ 64 := by
  have hG0 : 0 < G := hlo.trans_le hG
  have hd2 := xdiv_pos_half hd hG0 hρ
  have hd0 : 0 < dc.toReal := by linarith [hd2, hG0]
  have hE : 0 ≤ E10 := (norm_nonneg _).trans hz
  have hρ0 : 0 ≤ ρ :=
    le_of_mul_le_mul_right (by linarith [abs_nonneg (dc.toReal - G)]) hG0
  have hΛ0 : 0 ≤ Λ := le_of_mul_le_mul_right (by linarith [norm_nonneg z]) hG0
  set Nc := g10c.normSqR rm
  have hNi : Nc.im.m = 0 := rfl
  refine ⟨by simp [Cx.sub, Fx.sub, h11i, Cx.divR_im rm dm hNi (Fx.m_pos hd0)], ?_⟩
  have hN1 := Cx.normSqR_err rm g10c
  have hN2 := xsq_norm_sub_le hz
  set N := ‖z‖ ^ 2
  have hNN : |Nc.re.toReal - N| ≤ (2 * Λ * G + E10) * E10 + 2 / 2 ^ 64 := by
    have := abs_sub_le Nc.re.toReal (‖g10c.toC‖ ^ 2) N
    nlinarith [mul_le_mul_of_nonneg_right hΛ hE]
  have hN0 : 0 ≤ N := by positivity
  have hNG : N ≤ G * g11 := by rwa [div_le_iff₀ hG0, mul_comm] at hN
  have hNc : ‖Nc.toC‖ ≤ hi * B11 + (2 * Λ * hi + E10) * E10 + 1 := by
    rw [Cx.toC_of_im hNi, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |Nc.re.toReal| ≤ N + ((2 * Λ * G + E10) * E10 + 2 / 2 ^ 64) := by
      have := abs_sub_abs_le_abs_sub Nc.re.toReal N
      rw [abs_of_nonneg hN0] at this; linarith [this, hNN]
    have h2 : N ≤ hi * B11 :=
      hNG.trans (mul_le_mul hGh hB ((div_nonneg hN0 hG0.le).trans hN) (by linarith [hGh, hG0]))
    have h3 : 2 * Λ * G * E10 ≤ 2 * Λ * hi * E10 := by
      linarith [mul_le_mul_of_nonneg_left hGh (by positivity : 0 ≤ 2 * Λ * E10)]
    have h4 : (2 : ℝ) / 2 ^ 64 ≤ 1 := by norm_num
    linarith [h1, h2, h3, h4]
  have hq := (Complex.abs_re_le_norm _).trans (Cx.divR_err rm dm Nc (d := dc) (Fx.m_pos hd0).ne')
  rw [Complex.sub_re, Complex.div_ofReal_re, Cx.toC_re, Cx.toC_re] at hq
  have hq' : |(Nc.divR rm dm dc).re.toReal - Nc.re.toReal / dc.toReal| ≤
      (hi * B11 + (2 * Λ * hi + E10) * E10 + 3) / 2 ^ 64 :=
    hq.trans (div_le_div_of_nonneg_right (by linarith [hNc]) (by positivity))
  have hm : |Nc.re.toReal / dc.toReal - N / G| ≤
      2 * ((2 * Λ + E10 / lo) * E10 + 2 / 2 ^ 64 / lo) + 2 * B11 * ρ := by
    have e : Nc.re.toReal / dc.toReal - N / G =
        (Nc.re.toReal - N) / dc.toReal + N / G * (G - dc.toReal) / dc.toReal := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
      have hEl : E10 / G ≤ E10 / lo := div_le_div_of_nonneg_left hE hlo hG
      have hul : (2 : ℝ) / 2 ^ 64 / G ≤ 2 / 2 ^ 64 / lo := div_le_div_of_nonneg_left
        (by positivity) hlo hG
      have hk : (2 * Λ * G + E10) * E10 + 2 / 2 ^ 64 =
          ((2 * Λ + E10 / G) * E10 + 2 / 2 ^ 64 / G) * G := by field_simp
      have hk2 : 0 ≤ (2 * Λ + E10 / G) * E10 + 2 / 2 ^ 64 / G := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hEl hE]
    · rw [abs_div, abs_mul, abs_of_pos hd0, abs_of_nonneg (by positivity), abs_sub_comm,
        div_le_iff₀ hd0]
      have h5 : N / G ≤ B11 := by
        rw [div_le_iff₀ hG0]; linarith [hNG, mul_le_mul_of_nonneg_left hB hG0.le]
      have hB0 : 0 ≤ B11 := (div_nonneg hN0 hG0.le).trans h5
      have h6 := mul_le_mul h5 hd (abs_nonneg _) hB0
      nlinarith [mul_nonneg (mul_nonneg hB0 hρ0) (by linarith [hd2] : 0 ≤ 2 * dc.toReal - G)]
  simp only [Cx.sub, Fx.toReal_sub]
  have k1 := abs_le.1 h11
  have k2 := abs_le.1 hq'
  have k3 := abs_le.1 hm
  rw [abs_le]
  constructor <;> linarith [k1, k2, k3]

/-! ## One inner step -/

/-- **`D̂00 = (x̂ + ŷ)/2`**: real, within `2⁻⁶⁴` of `am x̂ ŷ`. -/
theorem xhalf_add_err (rm : RMode) {Dx Dy : Cx 64} (hx : Dx.im.m = 0) (hy : Dy.im.m = 0) :
    ((Dx.add Dy).half rm).im.m = 0 ∧
      |((Dx.add Dy).half rm).re.toReal - am Dx.re.toReal Dy.re.toReal| ≤ 1 / 2 ^ 64 := by
  refine ⟨by simp [Cx.half, Cx.add, Fx.half, Fx.add, hx, hy, RMode.rdiv_zero rm two_pos], ?_⟩
  have := Fx.half_err1 rm (Dx.add Dy).re
  simpa only [Cx.half, Cx.add, Fx.toReal_add, am] using this

/-- The split `b = tws·(x̂ - ŷ)` within `4·2⁻⁶⁴ + δ·|x̂ - ŷ|` of `ζ̄(x̂ - ŷ)/2`. -/
theorem xsplit_b_err (rm : RMode) {Dx Dy t : Cx 64} (hx : Dx.im.m = 0) (hy : Dy.im.m = 0)
    {ζ : ℂ} {δ : ℝ} (ht : ‖t.toC - conj ζ / 2‖ ≤ δ) :
    ‖(t.mul rm (Dx.sub Dy)).toC - conj ζ * ((Dx.re.toReal - Dy.re.toReal : ℝ) : ℂ) / 2‖ ≤
      4 / 2 ^ 64 + δ * |Dx.re.toReal - Dy.re.toReal| := by
  have hw : (Dx.sub Dy).toC = ((Dx.re.toReal - Dy.re.toReal : ℝ) : ℂ) := by
    rw [Cx.toC_of_im (by simp [Cx.sub, Fx.sub, hx, hy])]
    simp [Cx.sub, Fx.toReal_sub]
  have h1 := Cx.mul_err rm t (Dx.sub Dy)
  rw [hw] at h1
  have e : (t.mul rm (Dx.sub Dy)).toC - conj ζ * ((Dx.re.toReal - Dy.re.toReal : ℝ) : ℂ) / 2 =
      ((t.mul rm (Dx.sub Dy)).toC - t.toC * ((Dx.re.toReal - Dy.re.toReal : ℝ) : ℂ)) +
        (t.toC - conj ζ / 2) * ((Dx.re.toReal - Dy.re.toReal : ℝ) : ℂ) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

/-- **`D̂11` of a split pair** (ePrint 2026/1531 Alg. 3 l. 3 on the split of Alg. 5 l. 8-9): for
computed real `x̂, ŷ ∈ [l, h]`, `D̂11 = a - divR(normSqR(conj b), a)` is real and within
`2.01(2⁻⁶⁴ + E₁) + ((h + E₁)² + 3)·2⁻⁶⁴ + 4·2⁻⁶⁴/l` of the harmonic mean `hm x̂ ŷ`. -/
theorem xsplit_hm_err (rm : RMode) (dm : Cx.DivMode) {Dx Dy t : Cx 64} (hx : Dx.im.m = 0)
    (hy : Dy.im.m = 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ l h E₁ : ℝ} (ht : ‖t.toC - conj ζ / 2‖ ≤ δ)
    (hl : 0 < l) (hxl : l ≤ Dx.re.toReal ∧ Dx.re.toReal ≤ h)
    (hyl : l ≤ Dy.re.toReal ∧ Dy.re.toReal ≤ h) (hE : 4 / 2 ^ 64 + δ * h ≤ E₁)
    (hE₁ : E₁ ≤ l / 1024) (hu : 1 / 2 ^ 64 ≤ l / 1024) :
    (((Dx.add Dy).half rm).sub ((((t.mul rm (Dx.sub Dy)).conjg).normSqR rm).divR rm dm
        ((Dx.add Dy).half rm).re)).im.m = 0 ∧
      |(((Dx.add Dy).half rm).sub ((((t.mul rm (Dx.sub Dy)).conjg).normSqR rm).divR rm dm
          ((Dx.add Dy).half rm).re)).re.toReal - hm Dx.re.toReal Dy.re.toReal| ≤
        201 / 100 * (1 / 2 ^ 64 + E₁) + ((h + E₁) ^ 2 + 3) / 2 ^ 64 + 4 / 2 ^ 64 / l := by
  set x := Dx.re.toReal
  set y := Dy.re.toReal
  set a := (Dx.add Dy).half rm
  set b := t.mul rm (Dx.sub Dy)
  obtain ⟨hai, ha⟩ := xhalf_add_err rm hx hy
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ht
  have hx0 : 0 < x := hl.trans_le hxl.1
  have hy0 : 0 < y := hl.trans_le hyl.1
  have ham : l ≤ am x y := by unfold am; linarith [hxl.1, hyl.1]
  have hah : l / 2 ≤ a.re.toReal := by linarith [(abs_le.1 ha).1]
  have ha0 : 0 < a.re.toReal := by linarith [hah, hl]
  have hw : |x - y| ≤ h := by rw [abs_le]; constructor <;> linarith [hxl.1, hxl.2, hyl.1, hyl.2]
  have hb : ‖b.toC - conj ζ * ((x - y : ℝ) : ℂ) / 2‖ ≤ E₁ :=
    (xsplit_b_err rm hx hy ht).trans (by nlinarith [mul_le_mul_of_nonneg_left hw hδ])
  set bx := conj ζ * ((x - y : ℝ) : ℂ) / 2
  obtain ⟨hsplit, hratio⟩ := ldl_split x y ζ hx0 hy0 hζ
  have hs : ‖bx‖ ≤ am x y := by
    have e : ‖bx‖ = am x y * (|x - y| / (x + y)) := by
      rw [← hratio]; exact (mul_div_cancel₀ _ (by unfold am; linarith [hx0, hy0])).symm
    rw [e]
    have : |x - y| / (x + y) ≤ 1 := by
      rw [div_le_one (by linarith [hx0, hy0])]
      rw [abs_le] at hw ⊢; constructor <;> linarith [hx0, hy0]
    nlinarith [show 0 < am x y by unfold am; linarith [hx0, hy0]]
  have hbc : ‖b.conjg.toC‖ = ‖b.toC‖ := by rw [Cx.toC_conjg, Complex.norm_conj]
  have hs1 : |‖b.conjg.toC‖ - ‖bx‖| ≤ E₁ := by
    rw [hbc]; exact (abs_norm_sub_norm_le _ _).trans hb
  have hg := g_err (am x y) a.re.toReal ‖bx‖ ‖b.conjg.toC‖ (1 / 2 ^ 64) E₁
    (by unfold am; linarith [hx0, hy0]) (norm_nonneg _) hs (norm_nonneg _) ha hs1 (hu.trans (by
      linarith [ham])) (hE₁.trans (by linarith [ham]))
  rw [hsplit] at hg
  set Nc := b.conjg.normSqR rm
  have hNi : Nc.im.m = 0 := rfl
  refine ⟨?_, ?_⟩
  · change a.im.m - (Nc.divR rm dm a.re).im.m = 0
    rw [hai, Cx.divR_im rm dm hNi (Fx.m_pos ha0), sub_zero]
  have hN1 := Cx.normSqR_err rm b.conjg
  have hbn : ‖b.toC‖ ≤ h + E₁ := by
    have := norm_le_norm_add_norm_sub' b.toC bx
    have hbx : ‖bx‖ ≤ h := by
      rw [show ‖bx‖ = |x - y| / 2 by
        rw [norm_div, norm_mul, Complex.norm_conj, hζ, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_two]]
      linarith [abs_nonneg (x - y)]
    linarith [this, hbx]
  have hNc : ‖Nc.toC‖ ≤ (h + E₁) ^ 2 + 1 := by
    rw [Cx.toC_of_im hNi, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_sub_abs_le_abs_sub Nc.re.toReal (‖b.conjg.toC‖ ^ 2)
    rw [abs_of_nonneg (sq_nonneg ‖b.conjg.toC‖)] at h1
    have h2 : ‖b.conjg.toC‖ ^ 2 ≤ (h + E₁) ^ 2 := by
      rw [hbc]; exact pow_le_pow_left₀ (norm_nonneg _) hbn 2
    have h3 : (2 : ℝ) / 2 ^ 64 ≤ 1 := by norm_num
    linarith [h1, h2, h3, hN1]
  have hq := (Complex.abs_re_le_norm _).trans (Cx.divR_err rm dm Nc (d := a.re)
    (Fx.m_pos ha0).ne')
  rw [Complex.sub_re, Complex.div_ofReal_re, Cx.toC_re, Cx.toC_re] at hq
  have hq' : |(Nc.divR rm dm a.re).re.toReal - Nc.re.toReal / a.re.toReal| ≤
      ((h + E₁) ^ 2 + 3) / 2 ^ 64 :=
    hq.trans (div_le_div_of_nonneg_right (by linarith [hNc]) (by positivity))
  have hq2 : |Nc.re.toReal / a.re.toReal - ‖b.conjg.toC‖ ^ 2 / a.re.toReal| ≤ 4 / 2 ^ 64 / l := by
    rw [← sub_div, abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    have : 4 / 2 ^ 64 / l * a.re.toReal ≥ 2 / 2 ^ 64 := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hl]; linarith [hah]
    linarith [this, hN1]
  simp only [Cx.sub, Fx.toReal_sub]
  have k1 := abs_le.1 hg
  have k2 := abs_le.1 hq'
  have k3 := abs_le.1 hq2
  rw [abs_le]
  constructor <;> linarith [k1, k2, k3]

/-- `|(x̂ - ŷ)/(x̂ + ŷ) - (x - y)/(x + y)| ≤ 2ρ` for relative errors `≤ ρ ≤ 1/2`. -/
theorem xratio_rel {x y xh yh ρ : ℝ} (hx : 0 < x) (hy : 0 < y) (hρ : ρ ≤ 1 / 2)
    (h1 : |xh - x| ≤ ρ * x) (h2 : |yh - y| ≤ ρ * y) :
    |(xh - yh) / (xh + yh) - (x - y) / (x + y)| ≤ 2 * ρ := by
  have hρ0 : 0 ≤ ρ := by nlinarith [abs_nonneg (xh - x)]
  have hs : (x + y) / 2 ≤ xh + yh := by nlinarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
  have hs0 : 0 < xh + yh := by linarith [hs, hx, hy]
  have hp : 0 < (xh + yh) * (x + y) := mul_pos hs0 (by linarith [hx, hy])
  rw [div_sub_div _ _ hs0.ne' (by linarith [hx, hy]), abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hn : |(xh - yh) * (x + y) - (xh + yh) * (x - y)| ≤ 4 * ρ * x * y := by
    rw [show (xh - yh) * (x + y) - (xh + yh) * (x - y) = 2 * ((xh - x) * y - x * (yh - y)) by
      ring, abs_mul, abs_of_pos two_pos]
    have := abs_add_le ((xh - x) * y) (-(x * (yh - y)))
    rw [abs_neg, ← sub_eq_add_neg, abs_mul, abs_mul, abs_of_pos hy, abs_of_pos hx] at this
    nlinarith [mul_le_mul_of_nonneg_right h1 hy.le, mul_le_mul_of_nonneg_left h2 hx.le]
  have a1 : 4 * ρ * x * y ≤ ρ * (x + y) ^ 2 := by nlinarith [mul_nonneg hρ0 (sq_nonneg (x - y))]
  have a2 : ρ * (x + y) ^ 2 ≤ 2 * ρ * ((xh + yh) * (x + y)) := by
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * ρ * (x + y))]
  linarith [hn, a1, a2]

/-- **The factor of a split pair** `divR(conj b, a)` against the exact `ζ·(x - y)/(x + y)`, for
computed `x̂, ŷ ∈ [l, h]` with relative errors `≤ ρ ≤ 1/2` against exact `x, y > 0`:
within `2ρ + 2(E₁ + 2⁻⁶⁴)/l + (h + E₁ + 2)·2⁻⁶⁴`. -/
theorem xsplit_factor_err (rm : RMode) (dm : Cx.DivMode) {Dx Dy t : Cx 64} (hx : Dx.im.m = 0)
    (hy : Dy.im.m = 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ l h E₁ ρ x y : ℝ}
    (ht : ‖t.toC - conj ζ / 2‖ ≤ δ) (hl : 0 < l) (hxl : l ≤ Dx.re.toReal ∧ Dx.re.toReal ≤ h)
    (hyl : l ≤ Dy.re.toReal ∧ Dy.re.toReal ≤ h) (hE : 4 / 2 ^ 64 + δ * h ≤ E₁)
    (hu : 1 / 2 ^ 64 ≤ l / 2) (hx0 : 0 < x) (hy0 : 0 < y) (hρ : ρ ≤ 1 / 2)
    (h1 : |Dx.re.toReal - x| ≤ ρ * x) (h2 : |Dy.re.toReal - y| ≤ ρ * y) :
    ‖(((t.mul rm (Dx.sub Dy)).conjg).divR rm dm ((Dx.add Dy).half rm).re).toC -
        ζ * (((x - y) / (x + y) : ℝ) : ℂ)‖ ≤
      2 * ρ + 2 * (E₁ + 1 / 2 ^ 64) / l + (h + E₁ + 2) / 2 ^ 64 := by
  set xh := Dx.re.toReal
  set yh := Dy.re.toReal
  set a := (Dx.add Dy).half rm
  set b := t.mul rm (Dx.sub Dy)
  obtain ⟨-, ha⟩ := xhalf_add_err rm hx hy
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ht
  have hxh0 : 0 < xh := hl.trans_le hxl.1
  have hyh0 : 0 < yh := hl.trans_le hyl.1
  set c := am xh yh
  have hc : l ≤ c := by unfold c am; linarith [hxl.1, hyl.1]
  set â := a.re.toReal
  have hah : l / 2 ≤ â := by linarith [(abs_le.1 ha).1]
  have ha0 : 0 < â := by linarith [hah, hl]
  have hw : |xh - yh| ≤ h := by rw [abs_le]; constructor <;> linarith [hxl.1, hxl.2, hyl.1, hyl.2]
  have hb : ‖b.toC - conj ζ * ((xh - yh : ℝ) : ℂ) / 2‖ ≤ E₁ :=
    (xsplit_b_err rm hx hy ht).trans (by nlinarith [mul_le_mul_of_nonneg_left hw hδ])
  have hE0 : 0 ≤ E₁ := (norm_nonneg _).trans hb
  have hwc : |xh - yh| ≤ 2 * c := by
    unfold c am; rw [abs_le]; constructor <;> linarith [hxh0, hyh0]
  have hbn : ‖b.conjg.toC‖ ≤ h + E₁ := by
    rw [Cx.toC_conjg, Complex.norm_conj]
    have := norm_le_norm_add_norm_sub' b.toC (conj ζ * ((xh - yh : ℝ) : ℂ) / 2)
    have hbx : ‖conj ζ * ((xh - yh : ℝ) : ℂ) / 2‖ ≤ h := by
      rw [show ‖conj ζ * ((xh - yh : ℝ) : ℂ) / 2‖ = |xh - yh| / 2 by
        rw [norm_div, norm_mul, Complex.norm_conj, hζ, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_two]]
      linarith [abs_nonneg (xh - yh)]
    linarith [this, hbx]
  have hd1 := Cx.divR_err rm dm b.conjg (d := a.re) (Fx.m_pos ha0).ne'
  have hd1' : ‖(b.conjg.divR rm dm a.re).toC - b.conjg.toC / (â : ℂ)‖ ≤ (h + E₁ + 2) / 2 ^ 64 :=
    hd1.trans (div_le_div_of_nonneg_right (by linarith [hbn]) (by positivity))
  have hcj : conj (conj ζ * ((xh - yh : ℝ) : ℂ) / 2) = ζ * ((xh - yh : ℝ) : ℂ) / 2 := by
    rw [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]
  have hd2 : ‖b.conjg.toC / (â : ℂ) - ζ * ((xh - yh : ℝ) : ℂ) / 2 / (â : ℂ)‖ ≤ 2 * E₁ / l := by
    rw [← sub_div, Cx.toC_conjg, ← hcj, ← map_sub, norm_div, Complex.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg ha0.le, div_le_iff₀ ha0, div_mul_eq_mul_div,
      le_div_iff₀ hl]
    linarith [mul_le_mul hb (by linarith [hah] : l ≤ 2 * â) hl.le hE0]
  have hc0 : 0 < c := hl.trans_le hc
  have hd3 : ‖ζ * ((xh - yh : ℝ) : ℂ) / 2 / (â : ℂ) - ζ * ((xh - yh : ℝ) : ℂ) / 2 / (c : ℂ)‖ ≤
      2 * (1 / 2 ^ 64) / l := by
    rw [show ζ * ((xh - yh : ℝ) : ℂ) / 2 / (â : ℂ) - ζ * ((xh - yh : ℝ) : ℂ) / 2 / (c : ℂ) =
        ζ * (((xh - yh) * (c - â) / (2 * â * c) : ℝ) : ℂ) by
      have : (â : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
      have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
      push_cast; field_simp, norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * â * c), div_le_iff₀ (by positivity)]
    have ha' : |c - â| ≤ 1 / 2 ^ 64 := by rw [abs_sub_comm]; exact ha
    have := mul_le_mul hwc ha' (abs_nonneg _) (by positivity)
    have h2l : 2 * (1 / 2 ^ 64) / l * (2 * â * c) = 2 * c * (1 / 2 ^ 64) * (2 * â / l) := by
      ring
    have h3 : 1 ≤ 2 * â / l := by rw [le_div_iff₀ hl]; linarith [hah]
    rw [h2l]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * c * (1 / 2 ^ 64))]
  have hd4 : ‖ζ * ((xh - yh : ℝ) : ℂ) / 2 / (c : ℂ) - ζ * (((x - y) / (x + y) : ℝ) : ℂ)‖ ≤
      2 * ρ := by
    rw [show ζ * ((xh - yh : ℝ) : ℂ) / 2 / (c : ℂ) - ζ * (((x - y) / (x + y) : ℝ) : ℂ) =
        ζ * (((xh - yh) / (xh + yh) - (x - y) / (x + y) : ℝ) : ℂ) by
      have : (xh + yh : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hxh0, hyh0] : xh + yh ≠ 0)
      simp only [c, am]; push_cast; field_simp, norm_mul, hζ, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact xratio_rel hx0 hy0 hρ h1 h2
  set P := ζ * ((xh - yh : ℝ) : ℂ) / 2
  have e : (b.conjg.divR rm dm a.re).toC - ζ * (((x - y) / (x + y) : ℝ) : ℂ) =
      ((b.conjg.divR rm dm a.re).toC - b.conjg.toC / (â : ℂ)) +
        (b.conjg.toC / (â : ℂ) - P / (â : ℂ)) + (P / (â : ℂ) - P / (c : ℂ)) +
          (P / (c : ℂ) - ζ * (((x - y) / (x + y) : ℝ) : ℂ)) := by ring
  rw [e]
  refine norm_add₄_le.trans ?_
  have : 2 * E₁ / l + 2 * (1 / 2 ^ 64) / l = 2 * (E₁ + 1 / 2 ^ 64) / l := by ring
  linarith [hd1', hd2, hd3, hd4]

/-! ## Leaves -/

/-- **A leaf `σ/√A`** (`Cx.leafR`: `σ` stored by `rc`, root and quotient by `rm`) for a computed
`â` within relative `ρ` of `A ∈ [lo, hi]`: relative error `2(ρ + 2⁻⁶⁴/sl + 2⁻⁶⁴/σ) + 2⁻⁶⁴·sh/σ`
with `sl² ≤ lo`, `hi ≤ sh²`, `ρ + 2⁻⁶⁴/sl ≤ 1/2`. -/
theorem xleaf_err (rm rc : RMode) (σq : ℚ) (d : Fx 64) {A lo hi ρ sl sh : ℝ}
    (hσ : 0 < (σq : ℝ)) (hd : |d.toReal - A| ≤ ρ * A) (hlo : lo ≤ A) (hhi : A ≤ hi)
    (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ lo) (hsh : 0 ≤ sh) (hsh2 : hi ≤ sh ^ 2)
    (hτ : ρ + 1 / 2 ^ 64 / sl ≤ 1 / 2) :
    |(Cx.leafR rm rc σq d).re.toReal - σq / √A| ≤
      (2 * (ρ + 1 / 2 ^ 64 / sl + 1 / 2 ^ 64 / σq) + 1 / 2 ^ 64 * sh / σq) * (σq / √A) := by
  set σ : ℝ := (σq : ℝ)
  have hu0 : (0 : ℝ) < 1 / 2 ^ 64 := by positivity
  have hA0 : 0 < A := (pow_pos hsl 2).trans_le (hsl2.trans hlo)
  have hsA : 0 < √A := Real.sqrt_pos.2 hA0
  have hslA : sl ≤ √A := Real.le_sqrt_of_sq_le (hsl2.trans hlo)
  have hAsh : √A ≤ sh := (Real.sqrt_le_sqrt hhi).trans (by rw [Real.sqrt_le_left hsh]; exact hsh2)
  have hρ0 : 0 ≤ ρ := le_of_mul_le_mul_right (by linarith [abs_nonneg (d.toReal - A)]) hA0
  have hρ1 : ρ ≤ 1 / 2 := by linarith [div_pos hu0 hsl]
  have hd0 : 0 < d.toReal := by nlinarith [(abs_le.1 hd).1]
  have hA2 : ρ * √A * √A = ρ * A := by rw [mul_assoc, Real.mul_self_sqrt hA0.le]
  have hp : 0 < √d.toReal + √A := by positivity
  have hs1 : |√d.toReal - √A| ≤ ρ * √A := by
    refine le_of_mul_le_mul_right ?_ hp
    have e : |√d.toReal - √A| * (√d.toReal + √A) = |d.toReal - A| := by
      rw [← abs_of_pos hp, ← abs_mul]
      congr 1
      linear_combination Real.sq_sqrt hd0.le - Real.sq_sqrt hA0.le
    rw [e]
    linarith [mul_nonneg (mul_nonneg hρ0 hsA.le) (Real.sqrt_nonneg d.toReal)]
  set s := (d.sqrt rm).toReal
  have hs2 : |s - √d.toReal| ≤ (1 / 2 ^ 64) :=
    (Fx.sqrt_err rm d).trans (div_le_div_of_nonneg_right rm.e_le_one (by positivity))
  have hu1 : (1 / 2 ^ 64) ≤ 1 / 2 ^ 64 / sl * √A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsl]; exact mul_le_mul_of_nonneg_left hslA hu0.le
  have hτA : |√A - s| ≤ (ρ + 1 / 2 ^ 64 / sl) * √A := by
    rw [abs_sub_comm, add_mul]
    linarith [abs_sub_le s (√d.toReal) (√A)]
  have hsp : √A ≤ 2 * s := by
    have := mul_le_mul_of_nonneg_right hτ hsA.le
    rw [abs_sub_comm] at hτA
    linarith [(abs_le.1 hτA).1]
  have hs0 : 0 < s := by linarith [hsp, hsA]
  set σt := (Fx.ofRat rc σq : Fx 64).toReal
  have hσt : |σt - σ| ≤ (1 / 2 ^ 64) :=
    (Fx.ofRat_err rc σq).trans (div_le_div_of_nonneg_right rc.e_le_one (by positivity))
  have hq : |(Cx.leafR rm rc σq d).re.toReal - σt / s| ≤ (1 / 2 ^ 64) :=
    (Fx.div_err rm _ (d.sqrt rm) (Fx.m_pos hs0).ne').trans
      (div_le_div_of_nonneg_right rm.e_le_one (by positivity))
  have hτ0 : 0 ≤ ρ + 1 / 2 ^ 64 / sl := by positivity
  have k1 : |σt - σ| / s ≤ 2 * (1 / 2 ^ 64 / σ) * (σ / √A) := by
    rw [div_le_iff₀ hs0]
    have e : 2 * (1 / 2 ^ 64 / σ) * (σ / √A) * s =
        (1 / 2 ^ 64) * (2 * s / √A) := by field_simp
    have h1 : 1 ≤ 2 * s / √A := by rw [le_div_iff₀ hsA]; linarith [hsp]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h1 hu0.le]
  have k2 : σ * |√A - s| / (s * √A) ≤ 2 * (ρ + 1 / 2 ^ 64 / sl) * (σ / √A) := by
    rw [div_le_iff₀ (mul_pos hs0 hsA)]
    have e : 2 * (ρ + 1 / 2 ^ 64 / sl) * (σ / √A) * (s * √A) =
        σ * (ρ + 1 / 2 ^ 64 / sl) * (2 * s) := by
      field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hτA hσ.le,
      mul_le_mul_of_nonneg_left hsp (mul_nonneg hσ.le hτ0)]
  have hm : |σt / s - σ / √A| ≤
      2 * (1 / 2 ^ 64 / σ) * (σ / √A) + 2 * (ρ + 1 / 2 ^ 64 / sl) * (σ / √A) := by
    have e : σt / s - σ / √A = (σt - σ) / s + σ * (√A - s) / (s * √A) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hs0, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos (mul_pos hs0 hsA)]
    linarith [k1, k2]
  have hlast : (1 / 2 ^ 64) ≤ (1 / 2 ^ 64) * sh / σ * (σ / √A) := by
    have e : (1 / 2 ^ 64) * sh / σ * (σ / √A) = (1 / 2 ^ 64) * (sh / √A) := by field_simp
    have h1 : 1 ≤ sh / √A := by rw [le_div_iff₀ hsA]; linarith [hAsh]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h1 hu0.le]
  have e : (2 * (ρ + 1 / 2 ^ 64 / sl + 1 / 2 ^ 64 / σ) + (1 / 2 ^ 64) * sh / σ) * (σ / √A) =
      2 * (1 / 2 ^ 64 / σ) * (σ / √A) + 2 * (ρ + 1 / 2 ^ 64 / sl) * (σ / √A) +
          (1 / 2 ^ 64) * sh / σ * (σ / √A) := by ring
  rw [e]
  linarith [abs_sub_le (Cx.leafR rm rc σq d).re.toReal (σt / s) (σ / √A)]

end FalconPrecision.Exec
