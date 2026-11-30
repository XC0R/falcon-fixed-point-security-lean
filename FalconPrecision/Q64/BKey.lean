/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.BDepth

/-! # The offset energy of a key and `HCheck`'s B conjunct

`root_premises`: `GramInv` at the root from `fG − gF = q`. The executable target (`targetX_eq`),
the check's root slots (`rootSlot_facts`, `foldOut_root_le`, `root_slot`), Parseval for the hash
(`l2_fftZ_le`), the executable `c/q` (`root_w`: `‖q·w̄ − ĉ‖ ≤ Q_w`, `‖w̄‖ ≤ W̄`), the root
operands (`root_ops`: `Δ0`, `E0`, `T1_0`), the aligned Gram form (`gram_aligned`) and the root
energy (`root_energy`: `≤ Root`).

At a key: `Q64.R_le` (the energy of the executable leaf inputs minus the stored exact ones `≤ R↑`
on every tape with offsets `≤ y + r̄`), `Q64.rAt_eq` (the rounding remainders along a tape),
`Q64.greedy` (the greedy completion of a history), `Q64.r_small` (every `|rᵢ| < r̄` along a full
history in the box) and `Q64.hcheck_B_check64` (`HCheck`'s B conjunct for `check64 Θ`).

The `…G` forms state each of these at every size `2^(L+1)`, leaf constant `σq` and SamplerZ range
(the arguments of `check64G`); the statements named above are their Falcon-1024 instances, and
`check64_soundG` uses the `G` forms (at Falcon-512 through `check64_sound512`). -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed FalconPrecision.Errors.AbortExact
  FalconPrecision.Errors.FFTDef FalconPrecision.Exec ComplexConjugate

namespace FalconPrecision.Exec

/-- **`GramInv` at the root**: `fG − gF = q` makes `g00 = |ĝ|² + |f̂|²` and `D11 = q²/g00` real,
positive and FFTs of real polynomials. -/
theorem root_premises {logn : ℕ} (k : RawKey logn) (h : ntruB k = true) :
    GramInv k.g00 k.g10 k.g11 := by
  have hd := ntru_det k h
  have hg := isReal_fftZP k.g
  have hf := isReal_fftZP k.f
  have e00 : ∀ o, k.g00 o =
      ((Complex.normSq (fftZ k.g o) + Complex.normSq (fftZ k.f o) : ℝ) : ℂ) := fun o => by
    simp only [RawKey.g00, Complex.mul_conj]; push_cast; ring
  have hpos : ∀ o, 0 < Complex.normSq (fftZ k.g o) + Complex.normSq (fftZ k.f o) := fun o => by
    have h1 := Complex.normSq_nonneg (fftZ k.g o)
    have h2 := Complex.normSq_nonneg (fftZ k.f o)
    rcases (add_nonneg h1 h2).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have e1 : fftZ k.g o = 0 := Complex.normSq_eq_zero.1 (by linarith)
      have e2 : fftZ k.f o = 0 := Complex.normSq_eq_zero.1 (by linarith)
      have := hd o
      rw [e1, e2] at this
      norm_num at this
  have hR00 : IsReal k.g00 := fun o => by
    simp only [RawKey.g00, hg o, hf o, map_add, map_mul, Complex.conj_conj]
  have hroot := fun o => (ntru_root k hd o).symm
  have hq : ((12289 ^ 2 : ℤ) : ℂ) = ((12289 ^ 2 : ℝ) : ℂ) := by push_cast; ring
  refine ⟨fun o => by rw [e00]; exact Complex.ofReal_im _,
    fun o => by rw [e00, Complex.ofReal_re]; exact hpos o, hR00, fun o => ?_, fun o => ?_, ?_⟩
  · rw [hroot o, e00, hq, ← Complex.ofReal_div, Complex.ofReal_im]
  · rw [hroot o, e00, hq, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_pos (by norm_num) (hpos o)
  · rw [show (fun o => k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o) =
      fun o => ((12289 ^ 2 : ℤ) : ℂ) / k.g00 o from funext hroot]
    intro o
    simp only [hR00 o, map_div₀, map_intCast]

/-! ## The executable target -/

theorem fftW_cOf (C : Choices) (hw : C.word = none) : ∀ (L : ℕ) (a : Fin (2 ^ L) → ℤ),
    fftW (cOf C.x) L a = fftW C L a
  | 0, a => by simp only [fftW, hw, cOf]
  | L + 1, a => by
    simp only [fftW]
    rw [fftW_cOf C hw L, fftW_cOf C hw L, hw]
    rfl

theorem targetX_eq (C : Choices) (hw : C.word = none) (ho : C.target = .scaleFirst)
    (hq : C.qinv = .w77) {logn : ℕ} (f F c : ZPoly logn) (o : Out logn) :
    (targetX C f F c).1 o = ((fftW C logn c o).divq C.x.rm).neg.mul C.x.rm (fftW C logn F o) ∧
      (targetX C f F c).2 o = ((fftW C logn c o).divq C.x.rm).mul C.x.rm (fftW C logn f o) := by
  simp only [targetX, ho, hq, hw, wordFn, memo_eq, Cx.wr_id, Cx.mulW_id, divqX, and_self]

/-! ## The root slots of the check -/

/-- The facts of an accepted root slot for balls holding `g00`, `g10`, `g11`, `F̂`, `f̂`. -/
theorem rootSlot_facts {f : ℕ} {a00 a10 a11 bF bf : CB f} {xF xf : Cx 64} {g00 g10 g11 F' f' : ℂ}
    (h00 : a00.Holds g00) (h10 : a10.Holds g10) (h11 : a11.Holds g11) (hF : bF.Holds F')
    (hf : bf.Holds f') (hok : (rootSlot a00 a10 a11 bF bf xF xf).ok = true) :
    (∀ δ0 δ1 : ℂ, g00.re * ‖δ0‖ ^ 2 + 2 * (δ0 * conj g10 * conj δ1).re + g11.re * ‖δ1‖ ^ 2 ≤
        (rootSlot a00 a10 a11 bF bf xF xf).lmax * (‖δ0‖ ^ 2 + ‖δ1‖ ^ 2)) ∧
      ‖xF.toC - F'‖ ≤ (rootSlot a00 a10 a11 bF bf xF xf).eF ∧
      ‖xf.toC - f'‖ ≤ (rootSlot a00 a10 a11 bF bf xF xf).ef ∧
      ((rootSlot a00 a10 a11 bF bf xF xf).lmax : ℝ) *
          ((rootSlot a00 a10 a11 bF bf xF xf).eF ^ 2 + (rootSlot a00 a10 a11 bF bf xF xf).ef ^ 2) ≤
        (rootSlot a00 a10 a11 bF bf xF xf).le ∧
      ‖F'‖ ≤ (rootSlot a00 a10 a11 bF bf xF xf).mF ∧
      ‖f'‖ ≤ (rootSlot a00 a10 a11 bF bf xF xf).mf := by
  rcases a00 with ⟨c0, _ | r0⟩ <;> rcases a10 with ⟨c1, _ | r1⟩ <;>
    rcases a11 with ⟨c2, _ | r2⟩ <;> rcases bF with ⟨cF, _ | rF⟩ <;>
    rcases bf with ⟨cf, _ | rf⟩ <;> simp only [rootSlot, RootD.bad, Bool.false_eq_true] at hok
  have eQ : ∀ (x : Cx 64) (b : CB f) (r : ℚ) (z : ℂ), b.r = some r → b.Holds z →
      ‖x.toC - z‖ ≤ errQ x b r := fun x b r z hr hz => by
    have h1 : ‖x.toC - b.c.toC‖ ≤ sqrtUB 200 ((x.re.toRat - b.c.re.toRat) ^ 2 +
        (x.im.toRat - b.c.im.toRat) ^ 2) := by
      refine le_trans (le_of_eq ?_) (sqrt_le_sqrtUB 200 _)
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      congr 1
      simp only [Complex.sub_re, Complex.sub_im, Cx.toC, Fx.toReal_eq_toRat]
      push_cast
      ring
    have h2 := hz r hr
    have h3 := norm_sub_le_norm_sub_add_norm_sub x.toC b.c.toC z
    rw [norm_sub_rev b.c.toC z] at h3
    simp only [errQ]
    push_cast
    linarith
  have hA := h00.re_le rfl
  have hB := h11.re_le rfl
  have hC : ‖g10‖ ≤ ((c1.nUB + r1 : ℚ) : ℝ) := by
    have := CB.norm_le_bnd h10 rfl
    simpa [CB.bnd] using this
  simp only [rootSlot]
  set A : ℚ := c0.nUB + r0
  set B : ℚ := c2.nUB + r2
  set Cc : ℚ := c1.nUB + r1
  have hlam : ((A + B) / 2 + √(((A - B) / 2) ^ 2 + Cc ^ 2) : ℝ) ≤
      (up 200 ((A + B) / 2 + sqrtUB 200 (up 200 (((A - B) / 2) ^ 2 + Cc ^ 2))) : ℚ) := by
    refine le_upR ?_
    push_cast
    have := le_sqrtUB (x := (((A : ℝ) - B) / 2) ^ 2 + (Cc : ℝ) ^ 2)
      (q := up 200 (((A - B) / 2) ^ 2 + Cc ^ 2)) (le_upR (le_of_eq (by push_cast; ring)))
    linarith
  refine ⟨fun δ0 δ1 => lam2x2 hA hB hC hlam, eQ xF _ rF F' rfl hF, eQ xf _ rf f' rfl hf,
    le_upR (le_of_eq (by push_cast; ring)), ?_, ?_⟩
  · have := CB.norm_le_bnd hF rfl
    simpa [CB.bnd] using this
  · have := CB.norm_le_bnd hf rfl
    simpa [CB.bnd] using this

theorem foldOut_root_le : ∀ (L : ℕ) (p : Out L → RootD),
    (foldOut RootD.join L p).ok = true → ∀ o, (p o).ok = true ∧
      (p o).lmax ≤ (foldOut RootD.join L p).lmax ∧ (p o).le ≤ (foldOut RootD.join L p).le ∧
      (p o).mF ≤ (foldOut RootD.join L p).mF ∧ (p o).mf ≤ (foldOut RootD.join L p).mf ∧
      (p o).eF ≤ (foldOut RootD.join L p).eF ∧ (p o).ef ≤ (foldOut RootD.join L p).ef
  | 0, _, h, _ => ⟨h, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | L + 1, p, h, o => by
    obtain ⟨o, b⟩ := o
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := foldOut_root_le L
      (fun o => RootD.join (p (o, false)) (p (o, true))) h o
    simp only [RootD.join, Bool.and_eq_true] at h0
    cases b
    · exact ⟨h0.1, (le_max_left _ _).trans h1, (le_max_left _ _).trans h2,
        (le_max_left _ _).trans h3, (le_max_left _ _).trans h4, (le_max_left _ _).trans h5,
        (le_max_left _ _).trans h6⟩
    · exact ⟨h0.2, (le_max_right _ _).trans h1, (le_max_right _ _).trans h2,
        (le_max_right _ _).trans h3, (le_max_right _ _).trans h4, (le_max_right _ _).trans h5,
        (le_max_right _ _).trans h6⟩

/-! ## The hash -/

/-- Parseval for the hash at size `2^(L+1)`: `‖ĉ‖ ≤ n(q − 1)` for `|cᵢ| < q`. -/
theorem l2_fftZ_leG (L : ℕ) (c : ZPoly (L + 1)) (hc : ∀ i, |c i| < 12289) :
    l2 (fftZ c) ≤ (chatG L : ℝ) := by
  have hp := parseval zeta pt pt_succ zeta_sq norm_zeta (L + 1) (fun i => (c i : ℂ))
  have hs : ∑ i, ‖((c i : ℤ) : ℂ)‖ ^ 2 ≤ ∑ _i : Fin (2 ^ (L + 1)), (12288 : ℝ) ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have h1 : |(c i : ℝ)| ≤ 12288 := by
        have := hc i
        have : |c i| ≤ 12288 := by omega
        exact_mod_cast this
      rw [Complex.norm_intCast]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold l2
  rw [Real.sqrt_le_left (by unfold chatG; positivity)]
  change ∑ o, ‖evalAt (fun i => (c i : ℂ)) (pt (L + 1) o)‖ ^ 2 ≤ _
  rw [hp]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_of_eq ?_)
  simp only [chatG]
  push_cast
  ring

/-- Parseval for the hash: `‖ĉ‖ ≤ n(q − 1)` for `|cᵢ| < q`. -/
theorem l2_fftZ_le (c : ZPoly 10) (hc : ∀ i, |c i| < 12289) : l2 (fftZ c) ≤ (chatQ : ℝ) := by
  rw [← chatG_nine]
  exact l2_fftZ_leG 9 c hc

theorem l2_const_mul {L : ℕ} (a : ℂ) (x : Out L → ℂ) : l2 (fun o => a * x o) ≤ ‖a‖ * l2 x :=
  l2_mul_le (fun _ => a) x ‖a‖ (norm_nonneg _) fun _ => le_rfl

/-- `l2 x ≤ sqHi·r` on `Out (L + 1)` for `‖xₒ‖ ≤ r` and `√(2^(L+1)) ≤ sqHi`. -/
theorem l2_le_sqHi {L : ℕ} {sqHi : ℚ} (hhi : √((2 : ℝ) ^ (L + 1)) ≤ sqHi) {x : Out (L + 1) → ℂ}
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ o, ‖x o‖ ≤ r) : l2 x ≤ sqHi * r := by
  have := l2_le_const x r hr h
  rw [card_out, Nat.cast_pow, Nat.cast_ofNat] at this
  exact this.trans (mul_le_mul_of_nonneg_right hhi hr)

/-- `√(2^(9+1)) = 32`. -/
theorem sqrt_two_pow_ten : √((2 : ℝ) ^ (9 + 1)) = 32 := by
  rw [show (2 : ℝ) ^ (9 + 1) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt_two_pow_ten_le : √((2 : ℝ) ^ (9 + 1)) ≤ ((32 : ℚ) : ℝ) := by
  rw [sqrt_two_pow_ten]; norm_num

theorem sqrt_two_pow_ten_ge : ((32 : ℚ) : ℝ) ≤ √((2 : ℝ) ^ (9 + 1)) := by
  rw [sqrt_two_pow_ten]; norm_num

theorem l2_le_32 {x : Out 10 → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ o, ‖x o‖ ≤ r) : l2 x ≤ 32 * r := by
  have := l2_le_sqHi (L := 9) (sqHi := 32) sqrt_two_pow_ten_le hr h
  exact_mod_cast this

/-- The Gram form at the aligned error: `δ = (−F̂u, f̂u)` has form `q²|u|²` when `fG − gF = q`. -/
theorem gram_aligned {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true) (o : Out logn)
    (u : ℂ) (h0 : (k.g00 o).im = 0) (h1 : (k.g11 o).im = 0) :
    (k.g00 o).re * ‖-(fftZ k.F o * u)‖ ^ 2 +
        2 * (-(fftZ k.F o * u) * conj (k.g10 o) * conj (fftZ k.f o * u)).re +
        (k.g11 o).re * ‖fftZ k.f o * u‖ ^ 2 = 12289 ^ 2 * ‖u‖ ^ 2 := by
  have hd := ntru_det k hn o
  have hd' := congrArg conj hd
  simp only [map_sub, map_mul, map_ofNat] at hd'
  have hre : ∀ (g z : ℂ), g.im = 0 → (g * (z * conj z)).re = g.re * ‖z‖ ^ 2 := fun g z hg => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hg, zero_mul, sub_zero]
  have h2 : ∀ w : ℂ, 2 * w.re = (w + conj w).re := fun w => by
    rw [Complex.add_re, Complex.conj_re]; ring
  rw [← hre _ _ h0, ← hre _ _ h1, h2, ← Complex.add_re, ← Complex.add_re]
  have e : k.g00 o * (-(fftZ k.F o * u) * conj (-(fftZ k.F o * u))) +
      (-(fftZ k.F o * u) * conj (k.g10 o) * conj (fftZ k.f o * u) +
        conj (-(fftZ k.F o * u) * conj (k.g10 o) * conj (fftZ k.f o * u))) +
      k.g11 o * (fftZ k.f o * u * conj (fftZ k.f o * u)) = ((12289 ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((12289 ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) = 12289 ^ 2 * (u * conj u) by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring]
    simp only [RawKey.g00, RawKey.g10, RawKey.g11, map_add, map_mul, map_neg, Complex.conj_conj]
    linear_combination (u * conj u) * ((conj (fftZ k.f o) * conj (fftZ k.G o) -
      conj (fftZ k.g o) * conj (fftZ k.F o)) * hd + 12289 * hd')
  rw [e, Complex.ofReal_re]

section Size

variable (C : Choices) (hw : C.word = none) (hr : C.x.rm ≠ .floor) {L : ℕ}
  (htw : twOkN C.x.rc (L + 1) = true)
include hw hr htw

/-- **The executable `c/q`** at size `2^(L+1)` (`√(2^(L+1)) ≤ sqHi`): `w̄ = divq(fftW c)` has
`‖q·w̄ − ĉ‖ ≤ Q_w` and `‖w̄‖ ≤ W̄`. -/
theorem root_wG {sqHi : ℚ} (hhi : √((2 : ℝ) ^ (L + 1)) ≤ sqHi) (c : ZPoly (L + 1))
    (hc : ∀ i, |c i| < 12289) :
    l2 (fun o => 12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o) ≤
        qWG L sqHi (epsQ C.x.rm) ∧
      l2 (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC) ≤ wBarG L sqHi (epsQ C.x.rm) := by
  set qt : ℝ := (Cx.qinv C.x.rm).toReal
  have hε : |12289 * qt - 1| = (epsQ C.x.rm : ℝ) := by
    simp only [epsQ, qt, Fx.toReal_eq_toRat]; push_cast; rfl
  have hε0 : (0 : ℝ) ≤ epsQ C.x.rm := by rw [← hε]; exact abs_nonneg _
  have hq1 : ‖((12289 * qt : ℝ) : ℂ)‖ ≤ 1 + epsQ C.x.rm := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← hε]
    have := abs_sub_abs_le_abs_sub (12289 * qt) 1
    rw [abs_one] at this
    linarith
  have hch := l2_fftZ_leG L c hc
  have hF := lemmaF C hw hr htw (L + 1) le_rfl c
  have hd : l2 (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC -
      (fftW C (L + 1) c o).toC * (qt : ℂ)) ≤
      sqHi * (√2 / 2 ^ 65) := l2_le_sqHi hhi (by positivity) fun o => Cx.divq_err' hr _
  have e : (fun o => 12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o) =
      ((fun o => ((12289 * qt : ℝ) : ℂ) * (cv (fftW C (L + 1) c) - fftZ c) o) +
        (fun o => ((12289 * qt - 1 : ℝ) : ℂ) * fftZ c o)) +
        fun o => (12289 : ℂ) * (((fftW C (L + 1) c o).divq C.x.rm).toC -
          (fftW C (L + 1) c o).toC * (qt : ℂ)) := by
    funext o
    simp only [cv, Pi.add_apply, Pi.sub_apply]
    push_cast
    ring
  have hA : l2 (fun o => 12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o) ≤
      (1 + epsQ C.x.rm) * (aLF (L + 1) * chatG L + bLF (L + 1)) + epsQ C.x.rm * chatG L +
        12289 * sqHi * ρhq := by
    rw [e]
    have h1 := l2_const_mul ((12289 * qt : ℝ) : ℂ) (cv (fftW C (L + 1) c) - fftZ c)
    have h2 := l2_const_mul ((12289 * qt - 1 : ℝ) : ℂ) (fftZ c)
    have h3 := l2_const_mul (12289 : ℂ) (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC -
      (fftW C (L + 1) c o).toC * (qt : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, hε] at h2
    rw [show ‖(12289 : ℂ)‖ = 12289 by norm_num] at h3
    have h4 := l2_add_le ((fun o => ((12289 * qt : ℝ) : ℂ) * (cv (fftW C (L + 1) c) - fftZ c) o) +
        (fun o => ((12289 * qt - 1 : ℝ) : ℂ) * fftZ c o)) fun o => (12289 : ℂ) *
          (((fftW C (L + 1) c o).divq C.x.rm).toC - (fftW C (L + 1) c o).toC * (qt : ℂ))
    have h5 := l2_add_le (fun o => ((12289 * qt : ℝ) : ℂ) * (cv (fftW C (L + 1) c) - fftZ c) o)
      fun o => ((12289 * qt - 1 : ℝ) : ℂ) * fftZ c o
    have ha := aF_le_aLF (L + 1)
    have hb := bF_le_bLF (L + 1)
    have haF : 0 ≤ aF (L + 1) := by unfold aF; positivity
    have hFl : l2 (cv (fftW C (L + 1) c) - fftZ c) ≤ aLF (L + 1) * chatG L + bLF (L + 1) :=
      hF.trans (by nlinarith [l2_nonneg (fftZ c), mul_le_mul_of_nonneg_left hch haF])
    have hρh : √2 / 2 ^ 65 ≤ (ρhq : ℝ) := by
      simp only [ρhq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
    have g1 := mul_le_mul hq1 hFl (l2_nonneg _) (by linarith)
    have g2 := mul_le_mul_of_nonneg_left hch hε0
    have g3 := mul_le_mul_of_nonneg_left hρh ((Real.sqrt_nonneg _).trans hhi)
    nlinarith [l2_nonneg (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC -
      (fftW C (L + 1) c o).toC * (qt : ℂ))]
  have hQ : l2 (fun o => 12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o) ≤
      (qWG L sqHi (epsQ C.x.rm) : ℝ) := hA.trans (le_upR (le_of_eq (by push_cast; ring)))
  refine ⟨hQ, le_upR ?_⟩
  have e2 : (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC) =
      (fun o => (1 / 12289 : ℂ) * (12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o)) +
        fun o => (1 / 12289 : ℂ) * fftZ c o := by
    funext o; simp only [Pi.add_apply]; ring
  rw [e2]
  have h1 := l2_const_mul (1 / 12289 : ℂ)
    (fun o => 12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o)
  have h2 := l2_const_mul (1 / 12289 : ℂ) (fftZ c)
  rw [show ‖(1 / 12289 : ℂ)‖ = 1 / 12289 by norm_num] at h1 h2
  have := l2_add_le (fun o => (1 / 12289 : ℂ) * (12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC -
    fftZ c o)) fun o => (1 / 12289 : ℂ) * fftZ c o
  rw [show (((chatG L + qWG L sqHi (epsQ C.x.rm)) / 12289 : ℚ) : ℝ) =
    ((chatG L : ℝ) + qWG L sqHi (epsQ C.x.rm)) / 12289 by push_cast; ring]
  linarith

omit hw hr htw in
/-- The facts of the check's root data at a slot of a key of size `2^(L+1)`. -/
theorem root_slotG (σq : ℚ) (k : RawKey (L + 1)) (hok : (keyDG L σq C.x C.xn k).root.ok = true)
    (o : Out (L + 1)) :
    ∃ lam eF ef : ℝ, (∀ δ0 δ1 : ℂ, (k.g00 o).re * ‖δ0‖ ^ 2 +
        2 * (δ0 * conj (k.g10 o) * conj δ1).re + (k.g11 o).re * ‖δ1‖ ^ 2 ≤
        lam * (‖δ0‖ ^ 2 + ‖δ1‖ ^ 2)) ∧ lam ≤ (keyDG L σq C.x C.xn k).root.lmax ∧
      lam * (eF ^ 2 + ef ^ 2) ≤ (keyDG L σq C.x C.xn k).root.le ∧
      ‖(fftW (cOf C.x) (L + 1) k.F o).toC - fftZ k.F o‖ ≤ eF ∧
      eF ≤ (keyDG L σq C.x C.xn k).root.eF ∧
      ‖(fftW (cOf C.x) (L + 1) k.f o).toC - fftZ k.f o‖ ≤ ef ∧
      ef ≤ (keyDG L σq C.x C.xn k).root.ef ∧ ‖fftZ k.F o‖ ≤ (keyDG L σq C.x C.xn k).root.mF ∧
      ‖fftZ k.f o‖ ≤ (keyDG L σq C.x C.xn k).root.mf := by
  obtain ⟨h00, h10, h11⟩ := gramB_holds C.x (64 + C.xn) k
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := foldOut_root_le (L + 1) (fun o =>
    rootSlot ((gramB C.x (64 + C.xn) k).1 o) ((gramB C.x (64 + C.xn) k).2.1 o)
      ((gramB C.x (64 + C.xn) k).2.2 o) (fftB C.x (64 + C.xn) (L + 1) k.F o)
      (fftB C.x (64 + C.xn) (L + 1) k.f o) (fftW (cOf C.x) (L + 1) k.F o)
      (fftW (cOf C.x) (L + 1) k.f o)) hok o
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rootSlot_facts (h00 o) (h10 o) (h11 o)
    (fftB_holds C.x (64 + C.xn) (L + 1) k.F o)
    (fftB_holds C.x (64 + C.xn) (L + 1) k.f o) s0
  refine ⟨_, _, _, f1, by exact_mod_cast s1, f4.trans (by exact_mod_cast s2), f2,
    by exact_mod_cast s5, f3, by exact_mod_cast s6, f5.trans (by exact_mod_cast s3),
    f6.trans (by exact_mod_cast s4)⟩

omit hr htw in
/-- The exact root target and its executable error at size `2^(L+1)`, in parts: aligned (`u`),
unaligned (`w̄`) and the products' rounding. -/
theorem root_partsG (hq : C.qinv = .w77) (ho : C.target = .scaleFirst) (k : RawKey (L + 1))
    (c : ZPoly (L + 1)) (o : Out (L + 1)) :
    (cv (targetX C k.f k.F c).1 o - -(fftZ c o / 12289 * fftZ k.F o)) =
        -(fftZ k.F o * (((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289)) +
          -(((fftW C (L + 1) c o).divq C.x.rm).toC * (cv (fftW C (L + 1) k.F) o - fftZ k.F o)) +
          ((((fftW C (L + 1) c o).divq C.x.rm).neg.mul C.x.rm (fftW C (L + 1) k.F o)).toC -
            (((fftW C (L + 1) c o).divq C.x.rm).neg).toC * (fftW C (L + 1) k.F o).toC) ∧
      (cv (targetX C k.f k.F c).2 o - fftZ c o / 12289 * fftZ k.f o) =
        fftZ k.f o * (((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289) +
          ((fftW C (L + 1) c o).divq C.x.rm).toC * (cv (fftW C (L + 1) k.f) o - fftZ k.f o) +
          ((((fftW C (L + 1) c o).divq C.x.rm).mul C.x.rm (fftW C (L + 1) k.f o)).toC -
            ((fftW C (L + 1) c o).divq C.x.rm).toC * (fftW C (L + 1) k.f o).toC) := by
  obtain ⟨e1, e2⟩ := targetX_eq C hw ho hq k.f k.F c o
  simp only [cv, e1, e2, Cx.toC_neg]
  constructor <;> ring

/-- **The root operands** at size `2^(L+1)` (`√(2^(L+1)) ≤ sqHi`): the executable target error
`≤ Δ0`, the exact target energy `≤ E0`, its `T1` part `≤ T1_0`. -/
theorem root_opsG (σq : ℚ) {sqHi : ℚ} (hhi : √((2 : ℝ) ^ (L + 1)) ≤ sqHi) (hq : C.qinv = .w77)
    (ho : C.target = .scaleFirst) (k : RawKey (L + 1)) (c : ZPoly (L + 1)) (hc : ∀ i, |c i| < 12289)
    (hok : (keyDG L σq C.x C.xn k).root.ok = true) :
    pn (cv (targetX C k.f k.F c).1 - (fun o => -(fftZ c o / 12289 * fftZ k.F o)),
        cv (targetX C k.f k.F c).2 - fun o => fftZ c o / 12289 * fftZ k.f o) ≤
        delta0G L sqHi (keyDG L σq C.x C.xn k) ∧
      pn ((fun o => -(fftZ c o / 12289 * fftZ k.F o)), fun o => fftZ c o / 12289 * fftZ k.f o) ^ 2
        ≤ e0G L (keyDG L σq C.x C.xn k) ∧
      l2 (fun o => fftZ c o / 12289 * fftZ k.f o) ^ 2 ≤ t10G L (keyDG L σq C.x C.xn k) := by
  obtain ⟨hQ, hW⟩ := root_wG C hw hr htw hhi c hc
  have hch := l2_fftZ_leG L c hc
  have hsl := root_slotG C σq k hok
  simp only [fftW_cOf C hw] at hsl
  set RD := (keyDG L σq C.x C.xn k).root
  have hmF : ∀ o, ‖fftZ k.F o‖ ≤ RD.mF := fun o => by
    obtain ⟨_, _, _, -, -, -, -, -, -, -, h, -⟩ := hsl o; exact h
  have hmf : ∀ o, ‖fftZ k.f o‖ ≤ RD.mf := fun o => by
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, h⟩ := hsl o; exact h
  have heF : ∀ o, ‖cv (fftW C (L + 1) k.F) o - fftZ k.F o‖ ≤ RD.eF := fun o => by
    obtain ⟨_, _, _, -, -, -, h1, h2, -, -, -, -⟩ := hsl o; exact h1.trans h2
  have hef : ∀ o, ‖cv (fftW C (L + 1) k.f) o - fftZ k.f o‖ ≤ RD.ef := fun o => by
    obtain ⟨_, _, _, -, -, -, -, -, h1, h2, -, -⟩ := hsl o; exact h1.trans h2
  have hmF0 : (0 : ℝ) ≤ RD.mF := (norm_nonneg _).trans (hmF (o0 (L + 1)))
  have hmf0 : (0 : ℝ) ≤ RD.mf := (norm_nonneg _).trans (hmf (o0 (L + 1)))
  have heF0 : (0 : ℝ) ≤ RD.eF := (norm_nonneg _).trans (heF (o0 (L + 1)))
  have hef0 : (0 : ℝ) ≤ RD.ef := (norm_nonneg _).trans (hef (o0 (L + 1)))
  have hu : l2 (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289) ≤
      (qWG L sqHi (epsQ C.x.rm) : ℝ) / 12289 := by
    have := l2_const_mul (1 / 12289 : ℂ)
      (fun o => 12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o)
    rw [show ‖(1 / 12289 : ℂ)‖ = 1 / 12289 by norm_num] at this
    rw [show (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289) = fun o =>
      (1 / 12289 : ℂ) * (12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o) from
        funext fun o => by ring]
    linarith
  have hρ : √2 / 2 ^ 64 ≤ (ρq : ℝ) := by
    simp only [ρq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hrnd : ∀ (z u : Cx 64), ‖(z.mul C.x.rm u).toC - z.toC * u.toC‖ ≤ ρq := fun z u => by
    have := RMode.cmul_err C.x.rm hr z u
    have e : √2 * (1 / 2 ^ 64 : ℝ) = √2 / 2 ^ 64 := by ring
    linarith
  have hρ0 : (0 : ℝ) ≤ ρq := by norm_num [ρq, sqrt2Q]
  have b0 : l2 (cv (targetX C k.f k.F c).1 - fun o => -(fftZ c o / 12289 * fftZ k.F o)) ≤
      RD.mF * qWG L sqHi (epsQ C.x.rm) / 12289 + RD.eF * wBarG L sqHi (epsQ C.x.rm) +
        sqHi * ρq := by
    have e : (cv (targetX C k.f k.F c).1 - fun o => -(fftZ c o / 12289 * fftZ k.F o)) =
        ((-fun o => fftZ k.F o * (((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289)) +
          -fun o => (cv (fftW C (L + 1) k.F) o - fftZ k.F o) *
            ((fftW C (L + 1) c o).divq C.x.rm).toC) +
        fun o => (((fftW C (L + 1) c o).divq C.x.rm).neg.mul C.x.rm (fftW C (L + 1) k.F o)).toC -
          (((fftW C (L + 1) c o).divq C.x.rm).neg).toC * (fftW C (L + 1) k.F o).toC := by
      funext o
      rw [Pi.sub_apply, (root_partsG C hw hq ho k c o).1]
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    rw [e]
    have g1 := l2_mul_le (fftZ k.F)
      (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289) _ hmF0 hmF
    have g2 := l2_mul_le (fun o => cv (fftW C (L + 1) k.F) o - fftZ k.F o)
      (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC) _ heF0 heF
    have g3 := l2_le_sqHi hhi hρ0 fun o =>
      hrnd ((fftW C (L + 1) c o).divq C.x.rm).neg (fftW C (L + 1) k.F o)
    have hn : ∀ x : Out (L + 1) → ℂ, l2 (-x) = l2 x := fun x => by
      simp only [l2, Pi.neg_apply, norm_neg]
    have a1 := l2_add_le ((-fun o => fftZ k.F o * (((fftW C (L + 1) c o).divq C.x.rm).toC -
      fftZ c o / 12289)) + -fun o => (cv (fftW C (L + 1) k.F) o - fftZ k.F o) *
        ((fftW C (L + 1) c o).divq C.x.rm).toC) fun o =>
          (((fftW C (L + 1) c o).divq C.x.rm).neg.mul C.x.rm (fftW C (L + 1) k.F o)).toC -
          (((fftW C (L + 1) c o).divq C.x.rm).neg).toC * (fftW C (L + 1) k.F o).toC
    have a2 := l2_add_le (-fun o => fftZ k.F o * (((fftW C (L + 1) c o).divq C.x.rm).toC -
      fftZ c o / 12289)) (-fun o => (cv (fftW C (L + 1) k.F) o - fftZ k.F o) *
        ((fftW C (L + 1) c o).divq C.x.rm).toC)
    rw [hn, hn] at a2
    have m1 := mul_le_mul_of_nonneg_left hu hmF0
    have m2 := mul_le_mul_of_nonneg_left hW heF0
    rw [mul_div_assoc]
    linarith
  have b1 : l2 (cv (targetX C k.f k.F c).2 - fun o => fftZ c o / 12289 * fftZ k.f o) ≤
      RD.mf * qWG L sqHi (epsQ C.x.rm) / 12289 + RD.ef * wBarG L sqHi (epsQ C.x.rm) +
        sqHi * ρq := by
    have e : (cv (targetX C k.f k.F c).2 - fun o => fftZ c o / 12289 * fftZ k.f o) =
        ((fun o => fftZ k.f o * (((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289)) +
          fun o => (cv (fftW C (L + 1) k.f) o - fftZ k.f o) *
            ((fftW C (L + 1) c o).divq C.x.rm).toC) +
        fun o => (((fftW C (L + 1) c o).divq C.x.rm).mul C.x.rm (fftW C (L + 1) k.f o)).toC -
          ((fftW C (L + 1) c o).divq C.x.rm).toC * (fftW C (L + 1) k.f o).toC := by
      funext o
      rw [Pi.sub_apply, (root_partsG C hw hq ho k c o).2]
      simp only [Pi.add_apply]
      ring
    rw [e]
    have g1 := l2_mul_le (fftZ k.f)
      (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o / 12289) _ hmf0 hmf
    have g2 := l2_mul_le (fun o => cv (fftW C (L + 1) k.f) o - fftZ k.f o)
      (fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC) _ hef0 hef
    have g3 := l2_le_sqHi hhi hρ0 fun o =>
      hrnd ((fftW C (L + 1) c o).divq C.x.rm) (fftW C (L + 1) k.f o)
    have a1 := l2_add_le ((fun o => fftZ k.f o * (((fftW C (L + 1) c o).divq C.x.rm).toC -
      fftZ c o / 12289)) + fun o => (cv (fftW C (L + 1) k.f) o - fftZ k.f o) *
        ((fftW C (L + 1) c o).divq C.x.rm).toC) fun o =>
          (((fftW C (L + 1) c o).divq C.x.rm).mul C.x.rm (fftW C (L + 1) k.f o)).toC -
          ((fftW C (L + 1) c o).divq C.x.rm).toC * (fftW C (L + 1) k.f o).toC
    have a2 := l2_add_le (fun o => fftZ k.f o * (((fftW C (L + 1) c o).divq C.x.rm).toC -
      fftZ c o / 12289)) (fun o => (cv (fftW C (L + 1) k.f) o - fftZ k.f o) *
        ((fftW C (L + 1) c o).divq C.x.rm).toC)
    have m1 := mul_le_mul_of_nonneg_left hu hmf0
    have m2 := mul_le_mul_of_nonneg_left hW hef0
    rw [mul_div_assoc]
    linarith
  have hwq : ∀ (x : Out (L + 1) → ℂ) (M : ℝ), 0 ≤ M → (∀ o, ‖x o‖ ≤ M) →
      l2 (fun o => fftZ c o / 12289 * x o) ≤ M * chatG L / 12289 := by
    intro x M hM hx
    have h1 := l2_mul_le x (fun o => fftZ c o / 12289) M hM hx
    have h2 := l2_const_mul (1 / 12289 : ℂ) (fftZ c)
    rw [show ‖(1 / 12289 : ℂ)‖ = 1 / 12289 by norm_num] at h2
    rw [show (fun o => fftZ c o / 12289 * x o) = fun o => x o * (fftZ c o / 12289) from
      funext fun o => by ring]
    rw [show (fun o => fftZ c o / 12289) = fun o => (1 / 12289 : ℂ) * fftZ c o from
      funext fun o => by ring] at h1
    have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : 1 / 12289 * l2 (fftZ c) ≤
      1 / 12289 * (chatG L : ℝ))) hM
    linarith
  have hn : ∀ x : Out (L + 1) → ℂ, l2 (fun o => -x o) = l2 x := fun x => by
    simp only [l2, norm_neg]
  have t0b := hwq (fftZ k.F) _ hmF0 hmF
  have t1b := hwq (fftZ k.f) _ hmf0 hmf
  refine ⟨?_, ?_, ?_⟩
  · rw [pn, delta0G]
    refine le_sqrtUB (le_upR ?_)
    push_cast
    exact add_le_add (pow_le_pow_left₀ (l2_nonneg _) b0 2) (pow_le_pow_left₀ (l2_nonneg _) b1 2)
  · rw [pn, Real.sq_sqrt (by positivity), hn, e0G]
    refine le_upR ?_
    push_cast
    have := pow_le_pow_left₀ (l2_nonneg _) t0b 2
    have := pow_le_pow_left₀ (l2_nonneg _) t1b 2
    rw [div_pow, mul_pow] at *
    nlinarith
  · rw [t10G]
    refine le_upR ?_
    push_cast
    have := pow_le_pow_left₀ (l2_nonneg _) t1b 2
    rw [div_pow, mul_pow] at this
    nlinarith

omit hw hr htw in
/-- `√(x/(2^(L+1)σ²)) ≤ √x/(sqLo·σ)` for `0 < σ`, `0 < sqLo ≤ √(2^(L+1))`. -/
theorem sqrt_div_rootG {σ : ℝ} {sqLo : ℚ} (hσ : 0 < σ) (hlo0 : 0 < sqLo)
    (hlo : (sqLo : ℝ) ≤ √((2 : ℝ) ^ (L + 1))) (x : ℝ) :
    √(x / (2 ^ (L + 1) * σ ^ 2)) ≤ √x / (sqLo * σ) := by
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right hlo hσ.le)

/-- **The root energy** at size `2^(L+1)` (true constant `σ = σq > 0`, `0 < sqLo ≤ √(2^(L+1)) ≤
sqHi`, `2^(L+2) ≤ Nc`): the true tree's energy of the executable target error is at most `Root`
(aligned part `‖q(w̄ − w)‖²/(nσ²)`, unaligned and products by `λ`). -/
theorem root_energyG (σ : ℝ) {σq : ℚ} (hσ : σ = σq) (hσq : 0 < σq) {Nc : ℕ} {sqLo sqHi : ℚ}
    (hlo0 : 0 < sqLo) (hlo : (sqLo : ℝ) ≤ √((2 : ℝ) ^ (L + 1)))
    (hhi : √((2 : ℝ) ^ (L + 1)) ≤ sqHi) (hNc : 2 ^ (L + 2) ≤ Nc) (hq : C.qinv = .w77)
    (ho : C.target = .scaleFirst) (k : RawKey (L + 1)) (c : ZPoly (L + 1))
    (hc : ∀ i, |c i| < 12289) (hok : (keyDG L σq C.x C.xn k).root.ok = true)
    (hn : ntruB k = true) :
    √(wnormSq (2 ^ (L + 1 + 1)) (ffldl σ (L + 1) k.g00 k.g10 k.g11).leafσ
      ((ffldl σ (L + 1) k.g00 k.g10 k.g11).toG.bwd
        (cv (targetX C k.f k.F c).1 - (fun o => -(fftZ c o / 12289 * fftZ k.F o)),
          cv (targetX C k.f k.F c).2 - fun o => fftZ c o / 12289 * fftZ k.f o))) ≤
      rootUpG L σq Nc sqLo sqHi (keyDG L σq C.x C.xn k) := by
  obtain ⟨h0r, h0p, h0R, h1r, h1p, h1R⟩ := root_premises k hn
  have hg11 : ∀ o, (k.g11 o).im = 0 := fun o => by
    simp only [RawKey.g11, Complex.mul_conj, Complex.add_im, Complex.ofReal_im, add_zero]
  obtain ⟨hQ, hW⟩ := root_wG C hw hr htw hhi c hc
  have hsl := root_slotG C σq k hok
  simp only [fftW_cOf C hw] at hsl
  set U := ffldl σ (L + 1) k.g00 k.g10 k.g11
  have hσ0 : (0 : ℝ) < σ := by rw [hσ]; exact_mod_cast hσq
  have hN : (0 : ℝ) < 2 ^ (L + 1) * σ ^ 2 := by positivity
  have hE : ∀ (δ : (Out (L + 1) → ℂ) × (Out (L + 1) → ℂ)) (B : Out (L + 1) → ℝ),
      (∀ o, (k.g00 o).re * ‖δ.1 o‖ ^ 2 + 2 * (δ.1 o * conj (k.g10 o) * conj (δ.2 o)).re +
        (k.g11 o).re * ‖δ.2 o‖ ^ 2 ≤ B o) →
      wnormSq (2 ^ (L + 1 + 1)) U.leafσ (U.toG.bwd δ) ≤ (∑ o, B o) / (2 ^ (L + 1) * σ ^ 2) := by
    intro δ B hB
    rw [W0_root_gram σ k.g00 k.g10 k.g11 h0r h0p h0R h1r h1p h1R δ, Finset.sum_div]
    exact Finset.sum_le_sum fun o _ => div_le_div_of_nonneg_right (hB o) hN.le
  set wb : Out (L + 1) → ℂ := fun o => ((fftW C (L + 1) c o).divq C.x.rm).toC
  set u : Out (L + 1) → ℂ := fun o => wb o - fftZ c o / 12289
  have hu : 12289 * l2 u ≤ (qWG L sqHi (epsQ C.x.rm) : ℝ) := by
    have := l2_const_mul (1 / 12289 : ℂ)
      (fun o => 12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC - fftZ c o)
    rw [show ‖(1 / 12289 : ℂ)‖ = 1 / 12289 by norm_num] at this
    rw [show u = fun o => (1 / 12289 : ℂ) * (12289 * ((fftW C (L + 1) c o).divq C.x.rm).toC -
      fftZ c o) from funext fun o => by simp only [u, wb]; ring]
    linarith
  set δA : (Out (L + 1) → ℂ) × (Out (L + 1) → ℂ) :=
    (fun o => -(fftZ k.F o * u o), fun o => fftZ k.f o * u o)
  set δB : (Out (L + 1) → ℂ) × (Out (L + 1) → ℂ) :=
    (fun o => -(wb o * (cv (fftW C (L + 1) k.F) o - fftZ k.F o)),
      fun o => wb o * (cv (fftW C (L + 1) k.f) o - fftZ k.f o))
  set δC : (Out (L + 1) → ℂ) × (Out (L + 1) → ℂ) :=
    (fun o => (((fftW C (L + 1) c o).divq C.x.rm).neg.mul C.x.rm (fftW C (L + 1) k.F o)).toC -
        (((fftW C (L + 1) c o).divq C.x.rm).neg).toC * (fftW C (L + 1) k.F o).toC,
      fun o => (((fftW C (L + 1) c o).divq C.x.rm).mul C.x.rm (fftW C (L + 1) k.f o)).toC -
        ((fftW C (L + 1) c o).divq C.x.rm).toC * (fftW C (L + 1) k.f o).toC)
  have hΔ : (cv (targetX C k.f k.F c).1 - (fun o => -(fftZ c o / 12289 * fftZ k.F o)),
      cv (targetX C k.f k.F c).2 - fun o => fftZ c o / 12289 * fftZ k.f o) = δA + δB + δC := by
    refine Prod.ext (funext fun o => ?_) (funext fun o => ?_)
    · change (cv (targetX C k.f k.F c).1 - _) o = (δA + δB + δC).1 o
      rw [Pi.sub_apply, (root_partsG C hw hq ho k c o).1]
      simp only [δA, δB, δC, u, wb, Prod.fst_add, Pi.add_apply]
    · change (cv (targetX C k.f k.F c).2 - _) o = (δA + δB + δC).2 o
      rw [Pi.sub_apply, (root_partsG C hw hq ho k c o).2]
      simp only [δA, δB, δC, u, wb, Prod.snd_add, Pi.add_apply]
  have hb : U.toG.bwd (δA + δB + δC) = U.toG.bwd δA + U.toG.bwd δB + U.toG.bwd δC := by
    funext i; rw [GTree.bwd_add, GTree.bwd_add]; rfl
  rw [hΔ, hb]
  have m1 := sqrt_wnormSq_add_le (2 ^ (L + 1 + 1)) U.leafσ (U.toG.bwd δA + U.toG.bwd δB)
    (U.toG.bwd δC)
  have m2 := sqrt_wnormSq_add_le (2 ^ (L + 1 + 1)) U.leafσ (U.toG.bwd δA) (U.toG.bwd δB)
  have eA := hE δA (fun o => 12289 ^ 2 * ‖u o‖ ^ 2) fun o =>
    (gram_aligned k hn o (u o) (h0r o) (hg11 o)).le
  have hlam : ∀ o, ∀ lam : ℝ, (∀ δ0 δ1 : ℂ, (k.g00 o).re * ‖δ0‖ ^ 2 +
      2 * (δ0 * conj (k.g10 o) * conj δ1).re + (k.g11 o).re * ‖δ1‖ ^ 2 ≤
      lam * (‖δ0‖ ^ 2 + ‖δ1‖ ^ 2)) → 0 ≤ lam := fun o lam f1 => by
    have := f1 1 0
    simp only [norm_one, norm_zero, one_pow, mul_one, map_zero, mul_zero,
      Complex.zero_re, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    linarith [h0p o]
  have eB := hE δB (fun o => (keyDG L σq C.x C.xn k).root.le * ‖wb o‖ ^ 2) fun o => by
    obtain ⟨lam, eF, ef, f1, -, f3, f4, -, f6, -, -, -⟩ := hsl o
    refine (f1 _ _).trans ?_
    have hl : 0 ≤ lam := hlam o lam f1
    simp only [δB, norm_neg, norm_mul, mul_pow]
    have g1 := pow_le_pow_left₀ (norm_nonneg _) f4 2
    have g2 := pow_le_pow_left₀ (norm_nonneg _) f6 2
    calc lam * (‖wb o‖ ^ 2 * ‖cv (fftW C (L + 1) k.F) o - fftZ k.F o‖ ^ 2 +
          ‖wb o‖ ^ 2 * ‖cv (fftW C (L + 1) k.f) o - fftZ k.f o‖ ^ 2) =
          ‖wb o‖ ^ 2 * (lam * (‖cv (fftW C (L + 1) k.F) o - fftZ k.F o‖ ^ 2 +
            ‖cv (fftW C (L + 1) k.f) o - fftZ k.f o‖ ^ 2)) := by ring
      _ ≤ ‖wb o‖ ^ 2 * (lam * (eF ^ 2 + ef ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add g1 g2) hl)
            (sq_nonneg _)
      _ ≤ ‖wb o‖ ^ 2 * (keyDG L σq C.x C.xn k).root.le :=
          mul_le_mul_of_nonneg_left f3 (sq_nonneg _)
      _ = _ := by ring
  have hρ : √2 / 2 ^ 64 ≤ (ρq : ℝ) := by
    simp only [ρq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hrnd : ∀ (z u : Cx 64), ‖(z.mul C.x.rm u).toC - z.toC * u.toC‖ ≤ ρq := fun z u => by
    have := RMode.cmul_err C.x.rm hr z u
    have e : √2 * (1 / 2 ^ 64 : ℝ) = √2 / 2 ^ 64 := by ring
    linarith
  have eC := hE δC (fun _ => (keyDG L σq C.x C.xn k).root.lmax * (2 * (ρq : ℝ) ^ 2)) fun o => by
    obtain ⟨lam, -, -, f1, f2, -, -, -, -, -, -, -⟩ := hsl o
    refine (f1 _ _).trans ?_
    have hl : 0 ≤ lam := hlam o lam f1
    have g1 := pow_le_pow_left₀ (norm_nonneg _) (hrnd ((fftW C (L + 1) c o).divq C.x.rm).neg
      (fftW C (L + 1) k.F o)) 2
    have g2 := pow_le_pow_left₀ (norm_nonneg _) (hrnd ((fftW C (L + 1) c o).divq C.x.rm)
      (fftW C (L + 1) k.f o)) 2
    have hs : ‖δC.1 o‖ ^ 2 + ‖δC.2 o‖ ^ 2 ≤ 2 * (ρq : ℝ) ^ 2 := by
      simp only [δC]; linarith
    calc lam * (‖δC.1 o‖ ^ 2 + ‖δC.2 o‖ ^ 2) ≤ lam * (2 * (ρq : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hs hl
      _ ≤ _ := mul_le_mul_of_nonneg_right f2 (by positivity)
  have hlmax : (0 : ℝ) ≤ (keyDG L σq C.x C.xn k).root.lmax := by
    obtain ⟨lam, -, -, f1, f2, -, -, -, -, -, -, -⟩ := hsl (o0 (L + 1))
    exact (hlam _ lam f1).trans f2
  have hsl0 : (0 : ℝ) < sqLo * σ := by positivity
  have hsUB : ∀ q : ℚ, (0 : ℝ) ≤ sqrtUB 200 q := fun q =>
    (Real.sqrt_nonneg _).trans (sqrt_le_sqrtUB 200 q)
  have hρ0 : (0 : ℝ) ≤ ρq := by norm_num [ρq, sqrt2Q]
  have sA : √(wnormSq (2 ^ (L + 1 + 1)) U.leafσ (U.toG.bwd δA)) ≤
      (qWG L sqHi (epsQ C.x.rm) : ℝ) / (sqLo * σ) := by
    refine (Real.sqrt_le_sqrt eA).trans ((sqrt_div_rootG hσ0 hlo0 hlo _).trans ?_)
    refine div_le_div_of_nonneg_right ?_ hsl0.le
    rw [← Finset.mul_sum, ← l2_sq, show (12289 : ℝ) ^ 2 * l2 u ^ 2 = (12289 * l2 u) ^ 2 by ring,
      Real.sqrt_sq (by positivity [l2_nonneg u])]
    exact hu
  have sB : √(wnormSq (2 ^ (L + 1 + 1)) U.leafσ (U.toG.bwd δB)) ≤
      (sqrtUB 200 (keyDG L σq C.x C.xn k).root.le : ℝ) * wBarG L sqHi (epsQ C.x.rm) /
        (sqLo * σ) := by
    refine (Real.sqrt_le_sqrt eB).trans ((sqrt_div_rootG hσ0 hlo0 hlo _).trans ?_)
    rw [← Finset.mul_sum, ← l2_sq, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (l2_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_mul (sqrt_le_sqrtUB 200 _) hW (l2_nonneg _)
      (hsUB _)) hsl0.le
  have sC : √(wnormSq (2 ^ (L + 1 + 1)) U.leafσ (U.toG.bwd δC)) ≤
      (sqrtUB 200 ((keyDG L σq C.x C.xn k).root.lmax * Nc) : ℝ) * ρq / (sqLo * σ) := by
    refine (Real.sqrt_le_sqrt eC).trans ((sqrt_div_rootG hσ0 hlo0 hlo _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, card_out, nsmul_eq_mul,
      show (((2 ^ (L + 1) : ℕ) : ℝ)) * ((keyDG L σq C.x C.xn k).root.lmax * (2 * (ρq : ℝ) ^ 2)) =
        (((keyDG L σq C.x C.xn k).root.lmax * 2 ^ (L + 2) : ℚ) : ℝ) * (ρq : ℝ) ^ 2 by
          push_cast; ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hρ0]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt ?_).trans (sqrt_le_sqrtUB 200 _)) hρ0) hsl0.le
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNc) hlmax
  have hsum : √(wnormSq (2 ^ (L + 1 + 1)) U.leafσ (U.toG.bwd δA + U.toG.bwd δB + U.toG.bwd δC))
      ≤ (qWG L sqHi (epsQ C.x.rm) : ℝ) / (sqLo * σ) +
        (sqrtUB 200 (keyDG L σq C.x C.xn k).root.le : ℝ) * wBarG L sqHi (epsQ C.x.rm) /
          (sqLo * σ) +
        (sqrtUB 200 ((keyDG L σq C.x C.xn k).root.lmax * Nc) : ℝ) * ρq / (sqLo * σ) :=
    m1.trans (add_le_add (m2.trans (add_le_add sA sB)) sC)
  refine hsum.trans (le_upR (le_of_eq ?_))
  have hkeq : (keyDG L σq C.x C.xn k).eq = epsQ C.x.rm := rfl
  simp only [hkeq]
  rw [hσ]
  push_cast
  ring

end Size

variable (C : Choices) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
  (htw : twOkN C.x.rc 10 = true)
include hw hr htw

/-- **The executable `c/q`**: `w̄ = divq(fftW c)` has `‖q·w̄ − ĉ‖ ≤ Q_w` and `‖w̄‖ ≤ W̄`. -/
theorem root_w (c : ZPoly 10) (hc : ∀ i, |c i| < 12289) :
    l2 (fun o => 12289 * ((fftW C 10 c o).divq C.x.rm).toC - fftZ c o) ≤ qW (epsQ C.x.rm) ∧
      l2 (fun o => ((fftW C 10 c o).divq C.x.rm).toC) ≤ wBar (epsQ C.x.rm) := by
  rw [qW_eqG, wBar_eqG]
  exact root_wG C hw hr htw sqrt_two_pow_ten_le c hc

omit hw hr htw in
/-- The facts of the check's root data at a slot of a key passing `fG − gF = q`. -/
theorem root_slot (k : RawKey 10) (hok : (keyD C.x C.xn k).root.ok = true) (o : Out 10) :
    ∃ lam eF ef : ℝ, (∀ δ0 δ1 : ℂ, (k.g00 o).re * ‖δ0‖ ^ 2 +
        2 * (δ0 * conj (k.g10 o) * conj δ1).re + (k.g11 o).re * ‖δ1‖ ^ 2 ≤
        lam * (‖δ0‖ ^ 2 + ‖δ1‖ ^ 2)) ∧ lam ≤ (keyD C.x C.xn k).root.lmax ∧
      lam * (eF ^ 2 + ef ^ 2) ≤ (keyD C.x C.xn k).root.le ∧
      ‖(fftW (cOf C.x) 10 k.F o).toC - fftZ k.F o‖ ≤ eF ∧ eF ≤ (keyD C.x C.xn k).root.eF ∧
      ‖(fftW (cOf C.x) 10 k.f o).toC - fftZ k.f o‖ ≤ ef ∧ ef ≤ (keyD C.x C.xn k).root.ef ∧
      ‖fftZ k.F o‖ ≤ (keyD C.x C.xn k).root.mF ∧ ‖fftZ k.f o‖ ≤ (keyD C.x C.xn k).root.mf := by
  rw [keyD_eqG] at hok ⊢
  exact root_slotG C σ1024q k hok o

omit hr htw in
/-- The exact root target and its executable error, in parts: aligned (`u`), unaligned (`w̄`)
and the products' rounding. -/
theorem root_parts (hq : C.qinv = .w77) (ho : C.target = .scaleFirst) (k : RawKey 10)
    (c : ZPoly 10) (o : Out 10) :
    (cv (targetX C k.f k.F c).1 o - -(fftZ c o / 12289 * fftZ k.F o)) =
        -(fftZ k.F o * (((fftW C 10 c o).divq C.x.rm).toC - fftZ c o / 12289)) +
          -(((fftW C 10 c o).divq C.x.rm).toC * (cv (fftW C 10 k.F) o - fftZ k.F o)) +
          ((((fftW C 10 c o).divq C.x.rm).neg.mul C.x.rm (fftW C 10 k.F o)).toC -
            (((fftW C 10 c o).divq C.x.rm).neg).toC * (fftW C 10 k.F o).toC) ∧
      (cv (targetX C k.f k.F c).2 o - fftZ c o / 12289 * fftZ k.f o) =
        fftZ k.f o * (((fftW C 10 c o).divq C.x.rm).toC - fftZ c o / 12289) +
          ((fftW C 10 c o).divq C.x.rm).toC * (cv (fftW C 10 k.f) o - fftZ k.f o) +
          ((((fftW C 10 c o).divq C.x.rm).mul C.x.rm (fftW C 10 k.f o)).toC -
            ((fftW C 10 c o).divq C.x.rm).toC * (fftW C 10 k.f o).toC) := by
  exact root_partsG C hw hq ho k c o

/-- **The root operands**: the executable target error `≤ Δ0`, the exact target energy `≤ E0`,
its `T1` part `≤ T1_0`. -/
theorem root_ops (hq : C.qinv = .w77) (ho : C.target = .scaleFirst) (k : RawKey 10)
    (c : ZPoly 10) (hc : ∀ i, |c i| < 12289) (hok : (keyD C.x C.xn k).root.ok = true) :
    pn (cv (targetX C k.f k.F c).1 - (fun o => -(fftZ c o / 12289 * fftZ k.F o)),
        cv (targetX C k.f k.F c).2 - fun o => fftZ c o / 12289 * fftZ k.f o) ≤
        delta0 (keyD C.x C.xn k) ∧
      pn ((fun o => -(fftZ c o / 12289 * fftZ k.F o)), fun o => fftZ c o / 12289 * fftZ k.f o) ^ 2
        ≤ e0 (keyD C.x C.xn k) ∧
      l2 (fun o => fftZ c o / 12289 * fftZ k.f o) ^ 2 ≤ t10 (keyD C.x C.xn k) := by
  rw [delta0_eqG, e0_eqG, t10_eqG, keyD_eqG]
  rw [keyD_eqG] at hok
  exact root_opsG C hw hr htw σ1024q sqrt_two_pow_ten_le hq ho k c hc hok

omit hw hr htw in
theorem sqrt_div_root {x : ℝ} (hx : 0 ≤ x) :
    √(x / (2 ^ (9 + 1) * σ1024 ^ 2)) = √x / (32 * σ1024) := by
  rw [Real.sqrt_div hx, show (2 : ℝ) ^ (9 + 1) * σ1024 ^ 2 = (32 * σ1024) ^ 2 by ring,
    Real.sqrt_sq (by norm_num [σ1024])]

/-- **The root energy**: the true tree's energy of the executable target error
is at most `Root` (aligned part exactly `‖q(w̄ − w)‖²/(nσ²)`, unaligned and products by `λ`). -/
theorem root_energy (hq : C.qinv = .w77) (ho : C.target = .scaleFirst) (k : RawKey 10)
    (c : ZPoly 10) (hc : ∀ i, |c i| < 12289) (hok : (keyD C.x C.xn k).root.ok = true)
    (hn : ntruB k = true) :
    √(wnormSq (2 ^ (9 + 1 + 1)) (ffldl σ1024 (9 + 1) k.g00 k.g10 k.g11).leafσ
      ((ffldl σ1024 (9 + 1) k.g00 k.g10 k.g11).toG.bwd
        (cv (targetX C k.f k.F c).1 - (fun o => -(fftZ c o / 12289 * fftZ k.F o)),
          cv (targetX C k.f k.F c).2 - fun o => fftZ c o / 12289 * fftZ k.f o))) ≤
      rootUp (keyD C.x C.xn k) := by
  rw [rootUp_eqG, keyD_eqG]
  rw [keyD_eqG] at hok
  exact root_energyG C hw hr htw σ1024 σ1024_eq (by norm_num [σ1024q]) (by norm_num)
    sqrt_two_pow_ten_ge sqrt_two_pow_ten_le (by norm_num) hq ho k c hc hok hn

end FalconPrecision.Exec

namespace FalconPrecision.Q64

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L} {Nc : ℕ}
  {sqLo sqHi : ℚ} {Θ : Params64} {C : Choices} {δq : ℕ → ℚ}

/-- The conjuncts of `check64G L S.σq SP Nc sqLo sqHi Θ` at a key whose check implies it. -/
theorem check64_accG (k : Key64G L S SP C.x C.xn δq check64)
    (hc : ∀ P n k, check64 P n k = true → check64G L S.σq SP Nc sqLo sqHi Θ P n k = true) :
    Θ.Dq < 1 / 2 ∧ 0 ≤ Θ.s ∧ Θ.s < 1 / 2 ∧ 0 < Θ.rbar ∧
      (keyDG L S.σq C.x C.xn k.raw).leaf.1 = true ∧ (keyDG L S.σq C.x C.xn k.raw).leaf.2 ≤ Θ.Dq ∧
      (keyDG L S.σq C.x C.xn k.raw).nodes.all NodeD.ok = true ∧
      (keyDG L S.σq C.x C.xn k.raw).root.ok = true ∧
      SP.σmax ^ 2 * rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) < Θ.rbar ^ 2 ∧
      (1 + Θ.s) ^ 2 * rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) ≤ Θ.Bq := by
  have h := hc _ _ _ k.2
  simp only [check64G, acceptBG, k0B, kdB, kmuB, krBG, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hD, hs0⟩, hs1⟩, hr⟩, hl1, hl2⟩, ⟨hall, -⟩, -⟩, ⟨hroot, hσ⟩, hB⟩ := h
  exact ⟨hD, hs0, hs1, hr, hl1, hl2, hall, hroot, hσ, hB⟩

theorem t0E_eqG (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) :
    t0E k.1.1.toGood.1.toKey c = fun o => -(fftZ c o / 12289 * fftZ k.raw.F o) := by
  funext o
  simp only [t0E, fftE_cdqP]
  rfl

theorem t1E_eqG (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) :
    t1E k.1.1.toGood.1.toKey c = fun o => fftZ c o / 12289 * fftZ k.raw.f o := by
  funext o
  simp only [t1E, fftE_cdqP]
  rfl

/-- The root node of a key's run at size `2^(L+1)`, hash `c` and answers `(z0, z1)`. -/
noncomputable def rootNdG (k : Key64G L S SP C.x C.xn δq check64) (c z0 z1 : ZPoly (L + 1)) :
    Nd (64 + C.xn) (L + 1) :=
  ⟨storeB C.x C.xn k.raw S.σq, expandGB C.x (64 + C.xn) k.raw, k.raw.g00, k.raw.g10, k.raw.g11,
    (targetX C k.raw.f k.raw.F c).1, (targetX C k.raw.f k.raw.F c).2,
    t0E k.1.1.toGood.1.toKey c, t1E k.1.1.toGood.1.toKey c, z0, z1, σsG C δq k⟩

/-- The exact run on a key's stored tree at the exact target, at the answers `(z0, z1)`
(size `2^(L+1)`). -/
noncomputable def RSkG (k : Key64G L S SP C.x C.xn δq check64) (c z0 z1 : ZPoly (L + 1)) :
    RunT ℂ (L + 1) :=
  opsE.run ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC) (t0E k.1.1.toGood.1.toKey c)
    (t1E k.1.1.toGood.1.toKey c) z0 z1

/-- The executable run on a key's stored tree at `targetX`, at the answers `(z0, z1)`
(size `2^(L+1)`). -/
def RXkG (C : Choices) (k : Key64G L S SP C.x C.xn δq check64) (c z0 z1 : ZPoly (L + 1)) :
    RunT (Cx 64) (L + 1) :=
  (opsX C).run (storeC C.x C.xn k.raw S.σq).toG (targetX C k.raw.f k.raw.F c).1
    (targetX C k.raw.f k.raw.F c).2 z0 z1

/-- **The offset energy of a key** at size `2^(L+1)`: for a key whose check implies
`check64G L S.σq SP Nc sqLo sqHi Θ` (`0 < S.σq`, `0 < sqLo ≤ √(2^(L+1)) ≤ sqHi`, `2^(L+2) ≤ Nc`,
`0 < SP.σmin ≤ S.σlo`) with leaf ratios within `Dq`, every hash `|cᵢ| < q` and every tape whose
answers are within `y + r̄` of the leaf centres of the exact run on the stored tree, the
executable leaf inputs minus those centres have energy `≤ R↑` against the stored leaves. -/
theorem R_leG (hS : ScopeG L C) (k : Key64G L S SP C.x C.xn δq check64)
    (hc : ∀ P n k, check64 P n k = true → check64G L S.σq SP Nc sqLo sqHi Θ P n k = true)
    (hσq : 0 < S.σq) (hlo0 : 0 < sqLo) (hlo : (sqLo : ℝ) ≤ √((2 : ℝ) ^ (L + 1)))
    (hhi : √((2 : ℝ) ^ (L + 1)) ≤ sqHi) (hNc : 2 ^ (L + 2) ≤ Nc) (hmin0 : 0 < SP.σmin)
    (hmin : SP.σmin ≤ S.σlo) (hD2 : ∀ i < 2 ^ (L + 2), |σsG C δq k i / σtG C δq k i - 1| ≤ Θ.Dq)
    (c : ZPoly (L + 1)) (hcc : ∀ i, |c i| < 12289) (z0 z1 : ZPoly (L + 1))
    (hY : ∀ j < 2 ^ (L + 1 + 1), ‖((tapeOf (L + 1) z0 z1).getD j 0 : ℂ) -
      (RSkG k c z0 z1).leafIns.getD j 0‖ ≤ ((83 / 2 + Θ.rbar : ℚ) : ℝ)) :
    wnormSq (2 ^ (L + 1 + 1)) (σsG C δq k) (fun j =>
      ((RXkG C k c z0 z1).leafIns.getD j default).toC - (RSkG k c z0 z1).leafIns.getD j 0) ≤
      rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) := by
  obtain ⟨hDq, hs0, hs1, -, -, -, hall, hroot, -, -⟩ := check64_accG k hc
  obtain ⟨hok, hD, hs, hSs, -⟩ := check64_muOkG k hc
  have hw := hS.adm.word
  have hr := hS.adm.near
  have htw := hS.adm.tw
  have hn := (check_ok C.x C.xn k.1.1.2).ntru
  have hg := root_premises k.raw hn
  have hσ : (0 : ℝ) < S.σ := by rw [S.hσ]; exact_mod_cast hσq
  obtain ⟨hwt, hmu⟩ := mu_key_leG k _ hσ hok hg hD2 hD hs hSs
  have hs1' : (Θ.s : ℝ) < 1 := by exact_mod_cast hs1.trans (by norm_num : (1 / 2 : ℚ) < 1)
  set r := rootNdG k c z0 z1 with hrdef
  have hS' : r.S = (storeC C.x C.xn k.raw S.σq).toG.map Cx.toC := by
    simp only [r, rootNdG, Nd.S, storeB_centreP]
  have hmuR : √((r.U S.σ).toG.muK r.S r.w) ≤ Θ.s := by
    rw [hS']
    exact (Real.sqrt_le_sqrt hmu).trans ((Real.sqrt_le_sqrt hSs).trans (Real.sqrt_sq hs).le)
  have hinv : r.Inv S.σ Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) SP.σmin := by
    refine ⟨hg, ?_, expandB_holdsG C.x (64 + C.xn) k.raw fun _ => hn, fun i hi => (hwt i hi).1,
      fun i hi => (hwt i hi).2, fun i hi => ?_, hmuR, ?_⟩
    · exact storeB_holdsTP C.x C.xn S.σ S.σq S.hσ S.hσ0 k.raw hn
    · exact le_trans (by exact_mod_cast hmin) (σs_rangeG C δq k i hi).1
    · intro j hj
      simp only [r, rootNdG, Nd.RS, Nd.S, storeB_centreP]
      exact hY j hj
  have tel : ∀ i < 2 ^ (L + 1 + 1), ((RXkG C k c z0 z1).leafIns.getD i default).toC -
      (RSkG k c z0 z1).leafIns.getD i 0 = (r.S.bwd r.dl + locE C r) i := fun i hi => by
    have hRX : r.RX C = RXkG C k c z0 z1 := by
      simp only [r, rootNdG, Nd.RX, storeB_centreP, RXkG]
    have hRS : r.RS = RSkG k c z0 z1 := by
      simp only [r, rootNdG, Nd.RS, Nd.S, storeB_centreP, RSkG]
    have := telescope C hw r i hi
    rw [hRX, hRS] at this
    exact this
  have hwn : wnormSq (2 ^ (L + 1 + 1)) (σsG C δq k) (fun j =>
      ((RXkG C k c z0 z1).leafIns.getD j default).toC - (RSkG k c z0 z1).leafIns.getD j 0) =
      wnormSq (2 ^ (L + 1 + 1)) r.w (r.S.bwd r.dl + locE C r) :=
    Finset.sum_congr rfl fun i hi => by simp only [tel i (Finset.mem_range.1 hi)]; rfl
  rw [hwn]
  have hσt : ∀ i < 2 ^ (L + 1 + 1), 0 < (r.U S.σ).leafσ i :=
    fun i _ => ffldl_leafσ_pos hσ (L + 1) _ _ _ hg i
  have hkap := GTree.kappa_back (r.U S.σ).toG r.S hσt hinv.wlo hD hmuR hs1' r.dl
  have hroot' := root_energyG C hw hr htw S.σ S.hσ hσq hlo0 hlo hhi hNc hS.qinv hS.adm.order
    k.raw c hcc hroot hn
  have hdl : r.dl = (cv (targetX C k.raw.f k.raw.F c).1 - fun o => -(fftZ c o / 12289 *
      fftZ k.raw.F o), cv (targetX C k.raw.f k.raw.F c).2 - fun o => fftZ c o / 12289 *
        fftZ k.raw.f o) := by
    simp only [r, rootNdG, Nd.dl, t0E_eqG, t1E_eqG]
  rw [← hdl] at hroot'
  obtain ⟨o1, o2, o3⟩ := root_opsG C hw hr htw S.σq hhi hS.qinv hS.adm.order k.raw c hcc hroot
  rw [← hdl] at o1
  have hfor := forest_leG C Θ hw hr (K := L) htw (σ := S.σ) (σq := S.σq) (SP := SP) hσ hσq
    (by rw [S.hσ, Rat.cast_pow]) hmin0 hD hs1' (L + 1) 0 1 (fun _ => r)
    (keyDG L S.σq C.x C.xn k.raw).nodes (e0G L (keyDG L S.σq C.x C.xn k.raw))
    (t10G L (keyDG L S.σq C.x C.xn k.raw)) (delta0G L sqHi (keyDG L S.σq C.x C.xn k.raw))
    (by omega) rfl (muPass_lengthG _ _ _) (fun _ _ => hinv) (domF_rootG C S.σq r) hall
    (by simpa [r, rootNdG, t0E_eqG, t1E_eqG] using o2) (by simpa [r, rootNdG, t1E_eqG] using o3)
    (by simpa [Real.sqrt_sq (pn_nonneg _)] using o1)
  simp only [Finset.sum_range_one] at hfor
  set κ := ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹
  have hκ : 0 ≤ κ := inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have hA : √(wnormSq (2 ^ (L + 1 + 1)) r.w (r.S.bwd r.dl)) ≤
      κ * rootUpG L S.σq Nc sqLo sqHi (keyDG L S.σq C.x C.xn k.raw) := by
    refine (Real.sqrt_le_sqrt hkap).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ]
    exact mul_le_mul_of_nonneg_left hroot' hκ
  have hsplit := sqrt_wnormSq_add_le (2 ^ (L + 1 + 1)) r.w (r.S.bwd r.dl) (locE C r)
  have hsum : √(wnormSq (2 ^ (L + 1 + 1)) r.w (r.S.bwd r.dl + locE C r)) ≤
      κ * (rootUpG L S.σq Nc sqLo sqHi (keyDG L S.σq C.x C.xn k.raw) +
        ((lvTermsG L S.σq SP Θ 0 (keyDG L S.σq C.x C.xn k.raw).nodes
          (e0G L (keyDG L S.σq C.x C.xn k.raw)) (t10G L (keyDG L S.σq C.x C.xn k.raw))
          (delta0G L sqHi (keyDG L S.σq C.x C.xn k.raw))).sum : ℝ)) := by
    rw [mul_add]; linarith
  rw [← Real.sq_sqrt (wnormSq_nonneg _ _ _)]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2).trans (le_upR (le_of_eq ?_))
  simp only [κ]
  push_cast
  ring

/-- The leaf centre of a history is leaf input `|h|` of the exact run at every tape extending it
(size `2^(L+1)`). -/
theorem ctil_eqG (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) (h : List ℤ)
    (z0 z1 : ZPoly (L + 1)) {j : ℕ} (hj : j < 2 ^ (L + 2))
    (hz : (tapeOf (L + 1) z0 z1).take j = h.take j) :
    ctilG C δq k c (h.take j) = ((RSkG k c z0 z1).leafIns.getD j 0).re := by
  have hj' : j < 2 ^ (L + 1 + 1) := hj
  have hlj : (h.take j).length = j := by
    rw [← hz, List.length_take, tapeOf_length]; omega
  have e1 := tapeOf_padTape (L + 1) (h := h.take j) (by rw [hlj]; omega)
  rw [hlj] at e1
  unfold ctilG
  rw [hlj]
  exact congrArg Complex.re (opsE.leafIns_causal _ _ _ _ _ _ _ j 0 (e1.trans hz.symm))

/-- **`rAtG` along a tape**: the rounding remainder of call `j` of a history is the real part of
the executable leaf input minus the exact one at every tape extending the history's first `j`
answers (size `2^(L+1)`). -/
theorem rAt_eqG (hR : C.rchk = none) (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1))
    (hc : ∀ i, |c i| < 12289) (h : List ℤ) (z0 z1 : ZPoly (L + 1)) {j : ℕ} (hj : j < 2 ^ (L + 2))
    (hz : (tapeOf (L + 1) z0 z1).take j = h.take j) :
    rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j =
      ((((RXkG C k c z0 z1).leafIns.getD j default).toC -
        (RSkG k c z0 z1).leafIns.getD j 0)).re := by
  obtain ⟨q, hq, -, -, -, htb⟩ := next_embedEG hR δq k c hc z0 z1 hj
  rw [hz] at hq
  have hct := ctil_eqG k c h z0 z1 hj hz
  simp only [rAtG, tbarAtG, hq, Option.map_some, Option.getD_some, linEG, hct, htb,
    Complex.sub_re, RXkG, RSkG, Cx.toC_re]

/-- The stored exact run's leaf inputs are real (size `2^(L+1)`). -/
theorem RSk_imG (k : Key64G L S SP C.x C.xn δq check64) (c z0 z1 : ZPoly (L + 1)) (j : ℕ) :
    ((RSkG k c z0 z1).leafIns.getD j 0).im = 0 := by
  have hT : (storeC C.x C.xn k.raw S.σq).realB = true :=
    storeB_centreP C.x C.xn k.raw S.σq ▸ (check_ok C.x C.xn k.1.1.2).real
  exact CTree.leafIns_real _ hT _ _ (isReal_t0EP k.1.1.toGood.1.toKey c)
    (isReal_t1EP k.1.1.toGood.1.toKey c) z0 z1 j

/-- The greedy completion of a history (size `2^(L+1)`): each further answer the rounded leaf
centre. -/
noncomputable def greedyG (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) :
    ℕ → List ℤ → List ℤ
  | 0, l => l
  | n + 1, l => greedyG k c n (l ++ [round (ctilG C δq k c l)])

theorem greedy_specG (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) :
    ∀ (n : ℕ) (l : List ℤ),
    (greedyG k c n l).length = l.length + n ∧ (greedyG k c n l).take l.length = l ∧
      ∀ j, l.length ≤ j → j < l.length + n →
        |((greedyG k c n l).getD j 0 : ℝ) - ctilG C δq k c ((greedyG k c n l).take j)| ≤ 1 / 2
  | 0, l => ⟨rfl, List.take_length, fun j h1 h2 => by omega⟩
  | n + 1, l => by
    obtain ⟨g1, g2, g3⟩ := greedy_specG k c n (l ++ [round (ctilG C δq k c l)])
    simp only [List.length_append, List.length_singleton] at g1 g2 g3
    refine ⟨by simp only [greedyG]; omega, ?_, fun j h1 h2 => ?_⟩
    · simp only [greedyG]
      have := congrArg (List.take l.length) g2
      rwa [List.take_take, min_eq_left (by omega), List.take_left' rfl] at this
    · simp only [greedyG]
      rcases (by omega : j = l.length ∨ l.length + 1 ≤ j) with rfl | hj
      · have e1 := congrArg (List.take l.length) g2
        rw [List.take_take, min_eq_left (by omega), List.take_left' rfl] at e1
        have e2 : (greedyG k c n (l ++ [round (ctilG C δq k c l)])).getD l.length 0 =
            round (ctilG C δq k c l) := by
          have := congrArg (fun m : List ℤ => m[l.length]?) g2
          simp only [List.getElem?_take_of_lt (by omega : l.length < l.length + 1)] at this
          rw [List.getD_eq_getElem?_getD, this]
          simp
        rw [e1, e2, abs_sub_comm]
        exact abs_sub_round _
      · exact g3 j hj (by omega)

/-- The stored leaves of a key are at most `SP.σmax` when `1.8205 ≤ SP.σmax`. -/
theorem sigma_leG (k : Key64G L S SP C.x C.xn δq check64) (hmax : 18205 / 10000 ≤ SP.σmax)
    {i : ℕ} (hi : i < 2 ^ (L + 2)) : σsG C δq k i ≤ (SP.σmax : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).2 hmax
  push_cast at h
  exact (σs_rangeG C δq k i hi).2.trans h

/-- Offsets of a full answer list as the offsets of its tape against the stored exact run
(size `2^(L+1)`). -/
theorem hY_ofG (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) (w : List ℤ)
    (hw : w.length = 2 ^ (L + 2)) {Y : ℝ}
    (h : ∀ j < 2 ^ (L + 2), |(w.getD j 0 : ℝ) - ctilG C δq k c (w.take j)| ≤ Y) :
    ∀ j < 2 ^ (L + 1 + 1), ‖((tapeOf (L + 1) (untape (L + 1) w).1 (untape (L + 1) w).2).getD j 0 :
      ℂ) - (RSkG k c (untape (L + 1) w).1 (untape (L + 1) w).2).leafIns.getD j 0‖ ≤ Y := by
  intro j hj
  have ht := tapeOf_untape (L + 1) w hw
  have hct := ctil_eqG k c w (untape (L + 1) w).1 (untape (L + 1) w).2 hj (by rw [ht])
  have hre : (RSkG k c (untape (L + 1) w).1 (untape (L + 1) w).2).leafIns.getD j 0 =
      ((ctilG C δq k c (w.take j) : ℝ) : ℂ) :=
    Complex.ext (by rw [hct, Complex.ofReal_re]) (by rw [RSk_imG, Complex.ofReal_im])
  rw [ht, hre, show ((w.getD j 0 : ℤ) : ℂ) = (((w.getD j 0 : ℤ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h j hj

/-- **The rounding remainders are small** at size `2^(L+1)` (hypotheses of `R_leG`,
`1.8205 ≤ SP.σmax`): along a full history in the box, every `|rᵢ| < r̄`. -/
theorem r_smallG (hS : ScopeG L C) (k : Key64G L S SP C.x C.xn δq check64)
    (hc : ∀ P n k, check64 P n k = true → check64G L S.σq SP Nc sqLo sqHi Θ P n k = true)
    (hσq : 0 < S.σq) (hlo0 : 0 < sqLo) (hlo : (sqLo : ℝ) ≤ √((2 : ℝ) ^ (L + 1)))
    (hhi : √((2 : ℝ) ^ (L + 1)) ≤ sqHi) (hNc : 2 ^ (L + 2) ≤ Nc) (hmin0 : 0 < SP.σmin)
    (hmin : SP.σmin ≤ S.σlo) (hmax : 18205 / 10000 ≤ SP.σmax)
    (hD2 : ∀ i < 2 ^ (L + 2), |σsG C δq k i / σtG C δq k i - 1| ≤ Θ.Dq) (c : ZPoly (L + 1))
    (hcc : ∀ i, |c i| < 12289) (h : List ℤ) (hlen : h.length = 2 ^ (L + 2))
    (hbox : InBoxG (embedEG L S SP check64) C δq k c boxY h) :
    ∀ i < 2 ^ (L + 2),
      |rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h i| < Θ.rbar := by
  obtain ⟨-, -, -, hrb, -, -, -, -, hσR, -⟩ := check64_accG k hc
  have hσlo0 : (0 : ℝ) < S.σlo := lt_of_lt_of_le (by norm_num) (S.hlo.trans S.hσl)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  obtain ⟨g1, g2, g3⟩ := greedy_specG k c (2 ^ (L + 2) - i) (h.take i)
  set w := greedyG k c (2 ^ (L + 2) - i) (h.take i)
  have hti : (h.take i).length = i := by rw [List.length_take, hlen]; omega
  have hwl : w.length = 2 ^ (L + 2) := by rw [g1, hti]; omega
  have hwi : w.take i = h.take i := by have := g2; rwa [hti] at this
  have hrb' : (0 : ℝ) < Θ.rbar := by exact_mod_cast hrb
  have hoff : ∀ j < 2 ^ (L + 2), |(w.getD j 0 : ℝ) - ctilG C δq k c (w.take j)| ≤
      ((83 / 2 + Θ.rbar : ℚ) : ℝ) := by
    intro j hj
    push_cast
    by_cases hji : j < i
    · have e1 : w.take j = h.take j := by
        have := congrArg (List.take j) hwi
        rwa [List.take_take, List.take_take, min_eq_left hji.le] at this
      have e2 : w.getD j 0 = h.getD j 0 := by
        have := congrArg (fun m : List ℤ => m[j]?) hwi
        simp only [List.getElem?_take_of_lt hji] at this
        simp only [List.getD_eq_getElem?_getD, this]
      have hb := hbox j (by rw [hlen]; exact hj)
      have hr := ih j hji (by omega)
      have hd : rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j =
          tbarAtG (embedEG L S SP check64) C δq k c h j - ctilG C δq k c (h.take j) := by
        simp only [rAtG, linEG]
      rw [e1, e2]
      rw [hd] at hr
      simp only [boxY] at hb
      have := abs_add_le ((h.getD j 0 : ℝ) - tbarAtG (embedEG L S SP check64) C δq k c h j)
        (tbarAtG (embedEG L S SP check64) C δq k c h j - ctilG C δq k c (h.take j))
      rw [sub_add_sub_cancel] at this
      linarith
    · have := g3 j (by omega) (by omega)
      linarith
  have hY := hY_ofG k c w hwl hoff
  have ht := tapeOf_untape (L + 1) w hwl
  have hR := R_leG hS k hc hσq hlo0 hlo hhi hNc hmin0 hmin hD2 c hcc (untape (L + 1) w).1
    (untape (L + 1) w).2 hY
  have hri := rAt_eqG hS.rchk k c hcc h (untape (L + 1) w).1 (untape (L + 1) w).2 hi
    (by rw [ht, hwi])
  have hi' : i < 2 ^ (L + 1 + 1) := hi
  have hpos : 0 < σsG C δq k i := lt_of_lt_of_le hσlo0 (σs_rangeG C δq k i hi).1
  have hterm := Finset.single_le_sum (s := Finset.range (2 ^ (L + 1 + 1)))
    (f := fun j => ‖(((RXkG C k c (untape (L + 1) w).1 (untape (L + 1) w).2).leafIns.getD j
      default).toC - (RSkG k c (untape (L + 1) w).1 (untape (L + 1) w).2).leafIns.getD j 0)‖ ^ 2 /
        σsG C δq k j ^ 2)
    (fun j _ => by positivity) (Finset.mem_range.2 hi')
  have hwn := hterm.trans hR
  rw [div_le_iff₀ (by positivity)] at hwn
  have hre := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
    ((((RXkG C k c (untape (L + 1) w).1 (untape (L + 1) w).2).leafIns.getD i default).toC -
      (RSkG k c (untape (L + 1) w).1 (untape (L + 1) w).2).leafIns.getD i 0))) 2
  rw [sq_abs, ← hri] at hre
  have hu0 : (0 : ℝ) ≤ rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) :=
    (wnormSq_nonneg _ _ _).trans hR
  have hσm := sigma_leG k hmax hi
  have hσR' : (SP.σmax : ℝ) ^ 2 * rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) <
      (Θ.rbar : ℝ) ^ 2 := by
    exact_mod_cast hσR
  have hmono : rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) * σsG C δq k i ^ 2 ≤
      (SP.σmax : ℝ) ^ 2 * rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hσm 2) hu0
  exact abs_lt_of_sq_lt_sq (by linarith) hrb'.le

/-- **`HCheckG`'s B conjunct for `check64G`** at size `2^(L+1)` (hypotheses of `r_smallG`) from
`HCheckG`'s ratio conjunct at `Dq`: for every hash `|cᵢ| < q` and every full history in the
`41.5` box, `Σᵢ (r(I + K))ᵢ²/σ̃ᵢ² ≤ (1 + s)²R↑ ≤ Bq` (the `RunHistG` premise is not used: the
bound holds for every list of length `2^(L+2)` in the box). -/
theorem hcheck_B_check64G (hS : ScopeG L C) (k : Key64G L S SP C.x C.xn δq check64)
    (hc : ∀ P n k, check64 P n k = true → check64G L S.σq SP Nc sqLo sqHi Θ P n k = true)
    (hσq : 0 < S.σq) (hlo0 : 0 < sqLo) (hlo : (sqLo : ℝ) ≤ √((2 : ℝ) ^ (L + 1)))
    (hhi : √((2 : ℝ) ^ (L + 1)) ≤ sqHi) (hNc : 2 ^ (L + 2) ≤ Nc) (hmin0 : 0 < SP.σmin)
    (hmin : SP.σmin ≤ S.σlo) (hmax : 18205 / 10000 ≤ SP.σmax)
    (hD2 : ∀ i < 2 ^ (L + 2), |σsG C δq k i / σtG C δq k i - 1| ≤ Θ.Dq) :
    ∀ (c : ZPoly (L + 1)), (∀ i, |c i| < 12289) → ∀ (h : List ℤ), h.length = 2 ^ (L + 2) →
      RunHistG (embedEG L S SP check64) C δq k c h →
        InBoxG (embedEG L S SP check64) C δq k c boxY h →
      (∑ i ∈ Finset.range (2 ^ (L + 2)),
        (rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h i +
          ∑ j ∈ Finset.range i, (linEG L S SP check64).Kmat C δq k i j *
            rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j) ^ 2 /
            (linEG L S SP check64).σs C δq k i ^ 2) ≤ Θ.Bq := by
  intro c hcc h hlen _ hbox
  obtain ⟨-, -, -, hrb, -, -, -, -, -, hBq⟩ := check64_accG k hc
  obtain ⟨hok, hD, hs, hSs, -⟩ := check64_muOkG k hc
  have hn := (check_ok C.x C.xn k.1.1.2).ntru
  have hσ : (0 : ℝ) < S.σ := by rw [S.hσ]; exact_mod_cast hσq
  have hσlo0 : (0 : ℝ) < S.σlo := lt_of_lt_of_le (by norm_num) (S.hlo.trans S.hσl)
  obtain ⟨-, hmu⟩ := mu_key_leG k _ hσ hok (root_premises k.raw hn) hD2 hD hs hSs
  have hrs := r_smallG hS k hc hσq hlo0 hlo hhi hNc hmin0 hmin hmax hD2 c hcc h hlen hbox
  have hrb' : (0 : ℝ) < Θ.rbar := by exact_mod_cast hrb
  have hoff : ∀ j < 2 ^ (L + 2), |(h.getD j 0 : ℝ) - ctilG C δq k c (h.take j)| ≤
      ((83 / 2 + Θ.rbar : ℚ) : ℝ) := by
    intro j hj
    push_cast
    have hb := hbox j (by rw [hlen]; exact hj)
    have hr := hrs j hj
    have hd : rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j =
        tbarAtG (embedEG L S SP check64) C δq k c h j - ctilG C δq k c (h.take j) := by
      simp only [rAtG, linEG]
    rw [hd] at hr
    simp only [boxY] at hb
    have := abs_add_le ((h.getD j 0 : ℝ) - tbarAtG (embedEG L S SP check64) C δq k c h j)
      (tbarAtG (embedEG L S SP check64) C δq k c h j - ctilG C δq k c (h.take j))
    rw [sub_add_sub_cancel] at this
    linarith
  have ht := tapeOf_untape (L + 1) h hlen
  have hR := R_leG hS k hc hσq hlo0 hlo hhi hNc hmin0 hmin hD2 c hcc (untape (L + 1) h).1
    (untape (L + 1) h).2 (hY_ofG k c h hlen hoff)
  set rv : ℕ → ℂ := fun j =>
    (rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j : ℂ)
  have hrv : wnormSq (2 ^ (L + 1 + 1)) (σsG C δq k) rv ≤
      rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) hR
    have hj' : j < 2 ^ (L + 2) := Finset.mem_range.1 hj
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    simp only [rv, Complex.norm_real, Real.norm_eq_abs]
    rw [rAt_eqG hS.rchk k c hcc h (untape (L + 1) h).1 (untape (L + 1) h).2 hj' (by rw [ht])]
    exact Complex.abs_re_le_norm _
  set U := (KeyBP.trueTree S.σ k.1.1.toGood.1).toG
  set T := (storeC C.x C.xn k.raw S.σq).toG.map Cx.toC
  have hmuS : √(U.muK T (σsG C δq k)) ≤ Θ.s :=
    (Real.sqrt_le_sqrt hmu).trans ((Real.sqrt_le_sqrt hSs).trans (Real.sqrt_sq hs).le)
  have hw0 : ∀ j < 2 ^ (L + 1 + 1), σsG C δq k j ≠ 0 := fun j hj =>
    (lt_of_lt_of_le hσlo0 (σs_rangeG C δq k j hj).1).ne'
  have hB1 := U.wnormSq_bwd_fwd_le T hw0 hmuS rv
  have hterm : ∀ i ∈ Finset.range (2 ^ (L + 2)),
      (rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h i +
          ∑ j ∈ Finset.range i, (linEG L S SP check64).Kmat C δq k i j *
            rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j) ^ 2 /
            (linEG L S SP check64).σs C δq k i ^ 2 ≤
        ‖U.bwd (T.fwd rv) i‖ ^ 2 / σsG C δq k i ^ 2 := by
    intro i hi
    have hi' : i < 2 ^ (L + 2) := Finset.mem_range.1 hi
    have e : (U.bwd (T.fwd rv) i).re =
        rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h i +
          ∑ j ∈ Finset.range i, (linEG L S SP check64).Kmat C δq k i j *
            rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j := by
      have e1 : U.bwd (T.fwd rv) i = rv i + U.kmap T rv i := by
        simp only [GTree.kmap]; ring
      rw [e1, U.kmap_eq_sum T rv hi', Complex.add_re, Complex.re_sum]
      simp only [rv, Complex.ofReal_re]
      refine congrArg (HAdd.hAdd
        (rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h i))
        (Finset.sum_congr rfl fun j hj => ?_)
      have hj' : j < 2 ^ (L + 2) := (Finset.mem_range.1 hj).trans hi'
      change _ = KmatG C δq k i j * _
      rw [KmatG, ite_eq_left ⟨hi', hj'⟩, Complex.re_ofReal_mul]
      ring
    rw [← e]
    exact div_le_div_of_nonneg_right (by
      have := Complex.abs_re_le_norm (U.bwd (T.fwd rv) i)
      nlinarith [abs_nonneg (U.bwd (T.fwd rv) i).re, sq_abs (U.bwd (T.fwd rv) i).re])
      (sq_nonneg _)
  calc _ ≤ wnormSq (2 ^ (L + 1 + 1)) (σsG C δq k) (U.bwd (T.fwd rv)) :=
        (Finset.sum_le_sum hterm).trans_eq rfl
    _ ≤ (1 + Θ.s) ^ 2 * wnormSq (2 ^ (L + 1 + 1)) (σsG C δq k) rv := hB1
    _ ≤ (1 + Θ.s) ^ 2 * rUpG L S.σq SP Nc sqLo sqHi Θ (keyDG L S.σq C.x C.xn k.raw) :=
        mul_le_mul_of_nonneg_left hrv (sq_nonneg _)
    _ ≤ Θ.Bq := by exact_mod_cast hBq

end Size

variable {Θ : Params64} {C : Choices} {δq : ℕ → ℚ}

/-- The conjuncts of `check64 Θ` at a key. -/
theorem check64_acc (k : Key64 C.x C.xn δq (check64 Θ)) :
    Θ.Dq < 1 / 2 ∧ 0 ≤ Θ.s ∧ Θ.s < 1 / 2 ∧ 0 < Θ.rbar ∧ (keyD C.x C.xn k.raw).leaf.1 = true ∧
      (keyD C.x C.xn k.raw).leaf.2 ≤ Θ.Dq ∧ (keyD C.x C.xn k.raw).nodes.all NodeD.ok = true ∧
      (keyD C.x C.xn k.raw).root.ok = true ∧
      σmaxQ ^ 2 * rUp Θ (keyD C.x C.xn k.raw) < Θ.rbar ^ 2 ∧
      (1 + Θ.s) ^ 2 * rUp Θ (keyD C.x C.xn k.raw) ≤ Θ.Bq := by
  rw [rUp_eqG, keyD_eqG]
  exact check64_accG (S := params1024) (SP := falcon1024S) k (check64_toG Θ)

theorem t0E_eq (k : Key64 C.x C.xn δq (check64 Θ)) (c : ZPoly 10) :
    t0E k.1.1.toGood.1.toKey c = fun o => -(fftZ c o / 12289 * fftZ k.raw.F o) :=
  t0E_eqG (S := params1024) (SP := falcon1024S) k c

theorem t1E_eq (k : Key64 C.x C.xn δq (check64 Θ)) (c : ZPoly 10) :
    t1E k.1.1.toGood.1.toKey c = fun o => fftZ c o / 12289 * fftZ k.raw.f o :=
  t1E_eqG (S := params1024) (SP := falcon1024S) k c

/-- The root node of a key's run at hash `c` and answers `(z0, z1)`. -/
noncomputable def rootNd (k : Key64 C.x C.xn δq (check64 Θ)) (c z0 z1 : ZPoly 10) :
    Nd (64 + C.xn) 10 :=
  rootNdG (S := params1024) (SP := falcon1024S) k c z0 z1

/-- **The offset energy of a key**: for a key passing `check64 Θ` with leaf ratios within
`Dq`, every hash `|cᵢ| < q` and every tape whose answers are within `y + r̄` of the leaf centres
of the exact run on the stored tree, the executable leaf inputs minus those centres have energy
`≤ R↑` against the stored leaves. -/
theorem R_le (hS : Scope1024 C) (k : Key64 C.x C.xn δq (check64 Θ))
    (hD2 : ∀ i < 2048, |σs C δq k i / σt C δq k i - 1| ≤ Θ.Dq) (c : ZPoly 10)
    (hc : ∀ i, |c i| < 12289) (z0 z1 : ZPoly 10)
    (hY : ∀ j < 2 ^ (10 + 1), ‖((tapeOf 10 z0 z1).getD j 0 : ℂ) -
      (opsE.run ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC) (t0E k.1.1.toGood.1.toKey c)
        (t1E k.1.1.toGood.1.toKey c) z0 z1).leafIns.getD j 0‖ ≤ ((83 / 2 + Θ.rbar : ℚ) : ℝ)) :
    wnormSq (2 ^ (10 + 1)) (σs C δq k) (fun j =>
      (((opsX C).run (storeC C.x C.xn k.raw σ1024q).toG (targetX C k.raw.f k.raw.F c).1
        (targetX C k.raw.f k.raw.F c).2 z0 z1).leafIns.getD j default).toC -
      (opsE.run ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC) (t0E k.1.1.toGood.1.toKey c)
        (t1E k.1.1.toGood.1.toKey c) z0 z1).leafIns.getD j 0) ≤ rUp Θ (keyD C.x C.xn k.raw) := by
  rw [rUp_eqG, keyD_eqG]
  exact R_leG (S := params1024) (SP := falcon1024S) ((scope1024_eq C).mp hS) k (Nc := 2048)
    (sqLo := 32) (sqHi := 32) (check64_toG Θ) (show (0 : ℚ) < σ1024q by norm_num [σ1024q])
    (by norm_num) sqrt_two_pow_ten_ge sqrt_two_pow_ten_le (by norm_num)
    (by norm_num [falcon1024S, sampS]) (by norm_num [falcon1024S, sampS, params1024])
    hD2 c hc z0 z1 hY

/-- The exact run on a key's stored tree at the exact target, at the answers `(z0, z1)`. -/
noncomputable def RSk (k : Key64 C.x C.xn δq (check64 Θ)) (c z0 z1 : ZPoly 10) : RunT ℂ 10 :=
  RSkG (S := params1024) (SP := falcon1024S) k c z0 z1

/-- The executable run on a key's stored tree at `targetX`, at the answers `(z0, z1)`. -/
def RXk (C : Choices) (k : Key64 C.x C.xn δq (check64 Θ)) (c z0 z1 : ZPoly 10) :
    RunT (Cx 64) 10 :=
  (opsX C).run (storeC C.x C.xn k.raw σ1024q).toG (targetX C k.raw.f k.raw.F c).1
    (targetX C k.raw.f k.raw.F c).2 z0 z1

/-- The leaf centre of a history is leaf input `|h|` of the exact run at every tape extending it. -/
theorem ctil_eq (k : Key64 C.x C.xn δq (check64 Θ)) (c : ZPoly 10) (h : List ℤ)
    (z0 z1 : ZPoly 10) {j : ℕ} (hj : j < 2048) (hz : (tapeOf 10 z0 z1).take j = h.take j) :
    ctil C δq k c (h.take j) = ((RSk k c z0 z1).leafIns.getD j 0).re :=
  ctil_eqG (S := params1024) (SP := falcon1024S) k c h z0 z1 hj hz

/-- **`rAt` along a tape**: the rounding remainder of call `j` of a history is the real part of
the executable leaf input minus the exact one at every tape extending the history's first `j`
answers. -/
theorem rAt_eq (hR : C.rchk = none) (k : Key64 C.x C.xn δq (check64 Θ)) (c : ZPoly 10)
    (hc : ∀ i, |c i| < 12289) (h : List ℤ) (z0 z1 : ZPoly 10) {j : ℕ} (hj : j < 2048)
    (hz : (tapeOf 10 z0 z1).take j = h.take j) :
    rAt (embedE (check64 Θ)) (linE (check64 Θ)) C δq k c h j =
      ((((RXk C k c z0 z1).leafIns.getD j default).toC - (RSk k c z0 z1).leafIns.getD j 0)).re := by
  rw [rAt_toG, embedE_toG, linE_toG]
  exact rAt_eqG (S := params1024) (SP := falcon1024S) hR k c hc h z0 z1 hj hz

/-- The stored exact run's leaf inputs are real. -/
theorem RSk_im (k : Key64 C.x C.xn δq (check64 Θ)) (c z0 z1 : ZPoly 10) (j : ℕ) :
    ((RSk k c z0 z1).leafIns.getD j 0).im = 0 :=
  RSk_imG (S := params1024) (SP := falcon1024S) k c z0 z1 j

/-- The greedy completion of a history: each further answer the rounded leaf centre. -/
noncomputable def greedy (k : Key64 C.x C.xn δq (check64 Θ)) (c : ZPoly 10) :
    ℕ → List ℤ → List ℤ :=
  greedyG (S := params1024) (SP := falcon1024S) k c

theorem greedy_spec (k : Key64 C.x C.xn δq (check64 Θ)) (c : ZPoly 10) : ∀ (n : ℕ) (l : List ℤ),
    (greedy k c n l).length = l.length + n ∧ (greedy k c n l).take l.length = l ∧
      ∀ j, l.length ≤ j → j < l.length + n →
        |((greedy k c n l).getD j 0 : ℝ) - ctil C δq k c ((greedy k c n l).take j)| ≤ 1 / 2 :=
  greedy_specG (S := params1024) (SP := falcon1024S) k c

theorem sigma_le (k : Key64 C.x C.xn δq (check64 Θ)) {i : ℕ} (hi : i < 2048) :
    σs C δq k i ≤ (σmaxQ : ℝ) :=
  sigma_leG (S := params1024) (SP := falcon1024S) k
    (by norm_num [falcon1024S, sampS, falcon512S]) hi

/-- Offsets of a full answer list as the offsets of its tape against the stored exact run. -/
theorem hY_of (k : Key64 C.x C.xn δq (check64 Θ)) (c : ZPoly 10) (w : List ℤ)
    (hw : w.length = 2048) {Y : ℝ}
    (h : ∀ j < 2048, |(w.getD j 0 : ℝ) - ctil C δq k c (w.take j)| ≤ Y) :
    ∀ j < 2 ^ (10 + 1), ‖((tapeOf 10 (untape 10 w).1 (untape 10 w).2).getD j 0 : ℂ) -
      (RSk k c (untape 10 w).1 (untape 10 w).2).leafIns.getD j 0‖ ≤ Y :=
  hY_ofG (S := params1024) (SP := falcon1024S) k c w hw h

/-- **The rounding remainders are small**: along a full history in the box, every
`|rᵢ| < r̄` (by the greedy completion of each prefix and the check's `σmax²R↑ < r̄²`). -/
theorem r_small (hS : Scope1024 C) (k : Key64 C.x C.xn δq (check64 Θ))
    (hD2 : ∀ i < 2048, |σs C δq k i / σt C δq k i - 1| ≤ Θ.Dq) (c : ZPoly 10)
    (hc : ∀ i, |c i| < 12289) (h : List ℤ) (hlen : h.length = 2048)
    (hbox : InBox (embedE (check64 Θ)) C δq k c boxY h) :
    ∀ i < 2048, |rAt (embedE (check64 Θ)) (linE (check64 Θ)) C δq k c h i| < Θ.rbar := by
  rw [inBox_eq, embedE_toG] at hbox
  intro i hi
  rw [rAt_toG, embedE_toG, linE_toG]
  exact r_smallG (S := params1024) (SP := falcon1024S) ((scope1024_eq C).mp hS) k (Nc := 2048)
    (sqLo := 32) (sqHi := 32) (check64_toG Θ) (show (0 : ℚ) < σ1024q by norm_num [σ1024q])
    (by norm_num) sqrt_two_pow_ten_ge sqrt_two_pow_ten_le (by norm_num)
    (by norm_num [falcon1024S, sampS]) (by norm_num [falcon1024S, sampS, params1024])
    (by norm_num [falcon1024S, sampS, falcon512S]) hD2 c hc h hlen hbox i hi

/-- **`HCheck`'s B conjunct for `check64 Θ`** from `HCheck`'s ratio conjunct at
`Dq`: for every hash `|cᵢ| < q` and every full history in the `41.5` box,
`Σᵢ (r(I + K))ᵢ²/σ̃ᵢ² ≤ (1 + s)²R↑ ≤ Bq`. -/
theorem hcheck_B_check64 (hS : Scope1024 C) (k : Key64 C.x C.xn δq (check64 Θ))
    (hD2 : ∀ i < 2048, |σs C δq k i / σt C δq k i - 1| ≤ Θ.Dq) :
    ∀ (c : ZPoly 10), (∀ i, |c i| < 12289) → ∀ (h : List ℤ), h.length = 2048 →
      RunHist (embedE (check64 Θ)) C δq k c h → InBox (embedE (check64 Θ)) C δq k c boxY h →
      (∑ i ∈ Finset.range 2048, (rAt (embedE (check64 Θ)) (linE (check64 Θ)) C δq k c h i +
          ∑ j ∈ Finset.range i, (linE (check64 Θ)).Kmat C δq k i j *
            rAt (embedE (check64 Θ)) (linE (check64 Θ)) C δq k c h j) ^ 2 /
            (linE (check64 Θ)).σs C δq k i ^ 2) ≤ Θ.Bq := by
  intro c hc h hlen hrun hbox
  rw [runHist_eq, embedE_toG] at hrun
  rw [inBox_eq, embedE_toG] at hbox
  simp only [rAt_toG, embedE_toG, linE_toG]
  exact hcheck_B_check64G (S := params1024) (SP := falcon1024S) ((scope1024_eq C).mp hS) k
    (Nc := 2048) (sqLo := 32) (sqHi := 32) (check64_toG Θ)
    (show (0 : ℚ) < σ1024q by norm_num [σ1024q]) (by norm_num) sqrt_two_pow_ten_ge
    sqrt_two_pow_ten_le (by norm_num) (by norm_num [falcon1024S, sampS])
    (by norm_num [falcon1024S, sampS, params1024])
    (by norm_num [falcon1024S, sampS, falcon512S]) hD2 c hc h hlen hrun hbox

end FalconPrecision.Q64
