/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Lin

/-! # Leaf weights of the backward tree map

`wnormSq N w p = Σ_{i<N} ‖pᵢ‖²/wᵢ²` is the squared norm of a leaf vector against leaf weights.

The covariance identity of exact ffLDL⋆: for a positive real `D` that is the FFT of a real
polynomial, the child tree `V = ffldl σ L a (conj ∘ b) a` built from `(a, b) = splitE D` satisfies
`‖P_V(split η)‖² = Σₓ Dₓ|ηₓ|²/(2^(L+1)σ²)` against its own leaves (`W_child`). Its parts: the
split-Gram identity `splitGram_id`, the per-slot LDL identity `ldl_slot`, and the invariants down
`ffldl` (`ffldl_inv`, `splitE_one_snd_eq_zero`). `W0_root`, `W0_root_gram`: the root form;
`W1_slot`, `W1_sum`: one slot, and all slots against a lower bound of `D`.

Stored against true: `GTree.muK U T w = Σ_{i,j} |(K eⱼ)ᵢ|²wⱼ²/wᵢ²` for `K = P_U ∘ Φ_T − I`;
`‖Ku‖² ≤ µ‖u‖²` (`GTree.wnormSq_kmap_le`), so `P_U ∘ Φ_T` changes the norm by a factor in
`[1 − √µ, 1 + √µ]` (`GTree.wnormSq_bwd_fwd_sub`, `_le`, `_ge`). With leaf ratios within `D`
(`ratio_bounds`): `GTree.kappa_back` (`‖P_T η‖ ≤ ((1−D)(1−s))⁻¹‖P_U η‖`) and `GTree.phi_fwd`
(`‖P_U Φ_T u‖ ≤ (1+D)(1+s)‖u‖`), stated squared, for `√µ ≤ s`. -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed FalconPrecision.Errors.AbortExact
  FalconPrecision.Exec ComplexConjugate

namespace FalconPrecision.Exec

/-! ## Weighted norms of leaf vectors -/

/-- `Σ_{i<N} ‖pᵢ‖²/wᵢ²`: the squared norm of a leaf vector `p` against leaf weights `w`. -/
noncomputable def wnormSq (N : ℕ) (w : ℕ → ℝ) (p : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range N, ‖p i‖ ^ 2 / w i ^ 2

theorem wnormSq_nonneg (N : ℕ) (w : ℕ → ℝ) (p : ℕ → ℂ) : 0 ≤ wnormSq N w p :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem wnormSq_eq_l2 (N : ℕ) (w : ℕ → ℝ) (p : ℕ → ℂ) :
    wnormSq N w p = l2 (fun i : Fin N => p i / (w i : ℂ)) ^ 2 := by
  rw [l2_sq, wnormSq, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]

/-- A change of weights: `0 < w'ᵢ ≤ c·wᵢ` gives `‖p‖²_w ≤ c²‖p‖²_{w'}`. -/
theorem wnormSq_le_mul {N : ℕ} {w w' : ℕ → ℝ} (c : ℝ) (h : ∀ i < N, 0 < w' i ∧ w' i ≤ c * w i)
    (p : ℕ → ℂ) : wnormSq N w p ≤ c ^ 2 * wnormSq N w' p := by
  rw [wnormSq, wnormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h0, h1⟩ := h i (Finset.mem_range.1 hi)
  have hc : c ≠ 0 := left_ne_zero_of_mul (h0.trans_le h1).ne'
  calc ‖p i‖ ^ 2 / w i ^ 2 = c ^ 2 * (‖p i‖ ^ 2 / (c * w i) ^ 2) := by
        rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
    _ ≤ c ^ 2 * (‖p i‖ ^ 2 / w' i ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos h0 2)
          (pow_le_pow_left₀ h0.le h1 2)) (sq_nonneg c)

/-- A ratio within `D` of `1` bounds a weight on both sides. -/
theorem ratio_bounds {σ σ' D : ℝ} (hσ : 0 < σ) (h : |σ' / σ - 1| ≤ D) :
    (1 - D) * σ ≤ σ' ∧ σ' ≤ (1 + D) * σ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨(le_div_iff₀ hσ).1 (by linarith), (div_le_iff₀ hσ).1 (by linarith)⟩

/-- The weighted norm of `P_V(δ)` at a leaf. -/
theorem wnormSq_leaf (s : ℝ) (δ : (Out 0 → ℂ) × (Out 0 → ℂ)) :
    wnormSq (2 ^ (0 + 1)) (LTree.leaf s).leafσ ((LTree.leaf s).toG.bwd δ) =
      (‖δ.1 ()‖ ^ 2 + ‖δ.2 ()‖ ^ 2) / s ^ 2 := by
  simp only [wnormSq, LTree.leafσ, LTree.toG, GTree.bwd, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_one, one_ne_zero, ↓reduceIte, add_div]

/-- The weighted norm of `P_V(δ)` at a node: the `T1` child's at `split δ1` plus the `T0`
child's at `split(δ0 + δ1·ℓ)`. -/
theorem wnormSq_node {L : ℕ} (ℓ : Out (L + 1) → ℂ) (V0 V1 : LTree L)
    (δ : (Out (L + 1) → ℂ) × (Out (L + 1) → ℂ)) :
    wnormSq (2 ^ (L + 1 + 1)) (LTree.node ℓ V0 V1).leafσ ((LTree.node ℓ V0 V1).toG.bwd δ) =
      wnormSq (2 ^ (L + 1)) V1.leafσ (V1.toG.bwd (splitE δ.2)) +
        wnormSq (2 ^ (L + 1)) V0.leafσ (V0.toG.bwd (splitE fun o => δ.1 o + δ.2 o * ℓ o)) := by
  simp only [wnormSq]
  rw [show 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) by ring, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [LTree.leafσ, LTree.toG, GTree.bwd, Finset.mem_range.1 hi, ↓reduceIte]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LTree.leafσ, LTree.toG, GTree.bwd,
      ite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ i)), Nat.add_sub_cancel_left]

/-! ## The covariance identity -/

/-- **Split-Gram identity**: for real `D` with `(a, b) = split D` and `δ = split η`,
`Σₒ [aₒ(|δ0ₒ|² + |δ1ₒ|²) + 2 Re(bₒ δ0ₒ conj δ1ₒ)] = ½ Σₓ Dₓ|ηₓ|²`. -/
theorem splitGram_id {L : ℕ} (D η : Out (L + 1) → ℂ) (hD : ∀ x, (D x).im = 0) :
    ∑ o, (((splitE D).1 o).re * (‖(splitE η).1 o‖ ^ 2 + ‖(splitE η).2 o‖ ^ 2) +
      2 * ((splitE D).2 o * (splitE η).1 o * conj ((splitE η).2 o)).re) =
        (∑ x, (D x).re * ‖η x‖ ^ 2) / 2 := by
  rw [sum_out_succ, Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hz := zeta_mul_conj L o
  have hz0 : zeta L o ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have hzc : conj (zeta L o) = (zeta L o)⁻¹ := eq_inv_of_mul_eq_one_right hz
  have cf : conj (D (o, false)) = D (o, false) := Complex.conj_eq_iff_im.2 (hD _)
  have ct : conj (D (o, true)) = D (o, true) := Complex.conj_eq_iff_im.2 (hD _)
  simp only [splitE]
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.re_eq_add_conj, ← Complex.mul_conj', map_add, map_sub, map_mul, map_div₀,
    Complex.conj_conj, map_ofNat, cf, ct, hzc, map_inv₀, inv_inv]
  field_simp
  ring

/-- **LDL per slot**: with `ℓ = g10/g00` and `d11 = g11 − g10·conj g10/g00` (real `g00 ≠ 0`),
`g00|δ0 + δ1ℓ|² + d11|δ1|² = g00|δ0|² + 2 Re(δ0 conj g10 conj δ1) + g11|δ1|²`. -/
theorem ldl_slot (g00 g10 g11 δ0 δ1 : ℂ) (h0 : g00.im = 0) (h0' : g00 ≠ 0) :
    g00.re * ‖δ0 + δ1 * (g10 / g00)‖ ^ 2 + (g11 - g10 * conj g10 / g00).re * ‖δ1‖ ^ 2 =
      g00.re * ‖δ0‖ ^ 2 + 2 * (δ0 * conj g10 * conj δ1).re + g11.re * ‖δ1‖ ^ 2 := by
  have c0 : conj g00 = g00 := Complex.conj_eq_iff_im.2 h0
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.re_eq_add_conj, ← Complex.mul_conj', map_add, map_sub, map_mul, map_div₀,
    Complex.conj_conj, c0]
  field_simp
  ring

/-- **The invariants down `ffldl`**: for `D` real, positive and the FFT of a real polynomial, so
are `a = (split D).1` and `ffldl`'s child `d11 = a − conj b·conj (conj b)/a` (`b = (split D).2`,
`g10 = conj b`). -/
theorem ffldl_inv {L : ℕ} {D : Out (L + 1) → ℂ} (hr : ∀ x, (D x).im = 0)
    (hp : ∀ x, 0 < (D x).re) (hR : IsReal D) :
    (∀ o, ((splitE D).1 o).im = 0) ∧ (∀ o, 0 < ((splitE D).1 o).re) ∧ IsReal (splitE D).1 ∧
      (∀ o, ((splitE D).1 o - conj ((splitE D).2 o) * conj (conj ((splitE D).2 o)) /
        (splitE D).1 o).im = 0) ∧
      (∀ o, 0 < ((splitE D).1 o - conj ((splitE D).2 o) * conj (conj ((splitE D).2 o)) /
        (splitE D).1 o).re) ∧
      IsReal fun o => (splitE D).1 o - conj ((splitE D).2 o) * conj (conj ((splitE D).2 o)) /
        (splitE D).1 o := by
  have key : ∀ o, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ (splitE D).1 o = (Errors.LDL.am x y : ℂ) ∧
      (splitE D).1 o - conj ((splitE D).2 o) * conj (conj ((splitE D).2 o)) / (splitE D).1 o =
        (Errors.LDL.hm x y : ℂ) := by
    intro o
    obtain ⟨x, hx⟩ : ∃ x : ℝ, D (o, false) = x :=
      ⟨_, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hr _))).symm⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, D (o, true) = y :=
      ⟨_, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hr _))).symm⟩
    have hx0 : 0 < x := by simpa [hx] using hp (o, false)
    have hy0 : 0 < y := by simpa [hy] using hp (o, true)
    have ha : (splitE D).1 o = (Errors.LDL.am x y : ℂ) := by
      change (D (o, false) + D (o, true)) / 2 = _
      rw [hx, hy, Errors.LDL.am]
      push_cast
      ring
    have hb : (splitE D).2 o = conj (zeta L o) * ((x - y : ℝ) : ℂ) / 2 := by
      change conj (zeta L o) / 2 * (D (o, false) - D (o, true)) = _
      rw [hx, hy]
      push_cast
      ring
    refine ⟨x, y, hx0, hy0, ha, ?_⟩
    rw [Complex.conj_conj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hb, ha,
      ← (Errors.LDL.ldl_split x y (zeta L o) hx0 hy0 (norm_zeta L o)).1]
    push_cast
    ring
  have hR1 := isReal_splitE hR
  refine ⟨fun o => ?_, fun o => ?_, hR1.1, fun o => ?_, fun o => ?_, fun o => ?_⟩
  · obtain ⟨x, y, -, -, ha, -⟩ := key o
    rw [ha, Complex.ofReal_im]
  · obtain ⟨x, y, hx, hy, ha, -⟩ := key o
    rw [ha, Complex.ofReal_re, Errors.LDL.am]
    linarith
  · obtain ⟨x, y, -, -, -, hd⟩ := key o
    rw [hd, Complex.ofReal_im]
  · obtain ⟨x, y, hx, hy, -, hd⟩ := key o
    rw [hd, Complex.ofReal_re, Errors.LDL.hm]
    exact div_pos (mul_pos (mul_pos two_pos hx) hy) (add_pos hx hy)
  · simp only [hR1.1 o, hR1.2 o, map_sub, map_mul, map_div₀, Complex.conj_conj]

/-- At level 1, a real `D` that is the FFT of a real polynomial has `(split D).2 = 0`. -/
theorem splitE_one_snd_eq_zero {D : Out 1 → ℂ} (hr : ∀ x, (D x).im = 0) (hR : IsReal D)
    (o : Out 0) : (splitE D).2 o = 0 := by
  have hf : D (o, true) = conj (D (o, false)) := hR (o, false)
  rw [Complex.conj_eq_iff_im.2 (hr (o, false))] at hf
  change conj (zeta 0 o) / 2 * (D (o, false) - D (o, true)) = 0
  rw [hf, sub_self, mul_zero]

/-- **The covariance identity, child form**: for `D` real, positive and the FFT of a real
polynomial, the tree `V = ffldl σ L a (conj ∘ b) a` of `(a, b) = split D` has
`‖P_V(split η)‖² = Σₓ Dₓ|ηₓ|²/(2^(L+1)σ²)` against its leaves. -/
theorem W_child (σ : ℝ) : ∀ (L : ℕ) (D : Out (L + 1) → ℂ), (∀ x, (D x).im = 0) →
    (∀ x, 0 < (D x).re) → IsReal D → ∀ η : Out (L + 1) → ℂ,
      wnormSq (2 ^ (L + 1))
          (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).leafσ
          ((ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).toG.bwd
            (splitE η)) =
        ∑ x, (D x).re * ‖η x‖ ^ 2 / (2 ^ (L + 1) * σ ^ 2)
  | 0, D, hr, hp, hR, η => by
    obtain ⟨-, hap, -, -, -, -⟩ := ffldl_inv hr hp hR
    have h0 : ∀ f : Out 0 → ℝ, ∑ o, f o = f () := fun f => by
      change ∑ o : Unit, f o = f ()
      exact Fintype.sum_unique _
    have h2 := splitGram_id D η hr
    rw [h0, splitE_one_snd_eq_zero hr hR ()] at h2
    simp only [zero_mul, Complex.zero_re, mul_zero, add_zero] at h2
    rw [eq_div_iff two_ne_zero] at h2
    rw [ffldl, wnormSq_leaf, div_pow, Real.sq_sqrt (hap ()).le, div_div_eq_mul_div,
      ← Finset.sum_div, ← h2]
    ring
  | L + 1, D, hr, hp, hR, η => by
    obtain ⟨har, hap, haR, hdr, hdp, hdR⟩ := ffldl_inv hr hp hR
    have hslot : ∀ o, ((splitE D).1 o - conj ((splitE D).2 o) * conj (conj ((splitE D).2 o)) /
          (splitE D).1 o).re * ‖(splitE η).2 o‖ ^ 2 +
        ((splitE D).1 o).re * ‖(splitE η).1 o + (splitE η).2 o *
          (conj ((splitE D).2 o) / (splitE D).1 o)‖ ^ 2 =
        ((splitE D).1 o).re * (‖(splitE η).1 o‖ ^ 2 + ‖(splitE η).2 o‖ ^ 2) +
          2 * ((splitE D).2 o * (splitE η).1 o * conj ((splitE η).2 o)).re := fun o => by
      have h := ldl_slot ((splitE D).1 o) (conj ((splitE D).2 o)) ((splitE D).1 o)
        ((splitE η).1 o) ((splitE η).2 o) (har o) fun h =>
          (hap o).ne' (by rw [h, Complex.zero_re])
      have e : (splitE η).1 o * conj (conj ((splitE D).2 o)) * conj ((splitE η).2 o) =
          (splitE D).2 o * (splitE η).1 o * conj ((splitE η).2 o) := by
        rw [Complex.conj_conj]
        ring
      rw [e] at h
      linear_combination h
    rw [ffldl, wnormSq_node, W_child σ L _ hdr hdp hdR, W_child σ L _ har hap haR]
    simp only [← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib, hslot, splitGram_id D η hr]
    rw [div_div]
    congr 1
    ring

/-- **The covariance identity, root form**: for `U = ffldl σ (L+1) g00 g10 g11` with `g00` and
`d11 = g11 − g10·conj g10/g00` real, positive and FFTs of real polynomials,
`‖P_U(δ)‖² = Σₒ [g00ₒ|δ0ₒ + δ1ₒℓₒ|² + d11ₒ|δ1ₒ|²]/(2^(L+1)σ²)` against its leaves. -/
theorem W0_root (σ : ℝ) {L : ℕ} (g00 g10 g11 : Out (L + 1) → ℂ) (h0r : ∀ o, (g00 o).im = 0)
    (h0p : ∀ o, 0 < (g00 o).re) (h0R : IsReal g00)
    (h1r : ∀ o, (g11 o - g10 o * conj (g10 o) / g00 o).im = 0)
    (h1p : ∀ o, 0 < (g11 o - g10 o * conj (g10 o) / g00 o).re)
    (h1R : IsReal fun o => g11 o - g10 o * conj (g10 o) / g00 o)
    (δ : (Out (L + 1) → ℂ) × (Out (L + 1) → ℂ)) :
    wnormSq (2 ^ (L + 1 + 1)) (ffldl σ (L + 1) g00 g10 g11).leafσ
        ((ffldl σ (L + 1) g00 g10 g11).toG.bwd δ) =
      ∑ o, ((g00 o).re * ‖δ.1 o + δ.2 o * (g10 o / g00 o)‖ ^ 2 +
        (g11 o - g10 o * conj (g10 o) / g00 o).re * ‖δ.2 o‖ ^ 2) / (2 ^ (L + 1) * σ ^ 2) := by
  rw [ffldl, wnormSq_node, W_child σ L _ h1r h1p h1R, W_child σ L _ h0r h0p h0R,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  ring

/-- **The covariance identity, root form with the Gram matrix**:
`‖P_U(δ)‖² = Σₒ [g00ₒ|δ0ₒ|² + 2 Re(δ0ₒ conj g10ₒ conj δ1ₒ) + g11ₒ|δ1ₒ|²]/(2^(L+1)σ²)`. -/
theorem W0_root_gram (σ : ℝ) {L : ℕ} (g00 g10 g11 : Out (L + 1) → ℂ)
    (h0r : ∀ o, (g00 o).im = 0) (h0p : ∀ o, 0 < (g00 o).re) (h0R : IsReal g00)
    (h1r : ∀ o, (g11 o - g10 o * conj (g10 o) / g00 o).im = 0)
    (h1p : ∀ o, 0 < (g11 o - g10 o * conj (g10 o) / g00 o).re)
    (h1R : IsReal fun o => g11 o - g10 o * conj (g10 o) / g00 o)
    (δ : (Out (L + 1) → ℂ) × (Out (L + 1) → ℂ)) :
    wnormSq (2 ^ (L + 1 + 1)) (ffldl σ (L + 1) g00 g10 g11).leafσ
        ((ffldl σ (L + 1) g00 g10 g11).toG.bwd δ) =
      ∑ o, ((g00 o).re * ‖δ.1 o‖ ^ 2 + 2 * (δ.1 o * conj (g10 o) * conj (δ.2 o)).re +
        (g11 o).re * ‖δ.2 o‖ ^ 2) / (2 ^ (L + 1) * σ ^ 2) := by
  rw [W0_root σ g00 g10 g11 h0r h0p h0R h1r h1p h1R δ]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [ldl_slot _ _ _ _ _ (h0r o) fun h => (h0p o).ne' (by rw [h, Complex.zero_re])]

/-- **One slot through a child**: `|ξₖ|² ≤ (2^(L+1)σ²/Dₖ)·‖P_V(split ξ)‖²` (`V` as in
`W_child`, `σ ≠ 0`). -/
theorem W1_slot {σ : ℝ} (hσ : σ ≠ 0) {L : ℕ} {D : Out (L + 1) → ℂ} (hr : ∀ x, (D x).im = 0)
    (hp : ∀ x, 0 < (D x).re) (hR : IsReal D) (ξ : Out (L + 1) → ℂ) (k : Out (L + 1)) :
    ‖ξ k‖ ^ 2 ≤ 2 ^ (L + 1) * σ ^ 2 / (D k).re *
      wnormSq (2 ^ (L + 1))
        (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).leafσ
        ((ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).toG.bwd
          (splitE ξ)) := by
  rw [W_child σ L D hr hp hR ξ]
  have hc : 0 < 2 ^ (L + 1) * σ ^ 2 := by positivity
  have hd : (D k).re ≠ 0 := (hp k).ne'
  calc ‖ξ k‖ ^ 2 = 2 ^ (L + 1) * σ ^ 2 / (D k).re *
        ((D k).re * ‖ξ k‖ ^ 2 / (2 ^ (L + 1) * σ ^ 2)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun x => (D x).re * ‖ξ x‖ ^ 2 / (2 ^ (L + 1) * σ ^ 2))
          (fun x _ => div_nonneg (mul_nonneg (hp x).le (sq_nonneg _)) hc.le)
          (Finset.mem_univ k)) (div_nonneg hc.le (hp k).le)

/-- **All slots through a child**: `Σₓ|ξₓ|² ≤ (2^(L+1)σ²/Dlo)·‖P_V(split ξ)‖²` for a lower bound
`Dlo > 0` of `D` (`V` as in `W_child`, `σ ≠ 0`). -/
theorem W1_sum {σ : ℝ} (hσ : σ ≠ 0) {L : ℕ} {D : Out (L + 1) → ℂ} (hr : ∀ x, (D x).im = 0)
    (hR : IsReal D) {Dlo : ℝ} (hlo : 0 < Dlo) (hD : ∀ x, Dlo ≤ (D x).re)
    (ξ : Out (L + 1) → ℂ) :
    ∑ x, ‖ξ x‖ ^ 2 ≤ 2 ^ (L + 1) * σ ^ 2 / Dlo *
      wnormSq (2 ^ (L + 1))
        (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).leafσ
        ((ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).toG.bwd
          (splitE ξ)) := by
  rw [W_child σ L D hr (fun x => hlo.trans_le (hD x)) hR ξ, Finset.mul_sum]
  have hc : 0 < 2 ^ (L + 1) * σ ^ 2 := by positivity
  refine Finset.sum_le_sum fun x _ => ?_
  calc ‖ξ x‖ ^ 2 = 2 ^ (L + 1) * σ ^ 2 / Dlo * (Dlo * ‖ξ x‖ ^ 2 / (2 ^ (L + 1) * σ ^ 2)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hD x) (sq_nonneg _)) hc.le) (div_nonneg hc.le hlo.le)

/-! ## Stored against true -/

namespace GTree

/-- `µ = Σ_{i,j<2^(L+1)} |(K eⱼ)ᵢ|²·wⱼ²/wᵢ²` for `K = P_U ∘ Φ_T − I`: the squared Frobenius norm
of `K` conjugated by the weights. -/
noncomputable def muK {L : ℕ} (U T : GTree ℂ L) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ (L + 1)), ∑ j ∈ Finset.range (2 ^ (L + 1)),
    ‖U.kmap T (Pi.single j 1) i‖ ^ 2 * w j ^ 2 / w i ^ 2

/-- `‖K u‖²_w ≤ µ·‖u‖²_w`. -/
theorem wnormSq_kmap_le {L : ℕ} (U T : GTree ℂ L) {w : ℕ → ℝ}
    (hw : ∀ j < 2 ^ (L + 1), w j ≠ 0) (u : ℕ → ℂ) :
    wnormSq (2 ^ (L + 1)) w (U.kmap T u) ≤ U.muK T w * wnormSq (2 ^ (L + 1)) w u := by
  rw [wnormSq, muK, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hk := U.kmap_eq_sum_all T u hi'
  have hn : ‖U.kmap T u i‖ ≤ ∑ j ∈ Finset.range (2 ^ (L + 1)),
      ‖u j‖ / w j * (w j * ‖U.kmap T (Pi.single j 1) i‖) := by
    rw [hk]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j hj => ?_)
    rw [norm_mul, ← mul_assoc, div_mul_cancel₀ _ (hw j (Finset.mem_range.1 hj))]
  have cs : ‖U.kmap T u i‖ ^ 2 ≤ (∑ j ∈ Finset.range (2 ^ (L + 1)), ‖u j‖ ^ 2 / w j ^ 2) *
      ∑ j ∈ Finset.range (2 ^ (L + 1)), ‖U.kmap T (Pi.single j 1) i‖ ^ 2 * w j ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> ring
  refine (div_le_div_of_nonneg_right cs (sq_nonneg _)).trans_eq ?_
  rw [← Finset.sum_div, wnormSq]
  ring

/-- `P_U ∘ Φ_T = I + K` changes the weighted norm by at most `s` times it, for `√µ ≤ s`. -/
theorem wnormSq_bwd_fwd_sub {L : ℕ} (U T : GTree ℂ L) {w : ℕ → ℝ}
    (hw : ∀ j < 2 ^ (L + 1), w j ≠ 0) {s : ℝ} (hs : √(U.muK T w) ≤ s) (u : ℕ → ℂ) :
    |√(wnormSq (2 ^ (L + 1)) w (U.bwd (T.fwd u))) - √(wnormSq (2 ^ (L + 1)) w u)| ≤
      s * √(wnormSq (2 ^ (L + 1)) w u) := by
  have hK := U.wnormSq_kmap_le T hw u
  rw [wnormSq_eq_l2, wnormSq_eq_l2] at hK ⊢
  rw [Real.sqrt_sq (l2_nonneg _), Real.sqrt_sq (l2_nonneg _)]
  set X : Fin (2 ^ (L + 1)) → ℂ := fun i => u i / (w i : ℂ)
  set Y : Fin (2 ^ (L + 1)) → ℂ := fun i => U.kmap T u i / (w i : ℂ)
  have hXY : (fun i : Fin (2 ^ (L + 1)) => U.bwd (T.fwd u) i / (w i : ℂ)) = X + Y :=
    funext fun i => by
      simp only [X, Y, Pi.add_apply, kmap]
      ring
  have hY : l2 Y ≤ s * l2 X :=
    calc l2 Y = √(l2 Y ^ 2) := (Real.sqrt_sq (l2_nonneg _)).symm
      _ ≤ √(U.muK T w * l2 X ^ 2) := Real.sqrt_le_sqrt hK
      _ = √(U.muK T w) * l2 X := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (l2_nonneg _)]
      _ ≤ s * l2 X := mul_le_mul_of_nonneg_right hs (l2_nonneg _)
  rw [hXY, abs_le]
  have h1 := l2_add_le X Y
  have h2 := l2_add_le (X + Y) (-Y)
  rw [add_neg_cancel_right, show l2 (-Y) = l2 Y by simp only [l2, Pi.neg_apply, norm_neg]] at h2
  constructor <;> linarith

/-- `‖P_U Φ_T u‖²_w ≤ (1 + s)²‖u‖²_w` for `√µ ≤ s`. -/
theorem wnormSq_bwd_fwd_le {L : ℕ} (U T : GTree ℂ L) {w : ℕ → ℝ}
    (hw : ∀ j < 2 ^ (L + 1), w j ≠ 0) {s : ℝ} (hs : √(U.muK T w) ≤ s) (u : ℕ → ℂ) :
    wnormSq (2 ^ (L + 1)) w (U.bwd (T.fwd u)) ≤ (1 + s) ^ 2 * wnormSq (2 ^ (L + 1)) w u := by
  have h := (abs_le.1 (U.wnormSq_bwd_fwd_sub T hw hs u)).2
  have h' : √(wnormSq (2 ^ (L + 1)) w (U.bwd (T.fwd u))) ≤
      (1 + s) * √(wnormSq (2 ^ (L + 1)) w u) := by
    linarith [show (1 + s) * √(wnormSq (2 ^ (L + 1)) w u) =
      √(wnormSq (2 ^ (L + 1)) w u) + s * √(wnormSq (2 ^ (L + 1)) w u) by ring]
  rw [← Real.sq_sqrt (wnormSq_nonneg _ w (U.bwd (T.fwd u))), ← Real.sq_sqrt (wnormSq_nonneg _ w u),
    ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2

/-- `(1 − s)²‖u‖²_w ≤ ‖P_U Φ_T u‖²_w` for `√µ ≤ s ≤ 1`. -/
theorem wnormSq_bwd_fwd_ge {L : ℕ} (U T : GTree ℂ L) {w : ℕ → ℝ}
    (hw : ∀ j < 2 ^ (L + 1), w j ≠ 0) {s : ℝ} (hs : √(U.muK T w) ≤ s) (hs1 : s ≤ 1)
    (u : ℕ → ℂ) :
    (1 - s) ^ 2 * wnormSq (2 ^ (L + 1)) w u ≤ wnormSq (2 ^ (L + 1)) w (U.bwd (T.fwd u)) := by
  have h := (abs_le.1 (U.wnormSq_bwd_fwd_sub T hw hs u)).1
  have h' : (1 - s) * √(wnormSq (2 ^ (L + 1)) w u) ≤
      √(wnormSq (2 ^ (L + 1)) w (U.bwd (T.fwd u))) := by
    linarith [show (1 - s) * √(wnormSq (2 ^ (L + 1)) w u) =
      √(wnormSq (2 ^ (L + 1)) w u) - s * √(wnormSq (2 ^ (L + 1)) w u) by ring]
  rw [← Real.sq_sqrt (wnormSq_nonneg _ w (U.bwd (T.fwd u))), ← Real.sq_sqrt (wnormSq_nonneg _ w u),
    ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hs1) (Real.sqrt_nonneg _)) h' 2

/-- **Backward, stored against true**: with `0 < σtᵢ`, `(1 − D)σtᵢ ≤ σsᵢ`, `D < 1` and
`√µ ≤ s < 1` (`µ = U.muK T σs`), `‖P_T η‖²_{σs} ≤ ((1 − D)(1 − s))⁻²·‖P_U η‖²_{σt}`. -/
theorem kappa_back {L : ℕ} (U T : GTree ℂ L) {σt σs : ℕ → ℝ} {D s : ℝ}
    (hσ : ∀ i < 2 ^ (L + 1), 0 < σt i) (hlo : ∀ i < 2 ^ (L + 1), (1 - D) * σt i ≤ σs i)
    (hD : D < 1) (hs : √(U.muK T σs) ≤ s) (hs1 : s < 1) (η : (Out L → ℂ) × (Out L → ℂ)) :
    wnormSq (2 ^ (L + 1)) σs (T.bwd η) ≤
      ((1 - D) * (1 - s))⁻¹ ^ 2 * wnormSq (2 ^ (L + 1)) σt (U.bwd η) := by
  have hD0 : 0 < 1 - D := sub_pos.2 hD
  have h1 := U.wnormSq_bwd_fwd_ge T
    (fun j hj => ((mul_pos hD0 (hσ j hj)).trans_le (hlo j hj)).ne') hs hs1.le (T.bwd η)
  rw [T.fwd_bwd] at h1
  have h2 := wnormSq_le_mul (1 - D)⁻¹
    (fun i hi => ⟨hσ i hi, (le_inv_mul_iff₀ hD0).2 (hlo i hi)⟩) (U.bwd η)
  calc wnormSq (2 ^ (L + 1)) σs (T.bwd η) =
        (1 - s)⁻¹ ^ 2 * ((1 - s) ^ 2 * wnormSq (2 ^ (L + 1)) σs (T.bwd η)) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (sub_pos.2 hs1).ne', one_pow, one_mul]
    _ ≤ (1 - s)⁻¹ ^ 2 * ((1 - D)⁻¹ ^ 2 * wnormSq (2 ^ (L + 1)) σt (U.bwd η)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
    _ = _ := by
        rw [mul_inv, mul_pow]
        ring

/-- **Forward, true against stored**: with `0 < σsᵢ ≤ (1 + D)σtᵢ` and `√µ ≤ s`
(`µ = U.muK T σs`), `‖P_U Φ_T u‖²_{σt} ≤ ((1 + D)(1 + s))²·‖u‖²_{σs}`. -/
theorem phi_fwd {L : ℕ} (U T : GTree ℂ L) {σt σs : ℕ → ℝ} {D s : ℝ}
    (hσs : ∀ i < 2 ^ (L + 1), 0 < σs i) (hhi : ∀ i < 2 ^ (L + 1), σs i ≤ (1 + D) * σt i)
    (hs : √(U.muK T σs) ≤ s) (u : ℕ → ℂ) :
    wnormSq (2 ^ (L + 1)) σt (U.bwd (T.fwd u)) ≤
      ((1 + D) * (1 + s)) ^ 2 * wnormSq (2 ^ (L + 1)) σs u := by
  rw [mul_pow, mul_assoc]
  exact (wnormSq_le_mul (1 + D) (fun i hi => ⟨hσs i hi, hhi i hi⟩) _).trans
    (mul_le_mul_of_nonneg_left (U.wnormSq_bwd_fwd_le T (fun j hj => (hσs j hj).ne') hs u)
      (sq_nonneg _))

end GTree

end FalconPrecision.Exec
