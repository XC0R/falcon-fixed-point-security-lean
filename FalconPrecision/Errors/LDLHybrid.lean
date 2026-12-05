/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Errors.HopBCore
public import FalconPrecision.Errors.LDLStep

/-! # Lemma 8 of ePrint 2026/1531 on exact ffLDL⋆, inner levels

ePrint 2026/1531 Lemma 8 (p. 23): every diagonal value of ffLDL⋆, the root's included, lies in
`[q/α², q·α²]` (eq. 15) and every non-root factor has `‖L̂10‖∞ ≤ (α⁴ - 1)/(α⁴ + 1)` (eq. 16),
`α = αhybrid`. Here the interval form, for exact `ffldl`: a split of a real `D` with values in
`[lo, hi]`, `0 < lo`, has both child diagonals in `[lo, hi]` (arithmetic and harmonic means,
`LDLStep`, `splitE_am_hm`) and factor `‖ℓ‖ ≤ (hi - lo)/(hi + lo)` (`splitE_ldl_mem`); by
induction the whole child tree of `ffldl` has every factor `≤ (hi - lo)/(hi + lo)` and every leaf
`σ/√d` with `d ∈ [lo, hi]` (`ffldl_child_hybrid`). The tree predicates: `LTree.FactorLe Λ` (node of
`LTree (L + 1)` bounded by `Λ L`, the `FTreeP` convention) and `LTree.LeafSqrt σ lo hi`.

Means (for the leaf bound of 2026/1531 Lemma 6, proof, p. 18, which the paper derives from the GSO,
spec v1.2 (3.14); the mean induction is not in the paper): for `D` real positive, every
leaf of the child tree is `σ/√d` with `d` between the harmonic and the arithmetic mean of the real
parts of `D` (`hmRe D ≤ d ≤ amRe D`, `ffldl_child_mean`): a split keeps the mean in `a` and the
harmonic mean in `d11` and moves the other towards it (`amRe_hmRe_split`). The leaf on the
all-first-child path is `σ/√(amRe D)` (`ffldl_child_firstLeaf`). `LTree.LeafSqrt.leafIn` turns
`d ∈ [lo, hi]` into leaves in `[a, b]` (`LTree.LeafIn a b`) without square roots.

Not proved here: the root interval (`Exec.HybridTree` gives it from `fG - gF = q` and αhybrid or
αGPV); a tree statement for the inner diagonals (`LTree` stores factors and leaves only); anything
about the computed (stored) tree; the result is not composed with `check`, `falcon512_leaf` or
`KeyB.Good`. -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFSamp FalconPrecision.Errors.Fixed
  FalconPrecision.Errors.LDL ComplexConjugate

namespace FalconPrecision.Errors.HopB

/-- Every factor of a node of type `LTree (L + 1)` has `‖ℓ o‖ ≤ Λ L`. -/
def LTree.FactorLe (Λ : ℕ → ℝ) : {L : ℕ} → LTree L → Prop
  | _, .leaf _ => True
  | L + 1, .node ℓ U0 U1 => (∀ o, ‖ℓ o‖ ≤ Λ L) ∧ U0.FactorLe Λ ∧ U1.FactorLe Λ

/-- Every leaf is `σ/√d` for some `d ∈ [lo, hi]`. -/
def LTree.LeafSqrt (σ lo hi : ℝ) : {L : ℕ} → LTree L → Prop
  | _, .leaf s => ∃ d, lo ≤ d ∧ d ≤ hi ∧ s = σ / √d
  | _, .node _ U0 U1 => U0.LeafSqrt σ lo hi ∧ U1.LeafSqrt σ lo hi

theorem LTree.FactorLe.mono {Λ Λ' : ℕ → ℝ} : ∀ {L : ℕ} {T : LTree L},
    (∀ j < L, Λ j ≤ Λ' j) → T.FactorLe Λ → T.FactorLe Λ'
  | _, .leaf _, _, _ => trivial
  | L + 1, .node _ _ _, h, hT => by
    obtain ⟨hℓ, h0, h1⟩ := hT
    exact ⟨fun o => (hℓ o).trans (h L (by omega)), h0.mono fun j hj => h j (by omega),
        h1.mono fun j hj => h j (by omega)⟩

/-- Every value of `D` is real and in `[lo, hi]`. -/
def RealIn (lo hi : ℝ) {L : ℕ} (D : Out L → ℂ) : Prop :=
  ∀ x, (D x).im = 0 ∧ lo ≤ (D x).re ∧ (D x).re ≤ hi

/-- **One split of a real positive `D`** (2026/1531 eqs. 62-63, 66): with `x`, `y` the two slots
of `o`, `a = (split D).1` has `a o = am x y`, the child `d11 = a - |b|²/a` of `ffldl`
(`b = (split D).2`, `g10 = conj b`) has `d11 o = hm x y`, and `‖conj b/a‖ = |x - y|/(x + y)`. -/
theorem splitE_am_hm {L : ℕ} {D : Out (L + 1) → ℂ} (hr : ∀ x, (D x).im = 0)
    (hp : ∀ x, 0 < (D x).re) (o : Out L) :
    (splitE D).1 o = (am (D (o, false)).re (D (o, true)).re : ℂ) ∧
      (splitE D).1 o - conj ((splitE D).2 o) * conj (conj ((splitE D).2 o)) / (splitE D).1 o =
        (hm (D (o, false)).re (D (o, true)).re : ℂ) ∧
      ‖conj ((splitE D).2 o) / (splitE D).1 o‖ =
        |(D (o, false)).re - (D (o, true)).re| / ((D (o, false)).re + (D (o, true)).re) := by
  have hxi := hr (o, false)
  have hyi := hr (o, true)
  set x := (D (o, false)).re
  set y := (D (o, true)).re
  have hx : D (o, false) = x := Complex.ext rfl (by simp [hxi])
  have hy : D (o, true) = y := Complex.ext rfl (by simp [hyi])
  have hx0 : 0 < x := hp _
  have hy0 : 0 < y := hp _
  have ha : (splitE D).1 o = (am x y : ℂ) := by
    change (D (o, false) + D (o, true)) / 2 = _
    rw [hx, hy, am]
    push_cast
    ring
  have hb : (splitE D).2 o = conj (zeta L o) * ((x - y : ℝ) : ℂ) / 2 := by
    change conj (zeta L o) / 2 * (D (o, false) - D (o, true)) = _
    rw [hx, hy]
    push_cast
    ring
  have hs := ldl_split x y (zeta L o) hx0 hy0 (norm_zeta L o)
  have ham : 0 < am x y := by unfold am; linarith
  refine ⟨ha, ?_, ?_⟩
  · rw [Complex.conj_conj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hb, ha,
      ← hs.1]
    push_cast
    ring
  · rw [norm_div, Complex.norm_conj, hb, ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ham, hs.2]

/-- **One split of ffLDL⋆ on `[lo, hi]`** (2026/1531 eqs. 62-63, 66): for `D` real in `[lo, hi]`,
`0 < lo`, `a = (split D).1` and the child `d11 = a - |b|²/a` (`b = (split D).2`, `g10 = conj b`)
are real in `[lo, hi]`, and `‖conj b/a‖ ≤ (hi - lo)/(hi + lo)`. -/
theorem splitE_ldl_mem {L : ℕ} {lo hi : ℝ} (hlo : 0 < lo) {D : Out (L + 1) → ℂ}
    (hD : RealIn lo hi D) :
    RealIn lo hi (splitE D).1 ∧
      RealIn lo hi (fun o => (splitE D).1 o - conj ((splitE D).2 o) *
        conj (conj ((splitE D).2 o)) / (splitE D).1 o) ∧
      ∀ o, ‖conj ((splitE D).2 o) / (splitE D).1 o‖ ≤ (hi - lo) / (hi + lo) := by
  have hr : ∀ x, (D x).im = 0 := fun x => (hD x).1
  have hp : ∀ x, 0 < (D x).re := fun x => hlo.trans_le (hD x).2.1
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_⟩ <;>
    obtain ⟨ha, hd, hn⟩ := splitE_am_hm hr hp o
  · rw [ha, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, am_mem lo hi _ _ (hD _).2 (hD _).2⟩
  · simp only [hd, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨trivial, hm_mem lo hi _ _ hlo (hD _).2 (hD _).2⟩
  · rw [hn]
    exact abs_sub_div_le lo hi _ _ hlo (hD _).2 (hD _).2

/-- **Lemma 8, inner levels, interval form** (ePrint 2026/1531 Lemma 8, p. 23, eqs. (15), (16)):
for `D` real with every value in `[lo, hi]`, `0 < lo`, the child tree of `ffldl` built from
`(a, b) = split D` (`ffldl σ L a (conj ∘ b) a`, the shape of both child calls of `ffldl`) has every
factor `‖ℓ o‖ ≤ (hi - lo)/(hi + lo)` and every leaf `σ/√d` with `d ∈ [lo, hi]`, at every depth `L`
and every `σ`. -/
theorem ffldl_child_hybrid (σ lo hi : ℝ) (hlo : 0 < lo) : ∀ (L : ℕ) (D : Out (L + 1) → ℂ),
    RealIn lo hi D →
      (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).FactorLe
          (fun _ => (hi - lo) / (hi + lo)) ∧
        (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).LeafSqrt σ lo hi
  | 0, D, hD => by
    refine ⟨trivial, ?_⟩
    change ∃ d, lo ≤ d ∧ d ≤ hi ∧ σ / √((splitE D).1 ()).re = σ / √d
    exact ⟨_, ((splitE_ldl_mem hlo hD).1 ()).2.1, ((splitE_ldl_mem hlo hD).1 ()).2.2, rfl⟩
  | L + 1, D, hD => by
    obtain ⟨h0, h1, hn⟩ := splitE_ldl_mem hlo hD
    have i0 := ffldl_child_hybrid σ lo hi hlo L _ h0
    have i1 := ffldl_child_hybrid σ lo hi hlo L _ h1
    exact ⟨⟨hn, i0.1, i1.1⟩, i0.2, i1.2⟩

/-- Every leaf is in `[lo, hi]`. -/
def LTree.LeafIn (lo hi : ℝ) : {L : ℕ} → LTree L → Prop
  | _, .leaf s => lo ≤ s ∧ s ≤ hi
  | _, .node _ U0 U1 => U0.LeafIn lo hi ∧ U1.LeafIn lo hi

/-- The leaf reached by always taking the first child (`D00`). -/
def LTree.firstLeaf : {L : ℕ} → LTree L → ℝ
  | _, .leaf s => s
  | _, .node _ U0 _ => U0.firstLeaf

theorem LTree.LeafSqrt.mono {σ lo hi lo' hi' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    ∀ {L : ℕ} {T : LTree L}, T.LeafSqrt σ lo hi → T.LeafSqrt σ lo' hi'
  | _, .leaf _, h => by
    obtain ⟨d, h1, h2, e⟩ := h
    exact ⟨d, hl.trans h1, h2.trans hh, e⟩
  | _, .node _ _ _, h => by
    obtain ⟨h0, h1⟩ := h
    exact ⟨h0.mono hl hh, h1.mono hl hh⟩

/-- **Leaf range from `d ∈ [lo, hi]`**, without square roots: for `0 ≤ σ`, `0 < lo`, every leaf
`σ/√d`, `d ∈ [lo, hi]`, is in `[a, b]` when `a²·hi ≤ σ²`, `σ² ≤ b²·lo`, `0 ≤ b`. -/
theorem LTree.LeafSqrt.leafIn {σ lo hi a b : ℝ} (hσ : 0 ≤ σ) (hlo : 0 < lo) (hb : 0 ≤ b)
    (ha : a ^ 2 * hi ≤ σ ^ 2) (hb2 : σ ^ 2 ≤ b ^ 2 * lo) :
    ∀ {L : ℕ} {T : LTree L}, T.LeafSqrt σ lo hi → T.LeafIn a b
  | _, .leaf _, h => by
    obtain ⟨d, h1, h2, rfl⟩ := h
    have hd : 0 < √d := Real.sqrt_pos.2 (hlo.trans_le h1)
    change a ≤ σ / √d ∧ σ / √d ≤ b
    refine ⟨?_, ?_⟩
    · rcases le_or_gt a 0 with h0 | h0
      · exact h0.trans (div_nonneg hσ hd.le)
      rw [le_div_iff₀ hd]
      calc a * √d = √(a ^ 2 * d) := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq h0.le]
        _ ≤ √(σ ^ 2) :=
          Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left h2 (sq_nonneg a)).trans ha)
        _ = σ := Real.sqrt_sq hσ
    · rw [div_le_iff₀ hd]
      calc σ = √(σ ^ 2) := (Real.sqrt_sq hσ).symm
        _ ≤ √(b ^ 2 * d) :=
          Real.sqrt_le_sqrt (hb2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg b)))
        _ = b * √d := by rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  | _, .node _ _ _, h => by
    obtain ⟨h0, h1⟩ := h
    exact ⟨h0.leafIn hσ hlo hb ha hb2, h1.leafIn hσ hlo hb ha hb2⟩

/-- Mean of the real parts of `V` over the `2^L` slots. -/
noncomputable def amRe {L : ℕ} (V : Out L → ℂ) : ℝ := (∑ o, (V o).re) / 2 ^ L

/-- Harmonic mean of the real parts of `V` over the `2^L` slots: `2^L / Σ 1/(V o).re`. -/
noncomputable def hmRe {L : ℕ} (V : Out L → ℂ) : ℝ := 2 ^ L / ∑ o, 1 / (V o).re

theorem amRe_hmRe_zero (V : Out 0 → ℂ) : amRe V = (V ()).re ∧ hmRe V = (V ()).re := by
  have : Unique (Out 0) := inferInstanceAs (Unique Unit)
  refine ⟨?_, ?_⟩ <;> simp only [amRe, hmRe, Fintype.sum_unique, pow_zero, div_one,
    one_div_one_div] <;> rfl

/-- **One split, means** (pairs: 2026/1531 eqs. 62-63): for `D` with positive real parts on
`Out (L + 1)`, let `A` hold the arithmetic and `H` the harmonic means of the real parts of the pairs
of `D` (`splitE_am_hm`). Both are real positive, `amRe A = amRe D`, `hmRe D ≤ hmRe A`,
`amRe H ≤ amRe D`, `hmRe H = hmRe D`. -/
theorem amRe_hmRe_split {L : ℕ} {D : Out (L + 1) → ℂ} {A H : Out L → ℂ}
    (hp : ∀ x, 0 < (D x).re) (hA : ∀ o, A o = (am (D (o, false)).re (D (o, true)).re : ℂ))
    (hH : ∀ o, H o = (hm (D (o, false)).re (D (o, true)).re : ℂ)) :
    ((∀ o, (A o).im = 0) ∧ ∀ o, 0 < (A o).re) ∧ ((∀ o, (H o).im = 0) ∧ ∀ o, 0 < (H o).re) ∧
      amRe A = amRe D ∧ hmRe D ≤ hmRe A ∧ amRe H ≤ amRe D ∧ hmRe H = hmRe D := by
  have hAre : ∀ o, (A o).re = am (D (o, false)).re (D (o, true)).re := fun o => by
    rw [hA, Complex.ofReal_re]
  have hHre : ∀ o, (H o).re = hm (D (o, false)).re (D (o, true)).re := fun o => by
    rw [hH, Complex.ofReal_re]
  have pA : ∀ o, 0 < (A o).re := fun o => by
    rw [hAre]; unfold am; linarith [hp (o, false), hp (o, true)]
  have pH : ∀ o, 0 < (H o).re := fun o => by
    rw [hHre]
    exact div_pos (mul_pos (mul_pos two_pos (hp _)) (hp _)) (add_pos (hp _) (hp _))
  have sA : ∑ o, (A o).re = (∑ o, (D o).re) / 2 := by
    rw [sum_out_succ L, Finset.sum_div]
    exact Finset.sum_congr rfl fun o _ => by rw [hAre, am]
  have sH : ∑ o, (H o).re ≤ ∑ o, (A o).re :=
    Finset.sum_le_sum fun o _ => by rw [hHre, hAre]; exact hm_le_am (hp _) (hp _)
  have rH : ∑ o, 1 / (H o).re = (∑ o, 1 / (D o).re) / 2 := by
    rw [sum_out_succ L, Finset.sum_div]
    exact Finset.sum_congr rfl fun o _ => by rw [hHre, one_div_hm (hp (o, false)) (hp (o, true))]
  have rA : ∑ o, 1 / (A o).re ≤ (∑ o, 1 / (D o).re) / 2 := by
    rw [sum_out_succ L, Finset.sum_div]
    exact Finset.sum_le_sum fun o _ => by rw [hAre]; exact one_div_am_le (hp _) (hp _)
  have pR : 0 < ∑ o, 1 / (A o).re :=
    Finset.sum_pos (fun o _ => one_div_pos.2 (pA o)) ⟨o0 L, Finset.mem_univ _⟩
  have eR : (2 : ℝ) ^ (L + 1) / ∑ o, 1 / (D o).re = 2 ^ L / ((∑ o, 1 / (D o).re) / 2) := by
    rw [div_div_eq_mul_div, pow_succ]
  have e1 : amRe A = amRe D := by
    unfold amRe
    rw [sA, pow_succ]
    ring
  refine ⟨⟨fun o => by rw [hA, Complex.ofReal_im], pA⟩,
    ⟨fun o => by rw [hH, Complex.ofReal_im], pH⟩, e1, ?_, ?_, ?_⟩
  · unfold hmRe
    rw [eR]
    exact div_le_div_of_nonneg_left (by positivity) pR rA
  · rw [← e1]
    exact div_le_div_of_nonneg_right sH (by positivity)
  · unfold hmRe
    rw [rH, eR]

/-- **Leaves between the harmonic and the arithmetic mean** (towards ePrint 2026/1531 Lemma 6,
proof, p. 18; spec v1.2 Alg. 9): for `D` real positive on `Out (L + 1)`, the child
tree of `ffldl` built from `(a, b) = split D` (`ffldl σ L a (conj ∘ b) a`, the shape of both child
calls of `ffldl`) has every leaf `σ/√d` with `hmRe D ≤ d ≤ amRe D`, at every depth `L` and every
`σ`. -/
theorem ffldl_child_mean (σ : ℝ) : ∀ (L : ℕ) (D : Out (L + 1) → ℂ), (∀ x, (D x).im = 0) →
    (∀ x, 0 < (D x).re) →
      (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).LeafSqrt σ
        (hmRe D) (amRe D)
  | 0, D, hr, hp => by
    obtain ⟨-, -, e1, e2, -⟩ := amRe_hmRe_split hp (fun o => (splitE_am_hm hr hp o).1)
      (fun o => (splitE_am_hm hr hp o).2.1)
    obtain ⟨z1, z2⟩ := amRe_hmRe_zero (splitE D).1
    change ∃ d, hmRe D ≤ d ∧ d ≤ amRe D ∧ σ / √((splitE D).1 ()).re = σ / √d
    exact ⟨_, e2.trans z2.le, (z1.symm.trans e1).le, rfl⟩
  | L + 1, D, hr, hp => by
    obtain ⟨⟨hAr, hAp⟩, ⟨hHr, hHp⟩, e1, e2, e3, e4⟩ := amRe_hmRe_split hp
      (fun o => (splitE_am_hm hr hp o).1) (fun o => (splitE_am_hm hr hp o).2.1)
    exact ⟨(ffldl_child_mean σ L _ hAr hAp).mono e2 e1.le,
      (ffldl_child_mean σ L _ hHr hHp).mono e4.ge e3⟩

/-- **The first leaf attains the arithmetic mean**: for `D` real positive on `Out (L + 1)`, the
leaf of the child tree of `ffldl` (shape of `ffldl_child_mean`) reached by always taking the first
child is `σ/√(amRe D)`. -/
theorem ffldl_child_firstLeaf (σ : ℝ) : ∀ (L : ℕ) (D : Out (L + 1) → ℂ), (∀ x, (D x).im = 0) →
    (∀ x, 0 < (D x).re) →
      (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).firstLeaf =
        σ / √(amRe D)
  | 0, D, hr, hp => by
    obtain ⟨-, -, e1, -⟩ := amRe_hmRe_split hp (fun o => (splitE_am_hm hr hp o).1)
      (fun o => (splitE_am_hm hr hp o).2.1)
    change σ / √((splitE D).1 ()).re = _
    rw [← e1, (amRe_hmRe_zero _).1]
  | L + 1, D, hr, hp => by
    obtain ⟨⟨hAr, hAp⟩, -, e1, -⟩ := amRe_hmRe_split hp (fun o => (splitE_am_hm hr hp o).1)
      (fun o => (splitE_am_hm hr hp o).2.1)
    rw [← e1]
    exact ffldl_child_firstLeaf σ L _ hAr hAp

end FalconPrecision.Errors.HopB
