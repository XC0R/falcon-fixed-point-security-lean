/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.BRun

/-! # The offset energy at one node and one depth

Minkowski over finite sums (`sqrt_sum_add_sq_le`), the block split of `wnormSq`, the pair norm
`pn`; `lam2x2`: a 2×2 Hermitian form is at most `λ‖δ‖²` for `λ` from upper bounds of its entries.

A node of a run (`Nd`) and its invariants `Nd.Inv` (Gram invariants, balls holding the true tree
and node Gram values, stored weights within `D` of the true leaves and `≥ σlo`, `√µ ≤ s`,
offsets `≤ Y`), inherited by both children. The check's node data at a node (`slotD_facts`,
`Nd.node_facts`). Through a child of the true tree: `child_sum_le`, `child_pn_le`. The split error
`eSplit_pn`; the offset of the `T1` input `Nd.offset_le`; the local errors of a node
`Nd.layer_le`; the operands `Nd.eu_le`, `Nd.xu_eu_le`, `Nd.dl_k1`, `Nd.dl_k0`. Forests by depth
(`kids`) and the µ pass's domination of every depth (`DomF`, `domF_root`). The arithmetic of one
depth on reals (`depth_arith`, `depth_arith2`) and rounding up (`le_upR`, `le_sqrtUB`,
`aF_le_aLF`, `bF_le_bLF`).

The `…G` forms state each of these at every size `2^(L+1)`, leaf constant `σq` and SamplerZ range
(the arguments of `check64G`); the statements named above are their Falcon-1024 instances, and
`check64_soundG` uses the `G` forms (at Falcon-512 through `check64_sound512`). -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed FalconPrecision.Errors.AbortExact
  FalconPrecision.Errors.FFTDef FalconPrecision.Exec ComplexConjugate

namespace FalconPrecision.Exec

/-! ## Finite sums -/

/-- **Minkowski** over a finite sum. -/
theorem sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have hf : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
  have cs : ∑ i ∈ s, f i * g i ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) := by
    rw [← Real.sqrt_mul hf]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have e : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linarith

/-- Minkowski for a sum bounded termwise by a sum. -/
theorem sqrt_sum_sq_le_of {ι : Type*} (s : Finset ι) {a f g : ι → ℝ}
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ f i + g i) :
    √(∑ i ∈ s, a i ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) :=
  (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi =>
    pow_le_pow_left₀ (h i hi).1 (h i hi).2 2)).trans (sqrt_sum_add_sq_le s f g)

theorem sqrt_sum_mul_sq {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    √(∑ i ∈ s, (c * f i) ^ 2) = |c| * √(∑ i ∈ s, f i ^ 2) := by
  simp only [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem sqrt_sum_const_sq (n : ℕ) (c : ℝ) :
    √(∑ _i ∈ Finset.range n, c ^ 2) = √(n : ℝ) * |c| := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq_eq_abs]

/-- A sum over `2n` indices in pairs `(2p, 2p+1)`. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ q ∈ Finset.range (2 * n), g q = ∑ p ∈ Finset.range n, (g (2 * p) + g (2 * p + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-! ## Weighted norms -/

theorem sqrt_wnormSq_add_le (N : ℕ) (w : ℕ → ℝ) (a b : ℕ → ℂ) :
    √(wnormSq N w (a + b)) ≤ √(wnormSq N w a) + √(wnormSq N w b) := by
  rw [wnormSq_eq_l2, wnormSq_eq_l2, wnormSq_eq_l2, Real.sqrt_sq (l2_nonneg _),
    Real.sqrt_sq (l2_nonneg _), Real.sqrt_sq (l2_nonneg _)]
  have e : (fun i : Fin N => (a + b) i / (w i : ℂ)) =
      (fun i : Fin N => a i / (w i : ℂ)) + fun i : Fin N => b i / (w i : ℂ) := by
    funext i; simp only [Pi.add_apply, add_div]
  rw [e]
  exact l2_add_le _ _

theorem wnormSq_neg (N : ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) : wnormSq N w (-a) = wnormSq N w a := by
  simp only [wnormSq, Pi.neg_apply, norm_neg]

/-- The block split of a weighted norm. -/
theorem wnormSq_blocks (N : ℕ) (w : ℕ → ℝ) (a b : ℕ → ℂ) :
    wnormSq (N + N) w (fun i => if i < N then a i else b (i - N)) =
      wnormSq N w a + wnormSq N (fun i => w (i + N)) b := by
  simp only [wnormSq]
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp only [Finset.mem_range.1 hi, ↓reduceIte]
  · exact Finset.sum_congr rfl fun i _ => by
      simp only [show ¬ N + i < N by omega, ↓reduceIte, Nat.add_sub_cancel_left, add_comm i N]

/-- The pair norm `√(‖a‖² + ‖b‖²)`. -/
noncomputable def pn {L : ℕ} (d : (Out L → ℂ) × (Out L → ℂ)) : ℝ := √(l2 d.1 ^ 2 + l2 d.2 ^ 2)

theorem pn_nonneg {L : ℕ} (d : (Out L → ℂ) × (Out L → ℂ)) : 0 ≤ pn d := Real.sqrt_nonneg _

theorem pn_add_le {L : ℕ} (d e : (Out L → ℂ) × (Out L → ℂ)) : pn (d + e) ≤ pn d + pn e := by
  have h1 := l2_add_le d.1 e.1
  have h2 := l2_add_le d.2 e.2
  refine (Real.sqrt_le_sqrt ?_).trans (mink2 (l2 d.1) (l2 e.1) (l2 d.2) (l2 e.2))
  simp only [Prod.fst_add, Prod.snd_add]
  nlinarith [l2_nonneg (d.1 + e.1), l2_nonneg (d.2 + e.2), l2_nonneg d.1, l2_nonneg e.1,
    l2_nonneg d.2, l2_nonneg e.2]

theorem pn_splitE {L : ℕ} (t : Out (L + 1) → ℂ) : pn (splitE t) = l2 t / √2 := by
  rw [pn, l2_splitE_sq, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (l2_nonneg _)]

theorem l2_mergeP {L : ℕ} (d : (Out L → ℂ) × (Out L → ℂ)) : l2 (mergeP d) ^ 2 = 2 * pn d ^ 2 := by
  rw [mergeP, l2_mergeL_sq, l2_zeta_mul, pn, Real.sq_sqrt (by positivity)]

theorem l2_sub_pair {L : ℕ} (t : Out (L + 1) → ℂ) :
    l2 (fun o : Out L => t (o, false) - t (o, true)) ≤ √2 * l2 t := by
  rw [← Real.sqrt_sq (l2_nonneg _), ← Real.sqrt_sq (l2_nonneg t), ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  rw [l2_sq, l2_sq, sum_out_succ, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  have h := norm_sub_le (t (o, false)) (t (o, true))
  nlinarith [norm_nonneg (t (o, false)), norm_nonneg (t (o, true)),
    norm_nonneg (t (o, false) - t (o, true)), sq_nonneg (‖t (o, false)‖ - ‖t (o, true)‖)]

/-! ## A 2×2 Hermitian form -/

/-- **The 2×2 bound**: for `A ≥ Re g00`, `B ≥ Re g11`, `Cc ≥ ‖g10‖` and
`λ ≥ (A+B)/2 + √(((A−B)/2)² + Cc²)`, the Gram form is at most `λ(‖δ0‖² + ‖δ1‖²)`. -/
theorem lam2x2 {g00 g10 g11 δ0 δ1 : ℂ} {A B Cc lam : ℝ} (hA : g00.re ≤ A) (hB : g11.re ≤ B)
    (hC : ‖g10‖ ≤ Cc) (hl : (A + B) / 2 + √(((A - B) / 2) ^ 2 + Cc ^ 2) ≤ lam) :
    g00.re * ‖δ0‖ ^ 2 + 2 * (δ0 * conj g10 * conj δ1).re + g11.re * ‖δ1‖ ^ 2 ≤
      lam * (‖δ0‖ ^ 2 + ‖δ1‖ ^ 2) := by
  set x := ‖δ0‖
  set y := ‖δ1‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hC0 : 0 ≤ Cc := (norm_nonneg _).trans hC
  set t := √(((A - B) / 2) ^ 2 + Cc ^ 2)
  have ht : |A - B| / 2 ≤ t := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, sq_abs]
    nlinarith [sq_nonneg Cc]
  have ht2 : t ^ 2 = ((A - B) / 2) ^ 2 + Cc ^ 2 := Real.sq_sqrt (by positivity)
  have hab := abs_le.1 (le_refl |A - B|)
  have hP : 0 ≤ lam - A := by linarith [le_abs_self (B - A), abs_sub_comm A B]
  have hQ : 0 ≤ lam - B := by linarith [le_abs_self (A - B)]
  have hPQ : Cc ^ 2 ≤ (lam - A) * (lam - B) := by
    have h1 : 0 ≤ (B - A) / 2 + t := by linarith [le_abs_self (B - A), abs_sub_comm A B]
    have h2 : 0 ≤ (A - B) / 2 + t := by linarith [le_abs_self (A - B)]
    have e : ((B - A) / 2 + t) * ((A - B) / 2 + t) = Cc ^ 2 := by nlinarith [ht2]
    rw [← e]
    exact mul_le_mul (by linarith) (by linarith) h2 hP
  have hre : 2 * (δ0 * conj g10 * conj δ1).re ≤ 2 * Cc * x * y := by
    have := Complex.re_le_norm (δ0 * conj g10 * conj δ1)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at this
    nlinarith [mul_le_mul_of_nonneg_right hC (mul_nonneg hx hy)]
  have hq : 2 * Cc * x * y ≤ (lam - A) * x ^ 2 + (lam - B) * y ^ 2 := by
    rcases hP.lt_or_eq with hP' | hP'
    · have h := sq_nonneg ((lam - A) * x - Cc * y)
      have : (lam - A) * (2 * Cc * x * y) ≤
          (lam - A) * ((lam - A) * x ^ 2 + (lam - B) * y ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hPQ (sq_nonneg y)]
      exact le_of_mul_le_mul_left this hP'
    · have hC2 : Cc = 0 := by
        rw [← hP', zero_mul] at hPQ
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hPQ (sq_nonneg _))
      rw [hC2, ← hP']
      nlinarith [mul_nonneg hQ (sq_nonneg y)]
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg x),
    mul_le_mul_of_nonneg_right hB (sq_nonneg y)]

/-! ## Invariants of a node -/

variable {f : ℕ}

/-- The true tree at a node. -/
noncomputable def Nd.U (σ : ℝ) {L : ℕ} (v : Nd f L) : LTree L := ffldl σ L v.g00 v.g10 v.g11

theorem Nd.U_node (C : Choices) (σ : ℝ) {L : ℕ} (v : Nd f (L + 1)) :
    v.U σ = .node (fun o => v.g10 o / v.g00 o) ((v.k0 C).U σ) ((v.k1 C).U σ) := rfl

/-- The invariants of a node: Gram invariants, balls holding the true tree and the node Gram
values, stored weights within `D` of the true leaves and at least `σlo`, `√µ ≤ s`, offsets at most
`Y`. -/
structure Nd.Inv (σ D s Y σlo : ℝ) {L : ℕ} (v : Nd f L) : Prop where
  gram : GramInv v.g00 v.g10 v.g11
  holds : v.B.HoldsT (v.U σ)
  gholds : v.G.Rel (fun b z => b.1.Holds z.1 ∧ b.2.Holds z.2) (gramT L v.g00 v.g10 v.g11)
  wlo : ∀ i < 2 ^ (L + 1), (1 - D) * (v.U σ).leafσ i ≤ v.w i
  whi : ∀ i < 2 ^ (L + 1), v.w i ≤ (1 + D) * (v.U σ).leafσ i
  wmin : ∀ i < 2 ^ (L + 1), σlo ≤ v.w i
  mu : √((v.U σ).toG.muK v.S v.w) ≤ s
  off : ∀ j < 2 ^ (L + 1), ‖((tapeOf L v.z0 v.z1).getD j 0 : ℂ) - v.RS.leafIns.getD j 0‖ ≤ Y

variable (C : Choices) {σ D s Y σlo : ℝ}

theorem Nd.Inv.k1 {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo) :
    (v.k1 C).Inv σ D s Y σlo := by
  obtain ⟨⟨h0r, h0p, h0R, h1r, h1p, h1R⟩, hH, hG, hlo, hhi, hmin, hmu, hoff⟩ := h
  obtain ⟨B, G, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩ := v
  cases B with
  | node ℓ B0 B1 =>
  cases G with
  | node g G0 G1 =>
  have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
  refine ⟨ffldl_inv h1r h1p h1R, hH.2.2, hG.2.2, fun i hi => ?_, fun i hi => ?_,
    fun i hi => hmin i (by omega), ?_, fun j hj => ?_⟩
  · have := hlo i (by omega)
    simp only [Nd.U, ffldl, LTree.leafσ, hi, ↓reduceIte] at this
    exact this
  · have := hhi i (by omega)
    simp only [Nd.U, ffldl, LTree.leafσ, hi, ↓reduceIte] at this
    exact this
  · exact le_trans (Real.sqrt_le_sqrt (GTree.muK_sub_le _ _ _ _ _ _ w).1) hmu
  · have hA := tapeOf_length L (evensZ z1) (oddsZ z1)
    have := hoff j (by omega)
    rw [show tapeOf (L + 1) z0 z1 = tapeOf L (evensZ z1) (oddsZ z1) ++
      tapeOf L (evensZ z0) (oddsZ z0) from rfl, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hA]; exact hj), ← List.getD_eq_getElem?_getD,
      RS_leafIns_lt C _ hj] at this
    exact this

theorem Nd.Inv.k0 {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo) :
    (v.k0 C).Inv σ D s Y σlo := by
  obtain ⟨⟨h0r, h0p, h0R, h1r, h1p, h1R⟩, hH, hG, hlo, hhi, hmin, hmu, hoff⟩ := h
  obtain ⟨B, G, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩ := v
  cases B with
  | node ℓ B0 B1 =>
  cases G with
  | node g G0 G1 =>
  have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
  refine ⟨ffldl_inv h0r h0p h0R, hH.2.1, hG.2.1, fun i hi => ?_, fun i hi => ?_,
    fun i hi => hmin _ (by omega), ?_, fun j hj => ?_⟩
  · have := hlo (i + 2 ^ (L + 1)) (by omega)
    simp only [Nd.U, ffldl, LTree.leafσ, show ¬ i + 2 ^ (L + 1) < 2 ^ (L + 1) by omega,
      ↓reduceIte, Nat.add_sub_cancel] at this
    exact this
  · have := hhi (i + 2 ^ (L + 1)) (by omega)
    simp only [Nd.U, ffldl, LTree.leafσ, show ¬ i + 2 ^ (L + 1) < 2 ^ (L + 1) by omega,
      ↓reduceIte, Nat.add_sub_cancel] at this
    exact this
  · exact le_trans (Real.sqrt_le_sqrt (GTree.muK_sub_le _ _ _ _ _ _ w).2) hmu
  · have hA := tapeOf_length L (evensZ z1) (oddsZ z1)
    have := hoff (j + 2 ^ (L + 1)) (by omega)
    rw [show tapeOf (L + 1) z0 z1 = tapeOf L (evensZ z1) (oddsZ z1) ++
      tapeOf L (evensZ z0) (oddsZ z0) from rfl, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hA]; omega), hA, Nat.add_sub_cancel,
      ← List.getD_eq_getElem?_getD, RS_leafIns_ge C _ (by omega : 2 ^ (L + 1) ≤ j + 2 ^ (L + 1)),
      Nat.add_sub_cancel] at this
    exact this

/-! ## The check's node data at a node -/

/-- The facts of an accepted slot of the µ pass at the leaf constant `σq > 0`, for balls holding `a`
(`D00`) and `b` (`D11`). -/
theorem slotD_factsG (σq : ℚ) (hσq : 0 < σq) {m : ℕ} (hm : 0 < m) {ℓ : CB 64} {g : CB f × CB f}
    {a b : ℂ}
    (h0 : g.1.Holds a) (h1 : g.2.Holds b) (hok : (slotDG σq m ℓ g).ok = true) :
    a.re ≤ (slotDG σq m ℓ g).u00 ∧ b.re ≤ (slotDG σq m ℓ g).u11 ∧
      ‖ℓ.c.toC‖ ≤ (slotDG σq m ℓ g).lam ∧
      a.re * ‖ℓ.c.toC‖ ^ 2 ≤ (slotDG σq m ℓ g).z ∧ (0 : ℝ) < (slotDG σq m ℓ g).iw ∧
      (m : ℝ) * ((σq ^ 2 : ℚ) : ℝ) / (slotDG σq m ℓ g).iw ≤ b.re := by
  rcases ℓ with ⟨c, _ | r⟩ <;> rcases g with ⟨⟨c0, _ | r0⟩, ⟨c1, _ | r1⟩⟩ <;>
    simp only [slotDG, NodeD.bad, Bool.false_eq_true] at hok
  split_ifs at hok with hlo
  simp only [slotDG, hlo, ↓reduceIte]
  have ha := h0.re_le rfl
  have hb := h1.re_le rfl
  have hb' := h1.le_re rfl
  have hn := Cx.norm_le_nUB c
  have hr0 : (0 : ℝ) ≤ r0 := (norm_nonneg _).trans (h0 r0 rfl)
  have hσ : (0 : ℝ) < ((σq ^ 2 : ℚ) : ℝ) := by exact_mod_cast pow_pos hσq 2
  have hlo' : (0 : ℝ) < ((c1.re.toRat - r1 : ℚ) : ℝ) := by exact_mod_cast hlo
  have hq : (m : ℝ) * ((σq ^ 2 : ℚ) : ℝ) / ((c1.re.toRat - r1 : ℚ) : ℝ) ≤
      (up 200 (m * σq ^ 2 / (c1.re.toRat - r1)) : ℚ) := by
    have := le_up 200 (m * σq ^ 2 / (c1.re.toRat - r1))
    exact_mod_cast this
  have hpos : (0 : ℝ) < (m : ℝ) * ((σq ^ 2 : ℚ) : ℝ) / ((c1.re.toRat - r1 : ℚ) : ℝ) := by positivity
  refine ⟨ha, hb, hn, ?_, hpos.trans_le hq, ?_⟩
  · have hu : (0 : ℝ) ≤ ((c0.nUB + r0 : ℚ) : ℝ) := by
      push_cast; linarith [(norm_nonneg _).trans (Cx.norm_le_nUB c0)]
    push_cast at ha ⊢
    calc a.re * ‖c.toC‖ ^ 2 ≤ (c0.nUB + r0) * ‖c.toC‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ ≤ (c0.nUB + r0) * (c.nUB : ℝ) ^ 2 := by
          push_cast at hu
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hu
  · refine le_trans ?_ hb'
    rw [div_le_iff₀ (hpos.trans_le hq)]
    rw [div_le_iff₀ hlo'] at hq
    nlinarith [hq]

/-- The facts of an accepted slot of the µ pass, for balls holding `a` (`D00`) and `b` (`D11`). -/
theorem slotD_facts {m : ℕ} (hm : 0 < m) {ℓ : CB 64} {g : CB f × CB f} {a b : ℂ}
    (h0 : g.1.Holds a) (h1 : g.2.Holds b) (hok : (slotD m ℓ g).ok = true) :
    a.re ≤ (slotD m ℓ g).u00 ∧ b.re ≤ (slotD m ℓ g).u11 ∧ ‖ℓ.c.toC‖ ≤ (slotD m ℓ g).lam ∧
      a.re * ‖ℓ.c.toC‖ ^ 2 ≤ (slotD m ℓ g).z ∧ (0 : ℝ) < (slotD m ℓ g).iw ∧
      (m : ℝ) * σ2q / (slotD m ℓ g).iw ≤ b.re :=
  slotD_factsG σ1024q (by norm_num [σ1024q]) hm h0 h1 hok

theorem foldOut_join_le : ∀ (L : ℕ) (p : Out L → NodeD) (o : Out L),
    (p o).u00 ≤ (foldOut NodeD.join L p).u00 ∧ (p o).u11 ≤ (foldOut NodeD.join L p).u11 ∧
      (p o).lam ≤ (foldOut NodeD.join L p).lam ∧ (p o).z ≤ (foldOut NodeD.join L p).z ∧
      (p o).iw ≤ (foldOut NodeD.join L p).iw
  | 0, _, _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | L + 1, p, o => by
    obtain ⟨o, b⟩ := o
    obtain ⟨h1, h2, h3, h4, h5⟩ := foldOut_join_le L
      (fun o => NodeD.join (p (o, false)) (p (o, true))) o
    cases b
    · exact ⟨(le_max_left _ _).trans h1, (le_max_left _ _).trans h2, (le_max_left _ _).trans h3,
        (le_max_left _ _).trans h4, (le_max_left _ _).trans h5⟩
    · exact ⟨(le_max_right _ _).trans h1, (le_max_right _ _).trans h2,
        (le_max_right _ _).trans h3, (le_max_right _ _).trans h4, (le_max_right _ _).trans h5⟩

/-- The check's data of a node at the leaf constant `σq`. -/
def Nd.ndG (σq : ℚ) {L : ℕ} (v : Nd f (L + 1)) : NodeD := nodeDG σq (L + 1) v.B.top v.G.top

/-- The check's data of a node. -/
def Nd.nd {L : ℕ} (v : Nd f (L + 1)) : NodeD := nodeD (L + 1) v.B.top v.G.top

/-- The per-slot facts at a node of an accepted µ pass at the leaf constant `σq > 0`. -/
theorem Nd.node_factsG {σq : ℚ} (hσq : 0 < σq) {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo)
    (hok : (v.ndG σq).ok = true) (o : Out (L + 1)) :
    (v.g00 o).re ≤ (v.ndG σq).u00 ∧ (dOf v.g00 v.g10 v.g11 o).re ≤ (v.ndG σq).u11 ∧
      ‖v.lc o‖ ≤ (v.ndG σq).lam ∧
      (v.g00 o).re * ‖v.lc o‖ ^ 2 ≤ (v.ndG σq).z ∧ (0 : ℝ) < (v.ndG σq).iw ∧
      (2 ^ (L + 1) : ℝ) * ((σq ^ 2 : ℚ) : ℝ) / (v.ndG σq).iw ≤ (dOf v.g00 v.g10 v.g11 o).re := by
  obtain ⟨_, _, hG, _⟩ := h
  obtain ⟨B, G, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩ := v
  cases B with
  | node ℓ B0 B1 =>
  cases G with
  | node g G0 G1 =>
  have hs := foldOut_join_ok (L + 1) (fun o => slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)) hok o
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := slotD_factsG σq hσq (by positivity) (hG.1 o).1 (hG.1 o).2 hs
  obtain ⟨j1, j2, j3, j4, j5⟩ := foldOut_join_le (L + 1)
    (fun o => slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)) o
  have c1 : ((slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)).u00 : ℝ) ≤ (Nd.ndG σq ⟨.node ℓ B0 B1,
      .node g G0 G1, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩).u00 := by exact_mod_cast j1
  have c2 : ((slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)).u11 : ℝ) ≤ (Nd.ndG σq ⟨.node ℓ B0 B1,
      .node g G0 G1, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩).u11 := by exact_mod_cast j2
  have c3 : ((slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)).lam : ℝ) ≤ (Nd.ndG σq ⟨.node ℓ B0 B1,
      .node g G0 G1, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩).lam := by exact_mod_cast j3
  have c4 : ((slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)).z : ℝ) ≤ (Nd.ndG σq ⟨.node ℓ B0 B1,
      .node g G0 G1, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩).z := by exact_mod_cast j4
  have c5 : ((slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)).iw : ℝ) ≤ (Nd.ndG σq ⟨.node ℓ B0 B1,
      .node g G0 G1, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩).iw := by exact_mod_cast j5
  have hσ : (0 : ℝ) ≤ ((σq ^ 2 : ℚ) : ℝ) := by positivity
  push_cast at f6
  rw [← Rat.cast_pow] at f6
  refine ⟨f1.trans c1, f2.trans c2, f3.trans c3, f4.trans c4, f5.trans_le c5,
    le_trans (div_le_div_of_nonneg_left (by positivity) f5 c5) f6⟩

/-- The per-slot facts at a node of an accepted µ pass. -/
theorem Nd.node_facts {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo) (hok : v.nd.ok = true)
    (o : Out (L + 1)) :
    (v.g00 o).re ≤ v.nd.u00 ∧ (dOf v.g00 v.g10 v.g11 o).re ≤ v.nd.u11 ∧ ‖v.lc o‖ ≤ v.nd.lam ∧
      (v.g00 o).re * ‖v.lc o‖ ^ 2 ≤ v.nd.z ∧ (0 : ℝ) < v.nd.iw ∧
      (2 ^ (L + 1) : ℝ) * σ2q / v.nd.iw ≤ (dOf v.g00 v.g10 v.g11 o).re :=
  Nd.node_factsG (σq := σ1024q) (by norm_num [σ1024q]) h hok o

/-! ## Energies through a child of the true tree -/

/-- Through the child `V` of a Gram diagonal `D`: a parent-level error `ξ` has energy at most
`Σ cₓ` when `Dₓ|ξₓ|² ≤ cₓ·2^(L+1)σ²`. -/
theorem child_sum_le {σ : ℝ} (hσ : 0 < σ) {L : ℕ} {D : Out (L + 1) → ℂ}
    (hr : ∀ x, (D x).im = 0) (hp : ∀ x, 0 < (D x).re) (hR : IsReal D) (ξ : Out (L + 1) → ℂ)
    {c : Out (L + 1) → ℝ} (hc : ∀ x, (D x).re * ‖ξ x‖ ^ 2 ≤ c x * (2 ^ (L + 1) * σ ^ 2)) :
    wnormSq (2 ^ (L + 1))
        (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).leafσ
        ((ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).toG.bwd
          (splitE ξ)) ≤ ∑ x, c x := by
  rw [W_child σ L D hr hp hR ξ]
  exact Finset.sum_le_sum fun x _ => (div_le_iff₀ (by positivity)).2 (hc x)

/-- Through the child `V` of `D ≤ W·2^(L+1)σ²`: a child-level error `η` has energy at most
`2W·pn(η)²`. -/
theorem child_pn_le {σ : ℝ} (hσ : 0 < σ) {L : ℕ} {D : Out (L + 1) → ℂ}
    (hr : ∀ x, (D x).im = 0) (hp : ∀ x, 0 < (D x).re) (hR : IsReal D) {W : ℝ}
    (hW : ∀ x, (D x).re ≤ W * (2 ^ (L + 1) * σ ^ 2)) (η : (Out L → ℂ) × (Out L → ℂ)) :
    wnormSq (2 ^ (L + 1))
        (ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).leafσ
        ((ffldl σ L (splitE D).1 (fun o => conj ((splitE D).2 o)) (splitE D).1).toG.bwd η) ≤
      2 * W * pn η ^ 2 := by
  have key := child_sum_le hσ hr hp hR (mergeP η) (c := fun x => W * ‖mergeP η x‖ ^ 2)
    fun x => by nlinarith [mul_le_mul_of_nonneg_right (hW x) (sq_nonneg ‖mergeP η x‖)]
  rw [splitE_mergeP] at key
  refine key.trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← l2_sq, l2_mergeP]
  ring

/-! ## The split error -/

/-- `pn` of the split error: `≤ 2^{L/2}(ρh + ρ) + √2δ‖t‖`. -/
theorem eSplit_pn (hw : C.word = none) (hr : C.x.rm ≠ .floor) {N : ℕ}
    (htw : twOkN C.x.rc N = true) {L : ℕ} (hL : L < N) (t : Out (L + 1) → Cx 64) :
    pn (eSplit C t) ≤ √(2 ^ L) * (√2 / 2 ^ 65 + √2 / 2 ^ 64) +
      √2 * (7072 / 10000 / 2 ^ 64) * l2 (cv t) := by
  have h1 : l2 (eSplit C t).1 ≤ √(2 ^ L) * (√2 / 2 ^ 65) := by
    have := l2_le_const _ _ (by positivity) (eSplit_fst_le C hw hr t)
    rwa [card_out, Nat.cast_pow, Nat.cast_ofNat] at this
  have h2 : l2 (eSplit C t).2 ≤ 7072 / 10000 / 2 ^ 64 *
      l2 (fun o : Out L => cv t (o, false) - cv t (o, true)) + √(2 ^ L) * (√2 / 2 ^ 64) := by
    have := l2_le_affine (eSplit C t).2 (fun o : Out L => cv t (o, false) - cv t (o, true))
      (7072 / 10000 / 2 ^ 64) (√2 / 2 ^ 64) (by positivity) (by positivity) fun o => by
        have := eSplit_snd_le C hw hr htw hL t o
        linarith
    rwa [card_out, Nat.cast_pow, Nat.cast_ofNat] at this
  have h3 := l2_sub_pair (cv t)
  have hA := l2_nonneg (eSplit C t).1
  have hB := l2_nonneg (eSplit C t).2
  calc pn (eSplit C t) ≤ l2 (eSplit C t).1 + l2 (eSplit C t).2 := by
        rw [pn, Real.sqrt_le_left (by positivity)]
        nlinarith
    _ ≤ _ := by
        have : 0 ≤ (7072 / 10000 / 2 ^ 64 : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 this]

/-! ## The offset at a node -/

include C in
/-- **The offset** `O_v`: `‖x1 − fftZ z1‖² ≤ ((1+D)(1+s))²·2^(L+1)·Y²/σlo²·iw` (the exact input
of `T1` against the FFT of its answers, through `W1_sum`, `phi_fwd` and the offset bound `Y`), at
the leaf constant `σq > 0`. -/
theorem Nd.offset_leG {σq : ℚ} (hσq : 0 < σq) {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo)
    (hok : (v.ndG σq).ok = true) (hσ : 0 < σ) (hσ2 : σ ^ 2 = ((σq ^ 2 : ℚ) : ℝ))
    (hlo : 0 < σlo) :
    l2 (v.x1 - fftZ v.z1) ^ 2 ≤
      ((1 + D) * (1 + s)) ^ 2 * 2 ^ (L + 1) * Y ^ 2 / σlo ^ 2 * (v.ndG σq).iw := by
  have h1 := h.k1 C
  have hnf := Nd.node_factsG hσq h hok
  obtain ⟨⟨_, _, _, h1r, h1p, h1R⟩, -, -, -, -, -, -, -⟩ := h
  set ξ := fftZ v.z1 - v.x1
  set u : ℕ → ℂ := fun i =>
    ((tapeOf L (v.k1 C).z0 (v.k1 C).z1).getD i 0 : ℂ) - (v.k1 C).RS.leafIns.getD i 0
  have hu : (v.k1 C).S.fwd u = splitE ξ := by
    rw [GTree.fwd_congr _ u ((v.k1 C).S.bwd (splitE ξ)) fun i hi => ?_, GTree.fwd_bwd]
    simp only [u, Nd.RS]
    rw [GTree.backward_id _ _ _ _ _ i hi, splitE_fftZ_sub]
    rfl
  have hiw : (0 : ℝ) < (v.ndG σq).iw := (hnf (o0 (L + 1))).2.2.2.2.1
  have hN : (0 : ℝ) < 2 ^ (L + 1) * σ ^ 2 := by positivity
  have hW1 := W1_sum (σ := σ) hσ.ne' (D := dOf v.g00 v.g10 v.g11) h1r h1R
    (Dlo := 2 ^ (L + 1) * σ ^ 2 / (v.ndG σq).iw) (by positivity)
    (fun x => by rw [hσ2]; exact (hnf x).2.2.2.2.2) ξ
  have hφ := GTree.phi_fwd ((v.k1 C).U σ).toG (v.k1 C).S (σt := ((v.k1 C).U σ).leafσ)
    (σs := v.w) (D := D) (s := s) (fun i hi => hlo.trans_le (h1.wmin i hi)) h1.whi h1.mu u
  rw [hu] at hφ
  have hwu : wnormSq (2 ^ (L + 1)) v.w u ≤ 2 ^ (L + 1) * (Y ^ 2 / σlo ^ 2) := by
    have := Finset.sum_le_sum (s := Finset.range (2 ^ (L + 1)))
      (f := fun i => ‖u i‖ ^ 2 / v.w i ^ 2) (g := fun _ => Y ^ 2 / σlo ^ 2) fun i hi => by
        have hi' := Finset.mem_range.1 hi
        exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h1.off i hi') 2)
          (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (h1.wmin i hi') 2)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact_mod_cast this
  have hl : l2 (v.x1 - fftZ v.z1) ^ 2 = ∑ x, ‖ξ x‖ ^ 2 := by
    rw [l2_sq]
    exact Finset.sum_congr rfl fun x _ => by rw [← norm_neg]; simp only [ξ, Pi.sub_apply, neg_sub]
  rw [hl]
  refine hW1.trans ?_
  rw [div_div_cancel₀ hN.ne']
  have hφ0 : 0 ≤ ((1 + D) * (1 + s)) ^ 2 := sq_nonneg _
  calc (v.ndG σq).iw *
        wnormSq (2 ^ (L + 1)) ((v.k1 C).U σ).leafσ (((v.k1 C).U σ).toG.bwd (splitE ξ))
      ≤ (v.ndG σq).iw * (((1 + D) * (1 + s)) ^ 2 * (2 ^ (L + 1) * (Y ^ 2 / σlo ^ 2))) :=
        mul_le_mul_of_nonneg_left (hφ.trans (mul_le_mul_of_nonneg_left hwu hφ0)) hiw.le
    _ = _ := by ring

include C in
/-- **The offset** `O_v`: `‖x1 − fftZ z1‖² ≤ ((1+D)(1+s))²·2^(L+1)·Y²/σlo²·iw` (the exact input
of `T1` against the FFT of its answers, through `W1_sum`, `phi_fwd` and the offset bound `Y`). -/
theorem Nd.offset_le {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo) (hok : v.nd.ok = true)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = σ2q) (hlo : 0 < σlo) :
    l2 (v.x1 - fftZ v.z1) ^ 2 ≤
      ((1 + D) * (1 + s)) ^ 2 * 2 ^ (L + 1) * Y ^ 2 / σlo ^ 2 * v.nd.iw :=
  Nd.offset_leG C (σq := σ1024q) (by norm_num [σ1024q]) h hok hσ hσ2 hlo

/-! ## The energy of a node's local errors -/

theorem sqrt_two_mul_mul_sqrt_pow (W : ℝ) (hW : 0 ≤ W) (L : ℕ) :
    √(2 * W) * √(2 ^ L) = √(W * 2 ^ (L + 1)) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

theorem sqrt_two_mul_mul_sqrt_two (W : ℝ) (hW : 0 ≤ W) : √(2 * W) * √2 = 2 * √W := by
  rw [← Real.sqrt_mul (by positivity), show 2 * W * 2 = 2 ^ 2 * W by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **The local errors of a node**: against the stored weights,
`‖layE0‖ ≤ κ(2√Wδ‖(x̄1, x̄0′)‖ + √2·√(W·2^(L+1))(ρh + ρ) + √(W0·2^(L+1))ρ + √Z‖ε^m‖)`, for
`W`, `W0`, `Z` bounding `D00`, `D11`, `D00·|ℓ̃|²` over `2^(L+1)σ²` slot by slot. -/
theorem Nd.layer_le (hw : C.word = none) (hr : C.x.rm ≠ .floor) {N0 : ℕ}
    (htw : twOkN C.x.rc N0 = true) {L : ℕ} (hL : L < N0) {v : Nd f (L + 1)}
    (h : v.Inv σ D s Y σlo) (hσ : 0 < σ) (hD : D < 1) (hs1 : s < 1) {W W0 Z : ℝ}
    (hW : ∀ o, (v.g00 o).re ≤ W * (2 ^ (L + 1) * σ ^ 2) ∧
      (dOf v.g00 v.g10 v.g11 o).re ≤ W * (2 ^ (L + 1) * σ ^ 2))
    (hW0 : ∀ o, (v.g00 o).re ≤ W0 * (2 ^ (L + 1) * σ ^ 2))
    (hZ : ∀ o, (v.g00 o).re * ‖v.lc o‖ ^ 2 ≤ Z * (2 ^ (L + 1) * σ ^ 2)) :
    √(wnormSq (2 ^ (L + 1 + 1)) v.w (v.layE0 C)) ≤ ((1 - D) * (1 - s))⁻¹ *
      (2 * √W * (7072 / 10000 / 2 ^ 64) * √(l2 (cv v.xb1) ^ 2 + l2 (cv (v.xu C)) ^ 2) +
        √2 * (√(W * 2 ^ (L + 1)) * (√2 / 2 ^ 65 + √2 / 2 ^ 64)) +
        √(W0 * 2 ^ (L + 1)) * (√2 / 2 ^ 64) + √Z * l2 (v.em C)) := by
  have hk1 := h.k1 C
  have hk0 := h.k0 C
  obtain ⟨⟨h0r, h0p, h0R, h1r, h1p, h1R⟩, -, -, -, -, -, -, -⟩ := h
  have hp1 := eSplit_pn C hw hr htw hL v.xb1
  have hp0 := eSplit_pn C hw hr htw hL (v.xu C)
  have hUx := eUpd_le C hw hr v.xb0 v.xb1 (fftW C (L + 1) v.z1) fun o => (v.B.top o).c
  set ρ : ℝ := √2 / 2 ^ 64
  set ρh : ℝ := √2 / 2 ^ 65
  set δ : ℝ := 7072 / 10000 / 2 ^ 64
  set κ := ((1 - D) * (1 - s))⁻¹
  have hκ : 0 ≤ κ := inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have hNσ : (0 : ℝ) < 2 ^ (L + 1) * σ ^ 2 := by positivity
  have hWp : 0 ≤ W :=
    (pos_of_mul_pos_left ((h0p (o0 (L + 1))).trans_le (hW (o0 (L + 1))).1) hNσ.le).le
  have hW0p : 0 ≤ W0 :=
    (pos_of_mul_pos_left ((h0p (o0 (L + 1))).trans_le (hW0 (o0 (L + 1)))) hNσ.le).le
  have hZp : 0 ≤ Z := nonneg_of_mul_nonneg_left ((mul_nonneg (h0p (o0 (L + 1))).le
    (sq_nonneg ‖v.lc (o0 (L + 1))‖)).trans (hZ (o0 (L + 1)))) hNσ
  set es1 := eSplit C v.xb1
  set es0 := eSplit C (v.xu C)
  set eU := eUpd C v.xb0 v.xb1 (fftW C (L + 1) v.z1) fun o => (v.B.top o).c
  set eM : Out (L + 1) → ℂ := fun o => v.em C o * v.lc o
  set w0 : ℕ → ℝ := fun i => v.w (i + 2 ^ (L + 1))
  have hblk : v.layE0 C = fun i => if i < 2 ^ (L + 1) then (v.k1 C).S.bwd es1 i
      else (v.k0 C).S.bwd (splitE (eU - eM) + es0) (i - 2 ^ (L + 1)) := rfl
  rw [hblk, show 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) by ring, wnormSq_blocks]
  have hσt1 : ∀ i < 2 ^ (L + 1), 0 < ((v.k1 C).U σ).leafσ i :=
    fun i _ => ffldl_leafσ_pos hσ L _ _ _ hk1.gram i
  have hσt0 : ∀ i < 2 ^ (L + 1), 0 < ((v.k0 C).U σ).leafσ i :=
    fun i _ => ffldl_leafσ_pos hσ L _ _ _ hk0.gram i
  have kap1 := fun η =>
    GTree.kappa_back ((v.k1 C).U σ).toG (v.k1 C).S hσt1 hk1.wlo hD hk1.mu hs1 η
  have kap0 := fun η =>
    GTree.kappa_back ((v.k0 C).U σ).toG (v.k0 C).S hσt0 hk0.wlo hD hk0.mu hs1 η
  have hE1 : √(wnormSq (2 ^ (L + 1)) v.w ((v.k1 C).S.bwd es1)) ≤ κ * (√(2 * W) * pn es1) := by
    have := (kap1 es1).trans (mul_le_mul_of_nonneg_left
      (child_pn_le hσ h1r h1p h1R (fun o => (hW o).2) es1) (sq_nonneg κ))
    refine (Real.sqrt_le_sqrt this).trans (le_of_eq ?_)
    rw [show κ ^ 2 * (2 * W * pn es1 ^ 2) = (κ * (√(2 * W) * pn es1)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)],
      Real.sqrt_sq (mul_nonneg hκ (mul_nonneg (Real.sqrt_nonneg _) (pn_nonneg es1)))]
  have hsplit : (v.k0 C).S.bwd (splitE (eU - eM) + es0) =
      ((v.k0 C).S.bwd (splitE eU) + (v.k0 C).S.bwd (splitE (-eM))) + (v.k0 C).S.bwd es0 := by
    funext i
    rw [sub_eq_add_neg, splitE_add_prod, GTree.bwd_add, GTree.bwd_add]
    rfl
  have kapS : ∀ X : (Out L → ℂ) × (Out L → ℂ), ∀ B : ℝ,
      wnormSq (2 ^ (L + 1)) ((v.k0 C).U σ).leafσ (((v.k0 C).U σ).toG.bwd X) ≤ B ^ 2 → 0 ≤ B →
      √(wnormSq (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd X)) ≤ κ * B := by
    intro X B hB hB0
    refine (Real.sqrt_le_sqrt ((kap0 X).trans (mul_le_mul_of_nonneg_left hB (sq_nonneg κ)))).trans
      (le_of_eq ?_)
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hκ hB0)]
  have hU : √(wnormSq (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd (splitE eU))) ≤
      κ * (√(W0 * 2 ^ (L + 1)) * ρ) := by
    refine kapS _ _ ((child_sum_le hσ h0r h0p h0R eU (c := fun _ => W0 * ρ ^ 2)
      fun x => ?_).trans (le_of_eq ?_)) (by positivity)
    · have h2 := pow_le_pow_left₀ (norm_nonneg _) (hUx x) 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (h0p x).le, mul_le_mul_of_nonneg_right (hW0 x)
        (sq_nonneg ρ)]
    · rw [Finset.sum_const, Finset.card_univ, card_out, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (by positivity)]
      push_cast
      ring
  have hM : √(wnormSq (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd (splitE (-eM)))) ≤
      κ * (√Z * l2 (v.em C)) := by
    refine kapS _ _ ((child_sum_le hσ h0r h0p h0R (-eM) (c := fun x => Z * ‖v.em C x‖ ^ 2)
      fun x => ?_).trans (le_of_eq ?_)) (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _))
    · simp only [eM, Pi.neg_apply, norm_neg, norm_mul, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right (hZ x) (sq_nonneg ‖v.em C x‖)]
    · rw [← Finset.mul_sum, ← l2_sq, mul_pow, Real.sq_sqrt hZp]
  have hS0 : √(wnormSq (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd es0)) ≤ κ * (√(2 * W) * pn es0) := by
    refine kapS _ _ ((child_pn_le hσ h0r h0p h0R (fun o => (hW o).1) es0).trans (le_of_eq ?_))
      (mul_nonneg (Real.sqrt_nonneg _) (pn_nonneg es0))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hE0 : √(wnormSq (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd (splitE (eU - eM) + es0))) ≤
      κ * (√(W0 * 2 ^ (L + 1)) * ρ + √Z * l2 (v.em C) + √(2 * W) * pn es0) := by
    rw [hsplit]
    refine (sqrt_wnormSq_add_le _ _ _ _).trans ?_
    have := sqrt_wnormSq_add_le (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd (splitE eU))
      ((v.k0 C).S.bwd (splitE (-eM)))
    nlinarith [hU, hM, hS0]
  have i1 := sqrt_two_mul_mul_sqrt_pow W hWp L
  have i2 := sqrt_two_mul_mul_sqrt_two W hWp
  have hs2W : 0 ≤ √(2 * W) := Real.sqrt_nonneg _
  set P1 := l2 (cv v.xb1)
  set P0 := l2 (cv (v.xu C))
  set c1 := √(W * 2 ^ (L + 1)) * (ρh + ρ)
  set cc := √(W0 * 2 ^ (L + 1)) * ρ
  set ee := √Z * l2 (v.em C)
  have ha1 : √(2 * W) * pn es1 ≤ 2 * √W * δ * P1 + c1 := by
    have := mul_le_mul_of_nonneg_left hp1 hs2W
    have e : √(2 * W) * (√(2 ^ L) * (ρh + ρ) + √2 * δ * P1) = 2 * √W * δ * P1 + c1 := by
      linear_combination (ρh + ρ) * i1 + δ * P1 * i2
    linarith
  have ha0 : √(2 * W) * pn es0 ≤ 2 * √W * δ * P0 + c1 := by
    have := mul_le_mul_of_nonneg_left hp0 hs2W
    have e : √(2 * W) * (√(2 ^ L) * (ρh + ρ) + √2 * δ * P0) = 2 * √W * δ * P0 + c1 := by
      linear_combination (ρh + ρ) * i1 + δ * P0 * i2
    linarith
  have hc1 : 0 ≤ c1 := by positivity
  have hcc : 0 ≤ cc := by positivity
  have hee : 0 ≤ ee := mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _)
  have hA1 : √(wnormSq (2 ^ (L + 1)) v.w ((v.k1 C).S.bwd es1)) ≤ κ * (2 * √W * δ * P1 + c1) :=
    hE1.trans (mul_le_mul_of_nonneg_left ha1 hκ)
  have hA0 : √(wnormSq (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd (splitE (eU - eM) + es0))) ≤
      κ * (2 * √W * δ * P0 + (c1 + (cc + ee))) := by
    refine hE0.trans (mul_le_mul_of_nonneg_left ?_ hκ)
    linarith
  have m1 := mink2 (2 * √W * δ * P1) c1 (2 * √W * δ * P0) (c1 + (cc + ee))
  have m2 := mink2 c1 0 c1 (cc + ee)
  simp only [add_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (add_nonneg hcc hee)] at m2
  have e1 : √((2 * √W * δ * P1) ^ 2 + (2 * √W * δ * P0) ^ 2) =
      2 * √W * δ * √(P1 ^ 2 + P0 ^ 2) := by
    rw [show (2 * √W * δ * P1) ^ 2 + (2 * √W * δ * P0) ^ 2 =
      (2 * √W * δ) ^ 2 * (P1 ^ 2 + P0 ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have e2 : √(c1 ^ 2 + c1 ^ 2) = √2 * c1 := by
    rw [show c1 ^ 2 + c1 ^ 2 = 2 * c1 ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hc1]
  rw [e1] at m1
  rw [e2] at m2
  set X1 := √(wnormSq (2 ^ (L + 1)) v.w ((v.k1 C).S.bwd es1))
  set X0 := √(wnormSq (2 ^ (L + 1)) w0 ((v.k0 C).S.bwd (splitE (eU - eM) + es0)))
  have hX1 : 0 ≤ X1 := Real.sqrt_nonneg _
  have hX0 : 0 ≤ X0 := Real.sqrt_nonneg _
  rw [← Real.sq_sqrt (wnormSq_nonneg _ v.w _), ← Real.sq_sqrt (wnormSq_nonneg _ w0 _)]
  calc √(X1 ^ 2 + X0 ^ 2) ≤ √((κ * (2 * √W * δ * P1 + c1)) ^ 2 +
        (κ * (2 * √W * δ * P0 + (c1 + (cc + ee)))) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hX1 hA1 2) (pow_le_pow_left₀ hX0 hA0 2))
    _ = κ * √((2 * √W * δ * P1 + c1) ^ 2 + (2 * √W * δ * P0 + (c1 + (cc + ee))) ^ 2) := by
        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ]
    _ ≤ κ * (2 * √W * δ * √(P1 ^ 2 + P0 ^ 2) + √2 * c1 + cc + ee) := by
        refine mul_le_mul_of_nonneg_left ?_ hκ
        linarith

/-! ## Operands at a node -/

theorem Nd.lc_leG {σq : ℚ} (hσq : 0 < σq) {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo)
    (hok : (v.ndG σq).ok = true) (o : Out (L + 1)) : ‖v.lc o‖ ≤ (v.ndG σq).lam :=
  (Nd.node_factsG hσq h hok o).2.2.1

theorem Nd.lam_nonnegG {σq : ℚ} (hσq : 0 < σq) {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo)
    (hok : (v.ndG σq).ok = true) : (0 : ℝ) ≤ (v.ndG σq).lam :=
  (norm_nonneg _).trans (Nd.lc_leG hσq h hok (o0 (L + 1)))

/-- The exact `T0` input: `‖x0′‖ ≤ ‖x0‖ + Λ‖x1 − fftZ z1‖` (leaf constant `σq > 0`). -/
theorem Nd.eu_leG {σq : ℚ} (hσq : 0 < σq) {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo)
    (hok : (v.ndG σq).ok = true) :
    l2 v.eu ≤ l2 v.x0 + (v.ndG σq).lam * l2 (v.x1 - fftZ v.z1) := by
  have e : v.eu = v.x0 + fun o => v.lc o * (v.x1 - fftZ v.z1) o := by
    funext o; simp only [Nd.eu, upd, Pi.add_apply, Pi.sub_apply]; ring
  rw [e]
  have hm := l2_mul_le v.lc (v.x1 - fftZ v.z1) _ (Nd.lam_nonnegG hσq h hok) (Nd.lc_leG hσq h hok)
  have ha := l2_add_le v.x0 fun o => v.lc o * (v.x1 - fftZ v.z1) o
  linarith

/-- The executable `T0` input against the exact one:
`‖x̄0′ − x0′‖ ≤ ‖Δ0‖ + Λ(‖Δ1‖ + ‖ε^m‖) + 2^{(L+1)/2}ρ` (leaf constant `σq > 0`). -/
theorem Nd.xu_eu_leG (hw : C.word = none) (hr : C.x.rm ≠ .floor) {σq : ℚ} (hσq : 0 < σq) {L : ℕ}
    {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo) (hok : (v.ndG σq).ok = true) :
    l2 (cv (v.xu C) - v.eu) ≤ l2 (cv v.xb0 - v.x0) +
      (v.ndG σq).lam * (l2 (cv v.xb1 - v.x1) + l2 (v.em C)) + √(2 ^ (L + 1)) * (√2 / 2 ^ 64) := by
  have e : cv (v.xu C) - v.eu =
      ((cv v.xb0 - v.x0) + fun o => v.lc o * ((cv v.xb1 - v.x1) o - v.em C o)) +
        eUpd C v.xb0 v.xb1 (fftW C (L + 1) v.z1) (fun o => (v.B.top o).c) := by
    funext o
    simp only [Nd.xu, Nd.eu, Nd.em, Nd.lc, eUpd, upd, cv, Pi.sub_apply, Pi.add_apply]
    ring
  have hU := l2_le_const _ _ (by positivity)
    (eUpd_le C hw hr v.xb0 v.xb1 (fftW C (L + 1) v.z1) fun o => (v.B.top o).c)
  rw [card_out, Nat.cast_pow, Nat.cast_ofNat] at hU
  have hl := Nd.lam_nonnegG hσq h hok
  have hm : l2 (fun o => v.lc o * ((cv v.xb1 - v.x1) o - v.em C o)) ≤
      (v.ndG σq).lam * (l2 (cv v.xb1 - v.x1) + l2 (v.em C)) := by
    refine (l2_mul_le _ (cv v.xb1 - v.x1 - v.em C) _ hl (Nd.lc_leG hσq h hok)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hl
    have := l2_add_le (cv v.xb1 - v.x1) (-v.em C)
    rw [← sub_eq_add_neg, show l2 (-v.em C) = l2 (v.em C) by
      simp only [l2, Pi.neg_apply, norm_neg]] at this
    exact this
  rw [e]
  linarith [l2_add_le ((cv v.xb0 - v.x0) + fun o => v.lc o * ((cv v.xb1 - v.x1) o - v.em C o))
    (eUpd C v.xb0 v.xb1 (fftW C (L + 1) v.z1) fun o => (v.B.top o).c),
    l2_add_le (cv v.xb0 - v.x0) fun o => v.lc o * ((cv v.xb1 - v.x1) o - v.em C o)]

theorem Nd.lc_le {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo) (hok : v.nd.ok = true)
    (o : Out (L + 1)) : ‖v.lc o‖ ≤ v.nd.lam :=
  Nd.lc_leG (σq := σ1024q) (by norm_num [σ1024q]) h hok o

theorem Nd.lam_nonneg {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo)
    (hok : v.nd.ok = true) : (0 : ℝ) ≤ v.nd.lam :=
  Nd.lam_nonnegG (σq := σ1024q) (by norm_num [σ1024q]) h hok

/-- The exact `T0` input: `‖x0′‖ ≤ ‖x0‖ + Λ‖x1 − fftZ z1‖`. -/
theorem Nd.eu_le {L : ℕ} {v : Nd f (L + 1)} (h : v.Inv σ D s Y σlo) (hok : v.nd.ok = true) :
    l2 v.eu ≤ l2 v.x0 + v.nd.lam * l2 (v.x1 - fftZ v.z1) :=
  Nd.eu_leG (σq := σ1024q) (by norm_num [σ1024q]) h hok

/-- The executable `T0` input against the exact one:
`‖x̄0′ − x0′‖ ≤ ‖Δ0‖ + Λ(‖Δ1‖ + ‖ε^m‖) + 2^{(L+1)/2}ρ`. -/
theorem Nd.xu_eu_le (hw : C.word = none) (hr : C.x.rm ≠ .floor) {L : ℕ} {v : Nd f (L + 1)}
    (h : v.Inv σ D s Y σlo) (hok : v.nd.ok = true) :
    l2 (cv (v.xu C) - v.eu) ≤ l2 (cv v.xb0 - v.x0) +
      v.nd.lam * (l2 (cv v.xb1 - v.x1) + l2 (v.em C)) + √(2 ^ (L + 1)) * (√2 / 2 ^ 64) :=
  Nd.xu_eu_leG C hw hr (σq := σ1024q) (by norm_num [σ1024q]) h hok

/-- The input errors of the children. -/
theorem Nd.dl_k1 {L : ℕ} (v : Nd f (L + 1)) :
    (v.k1 C).dl = splitE (cv v.xb1 - v.x1) + eSplit C v.xb1 :=
  splitE_cv_sub C v.xb1 v.x1

theorem Nd.dl_k0 {L : ℕ} (v : Nd f (L + 1)) :
    (v.k0 C).dl = splitE (cv (v.xu C) - v.eu) + eSplit C (v.xu C) :=
  splitE_cv_sub C (v.xu C) v.eu

theorem Nd.pn_x_k1 {L : ℕ} (v : Nd f (L + 1)) :
    pn ((v.k1 C).x0, (v.k1 C).x1) ^ 2 = l2 v.x1 ^ 2 / 2 := by
  rw [pn, Real.sq_sqrt (by positivity)]
  exact l2_splitE_sq v.x1

theorem Nd.pn_x_k0 {L : ℕ} (v : Nd f (L + 1)) :
    pn ((v.k0 C).x0, (v.k0 C).x1) ^ 2 = l2 v.eu ^ 2 / 2 := by
  rw [pn, Real.sq_sqrt (by positivity)]
  exact l2_splitE_sq v.eu

/-! ## Forests -/

/-- The children of a forest, in call order: `2p` the `T1` child of node `p`, `2p+1` its `T0`
child. -/
noncomputable def kids {L : ℕ} (F : ℕ → Nd f (L + 1)) : ℕ → Nd f L :=
  fun q => if q % 2 = 0 then (F (q / 2)).k1 C else (F (q / 2)).k0 C

theorem kids_two_mul {L : ℕ} (F : ℕ → Nd f (L + 1)) (p : ℕ) : kids C F (2 * p) = (F p).k1 C := by
  simp [kids]

theorem kids_two_mul_add_one {L : ℕ} (F : ℕ → Nd f (L + 1)) (p : ℕ) :
    kids C F (2 * p + 1) = (F p).k0 C := by
  simp only [kids, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte]
  congr 2
  omega

theorem sum_kids {M : Type*} [AddCommMonoid M] {L : ℕ} (F : ℕ → Nd f (L + 1)) (n : ℕ)
    (g : Nd f L → M) :
    ∑ q ∈ Finset.range (2 * n), g (kids C F q) =
      ∑ p ∈ Finset.range n, (g ((F p).k1 C) + g ((F p).k0 C)) := by
  rw [sum_range_two_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [kids_two_mul, kids_two_mul_add_one]

/-- Two forests side by side. -/
def app {X : Type*} (n : ℕ) (F G : ℕ → X) : ℕ → X := fun q => if q < n then F q else G (q - n)

theorem kids_app {L : ℕ} (n : ℕ) (F G : ℕ → Nd f (L + 1)) :
    kids C (app n F G) = app (2 * n) (kids C F) (kids C G) := by
  funext q
  simp only [kids, app]
  by_cases hq : q < 2 * n
  · simp only [show q / 2 < n by omega, hq, ↓reduceIte]
  · simp only [show ¬ q / 2 < n by omega, hq, ↓reduceIte,
      show (q - 2 * n) % 2 = q % 2 by omega, show (q - 2 * n) / 2 = q / 2 - n by omega]

/-- **The check's node data dominate a forest** (leaf constant `σq`): at every depth, every node's
accepted-slot data are at most the depth's entry (`u00`, `u11`, `lam`, `z`), its `iw`, `liw` sum
to at most the entry's, and the entry's `ok` gives every node's. -/
def DomFG (σq : ℚ) : {L : ℕ} → ℕ → (ℕ → Nd f L) → List NodeD → Prop
  | 0, _, _, _ => True
  | _ + 1, _, _, [] => False
  | _ + 1, n, F, v :: vs =>
    (∀ p < n, (v.ok = true → ((F p).ndG σq).ok = true) ∧ ((F p).ndG σq).u00 ≤ v.u00 ∧
      ((F p).ndG σq).u11 ≤ v.u11 ∧ ((F p).ndG σq).lam ≤ v.lam ∧ ((F p).ndG σq).z ≤ v.z) ∧
    (∑ p ∈ Finset.range n, (((F p).ndG σq).iw : ℝ)) ≤ v.iw ∧
    (∑ p ∈ Finset.range n, (((F p).ndG σq).liw : ℝ)) ≤ v.liw ∧ DomFG σq (2 * n) (kids C F) vs

theorem DomFG.congr (σq : ℚ) : ∀ {L : ℕ} {n : ℕ} {F G : ℕ → Nd f L} {vs : List NodeD},
    (∀ p < n, F p = G p) → DomFG C σq n F vs → DomFG C σq n G vs
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, [], _, h => h
  | _ + 1, n, F, G, v :: vs, hFG, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨fun p hp => hFG p hp ▸ h1 p hp, ?_, ?_, DomFG.congr σq (fun q hq => ?_) h4⟩
    · exact (le_of_eq (Finset.sum_congr rfl fun p hp => by
        rw [hFG p (Finset.mem_range.1 hp)])).trans h2
    · exact (le_of_eq (Finset.sum_congr rfl fun p hp => by
        rw [hFG p (Finset.mem_range.1 hp)])).trans h3
    · simp only [kids, hFG (q / 2) (by omega)]

theorem DomFG.app (σq : ℚ) : ∀ {L : ℕ} {n : ℕ} {F G : ℕ → Nd f L} {vs ws : List NodeD},
    DomFG C σq n F vs → DomFG C σq n G ws →
      DomFG C σq (2 * n) (Exec.app n F G) (List.zipWith NodeD.add ws vs)
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, [], _, h, _ => h.elim
  | _ + 1, _, _, _, _ :: _, [], _, h => h.elim
  | L + 1, n, F, G, v :: vs, w :: ws, ⟨f1, f2, f3, f4⟩, ⟨g1, g2, g3, g4⟩ => by
    refine ⟨fun p hp => ?_, ?_, ?_, ?_⟩
    · simp only [Exec.app, NodeD.add, Bool.and_eq_true]
      split_ifs with h
      · obtain ⟨a1, a2, a3, a4, a5⟩ := f1 p h
        exact ⟨fun h' => a1 h'.2, le_max_of_le_right a2, le_max_of_le_right a3,
          le_max_of_le_right a4, le_max_of_le_right a5⟩
      · obtain ⟨a1, a2, a3, a4, a5⟩ := g1 (p - n) (by omega)
        exact ⟨fun h' => a1 h'.1, le_max_of_le_left a2, le_max_of_le_left a3,
          le_max_of_le_left a4, le_max_of_le_left a5⟩
    · have e1 : ∑ x ∈ Finset.range n, (((Exec.app n F G x).ndG σq).iw : ℝ) =
          ∑ x ∈ Finset.range n, (((F x).ndG σq).iw : ℝ) :=
        Finset.sum_congr rfl fun x hx => by simp only [Exec.app, Finset.mem_range.1 hx, ↓reduceIte]
      have e2 : ∑ x ∈ Finset.range n, (((Exec.app n F G (n + x)).ndG σq).iw : ℝ) =
          ∑ x ∈ Finset.range n, (((G x).ndG σq).iw : ℝ) :=
        Finset.sum_congr rfl fun x _ => by
          simp only [Exec.app, show ¬ n + x < n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [two_mul, Finset.sum_range_add, e1, e2]
      simp only [NodeD.add, Rat.cast_add]
      linarith
    · have e1 : ∑ x ∈ Finset.range n, (((Exec.app n F G x).ndG σq).liw : ℝ) =
          ∑ x ∈ Finset.range n, (((F x).ndG σq).liw : ℝ) :=
        Finset.sum_congr rfl fun x hx => by simp only [Exec.app, Finset.mem_range.1 hx, ↓reduceIte]
      have e2 : ∑ x ∈ Finset.range n, (((Exec.app n F G (n + x)).ndG σq).liw : ℝ) =
          ∑ x ∈ Finset.range n, (((G x).ndG σq).liw : ℝ) :=
        Finset.sum_congr rfl fun x _ => by
          simp only [Exec.app, show ¬ n + x < n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [two_mul, Finset.sum_range_add, e1, e2]
      simp only [NodeD.add, Rat.cast_add]
      linarith
    · rw [kids_app]
      exact DomFG.app σq f4 g4

/-- **The µ pass dominates every forest of a tree** (leaf constant `σq`): `muPassG σq` of a node's
balls dominates the forest of that one node. -/
theorem domF_rootG (σq : ℚ) :
    ∀ {L : ℕ} (r : Nd f L), DomFG C σq 1 (fun _ => r) (muPassG σq r.B r.G)
  | 0, r => trivial
  | L + 1, r => by
    obtain ⟨B, G, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩ := r
    cases B with
    | node ℓ B0 B1 =>
    cases G with
    | node g G0 G1 =>
    refine ⟨fun p _ => ⟨id, le_rfl, le_rfl, le_rfl, le_rfl⟩,
      by simp only [Finset.sum_range_one]; exact le_rfl,
      by simp only [Finset.sum_range_one]; exact le_rfl, ?_⟩
    have h := DomFG.app C σq
      (domF_rootG σq (Nd.k1 C ⟨.node ℓ B0 B1, .node g G0 G1, g00, g10, g11, xb0, xb1, x0, x1, z0,
        z1, w⟩))
      (domF_rootG σq (Nd.k0 C ⟨.node ℓ B0 B1, .node g G0 G1, g00, g10, g11, xb0, xb1, x0, x1, z0,
        z1, w⟩))
    refine DomFG.congr C σq (fun q hq => ?_) h
    simp only [Exec.app, kids]
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> rfl

/-- **The check's node data dominate a forest**: at every depth, every node's accepted-slot
data are at most the depth's entry (`u00`, `u11`, `lam`, `z`), its `iw`, `liw` sum to at most
the entry's, and the entry's `ok` gives every node's. -/
def DomF : {L : ℕ} → ℕ → (ℕ → Nd f L) → List NodeD → Prop
  | 0, _, _, _ => True
  | _ + 1, _, _, [] => False
  | _ + 1, n, F, v :: vs =>
    (∀ p < n, (v.ok = true → (F p).nd.ok = true) ∧ (F p).nd.u00 ≤ v.u00 ∧
      (F p).nd.u11 ≤ v.u11 ∧ (F p).nd.lam ≤ v.lam ∧ (F p).nd.z ≤ v.z) ∧
    (∑ p ∈ Finset.range n, ((F p).nd.iw : ℝ)) ≤ v.iw ∧
    (∑ p ∈ Finset.range n, ((F p).nd.liw : ℝ)) ≤ v.liw ∧ DomF (2 * n) (kids C F) vs

theorem domF_eqG : ∀ {L : ℕ} {n : ℕ} {F : ℕ → Nd f L} {vs : List NodeD},
    DomF C n F vs = DomFG C σ1024q n F vs
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => rfl
  | _ + 1, n, F, v :: vs => by
    simp only [DomF, DomFG]
    rw [domF_eqG]
    rfl

theorem DomF.congr : ∀ {L : ℕ} {n : ℕ} {F G : ℕ → Nd f L} {vs : List NodeD},
    (∀ p < n, F p = G p) → DomF C n F vs → DomF C n G vs := by
  intro L n F G vs hFG h
  rw [domF_eqG] at h ⊢
  exact DomFG.congr C σ1024q hFG h

theorem DomF.app : ∀ {L : ℕ} {n : ℕ} {F G : ℕ → Nd f L} {vs ws : List NodeD},
    DomF C n F vs → DomF C n G ws →
      DomF C (2 * n) (Exec.app n F G) (List.zipWith NodeD.add ws vs) := by
  intro L n F G vs ws h1 h2
  rw [domF_eqG] at h1 h2 ⊢
  exact DomFG.app C σ1024q h1 h2

/-- **The µ pass dominates every forest of a tree**: `muPass` of a node's balls dominates the
forest of that one node. -/
theorem domF_root : ∀ {L : ℕ} (r : Nd f L), DomF C 1 (fun _ => r) (muPass r.B r.G) := by
  intro L r
  rw [domF_eqG, muPass_eqG]
  exact domF_rootG C σ1024q r

/-! ## The arithmetic of one depth -/

/-- The operand recursion of one depth, on reals: from the per-node relations, the sums of
the children's exact inputs, the merge errors, the executable input errors and operands. -/
theorem depth_arith (n : ℕ) {X1 x0n Off U M D0 D1 Dp XB1 XU lam iw liw : ℕ → ℝ}
    {cO a b c Λ E T1 Δ IW LIW : ℝ} (hcO : 0 ≤ cO) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hΛ : 0 ≤ Λ)
    (h0 : ∀ p ∈ Finset.range n, 0 ≤ X1 p ∧ 0 ≤ x0n p ∧ 0 ≤ Off p ∧ 0 ≤ U p ∧ 0 ≤ M p ∧
      0 ≤ D0 p ∧ 0 ≤ D1 p ∧ 0 ≤ Dp p ∧ 0 ≤ XB1 p ∧ 0 ≤ XU p ∧ 0 ≤ lam p ∧ lam p ≤ Λ)
    (hOff : ∀ p ∈ Finset.range n, Off p ^ 2 ≤ cO * iw p)
    (hliw : ∀ p ∈ Finset.range n, lam p ^ 2 * iw p ≤ liw p)
    (hU : ∀ p ∈ Finset.range n, U p ≤ x0n p + lam p * Off p)
    (hM : ∀ p ∈ Finset.range n, M p ≤ a * (X1 p + Off p) + b)
    (hDp : ∀ p ∈ Finset.range n, Dp p ≤ D0 p + lam p * (D1 p + M p) + c)
    (hXB1 : ∀ p ∈ Finset.range n, XB1 p ≤ X1 p + D1 p)
    (hXU : ∀ p ∈ Finset.range n, XU p ≤ U p + Dp p)
    (hE : ∑ p ∈ Finset.range n, (x0n p ^ 2 + X1 p ^ 2) ≤ E)
    (hT : ∑ p ∈ Finset.range n, X1 p ^ 2 ≤ T1)
    (hΔ : √(∑ p ∈ Finset.range n, (D0 p ^ 2 + D1 p ^ 2)) ≤ Δ)
    (hIW : ∑ p ∈ Finset.range n, iw p ≤ IW) (hLIW : ∑ p ∈ Finset.range n, liw p ≤ LIW) :
    √(∑ p ∈ Finset.range n, (X1 p ^ 2 + U p ^ 2)) ≤ √E + √(cO * LIW) ∧
      √(∑ p ∈ Finset.range n, M p ^ 2) ≤ a * (√T1 + √(cO * IW)) + √n * b ∧
      √(∑ p ∈ Finset.range n, (D1 p ^ 2 + Dp p ^ 2)) ≤
        (2 + Λ) * Δ + Λ * √(∑ p ∈ Finset.range n, M p ^ 2) + √n * c ∧
      √(∑ p ∈ Finset.range n, (XB1 p ^ 2 + XU p ^ 2)) ≤
        √(∑ p ∈ Finset.range n, (X1 p ^ 2 + U p ^ 2)) +
          √(∑ p ∈ Finset.range n, (D1 p ^ 2 + Dp p ^ 2)) := by
  have sq := fun (f : ℕ → ℝ) (hf : ∀ p ∈ Finset.range n, 0 ≤ f p) =>
    (Finset.sum_congr rfl fun p hp => (Real.sq_sqrt (hf p hp)).symm :
      ∑ p ∈ Finset.range n, f p = ∑ p ∈ Finset.range n, √(f p) ^ 2)
  have hOffS : √(∑ p ∈ Finset.range n, Off p ^ 2) ≤ √(cO * IW) :=
    Real.sqrt_le_sqrt ((Finset.sum_le_sum hOff).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hIW hcO))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq (fun p => X1 p ^ 2 + U p ^ 2) fun p _ => by positivity]
    refine (sqrt_sum_sq_le_of _ (f := fun p => √(x0n p ^ 2 + X1 p ^ 2))
      (g := fun p => lam p * Off p) fun p hp => ⟨Real.sqrt_nonneg _, ?_⟩).trans
      (add_le_add ?_ ?_)
    · obtain ⟨g1, g2, g3, g4, -, -, -, -, -, -, g11, -⟩ := h0 p hp
      have := mink2 (X1 p) 0 (x0n p) (lam p * Off p)
      simp only [add_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (mul_nonneg g11 g3)] at this
      refine le_trans (Real.sqrt_le_sqrt ?_) (this.trans (by rw [add_comm (x0n p ^ 2)]))
      nlinarith [pow_le_pow_left₀ g4 (hU p hp) 2]
    · refine Real.sqrt_le_sqrt ((Finset.sum_congr rfl fun p hp => Real.sq_sqrt (by
        positivity)).trans_le hE)
    · refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun p hp => ?_).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum hliw).trans hLIW) hcO))
      obtain ⟨-, -, -, -, -, -, -, -, -, -, g11, -⟩ := h0 p hp
      show (lam p * Off p) ^ 2 ≤ cO * (lam p ^ 2 * iw p)
      nlinarith [mul_le_mul_of_nonneg_left (hOff p hp) (sq_nonneg (lam p))]
  · refine (sqrt_sum_sq_le_of _ (f := fun p => a * X1 p) (g := fun p => a * Off p + b)
      fun p hp => ⟨(h0 p hp).2.2.2.2.1, by linarith [hM p hp]⟩).trans ?_
    rw [sqrt_sum_mul_sq, abs_of_nonneg ha]
    have h2 := sqrt_sum_sq_le_of (Finset.range n) (a := fun p => a * Off p + b)
      (f := fun p => a * Off p) (g := fun _ => b) fun p hp =>
        ⟨add_nonneg (mul_nonneg ha (h0 p hp).2.2.1) hb, le_rfl⟩
    rw [sqrt_sum_mul_sq, abs_of_nonneg ha, sqrt_sum_const_sq, abs_of_nonneg hb] at h2
    have h3 : √(∑ p ∈ Finset.range n, X1 p ^ 2) ≤ √T1 := Real.sqrt_le_sqrt hT
    nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left hOffS ha]
  · rw [sq (fun p => D1 p ^ 2 + Dp p ^ 2) fun p _ => by positivity]
    refine (sqrt_sum_sq_le_of _ (f := fun p => (2 + Λ) * √(D0 p ^ 2 + D1 p ^ 2) + Λ * M p)
      (g := fun _ => c) fun p hp => ⟨Real.sqrt_nonneg _, ?_⟩).trans ?_
    · obtain ⟨-, -, -, -, g5, g6, g7, g8, -, -, g11, g12⟩ := h0 p hp
      have e1 : D0 p ≤ √(D0 p ^ 2 + D1 p ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      have e2 : D1 p ≤ √(D0 p ^ 2 + D1 p ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      have : √(D1 p ^ 2 + Dp p ^ 2) ≤ D1 p + Dp p := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have := hDp p hp
      nlinarith [mul_le_mul_of_nonneg_right g12 g7, mul_le_mul_of_nonneg_right g12 g5,
        mul_le_mul_of_nonneg_left e2 hΛ]
    · have h2 := sqrt_sum_sq_le_of (Finset.range n)
        (a := fun p => (2 + Λ) * √(D0 p ^ 2 + D1 p ^ 2) + Λ * M p)
        (f := fun p => (2 + Λ) * √(D0 p ^ 2 + D1 p ^ 2)) (g := fun p => Λ * M p) fun p hp =>
          ⟨add_nonneg (by positivity) (mul_nonneg hΛ (h0 p hp).2.2.2.2.1), le_rfl⟩
      rw [sqrt_sum_mul_sq, sqrt_sum_mul_sq, abs_of_nonneg (by linarith), abs_of_nonneg hΛ,
        ← sq (fun p => D0 p ^ 2 + D1 p ^ 2) fun p _ => by positivity] at h2
      rw [sqrt_sum_const_sq, abs_of_nonneg hc]
      nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ 2 + Λ)]
  · rw [sq (fun p => XB1 p ^ 2 + XU p ^ 2) fun p _ => by positivity,
      sq (fun p => X1 p ^ 2 + U p ^ 2) fun p _ => by positivity,
      sq (fun p => D1 p ^ 2 + Dp p ^ 2) fun p _ => by positivity]
    refine sqrt_sum_sq_le_of _ fun p hp => ⟨Real.sqrt_nonneg _, ?_⟩
    obtain ⟨g1, -, -, g4, -, -, g7, g8, g9, g10, -, -⟩ := h0 p hp
    refine le_trans (Real.sqrt_le_sqrt ?_) (mink2 (X1 p) (D1 p) (U p) (Dp p))
    nlinarith [pow_le_pow_left₀ g9 (hXB1 p hp) 2, pow_le_pow_left₀ g10 (hXU p hp) 2]

/-- The children's input errors and the layer energy of one depth, on reals. -/
theorem depth_arith2 (n : ℕ) {D1 Dp XB1 XU M dk1 dk0 lay : ℕ → ℝ} {e K κ K1 K2 K3 K4 : ℝ}
    (he : 0 ≤ e) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3)
    (hK4 : 0 ≤ K4)
    (h0 : ∀ p ∈ Finset.range n, 0 ≤ D1 p ∧ 0 ≤ Dp p ∧ 0 ≤ XB1 p ∧ 0 ≤ XU p ∧ 0 ≤ M p ∧
      0 ≤ dk1 p ∧ 0 ≤ dk0 p ∧ 0 ≤ lay p)
    (h1 : ∀ p ∈ Finset.range n, dk1 p ≤ D1 p / √2 + e + K * XB1 p)
    (h2 : ∀ p ∈ Finset.range n, dk0 p ≤ Dp p / √2 + e + K * XU p)
    (h3 : ∀ p ∈ Finset.range n, lay p ≤ κ * (K1 * √(XB1 p ^ 2 + XU p ^ 2) + K2 + K3 + K4 * M p)) :
    √(∑ p ∈ Finset.range n, (dk1 p ^ 2 + dk0 p ^ 2)) ≤
        √(∑ p ∈ Finset.range n, (D1 p ^ 2 + Dp p ^ 2)) / √2 + √n * (√2 * e) +
          K * √(∑ p ∈ Finset.range n, (XB1 p ^ 2 + XU p ^ 2)) ∧
      √(∑ p ∈ Finset.range n, lay p ^ 2) ≤ κ * (K1 * √(∑ p ∈ Finset.range n,
        (XB1 p ^ 2 + XU p ^ 2)) + √n * K2 + √n * K3 + K4 * √(∑ p ∈ Finset.range n, M p ^ 2)) := by
  have sq := fun (f : ℕ → ℝ) (hf : ∀ p ∈ Finset.range n, 0 ≤ f p) =>
    (Finset.sum_congr rfl fun p hp => (Real.sq_sqrt (hf p hp)).symm :
      ∑ p ∈ Finset.range n, f p = ∑ p ∈ Finset.range n, √(f p) ^ 2)
  have hs2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have SX := sq (fun p => XB1 p ^ 2 + XU p ^ 2) fun p _ => by positivity
  have SD := sq (fun p => D1 p ^ 2 + Dp p ^ 2) fun p _ => by positivity
  constructor
  · rw [sq (fun p => dk1 p ^ 2 + dk0 p ^ 2) fun p _ => by positivity]
    have hp : ∀ p ∈ Finset.range n, 0 ≤ √(dk1 p ^ 2 + dk0 p ^ 2) ∧ √(dk1 p ^ 2 + dk0 p ^ 2) ≤
        ((1 / √2) * √(D1 p ^ 2 + Dp p ^ 2) + K * √(XB1 p ^ 2 + XU p ^ 2)) + √2 * e := by
      intro p hp
      obtain ⟨g1, g2, g3, g4, -, g6, g7, -⟩ := h0 p hp
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      have m1 := mink2 (D1 p / √2) (e + K * XB1 p) (Dp p / √2) (e + K * XU p)
      have m2 := mink2 e (K * XB1 p) e (K * XU p)
      have e1 : √((D1 p / √2) ^ 2 + (Dp p / √2) ^ 2) = 1 / √2 * √(D1 p ^ 2 + Dp p ^ 2) := by
        rw [div_pow, div_pow, ← add_div, Real.sqrt_div' _ (sq_nonneg _),
          Real.sqrt_sq hs2.le, one_div_mul_eq_div]
      have e2 : √(e ^ 2 + e ^ 2) = √2 * e := by
        rw [show e ^ 2 + e ^ 2 = 2 * e ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq he]
      have e3 : √((K * XB1 p) ^ 2 + (K * XU p) ^ 2) = K * √(XB1 p ^ 2 + XU p ^ 2) := by
        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
      rw [e1] at m1
      rw [e2, e3] at m2
      have hle : dk1 p ^ 2 + dk0 p ^ 2 ≤ (D1 p / √2 + (e + K * XB1 p)) ^ 2 +
          (Dp p / √2 + (e + K * XU p)) ^ 2 := by
        have a1 := h1 p hp
        have a2 := h2 p hp
        nlinarith [pow_le_pow_left₀ g6 (show dk1 p ≤ D1 p / √2 + (e + K * XB1 p) by linarith) 2,
          pow_le_pow_left₀ g7 (show dk0 p ≤ Dp p / √2 + (e + K * XU p) by linarith) 2]
      linarith [Real.sqrt_le_sqrt hle]
    refine (sqrt_sum_sq_le_of _ hp).trans ?_
    have h4 := sqrt_sum_sq_le_of (Finset.range n)
      (a := fun p => 1 / √2 * √(D1 p ^ 2 + Dp p ^ 2) + K * √(XB1 p ^ 2 + XU p ^ 2))
      (f := fun p => 1 / √2 * √(D1 p ^ 2 + Dp p ^ 2))
      (g := fun p => K * √(XB1 p ^ 2 + XU p ^ 2)) fun p _ => ⟨by positivity, le_rfl⟩
    rw [sqrt_sum_mul_sq, sqrt_sum_mul_sq, abs_of_nonneg (by positivity), abs_of_nonneg hK,
      ← SD, ← SX] at h4
    rw [sqrt_sum_const_sq, abs_of_nonneg (by positivity)]
    have e4 : 1 / √2 * √(∑ p ∈ Finset.range n, (D1 p ^ 2 + Dp p ^ 2)) =
        √(∑ p ∈ Finset.range n, (D1 p ^ 2 + Dp p ^ 2)) / √2 := by ring
    linarith
  · have hp : ∀ p ∈ Finset.range n, 0 ≤ lay p ∧ lay p ≤
        (κ * (K1 * √(XB1 p ^ 2 + XU p ^ 2)) + κ * (K4 * M p)) + κ * (K2 + K3) :=
      fun p hp => ⟨(h0 p hp).2.2.2.2.2.2.2, by linarith [h3 p hp]⟩
    refine (sqrt_sum_sq_le_of _ hp).trans ?_
    have h4 := sqrt_sum_sq_le_of (Finset.range n)
      (a := fun p => κ * (K1 * √(XB1 p ^ 2 + XU p ^ 2)) + κ * (K4 * M p))
      (f := fun p => κ * (K1 * √(XB1 p ^ 2 + XU p ^ 2))) (g := fun p => κ * (K4 * M p))
      fun p hp => ⟨by have := (h0 p hp).2.2.2.2.1; positivity, le_rfl⟩
    simp only [mul_pow] at h4
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ, Real.sqrt_sq hK1, Real.sqrt_sq hK4,
      ← sq (fun p => XB1 p ^ 2 + XU p ^ 2) fun p _ => by positivity] at h4
    rw [sqrt_sum_const_sq, abs_of_nonneg (by positivity)]
    nlinarith [h4]

/-! ## Rounding up -/

theorem le_upR {x : ℝ} {q : ℚ} (h : x ≤ q) : x ≤ (up 200 q : ℝ) :=
  h.trans (by exact_mod_cast le_up 200 q)

theorem le_sqrtUB {x : ℝ} {q : ℚ} (h : x ≤ q) : √x ≤ (sqrtUB 200 q : ℝ) :=
  (Real.sqrt_le_sqrt h).trans (sqrt_le_sqrtUB 200 q)

theorem aF_le_aLF (L : ℕ) : aF L ≤ (aLF L : ℝ) := by
  refine le_upR (le_of_eq ?_)
  simp only [aF, δtw]
  push_cast
  ring

theorem list_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ L, ((List.range L).map g).sum = ∑ i ∈ Finset.range L, g i
  | 0 => by simp
  | L + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range g L,
      Finset.sum_range_succ]; simp

theorem bF_le_bLF (L : ℕ) : bF L ≤ (bLF L : ℝ) := by
  refine le_upR ?_
  simp only [bF, δtw, ρq, list_sum_range]
  push_cast
  have h1 : √(2 ^ L : ℝ) ≤ (sqrtUB 200 (2 ^ L) : ℝ) := by
    have := sqrt_le_sqrtUB 200 (2 ^ L)
    push_cast at this
    exact this
  have h2 : √2 / 2 ^ 64 ≤ (sqrt2Q : ℝ) / 2 ^ 64 :=
    div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have h3 : ∑ i ∈ Finset.range L, √(2 ^ i : ℝ) ≤
      ∑ i ∈ Finset.range L, (sqrtUB 200 (2 ^ i) : ℝ) := Finset.sum_le_sum fun i _ => by
    have := sqrt_le_sqrtUB 200 (2 ^ i)
    push_cast at this
    exact this
  have hp : (0 : ℝ) ≤ (1 + 7072 / 10000 / 2 ^ 64) ^ L := by positivity
  have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range L) => Real.sqrt_nonneg (2 ^ i : ℝ)
  have h5 : (0 : ℝ) ≤ sqrtUB 200 (2 ^ L) := (Real.sqrt_nonneg _).trans h1
  have h6 : (0 : ℝ) ≤ sqrt2Q / 2 ^ 64 := by norm_num [sqrt2Q]
  gcongr

end FalconPrecision.Exec
