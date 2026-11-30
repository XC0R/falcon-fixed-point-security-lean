/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Weights

/-! # The µ bound of a key

Node Gram values: `gramT` (`(D00, D11)` at every node of exact ffLDL⋆), `ldlGB`, `expandGB` (the
balls of `ldlB`, `expandB` that hold them: `ldlGB_holds`, `expandB_holdsG`).

`µ = Σ_{i,j} |(K eⱼ)ᵢ|²wⱼ²/wᵢ²` (`GTree.muK`) at a node is the `µ` of the `T1` children, the `µ` of
the `T0` children with the shifted weights and the off-diagonal block `muX` (`GTree.mu_blocks`), so
a subtree's `µ` is at most the tree's (`GTree.muK_sub_le`). For a true tree of exact ffLDL⋆ and
per-slot data `(rad, ub00, lb11)` with `‖ℓ − ℓ̃‖ ≤ rad`, `D00 ≤ ub00`, `0 < lb11 ≤ D11`
(`GTree.MuOk`), leaf ratios within `D` and `γ*·S ≤ s²` (`γ* = ((1+D)(1+s)/(1−D))²`,
`S = Σ rad²·ub00/lb11`, `GTree.sumS`): `µ ≤ γ*·S` (`mu_le`), from the per-node bound `mu_node` and
the per-slot bound `diag_bound`. At a key: `Q64.mu_key_le` (the leaf weights within `D` and
`µ_key ≤ γ*·S`) and `Q64.hcheck_mu` (`HCheck`'s µ conjunct for `linE`).

At every size `2^(L+1)`: `expandB_holdsG`, `mu_key_leG`, `hcheck_muG`; the statements named above
are their Falcon-1024 instances. -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed FalconPrecision.Errors.AbortExact
  FalconPrecision.Exec ComplexConjugate

namespace FalconPrecision.Exec

/-! ## Node Gram values -/

/-- The node Gram values of exact ffLDL⋆: `(D00, D11)` at every slot of every node
(`D11 = g11 − g10·conj g10/g00`), `(g00, g00)` at a leaf. -/
noncomputable def gramT : (L : ℕ) → (g00 g10 g11 : Out L → ℂ) → GTree (ℂ × ℂ) L
  | 0, g00, _, _ => .leaf (g00 (), g00 ())
  | L + 1, g00, g10, g11 =>
    .node (fun o => (g00 o, g11 o - g10 o * conj (g10 o) / g00 o))
      (gramT L (splitE g00).1 (fun o => conj ((splitE g00).2 o)) (splitE g00).1)
      (gramT L (splitE fun o => g11 o - g10 o * conj (g10 o) / g00 o).1
        (fun o => conj ((splitE fun o => g11 o - g10 o * conj (g10 o) / g00 o).2 o))
        (splitE fun o => g11 o - g10 o * conj (g10 o) / g00 o).1)

variable (P : XChoices) (f : ℕ)

/-- The node Gram balls of `ldlB`: `(g00, D11)` at every node, `(g00, g00)` at a leaf. -/
def ldlGB : (L : ℕ) → (g00 g10 g11 : Out L → CB f) → GTree (CB f × CB f) L
  | 0, g00, _, _ => .leaf (g00 (), g00 ())
  | L + 1, g00, g10, g11 =>
    let d11 := d11B P f (L + 1) g00 g10 g11
    let s0 := splitB P f L g00
    let s1 := splitB P f L d11
    .node (fun o => (g00 o, d11 o)) (ldlGB L s0.1 (fun o => (s0.2 o).conjg) s0.1)
      (ldlGB L s1.1 (fun o => (s1.2 o).conjg) s1.1)

/-- The node Gram balls of `expandB`: `(gramB.1, rootB)` at the root, then `ldlGB`. -/
def expandGB {L : ℕ} (k : RawKey (L + 1)) : GTree (CB f × CB f) (L + 1) :=
  let gr := gramB P f k
  let d11 := rootB P f gr
  let s0 := splitB P f L gr.1
  let s1 := splitB P f L d11
  .node (fun o => (gr.1 o, d11 o)) (ldlGB P f L s0.1 (fun o => (s0.2 o).conjg) s0.1)
    (ldlGB P f L s1.1 (fun o => (s1.2 o).conjg) s1.1)

/-- Every node Gram ball of `ldlB` holds the exact value. -/
theorem ldlGB_holds : ∀ (L : ℕ) (b00 b10 b11 : Out L → CB f) (g00 g10 g11 : Out L → ℂ),
    (∀ o, (b00 o).Holds (g00 o)) → (∀ o, (b10 o).Holds (g10 o)) →
    (∀ o, (b11 o).Holds (g11 o)) →
    (ldlGB P f L b00 b10 b11).Rel (fun b z => b.1.Holds z.1 ∧ b.2.Holds z.2)
      (gramT L g00 g10 g11)
  | 0, _, _, _, _, _, _, h00, _, _ => ⟨h00 (), h00 ()⟩
  | L + 1, _, _, _, _, _, _, h00, h10, h11 => by
    have hd := d11B_holds P f (L + 1) h00 h10 h11
    have s0 := splitB_holds P f L h00
    have s1 := splitB_holds P f L hd
    exact ⟨fun o => ⟨h00 o, hd o⟩,
      ldlGB_holds L _ _ _ _ _ _ s0.1 (fun o => (s0.2 o).conjg) s0.1,
      ldlGB_holds L _ _ _ _ _ _ s1.1 (fun o => (s1.2 o).conjg) s1.1⟩

/-- **The node Gram balls of the ball expansion hold the true values**: every ball of `expandGB`
contains `D00`, `D11` of exact ffLDL⋆ of `B·B⋆` at its node. -/
theorem expandB_holdsG {L : ℕ} (k : RawKey (L + 1)) (hn : P.root = .ntru → ntruB k = true) :
    (expandGB P f k).Rel (fun b z => b.1.Holds z.1 ∧ b.2.Holds z.2)
      (gramT (L + 1) k.g00 k.g10 k.g11) := by
  obtain ⟨h00, -, -⟩ := gramB_holds P f k
  have hd := rootB_holds P f k hn
  have s0 := splitB_holds P f L h00
  have s1 := splitB_holds P f L hd
  exact ⟨fun o => ⟨h00 o, hd o⟩,
    ldlGB_holds P f L _ _ _ _ _ _ s0.1 (fun o => (s0.2 o).conjg) s0.1,
    ldlGB_holds P f L _ _ _ _ _ _ s1.1 (fun o => (s1.2 o).conjg) s1.1⟩

/-! ## Per-node data -/

/-- Per-slot data of the µ bound. -/
structure MuSlot where
  /-- A radius of the stored factor about the true one. -/
  rad : ℝ
  /-- An upper bound of `D00`. -/
  ub00 : ℝ
  /-- A lower bound of `D11`. -/
  lb11 : ℝ

/-- `S = Σ_v Σ_k rad²·ub00/lb11` over the nodes and their slots. -/
noncomputable def GTree.sumS : {L : ℕ} → GTree MuSlot L → ℝ
  | _, .leaf _ => 0
  | _, .node r R0 R1 => (∑ o, (r o).rad ^ 2 * (r o).ub00 / (r o).lb11) + R0.sumS + R1.sumS

/-- The hypotheses of the µ bound on a true tree `U`, a stored tree `T`, node Gram values `G` and
data `R`: at every node slot `‖ℓ_U − ℓ_T‖ ≤ rad`, `Re D00 ≤ ub00` and `0 < lb11 ≤ Re D11`. -/
def GTree.MuOk : {L : ℕ} → GTree ℂ L → GTree ℂ L → GTree (ℂ × ℂ) L → GTree MuSlot L → Prop
  | _, .leaf _, .leaf _, .leaf _, .leaf _ => True
  | _, .node ℓ U0 U1, .node ℓ' T0 T1, .node g G0 G1, .node r R0 R1 =>
    (∀ o, ‖ℓ o - ℓ' o‖ ≤ (r o).rad ∧ (g o).1.re ≤ (r o).ub00 ∧ 0 < (r o).lb11 ∧
      (r o).lb11 ≤ (g o).2.re) ∧ MuOk U0 T0 G0 R0 ∧ MuOk U1 T1 G1 R1

/-- The invariants of exact ffLDL⋆ at a node: `g00` and `D11 = g11 − g10·conj g10/g00` real,
positive and FFTs of real polynomials. -/
def GramInv {L : ℕ} (g00 g10 g11 : Out L → ℂ) : Prop :=
  (∀ o, (g00 o).im = 0) ∧ (∀ o, 0 < (g00 o).re) ∧ IsReal g00 ∧
    (∀ o, (g11 o - g10 o * conj (g10 o) / g00 o).im = 0) ∧
    (∀ o, 0 < (g11 o - g10 o * conj (g10 o) / g00 o).re) ∧
    IsReal fun o => g11 o - g10 o * conj (g10 o) / g00 o

/-- `γ* = ((1 + D)(1 + s)/(1 − D))²`. -/
noncomputable def gammaStar (D s : ℝ) : ℝ := ((1 + D) * (1 + s) / (1 - D)) ^ 2

/-- Every leaf of exact ffLDL⋆ is positive. -/
theorem ffldl_leafσ_pos {σ : ℝ} (hσ : 0 < σ) : ∀ (L : ℕ) (g00 g10 g11 : Out L → ℂ),
    GramInv g00 g10 g11 → ∀ i, 0 < (ffldl σ L g00 g10 g11).leafσ i
  | 0, g00, _, _, hg, _ => by
    rw [ffldl, LTree.leafσ]
    exact div_pos hσ (Real.sqrt_pos.2 (hg.2.1 ()))
  | L + 1, g00, g10, g11, hg, i => by
    obtain ⟨h0r, h0p, h0R, h1r, h1p, h1R⟩ := hg
    rw [ffldl, LTree.leafσ]
    split_ifs
    · exact ffldl_leafσ_pos hσ L _ _ _ (ffldl_inv h1r h1p h1R) _
    · exact ffldl_leafσ_pos hσ L _ _ _ (ffldl_inv h0r h0p h0R) _

/-! ## Blocks of `µ` -/

/-- The off-diagonal block of a node's `µ`: `Σ_{j<N} wⱼ²·‖X(eⱼ)‖²` against the weights of `T0`'s
calls, `X(u) = P_{U0}(split(merge Φ_{T1}(u)·(ℓ − ℓ')))`. -/
noncomputable def muX {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 T1 : GTree ℂ L) (w : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (L + 1)), w j ^ 2 * wnormSq (2 ^ (L + 1)) (fun i => w (i + 2 ^ (L + 1)))
    (U0.bwd (splitE fun o => mergeP (T1.fwd (Pi.single j 1)) o * (ℓ o - ℓ' o)))

theorem muX_nonneg {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 T1 : GTree ℂ L) (w : ℕ → ℝ) :
    0 ≤ muX ℓ ℓ' U0 T1 w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (wnormSq_nonneg _ _ _)

namespace GTree

theorem muK_nonneg {L : ℕ} (U T : GTree ℂ L) (w : ℕ → ℝ) : 0 ≤ U.muK T w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem muK_leaf (a b : ℂ) (w : ℕ → ℝ) : (GTree.leaf a).muK (.leaf b) w = 0 := by
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
  have h : (GTree.leaf a).kmap (.leaf b) (Pi.single j 1) i = 0 := by
    have hi2 : i < 2 := Finset.mem_range.1 hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact sub_self _
    · exact sub_self _
  rw [h, norm_zero]
  ring

/-- `Σ_{i<N} Σ_{j<i} (Re (K eⱼ)ᵢ)²·wⱼ²/wᵢ² ≤ µ`. -/
theorem sum_re_sq_le_muK {L : ℕ} (U T : GTree ℂ L) (w : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 ^ (L + 1)), ∑ j ∈ Finset.range i,
      (U.kmap T (Pi.single j 1) i).re ^ 2 * w j ^ 2 / w i ^ 2 ≤ U.muK T w := by
  refine Finset.sum_le_sum fun i hi => (Finset.sum_le_sum fun j _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (Finset.mem_range.1 hi).le) fun j _ _ => ?_)
  · have h : (U.kmap T (Pi.single j 1) i).re ^ 2 ≤ ‖U.kmap T (Pi.single j 1) i‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (sq_nonneg _)
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- **Block sum**: a node's `µ` is the `µ` of the `T1` children, the `µ` of the `T0` children with
the weights of `T0`'s calls, and the off-diagonal block `muX`. -/
theorem mu_blocks {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 U1 T0 T1 : GTree ℂ L) (w : ℕ → ℝ) :
    (GTree.node ℓ U0 U1).muK (.node ℓ' T0 T1) w =
      U1.muK T1 w + U0.muK T0 (fun j => w (j + 2 ^ (L + 1))) + muX ℓ ℓ' U0 T1 w := by
  have hNN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
  have hrow1 : ∀ i < 2 ^ (L + 1), ∑ j ∈ Finset.range (2 ^ (L + 1) + 2 ^ (L + 1)),
      ‖(GTree.node ℓ U0 U1).kmap (.node ℓ' T0 T1) (Pi.single j 1) i‖ ^ 2 * w j ^ 2 / w i ^ 2 =
      ∑ j ∈ Finset.range (2 ^ (L + 1)), ‖U1.kmap T1 (Pi.single j 1) i‖ ^ 2 * w j ^ 2 / w i ^ 2 := by
    intro i hi
    have hz : ∀ j, ‖(GTree.node ℓ U0 U1).kmap (.node ℓ' T0 T1) (Pi.single (2 ^ (L + 1) + j) 1)
        i‖ ^ 2 * w (2 ^ (L + 1) + j) ^ 2 / w i ^ 2 = 0 := fun j => by
      rw [kmap_tri _ _ i _ (by rw [hNN]; omega) (by omega), norm_zero]
      ring
    rw [Finset.sum_range_add]
    simp only [hz, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [kmap_node_lt _ _ _ _ _ _ _ hi]
  have hrow0 : ∀ i < 2 ^ (L + 1), ∑ j ∈ Finset.range (2 ^ (L + 1) + 2 ^ (L + 1)),
      ‖(GTree.node ℓ U0 U1).kmap (.node ℓ' T0 T1) (Pi.single j 1) (2 ^ (L + 1) + i)‖ ^ 2 *
        w j ^ 2 / w (2 ^ (L + 1) + i) ^ 2 =
      ∑ j ∈ Finset.range (2 ^ (L + 1)), w j ^ 2 * (‖U0.bwd (splitE fun o =>
          mergeP (T1.fwd (Pi.single j 1)) o * (ℓ o - ℓ' o)) i‖ ^ 2 / w (i + 2 ^ (L + 1)) ^ 2) +
        ∑ j ∈ Finset.range (2 ^ (L + 1)), ‖U0.kmap T0 (Pi.single j 1) i‖ ^ 2 *
          w (j + 2 ^ (L + 1)) ^ 2 / w (i + 2 ^ (L + 1)) ^ 2 := by
    intro i _
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [kmap_node_ge_single_lt _ _ _ _ _ _ (Nat.le_add_right _ _) (Finset.mem_range.1 hj),
        Nat.add_sub_cancel_left, Nat.add_comm (2 ^ (L + 1)) i]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [kmap_node_ge_single_ge _ _ _ _ _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_comm (2 ^ (L + 1)) i,
        Nat.add_comm (2 ^ (L + 1)) j]
  have hX : ∑ i ∈ Finset.range (2 ^ (L + 1)), ∑ j ∈ Finset.range (2 ^ (L + 1)),
      w j ^ 2 * (‖U0.bwd (splitE fun o => mergeP (T1.fwd (Pi.single j 1)) o * (ℓ o - ℓ' o)) i‖ ^ 2 /
        w (i + 2 ^ (L + 1)) ^ 2) = muX ℓ ℓ' U0 T1 w := by
    simp only [muX, wnormSq, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [muK]
  rw [hNN, Finset.sum_range_add, Finset.sum_congr rfl fun i hi => hrow1 i (Finset.mem_range.1 hi),
    Finset.sum_congr rfl fun i hi => hrow0 i (Finset.mem_range.1 hi), Finset.sum_add_distrib, hX]
  ring

/-- **A subtree's `µ` is at most the tree's**, with the weights of the subtree's calls. -/
theorem muK_sub_le {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 U1 T0 T1 : GTree ℂ L) (w : ℕ → ℝ) :
    U1.muK T1 w ≤ (GTree.node ℓ U0 U1).muK (.node ℓ' T0 T1) w ∧
      U0.muK T0 (fun j => w (j + 2 ^ (L + 1))) ≤ (GTree.node ℓ U0 U1).muK (.node ℓ' T0 T1) w := by
  rw [mu_blocks]
  have h0 := U0.muK_nonneg T0 (fun j => w (j + 2 ^ (L + 1)))
  have h1 := U1.muK_nonneg T1 w
  have hX := muX_nonneg ℓ ℓ' U0 T1 w
  constructor <;> linarith

/-- `merge Φ_T` at a slot, expanded over the unit vectors of the calls. -/
theorem mergeP_fwd_sum {L : ℕ} (T : GTree ℂ L) (u : ℕ → ℂ) (x : Out (L + 1)) :
    mergeP (T.fwd u) x =
      ∑ j ∈ Finset.range (2 ^ (L + 1)), u j * mergeP (T.fwd (Pi.single j 1)) x := by
  let M : (ℕ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => mergeP (T.fwd v) x
      map_add' := fun v v' => by simp only [T.fwd_add, mergeP_add, Pi.add_apply]
      map_smul' := fun a v => by
        simp only [T.fwd_smul, mergeP_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hu := T.fwd_eq_sum u
  have h := map_sum M (fun j => u j • Pi.single j 1) (Finset.range (2 ^ (L + 1)))
  simp only [map_smul, smul_eq_mul] at h
  rw [hu]
  exact h

end GTree

/-! ## The µ bound -/

/-- **The diagonal bound**: for the child `V` of a Gram `g` (`W_child`'s form), any `T`, weights
`0 < σsᵢ ≤ (1 + D)·V.leafσ i` and `√µ(V, T, σs) ≤ s`, at every slot `x`:
`Σⱼ σsⱼ²|merge Φ_T(eⱼ)ₓ|² ≤ ((1 + D)(1 + s))²·2^(L+1)σ²/gₓ`. -/
theorem diag_bound {σ : ℝ} (hσ : σ ≠ 0) {L : ℕ} {g : Out (L + 1) → ℂ} (hr : ∀ x, (g x).im = 0)
    (hp : ∀ x, 0 < (g x).re) (hR : IsReal g) (T : GTree ℂ L) {σs : ℕ → ℝ} {D s : ℝ}
    (hσs : ∀ i < 2 ^ (L + 1), 0 < σs i)
    (hhi : ∀ i < 2 ^ (L + 1), σs i ≤ (1 + D) *
      (ffldl σ L (splitE g).1 (fun o => conj ((splitE g).2 o)) (splitE g).1).leafσ i)
    (hs : √((ffldl σ L (splitE g).1 (fun o => conj ((splitE g).2 o)) (splitE g).1).toG.muK T
      σs) ≤ s) (x : Out (L + 1)) :
    ∑ j ∈ Finset.range (2 ^ (L + 1)), σs j ^ 2 * ‖mergeP (T.fwd (Pi.single j 1)) x‖ ^ 2 ≤
      ((1 + D) * (1 + s)) ^ 2 * (2 ^ (L + 1) * σ ^ 2 / (g x).re) := by
  set Q := ∑ j ∈ Finset.range (2 ^ (L + 1)), σs j ^ 2 * ‖mergeP (T.fwd (Pi.single j 1)) x‖ ^ 2
    with hQ
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, ∀ j,
      u j = (σs j : ℂ) ^ 2 * conj (mergeP (T.fwd (Pi.single j 1)) x) :=
    ⟨_, fun _ => rfl⟩
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hξ : mergeP (T.fwd u) x = (Q : ℂ) := by
    rw [GTree.mergeP_fwd_sum, hQ]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu, mul_assoc, Complex.conj_mul']
  have hn : wnormSq (2 ^ (L + 1)) σs u = Q := by
    rw [wnormSq, hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h0 := (hσs j (Finset.mem_range.1 hj)).ne'
    rw [hu, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_conj]
    field_simp
  have h1 := W1_slot hσ hr hp hR (mergeP (T.fwd u)) x
  rw [splitE_mergeP, hξ, Complex.norm_real, Real.norm_of_nonneg hQ0] at h1
  have h2 := GTree.phi_fwd _ T hσs hhi hs u
  rw [hn] at h2
  have hc : 0 ≤ 2 ^ (L + 1) * σ ^ 2 / (g x).re := div_nonneg (by positivity) (hp x).le
  have h3 : Q * Q ≤ ((1 + D) * (1 + s)) ^ 2 * (2 ^ (L + 1) * σ ^ 2 / (g x).re) * Q :=
    calc Q * Q = Q ^ 2 := (sq Q).symm
      _ ≤ _ := h1
      _ ≤ 2 ^ (L + 1) * σ ^ 2 / (g x).re * (((1 + D) * (1 + s)) ^ 2 * Q) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by ring
  rcases hQ0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (sq_nonneg _) hc
  · exact le_of_mul_le_mul_right h3 h

/-- **The µ bound at a node**: for a node with Grams `g` (`D00`) and `d` (`D11`) and children `V0`,
`V1` in `W_child`'s form, any factors `ℓ`, `ℓ'`, weights `(1 − D)·V0.leafσ i ≤ σs(i + N)`,
`(1 − D)·V1.leafσ i ≤ σsᵢ ≤ (1 + D)·V1.leafσ i` and `√µ(V1, T1, σs) ≤ s`:
`muX ≤ γ*·Σₓ ‖ℓₓ − ℓ'ₓ‖²·D00ₓ/D11ₓ`. -/
theorem mu_node {σ : ℝ} (hσ : 0 < σ) {L : ℕ} {g d : Out (L + 1) → ℂ}
    (h0r : ∀ x, (g x).im = 0) (h0p : ∀ x, 0 < (g x).re) (h0R : IsReal g)
    (h1r : ∀ x, (d x).im = 0) (h1p : ∀ x, 0 < (d x).re) (h1R : IsReal d)
    (ℓ ℓ' : Out (L + 1) → ℂ) (T1 : GTree ℂ L) {σs : ℕ → ℝ} {D s : ℝ} (hD : D < 1)
    (hw0 : ∀ i < 2 ^ (L + 1), (1 - D) *
      (ffldl σ L (splitE g).1 (fun o => conj ((splitE g).2 o)) (splitE g).1).leafσ i ≤
        σs (i + 2 ^ (L + 1)))
    (hw1 : ∀ i < 2 ^ (L + 1),
      (1 - D) * (ffldl σ L (splitE d).1 (fun o => conj ((splitE d).2 o)) (splitE d).1).leafσ i ≤
        σs i ∧
      σs i ≤ (1 + D) *
        (ffldl σ L (splitE d).1 (fun o => conj ((splitE d).2 o)) (splitE d).1).leafσ i)
    (hs : √((ffldl σ L (splitE d).1 (fun o => conj ((splitE d).2 o)) (splitE d).1).toG.muK T1
      σs) ≤ s) :
    muX ℓ ℓ' (ffldl σ L (splitE g).1 (fun o => conj ((splitE g).2 o)) (splitE g).1).toG T1 σs ≤
      gammaStar D s * ∑ x, ‖ℓ x - ℓ' x‖ ^ 2 * (g x).re / (d x).re := by
  have hD0 : 0 < 1 - D := sub_pos.2 hD
  have hp0 := ffldl_leafσ_pos hσ L (splitE g).1 (fun o => conj ((splitE g).2 o)) (splitE g).1
    (ffldl_inv h0r h0p h0R)
  have hp1 := ffldl_leafσ_pos hσ L (splitE d).1 (fun o => conj ((splitE d).2 o)) (splitE d).1
    (ffldl_inv h1r h1p h1R)
  have hσs : ∀ i < 2 ^ (L + 1), 0 < σs i := fun i hi => (mul_pos hD0 (hp1 i)).trans_le (hw1 i hi).1
  have hN : (0 : ℝ) < 2 ^ (L + 1) * σ ^ 2 := by positivity
  have hcol : ∀ j, wnormSq (2 ^ (L + 1)) (fun i => σs (i + 2 ^ (L + 1)))
      ((ffldl σ L (splitE g).1 (fun o => conj ((splitE g).2 o)) (splitE g).1).toG.bwd
        (splitE fun o => mergeP (T1.fwd (Pi.single j 1)) o * (ℓ o - ℓ' o))) ≤
      (1 - D)⁻¹ ^ 2 * ∑ x, (g x).re * (‖ℓ x - ℓ' x‖ ^ 2 * ‖mergeP (T1.fwd (Pi.single j 1)) x‖ ^ 2) /
        (2 ^ (L + 1) * σ ^ 2) := fun j => by
    refine (wnormSq_le_mul (1 - D)⁻¹
      (fun i hi => ⟨hp0 i, (le_inv_mul_iff₀ hD0).2 (hw0 i hi)⟩) _).trans_eq ?_
    rw [W_child σ L g h0r h0p h0R]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul]
    ring
  have hdiag := fun x => diag_bound hσ.ne' h1r h1p h1R T1 hσs (fun i hi => (hw1 i hi).2) hs x
  calc muX ℓ ℓ' _ T1 σs
      ≤ ∑ j ∈ Finset.range (2 ^ (L + 1)), σs j ^ 2 * ((1 - D)⁻¹ ^ 2 * ∑ x, (g x).re *
          (‖ℓ x - ℓ' x‖ ^ 2 * ‖mergeP (T1.fwd (Pi.single j 1)) x‖ ^ 2) / (2 ^ (L + 1) * σ ^ 2)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
    _ = (1 - D)⁻¹ ^ 2 * ∑ x, (g x).re * ‖ℓ x - ℓ' x‖ ^ 2 / (2 ^ (L + 1) * σ ^ 2) *
          ∑ j ∈ Finset.range (2 ^ (L + 1)), σs j ^ 2 * ‖mergeP (T1.fwd (Pi.single j 1)) x‖ ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (1 - D)⁻¹ ^ 2 * ∑ x, (g x).re * ‖ℓ x - ℓ' x‖ ^ 2 / (2 ^ (L + 1) * σ ^ 2) *
          (((1 + D) * (1 + s)) ^ 2 * (2 ^ (L + 1) * σ ^ 2 / (d x).re)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (hdiag x) (div_nonneg (mul_nonneg (h0p x).le (sq_nonneg _)) hN.le)) (sq_nonneg _)
    _ = gammaStar D s * ∑ x, ‖ℓ x - ℓ' x‖ ^ 2 * (g x).re / (d x).re := by
        rw [gammaStar, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hd := (h1p x).ne'
        field_simp

/-- `S ≥ 0` under the hypotheses of the µ bound. -/
theorem sumS_nonneg (σ : ℝ) : ∀ (L : ℕ) (g00 g10 g11 : Out L → ℂ) (T : GTree ℂ L)
    (R : GTree MuSlot L), GTree.MuOk (ffldl σ L g00 g10 g11).toG T (gramT L g00 g10 g11) R →
      GramInv g00 g10 g11 → 0 ≤ R.sumS
  | 0, _, _, _, .leaf _, .leaf _, _, _ => le_rfl
  | L + 1, g00, g10, g11, .node ℓ' T0 T1, .node r R0 R1, hok, hg => by
    obtain ⟨h0r, h0p, h0R, h1r, h1p, h1R⟩ := hg
    rw [ffldl, LTree.toG, gramT] at hok
    obtain ⟨hslot, hok0, hok1⟩ := hok
    have e0 := sumS_nonneg σ L _ _ _ T0 R0 hok0 (ffldl_inv h0r h0p h0R)
    have e1 := sumS_nonneg σ L _ _ _ T1 R1 hok1 (ffldl_inv h1r h1p h1R)
    have e : 0 ≤ ∑ o, (r o).rad ^ 2 * (r o).ub00 / (r o).lb11 := Finset.sum_nonneg fun o _ =>
      div_nonneg (mul_nonneg (sq_nonneg _) ((h0p o).le.trans (hslot o).2.1)) (hslot o).2.2.1.le
    rw [GTree.sumS]
    linarith

/-- **The µ bound** (uniform `γ*`): for the true tree `U` of exact ffLDL⋆ with `GramInv`, a stored
tree `T`, data `R` with `MuOk`, weights `(1 − D)·Uᵢ ≤ σsᵢ ≤ (1 + D)·Uᵢ` (`D < 1`) and
`γ*·S ≤ s²` (`0 ≤ s`): `µ(U, T, σs) ≤ γ*·S`. -/
theorem mu_le {σ : ℝ} (hσ : 0 < σ) {D s : ℝ} (hD : D < 1) (hs : 0 ≤ s) :
    ∀ (L : ℕ) (g00 g10 g11 : Out L → ℂ) (T : GTree ℂ L) (R : GTree MuSlot L) (σs : ℕ → ℝ),
      GTree.MuOk (ffldl σ L g00 g10 g11).toG T (gramT L g00 g10 g11) R → GramInv g00 g10 g11 →
      (∀ i < 2 ^ (L + 1), (1 - D) * (ffldl σ L g00 g10 g11).leafσ i ≤ σs i ∧
        σs i ≤ (1 + D) * (ffldl σ L g00 g10 g11).leafσ i) →
      gammaStar D s * R.sumS ≤ s ^ 2 →
      (ffldl σ L g00 g10 g11).toG.muK T σs ≤ gammaStar D s * R.sumS
  | 0, _, _, _, .leaf _, .leaf _, _, _, _, _, _ => by
    rw [ffldl, LTree.toG, GTree.muK_leaf, GTree.sumS, mul_zero]
  | L + 1, g00, g10, g11, .node ℓ' T0 T1, .node r R0 R1, σs, hok, hg, hw, hS => by
    obtain ⟨h0r, h0p, h0R, h1r, h1p, h1R⟩ := hg
    rw [ffldl, LTree.toG, gramT] at hok
    obtain ⟨hslot, hok0, hok1⟩ := hok
    have hNN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    have hγ : 0 ≤ gammaStar D s := sq_nonneg _
    have e0 := sumS_nonneg σ L _ _ _ T0 R0 hok0 (ffldl_inv h0r h0p h0R)
    have e1 := sumS_nonneg σ L _ _ _ T1 R1 hok1 (ffldl_inv h1r h1p h1R)
    have e : 0 ≤ ∑ o, (r o).rad ^ 2 * (r o).ub00 / (r o).lb11 := Finset.sum_nonneg fun o _ =>
      div_nonneg (mul_nonneg (sq_nonneg _) ((h0p o).le.trans (hslot o).2.1)) (hslot o).2.2.1.le
    rw [GTree.sumS] at hS ⊢
    have hS1 : gammaStar D s * R1.sumS ≤ s ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hγ).trans hS
    have hS0 : gammaStar D s * R0.sumS ≤ s ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hγ).trans hS
    set d11 : Out (L + 1) → ℂ := fun o => g11 o - g10 o * conj (g10 o) / g00 o
    have hw1 : ∀ i < 2 ^ (L + 1),
        (1 - D) * (ffldl σ L (splitE d11).1 (fun o => conj ((splitE d11).2 o)) (splitE d11).1).leafσ
          i ≤ σs i ∧
        σs i ≤ (1 + D) *
          (ffldl σ L (splitE d11).1 (fun o => conj ((splitE d11).2 o)) (splitE d11).1).leafσ i := by
      intro i hi
      have h := hw i (by rw [hNN]; omega)
      rw [ffldl, LTree.leafσ, ite_eq_left hi] at h
      exact h
    have hw0 : ∀ i < 2 ^ (L + 1),
        (1 - D) * (ffldl σ L (splitE g00).1 (fun o => conj ((splitE g00).2 o)) (splitE g00).1).leafσ
          i ≤ σs (i + 2 ^ (L + 1)) ∧
        σs (i + 2 ^ (L + 1)) ≤ (1 + D) *
          (ffldl σ L (splitE g00).1 (fun o => conj ((splitE g00).2 o)) (splitE g00).1).leafσ i := by
      intro i hi
      have h := hw (i + 2 ^ (L + 1)) (by rw [hNN]; omega)
      rw [ffldl, LTree.leafσ, ite_eq_right (by omega), Nat.add_sub_cancel] at h
      exact h
    have ih1 := mu_le hσ hD hs L _ _ _ T1 R1 σs hok1 (ffldl_inv h1r h1p h1R) hw1 hS1
    have ih0 := mu_le hσ hD hs L _ _ _ T0 R0 (fun j => σs (j + 2 ^ (L + 1))) hok0
      (ffldl_inv h0r h0p h0R) hw0 hS0
    have hnode := mu_node hσ h0r h0p h0R h1r h1p h1R (fun o => g10 o / g00 o) ℓ' T1 hD
      (fun i hi => (hw0 i hi).1) hw1
      ((Real.sqrt_le_sqrt (ih1.trans hS1)).trans_eq (Real.sqrt_sq hs))
    have hsum : ∑ o, ‖g10 o / g00 o - ℓ' o‖ ^ 2 * (g00 o).re /
        (g11 o - g10 o * conj (g10 o) / g00 o).re ≤
        ∑ o, (r o).rad ^ 2 * (r o).ub00 / (r o).lb11 := Finset.sum_le_sum fun o _ => by
      obtain ⟨hδ, hu, hl, hd⟩ := hslot o
      exact div_le_div₀ (mul_nonneg (sq_nonneg _) ((h0p o).le.trans hu))
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hδ 2) hu (h0p o).le (sq_nonneg _)) hl hd
    have hX := mul_le_mul_of_nonneg_left hsum hγ
    rw [ffldl, LTree.toG, GTree.mu_blocks, mul_add, mul_add]
    linarith

end FalconPrecision.Exec

namespace FalconPrecision.Q64

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L} {C : Choices}
  {δq : ℕ → ℚ}

/-- **`µ_key` of a key** at size `2^(L+1)` (`0 < S.σ`): from `MuOk` of the key's true tree, its
stored tree read exactly, the node Gram values and data `R`; `GramInv` at the root; `HCheckG`'s
ratio conjunct at `D < 1`; `γ*·S ≤ s²` (`0 ≤ s`): the stored leaves within `D` of the true ones
and `µ(U, T̃, σs) ≤ γ*·S`. -/
theorem mu_key_leG (k : Key64G L S SP C.x C.xn δq check64) (R : GTree MuSlot (L + 1)) {D s : ℝ}
    (hσ : 0 < S.σ)
    (hok : GTree.MuOk (k.raw.trueTree S.σ).toG ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC)
      (gramT (L + 1) k.raw.g00 k.raw.g10 k.raw.g11) R)
    (hg : GramInv k.raw.g00 k.raw.g10 k.raw.g11)
    (hD2 : ∀ i < 2 ^ (L + 2),
      |(linEG L S SP check64).σs C δq k i / (linEG L S SP check64).σt C δq k i - 1| ≤ D)
    (hD : D < 1) (hs : 0 ≤ s) (hS : gammaStar D s * R.sumS ≤ s ^ 2) :
    (∀ i < 2 ^ (L + 1 + 1),
      (1 - D) * (ffldl S.σ (L + 1) k.raw.g00 k.raw.g10 k.raw.g11).leafσ i ≤ σsG C δq k i ∧
        σsG C δq k i ≤ (1 + D) * (ffldl S.σ (L + 1) k.raw.g00 k.raw.g10 k.raw.g11).leafσ i) ∧
      (ffldl S.σ (L + 1) k.raw.g00 k.raw.g10 k.raw.g11).toG.muK
        ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC) (σsG C δq k) ≤ gammaStar D s * R.sumS := by
  have hpos := ffldl_leafσ_pos hσ (L + 1) _ _ _ hg
  have hw : ∀ i < 2 ^ (L + 1 + 1),
      (1 - D) * (ffldl S.σ (L + 1) k.raw.g00 k.raw.g10 k.raw.g11).leafσ i ≤ σsG C δq k i ∧
        σsG C δq k i ≤ (1 + D) * (ffldl S.σ (L + 1) k.raw.g00 k.raw.g10 k.raw.g11).leafσ i := by
    intro i hi
    have hpt : 0 < σtG C δq k i := by
      rw [σtG, ite_eq_left hi]
      exact hpos i
    have h := ratio_bounds (σ := σtG C δq k i) (σ' := σsG C δq k i) hpt (hD2 i hi)
    rw [σtG, ite_eq_left hi] at h
    exact h
  exact ⟨hw, mu_le hσ hD hs (L + 1) _ _ _ _ R (σsG C δq k) hok hg hw hS⟩

/-- **`HCheckG`'s µ conjunct** for `linEG` at a key (`0 < S.σ`): from `MuOk` of the key's true
tree, its stored tree read exactly, the node Gram values and data `R`; `GramInv` at the root;
`HCheckG`'s ratio conjunct at `D < 1`; `γ*·S ≤ s²` (`0 ≤ s`) and `γ*·S ≤ M`. -/
theorem hcheck_muG (k : Key64G L S SP C.x C.xn δq check64) (R : GTree MuSlot (L + 1))
    {D s M : ℝ} (hσ : 0 < S.σ)
    (hok : GTree.MuOk (k.raw.trueTree S.σ).toG ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC)
      (gramT (L + 1) k.raw.g00 k.raw.g10 k.raw.g11) R)
    (hg : GramInv k.raw.g00 k.raw.g10 k.raw.g11)
    (hD2 : ∀ i < 2 ^ (L + 2),
      |(linEG L S SP check64).σs C δq k i / (linEG L S SP check64).σt C δq k i - 1| ≤ D)
    (hD : D < 1) (hs : 0 ≤ s) (hS : gammaStar D s * R.sumS ≤ s ^ 2)
    (hM : gammaStar D s * R.sumS ≤ M) :
    (∑ i ∈ Finset.range (2 ^ (L + 2)), ∑ j ∈ Finset.range i,
        (linEG L S SP check64).Kmat C δq k i j ^ 2 * (linEG L S SP check64).σs C δq k j ^ 2 /
          (linEG L S SP check64).σs C δq k i ^ 2) ≤ M := by
  have hmu := (mu_key_leG k R hσ hok hg hD2 hD hs hS).2
  refine le_trans (le_of_eq ?_) (((GTree.sum_re_sq_le_muK
    (KeyBP.trueTree S.σ k.1.1.toGood.1).toG _ (σsG C δq k)).trans hmu).trans hM)
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi' : i < 2 ^ (L + 2) := Finset.mem_range.1 hi
  have hj' : j < 2 ^ (L + 2) := (Finset.mem_range.1 hj).trans hi'
  change KmatG C δq k i j ^ 2 * σsG C δq k j ^ 2 / σsG C δq k i ^ 2 = _
  rw [KmatG, ite_eq_left ⟨hi', hj'⟩]

end Size

/-- **`µ_key` of a key**: from `MuOk` of the key's true tree, its stored tree read exactly, the
node Gram values and data `R`; `GramInv` at the root; `HCheck`'s ratio conjunct at `D < 1`;
`γ*·S ≤ s²` (`0 ≤ s`): the stored leaves within `D` of the true ones and
`µ(U, T̃, σs) ≤ γ*·S`. -/
theorem mu_key_le {check64 : Check64} {C : Choices} {δq : ℕ → ℚ} (k : Key64 C.x C.xn δq check64)
    (R : GTree MuSlot 10) {D s : ℝ}
    (hok : GTree.MuOk (k.raw.trueTree σ1024).toG ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC)
      (gramT 10 k.raw.g00 k.raw.g10 k.raw.g11) R)
    (hg : GramInv k.raw.g00 k.raw.g10 k.raw.g11)
    (hD2 : ∀ i < 2048, |(linE check64).σs C δq k i / (linE check64).σt C δq k i - 1| ≤ D)
    (hD : D < 1) (hs : 0 ≤ s) (hS : gammaStar D s * R.sumS ≤ s ^ 2) :
    (∀ i < 2 ^ (10 + 1),
      (1 - D) * (ffldl σ1024 10 k.raw.g00 k.raw.g10 k.raw.g11).leafσ i ≤ σs C δq k i ∧
        σs C δq k i ≤ (1 + D) * (ffldl σ1024 10 k.raw.g00 k.raw.g10 k.raw.g11).leafσ i) ∧
      (ffldl σ1024 10 k.raw.g00 k.raw.g10 k.raw.g11).toG.muK
        ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC) (σs C δq k) ≤ gammaStar D s * R.sumS :=
  mu_key_leG (S := params1024) (SP := falcon1024S) k R
    (show (0 : ℝ) < σ1024 by norm_num [σ1024]) hok hg hD2 hD hs hS

/-- **`HCheck`'s µ conjunct** for `linE` at a key: from `MuOk` of the key's true tree, its stored
tree read exactly, the node Gram values and data `R`; `GramInv` at the root; `HCheck`'s ratio
conjunct at `D < 1`; `γ*·S ≤ s²` (`0 ≤ s`) and `γ*·S ≤ M`. -/
theorem hcheck_mu {check64 : Check64} {C : Choices} {δq : ℕ → ℚ} (k : Key64 C.x C.xn δq check64)
    (R : GTree MuSlot 10) {D s M : ℝ}
    (hok : GTree.MuOk (k.raw.trueTree σ1024).toG ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC)
      (gramT 10 k.raw.g00 k.raw.g10 k.raw.g11) R)
    (hg : GramInv k.raw.g00 k.raw.g10 k.raw.g11)
    (hD2 : ∀ i < 2048, |(linE check64).σs C δq k i / (linE check64).σt C δq k i - 1| ≤ D)
    (hD : D < 1) (hs : 0 ≤ s) (hS : gammaStar D s * R.sumS ≤ s ^ 2)
    (hM : gammaStar D s * R.sumS ≤ M) :
    (∑ i ∈ Finset.range 2048, ∑ j ∈ Finset.range i,
        (linE check64).Kmat C δq k i j ^ 2 * (linE check64).σs C δq k j ^ 2 /
          (linE check64).σs C δq k i ^ 2) ≤ M :=
  hcheck_muG (S := params1024) (SP := falcon1024S) k R
    (show (0 : ℝ) < σ1024 by norm_num [σ1024]) hok hg hD2 hD hs hS hM

end FalconPrecision.Q64
