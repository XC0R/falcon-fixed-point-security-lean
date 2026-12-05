/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.KeyCheck1024
public import FalconPrecision.Errors.LDLHybrid

/-! # Lemma 8 of ePrint 2026/1531 and the αGPV leaf range for a raw key

`RawKey.HybridLe α k` is the αhybrid premise of ePrint 2026/1531 eq. (7) (p. 18) per FFT slot:
`max(u/q, q/u) ≤ α²` with `u = ‖f̂‖² + ‖ĝ‖²` (`RawKey.fgNormSq`), `q = 12289`. With `fG - gF = q`
(`ntruB`) and `0 < α` it says that `g00 = u` is real in `[q/α², q·α²]` (`RawKey.hybridLe_iff`),
and then so is the root's `D11 = q²/g00` (`RawKey.d11_realIn`), since `(q/α²)·(q·α²) = q²`.
`RawKey.trueTree_hybrid` (Lemma 8, p. 23): below the root of the true tree every factor has
`‖ℓ̂‖ ≤ (α⁴ - 1)/(α⁴ + 1)` (eq. 16) and every leaf is `σ/√d`, `d ∈ [q/α², q·α²]` (eq. 15).
Instances: `RawKey.trueTree_hybrid4` (`α = 4 = γhybrid` of 2026/1531 Alg. 2 l. 8, Falcon-512:
`255/257 ≤ lam512q`) and `RawKey.trueTree_hybrid1024` (every `0 < α` with `α² ≤ 2¹⁹/q`; 2026/2431
§3.3 p. 8: "γhybrid = √(2¹⁹/q) ≈ 6.53", Falcon-1024: `0.99890… ≤ lam1024q`): the true tree meets
the inner factor bounds that `check` asks of the stored tree.

`RawKey.GpvLe α k` is αGPV ≤ α (2026/1531 eq. (6), p. 18; Falcon spec v1.2 (3.28) with
`γ² = q·αGPV²`): `(Σ u)/(n·q) ≤ α²` and `(Σ q/u)/n ≤ α²`. `RawKey.trueTree_gpv` (2026/1531
Lemma 6, proof, p. 18): with `ntruB` and `0 < α`, every leaf of both root subtrees is `σ/√d`,
`d ∈ [q/α², q·α²]` (the leaves lie between the harmonic and arithmetic means of `u` and of `q²/u`,
`ffldl_child_mean`, `RawKey.root_means`). `RawKey.trueTree_gpv_leafIn`: leaves in `[a, b]` when
`a²·α²·q ≤ σ²` and `α²·σ² ≤ b²·q`. Instances (spec Table 3.3, Alg. 11 l. 2 "σ′ ∈ [σmin, σmax]"):
Falcon-1024 at α = 1.17, every leaf in `[1.298280334, 1.8205]` (`RawKey.trueTree_gpv1024`);
Falcon-512 at α ≤ 1.17, every leaf in `[1.277833696, 1.8205]` (`RawKey.trueTree_gpv512`), and in
`[σmin, 1.8205]`, `σmin = 1.277833697`, when `α²·q·σmin² ≤ σ512²` (`RawKey.trueTree_gpv512_min`),
which fails at α = 1.17 (`gpv512_sigmaMin_gap`). The all-first-child leaves are `σ/√((Σ u)/n)` and
`σ/√(q·(Σ q/u)/n)` (`RawKey.trueTree_firstLeaf`), so a key with `ntruB` and αGPV > α ≥ 0, where
`σ512² < α²·q·σmin²` (e.g. α = 1.16999999993, `gpv512_gap_witness`), has a leaf `< σmin` at
Falcon-512 (`RawKey.trueTree_gpv512_gap`).

Not proved here: that any key satisfies `HybridLe`, `GpvLe` or `ntruB` (keygen's rejection of
2026/1531 Alg. 2 is not modelled); that a key with `ntruB` and αGPV in the Falcon-512 gap
`(σ512/(σmin·√q), 1.17] ⊇ (1.16999999993, 1.17]` exists; the root factor; eq. (15) at the inner
diagonals as a statement (`LTree` stores factors and leaves only; they are in range inside the
proof, `splitE_ldl_mem`); anything about the computed (stored, rounded) tree; the result is not
composed with `check`, `falcon512_leaf` or `KeyB.Good`; that `GpvLe` is the spec's check (3.28)
(`γ² = q·αGPV²` by Parseval over the roots of `x^n + 1`; `GpvLe` is stated in the form of
eq. (6) over the slots `o`). -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.HopB ComplexConjugate

namespace FalconPrecision.Exec

/-- `max(u/q, q/u) ≤ α²` at every slot: αhybrid ≤ α (ePrint 2026/1531 eq. (7), p. 18) for `0 < α`
when every `u ≠ 0`. In Lean `q/0 = 0`, so a slot with `u = 0` passes; `ntruB` excludes it
(`RawKey.fgNormSq_pos`). -/
def RawKey.HybridLe {logn : ℕ} (α : ℝ) (k : RawKey logn) : Prop :=
  ∀ o, max (k.fgNormSq o / 12289) (12289 / k.fgNormSq o) ≤ α ^ 2

/-- **The αhybrid premise on `g00`**: with `fG - gF = q` (which gives `u ≠ 0`; in Lean `q/0 = 0`)
and `0 < α`, `HybridLe α k` iff every `g00 o` is real in `[q/α², q·α²]`. -/
theorem RawKey.hybridLe_iff {logn : ℕ} (k : RawKey logn) (h : ntruB k = true) {α : ℝ}
    (hα : 0 < α) : k.HybridLe α ↔ RealIn (12289 / α ^ 2) (12289 * α ^ 2) k.g00 := by
  have ha : 0 < α ^ 2 := by positivity
  refine forall_congr' fun o => ?_
  rw [k.g00_eq_fgNormSq, Complex.ofReal_im, Complex.ofReal_re, max_le_iff,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 12289), div_le_iff₀ (k.fgNormSq_pos h o),
    div_le_iff₀ ha]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨rfl, by linarith [h2], by linarith [h1]⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨by linarith [h2], by linarith [h1]⟩

/-- **The root's `D11`** (ePrint 2026/1531 Lemma 8 (15) at the root, eqs. 60-61): with
`fG - gF = q` and `HybridLe α k` at `0 < α`, `D11 = g11 - g10·conj g10/g00 = q²/g00`
(`ntru_root`) is real in `[q/α², q·α²]` at every slot. -/
theorem RawKey.d11_realIn {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true) {α : ℝ}
    (hα : 0 < α) (hk : k.HybridLe α) :
    RealIn (12289 / α ^ 2) (12289 * α ^ 2)
      fun o => k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o := by
  have ha : 0 < α ^ 2 := by positivity
  have h00 := (k.hybridLe_iff hn hα).1 hk
  intro o
  beta_reduce
  obtain ⟨-, h1, h2⟩ := h00 o
  have hu := k.fgNormSq_pos hn o
  rw [k.g00_eq_fgNormSq, Complex.ofReal_re, div_le_iff₀ ha] at h1
  rw [k.g00_eq_fgNormSq, Complex.ofReal_re] at h2
  have e : ((12289 ^ 2 : ℤ) : ℂ) / (k.fgNormSq o : ℂ) = ((12289 ^ 2 / k.fgNormSq o : ℝ) : ℂ) := by
    norm_num
  rw [← ntru_root k (ntru_det k hn) o, k.g00_eq_fgNormSq, e, Complex.ofReal_im,
    Complex.ofReal_re, div_le_div_iff₀ ha hu, div_le_iff₀ hu]
  exact ⟨rfl, by linarith [h2], by linarith [h1]⟩

/-- **Lemma 8 for a raw key** (ePrint 2026/1531 Lemma 8, p. 23): for a raw key with `fG - gF = q`
(`ntruB`) and `HybridLe α k` (αhybrid ≤ α, eq. (7)) at `0 < α`, both subtrees of the root of the
true tree `k.trueTree σ` have every factor `‖ℓ̂ o‖ ≤ (α⁴ - 1)/(α⁴ + 1)` (eq. 16) and every leaf
`σ/√d` with `d ∈ [q/α², q·α²]` (eq. 15), `q = 12289`, at every size `2^(L+1)` and every `σ`. -/
theorem RawKey.trueTree_hybrid {L : ℕ} (k : RawKey (L + 1)) (σ : ℝ) {α : ℝ}
    (hn : ntruB k = true) (hα : 0 < α) (hk : k.HybridLe α) :
    ∃ ℓ T0 T1, k.trueTree σ = .node ℓ T0 T1 ∧
      T0.FactorLe (fun _ => (α ^ 4 - 1) / (α ^ 4 + 1)) ∧
      T0.LeafSqrt σ (12289 / α ^ 2) (12289 * α ^ 2) ∧
      T1.FactorLe (fun _ => (α ^ 4 - 1) / (α ^ 4 + 1)) ∧
      T1.LeafSqrt σ (12289 / α ^ 2) (12289 * α ^ 2) := by
  have ha : 0 < α ^ 2 := by positivity
  have hc : (12289 * α ^ 2 - 12289 / α ^ 2) / (12289 * α ^ 2 + 12289 / α ^ 2) =
      (α ^ 4 - 1) / (α ^ 4 + 1) := by
    field_simp
  have i0 := ffldl_child_hybrid σ _ _ (by positivity) L _ ((k.hybridLe_iff hn hα).1 hk)
  have i1 := ffldl_child_hybrid σ _ _ (by positivity) L _ (k.d11_realIn hn hα hk)
  rw [hc] at i0 i1
  exact ⟨_, _, _, rfl, i0.1, i0.2, i1.1, i1.2⟩

/-- `α = 4`: `(α⁴ - 1)/(α⁴ + 1) = 255/257`, and `255/257 ≤ lam512q j` at every inner level
`j < 8` (the root of a Falcon-512 tree is level 8). -/
theorem hybrid4_le_lam512q :
    ((4 : ℝ) ^ 4 - 1) / (4 ^ 4 + 1) = 255 / 257 ∧ ∀ j < 8, (255 / 257 : ℝ) ≤ lam512q j := by
  refine ⟨by norm_num, fun j hj => ?_⟩
  simp only [lam512q, show j ≠ 8 by omega, ↓reduceIte]
  norm_num

/-- `α² ≤ 2¹⁹/q`: `(α⁴ - 1)/(α⁴ + 1) ≤ lam1024q j` at every inner level `j < 9` (the root of a
Falcon-1024 tree is level 9); at the border `((2¹⁹/q)² - 1)/((2¹⁹/q)² + 1) = 0.99890… ≤ 0.9990`. -/
theorem hybrid1024_le_lam1024q {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) :
    ∀ j < 9, (α ^ 4 - 1) / (α ^ 4 + 1) ≤ lam1024q j := by
  intro j hj
  simp only [lam1024q, show j ≠ 9 by omega, ↓reduceIte]
  have h4 : α ^ 4 ≤ (2 ^ 19 / 12289) ^ 2 := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) h2 2
  rw [div_le_iff₀ (by positivity)]
  norm_num at h4 ⊢
  linarith [h4]

/-- **Lemma 8 at `γhybrid = 4`, Falcon-512** (ePrint 2026/1531 Lemma 8, p. 23; Alg. 2 l. 8): for
a raw key of size `2⁹` with `fG - gF = q` and αhybrid ≤ 4, both subtrees of the root of the true
tree have every factor `‖ℓ̂ o‖ ≤ lam512q j` at its level `j` (through `255/257`,
`hybrid4_le_lam512q`) and every leaf `σ/√d`, `d ∈ [q/16, 16q]`. -/
theorem RawKey.trueTree_hybrid4 (k : RawKey 9) (σ : ℝ) (hn : ntruB k = true)
    (hk : k.HybridLe 4) :
    ∃ ℓ T0 T1, k.trueTree σ = .node ℓ T0 T1 ∧
      T0.FactorLe (fun j => (lam512q j : ℝ)) ∧ T0.LeafSqrt σ (12289 / 16) (12289 * 16) ∧
      T1.FactorLe (fun j => (lam512q j : ℝ)) ∧ T1.LeafSqrt σ (12289 / 16) (12289 * 16) := by
  obtain ⟨ℓ, T0, T1, he, f0, l0, f1, l1⟩ := k.trueTree_hybrid σ hn (by norm_num) hk
  obtain ⟨e, hl⟩ := hybrid4_le_lam512q
  rw [e] at f0 f1
  rw [show (4 : ℝ) ^ 2 = 16 by norm_num] at l0 l1
  exact ⟨ℓ, T0, T1, he, f0.mono fun j hj => hl j hj, l0, f1.mono fun j hj => hl j hj, l1⟩

/-- **Lemma 8 at `γhybrid = √(2¹⁹/q)`, Falcon-1024** (ePrint 2026/1531 Lemma 8, p. 23; 2026/2431
§3.3 p. 8: "γhybrid = √(2¹⁹/q) ≈ 6.53"): for a raw key of size `2¹⁰` with `fG - gF = q` and
αhybrid ≤ α, `0 < α`, `α² ≤ 2¹⁹/q`, both subtrees of the root of the true tree have every factor
`‖ℓ̂ o‖ ≤ lam1024q j` at its level `j` and every leaf `σ/√d`, `d ∈ [q/α², q·α²]`. -/
theorem RawKey.trueTree_hybrid1024 (k : RawKey 10) (σ : ℝ) {α : ℝ} (hn : ntruB k = true)
    (hα : 0 < α) (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α) :
    ∃ ℓ T0 T1, k.trueTree σ = .node ℓ T0 T1 ∧
      T0.FactorLe (fun j => (lam1024q j : ℝ)) ∧ T0.LeafSqrt σ (12289 / α ^ 2) (12289 * α ^ 2) ∧
      T1.FactorLe (fun j => (lam1024q j : ℝ)) ∧ T1.LeafSqrt σ (12289 / α ^ 2) (12289 * α ^ 2) := by
  obtain ⟨ℓ, T0, T1, he, f0, l0, f1, l1⟩ := k.trueTree_hybrid σ hn hα hk
  exact ⟨ℓ, T0, T1, he, f0.mono fun j hj => hybrid1024_le_lam1024q h2 j hj, l0,
    f1.mono fun j hj => hybrid1024_le_lam1024q h2 j hj, l1⟩

/-- `αGPV ≤ α` (ePrint 2026/1531 eq. (6), p. 18) for `0 < α`: `(Σ u)/(n·q) ≤ α²` and
`(Σ q/u)/n ≤ α²`, sums over the `n = 2^logn` slots, `u = ‖f̂‖² + ‖ĝ‖²` (`RawKey.fgNormSq`),
`q = 12289`. In Lean `q/0 = 0`; `ntruB` gives `u > 0` (`RawKey.fgNormSq_pos`). -/
def RawKey.GpvLe {logn : ℕ} (α : ℝ) (k : RawKey logn) : Prop :=
  (∑ o, k.fgNormSq o) / (2 ^ logn * 12289) ≤ α ^ 2 ∧ (∑ o, 12289 / k.fgNormSq o) / 2 ^ logn ≤ α ^ 2

/-- The root's `D11 = g11 - g10·conj g10/g00` is `q²/u` (`ntru_root`), with `fG - gF = q`. -/
theorem RawKey.d11_eq {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true) (o : Out logn) :
    k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o = ((12289 ^ 2 / k.fgNormSq o : ℝ) : ℂ) := by
  rw [← ntru_root k (ntru_det k hn) o, k.g00_eq_fgNormSq]
  norm_num

/-- **The root's diagonals in means**: with `fG - gF = q`, `g00 = u` and `D11 = q²/u` have
`amRe g00 = (Σ u)/n`, `hmRe g00 = n·q/(Σ q/u)`, `amRe D11 = q·(Σ q/u)/n`,
`hmRe D11 = n·q²/(Σ u)`, `n = 2^logn`. -/
theorem RawKey.root_means {logn : ℕ} (k : RawKey logn) (hn : ntruB k = true) :
    amRe k.g00 = (∑ o, k.fgNormSq o) / 2 ^ logn ∧
      hmRe k.g00 = 2 ^ logn * 12289 / ∑ o, 12289 / k.fgNormSq o ∧
      amRe (fun o => k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o) =
        12289 * (∑ o, 12289 / k.fgNormSq o) / 2 ^ logn ∧
      hmRe (fun o => k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o) =
        2 ^ logn * 12289 ^ 2 / ∑ o, k.fgNormSq o := by
  have e0 : ∀ o, (k.g00 o).re = k.fgNormSq o := fun o => by
    rw [k.g00_eq_fgNormSq, Complex.ofReal_re]
  have e1 : ∀ o, (k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o).re = 12289 ^ 2 / k.fgNormSq o :=
    fun o => by rw [k.d11_eq hn, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold amRe
    simp only [e0]
  · unfold hmRe
    rw [← div_div_eq_mul_div, Finset.sum_div]
    simp only [e0]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring
  · unfold amRe
    rw [Finset.mul_sum]
    simp only [e1]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring
  · unfold hmRe
    rw [← div_div_eq_mul_div, Finset.sum_div]
    simp only [e1, one_div_div]

/-- **Leaf range from αGPV for a raw key** (ePrint 2026/1531 Lemma 6, proof, p. 18: "each leaf
contains a value a that satisfies q/(αGPV)² ≤ a ≤ q·(αGPV)²"; Falcon round-3 spec v1.2 (3.13),
(3.14), (3.28)): for a raw key with `fG - gF = q` (`ntruB`) and `GpvLe α k` (αGPV ≤ α, eq. (6))
at `0 < α`, both subtrees of the root of the true tree `k.trueTree σ` have every leaf `σ/√d` with
`d ∈ [q/α², q·α²]`, `q = 12289`, at every size `2^(L+1)` and every `σ`. -/
theorem RawKey.trueTree_gpv {L : ℕ} (k : RawKey (L + 1)) (σ : ℝ) {α : ℝ}
    (hn : ntruB k = true) (hα : 0 < α) (hk : k.GpvLe α) :
    ∃ ℓ T0 T1, k.trueTree σ = .node ℓ T0 T1 ∧
      T0.LeafSqrt σ (12289 / α ^ 2) (12289 * α ^ 2) ∧
      T1.LeafSqrt σ (12289 / α ^ 2) (12289 * α ^ 2) := by
  have hu := k.fgNormSq_pos hn
  have hN : (0 : ℝ) < 2 ^ (L + 1) := by positivity
  have ha : 0 < α ^ 2 := by positivity
  have hS : 0 < ∑ o, k.fgNormSq o := Finset.sum_pos (fun o _ => hu o) ⟨o0 _, Finset.mem_univ _⟩
  have hR : 0 < ∑ o, 12289 / k.fgNormSq o :=
    Finset.sum_pos (fun o _ => div_pos (by norm_num) (hu o)) ⟨o0 _, Finset.mem_univ _⟩
  obtain ⟨h1, h2⟩ := hk
  rw [div_le_iff₀ (by positivity)] at h1 h2
  obtain ⟨a0, m0, a1, m1⟩ := k.root_means hn
  have i0 := ffldl_child_mean σ L k.g00 (fun o => by rw [k.g00_eq_fgNormSq, Complex.ofReal_im])
    fun o => by rw [k.g00_eq_fgNormSq, Complex.ofReal_re]; exact hu o
  have i1 := ffldl_child_mean σ L (fun o => k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o)
    (fun o => by rw [k.d11_eq hn, Complex.ofReal_im])
    fun o => by rw [k.d11_eq hn, Complex.ofReal_re]; exact div_pos (by norm_num) (hu o)
  rw [a0, m0] at i0
  rw [a1, m1] at i1
  refine ⟨_, _, _, rfl, i0.mono ?_ ?_, i1.mono ?_ ?_⟩
  · rw [div_le_div_iff₀ ha hR]; linarith [h2]
  · rw [div_le_iff₀ hN]; linarith [h1]
  · rw [div_le_div_iff₀ ha hS]; linarith [h1]
  · rw [div_le_iff₀ hN]; linarith [h2]

/-- **Leaf bounds from αGPV** (Falcon round-3 spec v1.2 Alg. 11 l. 2: "σ′ ∈ [σmin, σmax]"): with
`ntruB k`, `GpvLe α k`, `0 < α`, `0 ≤ σ`, `0 ≤ b`, both subtrees of the root of `k.trueTree σ` have
every leaf in `[a, b]` when `a²·α²·q ≤ σ²` and `α²·σ² ≤ b²·q`, `q = 12289`. -/
theorem RawKey.trueTree_gpv_leafIn {L : ℕ} (k : RawKey (L + 1)) {σ α a b : ℝ}
    (hn : ntruB k = true) (hα : 0 < α) (hk : k.GpvLe α) (hσ : 0 ≤ σ) (hb : 0 ≤ b)
    (ha : a ^ 2 * α ^ 2 * 12289 ≤ σ ^ 2) (hb2 : α ^ 2 * σ ^ 2 ≤ b ^ 2 * 12289) :
    ∃ ℓ T0 T1, k.trueTree σ = .node ℓ T0 T1 ∧ T0.LeafIn a b ∧ T1.LeafIn a b := by
  obtain ⟨ℓ, T0, T1, he, l0, l1⟩ := k.trueTree_gpv σ hn hα hk
  have ha2 : 0 < α ^ 2 := by positivity
  have h1 : a ^ 2 * (12289 * α ^ 2) ≤ σ ^ 2 := by linarith [ha]
  have h2 : σ ^ 2 ≤ b ^ 2 * (12289 / α ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ ha2]; linarith [hb2]
  exact ⟨ℓ, T0, T1, he, l0.leafIn hσ (by positivity) hb h1 h2,
    l1.leafIn hσ (by positivity) hb h1 h2⟩

/-- **Falcon-1024 leaf range at αGPV ≤ 1.17** (spec v1.2 (3.28), Alg. 11 l. 2, Table 3.3): for a
raw key of size `2¹⁰` with `fG - gF = q` and `GpvLe (117/100) k`, both subtrees of the root of the
true tree at `σ1024` have every leaf in `[σmin, σmax] = [1.298280334, 1.8205]`. -/
theorem RawKey.trueTree_gpv1024 (k : RawKey 10) (hn : ntruB k = true)
    (hk : k.GpvLe (117 / 100)) :
    ∃ ℓ T0 T1, k.trueTree σ1024 = .node ℓ T0 T1 ∧
      T0.LeafIn (1298280334 / 10 ^ 9) (18205 / 10 ^ 4) ∧
      T1.LeafIn (1298280334 / 10 ^ 9) (18205 / 10 ^ 4) :=
  k.trueTree_gpv_leafIn hn (by norm_num) hk (by norm_num [σ1024]) (by norm_num)
    (by norm_num [σ1024]) (by norm_num [σ1024])

/-- **Falcon-512 leaf range at αGPV ≤ 1.17** (spec v1.2 (3.28), Table 3.3): for a raw key of size
`2⁹` with `fG - gF = q` and `GpvLe α k`, `0 < α ≤ 117/100`, both subtrees of the root of the true
tree at `σ512` have every leaf in `[1.277833696, 1.8205]`; the lower end is below
`σmin = 1.277833697` (`gpv512_sigmaMin_gap`). -/
theorem RawKey.trueTree_gpv512 (k : RawKey 9) {α : ℝ} (hn : ntruB k = true) (hα : 0 < α)
    (h117 : α ≤ 117 / 100) (hk : k.GpvLe α) :
    ∃ ℓ T0 T1, k.trueTree σ512 = .node ℓ T0 T1 ∧
      T0.LeafIn (1277833696 / 10 ^ 9) (18205 / 10 ^ 4) ∧
      T1.LeafIn (1277833696 / 10 ^ 9) (18205 / 10 ^ 4) := by
  have h2 : α ^ 2 ≤ (117 / 100) ^ 2 := pow_le_pow_left₀ hα.le h117 2
  have hs : 0 < σ512 ^ 2 := by norm_num [σ512]
  have hl : (1277833696 / 10 ^ 9 : ℝ) ^ 2 * (117 / 100) ^ 2 * 12289 ≤ σ512 ^ 2 := by
    norm_num [σ512]
  have hu : (117 / 100 : ℝ) ^ 2 * σ512 ^ 2 ≤ (18205 / 10 ^ 4) ^ 2 * 12289 := by norm_num [σ512]
  have h3 := mul_le_mul_of_nonneg_right h2 hs.le
  exact k.trueTree_gpv_leafIn hn hα hk (by norm_num [σ512]) (by norm_num) (by linarith [h2, hl])
    (by linarith [h3, hu])

/-- **Falcon-512 leaves `≥ σmin`** (spec v1.2 Alg. 11 l. 2, Table 3.3): for a raw key of size
`2⁹` with `fG - gF = q` and `GpvLe α k`, `0 < α`, `α²·q·σmin² ≤ σ512²` (`σmin = 1.277833697`),
both subtrees of the root of the true tree at `σ512` have every leaf in `[σmin, 1.8205]`. -/
theorem RawKey.trueTree_gpv512_min (k : RawKey 9) {α : ℝ} (hn : ntruB k = true) (hα : 0 < α)
    (hmin : α ^ 2 * 12289 * (1277833697 / 10 ^ 9) ^ 2 ≤ σ512 ^ 2) (hk : k.GpvLe α) :
    ∃ ℓ T0 T1, k.trueTree σ512 = .node ℓ T0 T1 ∧
      T0.LeafIn (1277833697 / 10 ^ 9) (18205 / 10 ^ 4) ∧
      T1.LeafIn (1277833697 / 10 ^ 9) (18205 / 10 ^ 4) := by
  have hu : σ512 ^ 2 * σ512 ^ 2 ≤
      (18205 / 10 ^ 4) ^ 2 * 12289 * (12289 * (1277833697 / 10 ^ 9) ^ 2) := by
    norm_num [σ512]
  have h3 := mul_le_mul_of_nonneg_right hmin (sq_nonneg σ512)
  exact k.trueTree_gpv_leafIn hn hα hk (by norm_num [σ512]) (by norm_num) (by linarith [hmin])
    (by linarith [h3, hu])

/-- **The Falcon-512 boundary** (spec v1.2 (2.13), Table 3.3): at αGPV = 1.17 the guaranteed lower
end `σ512/(1.17·√q)` is below `σmin = 1.277833697`: `¬ (1.17²·q·σmin² ≤ σ512²)`. -/
theorem gpv512_sigmaMin_gap :
    ¬ ((117 / 100) ^ 2 * 12289 * (1277833697 / 10 ^ 9) ^ 2 ≤ σ512 ^ 2) := by
  norm_num [σ512]

/-- **The first leaves attain the arithmetic means** (spec v1.2 Alg. 9): with `fG - gF = q`, the
leaf reached by always taking the first child is `σ/√((Σ u)/n)` in the first subtree of the root of
`k.trueTree σ` and `σ/√(q·(Σ q/u)/n)` in the second, `n = 2^(L+1)`. -/
theorem RawKey.trueTree_firstLeaf {L : ℕ} (k : RawKey (L + 1)) (σ : ℝ) (hn : ntruB k = true) :
    ∃ ℓ T0 T1, k.trueTree σ = .node ℓ T0 T1 ∧
      T0.firstLeaf = σ / √((∑ o, k.fgNormSq o) / 2 ^ (L + 1)) ∧
      T1.firstLeaf = σ / √(12289 * (∑ o, 12289 / k.fgNormSq o) / 2 ^ (L + 1)) := by
  have hu := k.fgNormSq_pos hn
  obtain ⟨a0, -, a1, -⟩ := k.root_means hn
  have i0 := ffldl_child_firstLeaf σ L k.g00
    (fun o => by rw [k.g00_eq_fgNormSq, Complex.ofReal_im])
    fun o => by rw [k.g00_eq_fgNormSq, Complex.ofReal_re]; exact hu o
  have i1 := ffldl_child_firstLeaf σ L (fun o => k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o)
    (fun o => by rw [k.d11_eq hn, Complex.ofReal_im])
    fun o => by rw [k.d11_eq hn, Complex.ofReal_re]; exact div_pos (by norm_num) (hu o)
  rw [a0] at i0
  rw [a1] at i1
  exact ⟨_, _, _, rfl, i0, i1⟩

/-- **A key with αGPV > α has a first leaf below `s`**: for a raw key with `fG - gF = q` and
`¬ GpvLe α k` (αGPV > |α|), `0 ≤ σ`, `0 ≤ s`, `σ² < α²·q·s²`, a first leaf of a subtree
of the root of `k.trueTree σ` is `< s` (`RawKey.trueTree_firstLeaf`). -/
theorem RawKey.trueTree_gpv_gap {L : ℕ} (k : RawKey (L + 1)) {σ α s : ℝ} (hn : ntruB k = true)
    (hσ : 0 ≤ σ) (hs : 0 ≤ s) (hgap : σ ^ 2 < α ^ 2 * 12289 * s ^ 2)
    (hk : ¬ k.GpvLe α) :
    ∃ ℓ T0 T1, k.trueTree σ = .node ℓ T0 T1 ∧ (T0.firstLeaf < s ∨ T1.firstLeaf < s) := by
  have hu := k.fgNormSq_pos hn
  have hN : (0 : ℝ) < 2 ^ (L + 1) := by positivity
  have hS : 0 < ∑ o, k.fgNormSq o := Finset.sum_pos (fun o _ => hu o) ⟨o0 _, Finset.mem_univ _⟩
  have hR : 0 < ∑ o, 12289 / k.fgNormSq o :=
    Finset.sum_pos (fun o _ => div_pos (by norm_num) (hu o)) ⟨o0 _, Finset.mem_univ _⟩
  have key : ∀ m : ℝ, 0 < m → α ^ 2 * 12289 ≤ m → σ / √m < s := fun m hm h => by
    have hm2 := mul_le_mul_of_nonneg_left h (sq_nonneg s)
    rw [div_lt_iff₀ (Real.sqrt_pos.2 hm)]
    calc σ < √(s ^ 2 * m) := (Real.lt_sqrt hσ).2 (by linarith [hgap, hm2])
      _ = s * √m := by rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  obtain ⟨ℓ, T0, T1, he, f0, f1⟩ := k.trueTree_firstLeaf σ hn
  rw [RawKey.GpvLe, not_and_or, not_le, not_le] at hk
  refine ⟨ℓ, T0, T1, he, hk.imp (fun h => ?_) fun h => ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at h
    rw [f0]
    exact key _ (div_pos hS hN) (by rw [le_div_iff₀ hN]; linarith [h])
  · rw [lt_div_iff₀ hN] at h
    rw [f1]
    exact key _ (div_pos (mul_pos (by norm_num) hR) hN) (by rw [le_div_iff₀ hN]; linarith [h])

/-- **The Falcon-512 boundary is reached**: for a raw key of size `2⁹` with `fG - gF = q` and
`¬ GpvLe α k` (αGPV > |α|), `σ512² < α²·q·σmin²` (`σmin = 1.277833697`; `α = 1.16999999993` is one,
`gpv512_gap_witness`), a first leaf of a subtree of the root of the true tree at `σ512` is
`< σmin`. That a key with `ntruB` and αGPV in `(α, 1.17]` exists is not proved. -/
theorem RawKey.trueTree_gpv512_gap (k : RawKey 9) {α : ℝ} (hn : ntruB k = true)
    (hgap : σ512 ^ 2 < α ^ 2 * 12289 * (1277833697 / 10 ^ 9) ^ 2) (hk : ¬ k.GpvLe α) :
    ∃ ℓ T0 T1, k.trueTree σ512 = .node ℓ T0 T1 ∧
      (T0.firstLeaf < 1277833697 / 10 ^ 9 ∨ T1.firstLeaf < 1277833697 / 10 ^ 9) :=
  k.trueTree_gpv_gap hn (by norm_num [σ512]) (by norm_num) hgap hk

/-- `α = 1.16999999993 < 1.17` satisfies `σ512² < α²·q·σmin²` (`σmin = 1.277833697`). -/
theorem gpv512_gap_witness :
    σ512 ^ 2 < (116999999993 / 10 ^ 11) ^ 2 * 12289 * (1277833697 / 10 ^ 9) ^ 2 := by
  norm_num [σ512]

end FalconPrecision.Exec
