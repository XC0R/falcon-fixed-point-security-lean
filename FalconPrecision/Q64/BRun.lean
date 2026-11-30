/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.MuCheck
public import FalconPrecision.Exec.SignRangeN

/-! # The executable run against the exact run on the stored tree

With words unreduced, the outputs of the executable run are `fftW` of its answers
(`outs_opsX_run`). `Nd f L`: one node of a run on a stored ball tree (the ball tree, its node Gram
balls, the true Gram values, the executable and exact inputs, the answers, the stored leaf weights),
with its children `Nd.k1`, `Nd.k0` in the order of `VOps.run`. The local errors of a node
(`eSplit`, `eUpd`, the merge error `fftW − fftZ`) enter the leaves through the stored tree's
backward map (`layE0`); `locE` sums them over the subtree. `telescope`: the executable leaf inputs
minus the exact ones are `P̃(Δ) + locE`, `Δ` the input error at the node. -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed FalconPrecision.Errors.AbortExact
  FalconPrecision.Errors.FFTDef FalconPrecision.Exec ComplexConjugate

namespace FalconPrecision.Exec

/-! ## Merges of the executable run -/

/-- **The merge identity**: with words unreduced, the outputs of the executable run are `fftW` of
its answers. -/
theorem outs_opsX_run (C : Choices) (hw : C.word = none) {L : ℕ} (T : GTree (Cx 64) L) :
    ∀ (t0 t1 : Out L → Cx 64) (z0 z1 : Fin (2 ^ L) → ℤ),
      ((opsX C).run T t0 t1 z0 z1).outs (opsX C) = (fftW C L z0, fftW C L z1) := by
  induction T with
  | leaf σ =>
    intro _ _ z0 z1
    refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
      simp only [VOps.run, RunT.outs, fftW, wr_none C hw] <;> rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro t0 t1 z0 z1
    refine Prod.ext ?_ ?_
    · change (opsX C).merge L (((opsX C).run T0 _ _ (evensZ z0) (oddsZ z0)).outs (opsX C)).1
        (((opsX C).run T0 _ _ (evensZ z0) (oddsZ z0)).outs (opsX C)).2 = fftW C (L + 1) z0
      rw [ih0]
      rfl
    · change (opsX C).merge L (((opsX C).run T1 _ _ (evensZ z1) (oddsZ z1)).outs (opsX C)).1
        (((opsX C).run T1 _ _ (evensZ z1) (oddsZ z1)).outs (opsX C)).2 = fftW C (L + 1) z1
      rw [ih1]
      rfl

/-! ## Nodes of a run -/

/-- The children and the node value of a ball tree. -/
def BTree.ch0 {f L : ℕ} : BTree f (L + 1) → BTree f L
  | .node _ T0 _ => T0

def BTree.ch1 {f L : ℕ} : BTree f (L + 1) → BTree f L
  | .node _ _ T1 => T1

def BTree.top {f L : ℕ} : BTree f (L + 1) → Out (L + 1) → CB f
  | .node ℓ _ _ => ℓ

/-- The children and the node value of a tree. -/
def GTree.ch0 {V : Type} {L : ℕ} : GTree V (L + 1) → GTree V L
  | .node _ T0 _ => T0

def GTree.ch1 {V : Type} {L : ℕ} : GTree V (L + 1) → GTree V L
  | .node _ _ T1 => T1

def GTree.top {V : Type} {L : ℕ} : GTree V (L + 1) → Out (L + 1) → V
  | .node ℓ _ _ => ℓ

/-- A vector of `Cx 64` as complex numbers. -/
noncomputable def cv {L : ℕ} (t : Out L → Cx 64) : Out L → ℂ := fun o => (t o).toC

/-- `D11 = g11 − g10·conj g10/g00`. -/
noncomputable def dOf {L : ℕ} (g00 g10 g11 : Out L → ℂ) : Out L → ℂ :=
  fun o => g11 o - g10 o * conj (g10 o) / g00 o

/-- One node of a run on a stored ball tree: the ball tree `B` (centres: the stored tree), its node
Gram balls `G`, the true Gram values `g00 g10 g11`, the executable inputs `xb0 xb1`, the exact
inputs `x0 x1` (exact run on the stored tree), the answers `z0 z1`, the stored leaf weights `w`. -/
structure Nd (f L : ℕ) where
  B : BTree 64 L
  G : GTree (CB f × CB f) L
  g00 : Out L → ℂ
  g10 : Out L → ℂ
  g11 : Out L → ℂ
  xb0 : Out L → Cx 64
  xb1 : Out L → Cx 64
  x0 : Out L → ℂ
  x1 : Out L → ℂ
  z0 : Fin (2 ^ L) → ℤ
  z1 : Fin (2 ^ L) → ℤ
  w : ℕ → ℝ

variable (C : Choices) {f : ℕ}

namespace Nd

/-- The stored tree read exactly. -/
noncomputable def S {L : ℕ} (v : Nd f L) : GTree ℂ L := v.B.centre.toG.map Cx.toC

/-- The stored factor read exactly. -/
noncomputable def lc {L : ℕ} (v : Nd f (L + 1)) : Out (L + 1) → ℂ := fun o => (v.B.top o).c.toC

/-- The executable input of the `T0` child before the split (line 10 at `fftW` of the `T1`
answers). -/
def xu {L : ℕ} (v : Nd f (L + 1)) : Out (L + 1) → Cx 64 :=
  updW C v.xb0 v.xb1 (fftW C (L + 1) v.z1) fun o => (v.B.top o).c

/-- The exact input of the `T0` child before the split. -/
noncomputable def eu {L : ℕ} (v : Nd f (L + 1)) : Out (L + 1) → ℂ :=
  upd v.x0 v.x1 (fftZ v.z1) v.lc

/-- The `T1` child. -/
noncomputable def k1 {L : ℕ} (v : Nd f (L + 1)) : Nd f L :=
  ⟨v.B.ch1, v.G.ch1, (splitE (dOf v.g00 v.g10 v.g11)).1,
    (fun o => conj ((splitE (dOf v.g00 v.g10 v.g11)).2 o)), (splitE (dOf v.g00 v.g10 v.g11)).1,
    (splitW C L v.xb1).1, (splitW C L v.xb1).2, (splitE v.x1).1, (splitE v.x1).2,
    evensZ v.z1, oddsZ v.z1, v.w⟩

/-- The `T0` child. -/
noncomputable def k0 {L : ℕ} (v : Nd f (L + 1)) : Nd f L :=
  ⟨v.B.ch0, v.G.ch0, (splitE v.g00).1, (fun o => conj ((splitE v.g00).2 o)), (splitE v.g00).1,
    (splitW C L (v.xu C)).1, (splitW C L (v.xu C)).2, (splitE v.eu).1, (splitE v.eu).2,
    evensZ v.z0, oddsZ v.z0, fun i => v.w (i + 2 ^ (L + 1))⟩

/-- The executable run at the node. -/
def RX {L : ℕ} (v : Nd f L) : RunT (Cx 64) L := (opsX C).run v.B.centre.toG v.xb0 v.xb1 v.z0 v.z1

/-- The exact run on the stored tree at the node. -/
noncomputable def RS {L : ℕ} (v : Nd f L) : RunT ℂ L := opsE.run v.S v.x0 v.x1 v.z0 v.z1

/-- The input error at the node. -/
noncomputable def dl {L : ℕ} (v : Nd f L) : (Out L → ℂ) × (Out L → ℂ) :=
  (cv v.xb0 - v.x0, cv v.xb1 - v.x1)

end Nd

/-- The error of `splitW` against the exact split, at the executable input. -/
noncomputable def eSplit {L : ℕ} (t : Out (L + 1) → Cx 64) : (Out L → ℂ) × (Out L → ℂ) :=
  (cv (splitW C L t).1 - (splitE (cv t)).1, cv (splitW C L t).2 - (splitE (cv t)).2)

/-- The error of `updW` against the exact line 10, at the executable inputs. -/
noncomputable def eUpd {L : ℕ} (t0 t1 z ℓ : Out L → Cx 64) : Out L → ℂ :=
  cv (updW C t0 t1 z ℓ) - upd (cv t0) (cv t1) (cv z) (cv ℓ)

namespace Nd

/-- The merge error at the node: `fftW − fftZ` of the `T1` answers. -/
noncomputable def em {L : ℕ} (v : Nd f (L + 1)) : Out (L + 1) → ℂ :=
  cv (fftW C (L + 1) v.z1) - fftZ v.z1

/-- The local errors of a node as leaf vectors (calls of `T1`, then of `T0`). -/
noncomputable def layE0 {L : ℕ} (v : Nd f (L + 1)) (i : ℕ) : ℂ :=
  if i < 2 ^ (L + 1) then (v.k1 C).S.bwd (eSplit C v.xb1) i
  else (v.k0 C).S.bwd
    (splitE (eUpd C v.xb0 v.xb1 (fftW C (L + 1) v.z1) (fun o => (v.B.top o).c) -
      fun o => v.em C o * v.lc o) + eSplit C (v.xu C)) (i - 2 ^ (L + 1))

end Nd

/-- The local errors of every node of a subtree as leaf vectors. -/
noncomputable def locE : {L : ℕ} → Nd f L → ℕ → ℂ
  | 0, _ => fun _ => 0
  | L + 1, v => fun i => v.layE0 C i +
    if i < 2 ^ (L + 1) then locE (v.k1 C) i else locE (v.k0 C) (i - 2 ^ (L + 1))

theorem S_k1 {L : ℕ} (v : Nd f (L + 1)) : (v.k1 C).S = v.S.ch1 := by
  obtain ⟨B, _⟩ := v
  cases B
  rfl

theorem S_k0 {L : ℕ} (v : Nd f (L + 1)) : (v.k0 C).S = v.S.ch0 := by
  obtain ⟨B, _⟩ := v
  cases B
  rfl

/-- The node's exact stored tree at its node. -/
theorem S_node {L : ℕ} (v : Nd f (L + 1)) : v.S = .node v.lc (v.k0 C).S (v.k1 C).S := by
  obtain ⟨B, _⟩ := v
  cases B
  rfl

/-- The executable run at a node: its `T1` run is the `T1` child's, its `T0` run the `T0`
child's (`outs_opsX_run`). -/
theorem RX_leafIns_lt {L : ℕ} (v : Nd f (L + 1)) {i : ℕ}
    (hi : i < 2 ^ (L + 1)) :
    (v.RX C).leafIns.getD i default = ((v.k1 C).RX C).leafIns.getD i default := by
  obtain ⟨B, _⟩ := v
  cases B
  exact VOps.leafIns_run_lt (opsX C) hi

theorem RX_leafIns_ge (hw : C.word = none) {L : ℕ} (v : Nd f (L + 1)) {i : ℕ}
    (hi : 2 ^ (L + 1) ≤ i) :
    (v.RX C).leafIns.getD i default =
      ((v.k0 C).RX C).leafIns.getD (i - 2 ^ (L + 1)) default := by
  obtain ⟨B, G, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩ := v
  cases B with
  | node ℓ B0 B1 =>
  rw [Nd.RX, BTree.centre, CTree.toG, VOps.leafIns_run_ge (opsX C) hi, outs_opsX_run C hw]
  rfl

theorem RS_leafIns_lt {L : ℕ} (v : Nd f (L + 1)) {i : ℕ} (hi : i < 2 ^ (L + 1)) :
    v.RS.leafIns.getD i 0 = (v.k1 C).RS.leafIns.getD i 0 := by
  obtain ⟨B, _⟩ := v
  cases B
  rw [Nd.RS, Nd.S, BTree.centre, CTree.toG, GTree.map, VOps.leafIns_run_lt opsE hi, opsE_split]
  rfl

theorem RS_leafIns_ge {L : ℕ} (v : Nd f (L + 1)) {i : ℕ} (hi : 2 ^ (L + 1) ≤ i) :
    v.RS.leafIns.getD i 0 = (v.k0 C).RS.leafIns.getD (i - 2 ^ (L + 1)) 0 := by
  obtain ⟨B, G, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩ := v
  cases B with
  | node ℓ B0 B1 =>
  rw [Nd.RS, Nd.S, BTree.centre, CTree.toG, GTree.map, VOps.leafIns_run_ge opsE hi]
  simp only [opsE_split, opsE_upd, opsE_merge, outs_opsE_run, mergeL_fftZ]
  rfl

theorem splitE_cv_sub {L : ℕ} (a : Out (L + 1) → Cx 64) (b : Out (L + 1) → ℂ) :
    (cv (splitW C L a).1 - (splitE b).1, cv (splitW C L a).2 - (splitE b).2) =
      splitE (cv a - b) + eSplit C a := by
  have h1 : ∀ x : Out L × Bool, (cv a - b) x = cv a x - b x := fun _ => rfl
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_) <;>
    simp only [eSplit, splitE, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, h1] <;> ring

/-- **Telescoping**: the executable leaf inputs minus the exact ones on the stored tree are the
stored backward map of the input error plus the local errors of the subtree. -/
theorem telescope (hw : C.word = none) : ∀ {L : ℕ} (v : Nd f L) (i : ℕ), i < 2 ^ (L + 1) →
    ((v.RX C).leafIns.getD i default).toC - v.RS.leafIns.getD i 0 = v.S.bwd v.dl i + locE C v i
  | 0, v, i, hi => by
    obtain ⟨B, G, g00, g10, g11, xb0, xb1, x0, x1, z0, z1, w⟩ := v
    cases B with
    | leaf b =>
    have hi2 : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [Nd.RX, Nd.RS, Nd.S, Nd.dl, BTree.centre, CTree.toG, GTree.map, VOps.run,
        RunT.leafIns, GTree.bwd, locE]
      simp
      rfl
    · simp only [Nd.RX, Nd.RS, Nd.S, Nd.dl, BTree.centre, CTree.toG, GTree.map, VOps.run,
        RunT.leafIns, GTree.bwd, locE]
      simp
      rfl
  | L + 1, v, i, hi => by
    have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    by_cases h : i < 2 ^ (L + 1)
    · rw [RX_leafIns_lt C v h, RS_leafIns_lt C v h, telescope hw (v.k1 C) i h, S_node C v]
      simp only [GTree.bwd, ite_eq_left h, locE, Nd.layE0]
      rw [← add_assoc, ← GTree.bwd_add]
      congr 2
      have e := splitE_cv_sub C v.xb1 v.x1
      simp only [Nd.k1, Nd.dl] at e ⊢
      exact e
    · have hge : 2 ^ (L + 1) ≤ i := not_lt.1 h
      rw [RX_leafIns_ge C hw v hge, RS_leafIns_ge C v hge,
        telescope hw (v.k0 C) (i - 2 ^ (L + 1)) (by omega), S_node C v]
      simp only [GTree.bwd, ite_eq_right h, locE, Nd.layE0]
      rw [← add_assoc, ← GTree.bwd_add]
      congr 2
      have e := splitE_cv_sub C (v.xu C) v.eu
      simp only [Nd.k0, Nd.dl] at e ⊢
      rw [e, ← add_assoc, ← splitE_add_prod]
      congr 2
      funext o
      simp only [Nd.xu, Nd.eu, Nd.em, Nd.lc, eUpd, upd, cv, Pi.sub_apply, Pi.add_apply]
      ring

/-! ## Rounding at each site -/

theorem RMode.e_of_ne_floor {r : RMode} (hr : r ≠ .floor) : r.e = 1 / 2 := by
  simp only [RMode.e, hr, ↓reduceIte]

/-- One halving, each part rounded once: within `√2·2⁻⁶⁵`. -/
theorem Cx.half_err_near {r : RMode} (hr : r ≠ .floor) (z : Cx 64) :
    ‖(z.half r).toC - z.toC / 2‖ ≤ √2 / 2 ^ 65 := by
  have h := norm_le_of_re_im ((z.half r).toC - z.toC / 2) (1 / 2 ^ 65)
    (by
      have := Fx.half_err r z.re
      rw [RMode.e_of_ne_floor hr] at this
      simp only [Complex.sub_re, Complex.div_ofNat_re]
      exact this.trans_eq (by ring))
    (by
      have := Fx.half_err r z.im
      rw [RMode.e_of_ne_floor hr] at this
      simp only [Complex.sub_im, Complex.div_ofNat_im]
      exact this.trans_eq (by ring))
  exact h.trans_eq (by ring)

/-- The product by the stored `1/q`, each part rounded once: within `√2·2⁻⁶⁵` of `z·q̃`. -/
theorem Cx.divq_err' {r : RMode} (hr : r ≠ .floor) (z : Cx 64) :
    ‖(z.divq r).toC - z.toC * ((Cx.qinv r).toReal : ℂ)‖ ≤ √2 / 2 ^ 65 := by
  have h := norm_le_of_re_im ((z.divq r).toC - z.toC * ((Cx.qinv r).toReal : ℂ)) (1 / 2 ^ 65)
    (by
      have := Fx.mulTo_err r z.re (Cx.qinv r)
      rw [RMode.e_of_ne_floor hr] at this
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact this.trans_eq (by norm_num))
    (by
      have := Fx.mulTo_err r z.im (Cx.qinv r)
      rw [RMode.e_of_ne_floor hr] at this
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add]
      exact this.trans_eq (by norm_num))
  exact h.trans_eq (by ring)

section Sites

variable (hw : C.word = none) (hr : C.x.rm ≠ .floor)
include hw hr

theorem mulW_err (z u : Cx 64) :
    ‖(z.mulW (wordFn C.word) C.x.rm u).toC - z.toC * u.toC‖ ≤ √2 / 2 ^ 64 := by
  rw [mulW_none C hw]
  exact (RMode.cmul_err C.x.rm hr z u).trans_eq (by ring)

/-- The halving part of `splitW`: within `√2·2⁻⁶⁵` of the exact split. -/
theorem eSplit_fst_le {L : ℕ} (t : Out (L + 1) → Cx 64) (o : Out L) :
    ‖(eSplit C t).1 o‖ ≤ √2 / 2 ^ 65 := by
  simp only [eSplit, splitW, memo_eq, wr_none C hw, cv, splitE, Pi.sub_apply]
  rw [← Cx.toC_add]
  exact Cx.half_err_near hr _

omit hr in
include hr in
/-- The `ζ̄/2` part of `splitW`: within `√2·2⁻⁶⁴ + δ·|t₊ − t₋|` of the exact split. -/
theorem eSplit_snd_le {N : ℕ} (htw : twOkN C.x.rc N = true) {L : ℕ} (hL : L < N)
    (t : Out (L + 1) → Cx 64) (o : Out L) :
    ‖(eSplit C t).2 o‖ ≤
      √2 / 2 ^ 64 + 7072 / 10000 / 2 ^ 64 * ‖cv t (o, false) - cv t (o, true)‖ := by
  simp only [eSplit, splitW, memo_eq, wr_none C hw, cv, splitE, Pi.sub_apply]
  have h1 := mulW_err C hw hr (twsB C.x.rc 64 L o).c ((t (o, false)).sub (t (o, true)))
  have h2 := tws_errN htw hL o
  rw [Cx.toC_sub] at h1
  set d := (t (o, false)).toC - (t (o, true)).toC
  have e : ((twsB C.x.rc 64 L o).c.mulW (wordFn C.word) C.x.rm
      ((t (o, false)).sub (t (o, true)))).toC - starRingEnd ℂ (zeta L o) / 2 * d =
      (((twsB C.x.rc 64 L o).c.mulW (wordFn C.word) C.x.rm
        ((t (o, false)).sub (t (o, true)))).toC - (twsB C.x.rc 64 L o).c.toC * d) +
      ((twsB C.x.rc 64 L o).c.toC - starRingEnd ℂ (zeta L o) / 2) * d := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- Line 10: within `√2·2⁻⁶⁴` of the exact line 10 at the executable inputs. -/
theorem eUpd_le {L : ℕ} (t0 t1 z ℓ : Out L → Cx 64) (o : Out L) :
    ‖eUpd C t0 t1 z ℓ o‖ ≤ √2 / 2 ^ 64 := by
  simp only [eUpd, updW, memo_eq, wr_none C hw, cv, upd, Pi.sub_apply, Cx.toC_add]
  have h := mulW_err C hw hr ((t1 o).sub (z o)) (ℓ o)
  rw [Cx.toC_sub] at h
  exact le_of_eq_of_le (congrArg (‖·‖) (by ring)) h

end Sites

/-! ## The ℓ2 error of the FFT -/

/-- `a_L = (1+δ)^L·L·δ` of the ℓ2 FFT error. -/
noncomputable def aF (L : ℕ) : ℝ := (1 + 7072 / 10000 / 2 ^ 64) ^ L * L * (7072 / 10000 / 2 ^ 64)

/-- `b_L = (1+δ)^L·2^{L/2}·ρ·Σ_{i<L} 2^{i/2}` of the ℓ2 FFT error, `ρ = √2·2⁻⁶⁴`. -/
noncomputable def bF (L : ℕ) : ℝ :=
  (1 + 7072 / 10000 / 2 ^ 64) ^ L * √(2 ^ L) * (√2 / 2 ^ 64) *
    ∑ i ∈ Finset.range L, √(2 ^ i)

theorem l2_zeta_mul {L : ℕ} (x : Out L → ℂ) : l2 (fun o => zeta L o * x o) = l2 x := by
  unfold l2
  simp only [norm_mul, norm_zeta, one_mul]

theorem sum_sqrt_two_pow_succ (L : ℕ) :
    ∑ i ∈ Finset.range (L + 1), √(2 ^ i : ℝ) = 1 + √2 * ∑ i ∈ Finset.range L, √(2 ^ i : ℝ) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, Real.sqrt_mul (by positivity), mul_comm]

/-- The step of `a_L` for any `δ ≥ 0`. -/
theorem aF_step_gen {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    (1 + δ) ^ L * L * δ + δ * (1 + (1 + δ) ^ L * L * δ) ≤
      (1 + δ) ^ (L + 1) * ((L + 1 : ℕ) : ℝ) * δ := by
  have hp1 : 1 ≤ (1 + δ) ^ L * (1 + δ) := by
    rw [← pow_succ]; exact one_le_pow₀ (by linarith)
  rw [pow_succ]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hp1 hδ]

theorem aF_step {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ = 7072 / 10000 / 2 ^ 64) (L : ℕ) :
    aF L + δ * (1 + aF L) ≤ aF (L + 1) := by
  subst hδ'
  exact aF_step_gen hδ L

/-- The step of `b_L` for any `δ, ρ ≥ 0`. -/
theorem bF_step_gen {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (L : ℕ) :
    (2 + √2 * δ) * ((1 + δ) ^ L * √(2 ^ L) * ρ * ∑ i ∈ Finset.range L, √(2 ^ i : ℝ)) +
        √2 * (√(2 ^ L) * ρ) ≤
      (1 + δ) ^ (L + 1) * √(2 ^ (L + 1)) * ρ * ∑ i ∈ Finset.range (L + 1), √(2 ^ i : ℝ) := by
  rw [sum_sqrt_two_pow_succ, pow_succ 2 L, Real.sqrt_mul (by positivity) 2, pow_succ]
  set S0 := ∑ i ∈ Finset.range L, √(2 ^ i : ℝ)
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hs20 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hs2' : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hk : 2 + √2 * δ ≤ 2 * (1 + δ) := by nlinarith [mul_le_mul_of_nonneg_right hs2' hδ]
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq : 0 ≤ (1 + δ) ^ L * √(2 ^ L : ℝ) * ρ * S0 := by positivity
  have hq2 : 0 ≤ √(2 ^ L : ℝ) * ρ := by positivity
  have hp1 : 1 ≤ (1 + δ) ^ L * (1 + δ) := by
    rw [← pow_succ]; exact one_le_pow₀ (by linarith)
  calc (2 + √2 * δ) * ((1 + δ) ^ L * √(2 ^ L) * ρ * S0) + √2 * (√(2 ^ L) * ρ)
      ≤ 2 * (1 + δ) * ((1 + δ) ^ L * √(2 ^ L) * ρ * S0) + √2 * (√(2 ^ L) * ρ) := by
        gcongr
    _ ≤ (1 + δ) ^ L * (1 + δ) * (√(2 ^ L) * √2) * ρ * (1 + √2 * S0) := by
        have e : (1 + δ) ^ L * (1 + δ) * (√(2 ^ L) * √2) * ρ * (1 + √2 * S0) =
            2 * (1 + δ) * ((1 + δ) ^ L * √(2 ^ L) * ρ * S0) +
              ((1 + δ) ^ L * (1 + δ)) * (√2 * (√(2 ^ L) * ρ)) := by
          linear_combination ((1 + δ) ^ L * (1 + δ) * √(2 ^ L) * ρ * S0) * hs2
        rw [e]
        have := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hs20 hq2)
        linarith

theorem bF_step {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hδ' : δ = 7072 / 10000 / 2 ^ 64)
    (hρ' : ρ = √2 / 2 ^ 64) (L : ℕ) :
    (2 + √2 * δ) * bF L + √2 * (√(2 ^ L) * ρ) ≤ bF (L + 1) := by
  subst hδ' hρ'
  exact bF_step_gen hδ hρ L

/-- **The ℓ2 error of `fftW`** (no word reduction, a nearest rule, tables within `0.7072·2⁻⁶⁴`
at the levels `< N`): `‖fftW a − â‖ ≤ a_L‖â‖ + b_L` for `L ≤ N`. -/
theorem lemmaF (hw : C.word = none) (hr : C.x.rm ≠ .floor) {N : ℕ}
    (htw : twOkN C.x.rc N = true) :
    ∀ L, L ≤ N → ∀ a : Fin (2 ^ L) → ℤ,
      l2 (cv (fftW C L a) - fftZ a) ≤ aF L * l2 (fftZ a) + bF L
  | 0, _, a => by
    have e : cv (fftW C 0 a) - fftZ a = 0 := by
      funext o
      simp only [cv, fftW, wr_none C hw, Cx.toC_ofInt, fftZ, fftE, Pi.sub_apply, Pi.zero_apply]
      simp [evalAt]
    rw [e, aF, bF]
    simp [l2]
  | L + 1, hL, a => by
    set δ : ℝ := 7072 / 10000 / 2 ^ 64
    set ρ : ℝ := √2 / 2 ^ 64
    have hδ : 0 ≤ δ := by positivity
    have hρ : 0 ≤ ρ := by positivity
    set u := fftW C L (evensZ a)
    set v := fftW C L (oddsZ a)
    set P := l2 (fftZ (evensZ a))
    set Q := l2 (fftZ (oddsZ a))
    set X := l2 (cv u - fftZ (evensZ a))
    set Y := l2 (cv v - fftZ (oddsZ a))
    have ihX : X ≤ aF L * P + bF L := lemmaF hw hr htw L (by omega) (evensZ a)
    have ihY : Y ≤ aF L * Q + bF L := lemmaF hw hr htw L (by omega) (oddsZ a)
    set p : Out L → ℂ := fun o => ((twB C.x.rc 64 L o).c.mul C.x.rm (v o)).toC
    have hcv : cv (fftW C (L + 1) a) = mergeL (cv u) p := by
      funext x
      obtain ⟨o, b⟩ := (x : Out L × Bool)
      simp only [cv, fftW]
      erw [memo_eq]
      cases b <;> simp only [wr_none C hw, mulW_none C hw, mergeL, Cx.toC_add, Cx.toC_sub,
        Bool.false_eq_true, ↓reduceIte, p, u, v, cv]
    have hz := (mergeL_fftZ a).symm
    have herr : cv (fftW C (L + 1) a) - fftZ a =
        mergeL (cv u - fftZ (evensZ a)) (p - fun o => zeta L o * fftZ (oddsZ a) o) := by
      rw [hcv, hz, mergeL_sub]
    have hA : l2 (fftZ a) ^ 2 = 2 * (P ^ 2 + Q ^ 2) := by
      rw [hz, l2_mergeL_sq, l2_zeta_mul]
    set wv : Out L → ℂ := p - fun o => zeta L o * fftZ (oddsZ a) o
    set r : Out L → ℂ := fun o => p o - (twB C.x.rc 64 L o).c.toC * cv v o
    set dv : Out L → ℂ := fun o => ((twB C.x.rc 64 L o).c.toC - zeta L o) * cv v o
    set ev : Out L → ℂ := cv v - fftZ (oddsZ a)
    have hwv : wv = r + dv + fun o => zeta L o * ev o := by
      funext o
      simp only [wv, r, dv, ev, Pi.add_apply, Pi.sub_apply]
      ring
    have hr' : l2 r ≤ √(2 ^ L) * ρ := by
      have := l2_le_const r ρ hρ fun o =>
        (RMode.cmul_err C.x.rm hr _ _).trans_eq (by simp only [ρ]; ring)
      rwa [card_out, Nat.cast_pow, Nat.cast_ofNat] at this
    have hv : l2 (cv v) ≤ Q + Y := by
      have e : cv v = fftZ (oddsZ a) + ev := by
        funext o
        simp only [ev, Pi.add_apply, Pi.sub_apply]
        ring
      rw [e]
      exact l2_add_le _ _
    have hdv : l2 dv ≤ δ * (Q + Y) :=
      (l2_mul_le _ (cv v) δ hδ fun o => tw_errN htw (by omega) o).trans
        (mul_le_mul_of_nonneg_left hv hδ)
    have hW : l2 wv ≤ Y + (√(2 ^ L) * ρ + δ * (Q + Y)) := by
      rw [hwv]
      refine (l2_add_le _ _).trans ?_
      rw [l2_zeta_mul]
      have := l2_add_le r dv
      linarith
    set Wr := √(2 ^ L) * ρ + δ * (Q + Y)
    have hX0 : 0 ≤ X := l2_nonneg _
    have hY0 : 0 ≤ Y := l2_nonneg _
    have hP0 : 0 ≤ P := l2_nonneg _
    have hQ0 : 0 ≤ Q := l2_nonneg _
    have haF : 0 ≤ aF L := by unfold aF; positivity
    have hbF : 0 ≤ bF L := by unfold bF; positivity
    have hWr : 0 ≤ Wr := by positivity
    set H := √(P ^ 2 + Q ^ 2)
    have hQH : Q ≤ H := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg P])
    have hAH : l2 (fftZ a) = √2 * H := by
      rw [← Real.sqrt_sq (l2_nonneg (fftZ a)), hA, Real.sqrt_mul (by norm_num)]
    have h1 : l2 (cv (fftW C (L + 1) a) - fftZ a) = √2 * √(X ^ 2 + l2 wv ^ 2) := by
      rw [herr, ← Real.sqrt_sq (l2_nonneg _), l2_mergeL_sq, Real.sqrt_mul (by norm_num)]
    have h2 : √(X ^ 2 + l2 wv ^ 2) ≤ √(X ^ 2 + Y ^ 2) + Wr := by
      have hw0 := l2_nonneg wv
      have := mink2 X 0 Y Wr
      simp only [add_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hWr] at this
      refine le_trans (Real.sqrt_le_sqrt ?_) this
      have : l2 wv ^ 2 ≤ (Y + Wr) ^ 2 := pow_le_pow_left₀ hw0 hW 2
      linarith
    have h3 : √(X ^ 2 + Y ^ 2) ≤ aF L * H + √2 * bF L := by
      have := mink2 (aF L * P) (bF L) (aF L * Q) (bF L)
      have e1 : √((aF L * P) ^ 2 + (aF L * Q) ^ 2) = aF L * H := by
        rw [show (aF L * P) ^ 2 + (aF L * Q) ^ 2 = aF L ^ 2 * (P ^ 2 + Q ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haF]
      have e2 : √(bF L ^ 2 + bF L ^ 2) = √2 * bF L := by
        rw [show bF L ^ 2 + bF L ^ 2 = 2 * bF L ^ 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hbF]
      rw [e1, e2] at this
      refine le_trans (Real.sqrt_le_sqrt ?_) this
      nlinarith [pow_le_pow_left₀ hX0 ihX 2, pow_le_pow_left₀ hY0 ihY 2]
    have hYH : Y ≤ aF L * H + bF L :=
      ihY.trans (by nlinarith [mul_le_mul_of_nonneg_left hQH haF])
    have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs20 : 0 ≤ √2 := Real.sqrt_nonneg _
    have ha1 : aF L + δ * (1 + aF L) ≤ aF (L + 1) := aF_step hδ rfl L
    have hb1 : (2 + √2 * δ) * bF L + √2 * (√(2 ^ L) * ρ) ≤ bF (L + 1) := bF_step hδ hρ rfl rfl L
    calc l2 (cv (fftW C (L + 1) a) - fftZ a) = √2 * √(X ^ 2 + l2 wv ^ 2) := h1
      _ ≤ √2 * (aF L * H + √2 * bF L + (√(2 ^ L) * ρ + δ * (H + (aF L * H + bF L)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hs20
          have : Wr ≤ √(2 ^ L) * ρ + δ * (H + (aF L * H + bF L)) := by
            simp only [Wr]; gcongr
          linarith
      _ = (aF L + δ * (1 + aF L)) * (√2 * H) +
            ((2 + √2 * δ) * bF L + √2 * (√(2 ^ L) * ρ)) := by
          linear_combination (bF L) * hs2
      _ ≤ aF (L + 1) * l2 (fftZ a) + bF (L + 1) := by
          rw [hAH]
          gcongr

end FalconPrecision.Exec
