import FalconPrecision.Exec.HybridTree

/-! `FalconPrecision.Errors.LDLHybrid`, `FalconPrecision.Exec.HybridTree`: the tree predicates,
`RealIn`, `RawKey.fgNormSq`, `RawKey.HybridLe`, `LTree.LeafIn`, `LTree.firstLeaf`, `amRe`, `hmRe`
and `RawKey.GpvLe` on small cases; Lemma 8 (inner levels, raw key, instances) and the αGPV leaf
range (means, raw key, instances, Falcon-512 boundary) depend only on the standard axioms. -/

open FalconPrecision.Errors FalconPrecision.Errors.FFTRec FalconPrecision.Errors.HopB
  FalconPrecision.Exec

example : (LTree.leaf 3).LeafSqrt 6 4 4 :=
  ⟨4, le_rfl, le_rfl, by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num⟩

example : (LTree.node (fun _ => (1 / 2 : ℂ)) (.leaf 1) (.leaf 1) : LTree 1).FactorLe
    (fun _ => 1 / 2) :=
  ⟨fun _ => by norm_num, trivial, trivial⟩

example : ¬ (LTree.node (fun _ => (1 : ℂ)) (.leaf 1) (.leaf 1) : LTree 1).FactorLe
    (fun _ => 1 / 2) :=
  fun h => by have := h.1 ((), false); norm_num at this

example : (LTree.node (fun _ => (1 / 2 : ℂ)) (.leaf 1) (.leaf 1) : LTree 1).FactorLe
    (fun j => if j = 0 then 1 / 2 else 0) :=
  ⟨fun _ => by norm_num, trivial, trivial⟩

example : ¬ (LTree.node (fun _ => (1 / 2 : ℂ)) (.leaf 1) (.leaf 1) : LTree 1).FactorLe
    (fun j => if j = 1 then 1 / 2 else 0) :=
  fun h => by have := h.1 ((), false); norm_num at this

example : RealIn 1 2 (fun _ : Out 0 => (3 / 2 : ℂ)) := fun _ => by norm_num

example : ¬ RealIn 1 2 (fun _ : Out 0 => Complex.I) := fun h => by
  have := (h ()).1; norm_num at this

example : let k : RawKey 0 := ⟨fun _ => 100, fun _ => 1, fun _ => -12289, fun _ => 0⟩
    (∀ o, k.fgNormSq o = 10001) ∧ k.HybridLe 4 := by
  intro k
  have h : ∀ o, k.fgNormSq o = 10001 := fun o => by
    simp [k, RawKey.fgNormSq, fftZ, FFSamp.fftE, FFTDef.evalAt, Fixed.pt]
    norm_num
  exact ⟨h, fun o => by rw [h]; norm_num⟩

example : (LTree.node (fun _ => (0 : ℂ)) (.leaf 1) (.leaf 2) : LTree 1).LeafIn 1 2 :=
  ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩

example : ¬ (LTree.node (fun _ => (0 : ℂ)) (.leaf 1) (.leaf 2) : LTree 1).LeafIn 1 (3 / 2) :=
  fun h => by have := h.2.2; norm_num at this

example : (LTree.node (fun _ => (0 : ℂ)) (.leaf 1) (.leaf 2) : LTree 1).firstLeaf = 1 := rfl

example : amRe (fun x : Out 1 => if x.2 then (3 : ℂ) else 1) = 2 ∧
    hmRe (fun x : Out 1 => if x.2 then (3 : ℂ) else 1) = 3 / 2 := by
  have : Unique (Out 0) := inferInstanceAs (Unique Unit)
  simp only [amRe, hmRe, sum_out_succ 0, Fintype.sum_unique]
  norm_num

example : let k : RawKey 0 := ⟨fun _ => 100, fun _ => 1, fun _ => -12289, fun _ => 0⟩
    k.GpvLe (10 / 9) ∧ ¬ k.GpvLe 1 := by
  intro k
  have : Unique (Out 0) := inferInstanceAs (Unique Unit)
  have h : ∀ o, k.fgNormSq o = 10001 := fun o => by
    simp [k, RawKey.fgNormSq, fftZ, FFSamp.fftE, FFTDef.evalAt, Fixed.pt]
    norm_num
  simp only [RawKey.GpvLe, Fintype.sum_unique, h]
  norm_num

/--
info: 'FalconPrecision.Errors.HopB.ffldl_child_hybrid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ffldl_child_hybrid

/--
info: 'FalconPrecision.Exec.RawKey.hybridLe_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.hybridLe_iff

/--
info: 'FalconPrecision.Exec.RawKey.d11_realIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.d11_realIn

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_hybrid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_hybrid

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_hybrid4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_hybrid4

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_hybrid1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_hybrid1024

/--
info: 'FalconPrecision.Errors.HopB.LTree.LeafSqrt.leafIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LTree.LeafSqrt.leafIn

/--
info: 'FalconPrecision.Errors.HopB.amRe_hmRe_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms amRe_hmRe_split

/--
info: 'FalconPrecision.Errors.HopB.ffldl_child_mean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ffldl_child_mean

/--
info: 'FalconPrecision.Errors.HopB.ffldl_child_firstLeaf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ffldl_child_firstLeaf

/--
info: 'FalconPrecision.Exec.RawKey.root_means' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.root_means

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_gpv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_gpv

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_gpv_leafIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_gpv_leafIn

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_gpv1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_gpv1024

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_gpv512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_gpv512

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_gpv512_min' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_gpv512_min

/--
info: 'FalconPrecision.Exec.gpv512_sigmaMin_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gpv512_sigmaMin_gap

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_firstLeaf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_firstLeaf

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_gpv_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_gpv_gap

/--
info: 'FalconPrecision.Exec.RawKey.trueTree_gpv512_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.trueTree_gpv512_gap

/--
info: 'FalconPrecision.Exec.gpv512_gap_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gpv512_gap_witness
