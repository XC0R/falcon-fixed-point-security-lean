import FalconPrecision.Exec.ExpandErrTree

/-! `FalconPrecision.Exec.ExpandErr`, `ExpandErrTree`: `RMode.rdiv` of zero, `CTree.NearT` on
leaves; the error and tree theorems depend only on the standard axioms. -/

open FalconPrecision.Exec FalconPrecision.Errors.HopB

example : RMode.halfUp.rdiv 0 3 = 0 ∧ RMode.halfUp.rdiv 0 0 = 1 := by decide

example : (CTree.leaf (⟨2 ^ 64⟩ : Fx 64)).NearT (fun _ => 0) 0 (LTree.leaf 1) := by
  norm_num [CTree.NearT, Fx.toReal]

/--
info: 'FalconPrecision.Exec.Cx.divR_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cx.divR_err

/--
info: 'FalconPrecision.Exec.fftC_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fftC_err

/--
info: 'FalconPrecision.Exec.xgram00_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xgram00_rel

/--
info: 'FalconPrecision.Exec.xrootL_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xrootL_err

/--
info: 'FalconPrecision.Exec.xrootD_ntru_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xrootD_ntru_err

/--
info: 'FalconPrecision.Exec.xrootD_plain_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xrootD_plain_err

/--
info: 'FalconPrecision.Exec.xsplit_hm_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_hm_err

/--
info: 'FalconPrecision.Exec.xsplit_factor_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_factor_err

/--
info: 'FalconPrecision.Exec.xleaf_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xleaf_err

/--
info: 'FalconPrecision.Exec.xstep_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xstep_rel

/--
info: 'FalconPrecision.Exec.ldlC_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldlC_near

/--
info: 'FalconPrecision.Exec.expandC_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expandC_near

/--
info: 'FalconPrecision.Exec.storeC_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeC_near

/--
info: 'FalconPrecision.Exec.RawKey.norm_fft_le_of_hybridLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.norm_fft_le_of_hybridLe

/--
info: 'FalconPrecision.Exec.storeC_near512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeC_near512

/--
info: 'FalconPrecision.Exec.storeC_near1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeC_near1024

/--
info: 'FalconPrecision.Exec.storeC_ok512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeC_ok512

/--
info: 'FalconPrecision.Exec.storeC_ok1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeC_ok1024
