/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.R0_512
import FalconPrecision.Q64.SamplerHS512
import FalconPrecision.Q64.Final1024

/-! The axioms of `HS` and `R0` at Falcon-512 and of the stored-leaf floor generalisation
(`FalconPrecision.Q64.SamplerTail`, `FalconPrecision.Q64.SamplerHS`,
`FalconPrecision.Q64.SamplerHS512`, `FalconPrecision.Q64.R0`, `FalconPrecision.Q64.R0_512`), with
the Falcon-1024 theorems re-derived from it: the theorems depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Exec.pair_weight_check01' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.pair_weight_check01

/--
info: 'FalconPrecision.Exec.pair_weight_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.pair_weight_leG

/--
info: 'FalconPrecision.Exec.compl_candC_sharpG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.compl_candC_sharpG

/--
info: 'FalconPrecision.Exec.mass_candC_sharpG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mass_candC_sharpG

/--
info: 'FalconPrecision.Exec.pair_weight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.pair_weight_le

/--
info: 'FalconPrecision.Exec.compl_candC_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.compl_candC_sharp

/--
info: 'FalconPrecision.Exec.mass_candC_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mass_candC_sharp

/--
info: 'FalconPrecision.Q64.hs_boundG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hs_boundG

/--
info: 'FalconPrecision.Q64.floor1024_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.floor1024_ok

/--
info: 'FalconPrecision.Q64.hs_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hs_bound

/--
info: 'FalconPrecision.Q64.hs_coreG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hs_coreG

/--
info: 'FalconPrecision.Q64.sampIn_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sampIn_bounds

/--
info: 'FalconPrecision.Q64.add_zOf_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.add_zOf_eq_self

/--
info: 'FalconPrecision.Q64.hs_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hs_core

/--
info: 'FalconPrecision.Q64.hs1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hs1024

/--
info: 'FalconPrecision.Q64.wQ512_check01' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.wQ512_check01

/--
info: 'FalconPrecision.Q64.wQ512_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.wQ512_check

/--
info: 'FalconPrecision.Q64.nx512_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.nx512_check

/--
info: 'FalconPrecision.Q64.cert72_512_tlo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_tlo

/--
info: 'FalconPrecision.Q64.cert72_512_vhi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_vhi

/--
info: 'FalconPrecision.Q64.cert72_512_vlo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_vlo

/--
info: 'FalconPrecision.Q64.cert72_512_eta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_eta

/--
info: 'FalconPrecision.Q64.cert72_512_beta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_beta

/--
info: 'FalconPrecision.Q64.cert72_512_C' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_C

/--
info: 'FalconPrecision.Q64.cert72_512_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_sum

/--
info: 'FalconPrecision.Q64.cert72_512_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert72_512_ok

/--
info: 'FalconPrecision.Q64.cert79_512_tlo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_tlo

/--
info: 'FalconPrecision.Q64.cert79_512_vhi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_vhi

/--
info: 'FalconPrecision.Q64.cert79_512_vlo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_vlo

/--
info: 'FalconPrecision.Q64.cert79_512_eta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_eta

/--
info: 'FalconPrecision.Q64.cert79_512_beta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_beta

/--
info: 'FalconPrecision.Q64.cert79_512_C' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_C

/--
info: 'FalconPrecision.Q64.cert79_512_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_sum

/--
info: 'FalconPrecision.Q64.cert79_512_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.cert79_512_ok

/--
info: 'FalconPrecision.Q64.hs512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hs512

/--
info: 'FalconPrecision.Q64.eps_nonneg_of_HSG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.eps_nonneg_of_HSG

/--
info: 'FalconPrecision.Q64.eps_nonneg_of_HS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.eps_nonneg_of_HS

/--
info: 'FalconPrecision.Q64.sampler_hopEpsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sampler_hopEpsG

/--
info: 'FalconPrecision.Q64.sampler_hopEps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sampler_hopEps

/--
info: 'FalconPrecision.Q64.exec64G_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.exec64G_eq

/--
info: 'FalconPrecision.Q64.r0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r0

/--
info: 'FalconPrecision.Q64.pathSum_embed64_512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.pathSum_embed64_512

/--
info: 'FalconPrecision.Q64.r0_512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r0_512

/--
info: 'FalconPrecision.Q64.q64Final1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final1024
