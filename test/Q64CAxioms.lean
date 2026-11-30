/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Exec.Check64G
import FalconPrecision.Q64.Final1024

/-! The axioms of the size-generic extended key check (`FalconPrecision.Exec.Check64G`): its
Falcon-1024 instance is `check64` (`check64_eqG`), its Falcon-512 instance `check64_512`; the
theorems depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Exec.passAG_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.passAG_eq

/--
info: 'FalconPrecision.Exec.keyDAG_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.keyDAG_eq

/--
info: 'FalconPrecision.Exec.check64FastG_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.check64FastG_eq

/--
info: 'FalconPrecision.Exec.slotD_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotD_eqG

/--
info: 'FalconPrecision.Exec.nodeD_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.nodeD_eqG

/--
info: 'FalconPrecision.Exec.muPass_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muPass_eqG

/--
info: 'FalconPrecision.Exec.keyD_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.keyD_eqG

/--
info: 'FalconPrecision.Exec.chatG_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.chatG_nine

/--
info: 'FalconPrecision.Exec.qW_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.qW_eqG

/--
info: 'FalconPrecision.Exec.wBar_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wBar_eqG

/--
info: 'FalconPrecision.Exec.rootUp_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.rootUp_eqG

/--
info: 'FalconPrecision.Exec.delta0_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.delta0_eqG

/--
info: 'FalconPrecision.Exec.e0_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.e0_eqG

/--
info: 'FalconPrecision.Exec.t10_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.t10_eqG

/--
info: 'FalconPrecision.Exec.lvTerms_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.lvTerms_eqG

/--
info: 'FalconPrecision.Exec.rUp_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.rUp_eqG

/--
info: 'FalconPrecision.Exec.krB_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.krB_eqG

/--
info: 'FalconPrecision.Exec.acceptB_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.acceptB_eqG

/--
info: 'FalconPrecision.Exec.check64_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.check64_eqG

/--
info: 'FalconPrecision.Exec.check64Fast512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.check64Fast512_eq
