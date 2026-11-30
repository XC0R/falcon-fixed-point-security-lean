/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Final1024

/-! The axioms of the Falcon-1024 theorem at `2⁶⁴` signing attempts
(`FalconPrecision.Q64.Final1024`): the theorems depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Q64.q64FromHyps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64FromHyps

/--
info: 'FalconPrecision.Q64.gaussSum_mem_falcon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.gaussSum_mem_falcon

/--
info: 'FalconPrecision.Q64.boxTail_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.boxTail_le

/--
info: 'FalconPrecision.Q64.box1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.box1024

/--
info: 'FalconPrecision.Q64.wtail1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.wtail1024

/--
info: 'FalconPrecision.Q64.h2a1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h2a1024

/--
info: 'FalconPrecision.Q64.h2b1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h2b1024

/--
info: 'FalconPrecision.Q64.hbudget1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hbudget1024

/--
info: 'FalconPrecision.Q64.meaningful1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.meaningful1024

/--
info: 'FalconPrecision.Q64.htail1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.htail1024

/--
info: 'FalconPrecision.Q64.q64Final1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final1024

/--
info: 'FalconPrecision.Q64.worlds1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.worlds1024

/--
info: 'FalconPrecision.Errors.GaussTail.tail_le_falcon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Errors.GaussTail.tail_le_falcon
