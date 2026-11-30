/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Final512

/-! The axioms of the Falcon-512 theorem at `2⁶⁴` signing attempts
(`FalconPrecision.Q64.Final512`): the theorems depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Q64.q64FromHyps512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64FromHyps512

/--
info: 'FalconPrecision.Q64.boxTail512_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.boxTail512_le

/--
info: 'FalconPrecision.Q64.box512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.box512

/--
info: 'FalconPrecision.Q64.wtail512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.wtail512

/--
info: 'FalconPrecision.Q64.htail512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.htail512

/--
info: 'FalconPrecision.Q64.h2a512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h2a512

/--
info: 'FalconPrecision.Q64.h2b512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h2b512

/--
info: 'FalconPrecision.Q64.hbudget512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hbudget512

/--
info: 'FalconPrecision.Q64.meaningful512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.meaningful512

/--
info: 'FalconPrecision.Q64.q64Final512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final512

/--
info: 'FalconPrecision.Q64.worlds512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.worlds512

/--
info: 'FalconPrecision.Q64.q64Final1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final1024

open FalconPrecision.Exec FalconPrecision.Q64 in
/-- The proved Falcon-512 theorem as an instance of the generic target. -/
theorem q64Final512_generic :
    Q64FinalG.{0} 8 params512 falcon512S 126 128 cS1024 η₁512 (check64_512 Θ1024) :=
  (q64Final512_eq.{0} 128 cS1024 η₁512 (check64_512 Θ1024)) ▸ q64Final512.{0}

/--
info: 'q64Final512_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms q64Final512_generic
