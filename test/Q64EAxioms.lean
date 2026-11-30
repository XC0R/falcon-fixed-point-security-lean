/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Embed512
import FalconPrecision.Q64.Final1024

/-! The axioms of the call embedding at every size (`FalconPrecision.Q64.Embed`,
`FalconPrecision.Q64.Calls`, `FalconPrecision.Q64.Runs`, `FalconPrecision.Q64.Embed512`), with the
Falcon-1024 theorems re-derived from it: the theorems depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Q64.leafRel_keyG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.leafRel_keyG

/--
info: 'FalconPrecision.Q64.signE_pathNG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.signE_pathNG

/--
info: 'FalconPrecision.Q64.embedE_specG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE_specG

/--
info: 'FalconPrecision.Q64.embedE_toG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE_toG

/--
info: 'FalconPrecision.Q64.leafRel_key64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.leafRel_key64

/--
info: 'FalconPrecision.Q64.signE_pathN' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.signE_pathN

/--
info: 'FalconPrecision.Q64.embedE_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE_spec

/--
info: 'FalconPrecision.Q64.next_isSome_of_ltG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.next_isSome_of_ltG

/--
info: 'FalconPrecision.Q64.inBox_snocG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.inBox_snocG

/--
info: 'FalconPrecision.Q64.inBox_extendG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.inBox_extendG

/--
info: 'FalconPrecision.Q64.next_isSome_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.next_isSome_of_lt

/--
info: 'FalconPrecision.Q64.inBox_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.inBox_snoc

/--
info: 'FalconPrecision.Q64.inBox_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.inBox_extend

/--
info: 'FalconPrecision.Q64.next_embedEG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.next_embedEG

/--
info: 'FalconPrecision.Q64.embedE_callG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE_callG

/--
info: 'FalconPrecision.Q64.σs_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σs_eqG

/--
info: 'FalconPrecision.Q64.σt_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σt_eqG

/--
info: 'FalconPrecision.Q64.σs_rangeG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σs_rangeG

/--
info: 'FalconPrecision.Q64.next_embedE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.next_embedE

/--
info: 'FalconPrecision.Q64.embedE_call' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE_call

/--
info: 'FalconPrecision.Q64.σs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σs_eq

/--
info: 'FalconPrecision.Q64.σt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σt_eq

/--
info: 'FalconPrecision.Q64.σs_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σs_range

/--
info: 'FalconPrecision.Q64.embedE512_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE512_spec

/--
info: 'FalconPrecision.Q64.q64Final1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final1024

/--
info: 'FalconPrecision.Q64.CallEmbedG.to1024_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.CallEmbedG.to1024_next

/--
info: 'FalconPrecision.Q64.embedE_next_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE_next_eq

/--
info: 'FalconPrecision.Q64.σs_eq_σsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σs_eq_σsG

/--
info: 'FalconPrecision.Q64.σt_eq_σtG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σt_eq_σtG

/--
info: 'FalconPrecision.Q64.embedE512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedE512_eq
