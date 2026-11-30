/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Target512
import FalconPrecision.Q64.Final1024

/-! The axioms of the bridges between `FalconPrecision.Q64.Target` and the generic statements
(`FalconPrecision.Q64.TargetG`, `FalconPrecision.Q64.Target512`): the bridges proved beyond `rfl`
depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Q64.scope1024_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.scope1024_eq

/--
info: 'FalconPrecision.Q64.embedS1024_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedS1024_eq

/--
info: 'FalconPrecision.Q64.execImplS1024_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.execImplS1024_eq

/--
info: 'FalconPrecision.Q64.embed64_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embed64_eq

/--
info: 'FalconPrecision.Q64.execImpl64_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.execImpl64_eq

/--
info: 'FalconPrecision.Q64.q64Target1024_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Target1024_eq

/--
info: 'FalconPrecision.Q64.q64Final1024_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final1024_eq

/--
info: 'FalconPrecision.Q64.callEmbedSpec_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.callEmbedSpec_eq

/--
info: 'FalconPrecision.Q64.implQ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.implQ_eq

/--
info: 'FalconPrecision.Q64.implG_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.implG_eq

/--
info: 'FalconPrecision.Q64.hLin_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hLin_eq

/--
info: 'FalconPrecision.Q64.hTail_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hTail_eq

/--
info: 'FalconPrecision.Q64.hCheck_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hCheck_eq

/--
info: 'FalconPrecision.Q64.hBudget_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hBudget_eq

/--
info: 'FalconPrecision.Q64.h0_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h0_eq

/--
info: 'FalconPrecision.Q64.h1_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h1_eq

/--
info: 'FalconPrecision.Q64.h2a_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h2a_eq

/--
info: 'FalconPrecision.Q64.h2b_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.h2b_eq

/--
info: 'FalconPrecision.Q64.r0_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r0_eq

/--
info: 'FalconPrecision.Q64.r1_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r1_eq

/--
info: 'FalconPrecision.Q64.r2a_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2a_eq

/--
info: 'FalconPrecision.Q64.r2b_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2b_eq

/--
info: 'FalconPrecision.Q64.tail414_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tail414_eq

/--
info: 'FalconPrecision.Q64.q64Assembly_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Assembly_eq

/--
info: 'FalconPrecision.Q64.q64FromHyps_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64FromHyps_eq

/--
info: 'FalconPrecision.Q64.toGood_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.toGood_eq

/--
info: 'FalconPrecision.Q64.embedSImpl_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedSImpl_eq

/--
info: 'FalconPrecision.Q64.embedS_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedS_eq

/--
info: 'FalconPrecision.Q64.embedImpl_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embedImpl_eq

/--
info: 'FalconPrecision.Q64.embed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embed_eq

/--
info: 'FalconPrecision.Q64.execImplS_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.execImplS_eq

/--
info: 'FalconPrecision.Q64.embed64Impl512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embed64Impl512_eq

/--
info: 'FalconPrecision.Q64.embed64_512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.embed64_512_eq

/--
info: 'FalconPrecision.Q64.scope512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.scope512_eq

/--
info: 'FalconPrecision.Q64.q64Target512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Target512_eq

/--
info: 'FalconPrecision.Q64.q64Final512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final512_eq

/--
info: 'FalconPrecision.Q64.q64Final512_of_fromHyps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final512_of_fromHyps

open FalconPrecision.Exec FalconPrecision.Q64 in
/-- The proved Falcon-1024 theorem as an instance of the generic target. -/
theorem q64Final1024_generic :
    Q64FinalG.{0} 9 params1024 falcon1024S 254 256 cS1024 η₁1024 (check64 Θ1024) :=
  (q64Final1024_eq.{0} 256 cS1024 η₁1024 (check64 Θ1024)) ▸ q64Final1024.{0}

/--
info: 'q64Final1024_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms q64Final1024_generic
