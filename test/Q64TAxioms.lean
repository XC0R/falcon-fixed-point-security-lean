/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Tail512
import FalconPrecision.Q64.Final1024

/-! The axioms of `Tail414`, `R1`, `R2a`, `R2b` and `Q64Assembly` at every size
(`FalconPrecision.Q64.Tail`, `Reductions`, `Assembly`, `Tail512`), with the Falcon-1024 theorems
re-derived from them and `q64Final1024`: the theorems depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Q64.tail_constsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tail_constsG

/--
info: 'FalconPrecision.Q64.lintegral_exp_le_of_sumG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lintegral_exp_le_of_sumG

/--
info: 'FalconPrecision.Q64.gauss_box_le_boxTailG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.gauss_box_le_boxTailG

/--
info: 'FalconPrecision.Q64.rAt_takeG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.rAt_takeG

/--
info: 'FalconPrecision.Q64.remR_takeG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.remR_takeG

/--
info: 'FalconPrecision.Q64.remR_appendG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.remR_appendG

/--
info: 'FalconPrecision.Q64.eAt_appendG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.eAt_appendG

/--
info: 'FalconPrecision.Q64.eAt_append_selfG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.eAt_append_selfG

/--
info: 'FalconPrecision.Q64.offX_append_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.offX_append_leG

/--
info: 'FalconPrecision.Q64.offX_append_ltG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.offX_append_ltG

/--
info: 'FalconPrecision.Q64.varV_of_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.varV_of_leG

/--
info: 'FalconPrecision.Q64.varV_succG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.varV_succG

/--
info: 'FalconPrecision.Q64.varV_nonnegG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.varV_nonnegG

/--
info: 'FalconPrecision.Q64.tailE_append_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailE_append_leG

/--
info: 'FalconPrecision.Q64.tailE_append_ltG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailE_append_ltG

/--
info: 'FalconPrecision.Q64.offX_eq_zeroG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.offX_eq_zeroG

/--
info: 'FalconPrecision.Q64.tailPhi_nilG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailPhi_nilG

/--
info: 'FalconPrecision.Q64.lin_atG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lin_atG

/--
info: 'FalconPrecision.Q64.σs_posG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σs_posG

/--
info: 'FalconPrecision.Q64.sum_le_wtail_of_smallG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sum_le_wtail_of_smallG

/--
info: 'FalconPrecision.Q64.one_le_tailZG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.one_le_tailZG

/--
info: 'FalconPrecision.Q64.one_le_tailPhi_of_largeG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.one_le_tailPhi_of_largeG

/--
info: 'FalconPrecision.Q64.one_le_tailPhi_of_fireG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.one_le_tailPhi_of_fireG

/--
info: 'FalconPrecision.Q64.lintegral_tailZ_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lintegral_tailZ_leG

/--
info: 'FalconPrecision.Q64.lintegral_tailPhi_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lintegral_tailPhi_leG

/--
info: 'FalconPrecision.Q64.tailInv_snocG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailInv_snocG

/--
info: 'FalconPrecision.Q64.tail414G' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tail414G

/--
info: 'FalconPrecision.Q64.sign_eq_pure_noneG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sign_eq_pure_noneG

/--
info: 'FalconPrecision.Q64.r1G' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r1G

/--
info: 'FalconPrecision.Q64.r2bG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2bG

/--
info: 'FalconPrecision.Q64.r2aG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2aG

/--
info: 'FalconPrecision.Q64.q64AssemblyG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64AssemblyG

/--
info: 'FalconPrecision.Q64.tail414_512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tail414_512

/--
info: 'FalconPrecision.Q64.r1_512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r1_512

/--
info: 'FalconPrecision.Q64.r2a512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2a512

/--
info: 'FalconPrecision.Q64.r2b512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2b512

/--
info: 'FalconPrecision.Q64.q64Assembly512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Assembly512

/--
info: 'FalconPrecision.Q64.tail_consts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tail_consts

/--
info: 'FalconPrecision.Q64.lintegral_exp_le_of_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lintegral_exp_le_of_sum

/--
info: 'FalconPrecision.Q64.gauss_box_le_boxTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.gauss_box_le_boxTail

/--
info: 'FalconPrecision.Q64.rAt_take' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.rAt_take

/--
info: 'FalconPrecision.Q64.remR_take' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.remR_take

/--
info: 'FalconPrecision.Q64.remR_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.remR_append

/--
info: 'FalconPrecision.Q64.eAt_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.eAt_append

/--
info: 'FalconPrecision.Q64.eAt_append_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.eAt_append_self

/--
info: 'FalconPrecision.Q64.offX_append_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.offX_append_le

/--
info: 'FalconPrecision.Q64.offX_append_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.offX_append_lt

/--
info: 'FalconPrecision.Q64.varV_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.varV_of_le

/--
info: 'FalconPrecision.Q64.varV_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.varV_succ

/--
info: 'FalconPrecision.Q64.varV_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.varV_nonneg

/--
info: 'FalconPrecision.Q64.tailE_append_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailE_append_le

/--
info: 'FalconPrecision.Q64.tailE_append_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailE_append_lt

/--
info: 'FalconPrecision.Q64.offX_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.offX_eq_zero

/--
info: 'FalconPrecision.Q64.tailPhi_nil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailPhi_nil

/--
info: 'FalconPrecision.Q64.lin_at' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lin_at

/--
info: 'FalconPrecision.Q64.σs_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.σs_pos

/--
info: 'FalconPrecision.Q64.sum_le_wtail_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sum_le_wtail_of_small

/--
info: 'FalconPrecision.Q64.one_le_tailZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.one_le_tailZ

/--
info: 'FalconPrecision.Q64.one_le_tailPhi_of_large' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.one_le_tailPhi_of_large

/--
info: 'FalconPrecision.Q64.one_le_tailPhi_of_fire' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.one_le_tailPhi_of_fire

/--
info: 'FalconPrecision.Q64.lintegral_tailZ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lintegral_tailZ_le

/--
info: 'FalconPrecision.Q64.lintegral_tailPhi_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.lintegral_tailPhi_le

/--
info: 'FalconPrecision.Q64.tailInv_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tailInv_snoc

/--
info: 'FalconPrecision.Q64.tail414' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.tail414

/--
info: 'FalconPrecision.Q64.r1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r1

/--
info: 'FalconPrecision.Q64.r2b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2b

/--
info: 'FalconPrecision.Q64.r2a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r2a

/--
info: 'FalconPrecision.Q64.q64Assembly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Assembly

/--
info: 'FalconPrecision.Q64.q64Final1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final1024
