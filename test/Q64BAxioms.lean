/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Check64Sound

/-! The axioms of the B conjunct and of `check64_sound` (`FalconPrecision.Q64.BRun`,
`FalconPrecision.Q64.BBound`, `FalconPrecision.Q64.BDepth`, `FalconPrecision.Q64.BKey`,
`FalconPrecision.Q64.Check64Sound`, `FalconPrecision.Q64.mu_key_le`): the theorems depend only on
the standard axioms (`BTree.leafB_centre` on `propext` alone). -/

/--
info: 'FalconPrecision.Exec.outs_opsX_run' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.outs_opsX_run

/--
info: 'FalconPrecision.Exec.S_k1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.S_k1

/--
info: 'FalconPrecision.Exec.S_k0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.S_k0

/--
info: 'FalconPrecision.Exec.S_node' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.S_node

/--
info: 'FalconPrecision.Exec.RX_leafIns_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.RX_leafIns_lt

/--
info: 'FalconPrecision.Exec.RX_leafIns_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.RX_leafIns_ge

/--
info: 'FalconPrecision.Exec.RS_leafIns_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.RS_leafIns_lt

/--
info: 'FalconPrecision.Exec.RS_leafIns_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.RS_leafIns_ge

/--
info: 'FalconPrecision.Exec.splitE_cv_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_cv_sub

/--
info: 'FalconPrecision.Exec.telescope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.telescope

/--
info: 'FalconPrecision.Exec.RMode.e_of_ne_floor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.RMode.e_of_ne_floor

/--
info: 'FalconPrecision.Exec.Cx.half_err_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Cx.half_err_near

/--
info: 'FalconPrecision.Exec.Cx.divq_err'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Cx.divq_err'

/--
info: 'FalconPrecision.Exec.mulW_err' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mulW_err

/--
info: 'FalconPrecision.Exec.eSplit_fst_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.eSplit_fst_le

/--
info: 'FalconPrecision.Exec.eSplit_snd_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.eSplit_snd_le

/--
info: 'FalconPrecision.Exec.eUpd_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.eUpd_le

/--
info: 'FalconPrecision.Exec.l2_zeta_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_zeta_mul

/--
info: 'FalconPrecision.Exec.sum_sqrt_two_pow_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sum_sqrt_two_pow_succ

/--
info: 'FalconPrecision.Exec.aF_step_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.aF_step_gen

/--
info: 'FalconPrecision.Exec.aF_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.aF_step

/--
info: 'FalconPrecision.Exec.bF_step_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.bF_step_gen

/--
info: 'FalconPrecision.Exec.bF_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.bF_step

/--
info: 'FalconPrecision.Exec.lemmaF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.lemmaF

/--
info: 'FalconPrecision.Exec.sqrt_sum_add_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_sum_add_sq_le

/--
info: 'FalconPrecision.Exec.sqrt_sum_sq_le_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_sum_sq_le_of

/--
info: 'FalconPrecision.Exec.sqrt_sum_mul_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_sum_mul_sq

/--
info: 'FalconPrecision.Exec.sqrt_sum_const_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_sum_const_sq

/--
info: 'FalconPrecision.Exec.sum_range_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sum_range_two_mul

/--
info: 'FalconPrecision.Exec.sqrt_wnormSq_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_wnormSq_add_le

/--
info: 'FalconPrecision.Exec.wnormSq_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wnormSq_neg

/--
info: 'FalconPrecision.Exec.wnormSq_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wnormSq_blocks

/--
info: 'FalconPrecision.Exec.pn_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.pn_nonneg

/--
info: 'FalconPrecision.Exec.pn_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.pn_add_le

/--
info: 'FalconPrecision.Exec.pn_splitE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.pn_splitE

/--
info: 'FalconPrecision.Exec.l2_mergeP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_mergeP

/--
info: 'FalconPrecision.Exec.l2_sub_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_sub_pair

/--
info: 'FalconPrecision.Exec.lam2x2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.lam2x2

/--
info: 'FalconPrecision.Exec.Nd.U_node' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.U_node

/--
info: 'FalconPrecision.Exec.Nd.Inv.k1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.Inv.k1

/--
info: 'FalconPrecision.Exec.Nd.Inv.k0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.Inv.k0

/--
info: 'FalconPrecision.Exec.slotD_facts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotD_facts

/--
info: 'FalconPrecision.Exec.foldOut_join_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.foldOut_join_le

/--
info: 'FalconPrecision.Exec.Nd.node_facts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.node_facts

/--
info: 'FalconPrecision.Exec.child_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.child_sum_le

/--
info: 'FalconPrecision.Exec.child_pn_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.child_pn_le

/--
info: 'FalconPrecision.Exec.eSplit_pn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.eSplit_pn

/--
info: 'FalconPrecision.Exec.Nd.offset_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.offset_le

/--
info: 'FalconPrecision.Exec.sqrt_two_mul_mul_sqrt_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_two_mul_mul_sqrt_pow

/--
info: 'FalconPrecision.Exec.sqrt_two_mul_mul_sqrt_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_two_mul_mul_sqrt_two

/--
info: 'FalconPrecision.Exec.Nd.layer_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.layer_le

/--
info: 'FalconPrecision.Exec.Nd.lc_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.lc_le

/--
info: 'FalconPrecision.Exec.Nd.lam_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.lam_nonneg

/--
info: 'FalconPrecision.Exec.Nd.eu_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.eu_le

/--
info: 'FalconPrecision.Exec.Nd.xu_eu_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.xu_eu_le

/--
info: 'FalconPrecision.Exec.Nd.dl_k1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.dl_k1

/--
info: 'FalconPrecision.Exec.Nd.dl_k0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.dl_k0

/--
info: 'FalconPrecision.Exec.Nd.pn_x_k1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.pn_x_k1

/--
info: 'FalconPrecision.Exec.Nd.pn_x_k0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.pn_x_k0

/--
info: 'FalconPrecision.Exec.kids_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.kids_two_mul

/--
info: 'FalconPrecision.Exec.kids_two_mul_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.kids_two_mul_add_one

/--
info: 'FalconPrecision.Exec.sum_kids' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sum_kids

/--
info: 'FalconPrecision.Exec.kids_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.kids_app

/--
info: 'FalconPrecision.Exec.DomF.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.DomF.congr

/--
info: 'FalconPrecision.Exec.DomF.app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.DomF.app

/--
info: 'FalconPrecision.Exec.domF_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.domF_root

/--
info: 'FalconPrecision.Exec.depth_arith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_arith

/--
info: 'FalconPrecision.Exec.depth_arith2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_arith2

/--
info: 'FalconPrecision.Exec.le_upR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.le_upR

/--
info: 'FalconPrecision.Exec.le_sqrtUB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.le_sqrtUB

/--
info: 'FalconPrecision.Exec.aF_le_aLF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.aF_le_aLF

/--
info: 'FalconPrecision.Exec.list_sum_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.list_sum_range

/--
info: 'FalconPrecision.Exec.bF_le_bLF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.bF_le_bLF

/--
info: 'FalconPrecision.Exec.lvTerms_cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.lvTerms_cons

/--
info: 'FalconPrecision.Exec.sqrt_eq_of_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_eq_of_sq

/--
info: 'FalconPrecision.Exec.le_up_div_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.le_up_div_mul

/--
info: 'FalconPrecision.Exec.σminQ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.σminQ_eq

/--
info: 'FalconPrecision.Exec.depth_ops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_ops

/--
info: 'FalconPrecision.Exec.depth_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_next

/--
info: 'FalconPrecision.Exec.depth_layer_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_layer_sum

/--
info: 'FalconPrecision.Exec.depth_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_layer

/--
info: 'FalconPrecision.Exec.forest_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.forest_le

/--
info: 'FalconPrecision.Exec.root_premises' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_premises

/--
info: 'FalconPrecision.Exec.fftW_cOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.fftW_cOf

/--
info: 'FalconPrecision.Exec.targetX_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.targetX_eq

/--
info: 'FalconPrecision.Exec.rootSlot_facts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.rootSlot_facts

/--
info: 'FalconPrecision.Exec.foldOut_root_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.foldOut_root_le

/--
info: 'FalconPrecision.Exec.l2_fftZ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_fftZ_le

/--
info: 'FalconPrecision.Exec.l2_const_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_const_mul

/--
info: 'FalconPrecision.Exec.l2_le_32' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_le_32

/--
info: 'FalconPrecision.Exec.root_w' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_w

/--
info: 'FalconPrecision.Exec.root_slot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_slot

/--
info: 'FalconPrecision.Exec.root_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_parts

/--
info: 'FalconPrecision.Exec.root_ops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_ops

/--
info: 'FalconPrecision.Exec.gram_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.gram_aligned

/--
info: 'FalconPrecision.Exec.sqrt_div_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_div_root

/--
info: 'FalconPrecision.Exec.root_energy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_energy

/--
info: 'FalconPrecision.Q64.check64_acc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_acc

/--
info: 'FalconPrecision.Q64.t0E_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.t0E_eq

/--
info: 'FalconPrecision.Q64.t1E_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.t1E_eq

/--
info: 'FalconPrecision.Q64.R_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.R_le

/--
info: 'FalconPrecision.Q64.ctil_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.ctil_eq

/--
info: 'FalconPrecision.Q64.rAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.rAt_eq

/--
info: 'FalconPrecision.Q64.RSk_im' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.RSk_im

/--
info: 'FalconPrecision.Q64.greedy_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.greedy_spec

/--
info: 'FalconPrecision.Q64.sigma_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sigma_le

/--
info: 'FalconPrecision.Q64.hY_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hY_of

/--
info: 'FalconPrecision.Q64.r_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r_small

/--
info: 'FalconPrecision.Q64.hcheck_B_check64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_B_check64

/--
info: 'FalconPrecision.Exec.BTree.leafB_centre' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.BTree.leafB_centre

/--
info: 'FalconPrecision.Exec.BTree.leafB_holds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.BTree.leafB_holds

/--
info: 'FalconPrecision.Exec.leafD_facts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.leafD_facts

/--
info: 'FalconPrecision.Q64.hcheck_D_check64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_D_check64

/--
info: 'FalconPrecision.Q64.check64_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_sound

/--
info: 'FalconPrecision.Q64.mu_key_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.mu_key_le
