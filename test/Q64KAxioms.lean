/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Check64Sound512
import FalconPrecision.Q64.Final1024

/-! The axioms of `HLin` and `HCheck` at every size (`FalconPrecision.Q64.Lin`, `Mu`, `MuCheck`,
`BBound`, `BDepth`, `BKey`, `Check64Sound`, `Check64Sound512`), with the Falcon-1024 theorems
re-derived from them and `q64Final1024`: the theorems depend only on the standard axioms. -/

/--
info: 'FalconPrecision.Q64.trueTree_toKeyBPG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.trueTree_toKeyBPG

/--
info: 'FalconPrecision.Q64.gram00_toKeyBPG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.gram00_toKeyBPG

/--
info: 'FalconPrecision.Q64.hlinG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hlinG

/--
info: 'FalconPrecision.Q64.linE_toG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.linE_toG

/--
info: 'FalconPrecision.Q64.mu_key_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.mu_key_leG

/--
info: 'FalconPrecision.Q64.hcheck_muG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_muG

/--
info: 'FalconPrecision.Exec.slotM_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotM_leG

/--
info: 'FalconPrecision.Exec.slotM_holdsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotM_holdsG

/--
info: 'FalconPrecision.Exec.muPass_lengthG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muPass_lengthG

/--
info: 'FalconPrecision.Exec.muData_muOkG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muData_muOkG

/--
info: 'FalconPrecision.Exec.muData_sumSG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muData_sumSG

/--
info: 'FalconPrecision.Exec.storeB_muOkG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.storeB_muOkG

/--
info: 'FalconPrecision.Exec.sumS_le_sUpG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sumS_le_sUpG

/--
info: 'FalconPrecision.Q64.check64_toG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_toG

/--
info: 'FalconPrecision.Q64.check64_muOkG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_muOkG

/--
info: 'FalconPrecision.Q64.hcheck_mu_check64G' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_mu_check64G

/--
info: 'FalconPrecision.Exec.slotD_factsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotD_factsG

/--
info: 'FalconPrecision.Exec.Nd.node_factsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.node_factsG

/--
info: 'FalconPrecision.Exec.Nd.offset_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.offset_leG

/--
info: 'FalconPrecision.Exec.Nd.lc_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.lc_leG

/--
info: 'FalconPrecision.Exec.Nd.lam_nonnegG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.lam_nonnegG

/--
info: 'FalconPrecision.Exec.Nd.eu_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.eu_leG

/--
info: 'FalconPrecision.Exec.Nd.xu_eu_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.xu_eu_leG

/--
info: 'FalconPrecision.Exec.DomFG.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.DomFG.congr

/--
info: 'FalconPrecision.Exec.DomFG.app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.DomFG.app

/--
info: 'FalconPrecision.Exec.domF_rootG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.domF_rootG

/--
info: 'FalconPrecision.Exec.domF_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.domF_eqG

/--
info: 'FalconPrecision.Exec.lvTerms_consG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.lvTerms_consG

/--
info: 'FalconPrecision.Exec.depth_opsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_opsG

/--
info: 'FalconPrecision.Exec.depth_nextG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_nextG

/--
info: 'FalconPrecision.Exec.depth_layer_sumG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_layer_sumG

/--
info: 'FalconPrecision.Exec.depth_layerG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.depth_layerG

/--
info: 'FalconPrecision.Exec.forest_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.forest_leG

/--
info: 'FalconPrecision.Exec.l2_fftZ_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_fftZ_leG

/--
info: 'FalconPrecision.Exec.l2_le_sqHi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_le_sqHi

/--
info: 'FalconPrecision.Exec.sqrt_two_pow_ten' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_two_pow_ten

/--
info: 'FalconPrecision.Exec.sqrt_two_pow_ten_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_two_pow_ten_le

/--
info: 'FalconPrecision.Exec.sqrt_two_pow_ten_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_two_pow_ten_ge

/--
info: 'FalconPrecision.Exec.root_wG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_wG

/--
info: 'FalconPrecision.Exec.root_slotG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_slotG

/--
info: 'FalconPrecision.Exec.root_partsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_partsG

/--
info: 'FalconPrecision.Exec.root_opsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_opsG

/--
info: 'FalconPrecision.Exec.sqrt_div_rootG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_div_rootG

/--
info: 'FalconPrecision.Exec.root_energyG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_energyG

/--
info: 'FalconPrecision.Q64.check64_accG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_accG

/--
info: 'FalconPrecision.Q64.t0E_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.t0E_eqG

/--
info: 'FalconPrecision.Q64.t1E_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.t1E_eqG

/--
info: 'FalconPrecision.Q64.R_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.R_leG

/--
info: 'FalconPrecision.Q64.ctil_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.ctil_eqG

/--
info: 'FalconPrecision.Q64.rAt_eqG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.rAt_eqG

/--
info: 'FalconPrecision.Q64.RSk_imG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.RSk_imG

/--
info: 'FalconPrecision.Q64.greedy_specG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.greedy_specG

/--
info: 'FalconPrecision.Q64.sigma_leG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.sigma_leG

/--
info: 'FalconPrecision.Q64.hY_ofG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hY_ofG

/--
info: 'FalconPrecision.Q64.r_smallG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.r_smallG

/--
info: 'FalconPrecision.Q64.hcheck_B_check64G' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_B_check64G

/--
info: 'FalconPrecision.Q64.hcheck_D_check64G' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_D_check64G

/--
info: 'FalconPrecision.Q64.check64_soundG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_soundG

/--
info: 'FalconPrecision.Exec.sqLo512_sq_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqLo512_sq_lt

/--
info: 'FalconPrecision.Exec.sqHi512_sq_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqHi512_sq_gt

/--
info: 'FalconPrecision.Exec.sqLo512_lt_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqLo512_lt_sqrt

/--
info: 'FalconPrecision.Exec.sqrt_lt_sqHi512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sqrt_lt_sqHi512

/--
info: 'FalconPrecision.Q64.linE512_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.linE512_eq

/--
info: 'FalconPrecision.Q64.hlin512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hlin512

/--
info: 'FalconPrecision.Q64.check64_sound512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_sound512

/--
info: 'FalconPrecision.Q64.hlin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hlin

/--
info: 'FalconPrecision.Q64.trueTree_toKeyBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.trueTree_toKeyBP

/--
info: 'FalconPrecision.Q64.gram00_toKeyBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.gram00_toKeyBP

/--
info: 'FalconPrecision.Q64.mu_key_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.mu_key_le

/--
info: 'FalconPrecision.Q64.hcheck_mu' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_mu

/--
info: 'FalconPrecision.Q64.check64_muOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.check64_muOk

/--
info: 'FalconPrecision.Q64.hcheck_mu_check64' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_mu_check64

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
info: 'FalconPrecision.Q64.q64Final1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.q64Final1024

/--
info: 'FalconPrecision.Exec.slotM_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotM_le

/--
info: 'FalconPrecision.Exec.slotM_holds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotM_holds

/--
info: 'FalconPrecision.Exec.muPass_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muPass_length

/--
info: 'FalconPrecision.Exec.muData_muOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muData_muOk

/--
info: 'FalconPrecision.Exec.muData_sumS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muData_sumS

/--
info: 'FalconPrecision.Exec.sumS_le_sUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sumS_le_sUp

/--
info: 'FalconPrecision.Exec.slotD_facts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.slotD_facts

/--
info: 'FalconPrecision.Exec.Nd.node_facts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.node_facts

/--
info: 'FalconPrecision.Exec.Nd.offset_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.Nd.offset_le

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
info: 'FalconPrecision.Exec.l2_fftZ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.l2_fftZ_le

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
info: 'FalconPrecision.Exec.root_energy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.root_energy
