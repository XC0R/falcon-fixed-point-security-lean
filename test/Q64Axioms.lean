import FalconPrecision.Q64.Assembly
import FalconPrecision.Q64.Calls
import FalconPrecision.Q64.Embed
import FalconPrecision.Q64.Lin
import FalconPrecision.Q64.Mixture
import FalconPrecision.Q64.OutOfRange
import FalconPrecision.Q64.PerCall
import FalconPrecision.Q64.Reductions
import FalconPrecision.Q64.Runs
import FalconPrecision.Q64.Stopped
import FalconPrecision.Q64.Tail
import FalconPrecision.Q64.Weights
import FalconPrecision.Q64.Mu
import FalconPrecision.Exec.Check64
import FalconPrecision.Q64.MuCheck
import FalconPrecision.Q64.BRun
import FalconPrecision.Q64.BBound
import FalconPrecision.Q64.BDepth
import FalconPrecision.Q64.BKey
import FalconPrecision.Q64.Check64Sound

/-! `FalconPrecision.Q64.Target`, `FalconPrecision.Q64.Assembly`: the plumbing equation and the
assembly at `2⁶⁴` signing attempts; `FalconPrecision.Q64.Mixture`, `FalconPrecision.Q64.Stopped`:
mixture convexity of the Rényi MGF and the restricted MGF of a stopped run;
`FalconPrecision.Q64.Embed`: the call embedding and its specifying hypotheses;
`FalconPrecision.Q64.PerCall`, `FalconPrecision.Q64.OutOfRange`: per-call bounds, out-of-range
hashes, path sums and query predicates along a call sequence; `FalconPrecision.Q64.Calls`: the
call count of a signing attempt and full histories in the box; `FalconPrecision.Q64.Reductions`:
`R1`, `R2a` and `R2b`; `FalconPrecision.Q64.Tail`: `Tail414` (with the potential bound of a stopped
run in `FalconPrecision.Q64.Stopped`); `FalconPrecision.Q64.Runs`: the calls of a signing attempt
by call index (tapes, leaves and leaf inputs, calls with answers, causality, the stored leaves'
range, the leaf-ball ratio bound); `FalconPrecision.Q64.Lin`: Lemma 4.13 for the call embedding
(the tree maps `P`, `Φ`, the backward identity, `K` and its block form and triangularity, the
stored exact run's realness, `HLin`); `FalconPrecision.Q64.Weights`: the weighted norms of leaf
vectors, the covariance identity of exact ffLDL⋆ (split-Gram and per-slot LDL identities, the
invariants down `ffldl`, the child and root forms), and the stored-against-true factors of
`P_U ∘ Φ_T`; `FalconPrecision.Q64.Mu`: the node Gram values and the balls that hold them, the
block sum of `µ`, the per-node and per-slot bounds, the µ bound and `HCheck`'s µ conjunct;
`FalconPrecision.Exec.Check64`: the extended key check and its array version;
`FalconPrecision.Q64.MuCheck`: the check's µ data, `MuOk` and `S ≤ S↑` from its µ pass, and
`HCheck`'s µ conjunct for the check (the B conjunct and `check64_sound`: `test/Q64BAxioms.lean`);
the theorems depend only on the standard axioms. -/

open FalconPrecision.Q64

/--
info: 'FalconPrecision.Q64.exec64_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exec64_eq

/--
info: 'FalconPrecision.Q64.q64Assembly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms q64Assembly

/--
info: 'FalconPrecision.Q64.renyiMGF_le_of_mix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renyiMGF_le_of_mix

/--
info: 'FalconPrecision.Q64.renyiMGF_bind_elim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renyiMGF_bind_elim_le

/--
info: 'FalconPrecision.Q64.renyiMGF_stopRun_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renyiMGF_stopRun_le

/--
info: 'FalconPrecision.Q64.tsum_stopRun_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tsum_stopRun_le

/--
info: 'FalconPrecision.Q64.embedE_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms embedE_spec

/--
info: 'FalconPrecision.Q64.renyiMGF_scale_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renyiMGF_scale_le

/--
info: 'FalconPrecision.Q64.renyiMGF_scale_callP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renyiMGF_scale_callP

/--
info: 'FalconPrecision.Q64.renyiMGF_shift_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renyiMGF_shift_le

/--
info: 'FalconPrecision.Q64.renyiMGF_shift_callP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renyiMGF_shift_callP

/--
info: 'FalconPrecision.Q64.sq_inv_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_inv_sub_le

/--
info: 'FalconPrecision.Q64.eq_pure_of_simulateQ_failure' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_pure_of_simulateQ_failure

/--
info: 'FalconPrecision.Q64.sign_eq_pure_none' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign_eq_pure_none

/--
info: 'FalconPrecision.Q64.pathSum_of_follows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pathSum_of_follows

/--
info: 'FalconPrecision.Q64.hist_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hist_snoc

/--
info: 'FalconPrecision.Q64.allQueriesSatisfy_of_follows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms allQueriesSatisfy_of_follows

/--
info: 'FalconPrecision.Q64.etvDist_bind_elim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms etvDist_bind_elim_le

/--
info: 'FalconPrecision.Q64.etvDist_stopRun_elim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms etvDist_stopRun_elim_le

/--
info: 'FalconPrecision.Q64.r1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms r1

/--
info: 'FalconPrecision.Q64.r2b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms r2b

/--
info: 'FalconPrecision.Q64.rpow_one_sub_mul_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rpow_one_sub_mul_add_le

/--
info: 'FalconPrecision.Q64.r2a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms r2a

/--
info: 'FalconPrecision.Q64.countS_run' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms countS_run

/--
info: 'FalconPrecision.Q64.ffsX_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ffsX_count

/--
info: 'FalconPrecision.Q64.signX_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signX_count

/--
info: 'FalconPrecision.Q64.isSome_of_follows_run' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSome_of_follows_run

/--
info: 'FalconPrecision.Q64.next_isSome_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms next_isSome_of_lt

/--
info: 'FalconPrecision.Q64.inBox_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inBox_snoc

/--
info: 'FalconPrecision.Q64.inBox_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inBox_extend

/--
info: 'FalconPrecision.Q64.stopRun_none_le_of_potential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stopRun_none_le_of_potential

/--
info: 'FalconPrecision.Q64.sum_sq_add_le_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_sq_add_le_sq

/--
info: 'FalconPrecision.Q64.tail_consts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail_consts

/--
info: 'FalconPrecision.Q64.tail_xi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail_xi

/--
info: 'FalconPrecision.Q64.lintegral_exp_le_of_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_exp_le_of_sum

/--
info: 'FalconPrecision.Q64.gauss_box_le_boxTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauss_box_le_boxTail

/--
info: 'FalconPrecision.Q64.rAt_take' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rAt_take

/--
info: 'FalconPrecision.Q64.remR_take' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms remR_take

/--
info: 'FalconPrecision.Q64.remR_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms remR_append

/--
info: 'FalconPrecision.Q64.eAt_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eAt_append

/--
info: 'FalconPrecision.Q64.eAt_append_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eAt_append_self

/--
info: 'FalconPrecision.Q64.offX_append_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms offX_append_le

/--
info: 'FalconPrecision.Q64.offX_append_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms offX_append_lt

/--
info: 'FalconPrecision.Q64.varV_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms varV_of_le

/--
info: 'FalconPrecision.Q64.varV_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms varV_succ

/--
info: 'FalconPrecision.Q64.varV_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms varV_nonneg

/--
info: 'FalconPrecision.Q64.tailE_append_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tailE_append_le

/--
info: 'FalconPrecision.Q64.tailE_append_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tailE_append_lt

/--
info: 'FalconPrecision.Q64.offX_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms offX_eq_zero

/--
info: 'FalconPrecision.Q64.tailPhi_nil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tailPhi_nil

/--
info: 'FalconPrecision.Q64.lin_at' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lin_at

/--
info: 'FalconPrecision.Q64.σs_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms σs_pos

/--
info: 'FalconPrecision.Q64.sum_le_wtail_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_le_wtail_of_small

/--
info: 'FalconPrecision.Q64.one_le_tailZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_tailZ

/--
info: 'FalconPrecision.Q64.one_le_tailPhi_of_large' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_tailPhi_of_large

/--
info: 'FalconPrecision.Q64.one_le_tailPhi_of_fire' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_tailPhi_of_fire

/--
info: 'FalconPrecision.Q64.lintegral_tailZ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tailZ_le

/--
info: 'FalconPrecision.Q64.lintegral_tailPhi_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tailPhi_le

/--
info: 'FalconPrecision.Q64.tailInv_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tailInv_snoc

/--
info: 'FalconPrecision.Q64.tail414' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail414

/--
info: 'FalconPrecision.Exec.evensZ_ilv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.evensZ_ilv

/--
info: 'FalconPrecision.Exec.oddsZ_ilv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.oddsZ_ilv

/--
info: 'FalconPrecision.Exec.untape_tapeOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.untape_tapeOf

/--
info: 'FalconPrecision.Exec.tapeOf_untape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.tapeOf_untape

/--
info: 'FalconPrecision.Exec.tapeOf_padTape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.tapeOf_padTape

/--
info: 'FalconPrecision.Exec.CTree.leafσ_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.CTree.leafσ_ok

/--
info: 'FalconPrecision.Exec.RunT.leafIns_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.RunT.leafIns_length

/--
info: 'FalconPrecision.Exec.VOps.leafIns_run_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.VOps.leafIns_run_lt

/--
info: 'FalconPrecision.Exec.VOps.leafIns_run_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.VOps.leafIns_run_ge

/--
info: 'FalconPrecision.Exec.VOps.leafIns_causal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.VOps.leafIns_causal

/--
info: 'FalconPrecision.Exec.opsE_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.opsE_split

/--
info: 'FalconPrecision.Exec.opsE_merge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.opsE_merge

/--
info: 'FalconPrecision.Exec.opsE_upd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.opsE_upd

/--
info: 'FalconPrecision.Exec.opsX_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.opsX_split

/--
info: 'FalconPrecision.Exec.opsX_merge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.opsX_merge

/--
info: 'FalconPrecision.Exec.opsX_upd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.opsX_upd

/--
info: 'FalconPrecision.Exec.CB.leafD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.CB.leafD

/--
info: 'FalconPrecision.Q64.ExactCalls.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.ExactCalls.congr

/--
info: 'FalconPrecision.Q64.ExactCalls.bind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.ExactCalls.bind

/--
info: 'FalconPrecision.Q64.nextOf_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.nextOf_map

/--
info: 'FalconPrecision.Q64.nextOf_bind_of_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.nextOf_bind_of_count

/--
info: 'FalconPrecision.Q64.ffsE_ret' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.ffsE_ret

/--
info: 'FalconPrecision.Q64.ffsE_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.ffsE_next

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
info: 'FalconPrecision.Exec.mergeP_splitE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mergeP_splitE

/--
info: 'FalconPrecision.Exec.splitE_mergeP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_mergeP

/--
info: 'FalconPrecision.Exec.mergeP_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mergeP_add

/--
info: 'FalconPrecision.Exec.mergeP_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mergeP_smul

/--
info: 'FalconPrecision.Exec.mergeP_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mergeP_zero

/--
info: 'FalconPrecision.Exec.splitE_add_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_add_prod

/--
info: 'FalconPrecision.Exec.splitE_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_smul

/--
info: 'FalconPrecision.Exec.splitE_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_zero

/--
info: 'FalconPrecision.Exec.mergeL_fftZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mergeL_fftZ

/--
info: 'FalconPrecision.Exec.splitE_fftZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_fftZ

/--
info: 'FalconPrecision.Exec.splitE_fftZ_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_fftZ_sub

/--
info: 'FalconPrecision.Exec.outs_opsE_run' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.outs_opsE_run

/--
info: 'FalconPrecision.Exec.GTree.fwd_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.fwd_congr

/--
info: 'FalconPrecision.Exec.GTree.fwd_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.fwd_add

/--
info: 'FalconPrecision.Exec.GTree.fwd_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.fwd_smul

/--
info: 'FalconPrecision.Exec.GTree.fwd_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.fwd_zero

/--
info: 'FalconPrecision.Exec.GTree.bwd_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.bwd_add

/--
info: 'FalconPrecision.Exec.GTree.bwd_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.bwd_smul

/--
info: 'FalconPrecision.Exec.GTree.bwd_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.bwd_zero

/--
info: 'FalconPrecision.Exec.GTree.bwd_fwd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.bwd_fwd

/--
info: 'FalconPrecision.Exec.GTree.fwd_bwd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.fwd_bwd

/--
info: 'FalconPrecision.Exec.GTree.backward_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.backward_id

/--
info: 'FalconPrecision.Exec.GTree.kmap_node_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_node_lt

/--
info: 'FalconPrecision.Exec.GTree.kmap_node_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_node_ge

/--
info: 'FalconPrecision.Exec.GTree.kmap_tri' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_tri

/--
info: 'FalconPrecision.Exec.GTree.bwd_fwd_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.bwd_fwd_sum

/--
info: 'FalconPrecision.Exec.GTree.kmap_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_eq_sum

/--
info: 'FalconPrecision.Exec.GTree.kmap_eq_sum_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_eq_sum_all

/--
info: 'FalconPrecision.Exec.GTree.fwd_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.fwd_eq_sum

/--
info: 'FalconPrecision.Exec.GTree.leafIns_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.leafIns_sub

/--
info: 'FalconPrecision.Exec.CTree.leafIns_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.CTree.leafIns_real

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
info: 'FalconPrecision.Q64.hlin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hlin

/--
info: 'FalconPrecision.Exec.wnormSq_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wnormSq_nonneg

/--
info: 'FalconPrecision.Exec.wnormSq_eq_l2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wnormSq_eq_l2

/--
info: 'FalconPrecision.Exec.wnormSq_le_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wnormSq_le_mul

/--
info: 'FalconPrecision.Exec.ratio_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.ratio_bounds

/--
info: 'FalconPrecision.Exec.wnormSq_leaf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wnormSq_leaf

/--
info: 'FalconPrecision.Exec.wnormSq_node' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.wnormSq_node

/--
info: 'FalconPrecision.Exec.splitGram_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitGram_id

/--
info: 'FalconPrecision.Exec.ldl_slot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.ldl_slot

/--
info: 'FalconPrecision.Exec.ffldl_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.ffldl_inv

/--
info: 'FalconPrecision.Exec.splitE_one_snd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.splitE_one_snd_eq_zero

/--
info: 'FalconPrecision.Exec.W_child' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.W_child

/--
info: 'FalconPrecision.Exec.W0_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.W0_root

/--
info: 'FalconPrecision.Exec.W0_root_gram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.W0_root_gram

/--
info: 'FalconPrecision.Exec.W1_slot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.W1_slot

/--
info: 'FalconPrecision.Exec.W1_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.W1_sum

/--
info: 'FalconPrecision.Exec.GTree.wnormSq_kmap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.wnormSq_kmap_le

/--
info: 'FalconPrecision.Exec.GTree.wnormSq_bwd_fwd_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.wnormSq_bwd_fwd_sub

/--
info: 'FalconPrecision.Exec.GTree.wnormSq_bwd_fwd_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.wnormSq_bwd_fwd_le

/--
info: 'FalconPrecision.Exec.GTree.wnormSq_bwd_fwd_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.wnormSq_bwd_fwd_ge

/--
info: 'FalconPrecision.Exec.GTree.kappa_back' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kappa_back

/--
info: 'FalconPrecision.Exec.GTree.phi_fwd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.phi_fwd

/--
info: 'FalconPrecision.Exec.GTree.kmap_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_zero

/--
info: 'FalconPrecision.Exec.GTree.fwd_single_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.fwd_single_ge

/--
info: 'FalconPrecision.Exec.single_shift_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.single_shift_ge

/--
info: 'FalconPrecision.Exec.single_shift_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.single_shift_lt

/--
info: 'FalconPrecision.Exec.GTree.kmap_node_ge_single_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_node_ge_single_ge

/--
info: 'FalconPrecision.Exec.GTree.kmap_node_ge_single_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.kmap_node_ge_single_lt

/--
info: 'FalconPrecision.Exec.ldlGB_holds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.ldlGB_holds

/--
info: 'FalconPrecision.Exec.expandB_holdsG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.expandB_holdsG

/--
info: 'FalconPrecision.Exec.ffldl_leafσ_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.ffldl_leafσ_pos

/--
info: 'FalconPrecision.Exec.muX_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muX_nonneg

/--
info: 'FalconPrecision.Exec.GTree.muK_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.muK_nonneg

/--
info: 'FalconPrecision.Exec.GTree.muK_leaf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.muK_leaf

/--
info: 'FalconPrecision.Exec.GTree.sum_re_sq_le_muK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.sum_re_sq_le_muK

/--
info: 'FalconPrecision.Exec.GTree.mu_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.mu_blocks

/--
info: 'FalconPrecision.Exec.GTree.muK_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.muK_sub_le

/--
info: 'FalconPrecision.Exec.GTree.mergeP_fwd_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.GTree.mergeP_fwd_sum

/--
info: 'FalconPrecision.Exec.diag_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.diag_bound

/--
info: 'FalconPrecision.Exec.mu_node' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mu_node

/--
info: 'FalconPrecision.Exec.sumS_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sumS_nonneg

/--
info: 'FalconPrecision.Exec.mu_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.mu_le

/--
info: 'FalconPrecision.Q64.hcheck_mu' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Q64.hcheck_mu

/--
info: 'FalconPrecision.Exec.passA_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.passA_eq

/--
info: 'FalconPrecision.Exec.keyDA_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.keyDA_eq

/--
info: 'FalconPrecision.Exec.check64Fast_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.check64Fast_eq

/--
info: 'FalconPrecision.Exec.CB.Holds.re_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.CB.Holds.re_le

/--
info: 'FalconPrecision.Exec.CB.Holds.le_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.CB.Holds.le_re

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
info: 'FalconPrecision.Exec.foldOut_join_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.foldOut_join_ok

/--
info: 'FalconPrecision.Exec.foldOut_join_s' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.foldOut_join_s

/--
info: 'FalconPrecision.Exec.muPass_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.muPass_length

/--
info: 'FalconPrecision.Exec.sum_s_zipWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sum_s_zipWith

/--
info: 'FalconPrecision.Exec.all_ok_zipWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.all_ok_zipWith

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
info: 'FalconPrecision.Exec.storeB_muOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.storeB_muOk

/--
info: 'FalconPrecision.Exec.sumS_le_sUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.sumS_le_sUp

/--
info: 'FalconPrecision.Exec.gammaStar_gammaUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FalconPrecision.Exec.gammaStar_gammaUp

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
