/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Exec.TheoremB
import ScopeKernel
import ExecStoreReal

/-! `FalconPrecision.Exec.TheoremB` at ties to even for the operations and the stored constants
(`C.x.rm = C.x.rc = .halfEven`): the table premises `twOkN`, `twConjN` are discharged by the
kernel-checked instances `twOk_halfEven`, `twOkN_halfEven_10` (test/ScopeKernel.lean) and
`twConjN_halfEven_64` (test/ExecStoreReal.lean). The key premises remain. The theorems of
`Exec.RootBound`, `Exec.SignCore`, `Exec.TheoremB` and `expandC_rootRel` depend only on the
standard axioms. -/

open FalconPrecision.Exec

/-- `signMsgZ_32_64_B512` at ties to even, tables discharged. -/
theorem signMsgZ_32_64_B512_halfEven (C : Choices) (ht : C.target = .scaleFirst)
    (hxn : C.xn = 0) (hrm : C.x.rm = .halfEven) (hrc : C.x.rc = .halfEven) (k : RawKey 9)
    (hn : ntruB k = true) (hk : k.HybridLe 4) (hgpv : k.GpvLe (117 / 100))
    (hF : ∀ o, ‖FalconPrecision.Errors.HopB.fftZ k.F o‖ ≤ 3500)
    (hG : ∀ o, ‖FalconPrecision.Errors.HopB.fftZ k.G o‖ ≤ 3500) {m : Type → Type*} [Monad m]
    [LawfulMonad m] {S M : Type} (ub : ℕ → m ℕ) (salt : m S) (hash : S → M → m ZPoly)
    (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon512S s ub) salt hash k msg =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon512S s ub) salt hash k msg :=
  signMsgZ_32_64_B512 C ht hxn (.inl hrm) (by rw [hrc]; exact twOk_halfEven)
    (by rw [hrc]; exact twConjN_mono twConjN_halfEven_64 (by norm_num)) k hn hk hgpv hF hG ub salt
    hash msg

/-- `signMsgZ_32_64_BR1024` at ties to even, tables discharged. -/
theorem signMsgZ_32_64_BR1024_halfEven (C : Choices) (ht : C.target = .scaleFirst)
    (hxn : C.xn = 0) (hrm : C.x.rm = .halfEven) (hrc : C.x.rc = .halfEven) (k : RawKey 10)
    (hn : ntruB k = true) {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α)
    (hgpv : k.GpvLe (117 / 100)) (hF : ∀ o, ‖FalconPrecision.Errors.HopB.fftZ k.F o‖ ≤ 7365)
    (hG : ∀ o, ‖FalconPrecision.Errors.HopB.fftZ k.G o‖ ≤ 7365)
    (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 32) {m : Type → Type*} [Monad m] [LawfulMonad m]
    {S M : Type} (ub : ℕ → m ℕ) (salt : m S) (hash : S → M → m (ZPoly 10)) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q :=
  signMsgZ_32_64_BR1024 C ht hxn (.inl hrm) (by rw [hrc]; exact twOkN_halfEven_10)
    (by rw [hrc]; exact twConjN_halfEven_64) k hn h2 hk hgpv hF hG hroot ub salt hash msg

/-- `signMsgZ_word_eq_64_B1024` at ties to even, tables discharged (`35 ≤ i ≤ 64`). -/
theorem signMsgZ_word_eq_64_B1024_halfEven (C : Choices) (ht : C.target = .scaleFirst)
    (hxn : C.xn = 0) (hrm : C.x.rm = .halfEven) (hrc : C.x.rc = .halfEven) (k : RawKey 10)
    (hn : ntruB k = true) {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α)
    (hgpv : k.GpvLe (117 / 100)) (hF : ∀ o, ‖FalconPrecision.Errors.HopB.fftZ k.F o‖ ≤ 7365)
    (hG : ∀ o, ‖FalconPrecision.Errors.HopB.fftZ k.G o‖ ≤ 7365) {i : ℕ} (hi : 35 ≤ i)
    (hi64 : i ≤ 64) {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type} (ub : ℕ → m ℕ)
    (salt : m S) (hash : S → M → m (ZPoly 10)) (msg : M) :
    signMsgX { C with word := some i } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q :=
  signMsgZ_word_eq_64_B1024 C ht hxn (.inl hrm) (by rw [hrc]; exact twOkN_halfEven_10)
    (by rw [hrc]; exact twConjN_halfEven_64) k hn h2 hk hgpv hF hG hi hi64 ub salt hash msg

/--
info: 'FalconPrecision.Exec.RawKey.norm_g10_div_g00_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.norm_g10_div_g00_sq_le

/--
info: 'FalconPrecision.Exec.RawKey.norm_g10_div_g00_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.norm_g10_div_g00_le

/--
info: 'FalconPrecision.Exec.RawKey.root_le512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.root_le512

/--
info: 'FalconPrecision.Exec.RawKey.root_le1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RawKey.root_le1024

/--
info: 'FalconPrecision.Exec.SignCore.of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SignCore.of_check

/--
info: 'FalconPrecision.Exec.checkRange_of_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_core

/--
info: 'FalconPrecision.Exec.leafR_root_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leafR_root_core

/--
info: 'FalconPrecision.Exec.signX_word_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signX_word_core

/--
info: 'FalconPrecision.Exec.signX_word_of_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signX_word_of_core

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_of_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_of_core

/--
info: 'FalconPrecision.Exec.signMsgZ_word_of_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_word_of_core

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_of_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_of_core

/--
info: 'FalconPrecision.Exec.expandC_rootRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expandC_rootRel

/--
info: 'FalconPrecision.Exec.Fx.m_ne_zero_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fx.m_ne_zero_of_rel

/--
info: 'FalconPrecision.Exec.ldlDivB_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldlDivB_near

/--
info: 'FalconPrecision.Exec.expandDivB_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expandDivB_near

/--
info: 'FalconPrecision.Exec.expandDivB512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expandDivB512

/--
info: 'FalconPrecision.Exec.expandDivB1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expandDivB1024

/--
info: 'FalconPrecision.Exec.signCore_B512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signCore_B512

/--
info: 'FalconPrecision.Exec.signCore_BR1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signCore_BR1024

/--
info: 'FalconPrecision.Exec.signCore_B1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signCore_B1024

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_B512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_B512

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_B512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_B512

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_BR1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_BR1024

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_BR1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_BR1024

/--
info: 'FalconPrecision.Exec.signX_word_eq_64_B1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signX_word_eq_64_B1024

/--
info: 'FalconPrecision.Exec.signMsgZ_word_eq_64_B1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_word_eq_64_B1024

/--
info: 'signMsgZ_32_64_B512_halfEven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_B512_halfEven

/--
info: 'signMsgZ_32_64_BR1024_halfEven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_BR1024_halfEven

/--
info: 'signMsgZ_word_eq_64_B1024_halfEven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_word_eq_64_B1024_halfEven
