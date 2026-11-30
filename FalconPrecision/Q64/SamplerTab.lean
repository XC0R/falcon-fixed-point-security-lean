/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SamplerCloseP

/-! # The base tables against `D_{ℤ⁺,σmax}`, sharp

`tauHi b i`, `tauLo b i`: rationals on the `2⁻⁹⁰` grid with
`tauLo·pdt[0]·exp(-i²kS) ≤ pdt[i] ≤ tauHi·pdt[0]·exp(-i²kS)` for `i ≤ 18` (`tau_mem`), both
tables, `kS = 1/(2σmax²)`; `exp(-kS) ∈ [eLo, eHi]` (`exp_mul_kS_mem`) with
`pdt[i]/(pdt[0]·eLo^(i²))` rounded up and `pdt[i]/(pdt[0]·eHi^(i²))` rounded down. -/

@[expose] public section

namespace FalconPrecision.Exec

/-- Numerators over `2⁹⁰` of the upper ratios. -/
def tauHiN : BaseBits → List ℕ
  | .b72 =>
    [1237940039285380274899124224, 1237940039285380274934867426, 1237940039285380275059776534,
     1237940039285380275268412968, 1237940039285380275564283400, 1237940039285380275919423815,
     1237940039285380276389813687, 1237940039285380276473491101, 1237940039285380271062571014,
     1237940039285380160990991826, 1237940039285379929614683145, 1237940039285327079990249925,
     1237940039283566010058730113, 1237940039259247496010425474, 1237940037168977057347539480,
     1237939982770280869834868367, 1237907207626826199844148179, 1237510728456225858050536954,
     1233893808133096884240202669]
  | .b79 =>
    [1237940039285380274899124224, 1237940039285380274941035387, 1237940039285380275066910511,
     1237940039285380275276696640, 1237940039285380275570410521, 1237940039285380275947885271,
     1237940039285380276408761928, 1237940039285380276951139261, 1237940039285380277558250635,
     1237940039285380277694988110, 1237940039285380274818794360, 1237940039285380159796202281,
     1237940039285380185131967015, 1237940039284849466046713481, 1237940039266959407666750762,
     1237940036232966473296311613, 1237939978588741231787119473, 1237903339727944203823620895,
     1233893808133096884246119370]

/-- Numerators over `2⁹⁰` of the lower ratios. -/
def tauLoN : BaseBits → List ℕ
  | .b72 =>
    [1237940039285380274899124224, 1237940039285380274856830572, 1237940039285380274747629122,
     1237940039285380274566081293, 1237940039285380274315693756, 1237940039285380273968502497,
     1237940039285380273580486989, 1237940039285380272649685319, 1237940039285380266068212441,
     1237940039285380154670006757, 1237940039285379921810997875, 1237940039285327070547790749,
     1237940039283565998821423325, 1237940039259247482822197369, 1237940037168977042052316378,
     1237939982770280852276577313, 1237907207626826179867243715, 1237510728456225835505707662,
     1233893808133096859038903448]
  | .b79 =>
    [1237940039285380274899124224, 1237940039285380274862998533, 1237940039285380274754763099,
     1237940039285380274574364965, 1237940039285380274321820877, 1237940039285380273996963953,
     1237940039285380273599435230, 1237940039285380273127333478, 1237940039285380272563892062,
     1237940039285380271374003041, 1237940039285380267015109091, 1237940039285380150353743105,
     1237940039285380173894660227, 1237940039284849452858485375, 1237940039266959392371527635,
     1237940036232966455738019800, 1237939978588741211809686164, 1237903339727944181271639055,
     1233893808133096859044820150]

/-- Upper ratio of `pdt[i]` to `pdt[0]·exp(-i²kS)`. -/
def tauHi (b : BaseBits) (i : ℕ) : ℚ := (tauHiN b).getD i 0 / 2 ^ 90

/-- Lower ratio of `pdt[i]` to `pdt[0]·exp(-i²kS)`. -/
def tauLo (b : BaseBits) (i : ℕ) : ℚ := (tauLoN b).getD i 0 / 2 ^ 90

theorem tau_check {P0 Pi j : ℕ} {lo hi : ℚ} (h1 : (Pi : ℚ) ≤ hi * P0 * (eLo ^ j) ^ j)
    (h2 : lo * P0 * (eHi ^ j) ^ j ≤ Pi) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) :
    (lo : ℝ) * P0 * Real.exp (-((j ^ 2 : ℕ) * kS)) ≤ Pi ∧
      (Pi : ℝ) ≤ hi * P0 * Real.exp (-((j ^ 2 : ℕ) * kS)) := by
  obtain ⟨hl, hh⟩ := exp_mul_kS_mem (j ^ 2)
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  rw [← pow_mul, ← sq] at h1' h2'
  have hlo' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) ≤ hi := by exact_mod_cast hhi
  exact ⟨le_trans (by gcongr) h2', h1'.trans (by gcongr)⟩

/-- **The tables against `D_{ℤ⁺,σmax}`**, sharp, both tables, `i ≤ 18`. -/
theorem tau_mem (b : BaseBits) {i : ℕ} (hi : i ≤ 18) :
    (tauLo b i : ℝ) * pdtZ (falcon512S.tab b) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)) ≤
        pdtZ (falcon512S.tab b) i ∧
      (pdtZ (falcon512S.tab b) i : ℝ) ≤
        tauHi b i * pdtZ (falcon512S.tab b) 0 * Real.exp (-((i ^ 2 : ℕ) * kS)) := by
  cases b <;> interval_cases i <;>
    exact tau_check
      (by norm_num [pdtZ, falcon512S, tab72, rcdt72, tab79, rcdt79, eLo, tauHi, tauHiN,
        List.getD_cons_succ, List.getD_cons_zero])
      (by norm_num [pdtZ, falcon512S, tab72, rcdt72, tab79, rcdt79, eLo, eHi, tauLo, tauLoN,
        List.getD_cons_succ, List.getD_cons_zero])
      (by norm_num [tauLo, tauLoN, List.getD_cons_succ, List.getD_cons_zero])
      (by norm_num [tauHi, tauHiN, List.getD_cons_succ, List.getD_cons_zero])

end FalconPrecision.Exec
