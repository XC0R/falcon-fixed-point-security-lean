/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.SamplerHS
public import FalconPrecision.Q64.Target512

/-! # `HS` at Falcon-512

The numerals of `HS` at `falcon512S`'s stored-leaf floor `1.277833697`: pair weights `wQ512` (the
two candidates of `i ≤ 1` at the floor, `i ≥ 2` at `σmax`), exponent bounds `nx512`, and the
certificates `cert72_512`, `cert79_512` (`HSCert.OkG wQ512 nx512`). `hs512`:
`HS512 aSCert εSCert`, the orders and per-call bounds of Falcon-1024's `hs1024`. -/

@[expose] public section

open MeasureTheory InformationTheory LatticeCrypto FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

/-- Numerators over `2⁹⁰` of the pair weights at Falcon-512. -/
def wN512 : List ℕ :=
  [772983517785727392834834025, 772983517785727392834834025, 258094226042508682303109907,
   114162107625342301911414886, 37546794781626565865197686, 9179977627367656236324724,
   1668091570923515635451468, 225208302062809516533117, 22584019413608714161124,
   1681628423980735418294, 92945381539154483918, 3811995195743783899, 115975160112042116,
   2616572937925803, 43765354198540, 542551244365, 4983745479, 33913851, 170929]

/-- Upper ends of the exponents `x` of the candidates of `i` at Falcon-512, as naturals. -/
def nxN512 : List ℕ :=
  [1, 2, 3, 4, 6, 8, 10, 13, 16, 19, 22, 26, 31, 35, 40, 45, 50, 56, 62]

/-- Upper end of the mass of the two candidates of `i` at Falcon-512. -/
def wQ512 (i : ℕ) : ℚ := wN512.getD i 0 / 2 ^ 90

/-- Upper end of `x` for the candidates of `i` at Falcon-512. -/
def nx512 (i : ℕ) : ℕ := nxN512.getD i 0

theorem wQ512_check01 {i : ℕ} (hi : i ≤ 1) : 2 / (falcon512S.σmin * cTh) ≤ wQ512 i := by
  interval_cases i <;>
    norm_num [falcon512S, wQ512, wN512, cTh, List.getD_cons_succ, List.getD_cons_zero]

theorem wQ512_check {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ 18) :
    (((eHi ^ i) ^ i + (eHi ^ i) ^ (i + 1)) / (cTh * (18205 / 10000)) : ℚ) ≤ wQ512 i := by
  interval_cases i <;>
    norm_num [wQ512, wN512, cTh, eHi, eLo, List.getD_cons_succ, List.getD_cons_zero]

theorem nx512_check {i : ℕ} (hi : i ≤ 18) :
    ((i : ℚ) + 1) ^ 2 / (2 * falcon512S.σmin ^ 2) - (i ^ 2 : ℕ) * kS ≤ nx512 i := by
  interval_cases i <;>
    norm_num [falcon512S, nx512, nxN512, kS, List.getD_cons_succ, List.getD_cons_zero]

/-- Numerators over `2⁹⁰` of the `η_i`, 72-bit table. -/
def etaN72_512 : List ℕ :=
  [8797142865551, 8797178608753, 8797303517861, 8797512154295, 8797808024727, 8798163165142,
   8798633555014, 8798717232428, 8793306312341, 8683234733153, 8451858424472, 0, 0, 0, 0, 0, 0, 0,
   0]

/-- Numerators over `2⁹⁰` of the `β_i`, 72-bit table. -/
def betaN72_512 : List ℕ :=
  [8797667389087, 8797709682739, 8797818884189, 8798000432018, 8798250819555, 8798598010814,
   8798986026322, 8799916827992, 8806498300870, 8917896506554, 9150755515436, 62002018722562,
   1823073745089974, 26141589744315757, 2116412030514181893, 56515108220289534363,
   32831658562892465944877, 429310829163234009822757, 4046231152292184772262490]

/-- Numerators over `2⁹⁰` of the contributions `C i`, 72-bit table. -/
def CN72_512 : List ℕ :=
  [27, 27, 9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2384, 2774, 559]

/-- Numerators over `2⁹⁰` of the `η_i`, 79-bit table. -/
def etaN79_512 : List ℕ :=
  [8797135322870, 8797177234033, 8797303109157, 8797512895286, 8797806609167, 8798184083917,
   8798644960574, 8799187337907, 8799794449281, 8799931186756, 8797054993006, 8682032400927,
   8707368165661, 0, 0, 0, 0, 0, 0]

/-- Numerators over `2⁹⁰` of the `β_i`, 79-bit table. -/
def betaN79_512 : List ℕ :=
  [8798888886096, 8798925011787, 8799033247221, 8799213645355, 8799466189443, 8799791046367,
   8800188575090, 8800660676842, 8801224118258, 8802414007279, 8806772901229, 8923434267215,
   8899893350093, 539620929524942, 18429681416482555, 3052422618049968825, 60696647861977892744,
   36699557444892255522341, 4046231152292185983850310]

/-- Numerators over `2⁹⁰` of the contributions `C i`, 79-bit table. -/
def CN79_512 : List ℕ :=
  [170, 170, 57, 26, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 133, 559]

/-- The 72-bit table's numerals (order `1280`). -/
def cert72_512 : HSCert where
  a := 1280
  tlo := tauLo .b72
  thi := tauHi .b72
  vlo := 1237940039285375875802769779 / 2 ^ 90
  vhi := 1237940039285384674520002206 / 2 ^ 90
  lamlo := 1237940039285375875278246241 / 2 ^ 90
  lamhi := 1237940039285384673995478670 / 2 ^ 90
  eta i := etaN72_512.getD i 0 / 2 ^ 90
  beta i := betaN72_512.getD i 0 / 2 ^ 90
  u := 1237940039285389073616356652 / 2 ^ 90
  ua := 1237940039296625035522269350 / 2 ^ 90
  lin i := i == 18
  C i := CN72_512.getD i 0 / 2 ^ 90

/-- The 79-bit table's numerals (order `8192`). -/
def cert79_512 : HSCert where
  a := 8192
  tlo := tauLo .b79
  thi := tauHi .b79
  vlo := 1237940039285375875810312460 / 2 ^ 90
  vhi := 1237940039285384675741499215 / 2 ^ 90
  lamlo := 1237940039285375874056749232 / 2 ^ 90
  lamhi := 1237940039285384673987935989 / 2 ^ 90
  eta i := etaN79_512.getD i 0 / 2 ^ 90
  beta i := betaN79_512.getD i 0 / 2 ^ 90
  u := 1237940039285389074830310980 / 2 ^ 90
  ua := 1237940039357451711322851780 / 2 ^ 90
  lin i := i == 18
  C i := CN79_512.getD i 0 / 2 ^ 90

theorem cert72_512_tlo : ∀ i ≤ 18, 0 ≤ cert72_512.tlo i ∧ cert72_512.tlo i ≤ 1 := by
  intro i hi
  interval_cases i <;>
    norm_num [cert72_512, tauLo, tauLoN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_512_vhi : ∀ i ≤ 18, cert72_512.thi i * (1 + 1 / 2 ^ 48) ≤ cert72_512.vhi := by
  intro i hi
  interval_cases i <;>
    norm_num [cert72_512, tauHi, tauHiN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_512_vlo : cert72_512.vlo ≤ (1 - 1 / 2 ^ 48) *
    (1 - mbarQ - ∑ i ∈ Finset.range 19, wQ512 i * (1 - cert72_512.tlo i)) -
    1 / 2 ^ 62 * (5 / 4) * ∑ i ∈ Finset.range 19, cert72_512.tlo i * eu i := by
  norm_num [cert72_512, Finset.sum_range_succ, mbarQ, wQ512, wN512, tauLo, tauLoN, eu, euN,
      List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_512_eta : ∀ i ≤ 18,
    cert72_512.lamhi * cert72_512.thi i * (1 + 1 / 2 ^ 48) + rho0 i ≤ 1 + cert72_512.eta i ∧
    0 ≤ cert72_512.eta i ∧ 1 + cert72_512.eta i ≤ cert72_512.u := by
  intro i hi
  interval_cases i <;> norm_num [cert72_512, tauHi, tauHiN, rho0, etaN72_512, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert72_512_beta : ∀ i ≤ 18,
    1 - cert72_512.lamlo * cert72_512.tlo i * (1 - 1 / 2 ^ 48) ≤ cert72_512.beta i ∧
      0 ≤ cert72_512.beta i := by
  intro i hi
  interval_cases i <;> norm_num [cert72_512, tauLo, tauLoN, betaN72_512, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert72_512_C : ∀ i ≤ 18,
    wQ512 i * ((cert72_512.a : ℚ) / 2 * cert72_512.ua * cert72_512.eta i ^ 2) +
        gamQ (cert72_512.lin i) cert72_512.a cert72_512.lamlo (cert72_512.tlo i) (eu i) (nx512 i) ≤
          cert72_512.C i ∧
      wQ512 i * gBQ (cert72_512.lin i) cert72_512.a (cert72_512.beta i) +
        gamQ (cert72_512.lin i) cert72_512.a cert72_512.lamlo (cert72_512.tlo i) (eu i) (nx512 i) ≤
          cert72_512.C i := by
  intro i hi
  interval_cases i <;> norm_num [cert72_512, wQ512, wN512, gBQ, gamQ, tauLo, tauLoN, eu, euN, nx512,
    nxN512, etaN72_512, betaN72_512, CN72_512, List.getD_cons_succ, List.getD_cons_zero]

theorem cert72_512_sum : mbarQ + ∑ i ∈ Finset.range 19, cert72_512.C i ≤ 6500 / 2 ^ 90 := by
  norm_num [cert72_512, Finset.sum_range_succ, mbarQ, CN72_512, List.getD_cons_succ,
    List.getD_cons_zero]

theorem cert72_512_ok : cert72_512.OkG wQ512 nx512 (6500 / 2 ^ 90) where
  ha := by norm_num [cert72_512]
  vlo45 := by norm_num [cert72_512]
  vhi0 := by norm_num [cert72_512]
  vhi35 := by norm_num [cert72_512]
  lamhi := by norm_num [cert72_512]
  lamlo := by norm_num [cert72_512]
  lamlo0 := by norm_num [cert72_512]
  u := by norm_num [cert72_512]
  ua := by norm_num [cert72_512]
  tlo := cert72_512_tlo
  vhi := cert72_512_vhi
  vlo := cert72_512_vlo
  eta := cert72_512_eta
  beta := cert72_512_beta
  C := cert72_512_C
  sum := cert72_512_sum

theorem cert79_512_tlo : ∀ i ≤ 18, 0 ≤ cert79_512.tlo i ∧ cert79_512.tlo i ≤ 1 := by
  intro i hi
  interval_cases i <;>
    norm_num [cert79_512, tauLo, tauLoN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_512_vhi : ∀ i ≤ 18, cert79_512.thi i * (1 + 1 / 2 ^ 48) ≤ cert79_512.vhi := by
  intro i hi
  interval_cases i <;>
    norm_num [cert79_512, tauHi, tauHiN, List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_512_vlo : cert79_512.vlo ≤ (1 - 1 / 2 ^ 48) *
    (1 - mbarQ - ∑ i ∈ Finset.range 19, wQ512 i * (1 - cert79_512.tlo i)) -
    1 / 2 ^ 62 * (5 / 4) * ∑ i ∈ Finset.range 19, cert79_512.tlo i * eu i := by
  norm_num [cert79_512, Finset.sum_range_succ, mbarQ, wQ512, wN512, tauLo, tauLoN, eu, euN,
      List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_512_eta : ∀ i ≤ 18,
    cert79_512.lamhi * cert79_512.thi i * (1 + 1 / 2 ^ 48) + rho0 i ≤ 1 + cert79_512.eta i ∧
    0 ≤ cert79_512.eta i ∧ 1 + cert79_512.eta i ≤ cert79_512.u := by
  intro i hi
  interval_cases i <;> norm_num [cert79_512, tauHi, tauHiN, rho0, etaN79_512, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert79_512_beta : ∀ i ≤ 18,
    1 - cert79_512.lamlo * cert79_512.tlo i * (1 - 1 / 2 ^ 48) ≤ cert79_512.beta i ∧
      0 ≤ cert79_512.beta i := by
  intro i hi
  interval_cases i <;> norm_num [cert79_512, tauLo, tauLoN, betaN79_512, List.getD_cons_succ,
      List.getD_cons_zero]

theorem cert79_512_C : ∀ i ≤ 18,
    wQ512 i * ((cert79_512.a : ℚ) / 2 * cert79_512.ua * cert79_512.eta i ^ 2) +
        gamQ (cert79_512.lin i) cert79_512.a cert79_512.lamlo (cert79_512.tlo i) (eu i) (nx512 i) ≤
          cert79_512.C i ∧
      wQ512 i * gBQ (cert79_512.lin i) cert79_512.a (cert79_512.beta i) +
        gamQ (cert79_512.lin i) cert79_512.a cert79_512.lamlo (cert79_512.tlo i) (eu i) (nx512 i) ≤
          cert79_512.C i := by
  intro i hi
  interval_cases i <;> norm_num [cert79_512, wQ512, wN512, gBQ, gamQ, tauLo, tauLoN, eu, euN, nx512,
    nxN512, etaN79_512, betaN79_512, CN79_512, List.getD_cons_succ, List.getD_cons_zero]

theorem cert79_512_sum : mbarQ + ∑ i ∈ Finset.range 19, cert79_512.C i ≤ 1800 / 2 ^ 90 := by
  norm_num [cert79_512, Finset.sum_range_succ, mbarQ, CN79_512, List.getD_cons_succ,
    List.getD_cons_zero]

theorem cert79_512_ok : cert79_512.OkG wQ512 nx512 (1800 / 2 ^ 90) where
  ha := by norm_num [cert79_512]
  vlo45 := by norm_num [cert79_512]
  vhi0 := by norm_num [cert79_512]
  vhi35 := by norm_num [cert79_512]
  lamhi := by norm_num [cert79_512]
  lamlo := by norm_num [cert79_512]
  lamlo0 := by norm_num [cert79_512]
  u := by norm_num [cert79_512]
  ua := by norm_num [cert79_512]
  tlo := cert79_512_tlo
  vhi := cert79_512_vhi
  vlo := cert79_512_vlo
  eta := cert79_512_eta
  beta := cert79_512_beta
  C := cert79_512_C
  sum := cert79_512_sum

/-- **`HS` at Falcon-512** at `a_S = 1280`, `ε_S = 6500/2⁹⁰` (72-bit table) and `a_S = 8192`,
`ε_S = 1800/2⁹⁰` (79-bit table): per SamplerZ call of `falcon512S` with shift rejection, every
`σ̄ ∈ [1.277833697, 1.8205]` and every `t̄`, `R_{a_S}(samplerZ ‖ D_{σ̄,t̄}) ≤ exp ε_S` on uniform
bits, the fuel cut included. -/
theorem hs512 : HS512.{u} aSCert εSCert := by
  intro m _ _ _ _ SC hS ub hub σ t hσ
  rcases hb : SC.base with _ | _
  · rw [show aSCert .b72 = ((cert72_512.a : ℕ) : ℝ) by norm_num [aSCert, cert72_512],
      show εSCert .b72 = (((6500 / 2 ^ 90 : ℚ)) : ℝ) by norm_num [εSCert]]
    exact hs_coreG cert72_512 cert72_512_ok sminOk512 (fun _ hi => wQ512_check01 hi)
      (fun _ h2 hi => wQ512_check h2 hi) (fun _ hi => nx512_check hi) SC hS
      (fun i hi => by rw [hb]; exact tau_mem .b72 hi) ub hub σ t hσ
  · rw [show aSCert .b79 = ((cert79_512.a : ℕ) : ℝ) by norm_num [aSCert, cert79_512],
      show εSCert .b79 = (((1800 / 2 ^ 90 : ℚ)) : ℝ) by norm_num [εSCert]]
    exact hs_coreG cert79_512 cert79_512_ok sminOk512 (fun _ hi => wQ512_check01 hi)
      (fun _ h2 hi => wQ512_check h2 hi) (fun _ hi => nx512_check hi) SC hS
      (fun i hi => by rw [hb]; exact tau_mem .b79 hi) ub hub σ t hσ

end FalconPrecision.Q64
