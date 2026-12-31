module
public import Proofs.Rank.Extreme
public import Proofs.Rank.Batches
public import Proofs.Rank.Prices

/-! Consecutive dyadic endpoints match by definitional equality. -/
public noncomputable section
namespace Tangential.Rank

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem table {c : Cells} (hc : c.Lines) : Covered c 0 := by
  have h50 : Covered c 2048 := last_covered hc row50
  have h49 := extend hc fits49 row49 h50
  have h48 := extend hc fits48 row48 h49
  have h47 := extend hc fits47 row47 h48
  have h46 := extend hc fits46 row46 h47
  have h45 := extend hc fits45 row45 h46
  have h44 := extend hc fits44 row44 h45
  have h43 := extend hc fits43 row43 h44
  have h42 := extend hc fits42 row42 h43
  have h41 := extend hc fits41 row41 h42
  have h40 := extend hc fits40 row40 h41
  have h39 := extend hc fits39 row39 h40
  have h38 := extend hc fits38 row38 h39
  have h37 := extend hc fits37 row37 h38
  have h36 := extend hc fits36 row36 h37
  have h35 := extend hc fits35 row35 h36
  have h34 := extend hc fits34 row34 h35
  have h33 := extend hc fits33 row33 h34
  have h32 := extend hc fits32 row32 h33
  have h31 := extend hc fits31 row31 h32
  have h30 := extend hc fits30 row30 h31
  have h29 := extend hc fits29 row29 h30
  have h28 := extend hc fits28 row28 h29
  have h27 := extend hc fits27 row27 h28
  have h26 := extend hc fits26 row26 h27
  have h25 := extend hc fits25 row25 h26
  have h24 := extend hc fits24 row24 h25
  have h23 := extend hc fits23 row23 h24
  have h22 := extend hc fits22 row22 h23
  have h21 := extend hc fits21 row21 h22
  have h20 := extend hc fits20 row20 h21
  have h19 := extend hc fits19 row19 h20
  have h18 := extend hc fits18 row18 h19
  have h17 := extend hc fits17 row17 h18
  have h16 := extend hc fits16 row16 h17
  have h15 := extend hc fits15 row15 h16
  have h14 := extend hc fits14 row14 h15
  have h13 := extend hc fits13 row13 h14
  have h12 := extend hc fits12 row12 h13
  have h11 := extend hc fits11 row11 h12
  have h10 := extend hc fits10 row10 h11
  have h09 := extend hc fits09 row09 h10
  have h08 := extend hc fits08 row08 h09
  have h07 := extend hc fits07 row07 h08
  have h06 := extend hc fits06 row06 h07
  have h05 := extend hc fits05 row05 h06
  have h04 := extend hc fits04 row04 h05
  have h03 := extend hc fits03 row03 h04
  have h02 := extend hc fits02 row02 h03
  have h01 := extend hc fits01 row01 h02
  have h00 := extend hc fits00 row00 h01
  exact h00

theorem extremes {c : Cells} (hc : c.Lines) :
    (∀ t : ℝ, 0 ≤ t → 0 < budget t) ∧ RankTest c.V 0 (3/2) (1/250) ∧
    ∃ γ, StepRates γ ∧ Measurable γ ∧ ∀ t, 0 ≤ t → RankTest c.V (sample t) (γ t) (1/250) := by
  obtain ⟨γ,hγ,hm,hh⟩ := table hc
  norm_num [rateQ] at hh
  exact ⟨fun t ht => (hh t ht).1,zero_test hc row50,γ,hγ,hm,fun t ht => (hh t ht).2⟩

end Tangential.Rank
