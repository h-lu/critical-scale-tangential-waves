module
public import Proofs.WaveLevel.Width

/-! A simple central level for all corrected phases with rapidly small displacement. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm CylPath WaveTrial WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

def actual (d : Built g c A I₀) (h I δ : ℝ) := Geometry.recover A h (corrected d h I δ)

lemma actual_potential (d : Built g c A I₀) (hh : 0 < h) (I δ : ℝ) (x : Pt) :
    g.potential h (actual d h I δ) x = 2*(g.Bh A h x - corrected d h I δ x) := by
  simp only [actual,Geometry.potential,Geometry.recover,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Geometry.Bh]
  field_simp
  ring

lemma systems (z : Data d h I n) (δ : ℝ) :
    Nonempty (Wall.System g h (actual d h I δ)) ∧ Nonempty (Wall.System g h (state d h I δ)) := by
  refine ⟨system_of_smooth d.geo z.pos ?_,system_of_smooth d.geo z.pos (z.potential_reg δ)⟩
  rw [show g.potential h (actual d h I δ) = _ from funext (actual_potential d z.pos I δ)]
  exact contDiffOn_const.mul (z.upper.sub (z.corrected_reg δ))

lemma close (d : Built g c A I₀) (hh : 0 < h) (I δ : ℝ)
    (he : ∀ x, |phaseJet (WaveParam.correction d h I) 0 δ x| ≤ e) :
    Close g h (actual d h I δ) (state d h I δ) (2*e) := by
  intro p _
  have hs := he p
  rw [phaseJet,iteratedDeriv_zero] at hs
  rw [actual_potential d hh]
  change |2*(g.Bh A h p - corrected d h I δ p) - potential d h I δ p| ≤ _
  rw [physical_eq d hh,corrected,Pi.add_apply,
    show ∀ a b c : ℝ, 2*(a-(b+c))-2*(a-b) = -(2*c) by intros; ring,
    abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

def Window (d : Built g c A I₀) (a b h I δ : ℝ) (n : ℕ) (e : ℝ) :=
  b*gapScale h I ≤ width d a h I ∧
    ∃ ε ≤ e, Band (g.eigenvalue h (actual d h I δ)) n (width d a h I) ε

theorem windows (d : Built g c A I₀) (hP : 0 < P) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Flat fun e h =>
      ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ, Window d a b h I δ n e := by
  obtain ⟨B,hB,hw⟩ := WaveCut.windows d hP
  obtain ⟨a,b,ha,hb,ht⟩ := widths d hB
  refine ⟨a,b,ha,hb,fun m hm => ?_⟩
  let M := max m (P+2+1)
  have hM : 0 < M := hm.trans_le (le_max_left ..)
  obtain ⟨C,hC,hc⟩ := hw M hM
  obtain ⟨K,hK,hk⟩ := correction_jets d hP 0 M hM
  refine ⟨C+2*K,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hc,Wall.small_iff.mp hk,Wall.Jet.small_one,ht,
    WaveEquation.data d hP,CylReturn.smaller d.range.1 (show 0 < 4*(C+2*K) by positivity) hb P]
    with h h₁ h₂ hh hv hz hs I n y hi δ
  have z := hz I n y hi
  obtain ⟨ε,he,h₃⟩ := h₁ I n y hi δ
  obtain ⟨⟨U⟩,⟨V⟩⟩ := systems z δ
  have h₄ := close d z.pos I δ (h₂ I n y hi δ)
  obtain ⟨h₅,h₆⟩ := hv I ⟨z.posI,y.act.2⟩
  have h₇ : ε + 2*(K*h^M) ≤ (C+2*K)*h^M := by linarith only [he]
  refine ⟨h₅,ε+2*(K*h^M),h₇.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (le_max_left ..)) (by positivity)),
    perturb U V h₄ h₃ h₆ ?_⟩
  apply lt_of_le_of_lt _ ((hs I ⟨hi,y.act.2⟩).trans_le h₅)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₇.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (le_max_right ..)) (by positivity)))
    (by norm_num)

end Tangential.WaveLevel
