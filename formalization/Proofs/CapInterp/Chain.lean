module
public import Proofs.CapInterp.Short

/-! Controlling intermediate derivatives by the two endpoint orders without a convergence-rate assumption. -/
@[expose] public noncomputable section
namespace Tangential.CapInterp
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CapField CapOrbit WaveTubeJets Wall

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {l η : ℝ} {V : ℕ → Line} {H : ℕ → ℝ} {b₀ : Bool}

lemma eliminate (i : ℕ) (hl : 0 < l) (hu : l ≤ 1) :
    ∃ C > 0, ∀ V, Chain V → top V (i+1) ≤ top V (i+2)*l + C*top V 0 := by
  induction i generalizing l with
  | zero =>
    refine ⟨4/l,by positivity,fun V hv => ?_⟩
    have hx := hv.recurrence 0 (half_pos hl) (by linarith)
    apply hx.trans
    rw [show 2*top V 0/(l/2) = 4/l*top V 0 by field_simp; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (half_le_self hl.le) (hv.nonneg _)) le_rfl
  | succ i ih =>
    obtain ⟨C,hC,hc⟩ := ih (show 0 < l/8 by positivity) (by linarith)
    refine ⟨8*C/l,by positivity,fun V hv => ?_⟩
    have ha := hv.recurrence (i+1) (half_pos hl) (by linarith)
    have hb := hc V hv
    rw [← sub_le_iff_le_add',le_div_iff₀ (half_pos hl)] at ha
    rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [ha,hb]

lemma compare (i j : ℕ) : ∃ C > 0, ∀ V, Chain V →
    top V (i+1) ≤ top V (i+1+j) + C*top V 0 := by
  induction j with
  | zero =>
    exact ⟨1,one_pos,fun V hv => le_add_of_nonneg_right (by simpa using hv.nonneg 0)⟩
  | succ j ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨K,hK,hk⟩ := eliminate (i+j) one_pos le_rfl
    refine ⟨C+K,by positivity,fun V hv => ?_⟩
    have hu := hk V hv
    rw [show i+j+1 = i+1+j by omega,show i+j+2 = i+1+(j+1) by omega,mul_one] at hu
    linarith only [hc V hv,hu]

lemma intermediate (n : ℕ) (hn : 2 ≤ n) :
    ∃ C > 0, ∀ V, Chain V → ∀ η ≥ 0, top V 0 ≤ 2*η → top V n ≤ η →
      |V 1 0| ≤ C*η ∧ |V 2 0| ≤ C*η := by
  obtain ⟨A,hA,ha⟩ := compare 0 (n-1)
  obtain ⟨B,hB,hb⟩ := compare 1 (n-2)
  refine ⟨1+2*(A+B),by positivity,fun V hv η hη ht hu => ?_⟩
  have h₁ := ha V hv
  have h₂ := hb V hv
  rw [show 0+1+(n-1)=n by omega] at h₁
  rw [show 1+1+(n-2)=n by omega] at h₂
  have h₃ := mul_le_mul_of_nonneg_left ht hA.le
  have h₄ := mul_le_mul_of_nonneg_left ht hB.le
  constructor
  · exact (hv.le 1 (left_mem_Icc.mpr zero_le_one)).trans (by
      linarith only [h₁,h₃,hu,mul_nonneg hB.le hη])
  exact (hv.le 2 (left_mem_Icc.mpr zero_le_one)).trans (by
    linarith only [h₂,h₄,hu,mul_nonneg hA.le hη])

end Tangential.CapInterp
