module
public import Proofs.SelectStress.Physical

/-! Algebra of the uniform normal estimates on the support of the stress. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

variable {F G : ℝ → Field → Field}

def Mild (g : Geometry) (A : ℝ → Field) (B : ℝ) (F : ℝ → Field → Field) :=
  ∃ C : ℝ, 0 < C ∧ ∃ i : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
    ∀ x : Pt, |√h*x.2| ≤ 1 → |F h f x| ≤ C * (1+|x.2|)^i

def Fast (g : Geometry) (A : ℝ → Field) (B : ℝ) (F : ℝ → Field → Field) :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
    ∀ x : Pt, |√h*x.2| ≤ 1 → |F h f x| ≤ C * exp (-a*|x.2|)

lemma mild (hc : 0 < C) (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
    ∀ x, |F h f x| ≤ C) : Mild g A B F :=
  ⟨C,hc,0,he.mono fun h hh f hf x _ => by simpa using hh f hf x⟩

lemma scalar (g : Geometry) (A : ℝ → Field) (B a : ℝ) :
    Mild g A B (fun _ _ _ => a) :=
  mild (show 0 < |a|+1 by positivity) (Eventually.of_forall fun _ _ _ _ => by linarith)

lemma vertical (g : Geometry) (A : ℝ → Field) (B : ℝ) :
    Mild g A B (fun _ _ x => x.2) :=
  ⟨1,one_pos,1,Eventually.of_forall fun _ _ _ x _ => by simp⟩

lemma Mild.mul (hF : Mild g A B F) (hG : Mild g A B G) :
    Mild g A B (fun h f x => F h f x * G h f x) := by
  obtain ⟨C,hC,i,hc⟩ := hF
  obtain ⟨D,hD,j,hd⟩ := hG
  refine ⟨C*D,by positivity,i+j,?_⟩
  filter_upwards [hc,hd] with h hh ht f hf x hx
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hh f hf x hx) (ht f hf x hx) (abs_nonneg _) (by positivity)

lemma fast (hf : Damped g A B F) : Fast g A B F := by
  obtain ⟨a,C,ha,hC,hc⟩ := hf
  exact ⟨a,C,ha,hC,hc.mono fun _ he _ hf x _ => he _ hf x⟩

lemma Fast.whole (hF : Fast g A B F)
    (hr : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → Slab (1/√h) (F h f)) :
    Damped g A B F := by
  obtain ⟨a,C,ha,hC,hc⟩ := hF
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [hc,hr,self_mem_nhdsWithin] with h hh ht hp f hf x
  rcases le_or_gt |√h*x.2| 1 with hx|hx
  · exact hh f hf x hx
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm] at hx
  rw [((ht f hf).off x ((div_lt_iff₀ (sqrt_pos.mpr hp)).mpr hx)).eq_of_nhds,Pi.zero_apply,abs_zero]
  positivity

lemma Fast.mildly (hF : Fast g A B F) : Mild g A B F := by
  obtain ⟨a,C,ha,hC,hc⟩ := hF
  refine ⟨C,hC,0,?_⟩
  filter_upwards [hc] with h hh f hf x hx
  rw [pow_zero]
  exact (hh f hf x hx).trans (mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))) hC.le)

lemma pow_bound (ha : 0 < a) (i : ℕ) :
    ∃ C > 0, ∀ s : ℝ, (1+|s|)^i ≤ C * exp (a*|s|) := by
  induction i generalizing a with
  | zero =>
    exact ⟨1,one_pos,fun s => by
      simpa using one_le_exp_iff.mpr (mul_nonneg ha.le (abs_nonneg s))⟩
  | succ i ih =>
    obtain ⟨C,hC,hc⟩ := ih (half_pos ha)
    refine ⟨C*(1+2/a),by positivity,fun s => ?_⟩
    have ht : 1 + |s| ≤ (1+2/a)*exp (a/2*|s|) := by
      have h₁ := one_le_exp_iff.mpr (mul_nonneg (half_pos ha).le (abs_nonneg s))
      have h₂ := add_one_le_exp (a/2*|s|)
      rw [add_mul,one_mul,div_mul_eq_mul_div 2 a]
      apply add_le_add h₁
      rw [le_div_iff₀ ha]
      linarith only [h₂]
    rw [pow_succ]
    apply (mul_le_mul (hc s) ht (by positivity) (by positivity)).trans_eq
    rw [mul_mul_mul_comm,← exp_add,← add_mul,add_halves]


lemma Mild.times (hF : Mild g A B F) (hG : Fast g A B G) :
    Fast g A B (fun h f x => F h f x * G h f x) := by
  obtain ⟨D,hD,i,hd⟩ := hF
  obtain ⟨a,C,ha,hC,hc⟩ := hG
  obtain ⟨K,hK,hk⟩ := pow_bound (half_pos ha) i
  refine ⟨a/2,D*K*C,by positivity,by positivity,?_⟩
  filter_upwards [hc,hd] with h hh ht f hf x hx
  have he := (ht f hf x hx).trans (mul_le_mul_of_nonneg_left (hk x.2) hD.le)
  rw [abs_mul]
  apply (mul_le_mul he (hh f hf x hx) (abs_nonneg _) (by positivity)).trans_eq
  rw [← mul_assoc D K,mul_mul_mul_comm,← exp_add,← add_mul,show a/2 + -a = -(a/2) by ring]

lemma Fast.times (hF : Fast g A B F) (hG : Mild g A B G) :
    Fast g A B (fun h f x => F h f x * G h f x) := by
  simpa only [mul_comm] using hG.times hF

lemma Fast.mul (hF : Fast g A B F) (hG : Fast g A B G) :
    Fast g A B (fun h f x => F h f x * G h f x) := hF.mildly.times hG

lemma Fast.add (hF : Fast g A B F) (hG : Fast g A B G) :
    Fast g A B (fun h f x => F h f x + G h f x) := by
  obtain ⟨b,D,hb,hD,hd⟩ := hF
  obtain ⟨a,C,ha,hC,hc⟩ := hG
  refine ⟨min b a,D+C,lt_min hb ha,by positivity,?_⟩
  filter_upwards [hc,hd] with h hh ht f hf x hx
  rw [add_mul]
  refine (abs_add_le ..).trans (add_le_add ((ht f hf x hx).trans ?_) ((hh f hf x hx).trans ?_))
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left ..)) (abs_nonneg _))) hD.le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right ..)) (abs_nonneg _))) hC.le

lemma Fast.sub (hF : Fast g A B F) (hG : Fast g A B G) :
    Fast g A B (fun h f x => F h f x - G h f x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hF.add ((scalar _ _ _ (-1)).times hG)

lemma Fast.div (hF : Fast g A B F) (a : ℝ) :
    Fast g A B (fun h f x => F h f x / a) := by
  simpa only [div_eq_mul_inv] using hF.times (scalar _ _ _ a⁻¹)

lemma Fast.sq (hF : Fast g A B F) : Fast g A B (fun h f x => F h f x ^ 2) := by
  simpa only [_root_.sq] using hF.mul hF

lemma Fast.cube (hF : Fast g A B F) : Fast g A B (fun h f x => F h f x ^ 3) := by
  simpa only [pow_succ _ 2] using hF.sq.mul hF

end Tangential.SelectStress
