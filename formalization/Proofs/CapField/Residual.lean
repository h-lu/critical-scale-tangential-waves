module
public import Proofs.CapField.Divergence

/-! Flat divergence error for the actual section over the entire infinite cylinder. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

lemma transition {M : Field} (hm : ContDiff ℝ ∞ M) (hu : ContDiff ℝ ∞ u)
    (hM : M x ∈ Icc (1/2:ℝ) 2 ∧ |dx M x| ≤ 1 ∧ |dy M x| ≤ 1)
    (h₀ : |u x| ≤ C) (hs : |F x| * |u x| ≤ K)
    (h₁ : |u x| ≤ e) (h₂ : |dx u x| ≤ e) (h₃ : |dy u x| ≤ e)
    (h₄ : |dx (dx u) x| ≤ e) (h₅ : |dy (dy u) x| ≤ e) :
    |force M F u x| ≤ 2*(2*K+C*e+(e+e)) + 4*(e+e+e) := by
  have hp : 0 < M x := by linarith [hM.1.1]
  have hb : |M x - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hM.1.1,hM.1.2])
  rw [expand hm hu hp.ne']
  apply (abs_add_le ..).trans
  refine add_le_add ?_ ((pert_est hM.1.1 hb hM.2.1 hM.2.2 u).trans ?_)
  · rw [abs_mul,abs_of_pos hp]
    apply mul_le_mul hM.1.2 _ (abs_nonneg _) zero_le_two
    apply (abs_sub ..).trans
    rw [sub_mul,mul_assoc,lap,Pi.add_apply]
    refine add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ((abs_add_le ..).trans (add_le_add h₄ h₅))
    · rw [abs_mul,abs_mul,abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hs zero_le_two
    rw [abs_mul]
    exact mul_le_mul h₀ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₀)
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₄ h₂) h₃) (by norm_num)

def defects (d : Built g c A I₀) (h : ℝ) (f : Field) :=
  force (metric d h) (state d h) (value d h f)

lemma uniform (d : Built g c A I₀) (hb : 0 < B) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x, |value d h f x| ≤ C := by
  simpa only [mixed_zero] using time_jets d hb 0

lemma edges (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (n : ℕ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x : Pt, 1/3 ≤ |√h*x.2| →
        let u := value d h f
        |u x| ≤ D*h^n ∧ |dx u x| ≤ D*h^n ∧ |dy u x| ≤ D*h^n ∧
          |dx (dx u) x| ≤ D*h^n ∧ |dy (dy u) x| ≤ D*h^n := by
  have ht : (0:ℝ) < 1/3 := by norm_num
  obtain ⟨E,hE,he⟩ := (value_decay d hl hb).away ht n
  obtain ⟨H,hH,hh⟩ := (time_decay d hl hb 1).away ht n
  obtain ⟨J,hJ,hj⟩ := (normal_decay d hl hb 1).away ht n
  obtain ⟨K,hK,hk⟩ := (time_decay d hl hb 2).away ht n
  obtain ⟨L,hL,hl⟩ := (normal_decay d hl hb 2).away ht n
  refine ⟨E+H+J+K+L,by positivity,?_⟩
  filter_upwards [he,hh,hj,hk,hl,d.valid] with h he hh hj hk hl hv f hf x hx
  have ha := he f hf x hx
  have h₁ := hh f hf x hx
  have h₂ := hj f hf x hx
  have h₃ := hk f hf x hx
  have h₄ := hl f hf x hx
  simp only [next_x,next_y,mixed_zero] at h₁ h₂ h₃ h₄
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hv.1.le _)),
    h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hv.1.le _)),
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hv.1.le _)),
    h₃.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hv.1.le _)),
    h₄.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hv.1.le _))⟩

theorem residual_bound (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (n : ℕ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x, |defects d h f x| ≤ D*h^n := by
  obtain ⟨C,hC,hc⟩ := uniform d hb
  obtain ⟨D,hD,hd⟩ := edges d hl hb n
  obtain ⟨E,hE,he⟩ := (value_decay d hl hb).away (show (0:ℝ) < 1/3 by norm_num) (n+1)
  obtain ⟨K,hK,hk⟩ := on_window d
  refine ⟨2*(2*(K*E)+C*D+(D+D)) + 4*(D+D+D),by positivity,?_⟩
  filter_upwards [hc,hd,he,hk,d.valid,upper_sol d,moderate d] with h hc hd he hk hv ha hm f hf x
  have hs := hf.smooth d.geo ha
  have hp := hv.1
  rw [defects]
  rcases lt_or_ge |√h*x.2| (1/3) with hx|hx
  · rw [physical hv hs (hf.pde d.geo ha) hx,abs_zero]
    positivity
  rcases le_or_gt |√h*x.2| (1/2) with hy|hy
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd f hf x hx
    have ht : |state d h x| * |value d h f x| ≤ K*E*h^n := by
      apply (mul_le_mul (hk x (hy.trans (by norm_num))) (he f hf x hx)
        (abs_nonneg _) (by positivity)).trans_eq
      rw [pow_succ]
      field_simp
    apply (transition (metric_smooth hv) (reg hv hs) (hm x) (hc f hf x) ht h₁ h₂ h₃ h₄ h₅).trans_eq
    ring
  rw [vanished d hy f,abs_zero]
  positivity

end Tangential.CapField
