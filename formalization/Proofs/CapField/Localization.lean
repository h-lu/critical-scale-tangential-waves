module
public import Proofs.CapField.Derivatives

/-! Exponential localization of all bounded-layer deficits and of their cut representatives. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

def Damped (g : Geometry) (A : ℝ → Field) (B : ℝ) (F : ℝ → Field → Field) :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ f, Bounded g A B h f → ∀ x, |F h f x| ≤ C * exp (-a * |x.2|)

lemma decays (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ f, Bounded g A B h f → ∀ x ∈ g.closed, |f x| ≤ C * exp (-a * g.distCurve x / h) := by
  obtain ⟨a,C,ha,hC,hc⟩ := (hl.2 B hb).1
  obtain ⟨_,_,_,_,hu⟩ := d.upper.1
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [small_iff.mp hu,small_iff.mp hc] with h ht hz f hf x hx
  obtain ⟨u,hs,rfl⟩ := hf
  rcases (ht.2.2.2.2.2.1 _ hs.1).2.2 with he|he
  · rw [deficit,he hx,sub_self,zero_div,abs_zero]
    positivity
  rw [abs_of_pos (he x hx)]
  exact hz u hs x hx

lemma raw_decay (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x : Pt, |h*x.2| < g.r₀ → |raw g h f x| ≤ C * exp (-a*|x.2|) := by
  obtain ⟨a,C,ha,hC,hc⟩ := decays d hl hb
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [hc,d.valid] with h he hh f hf x hx
  have ht := he f hf _ (subset_closure (loc d.geo hx))
  rw [WaveSpatial.position,(TubeMeasure.facts d.geo hx.le).2.1,abs_mul,abs_of_pos hh.1,
    show -a*(h*|x.2|)/h = -a*|x.2| by field_simp [hh.1.ne']] at ht
  exact ht

lemma value_decay (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    Damped g A B (value d) := by
  obtain ⟨a,C,ha,hC,hc⟩ := raw_decay d hl hb
  obtain ⟨D,hD,hd⟩ := cut_bound d.inner
  refine ⟨a,D*C,ha,by positivity,?_⟩
  filter_upwards [hc,d.valid] with h he hh f hf x
  rcases le_or_gt |√h*x.2| (1/2) with hx|hx
  · rw [value,Pi.mul_apply,abs_mul,mul_assoc]
    exact mul_le_mul (hd _) (he f hf _ (inside hh (hx.trans (by norm_num)))) (abs_nonneg _) hD.le
  rw [(after d hx f).eq_of_nhds,Pi.zero_apply,abs_zero]
  positivity

lemma exp_away (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → ∀ s, r ≤ |√h*s| → exp (-a*|s|) ≤ C*h^n := by
  obtain ⟨C,hC,hc⟩ := PhaseBound.gain (mul_pos ha hr) n
  refine ⟨C,hC,fun h hh s hs => ?_⟩
  have he := hc h hh (a*s) (by
    rw [mul_left_comm,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hs ha.le)
  rw [abs_mul,abs_of_pos ha,mul_right_comm] at he
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact he

lemma Damped.away {F : ℝ → Field → Field} (hd : Damped g A B F) (hr : 0 < r) (n : ℕ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x : Pt, r ≤ |√h*x.2| → |F h f x| ≤ D*h^n := by
  obtain ⟨a,C,ha,hC,hc⟩ := hd
  obtain ⟨K,hK,hk⟩ := exp_away ha hr n
  refine ⟨C*K,by positivity,?_⟩
  filter_upwards [hc,Jet.small_one] with h he hh f hf x hx
  rw [mul_assoc]
  exact (he f hf x).trans (mul_le_mul_of_nonneg_left (hk _ hh.1 _ hx) hC.le)

end Tangential.CapField
