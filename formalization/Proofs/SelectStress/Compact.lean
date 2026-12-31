module
public import Proofs.SelectStress.Decay

/-! The physical stress has a bounded derivative in arclength. Extract one periodic continuous limit. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

variable {L Y : Steps} {U : Solutions} {φ : ℕ → ℕ} {H S : Line} {W : Field}

def data (A : ℝ → Field) (L : Steps) (U : Solutions) : Solutions :=
  fun n => deficit A (L n) (U n)

lemma bound_data (hs : g.SequenceBound A B L U) :
    ∀ᶠ n in atTop, Bounded g A B (L n) (data A L U n) :=
  hs.2.mono fun n hn => ⟨U n,hn,rfl⟩

lemma restrict (hs : g.SequenceBound A B L U) (hφ : StrictMono φ) :
    g.SequenceBound A B (L ∘ φ) (U ∘ φ) :=
  ⟨hs.1.comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually hs.2⟩

lemma total_bound {F : ℝ → Field → Field} (hf : Damped g A B F) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ t, |sumLine (F h f) t| ≤ C := by
  obtain ⟨a,C,ha,hC,hc⟩ := hf
  let D := ∫ s : ℝ, C * exp (-a * |s|)
  refine ⟨|D|+1,by positivity,?_⟩
  filter_upwards [hc] with h he f hb t
  rw [← Real.norm_eq_abs]
  refine le_trans (b:=D) (norm_integral_le_of_norm_le ((exp_abs_int ha).const_mul C)
    (Eventually.of_forall fun s => ?_)) ((le_abs_self D).trans (lt_add_one _).le)
  rw [Real.norm_eq_abs]
  exact he f hb (t,s)

lemma bounds (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (β : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      (∀ t, |read d β h f t| ≤ C) ∧ (∀ t, |rate d β h f t| ≤ K) ∧
      (∀ t s, |read d β h f t-read d β h f s| ≤ K*|t-s|) := by
  obtain ⟨hu,hv,_⟩ := decay d hl hb β
  obtain ⟨C,hC,hc⟩ := total_bound hu
  obtain ⟨K,hK,hk⟩ := total_bound hv
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [hc,hk,d.valid,upper_sol d] with h he ht hh ha f hf
  exact ⟨fun t => he f hf (t/h),fun t => ht f hf (t/h),
    line_dist_le (fun t => (applies hh ha hf β t).2.2) (fun t => ht f hf (t/h))⟩

structure Chosen (d : Built g c A I₀) (B : ℝ) (L : Steps) (U : Solutions) (S : Line) : Prop where
  loc : g.Localization c A
  pos : 0 < B
  seq : g.SequenceBound A B L U
  cont : Continuous S
  periodic : Function.Periodic S g.ell
  limit : ∀ y, Tendsto (fun n => read d 0 (L n) (data A L U n) y) atTop (𝓝 (S y))

lemma extract (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B)
    (hs : g.SequenceBound A B L U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : Line, Chosen d B (L ∘ φ) (U ∘ φ) S := by
  obtain ⟨C,K,hC,hK,hc⟩ := bounds d hl hb 0
  let F : ℕ → Field := fun n x => read d 0 (L n) (data A L U n) x.1 / C
  have he := (hs.1.eventually hc).and (bound_data hs)
  have hb' (x) : ∀ᶠ n in atTop, |F n x| ≤ 1 := by
    filter_upwards [he] with n hn
    rw [show F n x = _/C from rfl,abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    exact (hn.1 _ hn.2).1 _
  obtain ⟨φ,f,hφ,hf,hlim⟩ := growing_extract hb' (fun x => by
    refine ⟨K/C,by positivity,?_⟩
    filter_upwards [he] with n hn z _
    simp only [F,Prod.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hC,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (((hn.1 _ hn.2).2.2 _ _).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) hK.le)) hC.le)
  let S := fun y => f (y,0)*C
  have hi (y) : Tendsto (fun n => read d 0 (L (φ n)) (data A L U (φ n)) y) atTop (𝓝 (S y)) := by
    simpa only [F,S,div_mul_cancel₀ _ hC.ne'] using
      (hlim (y,0) (fun _ => (y,0)) tendsto_const_nhds).mul_const C
  refine ⟨φ,hφ,S,hl,hb,restrict hs hφ,(hf.comp (continuous_id.prodMk continuous_const)).mul
    continuous_const,fun y => ?_,hi⟩
  exact tendsto_nhds_unique (hi (y+g.ell)) ((hi y).congr'
    ((hs.1.comp hφ.tendsto_atTop).eventually (repeats d) |>.mono fun _ hh => (hh 0 _ y).symm))

end Tangential.SelectStress
