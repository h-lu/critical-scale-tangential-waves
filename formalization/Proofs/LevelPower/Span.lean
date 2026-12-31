module
public import Proofs.LevelInverse.Directions

/-! Smooth representatives and diagonal powers on the initial Neumann spectral space. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

def Smooth (x : graph g.Ω) := ∃ f : Field, Rep x (jet f) ∧ ContDiffOn ℝ ∞ f g.closed

lemma eigen_smooth (hx : S.Eigen x a) : Smooth x := by
  have he : ⇑(S.forcing a x) =ᵐ[μ g.Ω] (0 : Field) + System.density g h u a * ⇑(J g.Ω x) := by
    rw [zero_add]
    exact S.forcing_eq EventuallyEq.rfl
  obtain ⟨f,hf,hs,_⟩ := S.dom.linear (S.poisson.mp hx)
    (r:=0) contDiffOn_const (S.smooth_density a) he
  exact ⟨f,hf,hs⟩

abbrev Coeff (m : ℕ) := Fin m → ℝ

variable (r : S.Resolution)
def span (z : Coeff m) : graph g.Ω := r.combine Fin.val Finset.univ z

lemma smooth (z : Coeff m) : Smooth (span r z) := by
  choose F hr hs using fun i : Fin m => eigen_smooth (r.eigen i.val)
  have hd : ContDiffOn ℝ ∞ (∑ i, z i • F i) g.closed := by
    rw [show (∑ i, z i • F i) = fun x => ∑ i, z i • F i x by ext; simp]
    exact ContDiffOn.sum fun i _ => (hs i).const_smul (z i)
  refine ⟨_,rep_jet S.dom.opened ((hd.of_le (by simp)).mono subset_closure) ?_,hd⟩
  have hh : Rep (span r z) (∑ i, z i • jet (F i)) := by
    unfold span System.Resolution.combine
    exact Rep.sum Finset.univ fun i _ => (hr i).smul (z i)
  simpa only [Prod.fst_sum,Prod.smul_fst,jet] using hh.val

lemma mass (z : Coeff m) : ‖J g.Ω (span r z)‖^2 = ∑ i, z i^2 :=
  r.square Fin.val_injective _ _

lemma positive {z : Coeff m} (hz : z ≠ 0) : 0 < ‖J g.Ω (span r z)‖ :=
  norm_pos_iff.mpr (fun he => (r.positive Fin.val_injective hz).ne'
    (by change ‖J g.Ω (span r z)‖^2 = 0; simp [he]))

lemma energy (z : Coeff m) (k : ℝ) :
    shifted S k (span r z) (span r z) = ∑ i, (r.l i.val+k)*z i^2 := by
  rw [LevelInverse.apply,real_inner_self_eq_norm_sq,mass]
  unfold span
  rw [r.energy Fin.val_injective,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma against (z : Coeff m) (k : ℝ) (x : graph g.Ω) :
    shifted S k (span r z) x = ∑ i, (r.l i.val+k)*z i*r.coef x i.val := by
  rw [LevelInverse.apply,span,r.energy_sum]
  simp only [System.Resolution.combine,map_sum,map_smul,r.mass,sum_inner,real_inner_smul_left,
    Finset.mul_sum,← Finset.sum_sub_distrib,System.Resolution.coef]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Tangential.LevelPower
