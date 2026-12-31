module
public import Proofs.Window.Square
import TauCeti.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Pointwise

/-- A continuous representative from four mass coordinates.
The integration square always lies above its lower left corner. -/
def view (u uy ux uxy : M) : SupField :=
  ((weight (fun _ => 1) continuous_const).op u +
    (weight (fun p => p.2-1) (continuous_snd.sub continuous_const)).op uy) +
  ((weight (fun p => p.1-1) (continuous_fst.sub continuous_const)).op ux +
    (weight (fun p => (p.1-1)*(p.2-1)) (by fun_prop)).op uxy)

def eval (φ : Test D) (v : SupField) : ℝ := ∫ z, φ.val z * v z

lemma eval_add (φ : Test D) (v w : SupField) : eval φ (v+w) = eval φ v + eval φ w := by
  have hi (f : SupField) : Integrable (fun z => φ.val z * f z) :=
    (φ.property.1.continuous.mul f.continuous).integrable_of_hasCompactSupport
      φ.property.2.1.mul_right
  unfold eval
  simp only [add_apply,mul_add]
  exact integral_add (hi _) (hi _)

variable {u uy ux uxy : M}
lemma view_eq (hx : W opened (1,0) u ux) (hy : W opened (0,1) u uy)
    (hxy : W opened (0,1) ux uxy) (φ : Test D) :
    eval φ (view u uy ux uxy) = avg φ u 0 := by
  unfold view
  rw [eval_add,eval_add,eval_add]
  unfold eval
  have h₁ := weighted_y φ u hy (fun _ => 1) continuous_const
  have h₂ := weighted_y φ ux hxy (fun s => s-1) (continuous_id.sub continuous_const)
  simp only [one_mul] at h₁
  rw [← h₁,← h₂]
  symm
  apply weight_ftc (f:=fun s => avg φ u (s,0)) (g:=fun s => avg φ ux (s,0))
    ((avg_cont ..).comp (continuous_id.prodMk continuous_const))
    ((avg_cont ..).comp (continuous_id.prodMk continuous_const))
  intro s _
  exact avg_weak φ hx (γ:=fun r => (r,0))
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)) le_rfl

lemma view_ae (hx : W opened (1,0) u ux) (hy : W opened (0,1) u uy)
    (hxy : W opened (0,1) ux uxy) : ⇑u =ᵐ[μ D] (view u uy ux uxy : Field) := by
  let F := view u uy ux uxy
  have hf : LocallyIntegrableOn (F : Field) D :=
    locallyIntegrableOn_of_locallyIntegrable_restrict F.continuous.locallyIntegrable
  have hu := loc (Lp.memLp u)
  have hd : ∀ᵐ z ∂(volume : Measure Pt), z ∈ D → (⇑u-(F : Field)) z = 0 := by
    apply opened.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.sub hf)
    intro φ hs hc ht
    have he := view_eq hx hy hxy ⟨φ,hs,hc,ht⟩
    rw [avg_eq] at he
    simp only [eval,sub_zero,compact_eq ht] at he
    have hi := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport hu hs.continuous hc ht
    have hj := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport hf hs.continuous hc ht
    change (∫ z, φ z • (⇑u z - F z)) = 0
    simp only [smul_sub]
    rw [integral_sub hi hj,sub_eq_zero]
    simpa only [smul_eq_mul,mul_comm,F] using he.symm
  rw [EventuallyEq,ae_restrict_iff' opened.measurableSet]
  exact hd.mono fun z hz h => sub_eq_zero.mp (hz h)

end Tangential.Wall.Flat
