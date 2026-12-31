module
public import Proofs.CylStrip.Pad

/-! Localized translations extend uniformly from the dense core to the whole mass space. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

lemma smooth_core (hf : Core T f) : Smooth T f := ⟨hf.smooth,hf.period⟩

lemma integral_push (ht : 0 < T) (hp : Period f T) (hi : L2Cell (some T) f) (t : Pt) :
    pair (some T) (push f t) (push f t) = pair (some T) f f := by
  let e : Pt ≃ᵐ Pt := MeasurableEquiv.addRight (t.1,0)
  have he : MeasurePreserving e volume volume := measurePreserving_add_right _ _
  have hs : e ⁻¹' region (some T) = region (some T) := by
    ext p
    change (p.2+(0:ℝ)) ∈ Ioo 0 T ↔ p.2 ∈ Ioo 0 T
    rw [add_zero]
  have hh := he.setIntegral_preimage_emb e.measurableEmbedding
    (shift f t.2 * shift f t.2) (region (some T))
  rw [hs] at hh
  refine Eq.trans ?_ (pair_rotate ⟨ht,hp⟩ hp hi hi t.2)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) hh
  change f (p.1+t.1,p.2+t.2) * f (p.1+t.1,p.2+t.2) =
    f (p.1+t.1,p.2+0+t.2) * f (p.1+t.1,p.2+0+t.2)
  rw [add_zero]

lemma push_l2 (ht : 0 < T) (hp : Period f T) (hc : Continuous f)
    (hi : L2Cell (some T) f) (t : Pt) : L2Cell (some T) (push f t) := by
  have hh : L2Cell (some T) (shift f t.2) := hp.shift_l2 ht hi hc.aestronglyMeasurable _
  let e := fun p : Pt => p + (t.1,0)
  have he : MeasurePreserving e volume volume := measurePreserving_add_right _ _
  have hs : e ⁻¹' region (some T) = region (some T) := by
    ext p
    change p.2+0 ∈ Ioo 0 T ↔ p.2 ∈ Ioo 0 T
    rw [add_zero]
  have h := he.restrict_preimage (s:=slab T) (measurableSet_Ioo.preimage measurable_snd)
  change MeasurePreserving e (volume.restrict (e ⁻¹' region (some T))) _ at h
  rw [hs] at h
  have heq : push f t = shift f t.2 ∘ e := by
    funext p
    change f (p.1+t.1,p.2+t.2) = f (p.1+t.1,p.2+0+t.2)
    rw [add_zero]
  rw [heq]
  exact hh.comp_measurePreserving h

def localized (hχ : Strip T R χ) (t : Pt) : D T →ₗ[ℝ] H T where
  toFun f := read hχ (smooth_core f.good) t
  map_add' f g := by
    unfold read
    rw [← map_add]
    exact congrArg D.embed (Subtype.ext (mul_add _ _ _))
  map_smul' r f := by
    unfold read
    rw [← map_smul]
    exact congrArg D.embed (Subtype.ext (mul_smul_comm r χ (push f.val t)))

lemma localized_bound (hχ : Strip T R χ) (t : Pt) (u : D T) :
    ‖localized hχ t u‖ ≤ ‖hχ.pack‖ * ‖D.embed u‖ := by
  have hh : N T (push u.val t) = N T u.val := by
    have he := integral_push hχ.pos u.good.period u.good.l2 t
    exact (sq_eq_sq₀ (massNorm_nonneg _ _) (massNorm_nonneg _ _)).mp
      (by rw [massNorm_sq,massNorm_sq,he])
  change ‖D.embed (clip hχ (smooth_core u.good) t)‖ ≤ _
  rw [D.norm,D.norm,← hh]
  exact (massNorm_mul (push_l2 hχ.pos u.good.period u.good.smooth.continuous u.good.l2 t) hχ.reg.continuous (a:=‖hχ.pack‖)
    (fun p => by rw [← Real.norm_eq_abs]; exact hχ.pack.norm_coe_le_norm p)).2

def move (hχ : Strip T R χ) (t : Pt) := (localized hχ t).extendOfNorm D.embed

lemma move_embed (b : Frame c T) (hχ : Strip T R χ) (t : Pt) (u : D T) :
    move hχ t (D.embed u) = read hχ (smooth_core u.good) t :=
  LinearMap.extendOfNorm_eq (f:=localized hχ t) (D.embed_dense b) ⟨_,localized_bound hχ t⟩ u

lemma move_le (b : Frame c T) (hχ : Strip T R χ) (t : Pt) (x : H T) :
    ‖move hχ t x‖ ≤ ‖hχ.pack‖ * ‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le (D.embed_dense b) _ (localized_bound hχ t) x

end Tangential.CylStrip
