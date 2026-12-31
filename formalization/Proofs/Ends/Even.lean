module
public import Proofs.Ends.Mirror

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def side (a : ℝ) (f : Field) : Field := fun p => if 0 < p.2 then f p else a*f (R 0 p)
def even (v : Jet) : Jet := (side 1 v.1,side 1 v.2.1,side (-1) v.2.2)

variable {v : Jet} {f g : Field}

lemma side_pos (a : ℝ) (f : Field) {p : Pt} (hp : 0 < p.2) : side a f p = f p := ite_eq_left hp
lemma side_neg (a : ℝ) (f : Field) {p : Pt} (hp : 0 < p.2) : side a f (R 0 p) = a*f p := by
  rw [side,ite_eq_right (by simp [R,hp.le]),R_R]

lemma side_sq (a : ℝ) (hf : MemLp f 2 (volume.restrict H)) :
    MemLp (side a f) 2 volume := by
  rw [plane_measure]
  refine MemLp.add_measure (hf.ae_eq ?_) (((hf.comp_measurePreserving
    ((preserved 0).restrict_preimage H_open.measurableSet)).const_mul a).ae_eq ?_)
  · filter_upwards [H_mem] with p hp using (side_pos a f hp).symm
  filter_upwards [ae_restrict_mem (H_open.measurableSet.preimage (preserved 0).measurable)]
    with p hp
  change 0 < 0-p.2 at hp
  rw [side,ite_eq_right (by linarith)]; rfl

lemma plane_int {f : Field} (hf : Integrable f) :
    (∫ x, f x) = (∫ x in H, f x) + ∫ x in H, f (R 0 x) := by
  rw [← R_int H 0 f,← integral_add_measure hf.integrableOn hf.integrableOn,← plane_measure]

lemma side_i (a : ℝ) (hf : MemLp f 2 (volume.restrict H)) (hg : Smooth g) :
    (∫ p, side a f p * g p) = ∫ p in H, f p * (g p + a*g (R 0 p)) := by
  have hi : Integrable (fun p => side a f p * g p) :=
    (side_sq a hf).integrable_mul (hg.reg.continuous.memLp_of_hasCompactSupport (p:=2) hg.comp)
  rw [plane_int hi]
  have he : IntegrableOn (fun p => side a f (R 0 p) * g (R 0 p)) H :=
    ((mapped 0 H_open.measurableSet).integrable_comp_emb (embedding 0)).mpr hi.integrableOn
  rw [← integral_add hi.integrableOn he]
  refine integral_congr_ae ?_
  filter_upwards [H_mem] with p hp
  rw [side_pos a f hp,side_neg a f hp]; ring

lemma even_confined (h : Confined H v) : Confined univ (even v) := by
  unfold Confined SquareJet
  rw [Measure.restrict_univ]
  refine ⟨⟨side_sq 1 h.1.1,side_sq 1 h.1.2.1,side_sq (-1) h.1.2.2⟩,?_⟩
  rw [integrableOn_univ,plane_measure,integrable_add_measure]
  constructor
  · apply h.2.congr
    filter_upwards [H_mem] with p hp
    simp [even,side_pos _ _ hp]
  apply ((mapped 0 H_open.measurableSet).integrable_comp_emb (embedding 0)).mp
  apply h.2.congr
  filter_upwards [H_mem] with p hp
  simp only [Function.comp_apply,even,side_neg _ _ hp,one_mul]; rfl

lemma even_form (h : StripTest H v) : CellForm none (even v) := by
  have hc := even_confined h.2
  refine ⟨⟨Wall.loc hc.1.1,Wall.loc hc.1.2.1,
    Wall.loc hc.1.2.2,?_⟩,hc,trivial⟩
  intro φ hφ
  have ht : Smooth φ := ⟨hφ.1,hφ.2.1⟩
  have hu := ht.mirror 0
  have hx := parts_x h (ht.add hu)
  have hy := parts_y h (ht.sub hu) (by intro s; simp [R])
  rw [dx_add (ht.reg.differentiable (by simp)) (hu.reg.differentiable (by simp)),dx_R] at hx
  rw [dy_sub (ht.reg.differentiable (by simp)) (hu.reg.differentiable (by simp)),dy_R _ ht,
    sub_neg_eq_add] at hy
  simp only [Measure.restrict_univ,even,side_i _ h.2.1.2.1 ht,side_i _ h.2.1.2.2 ht,
    side_i _ h.2.1.1 ht.dx,side_i _ h.2.1.1 ht.dy,one_mul,neg_one_mul,← sub_eq_add_neg]
  exact ⟨hx,hy⟩

end Tangential.Ends
