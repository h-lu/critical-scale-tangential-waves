module
public import Proofs.Conormal.Classical

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {U φ : Field} {l : ℝ} {u v : Jet}

def Homogeneous (S : Set Pt) (U : Field) (v : Jet) :=
  ∀ φ : Field, Smooth φ → StripPairing U S v φ = 0

lemma reflect_test (a : ℝ) (ht : Smooth φ) (U : Field) (x : Pt)
    (he : U (R a x) = U x) (hu : u.1 x = v.1 x ∧ u.2.1 x = v.2.1 x ∧ u.2.2 x = v.2.2 x)
    (hv : u.1 (R a x) = v.1 x ∧ u.2.1 (R a x) = v.2.1 x ∧ u.2.2 (R a x) = -v.2.2 x) :
    cross U u (jet φ) x + cross U u (jet φ) (R a x) =
    cross U v (jet (φ + φ ∘ R a)) x := by
  have h := ht.reg.differentiable (by simp)
  have k := (ht.mirror a).reg.differentiable (by simp)
  simp only [cross,jet,he,hu.1,hu.2.1,hu.2.2,hv.1,hv.2.1,hv.2.2,dx_add h k,dy_add h k,
    dx_R,dy_R _ ht,Pi.add_apply,Pi.neg_apply,Function.comp_apply]
  ring

lemma reflect_strip (d : Doubles l v u) (hm : Matched U) (hp : Period U (2*l)) (he : EvenZ U)
    (h : Homogeneous (slab l) U v) : Homogeneous (slab (2*l)) U u := by
  intro φ ht
  have hW := (Wall.weak_iff isOpen_univ).mp d.form.1
  have hs : StripTest (slab (2*l)) u :=
    ⟨(Wall.weak_iff (slab_o _)).mpr ⟨hW.1.mono le_top,hW.2.mono le_top⟩,d.form.2.1⟩
  have hi := test_int hs hm.1.continuous ht
  change (∫ x in slab (2*l), cross U u (jet φ) x) = 0
  rw [slab_integral hi]
  refine Eq.trans ?_ (h _ (ht.add (ht.mirror (2*l))))
  apply integral_congr_ae
  filter_upwards [slab_mem l] with x hx
  exact reflect_test _ ht U _ (reflect_eq he hp _) (d.val (p:=x) hx) (d.opp (p:=x) hx)

lemma reflect_plane (hv : StripTest H v) (hm : Matched U) (he : EvenZ U)
    (h : Homogeneous H U v) : Homogeneous univ U (even v) := by
  intro φ ht
  have d := even_form hv
  have hi : Integrable (cross U (even v) (jet φ)) := integrableOn_univ.mp
    (test_int ⟨d.1,d.2.1⟩ hm.1.continuous ht)
  change (∫ x in univ, cross U (even v) (jet φ) x) = 0
  rw [Measure.restrict_univ,plane_int hi]
  have hj := ((mapped 0 H_open.measurableSet).integrable_comp_emb (embedding 0)
    (g:=cross U (even v) (jet φ))).mpr hi.integrableOn
  erw [← integral_add hi.integrableOn hj]
  refine Eq.trans ?_ (h _ (ht.add (ht.mirror 0)))
  apply integral_congr_ae
  filter_upwards [H_mem] with x hx
  apply reflect_test 0 ht
  · simp [R,he x.1 x.2]
  · simp [even,side_pos _ _ hx]
  simp [even,side_neg _ _ hx]

end Tangential.Conormal
