module
public import Proofs.Ends.Join

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l : ℝ} {v u : Jet} {f U : Field}

lemma slab_measure (l : ℝ) :
    volume.restrict (slab (2*l)) =
      volume.restrict (slab l) + volume.restrict (R (2*l) ⁻¹' slab l) := by
  have hd : Disjoint (slab l) (R (2*l) ⁻¹' slab l) := by
    refine disjoint_left.mpr ?_
    intro x hx hk
    change 2*l-x.2 ∈ Ioo 0 l at hk
    linarith [hx.2,hk.2]
  rw [← Measure.restrict_union hd ((slab_o l).measurableSet.preimage (preserved _).measurable)]
  apply Measure.restrict_congr_set
  filter_upwards [ae_snd_ne l] with p hp
  simp only [slab,mem_union,mem_preimage,mem_ofPred,mem_Ioo,R]
  rcases lt_or_gt_of_ne hp with h|h <;> constructor <;> intro hh <;> grind

lemma slab_integral (hf : IntegrableOn f (slab (2*l))) :
    (∫ p in slab (2*l), f p) = ∫ p in slab l, f p + f (R (2*l) p) := by
  rw [IntegrableOn,slab_measure,integrable_add_measure] at hf
  have hi : IntegrableOn (fun p => f (R (2*l) p)) (slab l) :=
    ((mapped (2*l) (slab_o l).measurableSet).integrable_comp_emb (embedding _)).mpr hf.2
  rw [slab_measure,integral_add_measure hf.1 hf.2,integral_add hf.1 hi,R_int]

lemma Doubles.val (h : Doubles l v u) {p : Pt} (hp : p ∈ slab l) :
    u.1 p = v.1 p ∧ u.2.1 p = v.2.1 p ∧ u.2.2 p = v.2.2 p := by
  simpa only [eval,Prod.mk.injEq] using h.pos p hp

lemma Doubles.opp (h : Doubles l v u) {p : Pt} (hp : p ∈ slab l) :
    u.1 (R (2*l) p) = v.1 p ∧ u.2.1 (R (2*l) p) = v.2.1 p ∧ u.2.2 (R (2*l) p) = -v.2.2 p := by
  have hh := (eval_per h.form.2.2.2 (R 0 p)).trans (h.neg p hp)
  rw [show move (2*l) (R 0 p) = R (2*l) p by ext <;> simp [move,R];ring] at hh
  simpa only [eval,bar,Prod.mk.injEq] using hh

lemma reflect_eq (he : EvenZ U) (hp : Period U (2*l)) (p : Pt) : U (R (2*l) p) = U p := by
  have h := congrFun hp (p.1,-p.2)
  simpa only [shift,he _ _,R,sub_eq_neg_add] using h

lemma Doubles.q (h : Doubles l v u) (hU : Matched U) (he : EvenZ U) (hp : Period U (2*l)) :
    cellQ (some (2*l)) U u = 2 * cellQ (some l) U v := by
  rw [q_eq,q_eq,region,region,slab_integral (h.form.int_density hU),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [slab_mem l] with x hx
  obtain ⟨h₁,h₂,h₃⟩ := h.val (p:=x) hx
  obtain ⟨h₄,h₅,h₆⟩ := h.opp (p:=x) hx
  simp only [density,h₁,h₂,h₃,h₄,h₅,h₆,reflect_eq he hp]
  ring

end Tangential.Ends
