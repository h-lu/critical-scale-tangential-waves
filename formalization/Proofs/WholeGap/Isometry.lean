module
public import Proofs.SmallGap.Complete

/-! Translations and reflections of whole-plane weak jets and section pairings. -/
@[expose] public noncomputable section
namespace Tangential.WholeGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap

variable {v : Jet} {f X U : Field} {a : ℝ}

lemma confined_comp {F : Pt → Pt} (hF : MeasurePreserving F volume volume)
    (he : MeasurableEmbedding F) (hx : ∀ p, (F p).1 = p.1) (hv : Confined univ v) :
    Confined univ (v.1 ∘ F,v.2.1 ∘ F,v.2.2 ∘ F) := by
  simp only [Confined,SquareJet,IntegrableOn,Measure.restrict_univ] at hv ⊢
  refine ⟨⟨hv.1.1.comp_measurePreserving hF,hv.1.2.1.comp_measurePreserving hF,
    hv.1.2.2.comp_measurePreserving hF⟩,?_⟩
  simpa only [Function.comp_def,hx] using (hF.integrable_comp_emb he).mpr hv.2

lemma translate (hv : CellForm none v) (a : ℝ) : CellForm none (shiftJet v a) :=
  ⟨hv.1.rotate _,confined_comp (move_preserving a) (move_embedding _) (fun _ => rfl) hv.2.1,trivial⟩

lemma reverse (hv : CellForm none v) (a : ℝ) : CellForm none (back a v) := by
  have hh := confined_comp (v:=v) (preserved a) (embedding _) (fun _ => rfl) hv.2.1
  have ht : SquareJet univ (back a v) := ⟨hh.1.1,hh.1.2.1,hh.1.2.2.neg⟩
  refine ⟨⟨Wall.loc ht.1,Wall.loc ht.2.1,Wall.loc ht.2.2,?_⟩,⟨ht,hh.2⟩,trivial⟩
  intro φ hφ
  have hs : Smooth φ := ⟨hφ.1,hφ.2.1⟩
  have hk := hs.mirror a
  obtain ⟨hx,hy⟩ := hv.1.2.2.2 _ ⟨hk.reg,hk.comp,subset_univ _⟩
  rw [dx_R] at hx
  rw [dy_R _ hs] at hy
  have hi (g : Field) := ((preserved a).integral_comp (embedding _) g).symm
  simp only [Measure.restrict_univ] at hx hy ⊢
  constructor
  · rw [hi (fun p => (back a v).2.1 p * φ p),hi (fun p => (back a v).1 p * dx φ p)]
    simpa only [back,Function.comp_apply,R_R] using hx
  rw [hi (fun p => (back a v).2.2 p * φ p),hi (fun p => (back a v).1 p * dy φ p)]
  simp only [back,Function.comp_apply,R_R,Pi.neg_apply,neg_mul,mul_neg,integral_neg,neg_neg] at hy ⊢
  rw [hy]

lemma shift_orth (ho : Orth univ X f) (a : ℝ) : Orth univ (shift X a) (shift f a) := by
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae ho] with z hz _
  exact hz trivial

lemma back_orth {b T : ℝ} (ho : Orth univ X v.1) (hh : ∀ p, X p = b * X (R T p)) :
    Orth univ X (back T v).1 := by
  filter_upwards [(Measure.measurePreserving_sub_left volume T).quasiMeasurePreserving.ae ho]
    with z hz _
  specialize hz trivial
  simp only [back,Function.comp_apply,R]
  have he (s : ℝ) : X (s,z) = b * X (s,T-z) := hh _
  simp only [he,mul_assoc,integral_const_mul,hz,mul_zero]

def cost (a : ℝ) (U : Field) (v : Jet) : Field :=
  fun p => density U v p - a * v.1 p^2

lemma integral_cost {S : Set Pt} (hi : IntegrableOn (density U v) S)
    (hm : IntegrableOn (fun p => v.1 p^2) S) :
    ∫ p in S, cost a U v p = Q S U v - a * sqMass S v.1 := by
  unfold cost
  rw [integral_sub hi (hm.const_mul _),integral_const_mul]
  rfl

lemma cost_int (hv : CellForm none v) (hu : Matched U) : Integrable (cost a U v) := by
  have hi : IntegrableOn (cost a U v) (region none) :=
    (hv.int_density hu).sub (hv.int_mass.const_mul _)
  exact integrableOn_univ.mp hi

lemma cost_reverse {T : ℝ} (hh : ∀ p, U (R T p) = U p) (v : Jet) (p : Pt) :
    cost a U v (R T p) = cost a U (back T v) p := by
  simp only [cost,back,Function.comp_apply,density,Pi.neg_apply,neg_sq,hh]

end Tangential.WholeGap

