module
public import Proofs.Floquet.Regular

/-! The graph solutions satisfy both Floquet conditions and the
classical equation of the reviewed statement. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter Galerkin MeasureTheory
open scoped Topology ContDiff
variable {c : Cells} {T k a β : ℝ} {b : Frame c T} {w : D T} {x : Floquet.Space T}
  {u v : CField}

def cDx (v : CField) (x : Pt) := deriv (fun s => v (s,x.2)) x.1
def cjet (v : CField) : CJet := (v,cDx v,cdy v)

lemma Twisted.dx (h : Twisted T β v) : Twisted T β (cDx v) := by
  intro s z
  simp only [cDx,h _ _,deriv_const_mul_field]

lemma Twisted.dy (h : Twisted T β v) : Twisted T β (cdy v) := by
  intro s z
  rw [cdy,cdy,← deriv_comp_add_const (fun t => v (s,t)) T z]
  simp only [h _ _,deriv_const_mul_field]

lemma Twisted.add (h : Twisted T β v) (g : Twisted T β u) : Twisted T β (v+u) :=
  fun s z => by simp only [Pi.add_apply,h _ _,g _ _,mul_add]
lemma Twisted.smul (h : Twisted T β v) (r : ℂ) : Twisted T β (r • v) :=
  fun s z => by simp only [Pi.smul_apply,smul_eq_mul,h _ _]; ring
lemma Twisted.sub (h : Twisted T β v) (g : Twisted T β u) : Twisted T β (v-u) :=
  fun s z => by simp only [Pi.sub_apply,h _ _,g _ _,mul_sub]
lemma Twisted.zero (T β : ℝ) : Twisted T β 0 := by intro s z; simp

namespace Floquet

abbrev CL2 (T : ℝ) (v : CField) := MemLp v 2 (volume.restrict (slab T))

lemma join_l2 {f g : Field} (hf : L2Cell (some T) f) (hg : L2Cell (some T) g) :
    CL2 T (join f g) :=
  (hf.ofReal (K:=ℂ)).add ((hg.ofReal (K:=ℂ)).mul_const Complex.I)

lemma phase_l2 (k : ℝ) (h : CL2 T v) : CL2 T (χ k * v) := by
  exact h.mono ((χ_reg k).continuous.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (Eventually.of_forall fun p => by simp only [Pi.mul_apply,norm_mul,norm_χ,one_mul,le_refl])

lemma lift_l2 (b : Frame c T) (k : ℝ) (x : Space T) : CL2 T (lift b k x) :=
  phase_l2 k (join_l2 (b.B_l2 _) (b.B_l2 _))

lemma equation_iff {U : Field} : TwistEquation T β U a v ↔
    ContDiff ℝ 2 v ∧ Twisted T β v ∧ CL2 T v ∧
      (∀ p, lap (Complex.re ∘ v) p = (2*U p-a)*(Complex.re ∘ v) p) ∧
        (∀ p, lap (Complex.im ∘ v) p = (2*U p-a)*(Complex.im ∘ v) p) := by
  constructor
  · rintro ⟨hr,ht,_,hi,he⟩
    refine ⟨hr,ht,hi,fun p => ?_,fun p => ?_⟩
    · have h := congrArg Complex.re (he p)
      simp [cLap] at h
      simp only [Function.comp_apply]
      linarith only [h]
    have h := congrArg Complex.im (he p)
    simp [cLap] at h
    simp only [Function.comp_apply]
    linarith only [h]
  rintro ⟨hr,ht,hi,hf,hg⟩
  refine ⟨hr,ht,ht.dy,hi,fun p => ?_⟩
  apply Complex.ext <;> simp [cLap,hf p,hg p] <;> ring

lemma lift_equation (hk : k*T=tau*β) (hx : residual b (b.input w) k a x = 0) :
    TwistEquation T β (c.U w.val) a (lift b k x) := by
  obtain ⟨hr,hf⟩ := lift_reg_re hx
  obtain ⟨hi,hg⟩ := lift_reg_im hx
  refine equation_iff.mpr ⟨?_,lift_twisted _ hk _,lift_l2 ..,hf,hg⟩
  rw [← join_eq (lift b k x)]
  exact join_reg hr hi

lemma Ordered.physical (o : Ordered b (b.input w) k) (hk : k*T=tau*β) (i : ℕ) :
    TwistEquation T β (c.U w.val) (o.level i) (lift b k (o.source i)) := by
  apply lift_equation hk
  simp only [residual,sub_apply,smul_apply,
    o.mass,o.equation,sub_self]

end Floquet
end Tangential
