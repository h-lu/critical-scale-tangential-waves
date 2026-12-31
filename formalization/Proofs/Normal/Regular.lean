module
public import Proofs.Normal.Identify

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {O : Set Pt} {u : V} {a : SupField} {f g k : M} {G : Field → Field}

/-- A region on which the cutoff is constant. The two divergence
loads vanish there and the ordinary load has a smooth local law. -/
structure Core (O : Set Pt) (G : Field → Field) (u : V) (f g k : M) : Prop where
  smooth : SmoothLoad O G
  ordinary : ⇑f =ᵐ[μ (side O)] G (read u)
  first : ⇑g =ᵐ[μ (side O)] (0 : Field)
  second : ⇑k =ᵐ[μ (side O)] (0 : Field)

lemma Problem.regular (h : Problem a u f g k) (hO : IsOpen O) (ha : ContDiff ℝ ∞ (move a))
    (hc : ContDiffOn ℝ ∞ (a : Field) (rim O)) (hu : Rich u)
    (hf : R f) (hg : R g) (hk : R k) (hs : Core O G u f g k) :
    ∃ Q : SupField, FirstOrder O hO a (read u) Q G ∧
      (∀ s : ℝ, Q (s,0) = 0) ∧ ⇑(y u) =ᵐ[μ (side O)] vertical a (read u) Q := by
  have ht := (hu.tangent ha).sub hg
  have hq : R (normal a u k) := (hu.vert.sub ((hu.tangent ha).mult ha)).sub hk
  have hr : R (source a u f g) := (hu.mass.sub hf).sub ht.more
  have hz := h.flux ht
  let Q := face (normal a u k) (source a u f g)
  have hQ : Horizontal O 0 Q := horiz_of_move (hq.face_move hr)
  have he : ⇑(normal a u k) =ᵐ[μ D] (Q : Field) := hz.face_ae hq hr
  have hy := hu.y_ae hO hs.second he
  have hU := hu.start O
  refine ⟨Q,⟨hc,hs.smooth,hU,hQ,?_,?_⟩,hz.trace hq hr Q.continuous he,hy⟩
  · have hw : W opened (0,1) (j u) (y u) := ((weak_iff opened).mp (represents u).form.1).2
    exact ((weak_side hO hw).congr_ae (on_side O (hu 1).read)).congr_ae_deriv hy
  have ht' := horizontal_ae hO ht (hu.along_ae hO hs.first hs.second he)
    (hU.along hQ hO hc)
  refine ((weak_side hO hz.weak).congr_ae (on_side O he)).congr_ae_deriv ?_
  have h₁ : ⇑(j u) =ᵐ[μ (side O)] (read u : Field) := on_side O (hu 1).read
  have h₂ : ⇑(j u - f) =ᵐ[μ (side O)] (read u : Field) - G (read u) :=
    EventuallyEq.trans (on_side O (Lp.coeFn_sub (j u) f)) (h₁.sub hs.ordinary)
  exact EventuallyEq.trans (on_side O (Lp.coeFn_sub _ _)) (h₂.sub ht')

lemma FirstOrder.wall {hO : IsOpen O} {a F Q : Field} (h : FirstOrder O hO a F Q G)
    {s : ℝ} (hs : (s,0) ∈ rim O) (hz : Q (s,0) = 0) :
    fderivWithin ℝ F (rim O) (s,0) (-a (s,0),1+(a (s,0))^2) = 0 := by
  rw [(h.derivative hs).fderivWithin (unique_rim hO _ hs),pairD_apply]
  simp only [vertical,Pi.mul_apply,Pi.inv_apply,Pi.add_apply,Pi.one_apply,hz,zero_add]
  have hd : 1 + a (s,0) * a (s,0) ≠ 0 := by nlinarith [sq_nonneg (a (s,0))]
  field_simp
  ring

end Tangential.Wall.Flat
