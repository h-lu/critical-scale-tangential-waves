module
public import Proofs.WaveShift.Iteration

/-! An explicit flux representative, with its phase dependence. Uses the weak identities of Proofs.Normal.Regular. -/
@[expose] public noncomputable section
namespace Tangential.WaveShift
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable {E G L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y B : ℝ → ℝ → E} {Z : ℝ → ℝ → G} {m : ℕ}
    {w r : ℝ → V} {q b l : ℝ → M} {U : ℝ → SupField}

open WaveLocal WaveOps WaveResidual
variable {g : Geometry} {F₀ u₀ : ℝ → Field} {s₁ s₂ : Field}

def flux (a : SupField) (w : V) (f g k : M) :=
  face (Flat.normal a w k) (Flat.source a w f g)

lemma flux_uniform (ha : ContDiff ℝ ∞ (Flat.move a))
    (hw : ∀ i, Form i w) (hq : ∀ i, Mass i q) (hb : ∀ i, Mass i b) (hl : ∀ i, Mass i l) :
    ∀ n, Uniform n (fun t => flux a (w t) (q t) (b t) (l t)) := by
  have hp : ∀ i, Mass i (fun t => Flat.tangent a (w t) - b t) :=
    fun i => ((hw i).tangent ha).sub (hb i)
  exact face_uniform (fun i =>
    ((hw i).vert.sub (((hw i).tangent ha).mult ha)).sub (hl i)) (fun i =>
    ((hw i).mass.sub (hq i)).sub (Mass.more hp i))

lemma first_order {w : V} {q b l : M} {R₀ : Field → Field}
    (h : Problem a w q b l) (hO : IsOpen O) (ha : ContDiff ℝ ∞ (Flat.move a))
    (hc : ContDiffOn ℝ ∞ (a : Field) (rim O)) (hu : Rich w)
    (hf : R q) (hg : R b) (hk : R l) (hs : Flat.Core O R₀ w q b l) :
    FirstOrder O hO a (Flat.read w) (flux a w q b l) R₀ := by
  have ht := (hu.tangent ha).sub hg
  have hq : R (Flat.normal a w l) := (hu.vert.sub ((hu.tangent ha).mult ha)).sub hk
  have hr : R (Flat.source a w q b) := (hu.mass.sub hf).sub ht.more
  have hz := h.flux ht
  let Q := flux a w q b l
  have hQ : Horizontal O 0 Q := horiz_of_move (hq.face_move hr)
  have he : ⇑(Flat.normal a w l) =ᵐ[μ Flat.D] (Q : Field) := hz.face_ae hq hr
  have hy := hu.y_ae hO hs.second he
  have hU := hu.start O
  refine ⟨hc,hs.smooth,hU,hQ,?_,?_⟩
  · have hw : W opened (0,1) (j w) (y w) := ((weak_iff opened).mp (Wall.represents w).form.1).2
    exact ((weak_side hO hw).congr_ae (on_side O (hu 1).read)).congr_ae_deriv hy
  have ht' := horizontal_ae hO ht (hu.along_ae hO hs.first hs.second he)
    (hU.along hQ hO hc)
  refine ((weak_side hO hz.weak).congr_ae (on_side O he)).congr_ae_deriv ?_
  have h₁ : ⇑(j w) =ᵐ[μ (side O)] (Flat.read w : Field) := on_side O (hu 1).read
  have h₂ : ⇑(j w - q) =ᵐ[μ (side O)] (Flat.read w : Field) - R₀ (Flat.read w) :=
    EventuallyEq.trans (on_side O (Lp.coeFn_sub (j w) q)) (h₁.sub hs.ordinary)
  exact EventuallyEq.trans (on_side O (Lp.coeFn_sub _ _)) (h₂.sub ht')

end Tangential.WaveShift
