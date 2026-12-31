module
public import Proofs.WindowTest.Limit

/-! A nonzero bounded Jacobi field with rapid normal decay on every non-upper cell. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}


structure Null (V f : Field) : Prop where
  reg : ContDiff ℝ ∞ f
  value : NormalDecay f
  first : NormalDecay (dx f)
  second : NormalDecay (dy f)
  eq : ∀ p, linear V f p = 0
  ne : f ≠ 0

lemma cosine (hc : c.Lines) : Null (c.U (liftLine c.w₀)) (Frozen.X c) := by
  let q := fun z => cos (c.kStar*z)
  have hq : NormalBound (fun p => q p.2) :=
    NormalBound.bounded (by unfold q; fun_prop) (fun _ => abs_cos_le_one _)
  have hd : deriv q = fun z => -sin (c.kStar*z)*c.kStar := by
    ext z
    simpa [q] using (((hasDerivAt_id' z).const_mul c.kStar).cos).deriv
  have hdq : NormalBound (fun p => deriv q p.2) := by
    rw [hd]
    apply NormalBound.bounded (B:=|c.kStar|) (by fun_prop)
    intro p
    rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have hs := (SectionJets.lines_decay hc).2
  have hX : Frozen.X c = tensor c.φ q := rfl
  refine ⟨(hc.phi_smooth.comp contDiff_fst).mul (by unfold q; fun_prop :
    ContDiff ℝ ∞ (fun p : Pt => q p.2)),hs.decay.mul hq,?_,?_,
    (Frozen.cos_field hc).2.2,?_⟩
  · rw [hX,dx_tensor]
    exact hs.x.decay.mul hq
  · rw [hX,dy_tensor]
    exact hs.decay.mul hdq
  intro he
  exact (hc.phi_pos 0).ne' (by simpa [Frozen.X] using congrFun he (0,0))

lemma jacobi (hc : c.Lines) (hu : Matched V) (hne : V ≠ liftLine c.upper) :
    ∃ f, Null V f := by
  let W := c.U V
  have hv : V = c.U W := by simp [W,Cells.U]
  have hw : PositiveCell c.upper W :=
    ((hc.matched_iff W).mp (hv ▸ hu)).resolve_left fun he => hne (by rw [hv,he,Cells.U,sub_zero])
  rw [hv]
  by_cases ht : Varies W
  · have hr : Deformation.SmoothRapid W := hw.higher hc.isUpper
    refine ⟨dy W,hr.y.smooth,hr.y.decay,hr.y.x.decay,hr.y.y.decay,fun p => ?_,
      ht.dy_ne (hr.smooth.differentiable (by simp))⟩
    rw [linear,hw.lap_dy_eq hc.isUpper,Cells.U,Pi.sub_apply,liftLine,neg_add_cancel]
  have he : W = liftLine (fun s => W (s,0)) := by
    ext p
    exact by_contra fun hn => ht ⟨p.1,p.2,0,hn⟩
  rw [he] at hw ⊢
  rw [(hc.2.2.2.2.2.2.2.2.1 _).mp hw]
  exact ⟨_,cosine hc⟩

end Tangential.WindowTest
