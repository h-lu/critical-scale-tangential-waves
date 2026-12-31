module
public import Proofs.LevelPower.Strong

/-! The scalar recurrence tested against periodic coefficients of the section. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

open TubeMoment
variable {q p : Line} {V r : Field} (b : Setup g h R)

def op (g : Geometry) (h : ℝ) (V R : Field) (q : Line) :=
  g.sectionPair h R (TubeLap.D g h V (liftLine q * R))

include b

lemma periodic (hr : TubeLap.Profile g h r) :
    Scalar g.ell (g.sectionPair h R r) := by
  have he : g.sectionPair h R r = g.projected h R (ReflectLift.extend g h r) :=
    (funext fun y => TubeWeak.coeff_swap g h y r R).trans (TubeWeak.rep_pair b hr)
  rw [he]
  exact projected b ((hr.physical b).1.contDiffOn)

lemma smooth_rhs (hf : ContDiffOn ℝ ∞ f g.Ω) :
    Scalar g.ell (g.projected h (LevelPure.weight g h R) f) :=
  ⟨TubeSource.projected_smooth b (LevelPure.profile b) hf,
    TubeWeak.periodic b (LevelPure.profile b) f⟩

lemma smooth_op (hq : Scalar g.ell q) (hv : ContDiffOn ℝ ∞ V g.Ω) :
    Scalar g.ell (op g h V R q) :=
  periodic b ((hq.test (TubeLap.base b)).action b hv)

lemma integral (hp : Scalar g.ell p) (hq : Scalar g.ell q) (hv : ContDiffOn ℝ ∞ V g.Ω) :
    TubeWeak.eval g h V (lift g h R p) (lift g h R q) =
      h * ∫ y in TubeWeak.H g, p y * op g h V R q y := by
  have hs := hp.test (TubeLap.base b)
  have ht := hq.test (TubeLap.base b)
  have hi : L g.Ω (lift g h R p) := testL ⟨_,hs.physical b⟩
  erw [TubeWeak.test_eval b hi ht hv]
  apply congrArg (h * ·)
  apply integral_congr_ae
  filter_upwards with y
  rw [op,← TubeWeak.factor_out]
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem normal_open.measurableSet] with s hh
  rw [Reflection.inner,Reflection.inner,lift,hs.pull b (p:=(y,s)) hh]

lemma weak (hx : Rep x (jet (lift g h R q))) (hy : Rep y (jet f))
    (hq : Scalar g.ell q) (he : Stationary b S k d x y) (hp : Scalar g.ell p) :
    (∫ z in TubeWeak.H g, p z * op g h (TubeWeak.pot g h u (-k)) R q z) =
      d * ∫ z in TubeWeak.H g, p z * g.projected h (LevelPure.weight g h R) f z := by
  obtain ⟨w,hw⟩ := encode (f:=jet (lift g h R p)) (LevelPure.pure b hp).1
  have hh := he.2 w ((LevelPure.iff_mem b hw).mpr (LevelPure.pure b hp))
  erw [S.symm x w,real_inner_comm (J g.Ω w) (J g.Ω x),
    TubeWeak.green S hw hx ((hq.test (TubeLap.base b)).physical b),
    integral b (V:=TubeWeak.pot g h u (-k)) hp hq ((S.smooth.mono subset_closure).sub contDiffOn_const),
    inner_eq hy.val hw.val] at hh
  change _ = d * ∫ z in g.Ω, f z * lift g h R p z at hh
  rw [LevelPure.pairing b (f:=f) hp hy.form.2.1,mul_left_comm d] at hh
  exact mul_left_cancel₀ b.pos.ne' hh

end Tangential.LevelPower
