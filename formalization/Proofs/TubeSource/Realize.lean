module
public import Proofs.TubeSource.Poisson

/-! A smooth Neumann representative and the exact physical equation for any reflected mode. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

variable {x y z t : graph g.Ω} {i j : Jet} {s : Double}

lemma solves (S : Wall.System g h u) (b : TubeWeak.State g h R (pot g h u a) η w)
    (hw : g.reflectedMode h u R η a w) (hx : Rep x w.1) :
    ∃ f : Field, Rep x (jet f) ∧ ContDiffOn ℝ ∞ f g.closed ∧ Neumann g.Ω f ∧
      EqOn (TubeLap.op h (pot g h u a) f)
        (driver g h R (pot g h u a) η w.1.1) g.Ω := by
  let V := pot g h u a
  let A := driver g h R V η w.1.1
  have hv : ContDiffOn ℝ ∞ V g.closed := pot_smooth S _
  have ha : ContDiffOn ℝ ∞ A g.closed := smooth b hv
  have hi := force_l2 S a hx ha
  let F := hi.toLp _
  have hf : ⇑F =ᵐ[μ g.Ω] force h V A w.1.1 := hi.coeFn_toLp
  have he : Poisson x F := extend_test S.dom fun z f hz hs =>
    tested S hx hz ha (reduce S b hw hx hz hs) hf
  let c := (h^2)⁻¹
  have hb : ⇑F =ᵐ[μ g.Ω] c • A + ((-c) • V) * ⇑(J g.Ω x) := by
    filter_upwards [hf,hx.val] with p hp he
    simp only [hp,he,force,c,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  obtain ⟨f,hr,hs,hn,hp⟩ := S.dom.linear he (ha.const_smul c) (hv.const_smul (-c)) hb
  refine ⟨f,hr,hs,hn,fun p hm => ?_⟩
  have hh := hp p hm
  change -(h^2)*lap f p + V p * f p = A p
  simp only [smul_eq_mul,c] at hh
  field_simp [S.positive.ne'] at hh
  linarith only [hh]

structure ClassicalMode (g : Geometry) (h : ℝ) (R V : Field) (η : ℝ)
    (w : Double) (f : Field) : Prop extends TubeWeak.State g h R V η w where
  smooth : ContDiffOn ℝ ∞ f g.closed
  neumann : Neumann g.Ω f
  val : f =ᵐ[μ g.Ω] w.1.1
  eq : EqOn (TubeLap.op h V f) (driver g h R V η w.1.1) g.Ω

theorem realize (hg : g.Admissible) (hu : g.Solution h u) (hr : g.UnitSection h R)
    (hw : g.reflectedMode h u R η a w) : ∃ f, ClassicalMode g h R (pot g h u a) η w f := by
  obtain ⟨S⟩ := system_of_smooth hg hu.1 (hu.potential_smooth hg)
  have b := state hg hu hr hw
  obtain ⟨x,hx⟩ := encode b.domain.1
  obtain ⟨f,hf,hs,hn,he⟩ := solves S b hw hx
  exact ⟨f,b,hs,hn,hf.val.symm.trans hx.val,he⟩

end Tangential.TubeSource
