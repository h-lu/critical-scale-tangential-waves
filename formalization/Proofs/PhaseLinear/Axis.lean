module
public import Proofs.PhaseLinear.Law

/-! The leading states and frequency on the physical zero-action axis. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLinear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseScale PhaseLaw PhasePoly PhaseStep PhaseBuild
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v w z a B b f : Data}
  {k l : Point → ℝ} {D M W V R : ℝ → Data} {K : ℝ → Point → ℝ}

def center (y : ℝ) : Point := (1,y,0)
def level (g : Geometry) (c : Cells) (y : ℝ) := c.kStar * third (g.κ y)
def lower (g : Geometry) (c : Cells) (y : ℝ) := g.B₀ c.lower y

lemma zero_turn (u : Data) (y : ℝ) : theta u (center y) = 0 := theta_zero u 1 y

lemma slow_center (hu : Regular g c u) (hv : ∀ y, u (center y) = 0)
    (hp : center y ∈ band g c) : slowD u (center y) = 0 := by
  funext s
  have hd : HasDerivAt center slow y :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hc := (hu.family.param.base.diff hp s).hasFDerivAt.comp_hasDerivAt _ hd
  have he : (fun p => u p s) ∘ center = fun _ => 0 := funext fun z => congrFun (hv z) _
  rw [he] at hc
  exact hc.unique (hasDerivAt_const _ _)

open Built
variable (d : PhaseBuild.Built g c A I)

include d in
lemma inside (y : ℝ) : center y ∈ band g c :=
  zone_band d.act d.geo d.range.2 (show center y ∈ zone I from
    ⟨⟨zero_le_one,le_rfl⟩,PhaseDisk.act_zero.trans_le d.range.1.le⟩)

lemma speed (y : ℝ) : K₀ d (center y) = level g c y := by
  rw [K₀,← (d.coeff.rep 0).equal _ (inside d y),d.coeff.start]
  simp only [PhaseUpper.toSpeed,Geometry.Kpath,center,PhaseScalar.level,PhaseDisk.act_zero,
    zero_div,d.act.localLaw.value,d.geo.path_one,level,mul_comm]

include d in
lemma positive (y : ℝ) : 0 < level g c y :=
  mul_pos d.act.lines.kStar_pos (third_pos (d.geo.pos y))

include d in
lemma top (y : ℝ) : PhaseScale.upper g c (center y) = g.B₀ c.upper y := by
  funext s
  simp only [PhaseScale.upper,restore,stretchLine,length,scale,PhaseScalar.base,center,
    PhasePath.slope,d.geo.path_one,third_sq (d.geo.pos y),Geometry.B₀]

lemma value (y : ℝ) : U d (center y) = g.B₀ c.upper y - lower g c y := by
  funext s
  have he := PhaseReference.leading d (y,s)
  rw [Cells.w₀,Pi.sub_apply,mul_sub] at he
  exact he

lemma upper_one (y s : ℝ) : B₁ d (center y) s = Wall.Expansion.term d.coeff.T 1 (y,s) := by
  simp [B₁,states,PhaseUpper.state,scalar,PhaseUpper.lift,center]

lemma velocity (y : ℝ) : V₀ d (center y) = 0 := by
  rw [Built.velocity,Pi.mul_apply,zero_turn,mul_zero]

lemma slow (y : ℝ) : slowD (V₀ d) (center y) = 0 :=
  slow_center (v_reg d) (velocity d) (inside d y)

omit d in
lemma bend_center (y : ℝ) : PhaseUpper.bend g (center y) = g.curvature y := one_mul _

end Tangential.PhaseLinear
