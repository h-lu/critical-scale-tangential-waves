module
public import Proofs.PhaseAction.Finish
public import Proofs.TubeLap.Formula

/-! The zero-action section, supported inside the physical tube. -/
@[expose] public noncomputable section
namespace Tangential.PhaseReference
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseBound PhaseWindow PhaseMetric TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t y s r : ℝ} {x z : Pt} {u v : Field} {f : Profile} {n : ℕ}

def point (x : Pt) : WPoint := (1,x.1,x.2,0)
def sectionAt (f : Profile) : Field := f ∘ point

lemma zero_near (hu : x ∉ tsupport u) : u =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hu] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

lemma neumann (ho : IsOpen g.Ω) (hu : testOn g.Ω u) : Neumann g.Ω u := by
  intro x hx _ _
  rw [ho.frontier_eq] at hx
  have he := zero_near (mt (@hu.2.2 x) hx.2)
  rw [(he.filter_mono nhdsWithin_le_nhds).fderivWithin_eq he.eq_of_nhds,
    fderivWithin_const_apply,zero_apply]

variable (d : Built g c A I)

include d in
lemma center (x : Pt) : point x ∈ wRange I :=
  ⟨⟨zero_le_one,le_rfl⟩,by simpa [point,action,dot2] using d.range.1.le⟩

lemma tab (ht : 0 < t) : ReflectLift.Tab t g (d.sheet t) := by
  constructor
  · intro s y
    simp only [Built.sheet,d.periodW]
  intro x hx
  have hs : (1:ℝ)/2 ≤ |√t*x.2| := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    by_contra! he
    apply hx
    exact abs_le.mp ((le_div_iff₀ (sqrt_pos.mpr ht)).mpr (by linarith))
  rw [Built.sheet,PhaseSeries.vanishes d.inner hs,zero_mul]

lemma sheet_smooth (ht : 0 < t) : ContDiff ℝ ∞ (d.sheet t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hw := d.smoothW ht (center d x)
  exact (d.inner.1.contDiffAt.comp x (f:=fun z : Pt => √t*z.2) (by fun_prop)).mul
    (hw.comp x (f:=fun z => (t,point z)) (by unfold point; fun_prop))

lemma reference_test (ht : d.Valid t) : testOn g.Ω (d.approx.ref t) :=
  ReflectLift.test ⟨d.geo,ht.1⟩ (tab d ht.1) ht.2.2.1 (sheet_smooth d ht.1)

lemma read (ht : 0 < t) (hx : x ∈ cover g t) :
    d.approx.ref t (chart g t x) = d.sheet t x :=
  ReflectLift.on_tube ⟨d.geo,ht⟩ (tab d ht) hx

lemma on_tube (ht : 0 < t) (hr : |r| < g.r₀) (y : ℝ) :
    d.approx.ref t (g.tube y r) = d.sheet t (y,r/t) := by
  have he := read d ht (x:=(y,r/t)) (by
    change |t * (r/t)| < g.r₀
    rwa [mul_div_cancel₀ _ ht.ne'])
  simpa only [chart,mul_div_cancel₀ _ ht.ne'] using he

lemma off_tube (ht : d.Valid t) (hx : x ∉ TubeMeasure.zone g) :
    x ∉ tsupport (d.approx.ref t) :=
  mt (@ReflectLift.support _ _ _ ⟨d.geo,ht.1⟩ (tab d ht.1) ht.2.2.1 x) hx

lemma lift (ht : d.Valid t) :
    g.CutLift (d.approx.ref t) (fun x =>
      d.approx.χh t (x.2/t) * d.approx.W t (1,x.1,x.2/t,0)) :=
  ⟨fun _ _ hr => on_tube d ht.1 hr _,fun _ _ hx =>
    image_eq_zero_of_notMem_tsupport (off_tube d ht (not_lt.mpr hx))⟩

end Tangential.PhaseReference
