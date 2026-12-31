module
public import Proofs.CapProject.Finish
public import Proofs.WaveSpatial.Representative

/-! Physical fields in the stretched variables, ordered as tangential time and normal distance. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

def raw (g : Geometry) (h : ℝ) (f : Field) : Field := f ∘ WaveSpatial.position g h
def cut (d : Built g c A I₀) (h : ℝ) : Field := fun x => d.χ (√h*x.2)
def value (d : Built g c A I₀) (h : ℝ) (f : Field) : Field := cut d h * raw g h f
def metric (d : Built g c A I₀) (h : ℝ) : Field :=
  fun x => d.approx.metric g h (1,h*x.1,x.2,0)
def state (d : Built g c A I₀) (h : ℝ) : Field :=
  fun x => d.approx.extendedB g c A h (1,h*x.1,x.2,0)
def momentum (M u : Field) := dx u / M
def normal (M u : Field) := M * dy u
def force (M B u : Field) :=
  M*( (2:ℝ) • (B*u) - u*u) - dy (normal M u) - dx (momentum M u)

def Bounded (g : Geometry) (A : ℝ → Field) (B h : ℝ) (f : Field) :=
  ∃ u, g.BoundedLayer A B h u ∧ f = deficit A h u

lemma eval (d : Built g c A I₀) (h : ℝ) (f : Field) (x : Pt) :
    value d h f x = d.approx.u₁ g h f x.1 x.2 := rfl

lemma X_eq (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) :
    d.approx.X g h f t =
      (fun s => value d h f (t,s),fun s => momentum (metric d h) (value d h f) (t,s)) := rfl

lemma metric_smooth (_hh : d.Valid h) : ContDiff ℝ ∞ (metric d h) :=
  (PhaseInterior.metric_smooth d h).comp (f:=fun x : Pt => (1,h*x.1,x.2,(0:Pt))) (by fun_prop)

lemma metric_min (hh : d.Valid h) (x : Pt) : 1/2 ≤ metric d h x :=
  hh.2.2.2 (1,h*x.1,x.2,0) (by norm_num)

lemma metric_pos (hh : d.Valid h) (x : Pt) : 0 < metric d h x :=
  lt_of_lt_of_le (by norm_num) (metric_min hh x)

lemma inside (hh : d.Valid h) (hs : |√h*s| ≤ 1) : |h*s| < g.r₀ := by
  have he : h*s = √h*(√h*s) := by rw [← mul_assoc,← sq,Real.sq_sqrt hh.1.le]
  rw [he,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (sqrt_nonneg _) hs).trans_lt
    (by linarith [hh.2.2.1,sqrt_nonneg h])

lemma before (d : Built g c A I₀) (hs : |√h*x.2| < 1/3) (f : Field) :
    value d h f =ᶠ[𝓝 x] raw g h f := by
  filter_upwards [(show ContinuousAt (fun x : Pt => |√h*x.2|) x by fun_prop).eventually
    (ge_mem_nhds hs)] with p hp
  rw [value,Pi.mul_apply,cut,d.inner.2.1 _ hp,one_mul]

lemma after (d : Built g c A I₀) (hs : 1/2 < |√h*x.2|) (f : Field) :
    value d h f =ᶠ[𝓝 x] (0:Field) := by
  filter_upwards [(show ContinuousAt (fun x : Pt => |√h*x.2|) x by fun_prop).eventually
    (le_mem_nhds hs)] with p hp
  rw [value,Pi.mul_apply,cut,PhaseSeries.vanishes d.inner hp,zero_mul,Pi.zero_apply]

lemma loc (hg : g.Admissible) (hx : |h*x.2| < g.r₀) :
    WaveSpatial.position g h x ∈ g.Ω := (TubeMeasure.facts hg hx.le).1

lemma Bounded.smooth (hb : Bounded g A B h f) (hg : g.Admissible) (ha : g.Solution h (A h)) :
    ContDiffOn ℝ ∞ f g.closed := by
  obtain ⟨u,hu,rfl⟩ := hb
  rw [deficit_eq]
  exact ((ha.smooth hg).sub (hu.1.smooth hg)).const_smul (h⁻¹)

lemma Bounded.pde (hb : Bounded g A B h f) (hg : g.Admissible) (ha : g.Solution h (A h)) :
    g.DeficitSolution A h f := by
  obtain ⟨u,hu,rfl⟩ := hb
  exact deficit_solution hg ha hu.1

lemma Bounded.size (hb : Bounded g A B h f) : g.Size f B := by
  obtain ⟨u,hu,rfl⟩ := hb
  exact hu.2

lemma raw_smooth (hg : g.Admissible) (hf : ContDiffOn ℝ ∞ f g.closed) (hx : |h*x.2| < g.r₀) :
    ContDiffAt ℝ ∞ (raw g h f) x :=
  (hf.contDiffAt (mem_of_superset (hg.isOpen.mem_nhds (loc hg hx)) subset_closure)).comp x
    (hg.frame.tube_smooth.comp (f:=fun z : Pt => (h*z.1,h*z.2)) (by fun_prop)).contDiffAt

lemma reg (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) :
    ContDiff ℝ ∞ (value d h f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases le_or_gt |√h*x.2| (1/2) with hs|hs
  · exact (d.inner.1.contDiffAt.comp x (f:=fun z : Pt => √h*z.2) (by fun_prop)).mul
      (raw_smooth d.geo hf (inside hh (hs.trans (by norm_num))))
  exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (after d hs f)

end Tangential.CapField
