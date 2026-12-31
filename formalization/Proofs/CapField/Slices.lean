module
public import Proofs.CapField.Fields

/-! Compact normal support gives smooth Hilbert-valued physical sections and their first derivative. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

open PhasePath PhaseDecay PhaseInterior

def slice (u : Field) : Data := fun p s => u (p.1,s)

lemma sliced (hu : ContDiff ℝ ∞ u) (hr : ∀ x : Pt, R < |x.2| → u x = 0) :
    Family univ (slice u) := by
  apply Local.family (R:=R) isOpen_univ
  exact ⟨fun p _ s => (hu.comp (f:=fun x : Point × ℝ => (x.1.1,x.2)) (by fun_prop)).contDiffAt,
    fun p _ s hs => hr (p.1,s) hs⟩

lemma time_step (hu : ContDiff ℝ ∞ u) (p : Point) :
    step (1,0,0) (slice u) p = slice (dx u) p := by
  funext s
  have hd := ((hu.comp (f:=fun z : Point => (z.1,s)) (by fun_prop)).differentiable
    (by simp) p).hasFDerivAt
  exact (hd.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk
    (hasDerivAt_const p.1 p.2))).deriv.symm

lemma gone (hh : d.Valid h) (hs : 1/√h < |x.2|) (f : Field) :
    value d h f =ᶠ[𝓝 x] (0:Field) := by
  apply after
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]
  exact lt_trans (by norm_num) ((div_lt_iff₀ (sqrt_pos.mpr hh.1)).mp hs)

lemma speed_smooth (hh : d.Valid h) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (momentum (metric d h) u) :=
  (dx_smooth hu).div (metric_smooth hh) fun x => (metric_pos hh x).ne'

lemma value_family (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) :
    Family univ (slice (value d h f)) :=
  sliced (R:=1/√h) (reg hh hf) fun _ hx => (gone hh hx f).eq_of_nhds

lemma speed_family (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) :
    Family univ (slice (momentum (metric d h) (value d h f))) := by
  apply sliced (R:=1/√h) (speed_smooth hh (reg hh hf))
  intro x hx
  rw [momentum,Pi.div_apply,(TubeLap.dx_congr (gone hh hx f)).eq_of_nhds,dx_zero,
    Pi.zero_apply,zero_div]

lemma read_eq (d : Built g c A I₀) (h : ℝ) (f : Field) :
    CapProject.read d h f = fun t => CapSpace.data (slice (value d h f))
      (slice (momentum (metric d h) (value d h f))) (t,0,0) := rfl

lemma regular (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) :
    CapProject.Regular d h f := by
  have hu := value_family hh hf
  have hv := speed_family hh hf
  constructor
  · rw [read_eq]
    exact contDiff_iff_contDiffAt.mpr fun t =>
      (CapSpace.data_reg hu hv (mem_univ (t,0,0))).comp t (f:=fun z => (z,0,0)) (by fun_prop)
  intro t
  exact ⟨PhaseLine.square (p:=(t,0,0)) hu.param (mem_univ (t,0,0)),
    PhaseLine.square (p:=(t,0,0)) hv.param (mem_univ (t,0,0))⟩

lemma read_d (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) (t : ℝ) :
    HasDerivAt (CapProject.read d h f)
      (CapSpace.data (slice (dx (value d h f))) (slice (dx (momentum (metric d h)
        (value d h f)))) (t,0,0)) t := by
  have hu := value_family hh hf
  have hv := speed_family hh hf
  have hd := ((CapSpace.data_reg hu hv (mem_univ (t,0,0))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t ((0:ℝ),(0:Pt))))
  rw [CapSpace.data_d hu hv (mem_univ _)] at hd
  simp only [CapSpace.data,show (0 : ℝ × Pt) = (0,0) from rfl,time_step (reg hh hf),
    time_step (speed_smooth hh (reg hh hf))] at hd
  exact hd

end Tangential.CapField
