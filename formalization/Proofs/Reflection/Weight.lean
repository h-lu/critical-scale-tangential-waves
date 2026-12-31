module
public import Proofs.TubeMeasure.Square

/-! The reciprocal tube weight acts boundedly on normal fibers and on a period. -/
@[expose] public noncomputable section
namespace Tangential.Reflection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Deformation Wall

variable {g : Geometry} {h y : ℝ} {u v R : Field}

abbrev ν (g : Geometry) (h : ℝ) := volume.restrict (normalSet g h)
abbrev Fiber (g : Geometry) (h y : ℝ) (u : Field) :=
  MemLp (fun s => u (y,s)) 2 (ν g h)

def inner (g : Geometry) (h : ℝ) (u v : Field) (p : Pt) :=
  u p * v p / factor g h p

def normSq (g : Geometry) (h : ℝ) (u : Field) := ∫ p in panel g h, inner g h u u p

lemma fiber_cont (b : Tube g h) (hu : Continuous u) (y : ℝ) : Fiber g h y u := by
  have hc : Continuous (fun s => u (y,s)) := hu.comp (continuous_const.prodMk continuous_id)
  have hs : normalSet g h ⊆ Icc (-(g.r₀/h)) (g.r₀/h) := by
    intro s hs
    apply abs_le.mp
    rw [le_div_iff₀ b.pos,mul_comm,← abs_of_pos b.pos,← abs_mul]
    exact le_of_lt hs
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set hs)

lemma inv_bound (hg : g.Admissible) :
    ∃ D > 0, ∀ p ∈ cover g h, ‖(factor g h p)⁻¹‖ ≤ D := by
  obtain ⟨d,hd,hb⟩ := factor_lower hg
  refine ⟨d⁻¹,by positivity,fun p hp => ?_⟩
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (factor_pos hg hp))]
  exact inv_anti₀ hd (hb _ _ hp)

lemma fiber_int (hg : g.Admissible) (hu : Fiber g h y u) (hv : Fiber g h y v) :
    Integrable (fun s => inner g h u v (y,s)) (ν g h) := by
  obtain ⟨D,_,hb⟩ := inv_bound (h:=h) hg
  have hm : Measurable (fun s => (factor g h (y,s))⁻¹) :=
    ((factor_smooth hg h).continuous.measurable.comp
      (measurable_const.prodMk measurable_id)).inv
  simp only [inner,div_eq_mul_inv]
  apply (hu.integrable_mul hv).mul_bdd (c:=D) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem normal_open.measurableSet] with s hs using hb (y,s) hs

lemma panel_int (hg : g.Admissible) (hu : L (panel g h) u) (hv : L (panel g h) v) :
    Integrable (inner g h u v) (μ (panel g h)) := by
  obtain ⟨D,_,hb⟩ := inv_bound (h:=h) hg
  unfold inner
  simp only [div_eq_mul_inv]
  apply (hu.integrable_mul hv).mul_bdd (c:=D)
    (factor_smooth hg h).continuous.measurable.inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem panel_measurable] with p hp using hb p (panel_subset hp)

lemma fiber_eq (g : Geometry) (h y : ℝ) (u v : Field) :
    g.sectionPair h u v y = ∫ s, inner g h u v (y,s) ∂ν g h := rfl

end Tangential.Reflection
