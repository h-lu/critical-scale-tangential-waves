module
public import Proofs.Traces.Link
public import Proofs.Transfer.Identity

/-! Enlarge the period by zero continuation beyond the old half
period. Local agreement with translates supplies classical derivatives. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin PeriodLaw Wrap Set MeasureTheory Filter Topology

variable {L T : ℝ} {f g : Field}

def axial (p : Pt) := |p.2|
lemma axial_cont : Continuous axial := continuous_snd.abs
def tile (ht : 0 < T) (L : ℝ) (u : Field) := extend ht (clip axial (L/2) u)

lemma center_point (ht : 0 < T) (z : ℝ) : |toIocMod ht (-(T/2)) z| ≤ T/2 := by
  have h := toIocMod_mem_Ioc ht (-(T/2)) z
  exact abs_le.mpr ⟨h.1.le,by linarith [h.2]⟩

lemma tile_same (ht : 0 < T) (hp : Period f T) : tile ht T f = f := by
  ext p
  refine Eq.trans ?_ (congr_period ht hp p)
  exact ite_eq_left (center_point ht p.2)

lemma tile_D (h : Vanishes axial (L/2) f) (V : Line) :
    defect V (clip axial (L/2) f) = clip axial (L/2) (defect V f) := by
  ext p
  simp only [defect,A,lap,h.xx axial_cont,h.yy axial_cont,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
    Pi.smul_apply,Pi.mul_apply,clip]
  split <;> simp

lemma defect_period (hf : ContDiff ℝ 2 f) (hp : Period f T) (V : Line) :
    Period (defect V f) T := by
  have hl : shift (lap f) T = lap f := (lap_shift hf T).symm.trans (congrArg lap hp)
  change -(shift (lap f) T) + (2:ℝ) • (liftLine V*shift f T) - shift f T*shift f T = _
  rw [hl,show shift f T = f from hp]
  rfl

lemma congr_lap {p : Pt} (he : f =ᶠ[𝓝 p] g) : lap f p = lap g p := by
  have hx := he.comp_tendsto (show Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) from
    tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hy := he.comp_tendsto (show Tendsto (fun t => (p.1,t)) (𝓝 p.2) (𝓝 p) from
    tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact congrArg₂ (· + ·) hx.deriv.deriv_eq hy.deriv.deriv_eq

lemma tile_local (ht : 0 < T) (hl : 0 < L) (hL : L < T) (p : Pt) :
    ∃ n : ℤ, ∀ u : Field,
      tile ht L u =ᶠ[𝓝 p] shift (clip axial (L/2) u) (n • T) := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico ht p.2 (-(T/2))
  have hh : |p.2+(-k) • T| < T-L/2 := by
    rw [neg_smul,abs_lt]
    constructor <;> linarith [hk.1,hk.2]
  refine ⟨-k,fun u => ?_⟩
  have hs : supported (L/2) (clip axial (L/2) u) := fun _ hx => ite_eq_right hx.not_ge
  have hc : Continuous (fun q : Pt => |q.2+(-k) • T|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with q hq
  exact (near ht hs (by linarith) (-k) q hq).symm

lemma tile_smooth (ht : 0 < T) (hl : 0 < L) (hL : L ≤ T) (hp : Period f L)
    (h : Vanishes axial (L/2) f) : ContDiff ℝ 2 (tile ht L f) := by
  rcases hL.eq_or_lt with rfl|hL
  · rw [tile_same ht hp]; exact h.smooth
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨n,hn⟩ := tile_local ht hl hL p
  exact (smooth_shift (h.smooth_clip axial_cont) (n • T)).contDiffAt.congr_of_eventuallyEq (hn f)

lemma tile_defect (ht : 0 < T) (hl : 0 < L) (hL : L ≤ T) (hp : Period f L)
    (h : Vanishes axial (L/2) f) (V : Line) :
    defect V (tile ht L f) = tile ht L (defect V f) := by
  rcases hL.eq_or_lt with rfl|hL
  · rw [tile_same ht hp,tile_same ht (defect_period h.smooth hp V)]
  ext p
  obtain ⟨n,hn⟩ := tile_local ht hl hL p
  rw [(hn (defect V f)).eq_of_nhds,← tile_D h]
  simp only [defect,A,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.mul_apply,
    congr_lap (hn f),lap_shift (h.smooth_clip axial_cont),(hn f).eq_of_nhds]
  rfl

lemma tile_center (ht : 0 < T) (hl : 0 < L) (hL : L ≤ T) (hp : Period f L)
    (p : Pt) (hx : |p.2| ≤ T/2) : tile ht L f p = clip axial (L/2) f p := by
  rcases hL.eq_or_lt with rfl|hL
  · rw [tile_same ht hp]; exact (ite_eq_left hx).symm
  exact on_open ht (fun x h => ite_eq_right (show ¬axial x ≤ L/2 from h.not_ge))
    p (by linarith) (by positivity)

end Tangential.Certificate
