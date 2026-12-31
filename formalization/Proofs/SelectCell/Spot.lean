module
public import Proofs.SelectCell.First

/-! Pointwise limits in the stretched tube, with the exact order of normal and tangential derivatives. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

structure Zoom (d : Built g c A I₀) (B : ℝ) (L : Steps) (U : Solutions) (Y : Steps)
    (y : ℝ) (W : Field) : Prop where
  loc : g.Localization c A
  pos : 0 < B
  seq : g.SequenceBound A B L U
  center : Tendsto Y atTop (𝓝 y)
  profile : LocalSmooth (TubeLimit.seen g A L Y U) W

def atSpot (L Y : Steps) (t s : ℝ) (n : ℕ) := spot (L n) (Y n) t s
def sample (A : ℝ → Field) (L : Steps) (U : Solutions) (Y : Steps)
    (F : ℝ → Field → Field) (t s : ℝ) (n : ℕ) :=
  F (L n) (data A L U n) (atSpot L Y t s n)

namespace Zoom
variable (w : Zoom d B L U Y y W)
include w

lemma matched : Matched (c.U W) :=
  TubeLimit.matched d.geo d.upper w.pos w.seq w.center w.profile

lemma zero : Tendsto L atTop (𝓝 0) := w.seq.1.mono_right nhdsWithin_le_nhds

lemma arc (t s : ℝ) :
    Tendsto (fun n => slow (L n) (atSpot L Y t s n)) atTop (𝓝 (y,s)) := by
  have ht : Tendsto (fun n => Y n + L n*t) atTop (𝓝 y) := by
    simpa using w.center.add (w.zero.mul_const t)
  refine (ht.prodMk_nhds tendsto_const_nhds).congr' ?_
  filter_upwards [w.seq.1.eventually d.valid] with n hn
  simp only [slow,spot,atSpot,mul_add,mul_div_cancel₀ _ hn.1.ne']

lemma shrink : Tendsto (fun n => √(L n)) atTop (𝓝 0) := by
  simpa using w.zero.sqrt

lemma on (t s : ℝ) :
    ∀ᶠ n in atTop, value d (L n) (data A L U n) =ᶠ[𝓝 (atSpot L Y t s n)]
      raw g (L n) (data A L U n) := by
  have he : Tendsto (fun n => |√(L n)*s|) atTop (𝓝 0) := by
    simpa using (w.shrink.mul_const s).abs
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))] with n hn
  exact before d (x:=atSpot L Y t s n) hn _

lemma coordinates (t s : ℝ) :
    Tendsto (fun n => cellPoint g (Y n) t s) atTop (𝓝 (cellPoint g y t s)) := by
  have ht := (d.geo.third_cont.tendsto y).comp w.center
  exact (ht.mul_const s).prodMk_nhds (ht.mul_const t)

lemma height (t s : ℝ) :
    Tendsto (sample A L U Y (value d) t s) atTop
      (𝓝 (scale g y ^ 2 * W (cellPoint g y t s))) := by
  have ht := (d.geo.third_cont.tendsto y).comp w.center
  have hv := SmoothLimit.follows w.profile _ _ (w.coordinates t s)
  refine ((ht.pow 2).mul hv).congr' ?_
  filter_upwards [w.on t s,w.seq.1.eventually d.valid] with n he hn
  exact ((he.eq_of_nhds).trans (spot_eq d.geo hn.1 A (U n) (Y n) t s)).symm

lemma speed (t s : ℝ) :
    Tendsto (sample A L U Y (fun h f => dx (value d h f)) t s) atTop
      (𝓝 (scale g y ^ 3 * dy W (cellPoint g y t s))) ∧
    Tendsto (sample A L U Y (fun h f => dy (value d h f)) t s) atTop
      (𝓝 (scale g y ^ 3 * dx W (cellPoint g y t s))) := by
  have ht := ((d.geo.third_cont.tendsto y).comp w.center).pow 3
  obtain ⟨hx,hy⟩ := first_both w.profile (w.coordinates t s)
  refine ⟨(ht.mul hy).congr' ?_,(ht.mul hx).congr' ?_⟩
  · filter_upwards [w.on t s,w.seq.1.eventually d.valid] with n he hn
    exact ((TubeLap.dx_congr he).eq_of_nhds.trans (spot_d d.geo hn.1 A (U n) (Y n) t s).1).symm
  filter_upwards [w.on t s,w.seq.1.eventually d.valid] with n he hn
  exact ((TubeLap.dy_congr he).eq_of_nhds.trans (spot_d d.geo hn.1 A (U n) (Y n) t s).2).symm

end Zoom

end Tangential.SelectCell
