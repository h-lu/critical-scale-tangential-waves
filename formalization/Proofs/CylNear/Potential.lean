module
public import Proofs.CylNear.Leading
public import Proofs.TubeLimit.Upper
public import Proofs.ModeWeak.Compact

/-! Identifying the translated coefficients, including the physical upper background. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}

open Wall.Blowup
variable {q : ℕ → Section d B R} {α : ℝ} {z : ℕ → ℝ} {p : ℕ → Pt}


def frozen (g : Geometry) (c : Cells) (ρ y I α : ℝ) : Field := fun x =>
  2 * (twoThirds (g.slopePath ρ y) * c.upper (third (g.slopePath ρ y)*x.1) -
    g.Wpath c ρ y x.1 (g.Kpath c (ρ,y,I)*x.2+α) I)

namespace Limit
variable (H : Limit q s ρ y I α)
include H

lemma bg (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun j => (q j).localize (CylPath.bg d (q j).h (q j).ρ) (p j))
      atTop (𝓝 (twoThirds (g.slopePath ρ y)*c.upper (third (g.slopePath ρ y)*x.1))) := by
  let a := fun j => (q j).h*((p j).2+(q j).t)
  have ha : Tendsto a atTop (𝓝 y) := H.slow hp.snd_nhds
  have ht := hp.fst_nhds
  have hh := TubeLimit.expansion (fun j => (q j).z.pos) H.small d.upper.2.2 ha ht
  have hc : Continuous (fun x : Pt => g.B₀ c.upper x.1 x.2) := by
    obtain ⟨f,hf,hs,_⟩ := d.upper.2.2
    rw [← hf]
    exact (hs 0).1.continuous
  have he := hh.sub ((hc.tendsto _).comp (ha.prodMk_nhds ht))
  have hk : 0 < PhasePath.slope g (ρ,y) := d.geo.slope_pos H.slope y
  have hu := H.rho.prodMk_nhds ha
  have hb := ((PhasePath.amp_smooth d.geo hk).continuousAt.tendsto.comp hu).mul
    ((d.act.lines.isUpper.smooth.continuous.tendsto _).comp
      ((((PhasePath.scale_smooth d.geo hk).continuousAt.tendsto.comp hu).mul ht)))
  have hw := H.rho.mul ((d.outer.1.continuous.tendsto _).comp (H.small_h.sqrt.mul ht))
  have hi := hb.add (hw.mul he)
  simp only [Function.comp_apply,sub_self,mul_zero,add_zero] at hi
  exact hi

lemma metric (p : ℕ → Pt) :
    Tendsto (fun j => met d (q j).h (q j).ρ (p j)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [H.small.eventually (CylPath.close d (half_pos he))] with j hj
  rw [Real.dist_eq]
  exact (hj _ (q j).z.slope (p j)).1.trans_lt (half_lt_self he)

lemma potential : Follows
    (fun j => (q j).localize (pot d (q j).h (q j).ρ (q j).I (q j).δ))
    (frozen g c ρ y I α) := by
  intro x p hp
  exact ((H.bg hp).sub (H.value hp)).const_mul 2

lemma coefficient : Follows (fun j => (q j).localize
    (met d (q j).h (q j).ρ * pot d (q j).h (q j).ρ (q j).I (q j).δ))
    (frozen g c ρ y I α) := by
  intro x p hp
  simpa only [one_mul,Section.localize,Function.comp_apply,Pi.mul_apply] using (H.metric fun j => (q j).offset (p j)).mul (H.potential x p hp)

lemma smooth : ContDiff ℝ ∞ (frozen g c ρ y I α) := by
  have hs : ContDiff ℝ ∞ (site g c ρ y I α) := by unfold site polar; fun_prop
  have hh : ContDiff ℝ ∞ (d.coeff.W 0 ∘ site g c ρ y I α) :=
    contDiff_iff_contDiffAt.mpr fun p => (d.profile.reg 0 _ (H.site_mem p)).comp p hs.contDiffAt
  have he : frozen g c ρ y I α = fun x => 2 * (twoThirds (g.slopePath ρ y) *
      c.upper (third (g.slopePath ρ y)*x.1) - (d.coeff.W 0 ∘ site g c ρ y I α) x) := by
    funext x
    rw [frozen,Function.comp_apply,site,d.coeff.leading d.act d.geo d.range.2 H.slope _ _ _ H.act]
  rw [he]
  exact contDiff_const.mul ((contDiff_const.mul
    (d.act.lines.isUpper.smooth.comp (contDiff_const.mul contDiff_fst))).sub hh)

end Limit

end Tangential.CylNear
