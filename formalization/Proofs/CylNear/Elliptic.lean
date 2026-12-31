module
public import Proofs.CylNear.Potential
public import Proofs.Blowup.Poisson

/-! Eliminating the vanishing corrector on compact subsets of the translated plane. -/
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


namespace Section
variable (w : Section d B R)
def sol := w.localize w.f
def reduced := w.localize (w.f - w.w)
def coef := w.localize (met d w.h w.ρ * pot d w.h w.ρ w.I w.δ)
def defect : Field := fun x => w.localize w.u x + 2*c.upper x.1*w.localize w.w x

lemma reg : ContDiff ℝ 2 w.reduced :=
  ((w.smooth.reg.sub w.corr.reg).of_le (by simp)).comp (f:=w.offset)
    (by unfold offset; fun_prop)

lemma eq (x : Pt) (hx : |x.1| ≤ w.radius) :
    lap w.reduced x = w.coef x*w.sol x - w.defect x := by
  have he : w.reduced = push (w.f-w.w) (0,w.t) := by
    funext p
    simp only [push,reduced,localize,Function.comp_apply,
      offset,add_zero,Prod.add_def]
  rw [he,lap,push_x,push_y,push_x,push_y]
  have hq := w.corr.eq (w.offset x) hx
  simp only [lap,Pi.add_apply] at hq
  simp only [Pi.add_apply,push,Prod.add_def,add_zero,coef,sol,defect,localize,Function.comp_apply,
    Pi.mul_apply,offset] at *
  linarith only [hq]

end Section

namespace Limit
variable (H : Limit q s ρ y I α)
include H

lemma corrector (p : ℕ → Pt) :
    Tendsto (fun j => (q j).localize (q j).w (p j)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact (q j).corr.sup _) H.error

lemma defect : Follows (fun j => (q j).defect) 0 := by
  intro x p hp
  have hu : Tendsto (fun j => (q j).localize (q j).u (p j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact (q j).force _) H.error
  have hv := ((d.act.lines.isUpper.smooth.continuous.tendsto _).comp hp.fst_nhds).const_mul 2
  simpa only [Pi.zero_apply,mul_zero,add_zero,Section.defect,Function.comp_apply] using
    hu.add (hv.mul (H.corrector p))

lemma bounded : Limited (fun j => (q j).reduced) := by
  intro K _
  refine ⟨3,by norm_num,?_⟩
  filter_upwards [H.error.eventually (gt_mem_nhds one_pos)] with j hj p _
  exact (abs_sub _ _).trans ((add_le_add ((q j).sup _) ((q j).corr.sup _)).trans
    (by linarith only [show (q j).loss < 1 from hj]))

lemma rhs : Limited (fun j => lap (q j).reduced) := by
  intro K hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨C,hC,hc⟩ := ModeWeak.limited H.coefficient K hK
  obtain ⟨D,hD,hd⟩ := ModeWeak.limited H.defect K hK
  refine ⟨C*2+D,by positivity,?_⟩
  filter_upwards [hc,hd,H.radius.eventually (eventually_ge_atTop B)] with j hj hk hr p hp
  rw [(q j).eq p (le_trans (by simpa using hB p hp) hr)]
  refine (abs_sub _ _).trans (add_le_add ?_ (hk _ hp))
  rw [abs_mul]
  exact mul_le_mul (hj _ hp) ((q j).sup _) (abs_nonneg _) hC.le

lemma recover (ht : Follows (fun j => (q j).reduced) f) :
    Follows (fun j => (q j).sol) f := by
  intro x p hp
  simpa only [Section.reduced,Section.sol,Section.localize,Function.comp_apply,Pi.sub_apply,
    sub_add_cancel,add_zero] using (ht x p hp).add (H.corrector p)

lemma limit_eq (ht : Follows (fun j => (q j).sol) f) (x : Pt) :
    Tendsto (fun j => lap (q j).reduced x) atTop (𝓝 (frozen g c ρ y I α x*f x)) := by
  have h₁ := ((H.coefficient.point x).mul (ht.point x)).sub (H.defect.point x)
  rw [Pi.zero_apply,sub_zero] at h₁
  exact h₁.congr' ((H.radius.eventually (eventually_ge_atTop |x.1|)).mono fun j hj =>
    ((q j).eq x hj).symm)

theorem compact :
    ∃ (σ : ℕ → ℕ) (f : Field), StrictMono σ ∧ Follows (fun j => (q (σ j)).sol) f ∧
      (BoundedField f ∧ ContDiff ℝ 2 f ∧ ∀ x, -lap f x + frozen g c ρ y I α x*f x = 0) ∧
      1 ≤ f (s,0) := by
  obtain ⟨σ,f,hσ,hc,hf⟩ := Wall.Blowup.extract (fun j => (q j).reg) H.bounded H.rhs
  have hv := (H.subseq hσ).recover hf
  have hG : ContDiff ℝ ∞ (fun x : Pt × ℝ => frozen g c ρ y I α x.1*x.2) :=
    (H.smooth.comp contDiff_fst).mul contDiff_snd
  obtain ⟨hr,he⟩ := elliptic_limit (fun j => (q (σ j)).reg)
    (H.bounded.subseq hσ.tendsto_atTop) (H.rhs.subseq hσ.tendsto_atTop) hc hf.point hG
    ((H.subseq hσ).limit_eq hv)
  refine ⟨σ,f,hσ,hv,⟨⟨2,fun p _ => le_of_tendsto (hv.point p).abs
    (Eventually.of_forall fun j => (q (σ j)).sup _)⟩,hr,fun x => ?_⟩,?_⟩
  · exact neg_add_eq_zero.mpr (he x)
  · refine ge_of_tendsto (hv (s,0) _ ((H.subseq hσ).normal.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall fun j => ?_)
    simpa only [Section.sol,Section.localize,Function.comp_apply,Section.offset,zero_add] using
      (q (σ j)).large

end Limit

end Tangential.CylNear
