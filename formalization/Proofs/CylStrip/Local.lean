module
public import Proofs.CylBase.Operator
public import Proofs.TubeLap.Formula
public import Proofs.Graph.Action

/-! Periodic coefficients and smooth fields with bounded support in the normal direction. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

structure Smooth (T : ℝ) (f : Field) : Prop where
  reg : ContDiff ℝ ∞ f
  per : Period f T

structure Strip (T R : ℝ) (f : Field) : Prop extends Smooth T f where
  pos : 0 < T
  off : ∀ p : Pt, R < |p.1| → f p = 0

lemma Smooth.diff (hf : Smooth T f) : Differentiable ℝ f := hf.reg.differentiable (by simp)
lemma Smooth.first (hf : Smooth T f) : Smooth T (dx f) := ⟨dx_smooth hf.reg,hf.per.dx⟩
lemma Smooth.second (hf : Smooth T f) : Smooth T (dy f) := ⟨dy_smooth hf.reg,hf.per.dy hf.diff⟩
lemma Smooth.mul (hf : Smooth T f) (hu : Smooth T u) : Smooth T (f*u) :=
  ⟨hf.reg.mul hu.reg,hf.per.mul hu.per⟩

lemma representative (h : Period f T) (ht : 0 < T) (p : Pt) :
    ∃ r ∈ Icc 0 T, f p = f (p.1,r) := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico ht p.2 0
  rw [zero_add] at hn
  refine ⟨_,Ico_subset_Icc_self hn,?_⟩
  have he := congrFun (h.smul_int n) (p.1,p.2 - n • T)
  simpa [shift] using he

lemma Strip.zero (hf : Strip T R f) (hp : R < |p.1|) : f =ᶠ[𝓝 p] 0 := by
  filter_upwards [(continuous_fst.abs.continuousAt).eventually (lt_mem_nhds hp)]
    with q h using hf.off q h

lemma Strip.first (hf : Strip T R f) : Strip T R (dx f) :=
  ⟨hf.toSmooth.first,hf.pos,fun _ hp => by
    rw [(TubeLap.dx_congr (hf.zero hp)).eq_of_nhds,dx_zero]; rfl⟩

lemma Strip.second (hf : Strip T R f) : Strip T R (dy f) :=
  ⟨hf.toSmooth.second,hf.pos,fun _ hp => by
    rw [(TubeLap.dy_congr (hf.zero hp)).eq_of_nhds,dy_zero]; rfl⟩

lemma Strip.mul (hf : Strip T R f) (hu : Smooth T u) : Strip T R (f*u) :=
  ⟨hf.toSmooth.mul hu,hf.pos,fun p hp => by rw [Pi.mul_apply,hf.off p hp,zero_mul]⟩

lemma Strip.bounded (hf : Strip T R f) : ∃ C : ℝ, 0 < C ∧ ∀ p, |f p| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f:=f) hf.reg.continuous.continuousOn (s:=Icc (-R) R ×ˢ Icc 0 T)
  refine ⟨max C 1,lt_max_of_lt_right one_pos,fun p => ?_⟩
  rcases le_or_gt |p.1| R with h|h
  · obtain ⟨r,hr,he⟩ := representative hf.per hf.pos p
    rw [he,← Real.norm_eq_abs]
    exact (hC (p.1,r) ⟨abs_le.mp h,hr⟩).trans (le_max_left _ _)
  rw [hf.off _ h,abs_zero]
  exact zero_le_one.trans (le_max_right _ _)

lemma Strip.core (hf : Strip T R f) : Core T f := by
  refine ⟨hf.per,fun n => ?_⟩
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => hf.reg,fun a ha => ?_⟩
    obtain ⟨C,hC,hb⟩ := hf.bounded
    refine ⟨C * exp (a*R),by positivity,fun _ p => ?_⟩
    rcases le_or_gt |p.1| R with h|h
    · rw [mul_assoc,← Real.exp_add]
      exact (hb p).trans (le_mul_of_one_le_right hC.le
        (Real.one_le_exp (by nlinarith)))
    simp only [hf.off _ h,abs_zero]
    positivity
  | succ n ih => exact ⟨ih hf,ih hf.first,ih hf.second⟩

end Tangential.CylStrip
