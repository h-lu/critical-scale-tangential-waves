module
public import Proofs.Nodal.Disjoint

/-! A periodic variational solution with a reflection axis cannot have
both signs of the translation derivative in the same half-period. -/
@[expose] public noncomputable section
namespace Tangential.Nodal
open Set MeasureTheory Filter
open scoped ContDiff Topology
variable {f W : Field} {a T : ℝ} {c : Cells}

def gate (T z : ℝ) := Real.sin (tau*z/T)
def sector (T : ℝ) (f : Field) (a : ℝ) := {x : Pt | 0 < gate T x.2 ∧ 0 < a*f x}

lemma gate_cont (T : ℝ) : Continuous (gate T) := by unfold gate; fun_prop
lemma gate_periodic (ht : 0 < T) : Function.Periodic (gate T) T := by
  intro z
  rw [gate,gate,mul_add,add_div,mul_div_cancel_right₀ _ ht.ne',tau,Real.sin_add_two_pi]

lemma gate_pos (ht : 0 < T) {z : ℝ} (hz : z ∈ Ioo 0 (T/2)) : 0 < gate T z := by
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos tau_pos hz.1) ht)
  rw [div_lt_iff₀ ht,tau]
  linarith only [mul_lt_mul_of_pos_left hz.2 Real.pi_pos]

lemma gate_zero (ht : 0 < T) (hp : Period f T)
    (ho : ∀ s z, f (s,-z) = -f (s,z)) (x : Pt) (hx : gate T x.2 = 0) : f x = 0 := by
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hx
  rw [eq_div_iff ht.ne',tau] at hm
  have he : -x.2 + m • T = x.2 := by
    rw [zsmul_eq_mul]
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith only [hm]
  have hh := congrFun (hp.smul_int m) (x.1,-x.2)
  simp only [shift,he,ho] at hh
  linarith

lemma repeats_sector (ht : 0 < T) (hp : Period f T) (a : ℝ) : repeats (sector T f a) T := by
  intro x
  have hh : f (x.1,x.2+T) = f x := congrFun hp x
  simp only [move,sector,mem_ofPred_eq,gate_periodic ht x.2,hh]

lemma side_sector (ht : 0 < T) (hp : Period f T) (hf : ContDiff ℝ 1 f)
    (ho : ∀ s z, f (s,-z) = -f (s,z)) (ha : a ≠ 0) : Side (sector T f a) f := by
  have hg : Continuous (fun x : Pt => gate T x.2) := (gate_cont T).comp continuous_snd
  have hc : Continuous (fun x => a*f x) := continuous_const.mul hf.continuous
  have hs : IsOpen (sector T f a) :=
    (isOpen_lt continuous_const hg).inter (isOpen_lt continuous_const hc)
  refine ⟨hf,hs,fun x hx => ?_,fun x hx => right_ne_zero_of_mul (ne_of_gt hx.2)⟩
  rw [hs.frontier_eq] at hx
  have hh : closure (sector T f a) ⊆ {x : Pt | 0 ≤ gate T x.2 ∧ 0 ≤ a*f x} :=
    closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
      ((isClosed_le continuous_const hg).inter (isClosed_le continuous_const hc))
  obtain ⟨h1,h2⟩ := hh hx.1
  rcases h1.eq_or_lt with h1|h1
  · exact gate_zero ht hp ho _ h1.symm
  exact (mul_eq_zero.mp (le_antisymm (not_lt.mp (fun h => hx.2 ⟨h1,h⟩)) h2)).resolve_left ha

theorem polarity (hc : c.Lines) (hr : c.RankBounds) (hw : Variational c.upper T W)
    (he : EvenZ W) :
    (∀ s z, z ∈ Ioo 0 (T/2) → dy W (s,z) ≤ 0) ∨
      (∀ s z, z ∈ Ioo 0 (T/2) → 0 ≤ dy W (s,z)) := by
  by_contra! hh
  obtain ⟨⟨s,z,hz,hz'⟩,⟨s',z',hy,hy'⟩⟩ := hh
  have ht := hw.allowed.1
  have hm := hw.cell.dy_mode hc.isUpper hw.allowed (show FiniteEnds (some T) W from ht)
  have hp := hm.allowed.2
  have hd := hm.smooth.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  have ho := he.odd (hw.cell.1.1.differentiable (by decide))
  have hg : gate T (-(T/4)) < 0 := by
    rw [gate,mul_neg,neg_div,Real.sin_neg,neg_lt_zero]
    exact gate_pos ht (z := T/4) ⟨by positivity,by linarith⟩
  refine exclude hc hr hw hm (side_sector ht hp hd ho one_ne_zero)
    (side_sector ht hp hd ho (neg_ne_zero.mpr one_ne_zero)) (repeats_sector ht hp _)
    (repeats_sector ht hp _) (disjoint_left.mpr ?_) (a := -(T/4)) ?_
    ⟨(s,z),gate_pos ht hz,by simpa using hz'⟩
    ⟨(s',z'),gate_pos ht hy,by simpa using hy'⟩
  · intro x hx hy
    linarith only [hx.2,hy.2]
  filter_upwards [((gate_cont T).tendsto _).eventually (gt_mem_nhds hg)] with y h
  rintro t (h'|h') <;> exact h.not_ge h'.1.le

end Tangential.Nodal

