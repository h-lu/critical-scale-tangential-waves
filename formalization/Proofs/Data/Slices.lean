module
public import Proofs.Data.Even
public import Proofs.Rank.Unit

/-! Integration on sections of fields with controlled tangential growth. -/
@[expose] public noncomputable section
namespace Tangential.Data
open MeasureTheory Set Filter Rates
open scoped ContDiff Topology
variable {ν μ : ℝ} {f g : Field} {u v : Line} {n : ℕ}

def row (f : Field) (z : ℝ) : Line := fun s => f (s,z)
structure RapidLine (u : Line) : Prop where
  decay : NormalDecay (liftLine u)

namespace RapidLine
lemma cont (h : RapidLine u) : Continuous u :=
  h.decay.1.comp (continuous_id.prodMk (continuous_const (y := (0:ℝ))))
lemma int (h : RapidLine u) : Integrable u := h.decay.slice 0
lemma l2 (h : RapidLine u) : MemLp u 2 :=
  (memLp_two_iff_integrable_sq h.cont.aestronglyMeasurable).mpr (h.decay.sq.slice 0)
lemma mul (h : RapidLine u) (k : RapidLine v) : RapidLine (u*v) := ⟨h.decay.prod k.decay⟩
lemma sub (h : RapidLine u) (k : RapidLine v) : RapidLine (u-v) := ⟨h.decay.sub k.decay⟩
lemma scale (h : RapidLine u) (a : ℝ) : RapidLine (a • u) := ⟨h.decay.scale _⟩
lemma wt (h : RapidLine u) (k : RapidLine v) : Rank.Weighted (u,v) :=
  ⟨h.l2,k.l2,(h.decay.sq.mul_left NormalBound.abs_fst).slice 0⟩
lemma zero : RapidLine 0 := ⟨NormalDecay.of_higher (n := 0) (higher_zero 0)⟩
lemma e : RapidLine eGauss := ⟨Rank.e_decay⟩
lemma e' : RapidLine (deriv eGauss) := by
  rw [show deriv eGauss = fun x => -(6/5)*x*eGauss x from funext fun x => (Rank.e_deriv x).deriv]
  exact ⟨Rank.e_decay.mul_left ((NormalBound.const _).mul NormalBound.fst)⟩
end RapidLine

structure Control (ν : ℝ) (f : Field) : Prop where
  cont : Continuous f
  rate : Tilted ν (fun _ : Unit => f)

namespace Control
lemma of_higher (h : Higher (Tilted ν) n (fun _ : Unit => f)) : Control ν f :=
  ⟨(h.base.1 ()).continuous,h.base.2⟩

lemma slice (h : Control ν f) (z : ℝ) : RapidLine (row f z) := by
  refine ⟨h.cont.comp (continuous_fst.prodMk continuous_const),?_⟩
  intro b hb
  obtain ⟨C,hC,hc⟩ := h.rate b hb
  refine ⟨C*Real.exp (ν*|z|),by positivity,fun i x => ?_⟩
  have hh := hc i (x.1,z)
  simp only [Real.exp_add] at hh
  exact hh.trans_eq (by ring)

lemma mul (h : Control ν f) (k : Control μ g) : Control (ν+μ) (f*g) := by
  refine ⟨h.cont.mul k.cont,fun b hb => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.rate (b/2) (half_pos hb)
  obtain ⟨A,hA,ha⟩ := k.rate (b/2) (half_pos hb)
  refine ⟨C*A,by positivity,fun i x => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  refine (mul_le_mul (hc i x) (ha i x) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add]; congr 2; ring

lemma mul_bound (h : Control ν f) (k : NormalBound g) : Control ν (g*f) :=
  ⟨k.1.mul h.cont,Tilted.mul k.2 h.rate⟩

lemma add (h : Control ν f) (k : Control ν g) : Control ν (f+g) :=
  ⟨h.cont.add k.cont,Tilted.add h.rate k.rate⟩

lemma growth (h : Control ν f) : ∃ C : ℝ, ∀ z, sectionInt f z ≤ C*Real.exp (ν*|z|) := by
  obtain ⟨A,_,ha⟩ := h.rate 1 one_pos
  let b : Line := fun s => A*Real.exp (-1*|s|)
  refine ⟨∫ s, b s, fun z => ?_⟩
  rw [← integral_mul_const]
  apply integral_mono (h.slice z).int (((exp_abs_int one_pos).const_mul A).mul_const _)
  intro s
  refine (le_abs_self _).trans ((ha () (s,z)).trans_eq ?_)
  simp only [Real.exp_add]; ring

lemma deriv (h : Control ν f) (k : Control μ g)
    (hd : ∀ s z, HasDerivAt (fun t => f (s,t)) (g (s,z)) z) (z : ℝ) :
    HasDerivAt (sectionInt f) (sectionInt g z) z := by
  obtain ⟨C,hC,hg⟩ := k.rate 1 one_pos
  let M := C*Real.exp (|μ| *(1+|z|))
  have hb (s t : ℝ) (ht : t ∈ Metric.ball z 1) : ‖g (s,t)‖ ≤ M*Real.exp (-1*|s|) := by
    have ht' : |t-z| < 1 := by simpa [Real.dist_eq] using ht
    have h1 : μ*|t| ≤ |μ| *(1+|z|) :=
      mul_le_mul (le_abs_self _) (by linarith [abs_sub_abs_le_abs_sub t z]) (abs_nonneg _) (abs_nonneg _)
    simp only [Real.norm_eq_abs,M]
    refine (hg () (s,t)).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp; linarith only [h1])) hC.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => f (s,z)) (F' := fun z s => g (s,z)) (x₀ := z) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun t => (h.slice t).int.aestronglyMeasurable) (h.slice z).int
    (k.slice z).int.aestronglyMeasurable (Eventually.of_forall hb)
    ((exp_abs_int one_pos).const_mul M) (Eventually.of_forall fun s t _ => hd s t)).2

end Control
end Tangential.Data
