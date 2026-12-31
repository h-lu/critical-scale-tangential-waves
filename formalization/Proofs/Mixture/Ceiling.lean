module
public import Proofs.Mixture.Average

/-! The scalar energy obstruction to crossing the height 11/5.
The starting height need not be a maximum. -/
@[expose] public noncomputable section
namespace Tangential.Mixture
open Set Filter
open scoped Topology
def force (x : ℝ) := B₀*x-x^2+C₀
def potential (x : ℝ) := x^3/3-B₀*x^2/2-C₀*x
def energy (y v : Line) (t : ℝ) := v t^2/2 + potential (y t)

lemma large_force {x : ℝ} (hx : 11/5 < x) : force x < 0 := by
  unfold force B₀ C₀
  nlinarith [sq_nonneg (x-11/5)]

lemma top {x y : ℝ} (hx : 11/5 < x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    potential y ≤ potential x := by
  have h1 : 0 ≤ x^2/3-B₀*x/2-C₀ := by
    unfold B₀ C₀
    nlinarith [sq_nonneg (x-11/5)]
  have h2 : 0 ≤ (x^2+x*y+y^2)/3-B₀*(x+y)/2-C₀ := by
    have he : 0 ≤ x/3 - B₀/2 := by unfold B₀; linarith
    linarith only [h1,mul_nonneg hy he,sq_nonneg y]
  unfold potential
  linarith only [mul_nonneg (sub_nonneg.mpr hyx) h2]

lemma deriv_potential (x : ℝ) : HasDerivAt potential (-force x) x := by
  have hd := hasDerivAt_id' x
  convert (((hd.fun_pow 3).div_const 3).fun_sub
    (((hd.fun_pow 2).const_mul B₀).div_const 2)).fun_sub (hd.const_mul C₀) using 1 <;> try rfl
  norm_num [force]; ring

structure Scalar (y v a : Line) : Prop where
  value : ∀ t, 0 ≤ y t
  first : ∀ t, HasDerivAt y (v t) t
  second : ∀ t, HasDerivAt v (a t) t
  acc : ∀ t, a t ≤ force (y t)

namespace Scalar
variable {y v a : Line} (h : Scalar y v a)
include h

lemma deriv_energy (t : ℝ) : HasDerivAt (energy y v) (v t*(a t-force (y t))) t := by
  convert (((h.second t).fun_pow 2).div_const 2).fun_add
    ((deriv_potential _).comp t (h.first t)) using 1 <;> try rfl
  norm_num; ring

lemma speed {s t : ℝ} (hs : 11/5 < y s) (hv : v s < 0) (ht : s ≤ t)
    (hd : ∀ u ∈ Icc s t, v u ≤ 0) : v t ≤ v s := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  obtain ⟨z,hz,hz'⟩ := mv_step (fun u _ => h.first u) ht
  have hy : y t ≤ y s := sub_nonpos.mp (hz'.le.trans (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr ht.le) (hd z (Ioo_subset_Icc_self hz))))
  obtain ⟨x,hx,hx'⟩ := mv_step (v := fun t => v t*(a t-force (y t))) (fun u _ => h.deriv_energy u) ht
  have hp := mul_nonneg (sub_nonneg.mpr ht.le)
    (mul_nonneg_of_nonpos_of_nonpos (hd x (Ioo_subset_Icc_self hx)) (sub_nonpos.mpr (h.acc x)))
  unfold energy at hx'
  nlinarith only [hx',hp,top hs (h.value t) hy,hv,hd t (right_mem_Icc.mpr ht.le)]

lemma no_fall {s : ℝ} (hs : 11/5 < y s) (hv : v s < 0) : False := by
  have hl (t : ℝ) (ht : s ≤ t) : v t ≤ v s := by
    refine h.speed hs hv ht ?_
    have hc : Continuous v := continuous_iff_continuousAt.mpr fun x => (h.second x).continuousAt
    have hclosed := (isClosed_le hc (continuous_const (y := (0:ℝ)))).inter
      (isClosed_Icc (a := s) (b := t))
    refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hv.le ?_
    intro x hx hm
    have hn := (h.speed hs hv hx.1 (fun _ hz => hm hz)).trans_lt hv
    exact ((hc.continuousAt (x := x)).continuousWithinAt.eventually
      (gt_mem_nhds hn)).mono fun _ ht' => (mem_Iio.mp ht').le
  have hd : 0 < (y s+1)/(-v s) := div_pos (by linarith [h.value s]) (neg_pos.mpr hv)
  obtain ⟨t,ht,he⟩ := mv_step (fun u _ => h.first u) (lt_add_of_pos_right hd (a := s))
  rw [add_sub_cancel_left] at he
  have hh := mul_le_mul_of_nonneg_left (hl t ht.1.le) hd.le
  have hne : (y s+1)/(-v s)*v s = -(y s+1) := by rw [div_neg,neg_mul,div_mul_cancel₀ _ hv.ne]
  linarith only [he,hh,hne,h.value (s+(y s+1)/(-v s))]

lemma no_stationary {s : ℝ} (hs : 11/5 < y s) (hv : v s = 0) : False := by
  have hh := deriv_neg_right (h.second s) ((h.acc _).trans_lt (large_force hs))
  have hp : ∀ᶠ t in 𝓝[>] s, 11/5 < y t :=
    (h.first s).continuousAt.continuousWithinAt.eventually (lt_mem_nhds hs)
  obtain ⟨t,ht,ht'⟩ := (hp.and hh).exists
  exact h.no_fall ht (ht'.trans_eq hv)

lemma reverse : Scalar (fun t => y (-t)) (fun t => -v (-t)) (fun t => a (-t)) := by
  refine ⟨fun _ => h.value _,?_,?_,fun _ => h.acc _⟩
  · intro t
    simpa [Function.comp_def] using (h.first (-t)).comp t (hasDerivAt_id' t).neg
  · intro t
    simpa [Function.comp_def] using ((h.second (-t)).comp t (hasDerivAt_id' t).neg).fun_neg

theorem ceiling (s : ℝ) : y s ≤ 11/5 := by
  by_contra! hs
  rcases lt_trichotomy (v s) 0 with hv|hv|hv
  · exact h.no_fall hs hv
  · exact h.no_stationary hs hv
  exact h.reverse.no_fall (s := -s) (by simpa) (by simpa)

end Scalar

theorem ceiling {c : Cells} {w : Field} (hw : c.NormalizedDeficit w) (hc : c.Lines) (z : ℝ) :
    avg b₀ w z ≤ 11/5 :=
  Scalar.ceiling (v := avg b₀ (dy w)) (a := avg b₀ (dy (dy w)))
    ⟨signs hw,fun x => (derivatives hw hc x).1,fun x => (derivatives hw hc x).2,inequality hw hc⟩ z

end Tangential.Mixture

