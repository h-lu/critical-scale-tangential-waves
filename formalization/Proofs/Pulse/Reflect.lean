module
public import Proofs.Pulse.Strong

/-! Reflection in the tangential direction. For the swapped field the
coefficient is unchanged by reflection. -/
@[expose] public noncomputable section
namespace Tangential.SlideZ
open Set Filter Moving
open scoped Topology ContDiff
variable {W : Field} {V : Line} {a b : ℝ}

def error (W : Field) (a : ℝ) := err (swapField W) a
def coeff (V : Line) (W : Field) (a : ℝ) : Field :=
  fun x => 2*V x.2 - W (x.2,x.1) - W (x.2,2*a-x.1)

lemma value (W : Field) (a : ℝ) (x : Pt) :
    error W a x = W (x.2,x.1) - W (x.2,2*a-x.1) := err_eq _ _ _
lemma edge (W : Field) (a : ℝ) (x : Pt) (h : x.1 = a) :
    error W a x = 0 := err_zero _ _ _ h

variable (hw : PositiveCell V W) (hV : IsUpper V)
include hw

lemma reg (a : ℝ) : ContDiff ℝ 2 (error W a) :=
  (smooth_swap hw.1.1).sub (smooth_affineX (smooth_swap hw.1.1) _ _)

lemma eq (a : ℝ) (x : Pt) : lap (error W a) x = coeff V W a x*error W a x := by
  have hh : lap (affineX (swapField W) (-1) (2*a)) x = lap W (x.2,2*a-x.1) := by
    rw [lap_affineX (smooth_swap hw.1.1) (by norm_num : (-1:ℝ)^2 = 1),lap_swap]
    simp [sub_eq_add_neg,add_comm]
  have hs := smooth_swap hw.1.1
  rw [value,error,err,lap_sub hs.contDiffAt (smooth_affineX hs _ _).contDiffAt,
    lap_swap,hh,coeff]
  nlinarith [hw.1.2 (x.2,x.1),hw.1.2 (x.2,2*a-x.1)]

lemma bound (a : ℝ) (x : Pt) : error W a x ≤ supAbs univ W := by
  rw [value]
  exact (sub_le_self _ (hw.2.2 _).le).trans ((le_abs_self _).trans (hw.2.1.le_sup _))

include hV
lemma cont (a : ℝ) : Continuous (coeff V W a) := by
  have h := hw.1.1.continuous
  have h' := hV.matched.1.continuous
  exact ((continuous_const.mul (h'.comp continuous_snd)).sub
    (h.comp (continuous_snd.prodMk continuous_fst))).sub
    (h.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst)))

omit hV in
lemma neg_eq (a : ℝ) (x : Pt) :
    lap (-error W a) x ≤ coeff V W a x * (-error W a) x := by
  rw [lap_neg,Pi.neg_apply,Pi.neg_apply,eq hw,mul_neg]

lemma threshold (a : ℝ) (x : Pt) (h : 0 < error W a x) (hx : W (x.2,x.1) ≤ V 0/2) :
    V 0 * error W a x ≤ lap (error W a) x := by
  rw [eq hw]
  apply mul_le_mul_of_nonneg_right _ h.le
  rw [value] at h
  unfold coeff
  linarith [hV.minimum x.2]

lemma initial {R : ℝ} (hd : ∀ x, R ≤ mag x → |W x| < V 0/2)
    (ha : R ≤ a) : a ∈ good (swapField W) := by
  have hc := reg hw a
  refine compare_nonpos (f := error W a) (closed_right _) hc.continuous.continuousOn
    (fun _ _ => hc.contDiffAt) ⟨_,fun x _ => bound hw a x⟩
    (fun x hx hn => (edge W _ x (le_antisymm (le_of_not_gt fun h => hn (in_right h)) hx)).le) ?_
  intro r hr
  refine ⟨V 0*r,mul_pos (hV.pos _) hr,fun x hx he => ?_⟩
  have hx' : a ≤ x.1 := interior_subset hx
  have hh := hd (x.2,x.1) ((ha.trans hx').trans ((le_abs_self _).trans (snd_le_mag (x.2,x.1))))
  exact (mul_le_mul_of_nonneg_left he (hV.pos _).le).trans
    (threshold hw hV _ _ (hr.trans_le he) ((le_abs_self _).trans hh.le))

lemma alternative (ha : a ∈ good (swapField W)) :
    (∀ s z, W (s,z) = W (s,2*a-z)) ∨ ∀ x : Pt, a < x.1 → error W a x < 0 := by
  have hc : IsPreconnected {x : Pt | a < x.1} := by
    rw [show {x : Pt | a < x.1} = Ioi a ×ˢ (univ : Set ℝ) by ext x; simp]
    exact isPreconnected_Ioi.prod isPreconnected_univ
  have hh := strong_on (f := -error W a) (reg hw a).neg (cont hw hV a)
    (isOpen_lt continuous_const continuous_fst) hc
    (fun x hx => neg_nonneg.mpr (ha x hx.le)) (fun x _ => neg_eq hw a x)
  rcases hh with h|h
  · have he (s z : ℝ) (hz : a < z) : W (s,z) = W (s,2*a-z) := by
      have h0 := h (z,s) hz
      rw [Pi.neg_apply,neg_eq_zero,value,sub_eq_zero] at h0
      exact h0
    left
    intro s z
    rcases lt_trichotomy z a with hz|rfl|hz
    · simpa only [show 2*a-(2*a-z) = z by ring] using (he s (2*a-z) (by linarith)).symm
    · rw [show 2*z-z = z by ring]
    · exact he s z hz
  exact Or.inr fun x hx => neg_pos.mp (h x hx)

lemma slope (ha : a ∈ good (swapField W))
    (hs : ∀ x : Pt, a < x.1 → error W a x < 0) (s : ℝ) : dy W (s,a) < 0 := by
  let y := (a+1,s)
  let p := (a,s)
  have hr : rad2 y p = 1 := by unfold y p rad2; dsimp; ring
  have hx (x : Pt) (h : rad2 y x ≤ rad2 y p) : a ≤ x.1 := by
    rw [hr] at h
    change (x.1-(a+1))^2+(x.2-s)^2 ≤ 1 at h
    nlinarith [sq_nonneg (x.2-s)]
  have ht (x : Pt) (h : rad2 y x < rad2 y p) : a < x.1 := by
    rw [hr] at h
    change (x.1-(a+1))^2+(x.2-s)^2 < 1 at h
    nlinarith [sq_nonneg (x.2-s)]
  have hh := hopf_continuous (y := y) (z := p) (f := -error W a) (reg hw a).neg
    (cont hw hV a) (by rw [Pi.neg_apply,edge W a p rfl,neg_zero])
    (fun h => by rw [h,rad2_self] at hr; norm_num at hr)
    (fun x h => neg_nonneg.mpr (ha x (hx x h))) (fun x h => neg_pos.mpr (hs x (ht x h)))
    (fun x _ => neg_eq hw a x)
  have hf := (reg hw a).differentiable (by decide)
  have hd := (smooth_swap hw.1.1).differentiable (by decide)
  rw [show y-p = ((1:ℝ),0) by ext <;> simp [p,y],← dx_eq (f := -error W a) (hf.neg p),
    show dx (-error W a) = -dx (error W a) from funext fun _ => deriv.neg,
    Pi.neg_apply,error,err,dx_sub hd ((smooth_affineX (smooth_swap hw.1.1) _ _).differentiable
      (by decide)),dx_affineX hd,dx_swap] at hh
  simp only [p,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,affineX,swapField,neg_one_mul,
    show -a+2*a = a by ring] at hh
  linarith

end Tangential.SlideZ

