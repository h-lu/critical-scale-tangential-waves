module
public import Proofs.Plane.Strip

/-! Normal reflection. The error is the original minus the reflection, so
the desired comparison is nonpositivity on the right. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology ContDiff

lemma IsUpper.deriv_mono {V : Line} (hV : IsUpper V) : StrictMono (deriv V) := by
  apply strictMono_of_deriv_pos
  intro s
  have hv : s^2 < V s^2 := by nlinarith [hV.above s,abs_nonneg s,sq_abs s]
  linarith [hV.matched.2.1 s]

lemma IsUpper.separation {V : Line} (hV : IsUpper V) {a d s : ℝ}
    (hd : 0 < d) (hs : a+d ≤ s) :
    deriv V a * d ≤ V s - V (s-d) := by
  obtain ⟨t,ht,he⟩ := mv_step (v := deriv V)
    (fun t _ => (hV.matched.1.differentiable (by decide) t).hasDerivAt)
    (show s-d < s by linarith)
  have h1 := hV.deriv_mono (show a < t by linarith [ht.1])
  rw [he,sub_sub_cancel]
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h1.le hd.le)

lemma PositiveCell.normal_lipschitz {V : Line} {W : Field} (h : PositiveCell V W) (hV : IsUpper V) :
    ∃ L : ℝ, 0 < L ∧ ∀ s t z : ℝ, |W (s,z)-W (t,z)| ≤ L * |s-t| := by
  obtain ⟨B,hB⟩ := h.2.1
  have hb : 0 < B := (abs_pos.mpr (h.2.2 0).ne').trans_le (hB 0 trivial)
  have hg := (Rates.deficits hV hb (F := fun _ : Unit => W)
    (fun _ => h) (fun _ => hB) (fun _ => h.smooth hV) 1)
  obtain ⟨L,hL,hl⟩ := hg.2.1.base.2 1 one_pos
  have hm (x : Pt) : |dx W x| ≤ L :=
    (hl () x).trans (mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))))
  have aux (s t z : ℝ) (hst : t ≤ s) : |W (s,z)-W (t,z)| ≤ L * |s-t| := by
    rcases hst.eq_or_lt with rfl|hst
    · simp
    obtain ⟨r,_,he⟩ := mv_step (u := fun y => W (y,z)) (v := fun y => dx W (y,z))
      (fun y _ => slice_x (h.1.1.differentiable (by decide)) (y,z)) hst
    rw [he,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)
  refine ⟨L,hL,fun s t z => ?_⟩
  rcases le_total t s with ht|ht
  · exact aux _ _ _ ht
  rw [abs_sub_comm,abs_sub_comm s t]
  exact aux _ _ _ ht

namespace Moving

def ref (a : ℝ) (x : Pt) : Pt := (2*a-x.1,x.2)
def err (W : Field) (a : ℝ) := W - affineX W (-1) (2*a)
lemma err_eq (W : Field) (a : ℝ) (x : Pt) : err W a x = W x - W (ref a x) := by
  simp [err,affineX,ref,sub_eq_add_neg,add_comm]
lemma err_zero (W : Field) (a : ℝ) (x : Pt) (hx : x.1 = a) : err W a x = 0 := by
  rw [err_eq,show ref a x = x by ext <;> simp [ref]; linarith,sub_self]

def good (W : Field) := {a | ∀ x ∈ right a, err W a x ≤ 0}

variable {V : Line} {W : Field} {a B : ℝ}

lemma good_closed (hc : Continuous W) : IsClosed (good W) := by
  have he : good W = {a | ∀ d : ℝ, 0 ≤ d → ∀ z : ℝ, W (a+d,z) ≤ W (a-d,z)} := by
    ext b
    constructor
    · intro h d hd z
      have hh := h (b+d,z) (show b ≤ b+d by linarith)
      rw [err_eq,sub_nonpos] at hh
      simpa [ref,show 2*b-(b+d) = b-d by ring] using hh
    · intro h x hx
      have hh := h (x.1-b) (sub_nonneg.mpr hx) x.2
      rw [err_eq,sub_nonpos]
      simpa only [ref,add_sub_cancel,show b-(x.1-b) = 2*b-x.1 by ring,Prod.mk.eta] using hh
  rw [he]
  simp only [ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_iInter fun z =>
    isClosed_le (hc.comp ((continuous_id.add continuous_const).prodMk continuous_const))
      (hc.comp ((continuous_id.sub continuous_const).prodMk continuous_const))

lemma gap_pos (hV : IsUpper V) (ha : 0 < a) {x : Pt} (hx : a < x.1) :
    V (ref a x).1 < V x.1 := by
  apply hV.lt_abs
  rw [abs_of_pos (ha.trans hx),abs_lt]
  change -x.1 < 2*a-x.1 ∧ 2*a-x.1 < x.1
  constructor <;> linarith

lemma gap (hV : IsUpper V) {b d : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hd : 0 < d) (hd' : d ≤ b) {x : Pt} (hx : a+d ≤ x.1) :
    deriv V b * d ≤ V x.1 - V (ref a x).1 := by
  have hs : |(ref a x).1| ≤ x.1-d := by
    rw [abs_le]
    change -(x.1-d) ≤ 2*a-x.1 ∧ 2*a-x.1 ≤ x.1-d
    constructor <;> linarith
  have h1 := hV.mono.monotoneOn (mem_Ici.mpr (abs_nonneg _))
    (mem_Ici.mpr ((abs_nonneg _).trans hs)) hs
  rw [hV.abs_eq] at h1
  exact (hV.separation (a := b) hd (show b+d ≤ x.1 by linarith)).trans (sub_le_sub_left h1 _)

variable (h : PositiveCell V W)
include h

lemma err_reg (a : ℝ) : ContDiff ℝ 2 (err W a) :=
  h.1.1.sub (smooth_affineX h.1.1 _ _)
lemma lap_err (a : ℝ) (x : Pt) :
    lap (err W a) x = (2*V x.1-W x-W (ref a x))*err W a x +
      2*(V x.1-V (ref a x).1)*W (ref a x) := by
  have hh : lap (affineX W (-1) (2*a)) x = lap W (ref a x) := by
    rw [lap_affineX h.1.1 (by norm_num : (-1:ℝ)^2 = 1),ref]
    simp [sub_eq_add_neg,add_comm]
  rw [err_eq,err,lap_sub h.1.1.contDiffAt (smooth_affineX h.1.1 _ _).contDiffAt,hh]
  nlinarith [h.1.2 x,h.1.2 (ref a x)]

lemma err_bound (hB : ∀ x, W x ≤ B) (a : ℝ) (x : Pt) : err W a x ≤ B := by
  rw [err_eq]
  exact (sub_le_self _ (h.2.2 _).le).trans (hB x)

lemma initial (hV : IsUpper V) (hB : ∀ x, W x ≤ B) (ha : B+1 ≤ a) : a ∈ good W := by
  have hp : 0 < a := by linarith [h.2.2 0,hB 0]
  have hc := err_reg h a
  refine compare_nonpos (closed_right _) hc.continuous.continuousOn (fun _ _ => hc.contDiffAt)
    ⟨B,fun x _ => err_bound h hB a x⟩
    (fun x hx hn => (err_zero W _ x (le_antisymm (le_of_not_gt fun h => hn (in_right h)) hx)).le) ?_
  intro r hr
  refine ⟨r,hr,fun x hx he => ?_⟩
  have hx' : a ≤ x.1 := interior_subset hx
  have ht : a < x.1 := hx'.lt_of_ne (fun hh => by rw [err_zero W a x hh.symm] at he; linarith)
  have h1 := gap_pos hV hp ht
  have h2 : 1 ≤ 2*V x.1-W x-W (ref a x) := by
    linarith [hV.above x.1,le_abs_self x.1,hB x,hB (ref a x)]
  rw [lap_err h]
  exact (he.trans (le_mul_of_one_le_left (hr.le.trans he) h2)).trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith) (h.2.2 _).le))

end Moving
end Tangential

