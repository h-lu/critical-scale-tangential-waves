module
public import Proofs.Plane.Deriv

/-! A coordinate version of the doubled-variable Poisson estimate.
The idea of a concave distance penalty is from OpenAI Math,
OAI/Analysis/AllenCahn/PoissonEstimates.lean (Apache 2.0). Here the
midpoint of the two normal coordinates stays fixed. A second penalty
localizes the comparison to a rectangle. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

def square (p : Pt) (r : ℝ) := {x : Pt | |x.1-p.1| ≤ r ∧ |x.2-p.2| ≤ r}
lemma mem_square (p : Pt) {r : ℝ} (hr : 0 ≤ r) : p ∈ square p r := by simp [square,hr]

namespace Interior

def penalty (A M b : ℝ) : Field := fun p => A*(2*p.1-p.1^2)+2*M*(p.2-b)^2
lemma pen_smooth (A M b : ℝ) : ContDiff ℝ 2 (penalty A M b) := by unfold penalty; fun_prop

lemma pen_dx (A M b : ℝ) : dx (penalty A M b) = fun p => A*(2-2*p.1) := by
  funext p
  have hd := hasDerivAt_id' p.1
  have h := ((((hd.const_mul 2).sub (hd.pow 2)).const_mul A).add_const
    (2*M*(p.2-b)^2)).deriv
  simpa [dx,penalty] using! h
lemma pen_dy (A M b : ℝ) : dy (penalty A M b) = fun p => 2*M* (2*(p.2-b)) := by
  funext p
  simp [dy,penalty]

lemma pen_lap (A M b : ℝ) (p : Pt) : lap (penalty A M b) p = -2*A+4*M := by
  unfold lap
  rw [Pi.add_apply,pen_dx,pen_dy]
  have h1 := ((((hasDerivAt_id' p.1).const_mul 2).const_sub 2).const_mul A).deriv
  have h2 := ((((hasDerivAt_id' p.2).sub_const b).const_mul 2).const_mul (2*M)).deriv
  change deriv (fun r => A*(2-2*r)) p.1 + deriv (fun z => 2*M*(2*(z-b))) p.2 = _
  rw [h1,h2]; ring

def test (f : Field) (p : Pt) (A M : ℝ) :=
  affineX f 1 p.1 - affineX f (-1) p.1 - penalty A M p.2

def box (b : ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (b-1) (b+1)

lemma box_left {p x : Pt} (h : x ∈ box p.2) : (1*x.1+p.1,x.2) ∈ square p 1 := by
  obtain ⟨⟨hl,hr⟩,⟨hb,ht⟩⟩ := h
  simp only [square,mem_ofPred_eq,abs_le]
  constructor <;> constructor <;> linarith

lemma box_right {p x : Pt} (h : x ∈ box p.2) : (-1*x.1+p.1,x.2) ∈ square p 1 := by
  obtain ⟨⟨hl,hr⟩,⟨hb,ht⟩⟩ := h
  simp only [square,mem_ofPred_eq,abs_le]
  constructor <;> constructor <;> linarith

variable {f : Field} {p : Pt} {K M A : ℝ}

lemma pen_nonneg (ha : 0 ≤ A) (hm : 0 ≤ M) {b : ℝ} {x : Pt} (hx : x ∈ box b) :
    0 ≤ penalty A M b x := by
  refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg (by positivity) (sq_nonneg _))
  nlinarith [hx.1.1,hx.1.2]

lemma test_bound (h : Uniform (square p 1) f M) {x : Pt} (hx : x ∈ box p.2) :
    test f p A M x ≤ 2*M - penalty A M p.2 x := by
  have h1 := (abs_le.mp (h _ (box_left hx))).2
  have h2 := (abs_le.mp (h _ (box_right hx))).1
  simp only [test,Pi.sub_apply,affineX]
  linarith

lemma test_bd (h : Uniform (square p 1) f M) (hm : 0 ≤ M) (ha : 2*M ≤ A)
    (x : Pt) (hx : x ∈ box p.2) (hn : x ∉ interior (box p.2)) : test f p A M x ≤ 0 := by
  have hp : 0 ≤ A := by linarith
  by_cases h0 : x.1 = 0
  · have h1 := pen_nonneg hp hm hx
    simp only [test,Pi.sub_apply,affineX,h0,mul_zero,zero_add,sub_self]
    linarith
  apply (test_bound h hx).trans
  change 2*M - (A*(2*x.1-x.1^2)+2*M*(x.2-p.2)^2) ≤ 0
  have h1 : 0 ≤ A*(2*x.1-x.1^2) := mul_nonneg hp (by nlinarith [hx.1.1,hx.1.2])
  have h2 := mul_nonneg hm (sq_nonneg (x.2-p.2))
  by_cases hh : x.1 = 1
  · rw [hh]; linarith
  have hs : x.2 = p.2-1 ∨ x.2 = p.2+1 := by
    by_contra! hc
    rw [box,interior_prod_eq,interior_Icc,interior_Icc] at hn
    exact hn ⟨⟨lt_of_le_of_ne hx.1.1 (Ne.symm h0),lt_of_le_of_ne hx.1.2 hh⟩,
      ⟨lt_of_le_of_ne hx.2.1 (Ne.symm hc.1),lt_of_le_of_ne hx.2.2 hc.2⟩⟩
  rcases hs with h3|h3
  · rw [show x.2-p.2 = -1 by linarith]; linarith
  · rw [show x.2-p.2 = 1 by linarith]; linarith

lemma comparison (hf : ContDiff ℝ 2 f) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (h : Uniform (square p 1) f M) (hl : Uniform (square p 1) (lap f) K) :
    ∀ x ∈ box p.2, test f p (2*M+K+1) M x ≤ 0 := by
  let A := 2*M+K+1
  have ha : 2*M ≤ A := by unfold A; linarith
  have h1 := smooth_affineX hf 1 p.1
  have h2 := smooth_affineX hf (-1) p.1
  have h3 := pen_smooth A M p.2
  have ht : ContDiff ℝ 2 (test f p A M) := (h1.sub h2).sub h3
  apply compare_nonpos (isClosed_Icc.prod isClosed_Icc) ht.continuous.continuousOn
    (fun _ _ => ht.contDiffAt) ⟨2*M,fun x hx => (test_bound h hx).trans
      (sub_le_self _ (pen_nonneg (by linarith) hm hx))⟩ (test_bd h hm ha)
  intro a _
  refine ⟨1,one_pos,fun x hx _ => ?_⟩
  have hb : x ∈ box p.2 := interior_subset hx
  have h4 := (abs_le.mp (hl _ (box_left hb))).1
  have h5 := (abs_le.mp (hl _ (box_right hb))).2
  have h12 : ContDiff ℝ 2 (affineX f 1 p.1 - affineX f (-1) p.1) := h1.sub h2
  rw [test,lap_sub h12.contDiffAt h3.contDiffAt,
    lap_sub h1.contDiffAt h2.contDiffAt,pen_lap,lap_affineX hf (by norm_num : (1:ℝ)^2 = 1),
    lap_affineX hf (by norm_num : (-1:ℝ)^2 = 1)]
  unfold A
  linarith


lemma deriv_le (hf : ContDiff ℝ 2 f) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (h : Uniform (square p 1) f M) (hl : Uniform (square p 1) (lap f) K) :
    dx f p ≤ 2*M+K+1 := by
  let A := 2*M+K+1
  let g := test f p A M
  have h1 := (smooth_affineX hf 1 p.1).differentiable (by decide)
  have h2 := (smooth_affineX hf (-1) p.1).differentiable (by decide)
  have h3 := (pen_smooth A M p.2).differentiable (by decide)
  have hd : Differentiable ℝ g := (h1.sub h2).sub h3
  have hc := (slice_x hd (0,p.2)).neg
  have he : dx g (0,p.2) = 2 * dx f p - 2*A := by
    unfold g test
    rw [dx_sub (h1.sub h2) h3,dx_sub h1 h2,pen_dx,dx_affineX (hf.differentiable (by decide)),
      dx_affineX (hf.differentiable (by decide))]
    simp [affineX]
    ring
  by_contra! hbad
  have hn : -(dx g (0,p.2)) < 0 := by unfold A at he; linarith
  obtain ⟨r,hr,hr1,hr2⟩ := ((deriv_neg_right hc hn).and
    ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)) :
        ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1))).exists
  have hh : g (r,p.2) ≤ 0 :=
    comparison hf hm hk h hl _ ⟨⟨(mem_Ioi.mp hr1).le,hr2.le⟩,by constructor <;> linarith⟩
  change -g (r,p.2) < -g (0,p.2) at hr
  have hz : g (0,p.2) = 0 := by simp [g,test,affineX,penalty]
  linarith

end Interior

lemma local_dx_bound {f : Field} {p : Pt} {K M : ℝ} (hf : ContDiff ℝ 2 f)
    (hm : 0 ≤ M) (hk : 0 ≤ K) (h : Uniform (square p 1) f M)
    (hl : Uniform (square p 1) (lap f) K) : |dx f p| ≤ 2*M+K+1 := by
  have hh := Interior.deriv_le (p := p) (f := -f) hf.neg hm hk
    (fun x hx => by simpa using h x hx) (fun x hx => by simpa using hl x hx)
  have he : dx (-f) = -dx f := funext fun _ => deriv.neg
  change dx (-f) p ≤ _ at hh
  rw [he,Pi.neg_apply] at hh
  exact abs_le.mpr ⟨by linarith,Interior.deriv_le hf hm hk h hl⟩

lemma local_dy_bound {f : Field} {p : Pt} {K M : ℝ} (hf : ContDiff ℝ 2 f)
    (hm : 0 ≤ M) (hk : 0 ≤ K) (h : Uniform (square p 1) f M)
    (hl : Uniform (square p 1) (lap f) K) : |dy f p| ≤ 2*M+K+1 := by
  refine local_dx_bound (p := (p.2,p.1)) (smooth_swap hf) hm hk
    (fun x hx => h (x.2,x.1) ⟨hx.2,hx.1⟩) ?_
  intro x hx
  rw [lap_swap]
  exact hl (x.2,x.1) ⟨hx.2,hx.1⟩


end Tangential
