module
public import Proofs.Plane.Smooth

/-! An unbounded narrow strip comparison. A quadratic supersolution pushes
the supremum of a putative positive part away from the moving boundary. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

def right (a : ℝ) := {x : Pt | a ≤ x.1}
def strip (a b : ℝ) := {x : Pt | a ≤ x.1 ∧ x.1 ≤ b}

lemma closed_right (a : ℝ) : IsClosed (right a) :=
  isClosed_le continuous_const continuous_fst

lemma closed_strip (a b : ℝ) : IsClosed (strip a b) :=
  (closed_right a).inter (isClosed_le continuous_fst continuous_const)

lemma in_right {a : ℝ} {x : Pt} (h : a < x.1) : x ∈ interior (right a) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_lt continuous_const continuous_fst).mem_nhds h) (fun _ hx => hx.le))

lemma in_strip {a b : ℝ} {x : Pt} (h : a < x.1) (h' : x.1 < b) :
    x ∈ interior (strip a b) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h,
    (isOpen_lt continuous_fst continuous_const).mem_nhds h'] with y hy hy'
  exact ⟨hy.le,hy'.le⟩

namespace Narrow

def barrier (a d C m : ℝ) : Line :=
  fun s => m*((s-a)/(2*d)+C*((s-a)*(2*d-(s-a))))

lemma dbar (a d C m s : ℝ) :
    HasDerivAt (barrier a d C m) (m*(1/(2*d)+C*(2*d-2*(s-a)))) s := by
  have h := (hasDerivAt_id' s).sub_const a
  convert ((h.div_const (2*d)).add ((h.mul (h.const_sub (2*d))).const_mul C)).const_mul m using 1
  · rfl
  · ring

lemma lap_bar (a d C m : ℝ) (x : Pt) :
    lap (liftLine (barrier a d C m)) x = -2*C*m := by
  rw [lap_line,show deriv (barrier a d C m) =
    fun s => m*(1/(2*d)+C*(2*d-2*(s-a))) from funext fun s => (dbar _ _ _ _ s).deriv]
  have h := ((((((hasDerivAt_id' x.1).sub_const a).const_mul 2).const_sub
      (2*d)).const_mul C).const_add (1/(2*d))).const_mul m
  exact h.deriv.trans (by ring)

variable {a d m C : ℝ} {f : Field}

lemma near (hf : ContDiff ℝ 2 f) (hm : 0 < m) (hd : 0 < d) (hc : 0 < C)
    (hcd : C*d^2 ≤ 1/4) (hb : ∀ x ∈ right a, f x ≤ m)
    (hz : ∀ x : Pt, x.1 = a → f x ≤ 0)
    (he : ∀ x ∈ right a, 0 < f x → -C*f x ≤ lap f x) :
    ∀ x ∈ strip a (a+d), f x ≤ 3*m/4 := by
  let g := liftLine (barrier a d C m)
  have hg : ContDiff ℝ 2 g := contDiff_line (by unfold barrier; fun_prop)
  have h0 : ∀ x ∈ strip a (a+2*d), 0 ≤ g x := by
    intro x hx
    have h1 : 0 ≤ x.1-a := sub_nonneg.mpr hx.1
    have h2 : 0 ≤ 2*d-(x.1-a) := by linarith [hx.2]
    unfold g liftLine barrier
    positivity
  have hh : ∀ x ∈ strip a (a+2*d), (f-g) x ≤ 0 := by
    refine compare_nonpos (closed_strip _ _) (hf.continuous.sub hg.continuous).continuousOn
      (fun _ _ => (hf.sub hg).contDiffAt)
      ⟨m,fun x hx => (sub_le_self _ (h0 x hx)).trans (hb x hx.1)⟩ ?_ ?_
    · intro x hx hn
      rw [Pi.sub_apply,sub_nonpos]
      rcases hx.1.eq_or_lt with he|he
      · exact (hz _ he.symm).trans (h0 _ hx)
      have hx' := hx.2.eq_or_lt.resolve_right (fun h => hn (in_strip he h))
      apply (hb x hx.1).trans
      simp [g,liftLine,barrier,hx',hd.ne']
    · intro b hb'
      refine ⟨C*m,mul_pos hc hm,fun x hx hx' => ?_⟩
      have hs : x ∈ strip a (a+2*d) := interior_subset hx
      rw [Pi.sub_apply] at hx'
      have hl := he x hs.1 (by linarith [h0 x hs])
      rw [lap_sub hf.contDiffAt hg.contDiffAt]
      have hg' : lap g x = -2*C*m := lap_bar _ _ _ _ _
      nlinarith [mul_le_mul_of_nonneg_left (hb x hs.1) hc.le]
  intro x hx
  have hx' := sub_nonpos.mp (hh x ⟨hx.1,by linarith [hx.2]⟩)
  refine hx'.trans ?_
  unfold g liftLine barrier
  have h1 : (x.1-a)/(2*d) ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*d)).mpr (by linarith [hx.2])
  have h2 : (x.1-a)*(2*d-(x.1-a)) ≤ d^2 := by nlinarith [sq_nonneg (x.1-a-d)]
  have h3 := (mul_le_mul_of_nonneg_left h2 hc.le).trans hcd
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h3) hm.le]

lemma nonpos (hf : ContDiff ℝ 2 f) (hd : 0 < d) (hc : 0 < C)
    (hcd : C*d^2 ≤ 1/4) (hb : ∃ B, ∀ x ∈ right a, f x ≤ B)
    (hz : ∀ x : Pt, x.1 = a → f x ≤ 0)
    (he : ∀ x ∈ right a, 0 < f x → -C*f x ≤ lap f x)
    {k : ℝ} (hk : 0 < k)
    (hfar : ∀ x ∈ right (a+d), 0 < f x → k*f x ≤ lap f x) :
    ∀ x ∈ right a, f x ≤ 0 := by
  intro y hy
  by_contra! hy'
  let m := sSup (f '' right a)
  have hm : BddAbove (f '' right a) := by
    obtain ⟨B,hB⟩ := hb
    exact ⟨B,by rintro _ ⟨x,hx,rfl⟩; exact hB _ hx⟩
  have hm' : ∀ x ∈ right a, f x ≤ m := fun x hx => le_csSup hm (mem_image_of_mem _ hx)
  have hp : 0 < m := hy'.trans_le (hm' y hy)
  have hs := near hf hp hd hc hcd hm' hz he
  have h3 : 3*m/4 < m := by linarith
  obtain ⟨p,hp',h⟩ : ∃ p ∈ right a, 3*m/4 < f p := by
    by_contra! hn
    exact h3.not_ge (csSup_le ⟨f y,mem_image_of_mem _ hy⟩
      (by rintro _ ⟨x,hx,rfl⟩; exact hn x hx))
  have he' : 0 < k*m/8 := by positivity
  obtain ⟨x,hx,hx',hl⟩ := approximate_max (closed_right a) hf.continuous.continuousOn hb
    (fun z hz' hn => hz z (le_antisymm (le_of_not_gt fun h => hn (in_right h)) hz'))
    hp' (by linarith) he'
  have hx0 : x ∈ right a := interior_subset hx
  have h1 : x ∈ right (a+d) := le_of_not_gt (fun h1 => by linarith [hs _ ⟨hx0,h1.le⟩])
  have h2 := hfar x h1 (by linarith)
  have hg : ContDiff ℝ 2 ((k*m/8) • rad2 p) := (c2 (smooth_rad2 p)).const_smul (k*m/8)
  have hh := lap_nonpos (f := f-(k*m/8) • rad2 p)
    (hf.continuous.continuousAt.sub hg.continuous.continuousAt) hl
  rw [lap_sub hf.contDiffAt hg.contDiffAt,lap_smul,Pi.smul_apply,smul_eq_mul,lap_rad2] at hh
  nlinarith [mul_lt_mul_of_pos_left (h.trans_le hx') hk]

end Narrow
end Tangential

