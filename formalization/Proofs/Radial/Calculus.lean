module
public import Proofs.Radial.Axis

/-! Γ as a derivation of the algebra of smooth even fields. All identities
hold also on the axis by continuity. -/
public noncomputable section
namespace Tangential
open Filter Set
open scoped ContDiff Topology
variable {f g : Field}

lemma off_axis_eq (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x : Pt, x.1 ≠ 0 → f x = g x) : f = g := by
  funext x
  obtain ⟨s,z⟩ := x
  by_cases hs : s = 0
  · subst s
    have h : EqOn (fun t => f (t,z)) (fun t => g (t,z)) (Ioi 0) :=
      fun _ ht => he _ (mem_Ioi.mp ht).ne'
    exact h.closure (hf.comp (continuous_id.prodMk continuous_const))
      (hg.comp (continuous_id.prodMk continuous_const)) (by rw [closure_Ioi]; exact self_mem_Ici)
  exact he _ hs

lemma axial_fst_sq : Axial (fun x => x.1^2) :=
  ⟨contDiff_fst.pow 2,by simp⟩
lemma axial_const (a : ℝ) : Axial (fun _ => a) := ⟨contDiff_const,fun _ _ => rfl⟩

lemma radial_constant (a : ℝ) : radial (fun _ => a) = 0 := by
  ext x
  simp [radial,Gamma]
lemma radial_fst_sq : radial (fun x => x.1^2) = fun _ => -2 := by
  apply off_axis_eq axial_fst_sq.next.smooth.continuous continuous_const
  intro x hx
  rw [radial_of_ne _ hx]
  change -deriv (fun t => t^2) x.1 / x.1 = -2
  rw [((hasDerivAt_id' x.1).fun_pow 2).deriv]
  norm_num
  field_simp

lemma smooth_lap (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  (dx_smooth (dx_smooth h)).add (dy_smooth (dy_smooth h))

lemma Axial.laplacian (h : Axial f) : Axial (lap f) := by
  refine ⟨smooth_lap h.smooth,fun s z => ?_⟩
  have he : affineX f (-1) 0 = f := by ext x; simp [affineX,h.even]
  have hh := lap_affineX (c2 h.smooth) (by norm_num : (-1:ℝ)^2 = 1) 0 (s,z)
  simpa [he] using hh.symm

lemma radial_add (h : Axial f) (k : Axial g) : radial (f+g) = radial f + radial g := by
  apply off_axis_eq (h.add k).next.smooth.continuous (h.next.add k.next).smooth.continuous
  intro x hx
  rw [radial_of_ne _ hx,dx_add h.diff k.diff,Pi.add_apply,Pi.add_apply,radial_of_ne _ hx,
    radial_of_ne _ hx]
  ring

lemma radial_sub (h : Axial f) (k : Axial g) : radial (f-g) = radial f - radial g := by
  apply off_axis_eq (h.sub k).next.smooth.continuous (h.next.sub k.next).smooth.continuous
  intro x hx
  rw [radial_of_ne _ hx,dx_sub h.diff k.diff,Pi.sub_apply,Pi.sub_apply,radial_of_ne _ hx,
    radial_of_ne _ hx]
  ring

lemma radial_smul (h : Axial f) (a : ℝ) : radial (a • f) = a • radial f := by
  apply off_axis_eq (h.smul a).next.smooth.continuous (h.next.smul a).smooth.continuous
  intro x hx
  rw [radial_of_ne _ hx,dx_smul,Pi.smul_apply,Pi.smul_apply,radial_of_ne _ hx]
  simp only [smul_eq_mul]
  ring

lemma radial_neg (h : Axial f) : radial (-f) = -radial f := by
  simpa using radial_smul h (-1)

lemma radial_mul (h : Axial f) (k : Axial g) :
    radial (f*g) = radial f*g + f*radial g := by
  apply off_axis_eq (h.mul k).next.smooth.continuous
    ((h.next.mul k).add (h.mul k.next)).smooth.continuous
  intro x hx
  rw [radial_of_ne _ hx,dx_mul h.diff k.diff]
  simp only [Pi.add_apply,Pi.mul_apply,radial_of_ne _ hx]
  ring

lemma coord_radial (h : Axial f) : (Prod.fst : Field)*radial f = -dx f :=
  funext h.coord

lemma radial_dy (h : Axial f) : radial (dy f) = dy (radial f) := by
  apply off_axis_eq h.dy.next.smooth.continuous h.next.dy.smooth.continuous
  intro x hx
  apply mul_left_cancel₀ hx
  rw [h.dy.coord,commute (c2 h.smooth)]
  have hh := congrArg dy (coord_radial h)
  rw [dy_mul differentiable_fst h.next.diff,show dy Prod.fst = 0 by ext; simp [dy],
    zero_mul,zero_add,show dy (-dx f) = -dy (dx f) from funext fun _ => deriv.neg] at hh
  exact (congrFun hh x).symm

lemma radial_lap (h : Axial f) : radial (lap f) = lap (radial f) - (2:ℝ) • radial (radial f) := by
  apply off_axis_eq h.laplacian.next.smooth.continuous
    (h.next.laplacian.sub (h.next.next.smul _)).smooth.continuous
  intro x hx
  apply mul_left_cancel₀ hx
  rw [h.laplacian.coord,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
    mul_left_comm _ (2:ℝ),h.next.coord,← lap_dx h.smooth]
  have hh := congrArg (fun F => lap F x) (coord_radial h)
  simp only [lap_mul (show ContDiff ℝ 2 (Prod.fst : Field) from contDiff_fst) (c2 h.next.smooth),
    lap_neg,Pi.neg_apply,show lap Prod.fst x = 0 by simp [lap,dx,dy],
    show dx Prod.fst x = 1 by simp [dx],show dy Prod.fst x = 0 by simp [dy]] at hh
  linarith

end Tangential

