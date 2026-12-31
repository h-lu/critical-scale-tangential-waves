module
public import Proofs.Twist.Null

/-! One complex orthogonality condition imposes a real moment on each
coordinate. This dimension argument does not use a boundary condition. -/
public noncomputable section
namespace Tangential.Twist
open Floquet Set MeasureTheory
open scoped InnerProductSpace
variable {T β k : ℝ} {u : Field} {v : CField} {x y : Space T} {d : ℕ} {ι : Type*}

lemma moment (hx : Rep k x v) (hy : Rep k y (realField u)) (ho : ⟪y,x⟫_ℂ = 0) :
    pair (some T) (Complex.re ∘ v) u = 0 ∧ pair (some T) (Complex.im ∘ v) u = 0 := by
  have hh : ⟪x,y⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have h1 := hx.inner hy
  have h2 := hx.inner (hy.smul Complex.I)
  have he (f : Field) : pair (some T) f 0 = 0 := by rw [pair_comm,pair_zero]
  rw [integral_dot hx.l2 hy.l2,real_re,real_im,he,add_zero,hh,Complex.zero_re] at h1
  rw [integral_dot hx.l2 (hy.smul Complex.I).l2,re_smul,im_smul,real_re,real_im,
    inner_smul_right,hh] at h2
  exact ⟨h1.symm,by simpa [he] using h2.symm⟩

lemma avoid [Fintype ι] (hd : Fintype.card ι < d) (v : Fin d → CJet) (g : ι → Field)
    (hv : ∀ i, CL2 T (v i).1) (hg : ∀ i, L2Cell (some T) (g i)) :
    ∃ z : Fin d → ℂ, z ≠ 0 ∧ ∀ t,
      pair (some T) (reJet (∑ i, z i • v i)).1 (g t) = 0 ∧
      pair (some T) (imJet (∑ i, z i • v i)).1 (g t) = 0 := by
  choose x hx using fun i => represented 0 (hv i)
  choose y hy using fun t => represented 0 (show CL2 T (realField (g t)) from (hg t).ofReal)
  obtain ⟨z,hz,he⟩ := excess hd (fun i t => ⟪y t,x i⟫_ℂ)
  have hh : Rep 0 (∑ i, z i • x i) (∑ i, z i • v i).1 := by
    rw [fst_sum]
    exact Rep.sum _ fun i _ => (hx i).smul _
  exact ⟨z,hz,fun t => moment hh (hy t) (by simp only [inner_sum,inner_smul_right,he t])⟩

lemma cell_period (hb : IntegerTwist β) (h : Twisted T β v) (L : ℂ → ℝ) :
    Period (L ∘ v) T := by
  ext p
  simp only [shift,Function.comp_apply,h _ _,integer_iff.mp hb,one_mul]

lemma integer_form {f : CJet} (hb : IntegerTwist β) (h : TwistDomain T β f) :
    CellForm (some T) (reJet f) ∧ CellForm (some T) (imJet f) :=
  ⟨⟨h.real.1,h.real.2,h.1,cell_period hb h.2.1 Complex.re,cell_period hb h.2.2.1 Complex.re,
    cell_period hb h.2.2.2.1 Complex.re⟩,⟨h.imag.1,h.imag.2,h.1,cell_period hb h.2.1 Complex.im,
    cell_period hb h.2.2.1 Complex.im,cell_period hb h.2.2.2.1 Complex.im⟩⟩

lemma integer_no_two {c : Cells} {W : Field} (hc : c.Lines) (hw : Variational c.upper T W)
    (hb : IntegerTwist β) : ¬ Directions ℂ (twistBelow T β (c.U W) 0) 2 := by
  intro hd
  obtain ⟨v,hv,hv'⟩ := Floquet.basis hd
  obtain ⟨z,hz,he⟩ := avoid (ι:=Fin 1) (by simp) v (fun _ => W*W)
    (fun i => (hv i).1.l2) (fun _ => (hw.norms hc).2)
  have hh := hv' z hz
  obtain ⟨hr,hi⟩ := integer_form hb hh.1
  have aux (f : Jet) (hf : CellForm (some T) f) (hm : pair (some T) f.1 (W*W) = 0) :
      0 ≤ cellQ (some T) (c.U W) f := by
    have hn := hw.second f hf
    rw [hm,zero_pow (by decide : 2 ≠ 0),add_zero] at hn
    exact nonneg_of_mul_nonneg_right hn hw.pos
  exact hh.2.2.not_ge (by rw [zero_mul]; exact add_nonneg (aux _ hr (he 0).1) (aux _ hi (he 0).2))

lemma integer_negative {c : Cells} {W : Field} {F : ℝ → Field} {P : Line}
    (h : ValleyPath c F P) (hw : Wave c.upper W T) (hb : IntegerTwist β) :
    Count ℂ (twistBelow T β (c.U W) 0) 1 := by
  obtain ⟨r⟩ := resolution h.lines hw.1 hw.2.1 hw.2.2.1 β
  exact ⟨(r.below_iff 0).mpr (first_negative h.lines hw hb r),integer_no_two h.lines (h.minimizer hw) hb⟩

end Tangential.Twist
