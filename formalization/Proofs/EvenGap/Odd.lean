module
public import Proofs.EvenGap.Uniform

/-! A periodic mode below the even threshold is odd if its eigenvalue is nonnegative. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Floquet Twist Data
open scoped InnerProductSpace

variable {c : Cells} {W g : Field} {T δ a : ℝ} {v : CField}

lemma int_zero : IntegerTwist 0 := ⟨0,by simp⟩

lemma odd (hw : Wave c.upper W T) (hi : Isolated c W T δ)
    (ha : 0 ≤ a) (hb : a < δ) (hr : ContDiff ℝ 2 g) (hp : Period g T)
    (hd : NormalDecay g) (he : ∀ p, lap g p = (2*c.U W p-a)*g p) :
    ∀ p, g (Ends.R T p) = -g p := by
  have hr' := rev_reg hr
  have h : Mode c W T a (g + rev g) := by
    refine ⟨hr.add hr',fun s z => by simp [rev,add_comm],?_,fun x => ?_⟩
    · ext ⟨s,z⟩
      have aux : g (s,-(z+T)) = g (s,-z) := by
        simpa using ((hp.fiber s) (-(z+T))).symm
      simp only [shift,Pi.add_apply,rev,aux,show g (s,z+T) = g (s,z) from hp.fiber s z]
    · rw [lap_add hr.contDiffAt hr'.contDiffAt,rev_lap hr,he,he]
      simp only [Cells.U,Pi.sub_apply,liftLine,hw.2.2.2.1 _ _,Pi.add_apply,rev]
      ring
  have hd' : NormalDecay (rev g) := by
    refine ⟨hr'.continuous,fun b hb => ?_⟩
    obtain ⟨C,hC,H⟩ := hd.2 b hb
    exact ⟨C,hC,fun i p => H i (p.1,-p.2)⟩
  have hh := hi ha hb h (hd.add hd')
  intro p
  have e : g (Ends.R T p) = g (p.1,-p.2) := by
    rw [Ends.R,sub_eq_neg_add]
    exact hp.fiber _ _
  rw [e]
  exact eq_neg_of_add_eq_zero_left (show g (p.1,-p.2)+g p = 0 by rw [add_comm]; exact congrFun hh _)

lemma odd_mode (hc : c.Lines) (hw : Wave c.upper W T) (hi : Isolated c W T δ)
    (ha : 0 ≤ a) (hb : a < δ) (h : TwistEquation T 0 (c.U W) a v) :
    ∀ p, v (Ends.R T p) = -v p := by
  obtain ⟨hr,ht,_,he,hg⟩ := equation_iff.mp h
  obtain ⟨dr,di⟩ := rapid_mode hc hw h
  have h1 := odd hw hi ha hb (cont_re hr) (cell_period int_zero ht _) dr.decay he
  have h2 := odd hw hi ha hb (cont_im hr) (cell_period int_zero ht _) di.decay hg
  exact fun p => Complex.ext (h1 p) (h2 p)

def Symmetric (T : ℝ) (v : CField) := ∀ p ∈ slab (T/2), v (Ends.R T p) = v p

lemma Symmetric.orthogonal {u : CField} {k : ℝ} {x y : Space T}
    (hs : Symmetric T u) (hu : Rep k x u) (hv : Rep k y v)
    (ho : ∀ p, v (Ends.R T p) = -v p) : ⟪y,x⟫_ℂ = 0 := by
  have h (z : ℂ) : (⟪y,z • x⟫_ℂ).re = 0 := by
    rw [hv.inner (hu.smul z)]
    have hd := dot_int hv.l2 (hu.smul z).l2
    have hi := Ends.slab_integral (l:=T/2) (f:=dot v (z • u)) (by rwa [mul_div_cancel₀ _ two_ne_zero])
    rw [mul_div_cancel₀ _ two_ne_zero] at hi
    rw [hi]
    apply integral_eq_zero_of_ae
    filter_upwards [Ends.slab_mem (T/2)] with p hp
    simp [dot_apply,ho p,Pi.smul_apply,hs p hp]
    abel
  have hz := h Complex.I
  rw [inner_smul_right] at hz
  exact Complex.ext (by simpa using h 1) (by simpa only [Complex.I_mul_re,neg_eq_zero,Complex.zero_im] using hz)

end Tangential.EvenGap

