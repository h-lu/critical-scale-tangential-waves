module
public import Proofs.CylSpectrum.Ordered

/-! A criterion for a cylinder with arbitrary smooth confining potential.
The permitted metric size is independent of the period and the offset. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Galerkin CylStrip CylPatch CylBase Set Real
open scoped ContDiff

variable {c : Cells} {T a b r L : ℝ} {M V u : Field}

def SmallMetric (M : Field) (r : ℝ) :=
  (∀ x, 0 < M x) ∧ (∀ x, |M x - 1| ≤ r) ∧ (∀ x, |(M x)⁻¹ - 1| ≤ r) ∧
    (∀ x, |dx M x| ≤ r) ∧ (∀ x, |dy M⁻¹ x| ≤ r)

def Confines (c : Cells) (M V : Field) (a b L : ℝ) :=
  ∀ x, M x * (V x + L) ∈ Icc (1 + a * c.upper x.1) (b * c.upper x.1)

lemma reciprocal (h : Smooth T u) (hn : ∀ x, u x ≠ 0) : Smooth T u⁻¹ :=
  ⟨h.reg.inv hn,by funext p; exact congrArg Inv.inv (congrFun h.per p)⟩

lemma pack (h : Smooth T u) (hr : 0 ≤ r) (hb : ∀ x, |u x| ≤ r) :
    ∃ v : SupField, (v:Field) = u ∧ ‖v‖ ≤ r := by
  have hn (p : Pt) : ‖u p‖ ≤ r := (Real.norm_eq_abs _).trans_le (hb p)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup u h.reg.continuous r hn,
    rfl,(BoundedContinuousFunction.norm_le hr).mpr hn⟩

lemma load (hc : c.Lines) (ha : 0 < a) (hb : 0 < b) (hM : Smooth T M) (hV : Smooth T V)
    (h : Confines c M V a b L) :
    ∃ m : SupField, Smooth T (m:Field) ∧ ‖m‖ ≤ b+2 ∧
      ∀ p, 2 * c.upper p.1 + m p * c.upper p.1 = M p * (V p + L) := by
  let f := M * (V + fun _ => L) * (liftLine c.upper)⁻¹ - fun _ => (2:ℝ)
  have hs : Smooth T f :=
    Smooth_sub ((hM.mul (Smooth_add hV ⟨contDiff_const,rfl⟩)).mul
      (reciprocal (upper hc _) (fun p => (hc.isUpper.pos p.1).ne'))) ⟨contDiff_const,rfl⟩
  have he (p : Pt) : 2 * c.upper p.1 + f p * c.upper p.1 = M p * (V p + L) := by
    simp only [f,Pi.mul_apply,Pi.add_apply,Pi.inv_apply,Pi.sub_apply,liftLine]
    field_simp [(hc.isUpper.pos p.1).ne']
    ring
  have hf (p : Pt) : |f p| ≤ b+2 := by
    have hu := hc.isUpper.pos p.1
    have hh := h p
    rw [mem_Icc,← he] at hh
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ hu <;>
      linarith only [hh.1,hh.2,hu,mul_pos ha hu,mul_pos hb hu]
  obtain ⟨m,hm,hn⟩ := pack hs (by positivity) hf
  exact ⟨m,hm.symm ▸ hs,hn,by rw [hm]; exact he⟩

theorem exists_system (hc : c.Lines) (ht : 0 < T) (hM : Smooth T M) (hV : Smooth T V)
    (ha : 0 < a) (hb : 0 < b) (h : Confines c M V a b L)
    (hm : SmallMetric M r) (hr : (1+(b+2)*a⁻¹)*(16*r) < 1) :
    ∃ d : System c T M V, d.offset = L := by
  obtain ⟨hp,h₁,h₂,h₃,h₄⟩ := hm
  have hr' := (abs_nonneg _).trans (h₁ 0)
  have hs := reciprocal hM fun x => (hp x).ne'
  have ho : Smooth T 1 := ⟨contDiff_const,rfl⟩
  obtain ⟨d,hd,nd⟩ := pack (Smooth_sub hM ho) hr' h₁
  obtain ⟨e,he,ne⟩ := pack (Smooth_sub hs ho) hr' h₂
  obtain ⟨j,hj,nj⟩ := pack hM.first hr' h₃
  obtain ⟨k,hk,nk⟩ := pack hs.second hr' h₄
  obtain ⟨m,sm,nm,hm⟩ := load hc ha hb hM hV h
  obtain ⟨f⟩ := frame hc ht
  have hn : 16*r < 1 := by
    exact lt_of_le_of_lt (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity))) hr
  let q : Coeff T := ⟨d,e,j,k,m,r,hd.symm ▸ Smooth_sub hM ho,he.symm ▸ Smooth_sub hs ho,
    hj.symm ▸ hM.first,hk.symm ▸ hs.second,sm,nd,ne,nj,nk,hn⟩
  have hl : lower c a m := fun p => (h p).1.trans_eq (hm p).symm
  refine ⟨⟨f,q,L,hp,?_,?_,hj,hk,hm,fun p => ?_,op_unit f ha hl nm nd ne nj nk hr⟩,rfl⟩
  · intro p
    change 1+d p = M p
    rw [congrFun hd p,Pi.sub_apply,Pi.one_apply]
    ring
  · intro p
    change 1+e p = (M p)⁻¹
    rw [congrFun he p,Pi.sub_apply,Pi.one_apply,Pi.inv_apply]
    ring
  exact (le_add_of_nonneg_right (mul_pos ha (hc.isUpper.pos p.1)).le).trans (h p).1

end Tangential.CylForm
