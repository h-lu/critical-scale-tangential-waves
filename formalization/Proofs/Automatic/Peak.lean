module
public import Proofs.Automatic.Core

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {A : ℝ → Field} {a C : ℝ}

structure Peak (g : Geometry) (A : ℝ → Field) (a C : ℝ) where
  h : ℝ
  u : Field
  sel : Selected g A h a C
  sol : g.Solution h u
  ne : ¬g.equal u (A h)

namespace Peak
variable (b : Peak g A a C)

def M := g.supNorm (A b.h - b.u)
def m := g.supNorm (deficit A b.h b.u)
def p := A b.h - g.p
def r := Real.sqrt (b.h^3/b.M)
def w := b.M⁻¹ • (A b.h - b.u)
def P := (2/b.M) • b.p

include b
lemma geo : g.Admissible := b.sel.geo
lemma dom : Domain g.Ω := b.sel.dom
lemma hp : 0 < b.h := b.sol.1
lemma ap : 0 < a := b.sel.pos
lemma cp : 0 < C := b.sel.cpos

lemma ordered (x : Pt) (hx : x ∈ g.closed) : 0 < A b.h x - b.u x :=
  by
    have he := (lt_div_iff₀ b.hp).mp ((b.sel.strict b.sol).resolve_left b.ne x hx)
    rwa [zero_mul] at he

lemma gap (x : Pt) (hx : x ∈ g.closed) : a*b.h ≤ b.p x := b.sel.bh x hx
lemma diff (x : Pt) (hx : x ∈ g.closed) : |b.p x - (|g.q x|)| ≤ C*b.h := by
  have h := b.sel.size _ hx
  rwa [Pi.sub_apply,Geometry.m,sub_add_eq_sub_sub] at h

lemma data :
    ∃ x ∈ g.closed, deficit A b.h b.u x = b.m ∧ A b.h x - b.u x = b.M ∧
      ∀ y ∈ g.closed, A b.h y - b.u y ≤ b.M := by
  obtain ⟨x,hx,he,hm⟩ := Decay.max_deficit b.sel.toPositive b.sol
  have hl (y : Pt) (hy : y ∈ g.closed) : A b.h y - b.u y ≤ A b.h x - b.u x :=
    (div_le_div_iff_of_pos_right b.hp).mp (hm y hy)
  have hmax : IsGreatest ((fun z => |(A b.h-b.u) z|) '' g.closed) (A b.h x-b.u x) := by
    refine ⟨⟨x,hx,abs_of_pos (b.ordered _ hx)⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (abs_of_pos (b.ordered y hy)).trans_le (hl y hy)
  exact ⟨x,hx,he,hmax.csSup_eq.symm,fun y hy => (hl y hy).trans_eq hmax.csSup_eq.symm⟩

lemma mp : 0 < b.M := by
  obtain ⟨x,hx,_,hh,_⟩ := b.data
  exact (b.ordered _ hx).trans_eq hh

lemma ratio : b.M / b.h = b.m := by
  obtain ⟨x,_,hm,he,_⟩ := b.data
  rw [← he]
  exact hm

lemma rp : 0 < b.r := Real.sqrt_pos.mpr (div_pos (pow_pos b.hp _) b.mp)
lemma r_sq : b.r^2 = b.h^3/b.M := Real.sq_sqrt (div_pos (pow_pos b.hp _) b.mp).le

lemma w_val (x : Pt) : b.w x = (A b.h x - b.u x)/b.M := by rw [div_eq_inv_mul];rfl
lemma p_val (x : Pt) : b.P x = 2*b.p x/b.M := by rw [div_eq_mul_inv,mul_right_comm];rfl

lemma top : ∃ x ∈ g.closed, b.w x = 1 := by
  obtain ⟨x,hx,_,he,_⟩ := b.data
  exact ⟨x,hx,by rw [b.w_val,he,div_self b.mp.ne']⟩

lemma unit (x : Pt) (hx : x ∈ g.closed) : b.w x ≤ 1 := by
  obtain ⟨_,_,_,_,hh⟩ := b.data
  rw [b.w_val,div_le_one b.mp]
  exact hh x hx

lemma pos (x : Pt) (hx : x ∈ g.closed) : 0 < b.w x := by
  rw [b.w_val]
  exact div_pos (b.ordered _ hx) b.mp

lemma smooth : ContDiffOn ℝ ∞ b.w g.closed :=
  ((b.sel.sol.smooth b.geo).sub (b.sol.smooth b.geo)).const_smul b.M⁻¹

lemma ps : ContDiffOn ℝ ∞ b.p g.closed := (b.sel.sol.smooth b.geo).sub b.geo.smooth_p

end Peak

end Tangential.Wall.Automatic
