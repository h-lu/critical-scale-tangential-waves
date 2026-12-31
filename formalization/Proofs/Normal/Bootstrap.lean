module
public import Proofs.Normal.Boundary

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {O : Set Pt} {n : ℕ} {f g a : Field}

lemma Horizontal.increase {hO : IsOpen O} (hf : Horizontal O n f)
    (hg : Horizontal O n g) (hw : W (side_open hO) (0,1) f g) :
    Horizontal O (n+1) f := by
  intro i
  induction i generalizing f g with
  | zero =>
    refine ⟨?_,hf.base.2⟩
    have hd (z) (hz : z ∈ rim O) :=
      rim_deriv (hO:=hO) hf.cont hf.next.cont hg.cont (hf.weak hO) hw hz
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin (unique_rim hO)]
    exact ⟨fun z hz => (hd z hz).differentiableWithinAt,by simp,
      (pairD_smooth hf.next.base.1 hg.base.1).congr
        (fun z hz => (hd z hz).fderivWithin (unique_rim hO z hz))⟩
  | succ i ih =>
    exact ih hf.next hg.next (weak_commute (hf.weak hO) (hg.weak hO) hw)

def vertical (a f g : Field) : Field := (g + a * dx f) * (1+a*a)⁻¹
def along (a f g : Field) : Field := dx f - a * vertical a f g

lemma Horizontal.vertical (h : Horizontal O n f) (k : Horizontal O n g)
    (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a (rim O)) :
    Horizontal O n (Flat.vertical a f g) := by
  have hd : ContDiffOn ℝ ∞ (1+a*a)⁻¹ (rim O) := by
    apply ((contDiffOn_const (c:=(1:ℝ))).add (ha.mul ha)).inv
    intro p _
    change 1+a p*a p ≠ 0
    nlinarith [sq_nonneg (a p)]
  exact (k.add ((horiz_of_smooth hO ha).mul h.next hO) hO).mul (horiz_of_smooth hO hd) hO

lemma Horizontal.along (h : Horizontal O n f) (k : Horizontal O n g)
    (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a (rim O)) :
    Horizontal O n (Flat.along a f g) :=
  h.next.sub ((horiz_of_smooth hO ha).mul (h.vertical k hO ha) hO) hO

/-- Local dependence of the source on the unknown. -/
def SmoothLoad (O : Set Pt) (G : Field → Field) :=
  ∀ {n : ℕ} {u : Field}, Horizontal O n u → Horizontal O n (G u)

lemma polynomial_load (hO : IsOpen O) {b c d : Field}
    (hb : ContDiffOn ℝ ∞ b (rim O)) (hc : ContDiffOn ℝ ∞ c (rim O))
    (hd : ContDiffOn ℝ ∞ d (rim O)) :
    SmoothLoad O (fun u => b+c*u+d*(u*u)) := by
  intro n u h
  have h₀ : Horizontal O n b := horiz_of_smooth hO hb
  have h₁ : Horizontal O n c := horiz_of_smooth hO hc
  have h₂ : Horizontal O n d := horiz_of_smooth hO hd
  exact (h₀.add (h₁.mul h hO) hO).add (h₂.mul (h.mul h hO) hO) hO

structure FirstOrder (O : Set Pt) (hO : IsOpen O) (a f g : Field) (G : Field → Field) : Prop where
  coeff : ContDiffOn ℝ ∞ a (rim O)
  load : SmoothLoad O G
  start : Horizontal O 0 f
  flux : Horizontal O 0 g
  wf : W (side_open hO) (0,1) f (vertical a f g)
  wg : W (side_open hO) (0,1) g (f - G f - dx (along a f g))

namespace FirstOrder
variable {G : Field → Field} {hO : IsOpen O} (h : FirstOrder O hO a f g G)
include h

lemma upgrade (n : ℕ) : Horizontal O n f ∧ Horizontal O n g := by
  induction n with
  | zero => exact ⟨h.start,h.flux⟩
  | succ n ih =>
    obtain ⟨hf,hg⟩ := ih
    exact ⟨hf.increase (hO:=hO) (hf.vertical hg hO h.coeff) h.wf,
      hg.increase (hO:=hO) ((hf.sub (h.load hf) hO).sub (hf.along hg hO h.coeff).next hO) h.wg⟩

lemma smooth : ContDiffOn ℝ ∞ f (rim O) := contDiffOn_infty.mpr fun n => (h.upgrade n).1.base.1
lemma flux_smooth : ContDiffOn ℝ ∞ g (rim O) := contDiffOn_infty.mpr fun n => (h.upgrade n).2.base.1
lemma derivative {p : Pt} (hp : p ∈ rim O) :
    HasFDerivWithinAt f (pairD (dx f) (vertical a f g) p) (rim O) p :=
  rim_deriv (hO:=hO) h.start.cont h.start.next.cont (h.start.vertical h.flux hO h.coeff).cont
    (h.start.weak hO) h.wf hp

end FirstOrder

end Tangential.Wall.Flat
