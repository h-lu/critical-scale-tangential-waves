module
public import Proofs.PowerRank.Cells

/-! The two half-periods in every selected period give disjoint scalar trial directions. -/
@[expose] public noncomputable section
namespace Tangential.PowerRank
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm PowerTrial
open Module PowerSpace

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

variable {X : Field} {t δ x y z T : ℝ} {E : Submodule ℝ PowerForm.D}

variable {i j : ℤ} {s : Finset ℤ} {l : ℝ}


def piece (c : Cells) (x T : ℝ) (s : Finset ℤ) (n : ↥s × Fin 2) : Set ℝ :=
  let z := n.1.val • T
  ![Ioo (point c x z) (point c x (T/2+z)),Ioo (point c x (T/2+z)) (point c x (T+z))] n.2

lemma portion (hc : c.Lines) (ht : 0 < T) (n : ↥s × Fin 2) :
    piece c x T s n ⊆ block c x T n.1.val := by
  rcases n with ⟨i,j⟩
  have h₁ := point_mono hc x (lt_add_of_pos_left (i.val • T) (half_pos ht))
  have h₂ := point_mono hc x (add_lt_add_left (half_lt_self ht) (i.val • T))
  fin_cases j
  · exact fun _ h => ⟨h.1,h.2.trans h₂⟩
  exact fun _ h => ⟨h₁.trans h.1,h.2⟩

lemma separate_pieces (hc : c.Lines) (ht : 0 < T) (n m : ↥s × Fin 2) (h : n ≠ m) :
    Disjoint (piece c x T s n) (piece c x T s m) := by
  rw [disjoint_left]
  rintro z hn hm
  have he : n.1 = m.1 :=
    Subtype.ext (unique_block hc ht (portion hc ht n hn) (portion hc ht m hm))
  rcases n with ⟨i,a⟩
  rcases m with ⟨j,b⟩
  change i = j at he
  subst j
  fin_cases a <;> fin_cases b
  · exact h rfl
  · exact hn.2.not_ge hm.1.le
  · exact hm.2.not_ge hn.1.le
  exact h rfl

lemma wave_trials (e : Model c W R ρ k d) (hw : PositiveCell c.upper W) (hv : Varies W)
    (hx : W = shift X x) (hT : Wave c.upper X T) (hk : k < b) (s : Finset ℤ) :
    Rich e b (unionBand c x T s) (Fintype.card (↥s × Fin 2)) := by
  have hc := e.planar.1
  have ht := hT.2.1
  have h := translation hc hw hv e.axis
  have hs : Simple (proj R (dy (c.normalized W))) := fun _ => h.simple
  refine assemble e hw h hk (J:=piece c x T s)
    (fun n => (portion hc ht n).trans (whole_block hc ht n.1.property))
    (separate_pieces hc ht) ?_
  rintro ⟨i,j⟩ ε hε
  have hd := hT.1.1.1.differentiable (by decide)
  have hp := (hT.2.2.1.dy hd).smul_int i.val
  have hz (y : ℝ) (hy : ∀ a, dy X (a,y) = 0) (a : ℝ) : dy X (a,y+i.val • T) = 0 :=
    (congrFun hp (a,y)).trans (hy a)
  have h₁ := hz 0 (hT.2.2.2.1.dy_zero hd)
  simp only [zero_add] at h₁
  have h₂ := hz (T/2) hT.dy_half
  have h₃ := hz T (fun a => by
    simpa only [shift,zero_add] using (congrFun (hT.2.2.1.dy hd) (a,0)).trans
      (hT.2.2.2.1.dy_zero hd a))
  fin_cases j
  · exact PowerTrial.finite (profile h) hs (turned hc hw hT.1 hx h₁)
      (turned hc hw hT.1 hx h₂) (point_mono hc x (lt_add_of_pos_left _ (half_pos ht))) hε
  exact PowerTrial.finite (profile h) hs (turned hc hw hT.1 hx h₂)
    (turned hc hw hT.1 hx h₃) (point_mono hc x (add_lt_add_left (half_lt_self ht) _)) hε

end Tangential.PowerRank
