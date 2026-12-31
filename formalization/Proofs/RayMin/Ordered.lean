module
public import Proofs.RayMin.Advance

/-! The first n+1 modes, with both bounds at the last minimum and multiplicity retained. -/
@[expose] public noncomputable section
namespace Tangential.RayMin
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {J : E →L[ℝ] F} {x : E} {a : ℝ} {n d : ℕ}

variable {X : Fin n → E} {l : Fin n → ℝ}


lemma cancel (J : E →L[ℝ] F) (X : Fin n → E) (hn : n < d) (Y : Fin d → E) :
    ∃ z : Fin d → ℝ, z ≠ 0 ∧ part Y z ∈ rest J X := by
  obtain ⟨z,hz,he⟩ := excess_coordinates (ι:=Fin n) d (by simpa using hn)
    (fun i j => ⟪J (X j),J (Y i)⟫)
  exact ⟨z,hz,mem.mpr fun j => by
    simpa only [part,map_sum,map_smul,inner_sum,real_inner_smul_right] using he j⟩

lemma available (J : E →L[ℝ] F) (X : Fin n → E) (hn : n < d)
    (h : Directions ℝ (fun v => 0 < ‖J v‖^2) d) :
    ∃ x ∈ rest J X, J x ≠ 0 := by
  obtain ⟨Y,hY⟩ := h
  obtain ⟨z,hz,he⟩ := cancel J X hn Y
  exact ⟨_,he,fun ha => (hY z hz).ne' (by change ‖J (part Y z)‖^2 = 0; simp [ha])⟩

structure Row (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] F)
    (X : Fin (n+1) → E) (l : Fin (n+1) → ℝ) : Prop extends Frame B J X l where
  top : ∀ i, l i ≤ l 0
  lower : ∀ x ∈ rest J (fun i : Fin n => X i.succ), l 0 * ‖J x‖^2 ≤ B x x

variable [CompleteSpace E] (b : CompactForm B J)
include b

lemma build (hn : n < d) (h : Directions ℝ (fun v => 0 < ‖J v‖^2) d)
    (p : Frame B J X l) : ∃ V L, Row (n:=n) B J V L := by
  obtain ⟨x,hx,hn⟩ := available J X hn h
  let : CompleteSpace (rest J X) := (closed J X).completeSpace_coe
  obtain ⟨a,v,hv,hu,he,hl⟩ := b.first (rest J X) hx hn
  have ht := p.extend b.symm hv he
  refine ⟨Fin.cons v X,Fin.cons a l,p.add hv hu ht hl,fun i => ?_,?_⟩
  · cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact p.le hv hu ht i
  simpa only [Fin.cons_zero,Fin.cons_succ] using hl

lemma frame (hn : n ≤ d) (h : Directions ℝ (fun v => 0 < ‖J v‖^2) d) :
    ∃ V L, Frame (n:=n) B J V L := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨_,_,p⟩ := ih (by omega)
    obtain ⟨V,L,hp⟩ := build b hn h p
    exact ⟨V,L,hp.toFrame⟩

theorem row (h : Directions ℝ (fun v => 0 < ‖J v‖^2) (n+1)) :
    ∃ V L, Row (n:=n) B J V L := by
  obtain ⟨_,_,p⟩ := frame b (Nat.le_succ n) h
  exact build b (Nat.lt_succ_self n) h p

end Tangential.RayMin
