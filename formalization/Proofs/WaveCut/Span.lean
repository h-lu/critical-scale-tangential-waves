module
public import Proofs.WaveCut.Directions
public import Proofs.LevelPower.Span

/-! Simultaneous smooth spanning families for low levels with all multiplicities. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


open Wall

lemma jet_sum {ι : Type*} (s : Finset ι) (u : ι → Field) (z : ι → ℝ)
    (hu : ∀ i, Differentiable ℝ (u i)) :
    jet (∑ i ∈ s, z i • u i) = ∑ i ∈ s, z i • jet (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jet_zero]
  | @insert i s hi ih =>
    have ht : Differentiable ℝ (∑ j ∈ s, z j • u j) := by
      rw [show (∑ j ∈ s, z j • u j) = fun p => ∑ j ∈ s, z j • u j p by ext; simp]
      exact Differentiable.fun_sum fun j _ => (hu j).const_smul (z j)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,jet_add ((hu i).const_smul _) ht,jet_smul,ih]

lemma cylinder_span {S : CylForm.System c T M V} (w : S.Resolution)
    (hl : w.l i < l) :
    ∃ F : Fin (i+1) → Field, (∀ j, Smooth T (F j)) ∧
      ∀ z : Fin (i+1) → ℝ, z ≠ 0 → Smooth T (∑ j, z j • F j) ∧
        BelowC T M V l (jet (∑ j, z j • F j)) := by
  refine ⟨fun j => w.vec j.val,fun j => w.smooth _,fun z hz => ⟨?_,?_⟩⟩
  · have he := CylLow.Span.smooth w Fin.val z
    rwa [CylLow.Span.val] at he
  rw [jet_sum _ _ _ (fun j => (w.smooth _).diff)]
  exact w.below_sum Fin.val_injective
    (fun j => (w.mono (Nat.le_of_lt_succ j.isLt)).trans_lt hl) hz

lemma below_rep {U : Wall.System g h u} {X : graph g.Ω} {v w : Jet}
    (hv : Rep X v) (hw : Rep X w) (hl : g.BelowLevel h u l v) :
    g.BelowLevel h u l w := by
  have he : g.mass v = g.mass w := hv.mass.symm.trans hw.mass
  have hq := (U.diagonal hv).symm.trans (U.diagonal hw)
  rw [he] at hq
  exact ⟨hw.form,he ▸ hl.2.1,by rw [← add_right_cancel hq,← he]; exact hl.2.2⟩

lemma domain_span {U : Wall.System g h u} (w : U.Resolution) (hl : w.l i < l) :
    ∃ F : Fin (i+1) → Field, ∀ z : Fin (i+1) → ℝ, z ≠ 0 →
      ContDiffOn ℝ ∞ (∑ j, z j • F j) g.Ω ∧ g.BelowLevel h u l (jet (∑ j, z j • F j)) := by
  choose F hr hs using fun j : Fin (i+1) => LevelPower.eigen_smooth (w.eigen j.val)
  refine ⟨F,fun z hz => ?_⟩
  have hd : ContDiffOn ℝ ∞ (∑ j, z j • F j) g.Ω := by
    rw [show (∑ j, z j • F j) = fun x => ∑ j, z j • F j x by ext; simp]
    exact ContDiffOn.sum fun j _ => ((hs j).mono subset_closure).const_smul (z j)
  have hh : Rep (LevelPower.span w z) (∑ j, z j • jet (F j)) :=
    by unfold LevelPower.span System.Resolution.combine; exact Rep.sum _ fun j _ => (hr j).smul (z j)
  have hp : Rep (LevelPower.span w z) (∑ j, z j • rep (w.vec j.val)) :=
    by unfold LevelPower.span System.Resolution.combine; exact Rep.sum _ fun j _ => (represents (w.vec j.val)).smul (z j)
  refine ⟨hd,below_rep (U:=U) hp (rep_jet U.dom.opened (hd.of_le (by simp)) ?_)
    (w.below_sum Fin.val_injective (fun j => (w.mono
      (Nat.le_of_lt_succ j.isLt)).trans_lt hl) hz)⟩
  simpa only [Prod.fst_sum,Prod.smul_fst,jet] using hh.val

end Tangential.WaveCut
