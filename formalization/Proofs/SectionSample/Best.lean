module
public import Proofs.SectionJets.Continuity

/-! Choice of a frozen profile and positive direction by the best finite accuracy available. -/
@[expose] public noncomputable section
namespace Tangential.SectionSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation SectionJets SmoothLimit

variable {c : Cells} {U W : Field} {k m : ℕ}

def Close (U W : Field) (k : ℕ) :=
  ∀ p : Pt, ‖p‖ ≤ (k:ℝ) → |U p-W p| ≤ 1 / ((k:ℝ)+1)

lemma Close.mono (h : Close U W m) (hkm : k ≤ m) : Close U W k := by
  have he : (k:ℝ) ≤ m := by exact_mod_cast hkm
  exact fun p hp => (h p (hp.trans he)).trans
    (one_div_le_one_div_of_le (by positivity) (add_le_add_left he _))

def Feasible (c : Cells) (U : Field) (k : ℕ) :=
  ∃ W, Matched (c.U W) ∧ Close U W k

structure Best (c : Cells) (n : ℕ) (U W R : Field) : Prop where
  chosen : Pick c W R
  best : ∀ k ≤ n, Feasible c U k → Close U W k

lemma best_exists (hc : c.Planar) (n : ℕ) (U : Field) : ∃ W R, Best c n U W R := by
  classical
  let k := Nat.findGreatest (Feasible c U) n
  by_cases hk : Feasible c U k
  · obtain ⟨W,hw,he⟩ := hk
    obtain ⟨R,hr⟩ := pick hc hw
    exact ⟨W,R,hr,fun _ hm hh => he.mono (Nat.le_findGreatest hm hh)⟩
  exact ⟨0,liftLine c.φplus,.inl ⟨rfl,rfl⟩,fun _ hm hh =>
    (hk (Nat.findGreatest_spec hm hh)).elim⟩

def frozen (hc : c.Planar) (n : ℕ) (U : Field) := (best_exists hc n U).choose
def axis (hc : c.Planar) (n : ℕ) (U : Field) := (best_exists hc n U).choose_spec.choose

lemma best (hc : c.Planar) (n : ℕ) (U : Field) :
    Best c n U (frozen hc n U) (axis hc n U) :=
  (best_exists hc n U).choose_spec.choose_spec

end Tangential.SectionSample
