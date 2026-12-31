module
public import Proofs.TrialBound.Lower
public import Proofs.Traces.Link

/-! Strict uniform estimates on the full extension, including the two seam values. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {f : Field} {r : ℝ}

lemma sup_le (h : ∀ p : Pt, |f p| ≤ r) : Trials.sup f ≤ r :=
  csSup_le (Set.univ_nonempty.image _) (by rintro _ ⟨p,_,rfl⟩; exact h p)

lemma sup_physical (h : ∀ p : Pt, |f p| ≤ r) : Trials.sup (physical 1 f) ≤ r := by
  apply sup_le
  intro p
  rw [physical_apply]
  split
  · exact h _
  exact abs_zero.le.trans ((abs_nonneg _).trans (h p))

def Small (v : Panel) := 2 * Int.ofNat (weightSum 39 unit v.u) < 11*D

def Near (v w : Panel) :=
  1000 * costAt 39 (max v.n w.n + 1) (fun i j => endpoint v.u 1 i j - endpoint w.u (-1) i j) < D

variable {v w : Panel} {δ j a d b z t : ℝ}

theorem sup_small (h : v.Legal δ j a) (hs : Small v) (ht : |t| ≤ 1) :
    Trials.sup (Trials.value (jetAt v t)) < 5.5 := by
  refine (sup_physical (predict_bound 39 h.dim unit ht)).trans_lt ?_
  unfold Small at hs
  simp only [Int.ofNat_eq_natCast] at hs
  rify at hs
  rw [size,D_cast]
  rw [D_cast] at hs
  linarith only [hs]

theorem sup_near (h : v.Legal δ j a) (g : w.Legal d b z) (hj : Near v w) :
    Trials.sup (Trials.value (jetAt v 1) - Trials.value (jetAt w (-1))) < 0.001 := by
  let n := max v.n w.n + 1
  have hl : v.n+1 ≤ n := Nat.add_le_add_right (le_max_left ..) _
  have hr : w.n+1 ≤ n := Nat.add_le_add_right (le_max_right ..) _
  have hl' (p : Pt) := h.endpoint_eq hl unit 1 p
  have hr' (p : Pt) := g.endpoint_eq hr unit (-1) p
  simp only [Int.cast_neg,Int.cast_one] at hl' hr'
  let c := fun i j => endpoint v.u 1 i j - endpoint w.u (-1) i j
  rw [jet_value,jet_value,show physical 1 (v.W unit 1) - physical 1 (w.W unit (-1)) =
      physical 1 (fun p => synth 39 n unit c p / D) by
    ext p
    simp only [Pi.sub_apply,physical_apply]
    split
    · rw [hl',hr',← sub_div,synth_sub]
    simp]
  have hd : 0 < (D:ℝ) := by rw [D_cast]; positivity
  refine (sup_physical (r:=(costAt 39 n c:ℝ)/D) fun p => ?_).trans_lt ?_
  · rw [abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right (synth_bound _ _) hd.le
  apply (div_lt_iff₀ hd).mpr
  change 1000 * costAt 39 n c < D at hj
  rify at hj
  linarith only [hj]

end Tangential.Certificate.TrialBound
