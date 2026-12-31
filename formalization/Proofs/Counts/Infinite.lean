module
public import Proofs.Counts.Translate

/-! A nonzero periodic deficit, including the lower line, has infinite
Morse index when viewed as a solution on the covering plane. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

def vanishesAt (v : Jet) (x : Pt) := v.1 x = 0 ∧ v.2.1 x = 0 ∧ v.2.2 x = 0
variable {v w : Jet} {U : Field} {R T : ℝ}

lemma Negative.localize (h : Negative none U v) (hu : Matched U) :
    ∃ w R, Negative none U w ∧ ∀ x : Pt, R < |x.2| → vanishesAt w x := by
  have he : cellQ none U v < 0 := by simpa using h.2.2
  obtain ⟨n,hn⟩ := ((cut_energy hu h.1).eventually (gt_mem_nhds he)).exists
  have hv := h.1.cut (cutoff_compact n)
  have hs : HasCompactSupport (cutoff n) := (cutoff_compact n).2
  obtain ⟨C,hC⟩ := hs.isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hs.deriv.isBounded.exists_norm_le
  refine ⟨_,max C D,⟨hv,hv.mass_pos_of_neg hn,by simpa using hn⟩,fun x hx => ?_⟩
  have hp : cutoff n x.2 = 0 := by
    by_contra hp
    exact hx.not_ge ((hC _ (subset_tsupport _ hp)).trans (le_max_left _ _))
  have hq : deriv (cutoff n) x.2 = 0 := by
    by_contra hq
    exact hx.not_ge ((hD _ (subset_tsupport _ hq)).trans (le_max_right _ _))
  simp [vanishesAt,cutJet,transverse,hp,hq]

lemma disjoint_pairing (U : Field) (h : ∀ x, vanishesAt v x ∨ vanishesAt w x) :
    pair none v.1 w.1 = 0 ∧ energy none U v w = 0 := by
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards with x
    rcases h x with ⟨hz,_⟩|⟨hz,_⟩ <;> simp [hz]
  · apply integral_eq_zero_of_ae
    filter_upwards with x
    rcases h x with ⟨hz,hx,hy⟩|⟨hz,hx,hy⟩ <;> simp [cross,hz,hx,hy]

lemma many_shifts (hp : Period U T) (ht : 0 < T)
    (hR : ∀ x : Pt, R < |x.2| → vanishesAt v x) (d : ℕ) :
    ∃ t : Fin d → ℝ, (∀ i, Period U (t i)) ∧ ∀ i j, i ≠ j →
      ∀ x, vanishesAt (shiftJet v (t i)) x ∨ vanishesAt (shiftJet v (t j)) x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R/T)
  have hT := (div_lt_iff₀ ht).mp hN
  let L := (N:ℝ)*T
  let t := fun i : Fin d => (i.val:ℝ)*L
  have hL : 0 ≤ L := by unfold L; positivity
  have hsep {i j : Fin d} (hij : i < j) : 2*R < t j-t i := by
    have h' : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hh := mul_le_mul_of_nonneg_right h' hL
    change 2*R < L at hT
    unfold t; linarith
  refine ⟨t,fun i => ?_,fun i j hij x => ?_⟩
  · have h : Period U L := by simpa [L,zsmul_eq_mul] using hp.smul_int (N:ℤ)
    simpa [t,zsmul_eq_mul] using h.smul_int (i.val:ℤ)
  by_cases hi : R < |x.2+t i|
  · exact Or.inl (hR (x.1,x.2+t i) hi)
  apply Or.inr
  apply hR (x.1,x.2+t j)
  by_contra! hj
  obtain ⟨hi1,hi2⟩ := abs_le.mp (le_of_not_gt hi)
  obtain ⟨hj1,hj2⟩ := abs_le.mp (show |x.2+t j| ≤ R from hj)
  rcases hij.lt_or_gt with h|h <;> linarith [hsep h]

theorem Negative.infinite (h : Negative none U v) (hu : Matched U) (ht : 0 < T)
    (hp : Period U T) : InfiniteIndex U := by
  obtain ⟨w,R,hw,hR⟩ := h.localize hu
  intro d
  obtain ⟨t,hh,hs⟩ := many_shifts hp ht hR d
  have hb := at_least_below (b := fun i => shiftJet w (t i)) (a := 0) hu
    (fun i => hw.translate (hh i)) (fun i j h => (disjoint_pairing U (hs i j h)).1)
    (fun i j h => (disjoint_pairing U (hs i j h)).2)
  rwa [Fintype.card_fin] at hb

theorem PositiveCell.infinite {V : Line} {W : Field} (hw : PositiveCell V W)
    (hV : IsUpper V) (ht : 0 < T) (hp : Period W T) : InfiniteIndex (liftLine V-W) := by
  obtain ⟨v,hv⟩ := hw.instability hV (t := none) trivial
  have ha : Allowed (some T) W := ⟨ht,hp⟩
  exact hv.infinite ((hV.matched.sub_iff W).mpr ⟨hw.1,hw.2.1⟩) ht (ha.sub_line V).2

theorem Cells.Lines.lower_infinite {c : Cells} (hc : c.Lines) : InfiniteIndex (liftLine c.lower) := by
  have h := hc.deficit.lift hc.isUpper.continuous
  have he : liftLine c.upper - liftLine c.w₀ = liftLine c.lower := by
    ext x; simp [liftLine,Cells.w₀]
  rw [← he]
  exact h.infinite hc.isUpper one_pos rfl

end Tangential

