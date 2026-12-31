module
public import Proofs.CylOrder.Test

/-! Two-sided min–max continuity without a simplicity assumption on the eigenvalues. -/
@[expose] public noncomputable section
namespace Tangential.CylOrder
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack CylVary

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C L D e m : ℝ} {η : ℝ → ℝ} {u v : Jet} {f : Field} {i : ℕ}

variable (H : Run d η I n e C) (G : Systems d η I δ L)
include H G


lemma mass_cmp (ht : t ∈ CylVary.segment) (hs : s ∈ CylVary.segment) (h : Compare d η I δ L t s r)
    (hv : CellForm (some g.ell) v) : int g (mF d η t v) ≤ r*int g (mF d η s v) := by
  rw [int,int,← integral_const_mul]
  apply setIntegral_mono_on (mass_int H G ht hv) ((mass_int H G hs hv).const_mul r)
    (CylStart.slab_meas _)
  intro x hx
  rw [mF,mF,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x (Ioo_subset_Icc_self hx)).1.1 (sq_nonneg _)

lemma energy_cmp (ht : t ∈ CylVary.segment) (hs : s ∈ CylVary.segment) (h : Compare d η I δ L t s r)
    (hv : CellForm (some g.ell) v) :
    int g (qF d η I δ L s v) ≤ r*int g (qF d η I δ L t v) := by
  rw [int,int,← integral_const_mul]
  apply setIntegral_mono_on (energy_int H G hs hv) ((energy_int H G ht hv).const_mul r)
    (CylStart.slab_meas _)
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := h x (Ioo_subset_Icc_self hx)
  simp only [qF,mul_add,← mul_assoc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁.2 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h₂.2 (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right h₃.2 (sq_nonneg _))

lemma transmit (ht : t ∈ CylVary.segment) (hs : s ∈ CylVary.segment) (h : Compare d η I δ L t s r)
    (hr : 1 < r) (hb : r^2*(a+L) < b+L) (hv : Low d η I δ L t a v) :
    Low d η I δ L s b v := by
  have hp := zero_lt_one.trans hr
  have hm := mass_cmp H G ht hs h hv.1
  have hu := pos_of_mul_pos_right (hv.2.1.trans_le hm) hp.le
  have ha := pos_of_mul_pos_left ((energy_nn H G ht hv.1).trans_lt hv.2.2) hv.2.1.le
  refine ⟨hv.1,hu,?_⟩
  calc
    _ ≤ _ := energy_cmp H G ht hs h hv.1
    _ < r*((a+L)*int g (mF d η t v)) := mul_lt_mul_of_pos_left hv.2.2 hp
    _ ≤ r*((a+L)*(r*int g (mF d η s v))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm ha.le) hp.le
    _ = r^2*(a+L)*int g (mF d η s v) := by ring
    _ < _ := mul_lt_mul_of_pos_right hb hu

lemma transport (ht : t ∈ CylVary.segment) (hs : s ∈ CylVary.segment) (h : Compare d η I δ L t s r)
    (hr : 1 < r) (hb : r^2*(a+L) < b+L) (hi : 1 ≤ i)
    (ha : levels d (η t) t I δ i < a) : levels d (η s) s I δ i < b := by
  obtain ⟨u,hu⟩ := (below H G ht hi a).mp ha
  exact (below H G hs hi b).mpr ⟨u,fun z hz => transmit H G ht hs h hr hb (hu z hz)⟩

omit H G in
lemma enlarge (L : ℝ) (hab : a < b) : ∃ r > (1:ℝ), r^2*(a+L) < b+L := by
  have hc : Continuous (fun r : ℝ => r^2*(a+L)) := by fun_prop
  exact ((eventually_mem_nhdsWithin (a:=(1:ℝ)) (s:=Ioi 1)).and
    ((hc.continuousWithinAt).eventually (gt_mem_nhds (by simpa using add_lt_add_left hab L :
      (fun r : ℝ => r^2*(a+L)) 1 < b+L)))).exists

theorem continuous (hi : 1 ≤ i) :
    ContinuousOn (fun t => levels d (η t) t I δ i) CylVary.segment := by
  intro t ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    obtain ⟨r,hr,he⟩ := enlarge L hb'
    filter_upwards [H.compare G ht hr,self_mem_nhdsWithin] with s h hs
    exact hb.trans_le (le_of_not_gt fun hlt =>
      (lt_irrefl _) (transport H G hs ht h.symm hr he hi hlt))
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨r,hr,he⟩ := enlarge L ha'
  filter_upwards [H.compare G ht hr,self_mem_nhdsWithin] with s h hs
  exact transport H G ht hs h hr he hi ha

end Tangential.CylOrder
