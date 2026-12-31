module
public import Proofs.CylOrder.Pull

/-! A threshold test on the fixed arclength circle, equivalent for all variational directions. -/
@[expose] public noncomputable section
namespace Tangential.CylOrder
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack CylVary

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C L D e m : ℝ} {η : ℝ → ℝ} {u v : Jet} {f : Field} {i : ℕ}


def Low (d : Built g c A I₀) (η : ℝ → ℝ) (I δ L t a : ℝ) (v : Jet) :=
  CellForm (some g.ell) v ∧ 0 < int g (mF d η t v) ∧
    int g (qF d η I δ L t v) < (a+L)*int g (mF d η t v)

def Moving (d : Built g c A I₀) (η : ℝ → ℝ) (I δ t a : ℝ) :=
  Below (CellForm (some (g.ell/η t))) (CylForm.mass (g.ell/η t) (met d (η t) t))
    (CylForm.form (g.ell/η t) (met d (η t) t) (pot d (η t) t I δ)) a

variable (H : Run d η I n e C) (G : Systems d η I δ L)
include H G

lemma fixed_iff (ht : t ∈ CylVary.segment) (v : Jet) (a : ℝ) :
    Moving d η I δ t a (stretchJet (η t) v) ↔ Low d η I δ L t a v := by
  have hh := H.pos ht
  obtain ⟨S,hs⟩ := G t ht
  rw [Moving,Below,Low,fixed_domain g hh]
  refine and_congr_right fun hv => ?_
  rw [(m_pull hh hv S).2,(q_pull hh hv hs).2,S.self ((fixed_domain g hh).mpr hv),hs,
    mul_pos_iff_of_pos_left hh,mul_left_comm (a+L) (η t),mul_lt_mul_iff_right₀ hh,add_mul a,
    add_lt_add_iff_right]

lemma directions_iff (ht : t ∈ CylVary.segment) (a : ℝ) (i : ℕ) :
    Directions ℝ (Moving d η I δ t a) i ↔ Directions ℝ (Low d η I δ L t a) i := by
  constructor
  · intro hv
    refine hv.map_linear (stretchJet (η t)⁻¹) (fun v h => ?_)
    rwa [← fixed_iff H G ht,stretchJet_back (H.pos ht)]
  exact fun hv => hv.map_linear (stretchJet (η t)) (fun v => (fixed_iff H G ht v a).mpr)

lemma below (ht : t ∈ CylVary.segment) (hi : 1 ≤ i) (a : ℝ) :
    levels d (η t) t I δ i < a ↔ Directions ℝ (Low d η I δ L t a) i := by
  obtain ⟨S,_⟩ := G t ht
  obtain ⟨r⟩ := S.resolution
  obtain _|i := i
  · omega
  rw [← directions_iff H G ht]
  rw [show levels d (η t) t I δ (i+1) = r.l i from r.level i]
  exact (r.below_iff i).symm

lemma mass_int (ht : t ∈ CylVary.segment) (hv : CellForm (some g.ell) v) :
    IntegrableOn (mF d η t v) (region (some g.ell)) := by
  obtain ⟨S,_⟩ := G t ht
  exact (m_pull (H.pos ht) hv S).1

lemma energy_int (ht : t ∈ CylVary.segment) (hv : CellForm (some g.ell) v) :
    IntegrableOn (qF d η I δ L t v) (region (some g.ell)) := by
  obtain ⟨S,hs⟩ := G t ht
  exact (q_pull (H.pos ht) hv hs).1

lemma energy_nn (ht : t ∈ CylVary.segment) (hv : CellForm (some g.ell) v) :
    0 ≤ int g (qF d η I δ L t v) := by
  obtain ⟨S,hs⟩ := G t ht
  rw [(q_pull (H.pos ht) hv hs).2]
  exact mul_nonneg (H.pos ht).le (S.nonneg _)

end Tangential.CylOrder
