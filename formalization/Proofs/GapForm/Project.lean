module
public import Proofs.CylQuasi.Level

/-! Negative directions after mass projection onto the orthogonal complement. -/
@[expose] public noncomputable section
namespace Tangential.GapForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {D : Jet → Prop} {m q p : Jet → ℝ} {φ v : Jet} {e γ : ℝ} {j : ℕ}


structure Test (D : Jet → Prop) (m q p : Jet → ℝ) (φ : Jet) (e : ℝ) : Prop where
  small : 0 ≤ e
  pos : 0 < m φ
  zero : D 0 ∧ m 0 = 0 ∧ q 0 = 0 ∧ p 0 = 0
  nonneg : ∀ v, D v → 0 ≤ m v
  neg : ∀ v, D v → q v < 0 → 0 < m v
  domain : ∀ v, D v → ∀ t : ℝ, D (v + t • φ)
  sum : ∀ {j : ℕ} (b : Fin j → Jet), (∀ i, D (b i)) → ∀ z : Fin j → ℝ,
    p (∑ i, z i • b i) = ∑ i, z i * p (b i)
  ortho : ∀ v, D v → ∀ t : ℝ, p (v + t • φ) = p v + t * m φ
  mass : ∀ v, D v → ∀ t : ℝ, m (v + t • φ) = m v + 2*t*p v + t^2*m φ
  energy : ∀ v, D v → ∀ t : ℝ, q (v + t • φ) ≤ q v + e*(m v + 2*t^2*m φ)

def proj (m p : Jet → ℝ) (φ v : Jet) : Jet := v + (-(p v)/m φ) • φ
def orth (D : Jet → Prop) (p : Jet → ℝ) := fun v => D v ∧ p v = 0

namespace Test
variable (H : Test D m q p φ e)
include H

lemma projected (h : 4*e < γ) (hv : Below D m q (-(2*γ)) v) :
    Below (orth D p) m q (-γ) (proj m p φ v) := by
  obtain ⟨hd,hm,hq⟩ := hv
  let t := -(p v)/m φ
  have ht : t*m φ = -p v := div_mul_cancel₀ _ H.pos.ne'
  have hi := H.domain v hd t
  have ho : p (v+t • φ) = 0 := by rw [H.ortho v hd,ht,add_neg_cancel]
  have he : m (v+t • φ) = m v - t^2*m φ := by
    rw [H.mass v hd]
    linear_combination 2*t*ht
  have hu : t^2*m φ ≤ m v := sub_nonneg.mp (he ▸ H.nonneg _ hi)
  have hh := H.energy v hd t
  have hz : 0 < γ := by linarith [H.small]
  have hq' : q (v+t • φ) < -γ*m v := by
    linarith only [hh,hq,mul_le_mul_of_nonneg_left hu H.small,
      mul_lt_mul_of_pos_right h hm,mul_nonneg H.small hm.le]
  have hl : q (v+t • φ) < 0 := hq'.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos hz) hm)
  refine ⟨⟨hi,ho⟩,H.neg _ hi hl,hq'.trans_le ?_⟩
  change _ ≤ -γ*m (v+t • φ)
  rw [he]
  exact mul_le_mul_of_nonpos_left (sub_le_self _ (mul_nonneg (sq_nonneg _) H.pos.le))
    (neg_nonpos.mpr hz.le)

lemma proj_sum (b : Fin j → Jet) (hb : ∀ i, D (b i)) (z : Fin j → ℝ) :
    ∑ i, z i • proj m p φ (b i) = proj m p φ (∑ i, z i • b i) := by
  simp only [proj,smul_add,smul_smul,Finset.sum_add_distrib,H.sum b hb,
    ← Finset.sum_smul,← Finset.sum_neg_distrib,Finset.sum_div,mul_div_assoc',mul_neg]

lemma project (h : 4*e < γ) (hd : Directions ℝ (Below D m q (-(2*γ))) j) :
    Directions ℝ (Below (orth D p) m q (-γ)) j := by
  obtain ⟨b,hb,ht⟩ := basis_test hd
  refine ⟨fun i => proj m p φ (b i),fun z hz => ?_⟩
  rw [H.proj_sum b (fun i => (hb i).1)]
  exact H.projected h (ht z hz)

end Test

end Tangential.GapForm
