module
public import Proofs.CylOrder.Winding

/-! Identification of the unique label for all sufficiently small closed circuits. -/
@[expose] public noncomputable section
namespace Tangential.CylOrder
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack CylVary

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C L D e m : ℝ} {η : ℝ → ℝ} {u v : Jet} {f : Field} {i : ℕ}


theorem pinned (d : Built g c A I₀) (hP : 0 < P) :
    ∃ e > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n → h^P ≤ I →
      ∀ δ, Pinned (levels d h ρ I δ) n (e*gapScale h I) := by
  have hp : 0 < 2*P := by positivity
  obtain ⟨e,he,hu⟩ := CylTest.isolated d hp
  obtain ⟨a,_,ha⟩ := CylVary.positive d
  obtain ⟨C,_,hc⟩ := wave_bound d
  obtain ⟨L,_,hl⟩ := systems d
  have hh := follow d hP (ha.and (hc.and (hl.and
    ((CylStart.zero d).and ((no_boundary d hp he).and hu)))))
  refine ⟨e,he,?_⟩
  filter_upwards [hh] with h hw ρ I n z hi δ
  obtain ⟨η,hη,heq,ht⟩ := hw ρ I n z hi
  have H : Run d η I n a C := ⟨hη,fun t h => (ht t h).1,fun t h => (ht t h).2.2.1,
    fun t h => (ht t h).2.2.2.1 t I (ht t h).1.toPath⟩
  have G : Systems d η I δ L := fun t h => (ht t h).2.2.2.2.1 t I n (ht t h).1 δ
  have hz : 0 < I := (Real.rpow_pos_of_pos z.pos P).trans_le hi
  have h₀ : (0:ℝ) ∈ CylVary.segment := ⟨le_rfl,zero_le_one⟩
  have hw' := tracking H G hz he
    ((ht 0 h₀).2.2.2.2.2.1 I n (ht _ h₀).1 hz δ)
    (fun t h => (ht t h).2.2.2.2.2.2.1 t I n (ht t h).1 (ht t h).2.1 δ)
    (fun t h => (ht t h).2.2.2.2.2.2.2 t I n (ht t h).1 (ht t h).2.1 δ)
    ρ z.slope
  rwa [heq] at hw'

lemma band {l : ℕ → ℝ} (hn : 1 ≤ n) (hm : MonotoneOn l (Ici 1))
    (hp : Pinned l n (2*r)) (he : 4*e < r) (hi : 1 ≤ i) (hx : |l i| < e) :
    GapForm.Band l n r e := by
  have h₂ : 1 ≤ 2*n := by omega
  have hr : 0 < e := (abs_nonneg _).trans_lt hx
  have hu : i = 2*n := hp.2 i hi (hx.le.trans (by linarith))
  have hc : |l (2*n)| ≤ e := hu ▸ hx.le
  refine ⟨hn,he,?_,hc,?_⟩
  · intro j hj ht
    have hh := (hm hj h₂ ht.le).trans (abs_le.mp hc).2
    by_contra! hs
    exact ht.ne (hp.2 j hj (abs_le.mpr ⟨hs,hh.trans (by linarith)⟩))
  intro j hj
  have ht := h₂.trans hj.le
  have hh := (abs_le.mp hc).1.trans (hm h₂ ht hj.le)
  by_contra! hs
  exact hj.ne' (hp.2 j ht (abs_le.mpr ⟨le_trans (by linarith) hh,hs⟩))

end Tangential.CylOrder
