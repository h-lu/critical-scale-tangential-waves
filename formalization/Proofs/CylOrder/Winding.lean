module
public import Proofs.CylOrder.Minmax

/-! No crossing of the boundary of the single-label window on a closed root track. -/
@[expose] public noncomputable section
namespace Tangential.CylOrder
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack CylVary

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C L D e m : ℝ} {η : ℝ → ℝ} {u v : Jet} {f : Field} {i : ℕ}


open CylReturn

def Pinned (l : ℕ → ℝ) (n : ℕ) (γ : ℝ) :=
  |l (2*n)| < γ ∧ ∀ i, 1 ≤ i → |l i| ≤ γ → i = 2*n

lemma no_boundary (d : Built g c A I₀) (hP : 0 < P) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n → h^P ≤ I → ∀ δ,
      ∃ i, 1 ≤ i ∧ |levels d h ρ I δ i| < e*gapScale h I := by
  obtain ⟨C,hC,hh⟩ := CylQuasi.flat_mode d (P+2+1) (by positivity)
  filter_upwards [Wall.small_iff.mp hh,smaller d.range.1 hC he P] with h ht hs ρ I n z hi δ
  obtain ⟨i,hi',hl,_⟩ := ht ρ I n z δ
  exact ⟨i,hi',hl.trans (hs I ⟨hi,z.act.2⟩)⟩

lemma tracking (H : Run d η I n a C) (G : Systems d η I δ L)
    (hi : 0 < I) (he : 0 < e) (hz : levels d (η 0) 0 I δ (2*n) = 0)
    (hwin : ∀ t ∈ CylVary.segment, ∃ i, 1 ≤ i ∧ |levels d (η t) t I δ i| < e*gapScale (η t) I)
    (hs : ∀ t ∈ CylVary.segment, ∀ i j, 1 ≤ i → 1 ≤ j →
      |levels d (η t) t I δ i| ≤ e*gapScale (η t) I →
      |levels d (η t) t I δ j| ≤ e*gapScale (η t) I → i = j) :
    ∀ t ∈ CylVary.segment, Pinned (levels d (η t) t I δ) n (e*gapScale (η t) I) := by
  have h₀ : (0:ℝ) ∈ CylVary.segment := ⟨le_rfl,zero_le_one⟩
  have hn := (H.circuit 0 h₀).wind
  have h₂ : 1 ≤ 2*n := by omega
  let F := fun t => |levels d (η t) t I δ (2*n)| - e*gapScale (η t) I
  have hg : ContinuousOn (fun t => gapScale (η t) I) CylVary.segment := by
    have hd : ContinuousOn (fun t => 1+I/η t) CylVary.segment :=
      continuousOn_const.add (continuousOn_const.div H.cont fun _ h => (H.pos h).ne')
    exact continuousOn_const.div (hd.pow 2) fun t ht =>
      pow_ne_zero _ (add_pos one_pos (div_pos hi (H.pos ht))).ne'
  have hc : ContinuousOn F CylVary.segment :=
    (continuous H G h₂).abs.sub (continuousOn_const.mul hg)
  have hf : F 0 < 0 := by
    simp only [F,hz,abs_zero,zero_sub,neg_neg_iff_pos]
    exact mul_pos he (gap_pos (H.pos h₀) hi)
  intro t ht
  have hl : F t < 0 := by
    by_contra! hu
    obtain ⟨s,hss,hf'⟩ := isPreconnected_Icc.intermediate_value h₀ ht hc ⟨hf.le,hu⟩
    obtain ⟨i,hii,hq⟩ := hwin s hss
    have ha := sub_eq_zero.mp hf'
    exact hq.ne ((congrArg (fun i => |levels d (η s) s I δ i|)
      (hs s hss i _ hii h₂ hq.le ha.le)).trans ha)
  exact ⟨sub_neg.mp hl,fun i hii hh => hs t ht i _ hii h₂ hh (sub_neg.mp hl).le⟩

end Tangential.CylOrder
