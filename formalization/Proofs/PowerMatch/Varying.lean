module
public import Proofs.PowerMatch.Exclude
public import Proofs.LevelEnergy.Lower
public import Proofs.ReflectLevel.Fixed

/-! Uniform two-sided comparison for arbitrary varying indices approaching zero at the physical endpoint. -/
@[expose] public noncomputable section
namespace Tangential.PowerMatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerWindow PowerSpace PowerForm

variable {g : Geometry} {c : Cells} {T B C M D₀ : ℝ} {e : Focus g c}
  {q : Line} {n N l : ℕ}


theorem varying {A : ℝ → Field} {H : Steps} {U F : Solutions}
    (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U F)
    (i : ℕ → ℕ) (hi : ∀ n, 1 ≤ i n)
    (ht : Tendsto (fun n => g.reflectedLevel (H n) (U n) (F n) 1 (i n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ η ∈ Icc (0:ℝ) 1, |g.reflectedLevel (H n) (U n) (F n) η (i n)| < ε := by
  have he : Tendsto (fun n => g.eigenvalue (H n) (U n) (i n)) atTop (𝓝 0) :=
    ht.congr' ((ReflectLevel.eventually_fixed hg hs hr).mono fun n hn => (hn _ (hi n)).1)
  filter_upwards [LevelEnergy.families hg hs hr,LevelEnergy.anti_nonneg hc hg hu hB hs hr,
    trials hc hg hu hB hs hr i hi he (ε/2) (half_pos hε),
    ht.eventually (lt_mem_nhds (neg_neg_of_pos hε))] with n hn ha hd hl η hη
  exact LevelSplit.sandwich hn.some ha (hi n) hε hl hd hη

end Tangential.PowerMatch
