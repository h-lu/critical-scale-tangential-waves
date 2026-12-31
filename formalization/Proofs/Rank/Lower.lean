module
public import Proofs.Rank.Weight

/-! The certified second inequality on the exact weak domain of RankTest. -/
public noncomputable section
namespace Tangential.Rank
open MeasureTheory Set Filter

variable {v g : Line} {c : Cells} {i : Input} {u : LineJet}

lemma Weighted.identity (h : Weighted u) (hc : c.Lines) (hg : Nice g) (z : ℝ) :
    (∫ x, energy u.1 u.2 (Rank.cost c.V g z) x) =
    lineQ univ (fun x => c.V x-2*g x) u - (z^2+1/250)*lineMass univ u := by
  unfold energy lineQ lineMass
  rw [Measure.restrict_univ,integral_add h.dsq (h.cost hc hg z),integral_add h.dsq (h.core hc hg)]
  unfold Rank.cost
  simp_rw [show ∀ a x : ℝ, (a-z^2-1/250)*x = a*x-(z^2+1/250)*x by intros; ring]
  rw [integral_sub (h.core hc hg) (h.sq.const_mul _),integral_const_mul]
  ring

theorem lower (hc : c.Lines) (hn : Nice g) (hg : ∀ x, g x ≤ i.amp*gaussian i.rate x)
    (heg : ∀ x, g (-x) = g x) (hi : i.param ∈ Icc (1/20:ℝ) (3/2)) (hr : check i = true)
    (u : LineJet) (h : LineDomain univ u) (he : ∀ᵐ x, u.1 (-x) = u.1 x) :
    1/250*lineMass univ u ≤ lineQ univ (fun x => c.V x-2*g x) u - i.param^2*lineMass univ u +
      (i.param+κCone)^2*(∫ x, u.1 x*eGauss x)^2 := by
  obtain ⟨v,hv,ha,hb⟩ := representative h he
  have hw := (weighted h).congr ha
  have hd : Admissible v u.2 (Rank.cost c.V g i.param) := ⟨hv,hw.mass,hw.cost hc hn _⟩
  have hh := hd.full hc hg hb heg hi hr
  have h1 : (∫ x, energy v u.2 (Rank.cost c.V g i.param) x) =
      (∫ x, energy u.1 u.2 (Rank.cost c.V g i.param) x) := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    simp [energy,hx]
  have h2 : (∫ x, v x*eGauss x) = ∫ x, u.1 x*eGauss x := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx]
  rw [h1,h2,(weighted h).identity hc hn] at hh
  linarith only [hh]

end Tangential.Rank
