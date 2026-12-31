module
public import Proofs.NeumannGap.Dilation

/-! Coercivity from the rank condition, monotone forcing ratio and dilation inequalities. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {U k T f : Line} {l a : ℝ} {A : LineForm.Weight} {d : ℝ}

lemma Dilation.excludes (hd : Dilation U k T) (hk : Regular k) (hp : ∀ s, 0 < k s)
    (h : Obstruction U k f l a) (ho : Ordered f) : False := by
  obtain ⟨c,δ,hδ,hb⟩ := strict_pair ho h.reg.diff.continuous (h.positive hk hp)
    hk.diff.continuous hp (hd.cont l) (hd.inc l h.le)
  have hi : Integrable (fun s => k s * f s) := hk.size.mass.integrable_mul h.reg.size.mass
  have ht := ((intervalIntegral_tendsto_integral_Ioi (0:ℝ) hd.int.integrableOn
    tendsto_id).const_mul a).add
      ((intervalIntegral_tendsto_integral_Ioi (0:ℝ) hi.integrableOn tendsto_id).const_mul c)
  have hl : -δ/2 < a * (∫ s in ray, k s * T s) + c * ∫ s in ray, k s * f s := by
    rw [h.orth,mul_zero,add_zero]
    exact lt_of_lt_of_le (by linarith only [hδ]) (mul_nonneg h.mult hd.mean)
  obtain ⟨b,he⟩ := eventually_atTop.mp (hb.and (ht.eventually (lt_mem_nhds hl)))
  obtain ⟨t,hbt,hs⟩ := small_tail (hd.wr_square h.reg) (sq_pos_of_pos (half_pos hδ)) b
  obtain ⟨h₁,h₂⟩ := he t hbt.le
  rw [h.green hd hk hp c t] at h₁
  rw [abs_of_nonneg (sq_nonneg _)] at hs
  have hw := (abs_lt.mp ((sq_lt_sq.mp hs).trans_eq (abs_of_pos (half_pos hδ)))).1
  simp only [id_eq] at h₂
  linarith only [hw,h₁,h₂]

theorem gap (hs : Shift U A d) (hi : Index U) (hk : Regular k) (hp : ∀ s, 0 < k s)
    (hm : AntitoneOn (fun s => -residual U k s / k s) (Ici 0)) (hd : Dilation U k T) :
    ∃ b : ℝ, 0 < b ∧ ∀ u, LineDomain ray u → (∫ s in ray, k s * u.1 s) = 0 →
      b * lineMass ray u ≤ lineQ ray U u := by
  apply hs.coercive hk
  intro f l a h
  exact hd.excludes hk hp h (fun {_ _} hx hxy => h.direction hi hs hk hp hm hx hxy)

end Tangential.NeumannGap

