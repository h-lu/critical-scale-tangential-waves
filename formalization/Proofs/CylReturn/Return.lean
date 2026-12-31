module
public import Proofs.CylReturn.Load

/-! Return of the two moments for a full solution with small square-integrable source. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


def monitor (C D : ℝ) := (1+C)*√volumeFactor*D

lemma close_loop (z : Circuit d h ρ I n) (b : Bounds d h ρ I C) (hd : Regular d h)
    {S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)}
    (hf : CylQuasi.Source S f u) (hs : Smooth (g.ell/h) f)
    (hi : 0 < I) (ha : 0 < a) (hk : ∀ t, twist d h ρ I t ∈ Icc (-(B*I)) (-(a*I)))
    (hD : 0 ≤ D) (he : 0 ≤ e)
    (hm : sqMass (slab (g.ell/h)) f ≤ D^2*(g.ell/h))
    (hl : sqMass (slab (g.ell/h)) u ≤ (D*e)^2*(g.ell/h))
    (hr : ∀ v, v = er ∨ v = et → Bound e (error d h ρ I δ v) ∧
      L2Cell (some (g.ell/h)) (error d h ρ I δ v))
    (ho : moment d h ρ I δ f er 1 = 0) :
    Loop (g.ell/h) (twist d h ρ I) (monitor C D*(g.ell/h)*e)
      (moment d h ρ I δ f et) (moment d h ρ I δ f er) := by
  obtain ⟨ht,ht'⟩ := twist_sign z.toPath ha hk
  have hT := z.length
  have hc := b.pos
  have hv := factor_pos
  have hn := (show 0 < a*I*(g.ell/h) by positivity).trans_le ht'.1
  rw [ht] at hn
  refine ⟨hT,ht,abs_pos.mp hn,twist_cycle z.toPath,by unfold monitor; positivity,
    moment_linear z b hf.m δ (.inr rfl),moment_linear z b hf.m δ (.inl rfl),ho,?_,?_⟩
  · intro q hq R hb
    obtain ⟨h₁,h₂⟩ := hr et (.inr rfl)
    rw [phase_projection z b hd hf hs h₂ hq]
    exact rhs_le z b (Or.inr rfl) hD he hf.m hm hf.force hl h₁ h₂ hq hb
  intro q hq R hb
  obtain ⟨h₁,h₂⟩ := hr er (.inl rfl)
  rw [projection z b hd hf hs (.inl rfl) h₂ hq,K_r,add_sub_cancel_right]
  exact rhs_le z b (Or.inl rfl) hD he hf.m hm hf.force hl h₁ h₂ hq hb

def Response (d : Built g c A I₀) (h ρ I δ : ℝ) (f : Field) (r : ℝ) :=
  ∀ q, Cycle (g.ell/h) q → ∀ v, v = er ∨ v = et →
    |moment d h ρ I δ f v q| ≤ r*size (g.ell/h) q

lemma response (z : Circuit d h ρ I n) (b : Bounds d h ρ I C) (hd : Regular d h)
    {S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)}
    (hf : CylQuasi.Source S f u) (hs : Smooth (g.ell/h) f)
    (hi : 0 < I) (ha : 0 < a) (hB : 0 < B) (hk : ∀ t, twist d h ρ I t ∈ Icc (-(B*I)) (-(a*I)))
    (hD : 0 < D) (he : 0 ≤ e)
    (hm : sqMass (slab (g.ell/h)) f ≤ D^2*(g.ell/h))
    (hl : sqMass (slab (g.ell/h)) u ≤ (D*(e*gapScale h I))^2*(g.ell/h))
    (hr : ∀ v, v = er ∨ v = et → Bound (e*gapScale h I) (error d h ρ I δ v) ∧
      L2Cell (some (g.ell/h)) (error d h ρ I δ v))
    (ho : moment d h ρ I δ f er 1 = 0) :
    let U := monitor C D
    Response d h ρ I δ f ((2*U*g.ell+U/a+(4*U*g.ell+4*U*B*g.ell^2))*e) := by
  have H := close_loop z b hd hf hs hi ha hk hD.le (mul_nonneg he (gap_pos z.pos hi).le) hm hl hr ho
  have hU : 0 < monitor C D := by
    have := b.pos
    have hv := factor_pos
    unfold monitor
    positivity
  have hT := d.geo.length
  intro U q hq v hv
  obtain ⟨hx,hy⟩ := H.uniform z.pos hi hT ha hB hU he (twist_sign z.toPath ha hk).2
    (by apply le_of_eq; ring) hq
  have hs' := size_nonneg (g.ell/h) q
  unfold U
  rcases hv with rfl|rfl
  · exact hy.trans (by rw [add_mul (_ + _) (_ + _),add_mul (_ * e) (_ * e)]; exact le_add_of_nonneg_left (by positivity))
  exact hx.trans (by rw [add_mul (_ + _) (_ + _),add_mul (_ * e) (_ * e)]; exact le_add_of_nonneg_right (by positivity))

end Tangential.CylReturn
