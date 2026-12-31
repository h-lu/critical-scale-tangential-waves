module
public import Proofs.IndexBlock.Lower

/-! Uniform normal confinement and the low-dimensional cost of every bounded-length remainder. -/
@[expose] public noncomputable section
namespace Tangential.IndexLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut IndexBlock

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z D α β : ℝ}
    {p : Data} {F : ℕ → Data} {φ : ℕ → ℕ} {X : ℕ → Pt}

structure Bound (p : Data) (e D : ℝ) : Prop where
  pos : 0 < e
  size : 0 < D
  smaller : p.inner ≤ p.outer
  continuous : p.ContinuousCore
  confine : ∀ x ∈ band p.outer,
    e ≤ p.mx x ∧ e ≤ p.my x ∧ e*|x.1|-D ≤ p.lo x

lemma Bound.zoom (h : Bound p e D) (hr : 0 < r) (a : ℝ) :
    Bound (p.zoom r a) (min e (r^2*e*r)) (r^2*D) := by
  have hs : MapsTo (coords r a) (band (p.zoom r a).inner) (band p.inner) :=
    fun _ hx => (in_band hr).mpr hx
  have hc := (smooth_coords r a).continuous.continuousOn (s:=band (p.zoom r a).inner)
  obtain ⟨h₁,h₂,h₃⟩ := h.continuous
  refine ⟨lt_min h.pos (mul_pos (mul_pos (sq_pos_of_pos hr) h.pos) hr),
    mul_pos (sq_pos_of_pos hr) h.size,div_le_div_of_nonneg_right h.smaller hr.le,
    ⟨h₁.comp hc hs,h₂.comp hc hs,continuousOn_const.mul (h₃.comp hc hs)⟩,fun x hx => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h.confine _ ((in_band (a:=a) hr).mpr hx)
  refine ⟨(min_le_left ..).trans h₁,(min_le_left ..).trans h₂,?_⟩
  change _ ≤ r^2*p.lo (coords r a x)
  have hh := mul_le_mul_of_nonneg_left h₃ (sq_nonneg r)
  rw [show (coords r a x).1 = r*x.1 from rfl,abs_mul,abs_of_pos hr] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (min_le_right e (r^2*e*r)) (abs_nonneg x.1)]

lemma Bound.slide (h : Bound p e D) (a : ℝ) : Bound (p.zoom 1 a) e D := by
  simpa only [one_pow,one_mul,mul_one,min_self] using h.zoom one_pos a

lemma zone (he : 0 < e) (D K : ℝ) :
    ∃ R > 0, ∀ x : Pt, R ≤ |x.1| → K ≤ e*|x.1|-D := by
  refine ⟨max 1 ((D+K)/e),zero_lt_one.trans_le (le_max_left ..),fun x hx => ?_⟩
  linarith only [(div_le_iff₀' he).mp ((le_max_right _ _).trans hx)]

lemma crude (hc : c.Lines) (he : 0 < e) (hD : 0 < D) (hM : 0 < M) :
    ∃ R > 0, ∃ n, ∀ p : Data, Bound p e D → R < p.outer →
      ∀ a b, a ≤ b → b-a ≤ M → p.Upper a b n := by
  obtain ⟨B,hB⟩ := hc.1.lift.growth
  let α := e/2
  let δ := 2 * ((D+1)/α + 2*|B|)
  have ha : 0 < α := half_pos he
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,_,hl⟩ := zone he D (α*(δ/2))
  obtain ⟨R,hR,hr,χ,hw⟩ := normal (half_pos hd) L
  obtain ⟨n,hn⟩ := IndexStrip.crude hc hM δ
  refine ⟨2*R,by positivity,n,fun p hp ho a b hab hM' => ?_⟩
  rcases hab.eq_or_lt with h|h
  · subst b
    exact ⟨0,fun f _ _ _ => by simp [rect_empty (le_refl a)]⟩
  have hh : Comparison (p.zoom 1 a) (liftLine c.upper) (b-a) R δ α := by
    refine ⟨ha,hd,by simpa only [Data.zoom,div_one],?_,?_⟩
    · intro x hx hx'
      obtain ⟨h₁,h₂,h₃⟩ := (hp.slide a).confine x hx.1
      exact ⟨he.le.trans h₁,he.le.trans h₂,(hl x (hR.le.trans hx')).trans h₃⟩
    intro x hx
    have hh : x ∈ band (p.zoom 1 a).outer := by
      change |x.1| < p.outer/1
      rw [div_one]
      exact lt_trans hx.1 ho
    obtain ⟨h₁,h₂,h₃⟩ := (hp.slide a).confine x hh
    refine ⟨(half_lt_self he).le.trans h₁,(half_lt_self he).le.trans h₂,le_trans ?_ h₃⟩
    have h₄ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB x)) ha.le
    have h₅ := mul_le_mul_of_nonneg_left (le_abs_self B) ha.le
    have h₆ := mul_div_cancel₀ (D+1) ha.ne'
    unfold δ
    rw [show e = 2*α by unfold α; ring]
    linarith only [h₄,h₅,h₆]
  simpa only [one_mul,add_sub_cancel] using Data.upper_at one_pos
    (hh.upper hr hw hc.1.lift (hn _ (sub_pos.mpr h) hM'))

end Tangential.IndexLimit
