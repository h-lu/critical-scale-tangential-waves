module
public import Proofs.Graph.Coordinates

/-! Exact passage between an R2 angle solution and a physical solution.
In particular every angle solution at positive speed belongs to the core. -/
public noncomputable section
namespace Tangential
open Galerkin
variable {c : Cells} {V : Line} {k : ℝ} {f : Field}

lemma stretch_injective (hk : 0 < k) : Function.Injective (stretch k) :=
  Function.LeftInverse.injective (show Function.LeftInverse (stretch k⁻¹) (stretch k)
    from fun g => stretch_inv hk g)

lemma stretch_back (hk : 0 < k) (f : Field) : stretch k (stretch k⁻¹ f) = f := by
  rw [stretch_comp,inv_mul_cancel₀ hk.ne',stretch_one]

lemma stretch_mul (k : ℝ) (f g : Field) : stretch k (f*g) = stretch k f * stretch k g := rfl

lemma stretch_equation_iff (hk : 0 < k) :
    DeficitPDE V (stretch k f) ↔ ContDiff ℝ 2 f ∧
      ∀ x, -dx (dx f) x - k^2*dy (dy f) x + 2*V x.1*f x = f x ^ 2 := by
  have he (p : Pt) : -lap (stretch k f) p + 2*V p.1*stretch k f p =
      -dx (dx f) (stretchPt k p) - k^2*dy (dy f) (stretchPt k p) +
        2*V p.1*f (stretchPt k p) := by
    simp only [lap,dx_stretch,ddy_stretch,Pi.add_apply,Pi.smul_apply,smul_eq_mul,stretch_apply,
      show stretchPt k p = (p.1,k*p.2) from rfl]
    ring
  constructor
  · intro h
    refine ⟨by simpa only [stretch_inv hk] using smooth_stretch h.1 k⁻¹,fun x => ?_⟩
    have hh := h.2 (x.1,k⁻¹*x.2)
    rw [he] at hh
    simpa [stretchPt,stretch_apply,mul_inv_cancel_left₀ hk.ne'] using hh
  rintro ⟨h,e⟩
  exact ⟨smooth_stretch h k,fun x => (he x).trans (e _)⟩

lemma AnglePDE.physical (h : AnglePDE V f k) (hk : 0 < k) :
    DeficitPDE V (stretch k f) := (stretch_equation_iff hk).mpr ⟨h.1,h.2.2.2⟩

lemma AnglePDE.core (h : AnglePDE c.upper f k) (hc : c.Lines) (hk : 0 < k) : Core tau f := by
  obtain ⟨b⟩ := frame hc tau_pos
  obtain ⟨B,hB⟩ := b.bounded_of_graph h.1 h.2.1 h.2.2.1
  have hb : BoundedField (stretch k f) := ⟨B,fun p _ => hB (stretchPt k p) trivial⟩
  have he : k*(tau/k) = tau := mul_div_cancel₀ _ hk.ne'
  rcases (h.physical hk).alternative hb hc.1.1.continuous
    (fun s => (abs_nonneg _).trans (hc.isUpper.above s).le) with hz|hp
  · rw [← stretch_inv hk f,hz,map_zero]; exact Core.zero _
  have hu : k⁻¹*tau = tau/k := by ring
  simpa only [stretch_inv hk] using (hp.core hc.isUpper (h.2.1.stretch he)).stretch hu

lemma angle_iff (hc : c.Lines) (hk : 0 < k) :
    AnglePDE c.upper f k ↔ Core tau f ∧ DeficitPDE c.upper (stretch k f) := by
  exact ⟨fun h => ⟨h.core hc hk,h.physical hk⟩,fun h =>
    ⟨c2 h.1.smooth,h.1.period,h.1.domain,((stretch_equation_iff hk).mp h.2).2⟩⟩

lemma Galerkin.Frame.equation_iff {T L r : ℝ} (b : Frame c T)
    (hr : 0 < r) (he : r*L = T) {x : H T} :
    b.equationMap r x = 0 ↔ Core T (b.B x) ∧ DeficitPDE c.upper (stretch r (b.B x)) := by
  refine ⟨fun h => ⟨b.solution_core hr he h,b.physical_equation hr he h⟩,?_⟩
  rintro ⟨hx,hh⟩
  nth_rw 1 [← b.represented hx]
  rw [b.core_equationMap]
  apply stretch_injective hr
  rw [← A_stretch,stretch_mul]
  ext p
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,liftLine,Pi.mul_apply]
  linarith only [hh.2 p]

end Tangential
