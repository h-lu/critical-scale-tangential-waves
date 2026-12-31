module
public import Proofs.CapDrift.Remainder

/-! Exact variational system with the quadratic remainder and the two forcing errors. -/
@[expose] public noncomputable section
namespace Tangential.CapDrift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed CapProject

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space} {D η : ℝ} {f : Field} {E J H T S : Pair} {N M L₀ G : Line}

open PhaseDecay hiding wave

lemma gapD_first (hh : d.Valid h) (hz : action Z ≤ I₀) (f : Field) (t s : ℝ) :
    (gapD d h f t Z).1 s = metric d h (base h t Z) s * (gap d h f t Z).2 s := by
  have hp : base h t Z ∈ PhaseSection.interior g c := zone_patch d (in_zone (h*t) hz)
  change dx (CapField.value d h f) (t,s) -
    vary (direction d h) (pos d h) (base h t Z) s = CapField.metric d h (t,s) *
      (dx (CapField.value d h f) (t,s) / CapField.metric d h (t,s) - mom d h (base h t Z) s)
  rw [velocity d hh hp,Pi.mul_apply,Pi.mul_apply,mul_sub,
    mul_div_cancel₀ _ (CapField.metric_pos hh (t,s)).ne']
  rfl

lemma normalGap_d (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hz : action Z ≤ I₀) (t s : ℝ) :
    deriv (normalGap d h f t Z) s =
      dy (CapField.normal (CapField.metric d h) (CapField.value d h f)) (t,s) -
        dn (normal d h) (base h t Z) s := by
  have hp := zone_patch d (in_zone (h*t) hz)
  have ha := track (normal_family_true hh hf) (mem_univ (t,0,0))
  have hb := track (normal_family d hh) hp
  exact ((ha.has s).sub (hb.has s)).deriv

lemma gapD_second (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hz : action Z ≤ I₀) (t s : ℝ) :
    (gapD d h f t Z).2 s = PhaseSection.multiplier d h (base h t Z) s * (gap d h f t Z).1 s +
      forcing d h f t Z s - deriv (normalGap d h f t Z) s := by
  have hp : base h t Z ∈ PhaseSection.interior g c := zone_patch d (in_zone (h*t) hz)
  rw [forcing,error,force_eq d hh hp,normalGap_d hh hf hz]
  let p := base h t Z
  let w := CapField.value d h f
  let u := pos d h p s
  let M := CapField.metric d h (t,s)
  let B := CapField.state d h (t,s)
  let a := vary (direction d h) (mom d h) p s
  let b := dx (CapField.momentum (CapField.metric d h) w) (t,s)
  let v := dy (CapField.normal (CapField.metric d h) w) (t,s)
  let N := dn (normal d h) p s
  change b-a = M*(2*B-2*u)*(w (t,s)-u) +
    (M*(2*(B*u)-u*u)-(a+N) - (M*(2*(B*w (t,s))-w (t,s)*w (t,s))-v-b) -
      M*(w (t,s)-u)^2) - (v-N)
  ring

def source (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) (Z : Pt) (q : Point) : Line :=
  fun s => (column d h (base h t Z) q).1 s * forcing d h f t Z s +
    errorD d h (base h t Z) q s * (gap d h f t Z).1 s

lemma source_eq (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) (hg : Good d h)
    (hz : action Z ≤ I₀) (hx : q.1 = 0) (hy : q.2.1 = 0) (t s : ℝ) :
    wedge (tangent d h (base h t Z) q) (gap d h f t Z) s +
      wedge (column d h (base h t Z) q) (gapD d h f t Z) s =
        source d h f t Z q s + (deriv (flux d h (base h t Z) q) s * (gap d h f t Z).1 s -
          (column d h (base h t Z) q).1 s * deriv (normalGap d h f t Z) s) := by
  have hp : base h t Z ∈ zone I₀ := in_zone (h*t) hz
  rw [wedge,wedge,tangent_first hh hp hx hy,tangent_second hh hp hg hx hy,
    gapD_first hh hz,gapD_second hh hf hz,source]
  ring

end Tangential.CapDrift
