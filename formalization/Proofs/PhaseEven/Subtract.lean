module
public import Proofs.PhaseEven.Even

/-! Matching the even Taylor expansion to the smooth series leaves a flat Cartesian remainder. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

variable {ζ : Line} {ε : ℕ → ℝ}

def remainder (f : ℝ × E → ℝ) (ζ : Line) (ε : ℕ → ℝ) (z : ℝ × E) :=
  f z - tail ζ ε (coeff f) 0 (sq z)

def extend (f : ℝ × E → ℝ) (ζ : Line) (ε : ℕ → ℝ) (z : ℝ × E) :=
  tail ζ ε (coeff f) 0 z + lift (remainder f ζ ε) z

lemma extend_pos (ζ : Line) (ε : ℕ → ℝ) (ht : 0 ≤ t) :
    extend f ζ ε (t,p) = f (√(2*t),p) := by
  simp only [extend,lift,remainder,sq,sq_sqrt (mul_nonneg zero_le_two ht)]
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  ring

lemma EvenAt.coeff_smooth (h : EvenAt f p) (i : ℕ) : ContDiffAt ℝ ∞ (coeff f i) p :=
  (h.iter i).smooth.comp p (f:=fun y => ((0:ℝ),y)) (by fun_prop)

lemma EvenAt.flat (h : EvenAt f p) (ho : IsOpen U) (hp : p ∈ U)
    (hs : Suitable ζ ε (coeff f) U) : Vanish (remainder f ζ ε) p := by
  have hd : ContDiffAt ℝ ∞ sq ((0:ℝ),p) := by unfold sq; fun_prop
  intro n
  let w := tail ζ ε (coeff f) n
  have hh : ContDiffAt ℝ ∞ w (sq (0,p)) := by
    refine (hs.smooth _).contDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,?_⟩)
    exact hp
  refine ⟨fun z => (z.1/2)^n*(advance^[n] f z - w (sq z)),?_,?_⟩
  · exact ((contDiffAt_fst.div_const _).pow _).mul
      ((h.iter n).smooth.sub (hh.comp _ hd))
  have ht : Tendsto (fun z : ℝ × E => z.1^2/2) (𝓝 (0,p)) (𝓝 0) := by
    simpa [sq] using (hd.continuousAt.fst.tendsto)
  filter_upwards [h.taylor n,ht.eventually (hs.expansion n)] with z hz he
  rw [remainder,sq,hz,he z.2]
  change (_ + _)-(_ + _ * w (sq z)) = _
  rw [add_sub_add_left_eq_sub,← mul_sub,← mul_assoc,← mul_pow,show z.1*(z.1/2)=z.1^2/2 by ring]
  rfl

lemma EvenAt.extend_smooth [FiniteDimensional ℝ E] (h : EvenAt f p) (ho : IsOpen U)
    (hp : p ∈ U) (hs : Suitable ζ ε (coeff f) U) :
    ContDiffAt ℝ ∞ (extend f ζ ε) (0,p) :=
  ((hs.smooth 0).contDiffAt ((isOpen_univ.prod ho).mem_nhds
    ⟨mem_univ _,hp⟩)).add (h.flat ho hp hs).lift_smooth

end Tangential.PhaseEven
