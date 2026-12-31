module
public import Proofs.PhaseWindow.Compare

/-! Estimates for the realized families and their polynomial truncations. -/
@[expose] public noncomputable section
namespace Tangential.PhaseWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

open PhaseStep
variable (d : Built g c A I)

def approxK (n : ℕ) : ℝ → Speed := trunc d.coeff.K n
def approxW (n : ℕ) : ℝ → Profile := fun t => write (trunc d.coeff.u n t)
def approxV (n : ℕ) : ℝ → Profile := fun t => write (trunc d.coeff.v n t)

lemma actualK : Bounded (actions I) 0 d.K := by
  apply bounded_of
  · filter_upwards [self_mem_nhdsWithin] with t ht q hq
    exact d.speed.smooth 0 ht hq
  intro m
  obtain ⟨C,hC,hb⟩ := d.speed.uniform 0 m one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht q hq
  simpa [Built.K] using hb t ht q hq

lemma actualW : Rapid (window I) 0 d.W := by
  apply rapid_of
  · filter_upwards [self_mem_nhdsWithin] with t ht x hx
    exact d.profile.smooth 0 ht hx
  intro m a ha
  obtain ⟨C,hC,hb⟩ := d.profile.uniform 0 m ha
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht x hx
  simpa only [pow_zero,mul_one] using! hb t ht x hx

lemma expandK (n : ℕ) (t : ℝ) : approxK d n t = fun z =>
    ∑ i ∈ Finset.range (n+1), t^i * d.coeff.K i z := by
  funext z
  simp only [approxK,trunc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma expandW (n : ℕ) (t : ℝ) : approxW d n t = fun z =>
    ∑ i ∈ Finset.range (n+1), t^i * d.coeff.W i z := by
  funext z
  rcases z with ⟨ρ,y,s,Z⟩
  simp only [approxW,trunc,Formal.W,value,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma compareK (n : ℕ) : Bounded (actions I) (n+1) (d.K-approxK d n) := by
  apply bounded_of
  · filter_upwards [(actualK d).reg] with t ht q hq
    rw [Pi.sub_apply,expandK]
    exact (ht q hq).sub (ContDiffAt.sum fun i _ =>
      contDiffAt_const.mul (d.speed.reg i q hq))
  intro m
  obtain ⟨C,hC,hb⟩ := d.speed_error n m
  refine ⟨C,hC,?_⟩
  filter_upwards [Wall.small_iff.mp hb] with t ht q hq
  rw [Pi.sub_apply,expandK]
  exact ht _ hq

lemma compareW (n : ℕ) : Close I (n+1) d.W (approxW d n) := by
  apply Close.of_left (actualW d)
  apply rapid_of
  · filter_upwards [(actualW d).reg] with t ht x hx
    rw [Pi.sub_apply,expandW]
    exact (ht x hx).sub (ContDiffAt.sum fun i _ =>
      contDiffAt_const.mul (d.profile.reg i x hx))
  intro m a ha
  obtain ⟨C,hC,hb⟩ := d.profile_error n m ha
  refine ⟨C,hC,?_⟩
  filter_upwards [Wall.small_iff.mp hb] with t ht x hx
  rw [Pi.sub_apply,expandW]
  exact ht _ hx

lemma label_K (n : ℕ) (t : ℝ) (hp : p ∈ band g c) :
    approxK d n t (toSpeed p) = trunc d.coeff.k n t p := by
  simp only [expandK,trunc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    fun i => (d.coeff.rep i).equal p hp]

end Tangential.PhaseWindow
