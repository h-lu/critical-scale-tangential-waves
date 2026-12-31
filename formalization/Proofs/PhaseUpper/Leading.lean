module
public import Proofs.PhaseUpper.Formal

/-! Order zero, the undeformed slice and the exact sine integrals in the statement coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseUpper
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhasePath PhaseScale PhaseLaw PhaseStep
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A : ℝ → Field} {f : ℕ → Field} {u : Field} {n i j : ℕ}

open PhaseDisk PhaseOrbit
namespace Formal
variable (d : Formal g c A) {I₀ ρ I : ℝ} {Z : Pt}
  (h : ActionData c F P) (hg : g.Admissible) (hi : I₀ < g.Imax c)

def W (i : ℕ) : Profile := write (d.u i)

include h hg

lemma regular (i : ℕ) : Regular g c (d.u i) := by
  cases i with
  | zero => rw [d.expansion.profile]; exact initial_regular _ h hg
  | succ i => exact (d.expansion.higher i).profile

lemma momentum (i : ℕ) : Regular g c (d.v i) := by
  cases i with
  | zero => rw [d.expansion.momentum]; exact first_reg _ h hg
  | succ i => exact (d.expansion.higher i).momentum

lemma speed (i : ℕ) : Freq g c (d.k i) := by
  cases i with
  | zero => rw [d.expansion.speed]; exact rate_freq h hg
  | succ i => exact (d.expansion.higher i).speed

include hi

lemma leading (hr : ρ ∈ Icc (0:ℝ) 1) (y s α : ℝ) (hj : I ∈ Icc 0 I₀) :
    d.W 0 (ρ,y,s,polar I α) = g.Wpath c ρ y s α I := by
  have hp : (ρ,y,polar I α) ∈ zone I₀ := ⟨hr,by rw [act_eq hj.1]; exact hj.2⟩
  rw [W,PhasePath.value,d.expansion.profile,initial_eq d.b (zone_band h hg hi hp)]
  exact lead_value d.b h hg hr y s α ⟨hj.1,hj.2.trans_lt hi⟩

lemma fixedK (i : ℕ) (y : ℝ) (hj : I ∈ Icc 0 I₀) :
    d.K (i+1) (0,y,I) = 0 := by
  have hq : (0,y,I) ∈ kRange I₀ := ⟨⟨le_rfl,zero_le_one⟩,hj⟩
  rw [(d.rep _).read h hg hi hq]
  exact (d.expansion.higher i).zero_speed _ (zone_band h hg hi (in_disk hq)) rfl

lemma fixedW (i : ℕ) (y s : ℝ) (hz : action Z ≤ I₀) :
    d.W (i+1) (0,y,s,Z) = 0 := by
  have hp : (0,y,Z) ∈ zone I₀ := ⟨⟨le_rfl,zero_le_one⟩,hz⟩
  exact congrFun ((d.expansion.higher i).zero_profile _ (zone_band h hg hi hp) rfl) s

lemma gauge (i : ℕ) (hi' : 1 ≤ i) (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) (hj : I ∈ Icc 0 I₀) :
    (∫ x in slab tau, d.W i (ρ,y,x.1,polar I x.2) *
      g.φpath c ρ y x.1 * sin x.2) = 0 := by
  obtain _|i := i
  · omega
  have hp : (ρ,y,polar I 0) ∈ zone I₀ := ⟨hr,by rw [act_eq hj.1]; exact hj.2⟩
  have hh := (d.expansion.higher i).gauge _ (zone_band h hg hi hp) I rfl hj.1
  simpa only [phase,pair,region,wave,polar_sweep,tensor,W,PhasePath.value,mul_assoc] using hh

end Formal

end Tangential.PhaseUpper
