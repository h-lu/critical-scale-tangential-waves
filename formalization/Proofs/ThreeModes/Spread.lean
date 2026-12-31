module
public import Proofs.ThreeModes.Trial

/-! Turning an estimate on the Gaussian pair into a lower bound on a three-level spread. -/
@[expose] public noncomputable section
namespace Tangential.ThreeModes
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeSize ForcedPeak Reflection MomentSize
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H : Steps} {U F : Solutions}

variable {S : Wall.System g h u} {r : S.Resolution}
  {i : Fin 3 → ℕ} {w : Fin 3 → Field} {z : Fin 3 → ℝ} {ξ : Line} {y : ℝ}

variable {l : Fin 3 → ℝ}
open ModePeak ModeDecay


def price (g : Geometry) (K a δ : ℝ) := K + 2*a*g.r₀ + δ

lemma spread (b : Setup g h R) (hu : g.Solution h u) (hξ : GaussianCutoff ξ)
    (s : Ready g h d C a L δ D) (n : ℕ) {T : Line}
    (hr : Reach g T y K) (hy : y ∈ Icc 0 g.ell)
    (hread : ForcedLimit.Reads g c ξ T h (TubeWeak.pot g h u (g.eigenvalue h u (n+1)))
      d C a L K)
    (hw : ∀ l, |l| ≤ 1 → Walls g h (TubeWeak.pot g h u l) d C)
    (hl : |g.eigenvalue h u (n+1)| ≤ 1/2)
    (he : exp (-price g K a δ/h) ≤ 1/2) :
    exp (-price g K a δ/h) ≤ g.eigenvalue h u (n+1+2) - g.eigenvalue h u (n+1) := by
  obtain ⟨S⟩ := system_of_smooth b.geo hu.1 (hu.potential_smooth b.geo)
  obtain ⟨r⟩ := S.resolution
  rw [show n+1+2 = n+2+1 by omega,r.level,r.level]
  rw [r.level] at hl hread
  by_contra! hbad
  let i (j : Fin 3) := n+j.val
  have hi : Function.Injective i := fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  obtain ⟨w,e⟩ := packet r hi
  obtain ⟨z,hz,hp⟩ := e.cancel b hξ y c
  have hz' : 0 < g.supNorm (lin w z) :=
    sup_pos b.geo (reg e.regular z) (e.nonzero _ hz)
  have hb (j : Fin 3) : |(r.l ∘ i) j - (r.l ∘ i) 0| ≤ exp (-price g K a δ/h) := by
    change |r.l (n+j.val)-r.l n| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (r.mono (by omega)))]
    exact (sub_le_sub (r.mono (show n+j.val ≤ n+2 by omega)) le_rfl).trans hbad.le
  have hv (j : Fin 3) : Walls g h (TubeWeak.pot g h u ((r.l ∘ i) j)) d C := by
    apply hw
    have ha := (abs_sub_abs_le_abs_sub _ _).trans ((hb j).trans he)
    change |(r.l ∘ i) j| - |r.l n| ≤ 1/2 at ha
    linarith only [ha,hl]
  have ht := e.trial b.geo s hv hz hb
  have ha := hread _ ht _ hy hr
  rw [hp,show mag (0:Pt) = 0 by simp [mag,dot2],mul_zero] at ha
  exact ha.not_ge (mul_pos b.pos hz').le

end Tangential.ThreeModes
