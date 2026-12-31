module
public import Proofs.WaveCut.Bridge

/-! Transfer at the two strict edges and both sides of the central level. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


open CylNear GapForm

lemma transfer {S : CylForm.System c (g.ell/h) (met d h 1) (pot d h 1 I δ)}
    (z : Circuit d h 1 I n) (hv : Guard d h I δ C)
    (W : S.Resolution) (hb : Band (levels d h 1 I δ) n γ ε)
    (he : ε ≤ e) (hp : 0 < e) (hs : 24*e < γ) (hg : γ ≤ 1/2)
    (hd : ∀ l m, e ≤ m-l → m ≤ 1 → Budget k h l m) :
    Band (g.eigenvalue h (state d h I δ)) n (γ/2) (3*e) := by
  obtain ⟨U⟩ := system z hv
  obtain ⟨H⟩ := U.resolution
  have hi : 1 ≤ 2*n := by have := hb.index; omega
  refine ⟨hb.index,by linarith,?_,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · intro i hi' hl
    exact lower_transfer z hv W H (hd (-(2*γ)) _ (by linarith) (by linarith)) hi' (hb.left i hi' hl)
  · by_contra! hl
    have hu := upper_transfer z hv W H (hd _ (-(2*e)) (by linarith) (by linarith)) hi hl
    linarith only [hu,he,(abs_le.mp hb.center).1,hp]
  · exact (lower_transfer z hv W H (hd (2*e) (3*e) (by linarith) (by linarith))
      hi (by linarith only [(abs_le.mp hb.center).2,he,hp])).le
  · intro i hi'
    by_contra! ha
    have hl : g.eigenvalue h (state d h I δ) i < 3*γ/2 := by linarith
    have hu := upper_transfer z hv W H (hd _ (2*γ) (by linarith) (by linarith))
      (hi.trans hi'.le) hl
    exact (hb.right i hi').not_ge hu.le

lemma gap_bound (hh : 0 < h) (hi : 0 < I) : gapScale h I ≤ h := by
  have he := (CylReturn.scales hh hi one_pos).2.1
  rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ hh,one_mul] at he

lemma budgets_real (m : ℝ) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ l t,
      C*h^m ≤ t-l → t ≤ 1 → Budget k h l t := by
  obtain ⟨k,hk⟩ := exists_nat_gt m
  obtain ⟨C,hC,hb⟩ := budgets k
  refine ⟨k,C,hC,fun h hh l t hl => hb h hh.1 l t (le_trans ?_ hl)⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by push_cast; linarith)

def Window (d : Built g c A I₀) (h I δ : ℝ) (n : ℕ) (γ e : ℝ) :=
  ∃ ε, ε ≤ e ∧ Band (g.eigenvalue h (state d h I δ)) n γ ε

end Tangential.WaveCut
