module
public import Proofs.CylFlat.Correct

/-! Selecting a nonvanishing translated section if two variational levels approach zero. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}


def levels (d : Built g c A I₀) (h ρ I δ : ℝ) :=
  level (CellForm (some (g.ell/h))) (d.approx.longMass g h ρ) (d.approx.longQ g c A h ρ I δ)

def Single (d : Built g c A I₀) (P e h : ℝ) :=
  ∀ ρ I n, Circuit d h ρ I n → h^P ≤ I → ∀ δ i j, 1 ≤ i → 1 ≤ j →
    |levels d h ρ I δ i| ≤ e*gapScale h I → |levels d h ρ I δ j| ≤ e*gapScale h I → i = j

def Isolated (d : Built g c A I₀) (P : ℝ) :=
  ∃ e > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Single d P e h

structure Section (d : Built g c A I₀) (B R : ℝ) where
  h : ℝ
  ρ : ℝ
  I : ℝ
  δ : ℝ
  n : ℕ
  z : Circuit d h ρ I n
  b : Bounds d h ρ I B
  s : ℝ
  t : ℝ
  normal : s ∈ Icc (-R) R
  tangent : t ∈ Icc 0 (g.ell/h)
  f : Field
  u : Field
  w : Field
  smooth : Smooth (g.ell/h) f
  sup : ∀ p, |f p| ≤ 2
  large : 1 ≤ f (s,t)
  twist_sign : ∀ t, twist d h ρ I t ≤ 0
  area : ∀ t, (∫ s, CylSize.W d h ρ I δ (s,t)) ≤ -(1/2:ℝ)
  radius : ℝ
  loss : ℝ
  force : ∀ p, |u p| ≤ loss
  corr : Correct c (met d h ρ) (pot d h ρ I δ) f u w radius loss
  response : Response d h ρ I δ f loss

lemma simple_twist (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I → ∀ t, twist d h ρ I t ≤ 0 := by
  obtain ⟨a,_,ha,_,hb⟩ := d.margins
  filter_upwards [hb] with h hh ρ I z t
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le z.act.1)
    ((hh (ρ,h*t,I) ⟨z.slope,z.act⟩).2.2.trans (neg_nonpos.mpr ha.le))

lemma two (z : Circuit d h ρ I n) (b : Bounds d h ρ I B)
    {S : System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)}
    (ctl : Control S a L C) (ha : 0 < a) (hl : 0 < L) (hc : 0 < C)
    (he : e ∈ Icc (0:ℝ) 1) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j)
    (h₁ : |levels d h ρ I δ i| ≤ e) (h₂ : |levels d h ρ I δ j| ≤ e) :
    ∃ f u, Candidate S (sizeConst a L C) e f u ∧ (∃ p, f p = 1) ∧
      moment d h ρ I δ f er 1 = 0 := by
  obtain ⟨w⟩ := S.resolution
  obtain _|i := i
  · omega
  obtain _|j := j
  · omega
  have hv (j : ℕ) : levels d h ρ I δ (j+1) = w.l j := w.level j
  rw [hv] at h₁ h₂
  exact CylLow.select w ctl ha hl hc he (read_l2 z b δ (Or.inl rfl) (Cycle.one _))
    (Nat.succ_ne_succ_iff.mp hne) h₁ h₂

end Tangential.CylNear
