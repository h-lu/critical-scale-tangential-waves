module
public import Proofs.CylQuasi.Flat

/-! A genuine classical long mode near zero, on each closed orbit. -/
@[expose] public noncomputable section
namespace Tangential.CylQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u w : Field} {C D T l : ℝ} {S : System c T M V}


theorem flat_mode (d : Built g c A I₀) :
    Flat fun e h => ∀ ρ I n, Circuit d h ρ I n → ∀ δ,
      let l := level (CellForm (some (g.ell/h))) (d.approx.longMass g h ρ)
        (d.approx.longQ g c A h ρ I δ)
      ∃ i, 1 ≤ i ∧ |l i| < e ∧ ∃ v, d.approx.longMode g c A h ρ I δ (l i) v ∧
        (∫ p in slab (g.ell/h), d.approx.longMetric g h ρ p * v p * E d h ρ I δ et p) ≠ 0 := by
  intro P hP
  obtain ⟨C,hC,he⟩ := flat d P hP
  obtain ⟨_,_,hs⟩ := systems d
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp he,hs] with h hh hg ρ I n z δ
  obtain ⟨S,_⟩ := hg ρ I n z δ
  obtain ⟨r⟩ := S.resolution
  specialize hh ρ I n z δ S
  obtain ⟨i,hi,hn⟩ := hh.near r
  refine ⟨i+1,Nat.succ_pos _,(congrArg abs (r.level i)).trans_lt hi,r.vec i,?_,?_⟩
  · exact (r.level i).symm ▸ (r.eigen i)
  rw [System.Resolution.coef,← r.J_vec i,inner S (r.l2 i) hh.2.2.1.m] at hn
  exact hn

end Tangential.CylQuasi
