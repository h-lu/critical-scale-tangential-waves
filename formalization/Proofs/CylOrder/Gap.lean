module
public import Proofs.CylOrder.Pinned

/-! The complete cylinder conclusion for the constructed approximation, with the original phase field. -/
@[expose] public noncomputable section
namespace Tangential.CylOrder
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack CylVary

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C L D e m : ℝ} {η : ℝ → ℝ} {u v : Jet} {f : Field} {i : ℕ}


open CylQuasi CylColumns

def Window (d : Built g c A I₀) (h ρ I δ : ℝ) (n : ℕ) (γ e : ℝ) :=
  ∃ (S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)) (ε : ℝ), ε ≤ e ∧
    SmallSource S (E d h ρ I δ et) (error d h ρ I δ et) ε ∧
    GapForm.Band (levels d h ρ I δ) n γ ε

theorem windows (d : Built g c A I₀) (hP : 0 < P) :
    ∃ a > 0, Flat fun e h => ∀ ρ I n, Circuit d h ρ I n → h^P ≤ I → ∀ δ,
      Window d h ρ I δ n (a*gapScale h I) e := by
  obtain ⟨b,hb,hp⟩ := pinned d hP
  obtain ⟨_,_,hs⟩ := systems d
  refine ⟨b/2,half_pos hb,fun m hm => ?_⟩
  let M := max m (P+2+1)
  have hM : 0 < M := hm.trans_le (le_max_left ..)
  obtain ⟨C,hC,hh⟩ := CylQuasi.flat d M hM
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [hp,hs,Wall.small_iff.mp hh,Wall.Jet.small_one,
    CylReturn.smaller d.range.1 hC (show 0 < b/8 by positivity) P] with
    h hw hsys hu ht hsm ρ I n z hi δ
  obtain ⟨S,_⟩ := hsys ρ I n z δ
  have hq := hu ρ I n z δ S
  have hle (r : ℝ) (hr : r ≤ M) : C*h^M ≤ C*h^r :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hr) hC.le
  refine ⟨S,C*h^M,hle m (le_max_left ..),hq,?_⟩
  obtain ⟨w⟩ := S.resolution
  obtain ⟨i,hil,_⟩ := hq.near w
  have h₁ := (hle _ (le_max_right ..)).trans_lt (hsm I ⟨hi,z.act.2⟩)
  have h₂ := hw ρ I n z hi δ
  rw [show b*gapScale h I = 2*(b/2*gapScale h I) by ring] at h₂
  exact band z.wind w.ordered.1 h₂ (by linarith only [h₁]) (Nat.succ_pos i)
    ((congrArg abs (w.level i)).trans_lt hil)

theorem cylinder (d : Built g c A I₀) (hP : 0 < P) :
    d.approx.CylinderGap g c A I₀ P := by
  obtain ⟨a,ha,hw⟩ := windows d hP
  refine ⟨a,ha,fun m hm => ?_⟩
  obtain ⟨C,hC,hh⟩ := hw m hm
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [d.valid,Wall.small_iff.mp hh] with h hv he ρ hr n I hz δ
  have z := of_along hv hr hz
  have hi := (Real.rpow_pos_of_pos z.pos P).trans_le hz.2.1.1
  obtain ⟨S,ε,hle,hq,hb⟩ := he ρ I n z hz.2.1.1 δ
  obtain ⟨hp,hc,ho,hneg,hf,hs,hm,hu⟩ := hq.both hb
  dsimp only
  rw [long_psi z.toPath hi δ]
  exact ⟨hp,hc,ho,hneg,hf.trans hle,hs,hm,hu⟩

end Tangential.CylOrder
