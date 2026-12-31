module
public import Proofs.CapLimit.Orthogonal

/-! Nonvanishing of the limiting symplectic area, on the full closed disk including its center. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

open PhaseInterior PhaseSection PhaseBracket PhaseFlux
open PhaseDecay hiding wave

open CapSpace

lemma lead_sq (d : Built g c A I₀) (hp : p ∈ zone I₀) (q : Point) :
    squarePair (lead d p q) :=
  ⟨PhaseLine.square (p:=p) ((d.coeff.regular d.act d.geo 0).family.next q).param
     (zone_patch d hp).1,
   PhaseLine.square (p:=p) ((d.coeff.momentum d.act d.geo 0).family.next q).param
     (zone_patch d hp).1⟩

lemma col_limit (d : Built g c A I₀) (hp : p ∈ zone I₀) (q : Point) :
    Tendsto (fun h => col d h q p) (𝓝[>] (0:ℝ)) (𝓝 (toSpace (lead d p q))) := by
  obtain ⟨C,hC,hb⟩ := estimate_col d q
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hb.mono fun _ hh => hh p hp) ?_
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).const_mul C

lemma lead_area (d : Built g c A I₀) (hp : p ∈ zone I₀) :
    skew (toSpace (lead d p ex)) (toSpace (lead d p ey)) ≠ 0 := by
  have hx := col_limit d hp ex
  have hy := col_limit d hp ey
  have ha : Tendsto (fun h => skew (col d h ex p) (col d h ey p)) (𝓝[>] (0:ℝ))
      (𝓝 (skew (toSpace (lead d p ex)) (toSpace (lead d p ey)))) :=
    (hx.fst_nhds.inner hy.snd_nhds).sub (hx.snd_nhds.inner hy.fst_nhds)
  have he : |skew (toSpace (lead d p ex)) (toSpace (lead d p ey))+1| ≤ 1/4 :=
    le_of_tendsto (ha.add_const 1).abs ((area_bound d).mono fun _ hh => hh p hp)
  intro h
  rw [h] at he
  norm_num at he

lemma lead_plane (d : Built g c A I₀) (p : Point) (Z : Pt) :
    lead d p (phaseDir Z) = Z.1 • lead d p ex + Z.2 • lead d p ey :=
  Prod.ext (funext fun _ => project _ _ rfl rfl p _) (funext fun _ => project _ _ rfl rfl p _)

lemma detect (d : Built g c A I₀) (hp : p ∈ zone I₀)
    (ht : ∀ q ∈ CapProject.axes, omega (lead d p q) (lead d p (phaseDir Z)) = 0) : Z = 0 := by
  have hX := lead_sq d hp ex
  have hY := lead_sq d hp ey
  have hm : toSpace (lead d p (phaseDir Z)) =
      Z.1 • toSpace (lead d p ex) + Z.2 • toSpace (lead d p ey) := by
    rw [lead_plane]
    simp only [toSpace,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      CapSpace.add (hX.1.const_smul Z.1) (hY.1.const_smul Z.2),
      CapSpace.add (hX.2.const_smul Z.1) (hY.2.const_smul Z.2),
      CapSpace.smul hX.1,CapSpace.smul hX.2,CapSpace.smul hY.1,CapSpace.smul hY.2]
    rfl
  have hx := ht ex (by simp [CapProject.axes])
  have hy := ht ey (by simp [CapProject.axes])
  rw [← skew_eq hX (lead_sq d hp _),hm,skew_add,skew_scale,skew_scale,skew_self,mul_zero,zero_add] at hx
  rw [← skew_eq hY (lead_sq d hp _),hm,skew_add,skew_scale,skew_scale,skew_self,mul_zero,add_zero,swap] at hy
  exact Prod.ext ((mul_eq_zero.mp hy).resolve_right (neg_ne_zero.mpr (lead_area d hp)))
    ((mul_eq_zero.mp hx).resolve_right (lead_area d hp))

end Tangential.CapSample
