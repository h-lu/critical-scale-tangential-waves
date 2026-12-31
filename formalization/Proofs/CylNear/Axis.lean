module
public import Proofs.CylNear.Elliptic
public import Proofs.PhaseProjection.Mode

/-! Identifying both columns at a collapsed orbit by transporting to an equal physical slope. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}

open Wall.Blowup
variable {q : ℕ → Section d B R} {α : ℝ} {z : ℕ → ℝ} {p : ℕ → Pt}


open PhasePath PhaseOrbit PhaseLinear PhaseLinear.Built PhaseSection PhaseProjection

lemma representative (hg : g.Admissible) (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) :
    ∃ t, g.slopePath ρ y = g.slopePath 1 t := by
  obtain ⟨a,ha⟩ := hg.k_min
  obtain ⟨b,hb⟩ := hg.k_max
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    hg.kappa.continuous.continuousOn ⟨hg.slope_min ha hr y,CylPath.slope_max hg hb hr y⟩
  exact ⟨t,by rw [hg.path_one,ht]⟩

lemma axis_value (d : Built g c A I₀) (hr : ρ ∈ Icc (0:ℝ) 1)
    (he : g.slopePath ρ y = g.slopePath 1 t) (hz : action Z ≤ I₀) (s : ℝ) :
    d.coeff.W 0 (ρ,y,s,Z) = U d (1,t,Z) s := by
  have hi : action Z ∈ Icc 0 I₀ := ⟨PhaseDisk.act Z,hz⟩
  have h₁ := d.coeff.leading d.act d.geo d.range.2 hr y s (PhaseDisk.angle Z) hi
  have h₂ := d.coeff.leading d.act d.geo d.range.2 ⟨zero_le_one,le_rfl⟩ t s (PhaseDisk.angle Z) hi
  rw [PhaseDisk.represent] at h₁ h₂
  rw [h₁]
  exact (by simp only [Geometry.Wpath,he] : g.Wpath c ρ y s (PhaseDisk.angle Z) (action Z) =
    g.Wpath c 1 t s (PhaseDisk.angle Z) (action Z)).trans h₂.symm

lemma axis_diff (d : Built g c A I₀) (hr : ρ ∈ Icc (0:ℝ) 1)
    (he : g.slopePath ρ y = g.slopePath 1 t) (s : ℝ) (Z : Pt) :
    fderiv ℝ (d.coeff.W 0) (ρ,y,s,0) (0,0,0,Z) = Z.1 * PhaseProjection.column d t s := by
  let L : ℝ → WPoint := fun r => (ρ,y,s,r • Z)
  have hn : (ρ,y,s,(0:Pt)) ∈ wRange I₀ :=
    ⟨hr,PhaseDisk.act_zero.trans_le d.range.1.le⟩
  have hl : HasDerivAt L (0,0,0,Z) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk (by simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const Z)))
  have hL : L 0 = (ρ,y,s,0) := by simp [L]
  have hd := ((d.profile.reg 0 _ (show L 0 ∈ wRange I₀ from hL.symm ▸ hn)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt _ hl
  rw [hL] at hd
  have hu := axis_line (u_reg d) (inside d t) (phaseDir Z) s
  have hf : d.coeff.W 0 ∘ L =ᶠ[𝓝 (0:ℝ)]
      (fun r : ℝ => U d (PhaseLinear.center t + r • phaseDir Z) s) := by
    have hc : ContinuousAt (fun r : ℝ => action (r • Z)) 0 :=
      (PhaseDisk.act_analytic _).continuousAt.comp (f:=fun r : ℝ => r • Z) (by fun_prop)
    filter_upwards [hc.eventually (gt_mem_nhds (show action ((0:ℝ) • Z) < I₀ by
      rw [zero_smul]; exact PhaseDisk.act_zero.trans_lt d.range.1))] with r h
    simp only [Function.comp_apply,L,PhaseLinear.center,phaseDir,Prod.smul_mk,smul_zero,Prod.mk_add_mk,
      add_zero,zero_add]
    exact axis_value d hr he (le_of_lt h) s
  have h := hd.unique (hu.congr_of_eventuallyEq hf)
  rw [PhaseBracket.project _ _ rfl rfl,sine,Pi.zero_apply,mul_zero,add_zero] at h
  exact h

lemma axis_columns (d : Built g c A I₀) (hr : ρ ∈ Icc (0:ℝ) 1) (y α : ℝ) :
    ∃ m : ℝ, m ≠ 0 ∧ ∀ x : Pt,
      leadE d ρ y 0 α er x = cos (g.Kpath c (ρ,y,0)*x.2+α) * (m * g.φpath c ρ y x.1) ∧
      leadE d ρ y 0 α et x = -sin (g.Kpath c (ρ,y,0)*x.2+α) * (m * g.φpath c ρ y x.1) := by
  obtain ⟨t,he⟩ := representative d.geo hr y
  obtain ⟨m,hm,h⟩ := multiple d t
  refine ⟨m,hm,fun x => ?_⟩
  have hp (a : ℝ) : polar 0 a = 0 := by simp [polar]
  have hφ : g.φpath c ρ y x.1 = g.φpath c 1 t x.1 := by simp only [Geometry.φpath,he]
  simp only [leadE,site,hp,dir,arm_r,arm_t,PhaseSection.insert,axis_diff d hr he,h,hφ,and_self]

end Tangential.CylNear
