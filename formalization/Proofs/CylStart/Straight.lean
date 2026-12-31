module
public import Proofs.CylStart.Kernel

/-! The exact undeformed summation slice is the n-fold repeated physical cell. -/
@[expose] public noncomputable section
namespace Tangential.CylStart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear WholeGap

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V U W f u : Field} {T L : ℝ} {v : Jet}


lemma slope_zero (g : Geometry) (y : ℝ) : g.slopePath 0 y = g.slopePath 0 0 := by
  simp [Geometry.slopePath]

lemma unit (d : Built g c A I₀) (h : ℝ) : met d h 0 = 1 := by
  funext x
  simp [met,Approximation.longMetric,Approximation.metric]

lemma circle_length (z : Circuit d h 0 I n)
    (hk : ∀ y, d.approx.speed h 0 y I = r*t) (ht : 0 < t) :
    r*(g.ell/h) = n*(tau/t) := by
  have he := z.close
  simp only [Approximation.Dpath,hk,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  have hh := z.pos
  field_simp
  linarith only [he]

lemma repeated (z : Circuit d h 0 I n) (hi : 0 < I)
    (hk : ∀ y, d.approx.speed h 0 y I = g.Kpath c (0,y,I))
    (hw : ∀ y s α, d.W h (0,y,s,polar I α) = g.Wpath c 0 y s α I) (δ : ℝ) :
    Start (g.ell/h) (met d h 0) (pot d h 0 I δ) n := by
  let κ := g.slopePath 0 0
  let r := third κ
  let j := I/fourThirds κ
  let k := c.k j
  have hp : 0 < κ := d.geo.slope_pos ⟨le_rfl,zero_le_one⟩ _
  have hj : j ∈ Ioo 0 c.jMax := ⟨div_pos hi (fourThirds_pos hp),
    (d.geo.path_action d.act (ρ:=0) ⟨le_rfl,zero_le_one⟩ 0
      ⟨hi.le,z.act.2.trans_lt d.range.2⟩).2⟩
  have hr : 0 < r := third_pos hp
  have hkt : 0 < k := d.act.k_pos hj
  have hs (y) : d.approx.speed h 0 y I = r*k := by
    rw [hk,Geometry.Kpath]
    dsimp only
    rw [slope_zero]
  have ht := circle_length z hs hkt
  have ha (x : Pt) : d.approx.tPath h 0 I (h*x.2) = r*k*x.2 := by
    simp only [Approximation.tPath,hs,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have hh := z.pos
    field_simp
  have hq : pot d h 0 I δ =
      potential r (c.U (shift (c.W (tau/k)) (δ/k))) := by
    funext x
    rw [pot_eq]
    have he : wave d h 0 I δ x = twoThirds κ * c.F j (r*x.1,r*k*x.2+δ) := by
      simp only [wave,Function.comp_apply,Approximation.longPoint,ha,hw,Geometry.Wpath,
        slope_zero g (h*x.2)]
      rfl
    have hb : bg d h 0 x = twoThirds κ*c.upper (r*x.1) := by
      simp only [bg,front,Approximation.extendedB,zero_mul,add_zero,slope_zero g (h*x.2)]
      rfl
    rw [he,hb,ActionData.angular hj,stretch_apply,potential,Cells.U,Pi.sub_apply,liftLine,
      scale,shift,← third_sq hp]
    change 2*(r^2*c.upper (r*x.1) - r^2*c.W (tau/k) (r*x.1,k⁻¹*(r*k*x.2+δ))) =
      r^2*(2*(c.upper (r*x.1) - c.W (tau/k) (r*x.1,r*x.2+δ/k)))
    rw [show k⁻¹*(r*k*x.2+δ) = r*x.2+δ/k by field_simp]
    ring
  rw [unit,hq]
  exact straight d.act.planar hr z.length ht z.wind (d.act.physical hj).1 _

theorem initial (d : Built g c A I₀) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 0 I n →
    0 < I → ∀ δ, Start (g.ell/h) (met d h 0) (pot d h 0 I δ) n := by
  filter_upwards [Wall.small_iff.mp d.fixed] with h ht I n z hi δ
  refine repeated z hi (fun y => (ht.1 y I z.act).trans (congrFun d.coeff.start _)) ?_ δ
  intro y s α
  exact (ht.2 y s _ ((PhaseDisk.act_eq hi.le _).trans_le z.act.2)).trans
    (d.coeff.leading d.act d.geo d.range.2 ⟨le_rfl,zero_le_one⟩ y s α z.act)

end Tangential.CylStart
