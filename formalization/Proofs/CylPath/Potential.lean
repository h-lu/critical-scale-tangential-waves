module
public import Proofs.CylPath.Confinement

/-! Linear confinement and a fixed shift independent of the winding and phase. -/
@[expose] public noncomputable section
namespace Tangential.CylPath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylForm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

lemma growth (d : Built g c A I₀) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, Path d h ρ I →
      ∀ δ x, pot d h ρ I δ x ∈ Icc (a * |x.1| - C) (C*(1+|x.1|)) := by
  obtain ⟨y,hy⟩ := d.geo.k_min
  obtain ⟨z,hz⟩ := d.geo.k_max
  have ha := d.geo.pos y
  have hb := d.geo.pos z
  obtain ⟨B,hB,hb'⟩ := front_bound d (half_pos ha)
  obtain ⟨D,hD,hd⟩ := wave_bound d
  refine ⟨g.κ y,2*(B+D+g.κ z+g.κ y),ha,by positivity,?_⟩
  filter_upwards [hb',hd] with h hf hw ρ I u δ x
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp (hf ρ u.slope (h*x.2) x.1)
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp (hw ρ I u δ x)
  have h₁ := mul_le_mul_of_nonneg_right (d.geo.slope_min hy u.slope (h*x.2)) (abs_nonneg x.1)
  have h₂ := mul_le_mul_of_nonneg_right (slope_max d.geo hz u.slope (h*x.2)) (abs_nonneg x.1)
  rw [pot_eq,mem_Icc,bg]
  constructor
  · linarith only [h₁,hf₁,hw₂,ha,hb]
  linarith only [h₂,hf₂,hw₁,ha,hb,mul_nonneg (add_pos hB hD).le (abs_nonneg x.1),
    mul_nonneg ha.le (abs_nonneg x.1)]

lemma uniform_shift (d : Built g c A I₀) :
    ∃ a b L : ℝ, 0 < a ∧ 0 < b ∧ 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I,
      Path d h ρ I → ∀ δ, CylForm.Confines c (met d h ρ) (pot d h ρ I δ) a b L := by
  obtain ⟨a,C,ha,hC,hb⟩ := growth d
  obtain ⟨D,hD⟩ := d.act.lines.isUpper.matched.2.2
  let L := C + 2 + a*|D|
  have hl : 0 < L := by unfold L; positivity
  refine ⟨a/2, 2*(3*C+2*L),L,half_pos ha,by positivity,hl,?_⟩
  filter_upwards [nice d,hb] with h hm hp ρ I u δ x
  have hS := (hD x.1).trans (le_abs_self D)
  have hu := CylBase.half d.act.lines x.1
  have hs := d.act.lines.isUpper.above x.1
  obtain ⟨h₁,h₂⟩ := hp ρ I u δ x
  have h₃ : 2 + a * c.upper x.1 ≤ pot d h ρ I δ x + L := by
    unfold L
    linarith only [h₁,mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hS) ha.le]
  have h₄ : 0 ≤ pot d h ρ I δ x + L :=
    (show 0 ≤ 2 + a * c.upper x.1 from add_nonneg zero_le_two
      (mul_nonneg ha.le (d.act.lines.isUpper.pos x.1).le)).trans h₃
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (hm ρ u.slope x).1 h₄),
    (mul_le_mul_of_nonneg_right (hm ρ u.slope x).2 h₄).trans ?_⟩
  · linarith only [h₃]
  linarith only [h₂,mul_le_mul_of_nonneg_left hu hC.le,mul_le_mul_of_nonneg_left hu hl.le,
    mul_le_mul_of_nonneg_left hs.le hC.le]

lemma front_period (d : Built g c A I₀) (h ρ y s : ℝ) :
    front d h ρ (y+g.ell) s = front d h ρ y s := by
  simp only [front,Approximation.extendedB,PhasePath.slope_period d.geo _ _,
    d.geo.frame.tube_period _ y,Geometry.B₀,d.geo.k_period y]

lemma bg_smooth (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, Smooth (g.ell/h) (bg d h ρ) := by
  filter_upwards [(PhaseTrace.upper d).reg,d.valid] with h hu hv ρ hr
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have he : (ρ,h*x.2,x.1,(0:Pt)) ∈ wRange I₀ :=
      ⟨hr,PhaseDisk.act_zero.trans_le d.range.1.le⟩
    exact (hu _ he).comp x (f:=fun x : Pt => (ρ,h*x.2,x.1,(0:Pt))) (by fun_prop)
  funext x
  simp only [shift,bg,slide g hv.1,front_period]

lemma Path.wave_smooth (u : Path d h ρ I) :
    ContDiff ℝ ∞ (fun p : ℝ × Pt => wave d h ρ I p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (d.profile.smooth 0 u.pos (u.point z.1 z.2)).comp z u.long_smooth.contDiffAt

lemma Circuit.wave_period (u : Circuit d h ρ I n) (δ : ℝ) :
    Period (wave d h ρ I δ) (g.ell/h) := by
  funext x
  rw [shift,wave,Function.comp_apply,u.periodic,d.periodW]
  rfl

lemma Circuit.pot_smooth (u : Circuit d h ρ I n)
    (hb : Smooth (g.ell/h) (bg d h ρ)) (δ : ℝ) :
    Smooth (g.ell/h) (pot d h ρ I δ) := by
  have hw : Smooth (g.ell/h) (wave d h ρ I δ) :=
    ⟨u.wave_smooth.comp (f:=fun x => (δ,x)) (by fun_prop),u.wave_period δ⟩
  exact Smooth.mul (f:=fun _ => 2) ⟨contDiff_const,rfl⟩ (CylPatch.Smooth_sub hb hw)

end Tangential.CylPath
