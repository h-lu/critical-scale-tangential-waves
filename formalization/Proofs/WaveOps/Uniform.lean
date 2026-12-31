module
public import Proofs.WaveOps.Scale

/-! Uniform invertibility at the true trial for every allowed power cutoff and phase. -/
@[expose] public noncomputable section
namespace Tangential.WaveOps
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi WaveBorder

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {U : Wall.System g h u} {X Y : graph g.Ω}
  {R F G E : H g.Ω} {γ ε l α β C D K B : ℝ} {i j : ℕ}


open CylPath WaveTrial WaveResidual

open Classical in
def pack (g : Geometry) (f : Field) : Space g.Ω :=
  if h : ContinuousOn f g.closed then Wall.restrict h else 0

lemma pack_eq (hf : ContinuousOn f g.closed) : pack g f = Wall.restrict hf := by
  rw [pack,dite_eq_left hf]

lemma pack_at (hf : ContinuousOn f g.closed) (x : closure g.Ω) : pack g f x = f x :=
  DFunLike.congr_fun (pack_eq hf) x

def direction (d : Built g c A I₀) (h I δ : ℝ) : H g.Ω :=
  includeC (Wall.domain d.geo) (pack g (psi d h I δ))

def linear (d : Built g c A I₀) (h I δ : ℝ) : Coord g.Ω →L[ℝ] Coord g.Ω := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  exact border (Wall.domain d.geo) h (pack g (potential d h I δ)) (direction d h I δ)

def quadratic (d : Built g c A I₀) : Coord g.Ω →L[ℝ] Coord g.Ω →L[ℝ] Coord g.Ω := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  exact square (Wall.domain d.geo)

def rhs (d : Built g c A I₀) (h I δ : ℝ) : Coord g.Ω :=
  -inject g.Ω (includeC (Wall.domain d.geo) (pack g (defect d h I δ)))

lemma direction_ae (z : Circuit d h 1 I n) (δ : ℝ) :
    ⇑(direction d h I δ) =ᵐ[Wall.μ g.Ω] psi d h I δ := by
  rw [direction,pack_eq (phase_test z δ).1.continuous.continuousOn]
  exact (Wall.domain d.geo).ae_restrict _

lemma linear_eq (z : Circuit d h 1 I n) (U : Wall.System g h (state d h I δ))
    (hx : Rep X (jet (psi d h I δ))) : linear d h I δ = matrix U X := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  have he : J g.Ω X = direction d h I δ := Lp.ext (hx.val.trans (direction_ae z δ).symm)
  have hc : ContinuousOn (potential d h I δ) g.closed := U.smooth.continuousOn
  rw [coincides,he,linear,pack_eq hc]
  rfl

lemma data (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      ∃ (U : Wall.System g h (state d h I δ)) (X : graph g.Ω) (R : H g.Ω) (γ : ℝ),
        Rep X (jet (psi d h I δ)) ∧ Size U X R γ (size P h) := by
  obtain ⟨a,ha,hw⟩ := WaveCut.windows d hP
  obtain ⟨D,hD,hb⟩ := hw 1 one_pos
  obtain ⟨C,hC,hg⟩ := guards d
  obtain ⟨b,hb',hm⟩ := WaveQuasi.mass d
  filter_upwards [Wall.small_iff.mp hb,hg,Wall.Jet.small_one,hm,
    relative d hP (power_pos hP),
    CylReturn.smaller d.range.1 (show (0:ℝ) < 4 by norm_num) ha P,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb'),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1/C by positivity)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1/a by positivity))]
    with h he hv hh ht hr hs h₁ h₂ h₃ I n z hi δ
  have hu := hv I n z δ
  obtain ⟨U⟩ := WaveCut.system z hu
  have hc := (load_reg z hu).continuousOn
  have hf := U.dom.mass hc
  obtain ⟨X,hx,hl⟩ := compact_law U (phase_test z δ) d.geo hf.coeFn_toLp hc
  obtain ⟨ε,_,hg'⟩ := he I n z hi δ
  obtain ⟨hp,hsq⟩ := hr I n z hi δ
  have hx' : ‖J g.Ω X‖^2 = sqMass g.Ω (psi d h I δ) := hx.mass
  have ht' := Real.rpow_pos_of_pos z.pos (power P)
  have hs' : 4*h^(power P) < a*gapScale h I := hs I ⟨hi,z.act.2⟩
  have hj := WaveCut.gap_bound z.pos ((Real.rpow_pos_of_pos z.pos P).trans_le hi)
  refine ⟨U,X,_,_,hx,⟨⟨hg'.pos,?_,hl,?_,edge_of_band U hg'⟩,one_size hP hh,?_,
    size_le P z.pos (by linarith only [ht',hs']),mass_size hP hh (le_of_lt h₁)
      (ht I n z δ) hx,size_le P z.pos (power_sq hP hh),
    multiplier U (potential_size hP hh ((lt_div_iff₀' hC).mp h₂).le hC hu)⟩⟩
  · exact (norm_nonneg _).lt_of_ne (sq_pos_iff.mp (hx'.trans_gt hp)).symm
  · have ha' : ‖hf.toLp _‖ ≤ h^(power P)*‖J g.Ω X‖ :=
      le_of_sq_le_sq (by rw [mul_pow,Wall.sq_eq hf.coeFn_toLp,hx']; exact hsq) (by positivity)
    exact (mul_le_mul_of_nonneg_left ha' (by norm_num : (0:ℝ) ≤ 4)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs'.le (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hj ha.le).trans ((lt_div_iff₀' ha).mp h₃).le

theorem uniform (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      (linear d h I δ).IsInvertible ∧ ‖(linear d h I δ).inverse‖ ≤ 16*(size P h)^4 := by
  filter_upwards [data d hP] with h hd I n z hi δ
  obtain ⟨U,X,R,γ,hx,hq⟩ := hd I n z hi δ
  rw [linear_eq z U hx]
  exact ⟨invertible hq,bound hq⟩

end Tangential.WaveOps
