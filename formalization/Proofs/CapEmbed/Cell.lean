module
public import Proofs.CapSpace.Leading
public import Proofs.Orbits.Signal

/-! Uniqueness of the physical frozen wave from its normal section and its tangential velocity. -/
@[expose] public noncomputable section
namespace Tangential.CapEmbed
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e : ℝ} {u v : Field} {F : ℝ → Field} {P₀ : Line}
    {X Y : Pt}

lemma derivative_normal (hu : PositiveCell c.upper u) (s : ℝ) :
    dy (c.normalized u) (s,0) =
      dy u (s/√c.v₀,0) * (1/√c.v₀) / c.v₀ := by
  have h := ((slice_y (hu.1.1.differentiable (by decide)) (s/√c.v₀,0/√c.v₀)).comp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).div_const (√c.v₀))).div_const c.v₀
  simpa only [zero_div] using! h.deriv

lemma unique_data (hc : c.Lines) (hu : PositiveCell c.upper u) (hv : PositiveCell c.upper v)
    (he : ∀ s, u (s,0) = v (s,0)) (hd : ∀ s, dy u (s,0) = dy v (s,0)) : u = v := by
  apply hc.signal_unique hu hv (a:=0)
  · rw [hc.signal_eq,hc.signal_eq]
    simp_rw [he]
  rw [hc.signal_deriv hu,hc.signal_deriv hv,zero_mul,
    (Data.average_deriv ((hc.normalized hu).reg hc le_rfl) _).deriv,
    (Data.average_deriv ((hc.normalized hv).reg hc le_rfl) _).deriv]
  simp only [Data.observe,Data.dot,Data.row,derivative_normal hu,derivative_normal hv,hd]

def cell (c : Cells) (j α : ℝ) := shift (stretch (c.k j) (c.F j)) (α/c.k j)

lemma line (c : Cells) (α : ℝ) : cell c 0 α = liftLine c.w₀ := by
  rw [cell,Cells.F,ite_eq_left rfl]
  rfl

variable (hc : ActionData c F P₀)
include hc

lemma speed (hj : j ∈ Ico 0 c.jMax) : 0 < c.k j := by
  rcases hj.1.eq_or_lt with he|hp
  · rw [← he,hc.localLaw.value]; exact hc.lines.kStar_pos
  exact hc.k_pos ⟨hp,hj.2⟩

lemma wave_eq (hj : j ∈ Ioo 0 c.jMax) (α : ℝ) :
    cell c j α = shift (c.W (tau/c.k j)) (α/c.k j) := by
  have hk := hc.k_pos hj
  ext p
  simp only [cell,Cells.F,ite_eq_right hj.1.ne',shift,stretch_apply]
  congr 2
  field_simp

lemma cell_good (hj : j ∈ Ico 0 c.jMax) (α : ℝ) : PositiveCell c.upper (cell c j α) := by
  rcases hj.1.eq_or_lt with he|hp
  · rw [← he,line]; exact hc.lines.positive_line
  have hh : j ∈ Ioo 0 c.jMax := ⟨hp,hj.2⟩
  rw [wave_eq hc hh]
  exact (hc.planar.wave (hc.physical hh).1).1.shift _

lemma least (hj : j ∈ Ioo 0 c.jMax) (α : ℝ) : Least (cell c j α) (tau/c.k j) := by
  rw [wave_eq hc hj]
  exact (hc.planar.wave (hc.physical hj).1).least.shift _

lemma different (hj : j ∈ Ioo 0 c.jMax) (α β : ℝ) : cell c j α ≠ cell c 0 β := by
  intro he
  have hl := least hc hj α
  rw [he,line] at hl
  exact (half_lt_self hl.1).not_ge (hl.2.2 _ (half_pos hl.1) rfl)

lemma cell_unique (hj : j ∈ Ico 0 c.jMax) (hk : k ∈ Ico 0 c.jMax)
    (he : cell c j α = cell c k β) :
    j = k ∧ (0 < j → SameAngle tau α β) := by
  rcases hj.1.eq_or_lt with hj'|hj'
  · subst j
    rcases hk.1.eq_or_lt with hk'|hk'
    · exact ⟨hk',fun hn => (lt_irrefl _ hn).elim⟩
    exact (different hc ⟨hk',hk.2⟩ β α he.symm).elim
  have hi : j ∈ Ioo 0 c.jMax := ⟨hj',hj.2⟩
  rcases hk.1.eq_or_lt with hk'|hk'
  · subst k; exact (different hc hi α β he).elim
  have hi' : k ∈ Ioo 0 c.jMax := ⟨hk',hk.2⟩
  have hl := least hc hi α
  rw [he] at hl
  have hw := hl.unique (least hc hi' β)
  have hh : j = k := (hc.physical hi).2.symm.trans ((congrArg c.flux hw).trans (hc.physical hi').2)
  subst k
  rw [wave_eq hc hi,wave_eq hc hi] at he
  obtain ⟨m,hm⟩ := ((hc.planar.wave (hc.physical hi).1).least.shift_iff _ _).mp he
  refine ⟨rfl,fun _ => ⟨m,?_⟩⟩
  have hh := hc.k_pos hi
  field_simp at hm
  exact hm

end Tangential.CapEmbed
