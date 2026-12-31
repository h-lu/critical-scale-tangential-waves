module
public import Proofs.CapSample.Peak

/-! Subsequence selection with the original phase, arclength, action and nonzero observation point. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift CapField CapTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

namespace View
variable (w : View d a D)
def params := (w.s,w.arc,w.I,w.arg)
def box (g : Geometry) (I₀ a D : ℝ) :=
  let R := (18+D)/a+1
  Icc (-R) R ×ˢ Icc 0 g.ell ×ˢ Icc 0 I₀ ×ˢ Icc (-π) π

lemma compact (g : Geometry) (I₀ a D : ℝ) : IsCompact (box g I₀ a D) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

lemma mem (ha : 0 < a) : w.params ∈ box g I₀ a D :=
  ⟨abs_le.mp (w.normal ha),w.arc_mem,w.path.act,w.arg_mem⟩

end View

structure Limit (w : ℕ → View d a D) (s y I α : ℝ) : Prop where
  positive : 0 < D
  act : I ∈ Icc 0 I₀
  small : Tendsto (fun j => (w j).h) atTop (𝓝[>] 0)
  error : Tendsto (fun j => (w j).tol) atTop (𝓝 0)
  radius : Tendsto (fun j => (w j).size) atTop atTop
  normal : Tendsto (fun j => (w j).s) atTop (𝓝 s)
  slow : Tendsto (fun j => (w j).arc) atTop (𝓝 y)
  action : Tendsto (fun j => (w j).I) atTop (𝓝 I)
  phase : Tendsto (fun j => (w j).arg) atTop (𝓝 α)

namespace Limit
variable {w : ℕ → View d a D} (H : Limit w s y I α)
include H
lemma subseq {σ : ℕ → ℕ} (hσ : StrictMono σ) : Limit (w ∘ σ) s y I α :=
  ⟨H.positive,H.act,H.small.comp hσ.tendsto_atTop,H.error.comp hσ.tendsto_atTop,
    H.radius.comp hσ.tendsto_atTop,H.normal.comp hσ.tendsto_atTop,H.slow.comp hσ.tendsto_atTop,
    H.action.comp hσ.tendsto_atTop,H.phase.comp hσ.tendsto_atTop⟩
lemma small_h : Tendsto (fun j => (w j).h) atTop (𝓝 0) :=
  H.small.mono_right nhdsWithin_le_nhds
lemma amplitude : Tendsto (fun j => (w j).η) atTop (𝓝 0) :=
  squeeze_zero (fun j => (w j).pos.le) (fun j => (w j).small) H.error
end Limit

theorem sequence (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B)
    (hf : ¬ Absorbed d B) :
    ∃ a D, ∃ w : ℕ → View d a D, ∃ s y I α, Limit w s y I α := by
  obtain ⟨a,D,ha,hD,hv⟩ := windows d hl hb hf
  choose w hw using fun j : ℕ => hv (1/((j:ℝ)+1))
    ⟨by positivity,div_le_self one_pos.le (by simp)⟩ ((j:ℝ)+1) (by simp)
  have hh : Tendsto (fun j => (w j).h) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun j => (w j).path.pos.le)
      (fun j => (hw j).1) tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => (w j).path.pos⟩
  have he : Tendsto (fun j => (w j).tol) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun j => (hw j).2.2.symm
  have hr : Tendsto (fun j => (w j).size) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ)) _ tendsto_natCast_atTop_atTop
    intro j
    rw [(hw j).2.1]
    exact (lt_add_one _).le
  obtain ⟨⟨s,y,I,α⟩,hm,σ,hσ,ht⟩ := (View.compact g I₀ a D).tendsto_subseq (fun j => (w j).mem ha)
  exact ⟨a,D,w ∘ σ,s,y,I,α,hD,hm.2.2.1,hh.comp hσ.tendsto_atTop,he.comp hσ.tendsto_atTop,
    hr.comp hσ.tendsto_atTop,ht.fst_nhds,ht.snd_nhds.fst_nhds,
    ht.snd_nhds.snd_nhds.fst_nhds,ht.snd_nhds.snd_nhds.snd_nhds⟩

end Tangential.CapSample
