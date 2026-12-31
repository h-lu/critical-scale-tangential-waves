module
public import Proofs.PhaseDecay.Param

/-! Point evaluation of smooth graph families on the cylinder, up to arbitrary parameter order. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {T : ℝ}
  {X Y : E → H T} {r : E → ℝ} {w : E → D T}
variable (b : Frame c T)

def view (X : E → H T) : E → Line := trace (fun p => b.B (X p))

def Local (U : Set E) (u : E → Field) :=
  ∀ p ∈ U, ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 < B ∧ ∀ᶠ q in 𝓝 p, Bound (u q) a B

lemma evaluated (ho : IsOpen U) (hx : ∀ p ∈ U, ContDiffAt ℝ ∞ X p)
    (hf : Local U (fun q => b.B (X q))) : Param U (view b X) := by
  refine of_sup ho (fun p hp => b.B.contDiff.contDiffAt.comp p (hx p hp)) ?_
  intro p hp a ha
  obtain ⟨B,hB,hh⟩ := hf p hp a ha
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with y hy s using hy (s,0)

omit [NormedSpace ℝ E] in
lemma local_sup (hx : ContinuousAt X p) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q in 𝓝 p, ‖b.B (X q)‖ ≤ B :=
  ⟨‖b.B (X p)‖+1,by positivity,
    (b.B.continuous.continuousAt.comp hx).norm.eventually (ge_mem_nhds (lt_add_one _))⟩

lemma on_wave (ho : IsOpen U) (hx : ∀ p ∈ U, ContDiffAt ℝ ∞ X p)
    (hr : ∀ p ∈ U, 0 < r p) (he : ∀ p ∈ U, b.equationMap (r p) (X p) = 0) :
    Param U (view b X) := by
  refine evaluated b ho hx ?_
  intro p hp a ha
  obtain ⟨B,hB,hh⟩ := local_sup b (hx p hp).continuousAt
  refine ⟨cost a B B,by unfold cost; positivity,?_⟩
  filter_upwards [ho.mem_nhds hp,hh] with y hy ht
  exact wave b (hr y hy) (he y hy) ha hB ht

lemma on_linear (ho : IsOpen U) (hx : ∀ p ∈ U, ContinuousAt X p)
    (hy : ∀ p ∈ U, ContDiffAt ℝ ∞ Y p) (hc : ∀ p ∈ U, Core T (b.B (X p)))
    (hr : ∀ p ∈ U, 0 < r p) (hw : Local U (fun q => (w q).val))
    (he : ∀ p ∈ U, op b (r p) (X p) (Y p) = D.embed (w p)) :
    Param U (view b Y) := by
  refine evaluated b ho hy ?_
  intro p hp a ha
  obtain ⟨M,_,hm⟩ := local_sup b (hx p hp)
  obtain ⟨N,hN,hn⟩ := local_sup b (hy p hp).continuousAt
  obtain ⟨B,hB,hb⟩ := hw p hp a ha
  refine ⟨cost a M (N+B),by unfold cost; positivity,?_⟩
  filter_upwards [ho.mem_nhds hp,hm,hn,hb] with y hy hm hn hb
  exact linear b (hr y hy) (hc y hy) (w y) (he y hy) ha (add_pos hN hB) hm
    (hn.trans (le_add_of_nonneg_right hB.le)) (fun z =>
      (hb z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN.le) (exp_pos _).le))

def domain (c : Cells) := {Z : Pt | action Z < c.jMax}

lemma open_domain (c : Cells) : IsOpen (domain c) :=
  isOpen_lt (continuous_iff_continuousAt.mpr fun Z => (act_analytic Z).continuousAt) continuous_const

variable (d : Frame c c.LStar) (h : ActionData c F P)
include h

lemma speed_pos (hz : Z ∈ domain c) : 0 < ratio c Z := by
  rcases (act Z).eq_or_lt with he|hp
  · rw [ratio,← he,h.localLaw.value,div_self h.lines.kStar_pos.ne']
    exact one_pos
  exact div_pos (h.k_pos ⟨hp,hz⟩) h.lines.kStar_pos

theorem disk_param : Param (domain c) (view d (disk d)) :=
  on_wave d (open_domain c) (fun _ hz => (disk_analytic d h hz).contDiffAt)
    (fun _ hz => speed_pos h hz) (fun _ hz => solves d h hz)

end Tangential.PhaseDecay
