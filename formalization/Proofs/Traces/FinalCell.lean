module
public import Proofs.Traces.TileNorm

/-! The last comparison cell can be placed in every longer period.
Only the quadratic-form inequality must be tested against functions
on the longer strip. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin PeriodLaw Wrap Set Real Filter Topology

structure EndTrial (V : Line) (L d : ℝ) (u : Field) : Prop where
  dom : Domain V L u
  length : 2 ≤ L
  support : ∀ p : Pt, 9 < |p.1| → u p = 0
  seam : Vanishes axial (L/2) u
  size : Uniform univ u (11/2)
  range : 0 < d ∧ d ≤ 6/10
  error : N L (defect V u) ≤ d^2/64
  lower : 1/4 ≤ N L u

variable {V : Line} {L d T : ℝ} {u : Field} {c : Cells}

lemma support_lap (h : ∀ p : Pt, 9 < |p.1| → u p = 0) (p : Pt) (hp : 9 < |p.1|) :
    lap u p = 0 := by
  have hg : u =ᶠ[𝓝 p] (0:Field) := by
    filter_upwards [(continuous_fst.abs).continuousAt.eventually (lt_mem_nhds hp)]
      with q hq
    exact h q hq
  rw [congr_lap hg,lap,dx_zero,dy_zero,dx_zero,dy_zero,add_zero]
  rfl

namespace EndTrial
variable (h : EndTrial V L d u)
include h

lemma pos : 0 < L := by linarith [h.length]

lemma tile_size (ht : 0 < T) : Uniform univ (tile ht L u) (11/2) := by
  intro p _
  rw [tile,extend,clip]
  split
  · exact h.size _ trivial
  norm_num

lemma tile_dom (hV : IsUpper V) (ht : 0 < T) (hL : L ≤ T) : Domain V T (tile ht L u) := by
  have hc := tile_smooth ht h.pos hL h.dom.period h.seam
  have hz : ∀ p : Pt, 9 < |p.1| → tile ht L u p = 0 := by
    intro p hp
    rw [tile,extend,clip]
    split
    · exact h.support _ hp
    rfl
  refine ⟨hc,periodic ht _,slab_mem hc.continuous hz T,slab_mem ?_ ?_ T,
    fun s z => ?_,tile_even ht h.pos hL h.dom.period h.dom.axial⟩
  · exact (cont_lap hc).neg.add (((hV.continuous.comp continuous_fst).mul
      hc.continuous).const_smul (2:ℝ))
  · intro p hp
    rw [A,Pi.add_apply,Pi.neg_apply,support_lap hz p hp,Pi.smul_apply,Pi.mul_apply,hz p hp]
    simp
  simp only [tile,extend,clip,axial,h.dom.normal s _]
  rfl

lemma tile_mass (hV : IsUpper V) (ht : 0 < T) (hL : L ≤ T) :
    N T (tile ht L u) = N L u :=
  tile_norm ht h.pos hL h.dom.period h.dom.mass (h.tile_dom hV ht hL).mass

lemma tile_error (hV : IsUpper V) (ht : 0 < T) (hL : L ≤ T) :
    N T (defect V (tile ht L u)) ≤ d^2/64 := by
  have he := (h.tile_dom hV ht hL).defect_mass ⟨_,h.tile_size ht⟩
  rw [tile_defect ht h.pos hL h.dom.period h.seam] at he ⊢
  rw [tile_norm ht h.pos hL (defect_period h.dom.smooth h.dom.period V)
    (h.dom.defect_mass ⟨_,h.size⟩) he]
  exact h.error

omit h in
theorem comparison (hc : c.Lines) (g : EndTrial c.upper L d u) (ht : 0 < T) (hL : L ≤ T)
    (hs : Second c.upper T (tile ht L u) d) : Trial c.upper T d (tile ht L u) := by
  have hr := g.tile_error hc.isUpper ht hL
  have hn : 1/4 ≤ N T (tile ht L u) := by rw [g.tile_mass hc.isUpper ht hL]; exact g.lower
  have hb := g.tile_size ht
  have hm := g.tile_dom hc.isUpper ht hL
  obtain ⟨hp,hd⟩ := g.range
  refine ⟨g.length.trans hL,hp,by linarith,hm,hb,hr,hs.gap hc ht hp hm ⟨_,hb⟩
    (by linarith) ?_⟩
  have ht' := mul_le_mul (show 4/10 ≤ 1-d by linarith) hn (by norm_num) (by linarith)
  linarith only [ht',hr,pow_le_pow_left₀ hp.le hd 2]

end EndTrial

theorem Panel.Legal.end_trial {v : Panel} {j a : ℝ} (h : v.Legal d j a)
    (hV : IsUpper V) (ht : v.terminal = true) (he : v.k 1*L = tau) :
    EndTrial V L d (physical (v.k 1) (v.W unit 1)) := by
  have hb : |(1:ℝ)| ≤ 1 := by norm_num
  have hm := h.modes 1
  have hu := hm.dom hV he
  refine ⟨hu,(h.period_bound hb he).1,physical_zero _ _,?_,h.bound hb _,
    ⟨by linarith [h.gap],h.small⟩,h.norm_error hV hb he,h.norm_lower hV hb he⟩
  have hz (p : Pt) (hp : |p.2| = L/2) : |v.k 1 * p.2| = π := by
    rw [abs_mul,abs_of_pos (h.kpos hb),hp,← mul_div_assoc,he,tau]
    ring
  have hd := hu.smooth.differentiable (by decide)
  have hy (s : ℝ) : dy (physical (v.k 1) (v.W unit 1)) (s,-(L/2)) = 0 := by
    have h₁ := hu.axial.odd hd s (L/2)
    have h₂ := congrFun (hu.period.dy hd) (s,-(L/2))
    rw [shift,show -(L/2)+L=L/2 by ring] at h₂
    linarith
  refine vanish_Y hu.smooth (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · rw [physical_apply]
    split
    · exact h.terminal (.inl rfl) ht _ (hz p hp)
    rfl
  · rcases (abs_eq (by linarith [(h.period_bound hb he).1] : 0 ≤ L/2)).mp hp with hh | hh
    · have hk := hu.axial.odd hd p.1 (L/2)
      rw [hy] at hk
      change dy _ (p.1,p.2) = 0
      rw [hh]
      exact neg_eq_zero.mp hk.symm
    change dy _ (p.1,p.2) = 0
    rw [hh,hy]
  rw [hm.yy_phys,Pi.smul_apply,physical_apply]
  split
  · rw [h.terminal (.inr rfl) ht _ (hz p hp),smul_zero]
  exact smul_zero _

end Tangential.Certificate
