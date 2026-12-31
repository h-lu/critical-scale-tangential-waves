module
public import Proofs.Shape.Difference

/-! Pointwise values of each tangential derivative are continuous
on the family in physical coordinates. -/
public noncomputable section
namespace Tangential
open Filter Set Galerkin
open scoped Topology ContDiff
variable {α : Type*} {l : Filter α} {V : Line} {W : Field}
  {G : α → Field} {c : Cells} {F : ℝ → Field} {P : Line} {u : ℝ}
  {v : α → ℝ} {p : Pt} {x : α → Pt}

lemma dy_iter_smooth (h : ContDiff ℝ ∞ W) (j : ℕ) : ContDiff ℝ ∞ (dy^[j] W) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact dy_smooth ih

lemma IsUpper.tangential_limit (hV : IsUpper V) (hW : PositiveCell V W)
    (hG : ∀ᶠ i in l, PositiveCell V (G i))
    (hf : ∀ (y : α → Pt) (q : Pt), Tendsto y l (𝓝 q) →
      Tendsto (fun i => G i (y i)) l (𝓝 (W q)))
    (j : ℕ) (hx : Tendsto x l (𝓝 p)) :
    Tendsto (fun i => (dy^[j] (G i)) (x i)) l (𝓝 ((dy^[j] W) p)) := by
  induction j generalizing x p with
  | zero => exact hf x p hx
  | succ j ih =>
    have hs {Y : Field} (h : PositiveCell V Y) : ContDiff ℝ 2 (dy^[j] Y) := by
      apply c2
      exact dy_iter_smooth (h.smooth hV) j
    obtain ⟨B,hB,hb⟩ := hV.tangent_bounds (j+2)
    simp only [Function.iterate_succ_apply'] at hb ⊢
    apply tangent_limit (F:=fun i => dy^[j] (G i)) (hs hW) (hb W hW) hB
      (hG.mono fun i hi => ⟨hs hi,hb _ hi⟩)
    intro t
    exact ih (hx.fst_nhds.prodMk_nhds (hx.snd_nhds.add_const t))

namespace ValleyPath
variable (h : ValleyPath c F P) (hu : u ∈ Ioo 0 c.lineValue) (hv : Tendsto v l (𝓝 u))
include h hu hv

lemma value_limit (hx : Tendsto x l (𝓝 p)) : Tendsto (fun i => F (v i) (x i)) l (𝓝 (F u p)) := by
  obtain ⟨b⟩ := frame h.lines (h.solution u hu).least.1
  obtain ⟨g,hg,ha,he,hh⟩ := h.chart hu b
  have ht := ha.continuousAt.tendsto.comp hv
  have hr : Tendsto (fun i => (g (v i)).1) l (𝓝 1) := he ▸ ht.fst_nhds
  have hp := hx.fst_nhds.prodMk_nhds (hr.mul hx.snd_nhds)
  have hm := ((b.B.continuous.tendsto _).comp ht.snd_nhds).eval hp
  have hf := hg.value
  rw [h.coordinate _ hu] at hf
  rw [one_mul,hf,b.B_val] at hm
  refine hm.congr' ?_
  filter_upwards [hv.eventually hh] with i hi
  rw [hi.2.1]
  rfl

lemma jet_limit (j : ℕ) (hx : Tendsto x l (𝓝 p)) :
    Tendsto (fun i => (dy^[j] (F (v i))) (x i)) l (𝓝 ((dy^[j] (F u)) p)) :=
  h.lines.isUpper.tangential_limit (G:=fun i => F (v i)) (h.solution u hu).cell
    ((hv.eventually (isOpen_Ioo.mem_nhds hu)).mono fun _ hi => (h.solution _ hi).cell)
    (fun _ _ hy => h.value_limit hu hv hy) j hx

end ValleyPath
end Tangential
