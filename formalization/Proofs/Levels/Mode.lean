module
public import Proofs.Levels.Conversion

@[expose] public noncomputable section
namespace Tangential.Wall.System
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h a : ℝ} {u f : Field} (b : System g h u)
  {x : graph g.Ω}

lemma mode_of_rep (he : b.Eigen x a) (hx : 0 < ‖J g.Ω x‖^2)
    (hf : ContinuousOn f g.closed) (hr : ⇑(J g.Ω x) =ᵐ[μ g.Ω] f) :
    g.Mode h u a f := by
  have hp := (b.poisson.mp he)
  have hw := (poisson_iff (represents x) EventuallyEq.rfl).mp hp
  have hl : Polynomial g.Ω (rep x) (b.forcing a x) 0 (density g h u a) 0 := by
    refine ⟨contDiffOn_const,b.smooth_density a,contDiffOn_const,?_⟩
    simpa only [rep,poly,zero_mul,add_zero,zero_add] using
      (b.forcing_eq (x:=x) (a:=a) EventuallyEq.rfl)
  obtain ⟨hs,hn⟩ := b.dom.smooth_neumann (represents x).form
    (Lp.memLp _) hw hl hf hr
  have hd := (b.smooth_density a).continuousOn.mul hf
  refine ⟨classical_of_smooth hs,hn,b.dom.mass hf,by rwa [← sq_eq hr],fun p hm => ?_⟩
  exact (point_iff b.positive a f p).mp
    (interior b.dom.opened (represents x).form.1 hw (hs.mono subset_closure) hr
      (hd.mono subset_closure) (b.forcing_eq hr) p hm)

lemma as_mode (he : b.Eigen x a) (hx : 0 < ‖J g.Ω x‖^2) :
    ∃ f : Field, g.Mode h u a f ∧ Rep x (jet f) := by
  obtain ⟨f,hf,hr⟩ := b.dom.continuous (b.poisson.mp he)
  have hm := b.mode_of_rep he hx hf hr
  exact ⟨f,hm,rep_jet b.dom.opened (hm.1.1.mono subset_closure) hr⟩

lemma from_mode (hf : g.Mode h u a f) : ∃ x, Rep x (jet f) ∧ b.Eigen x a := by
  have hc := (b.smooth_density a).continuousOn.mul hf.1.1.continuousOn
  obtain ⟨hb,hw⟩ := b.dom.classical_weak hf.1 hf.2.1 hc
    (fun p hp => (point_iff b.positive a f p).mpr (hf.2.2.2.2 p hp))
  obtain ⟨x,hx⟩ := encode hb
  exact ⟨x,hx,b.poisson.mpr ((poisson_iff hx (b.forcing_eq hx.val)).mpr hw)⟩

lemma orthogonal {c : ℝ} {y : graph g.Ω} (hx : b.Eigen x a) (hy : b.Eigen y c) (hne : a ≠ c) :
    ⟪J g.Ω x,J g.Ω y⟫ = 0 := by
  have he := b.symm x y
  rw [hx,hy,real_inner_comm (J g.Ω x) (J g.Ω y)] at he
  exact (mul_eq_zero.mp (show (a-c)*⟪J g.Ω x,J g.Ω y⟫ = 0 by linarith only [he])).resolve_left
    (sub_ne_zero.mpr hne)

lemma sum_eigen {ι : Type*} (s : Finset ι) (z : ι → ℝ) {v : ι → graph g.Ω}
    (he : ∀ i ∈ s, b.Eigen (v i) a) : b.Eigen (∑ i ∈ s, z i • v i) a := by
  intro y
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,sum_inner,real_inner_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i hi]
  ring

end Tangential.Wall.System
