module
public import Proofs.GrowingFlux.Wronskian

/-! Section norms and the exact relation with the prescribed moving windows. -/
@[expose] public noncomputable section
namespace Tangential.GrowingFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth
open GrowingODE

def size (f : Field) : Line := fun z => √(sectionSq f z)

variable {f g R U V F : Field} {z : ℝ}

lemma size_nonneg (f : Field) (z : ℝ) : 0 ≤ size f z := sqrt_nonneg _

lemma size_sq (f : Field) (z : ℝ) : size f z ^ 2 = ∫ s : ℝ, f (s,z)^2 := by
  rw [size,sq_sqrt (show 0 ≤ sectionSq f z from integral_nonneg fun x => mul_self_nonneg _)]
  simp only [sectionSq,sectionInt,Pi.mul_apply,pow_two]

lemma size_norm (hf : MemLp (fun s => f (s,z)) 2) :
    size f z = ‖hf.toLp _‖ := by
  have he := LineForm.inner_ae hf.coeFn_toLp hf.coeFn_toLp
  rw [real_inner_self_eq_norm_sq] at he
  change size f z = ‖hf.toLp _‖
  rw [size,show sectionSq f z = ‖hf.toLp _‖ ^ 2 from he.symm,sqrt_sq (norm_nonneg _)]

lemma proj_bound (hf : MemLp (fun s => f (s,z)) 2) (hg : MemLp (fun s => g (s,z)) 2) :
    |proj f g z| ≤ size f z * size g z := by
  rw [proj_symm,size_norm hf,size_norm hg]
  have he := abs_real_inner_le_norm (hf.toLp _) (hg.toLp _)
  rw [LineForm.inner_ae hf.coeFn_toLp hg.coeFn_toLp] at he
  exact he

lemma size_bound (hf : SmoothRapid f) : ∃ C > 0, ∀ z, size f z ≤ C := by
  obtain ⟨C,hC,hb⟩ := hf.decay.sq.2 1 one_pos
  let B := ∫ s : ℝ, C * exp (-1*|s|)
  refine ⟨√B+1,by positivity,fun z => le_trans (b:=√B) ?_ (le_add_of_nonneg_right one_pos.le)⟩
  have he : (∫ s, f (s,z)^2) ≤ B := integral_mono (hf.decay.sq.slice z)
    ((exp_abs_int one_pos).const_mul C) fun s => (le_abs_self _).trans (hb () (s,z))
  exact le_sqrt_of_sq_le (by rwa [size_sq])

lemma size_unit (hn : ∀ z, proj R R z = 1) (z : ℝ) : size R z = 1 :=
  (congrArg sqrt (hn z)).trans sqrt_one

lemma size_window (hf : OnStrips f) (t : ℝ) : cost (size f) t = localN f t ^ 2 := by
  have hs : slabAt t ⊆ band (|t|+1) := by
    intro x hx
    change |x.2| < _
    have hh : |x.2-t| < 1 := hx
    linarith only [hh,abs_sub_abs_le_abs_sub x.2 t]
  have hv := (hf _ (by positivity : 0 < |t|+1)).mono_measure (Measure.restrict_mono hs le_rfl)
  rw [slab_prod] at hv
  rw [GrowingODE.cost,GrowingODE.window,integral_Icc_eq_integral_Ioo,localN,l2Norm]
  erw [Real.sq_sqrt (show 0 ≤ sqMass (slabAt t) f from integral_nonneg fun x => sq_nonneg _)]
  unfold sqMass
  change _ = ∫ x in slabAt t, f x^2
  rw [slab_prod,integral_prod_symm _ hv.integrable_sq]
  simp only [size_sq]

end Tangential.GrowingFlux

