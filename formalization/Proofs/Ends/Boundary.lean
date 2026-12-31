module
public import Proofs.Ends.Error

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l t K : ℝ} {u k : Field} {f : Line} {d : ℝ → Line}

lemma lift_pair_zero (h : (∫ s, k (s,t)*f s) = 0) (l : ℝ) (a : Line) :
    (∫ p in slab l, mult (liftLine f * liftLine (fun s => k (s,t))) a p) = 0 := by
  rw [slab_layer,layer_meas]
  have he := integral_prod_mul (μ:=volume) (ν:=volume.restrict (Ioo (0:ℝ) l))
    (fun s => k (s,t)*f s) a
  rw [h,zero_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with p
  simp only [mult_val,liftLine,Pi.mul_apply]; ring

lemma Thin.pair (hd : Thin t K d) (hu : Wall.L (slab l) u) (hk : Core (2*l) k)
    (hz : ZTrace (slab l) u t f) (ho : (∫ s, k (s,t)*f s) = 0) :
    Tendsto (fun e => ∫ p in slab l, mult (u*k) (d e) p) (𝓝[>] 0) (𝓝 0) := by
  let b := fun s => k (s,t)
  have hb := core_trace hk l t
  have hl : Wall.L (slab l) (liftLine f) := by rw [slab_layer]; exact lift_sq hz.1 _ _
  have hl' : Wall.L (slab l) (liftLine b) := by rw [slab_layer]; exact lift_sq hb.1 _ _
  have h₀ : Wall.L (slab l) k := (hk.decay.on_slab _).l2
  obtain ⟨g,hg,hg'⟩ := envelope hk.decay
  have h₁ := hd.error (hu.sub hl) h₀ hg hg' hz.2
  have h₂ := hd.error (h₀.sub hl') hl hz.1.norm (fun p => le_rfl) hb.2
  have hh := h₁.add h₂
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  rw [← integral_add (hd.int he ((hu.sub hl).integrable_mul h₀))
    (hd.int he ((h₀.sub hl').integrable_mul hl)),← add_zero
      (∫ p in slab l, mult ((u - liftLine f) * k) (d e) p +
        mult ((k - liftLine b) * liftLine f) (d e) p),← lift_pair_zero ho l (d e)]
  erw [← integral_add ((hd.int he ((hu.sub hl).integrable_mul h₀)).add
      (hd.int he ((h₀.sub hl').integrable_mul hl))) (hd.int he (hl.integrable_mul hl'))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [b,Pi.add_apply,mult_val,Pi.sub_apply,Pi.mul_apply]
  ring

def low (e : ℝ) := deriv (ramp e)
def high (l e : ℝ) : Line := fun y => deriv (ramp e) (l-y)

lemma thin (l : ℝ) : ∃ K, Thin 0 K low ∧ Thin l K (high l) := by
  obtain ⟨K,hK,h⟩ := ramp_bound
  have hc (e : ℝ) := (ramp_reg e).continuous_deriv (by simp)
  refine ⟨K,⟨hK,hc,h,?_⟩,⟨hK,fun e => (hc e).comp (continuous_const.sub continuous_id),
    fun e he y => h e he _,?_⟩⟩
  · intro e he y hy
    rw [sub_zero,le_abs] at hy
    exact rampD_off he (by rcases hy with hy|hy <;> [right;left] <;> linarith)
  intro e he y hy
  rw [le_abs] at hy
  apply rampD_off he
  rcases hy with hy|hy <;> [left;right] <;> linarith

end Tangential.Ends
