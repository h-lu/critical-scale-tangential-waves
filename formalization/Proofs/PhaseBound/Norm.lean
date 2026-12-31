module
public import Proofs.PhaseBound.Rate

/-! Pass between all directional bounds and the full iterated Fréchet norms. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D H : Domain E} {f g u : ℝ → E → ℝ} {p : E}
  {a b t r : ℝ} {m n k : ℕ} {P Q R : (ℝ → E → ℝ) → Prop}

def NormRate (D : Domain E) (n : ℕ) (a : ℝ) (f : ℝ → E → ℝ) (m : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t,
    ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C * weight D n a t x

lemma norm_zero : NormRate D n a f 0 ↔ Rate D n a f := by
  simp only [NormRate,Rate,norm_iteratedFDeriv_zero,Real.norm_eq_abs]

lemma NormRate.step (h : NormRate D n a f (m+1)) (hf : smooth D f) (v : E) :
    NormRate D n a (diff v f) m := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨(‖v‖+1)*C,by positivity,?_⟩
  filter_upwards [hb,hf] with t ht hs x hx
  have hh := norm_iteratedFDeriv_clm_apply_const (c:=v)
    ((hs x hx).fderiv_right (m:=∞) (by simp)) (n:=m) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul (lt_add_one _).le (ht x hx) (norm_nonneg _) (by positivity))

lemma of_norm (hf : smooth D f) (h : ∀ m, NormRate D n a f m) :
    Jets D (Rate D n a) f := by
  intro m
  induction m generalizing f with
  | zero => exact ⟨hf,norm_zero.mp (h 0)⟩
  | succ m ih => exact ⟨ih hf h,fun v => ih (hf.next v) fun i => (h (i+1)).step hf v⟩

lemma Jets.norm [FiniteDimensional ℝ E] (h : Jets D (Rate D n a) f) (m : ℕ) :
    NormRate D n a f m := by
  induction m generalizing f with
  | zero => exact norm_zero.mpr h.base
  | succ m ih =>
    let b := Module.finBasis ℝ E
    choose C hC hb using fun i => ih (h.next (b i))
    have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ =>
      mul_nonneg (PhaseJoint.cost_nonneg b i) (hC i).le)
    refine ⟨_,add_pos_of_nonneg_of_pos hn one_pos,?_⟩
    filter_upwards [h.reg,eventually_all.mpr hb,self_mem_nhdsWithin] with t ht hh hp x hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (lt_add_one _).le (weight_pos _ _ _ hp x).le)
    exact PhaseJoint.norm_step b (G:=fun i => diff (b i) f t) (ht x hx)
      (fun _ => EventuallyEq.rfl) (fun i => hh i x hx)

lemma tier_decay (h : ∀ a, Tier D (Rate D n a) m f) : Tier D (Decay D n) m f := by
  induction m generalizing f with
  | zero => exact ⟨(h 0).base.1,fun a => (h a).base.2⟩
  | succ m ih => exact ⟨ih fun a => (h a).1,fun v => ih fun a => (h a).2 v⟩

end Tangential.PhaseBound
