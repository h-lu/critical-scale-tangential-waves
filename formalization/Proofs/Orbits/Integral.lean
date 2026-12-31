module
public import Proofs.Orbits.Signal

/-! Order, continuity and compact convergence of Gaussian observations. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set Data MeasureTheory Galerkin
open scoped Topology
variable {c : Cells} {f g : Field} {a b : ℝ}

namespace Cells
lemma weight_cont (c : Cells) : Continuous c.weight := continuous_const.mul Rank.E_cont
lemma weight_int (c : Cells) : Integrable c.weight := Rank.E_int.const_mul _
lemma weight_mass (c : Cells) : 0 ≤ ∫ s, |c.weight s| := integral_nonneg fun _ => abs_nonneg _

namespace Lines
variable (hc : c.Lines)
include hc

lemma weight_pos (s : ℝ) : 0 < c.weight s := by
  have := hc.v₀_pos
  have := tau_pos
  have := Rank.E_pos s
  unfold weight
  positivity

omit hc in
lemma row_cont (c : Cells) (hf : Continuous f) (z : ℝ) :
    Continuous fun s => f (s / Real.sqrt c.v₀,z) :=
  hf.comp ((continuous_id.div_const _).prodMk continuous_const)

omit hc in
lemma signal_int (c : Cells) (hf : Continuous f) (hb : BoundedField f) (z : ℝ) :
    Integrable fun s => c.weight s * f (s / Real.sqrt c.v₀,z) := by
  obtain ⟨B,hB⟩ := hb
  exact c.weight_int.mul_bdd (row_cont c hf z).aestronglyMeasurable
    (c:=B) (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hB _ trivial)

lemma signal_pos (hf : Continuous f) (hb : BoundedField f) (hp : ∀ s, 0 < f (s,a)) :
    0 < c.signal f a := by
  rw [hc.signal_eq]
  exact integral_pos_of_integrable_nonneg_ne_zero (c.weight_cont.mul (row_cont _ hf _))
    (signal_int c hf hb _) (fun s => (mul_pos (hc.weight_pos _) (hp _)).le)
    (x:=0) (mul_pos (hc.weight_pos _) (hp _)).ne'

lemma lineValue_pos : 0 < c.lineValue := hc.signal_pos hc.positive_line.1.1.continuous
  hc.positive_line.2.1 (fun _ => hc.positive_line.2.2 _)

lemma signal_bound (f : Field) {B : ℝ} (hb : Uniform univ f B) (a : ℝ) :
    |c.signal f a| ≤ (∫ s, |c.weight s|) * B := by
  rw [hc.signal_eq,← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (c.weight_int.abs.mul_const _) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _ trivial) (abs_nonneg _)

lemma signal_bounded (hf : BoundedField f) : ∃ B, ∀ z, |c.signal f z| ≤ B := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨_,fun z => hc.signal_bound f hB z⟩

lemma signal_limit {F : ℕ → Field} {B : ℝ} (hF : ∀ n, Continuous (F n))
    (hB : ∀ n x, |F n x| ≤ B) (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (z : ℝ) :
    Tendsto (fun n => c.signal (F n) z) atTop (𝓝 (c.signal f z)) := by
  simp_rw [hc.signal_eq]
  exact weighted_limit (fun n => (row_cont c (hF n) z).aestronglyMeasurable)
    (fun n s => hB n _) (fun s => hl _) c.weight_int

omit hc in
lemma supBound (v : SupField) : Uniform univ v ‖v‖ := fun p _ =>
  (Real.norm_eq_abs (v p)) ▸ v.norm_coe_le_norm p

def sample (hc : c.Lines) (a : ℝ) : SupField →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => c.signal v a
      map_add' := by
        intro v w
        rw [hc.signal_eq,hc.signal_eq,hc.signal_eq]
        simp only [add_apply,mul_add]
        exact integral_add (signal_int c v.continuous ⟨_,supBound v⟩ _)
          (signal_int c w.continuous ⟨_,supBound w⟩ _)
      map_smul' := by
        intro t v
        rw [hc.signal_eq,hc.signal_eq]
        simp only [smul_apply,RingHom.id_apply,
          smul_eq_mul,mul_left_comm _ t,integral_const_mul] }
    (∫ s, |c.weight s|) (fun v => (Real.norm_eq_abs _).trans_le (hc.signal_bound _ (supBound v) a))

lemma sample_stretch (f : SupField) (r a : ℝ) :
    c.signal (stretch r f) a = hc.sample (r*a) f := by
  change _ = c.signal f (r*a)
  rw [hc.signal_eq,hc.signal_eq]
  rfl

end Lines
end Cells
end Tangential
