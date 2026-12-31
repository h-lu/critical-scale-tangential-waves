module
public import Proofs.Galerkin.Cubic

/-! Normalized finite-energy maxima. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open Set MeasureTheory Filter
open scoped Topology
variable {c : Cells} {T : ℝ} {f g : Field}

lemma E_smul (V : Line) (T : ℝ) (f : Field) (a : ℝ) :
    E V T (a • f) = a^2 * E V T f := by
  rw [E,E,jet_smul,← energy_self,← energy_self,energy_smul,energy_comm,
    energy_smul,sq,mul_assoc]

lemma E_pos (hc : c.Lines) (hf : Strong c.upper T f) (h : f ≠ 0) : 0 < E c.upper T f := by
  by_contra! hn
  have he := (mass_E hc hf.form).trans hn
  exact h (hf.allow.eq_zero hf.smooth.continuous (massNorm_zero hf.l2
    (sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _)))))

lemma cubic_pos (hc : c.Lines) (hf : Regular c.upper T f) (h : ∀ x, 0 < f x) :
    0 < cubic T f := by
  by_contra! hn
  have hp (x : Pt) : 0 ≤ (f*f) x * f x := (mul_pos (mul_pos (h x) (h x)) (h x)).le
  have hz := (integral_eq_zero_iff_of_nonneg hp
    ((hf.mul hc hf.base.l2).integrable_mul hf.base.l2)).mp
      (le_antisymm hn (integral_nonneg hp))
  have he : f =ᵐ[volume.restrict (region (some T))] 0 := by
    filter_upwards [hz] with x hx
    exact ((mul_pos (mul_pos (h x) (h x)) (h x)).ne' hx).elim
  exact (h 0).ne' (congrFun (hf.base.allow.eq_zero hf.smooth.continuous he) 0)

def normalize (V : Line) (T : ℝ) (f : Field) :=
  (Real.sqrt (E V T f))⁻¹ • f

lemma normalized_E {V : Line} (h : 0 < E V T f) : E V T (normalize V T f) = 1 := by
  rw [normalize,E_smul,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

namespace Frame
variable (b : Frame c T) (s : Finset Index)

def seed := normalize c.upper T (b.vec (0,0))
def sphere (b : Frame c T) (s : Finset Index) :=
  {a : ↥s → ℝ | E c.upper T (b.synth s a) = 1}

lemma vec_pos (x : Pt) : 0 < b.vec (0,0) x := by
  have hh := b.lines.upper_mode.2.2 x.1
  have ht := b.pos
  simp [vec,tensor,b.ground,Angle.q,Angle.scale,Angle.raw,Angle.c,Angle.freq]
  positivity

lemma seed_pos : 0 < cubic T b.seed := by
  have hp := E_pos b.lines (b.regular (0,0)).base (fun h => (b.vec_pos 0).ne' (congrFun h 0))
  rw [seed,normalize,cubic_smul]
  exact mul_pos (by positivity) (cubic_pos b.lines (b.regular _) b.vec_pos)

lemma seed_mem (hs : (0,0) ∈ s) : ∃ a ∈ b.sphere s, b.synth s a = b.seed := by
  let i : ↥s := ⟨(0,0),hs⟩
  let r := (Real.sqrt (E c.upper T (b.vec i)))⁻¹
  let a : ↥s → ℝ := fun j => if j = i then r else 0
  have he : b.synth s a = b.seed := by
    rw [synth_eq]
    simp only [a,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  refine ⟨a,?_,he⟩
  change E c.upper T (b.synth s a) = 1
  rw [he,seed]
  exact normalized_E (E_pos b.lines (b.regular _).base (fun h => (b.vec_pos 0).ne' (congrFun h 0)))

lemma sphere_compact : IsCompact (b.sphere s) := by
  have h1 : Continuous fun a => E c.upper T (b.synth s a) := by
    simp_rw [b.energy]; fun_prop
  apply (isCompact_pi_infinite (X := fun _ : ↥s => ℝ) (s := fun _ => Icc (-1) 1)
    (fun _ => isCompact_Icc)).of_isClosed_subset (isClosed_eq h1 continuous_const)
  intro a ha i
  have h2 := b.coeff_le (b.reg s a).base.form (le_of_eq ha) i
  change |pair (some T) (b.synth s a) (b.vec i)| ≤ 1 at h2
  rw [b.pair_vec] at h2
  exact abs_le.mp h2

structure Maximum (b : Frame c T) (s : Finset Index) (f : Field) : Prop where
  mem : f ∈ range (b.synth s)
  norm : E c.upper T f = 1
  positive : 0 < cubic T f
  best : ∀ g ∈ range (b.synth s), E c.upper T g = 1 → cubic T g ≤ cubic T f

lemma maximum (hs : (0,0) ∈ s) :
    ∃ f, b.Maximum s f ∧ cubic T b.seed ≤ cubic T f := by
  obtain ⟨a,ha,ha'⟩ := b.seed_mem s hs
  obtain ⟨d,hd,hm⟩ := (b.sphere_compact s).exists_isMaxOn ⟨a,ha⟩ (b.continuous_cubic s).continuousOn
  have hh : cubic T b.seed ≤ cubic T (b.synth s d) := by rw [← ha']; exact hm ha
  refine ⟨_,⟨⟨d,rfl⟩,hd,b.seed_pos.trans_le hh,?_⟩,hh⟩
  rintro _ ⟨g,rfl⟩ hg
  exact hm hg

end Frame
end Tangential.Galerkin

