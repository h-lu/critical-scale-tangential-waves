module
public import Proofs.TrialBound.Graph

/-! The polynomial condition is imposed on the whole graph jet in the original frequency. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Finset
variable {m n : ℕ} {u : Tables}

theorem affine_series {E : Type} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (a b : ℝ) (c : ℕ → E) :
    ∃ w : Fin (n+1) → E, ∀ t : ℝ,
      ∑ i ∈ range (n+1), (t*a+b)^i • c i = ∑ j, (t^j.val) • w j := by
  let A := fun i j : ℕ => a^j * b^(i-j) * (i.choose j:ℝ)
  refine ⟨fun j => ∑ i ∈ range (n+1), A i j.val • c i, fun t => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => t^j • ∑ i ∈ range (n+1), A i j • c i)]
  simp only [smul_sum]
  rw [sum_comm (s:=range (n+1)) (t:=range (n+1)) (f:=fun j i => t^j • A i j • c i)]
  refine sum_congr rfl fun i hi => ?_
  rw [add_pow,sum_smul]
  refine (sum_subset (range_mono (show i+1 ≤ n+1 from mem_range.mp hi)) ?_).trans ?_
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (show i < j by simpa using hj)]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul,mul_pow]
  simp only [A,mul_assoc]

lemma jet_smul (a : ℝ) (f : Field) : graphJet (a • f) = a • graphJet f := by
  simp only [graphJet,dx_smul,dy_smul]
  rfl

lemma jet_add {f g : Field} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    graphJet (f+g) = graphJet f + graphJet g := by
  have h := hf.differentiable (by decide)
  have k := hg.differentiable (by decide)
  simp only [graphJet,dx_add h k,dy_add h k,dx_add (diff_dx hf) (diff_dx hg),
    dx_add (diff_dy hf) (diff_dy hg),dy_add (diff_dy hf) (diff_dy hg)]
  rfl

lemma jet_sum (f : ℕ → Field) (h : ∀ i, ContDiff ℝ 2 (f i)) (n : ℕ) :
    graphJet (∑ i ∈ range n, f i) = ∑ i ∈ range n, graphJet (f i) := by
  induction n with
  | zero => simp [graphJet]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,jet_add _ (h _),ih]
    rw [show (∑ i ∈ range n, f i) = fun p => ∑ i ∈ range n, f i p from funext fun p => Finset.sum_apply ..]
    exact ContDiff.sum (fun i _ => h i)

theorem polynomial (n : ℕ) (h : TraceZero m u) (a b : ℝ) :
    Trials.PolynomialTrial n
      (fun t => graphJet (physical 1 (predict m (n+1) u unit (t*a+b)))) := by
  let f := fun i : ℕ => (D:ℝ)⁻¹ • physical 1 (eval m (u[i]?.getD []) unit)
  have hc (i : ℕ) : ContDiff ℝ 2 (f i) := by
    have hm : CutModes (eval m (u[i]?.getD []) unit) (eval m (u[i]?.getD []) normal)
        (eval m (u[i]?.getD []) angle) := ⟨chunk_modes m 0 _,single_vanish (h.get i)⟩
    exact (hm.regular 1).const_smul (D:ℝ)⁻¹
  obtain ⟨w,hw⟩ := affine_series n a b (fun i => graphJet (f i))
  refine ⟨w,fun t => ?_⟩
  have hh : physical 1 (predict m (n+1) u unit (t*a+b)) =
      ∑ i ∈ range (n+1), (t*a+b)^i • f i := by
    ext p
    simp only [physical_apply,predict,poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f]
    split
    · rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    simp
  dsimp only
  rw [hh,jet_sum (fun i => (t*a+b)^i • f i) (fun i => (hc i).const_smul ((t*a+b)^i))]
  simp only [jet_smul,hw]

theorem panel_poly {v : Panel} {δ j a : ℝ} (h : v.Legal δ j a) :
    Trials.PolynomialTrial 3 (middle v) := by
  have e : v.coord = fun t => t*(-2000/(v.hi-v.lo:ℝ)) + ((v.hi:ℝ)+v.lo)/(v.hi-v.lo:ℝ) := by
    ext t
    unfold Panel.coord
    ring
  unfold middle jetAt
  rw [e]
  exact polynomial 3 h.trace _ _

end Tangential.Certificate.TrialBound
