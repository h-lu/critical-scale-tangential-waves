module
public import Proofs.PowerSelect.Retention

/-! A common mass normalization on a unit window and local energy bounds on all larger windows. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field}
  {c : Cells} {A : ℝ → Field} {B t C : ℝ} {H E : Steps} {U F : Solutions}
  {X Y : ℕ → Solutions} {P : ℕ → ℕ → Line}

variable {D K y Z : ℝ} {n j l : ℕ} {V W : Solutions} {p : ℕ → Line}

def powerSize (K : ℝ) (j l : ℕ) := K * cost j * 8^l

def amount (g : Geometry) (h y Z T : ℝ) (f : Field) :=
  Z^2 * box h T (marginal g h f) y

structure Sample (g : Geometry) (h : ℝ) (u : Field) (k K : ℝ) (n : ℕ)
    (V W : Solutions) (y Z : ℝ) : Prop where
  center : y ∈ Ico 0 g.ell
  scale : 0 < Z
  norm : amount g h y Z 1 (fun x => V 0 x ^ 2) = 1
  high : ∀ j ≤ n, ∀ l ≤ n,
    amount g h y Z (4^l) (energy g h u k (V j)) ≤ powerSize K j l
  low : ∀ j ≤ n, ∀ l ≤ n,
    amount g h y Z (4^l) (energy g h u k (W (j+1))) ≤ powerSize K j l

lemma box_le {f' g' : Line} (hf : Continuous f') (hg : Continuous g') (hh : ∀ y, f' y ≤ g' y) :
    box h k f' y ≤ box h k g' y := by
  have hc : Continuous (fun z => y+h*z) := continuous_const.add (continuous_const.mul continuous_id)
  exact setIntegral_mono_on (hf.comp hc).integrableOn_Icc
    (hg.comp hc).integrableOn_Icc measurableSet_Icc fun _ _ => hh _

lemma scale_bound {M r : ℝ} (hm : 0 < M) (hr : r ≤ 3*K * cost j * 8^l * M) :
    (√M)⁻¹ ^ 2 * r ≤ powerSize (3*K) j l := by
  rw [inv_pow,sq_sqrt hm.le,inv_mul_le_iff₀ hm]
  exact hr.trans_eq (mul_comm _ _)

theorem sample (hg : g.Admissible) (hu : g.Solution h u)
    (ht : 0 < t) (hw : Confining g h u k t) (hd : 0 < d) (ha : k+a ≤ d)
    (hD : 0 < D) (hb : ∀ p ∈ cover g h, D ≤ factor g h p)
    (hs : 2*d*h ≤ t*g.r₀) (hc : Fields g h u R k a d n V W p) :
    ∃ y Z, Sample g h u k (3*(8*d/D)) n V W y Z := by
  have b : Tube g h := ⟨hg,hu.1⟩
  let m := massLine g h (V 0)
  let v := fun j => levelLine g h u k (V j)
  let w := fun j => levelLine g h u k (W (j+1))
  have hv (j) : Continuous (v j) := marginal_cont b (energy_cont hg hu (hc.smoothX j))
  have hl (j) : Continuous (w j) := marginal_cont b (energy_cont hg hu (hc.smoothY _))
  have hv' (j y) : 0 ≤ v j y := marginal_nonneg hg (energy_nonneg hg hu.1 ht hw _) y
  have hl' (j y) : 0 ≤ w j y := marginal_nonneg hg (energy_nonneg hg hu.1 ht hw _) y
  have hx (j) : Controlled g h u k d (V j) := le_trans (hc.forward j) ha
  have hm : 1 ≤ 4*h * ∫ y in Ico 0 g.ell, m y :=
    mass_avg b (hc.smoothX 0) (retained hg hu ht hw (hc.smoothX 0) (hx 0) hc.unit hs)
  have hh := hu.1
  have he (j) (hj : j ≤ n) :
      (∫ z in Ico 0 g.ell, v j z + w j z) ≤ 8*d/D * ∫ z in Ico 0 g.ell, m z := by
    rw [integral_add (ico (hv j)) (ico (hl j))]
    have hu₁ : h*D * (∫ z in Ico 0 g.ell, v j z) ≤ d :=
      level_avg hg hu ht hw (hc.smoothX j) (hx j) hb
    have hu₂ : h*D * (∫ z in Ico 0 g.ell, w j z) ≤ d :=
      level_avg hg hu ht hw (hc.smoothY _) (hc.backward j hj) hb
    apply le_of_mul_le_mul_left _ (mul_pos hh hD)
    rw [mul_add]
    refine (add_le_add hu₁ hu₂).trans ?_
    calc
      _ ≤ 2*d*(4*h * ∫ z in Ico 0 g.ell, m z) :=
        (two_mul d).symm.trans_le (le_mul_of_one_le_right (by positivity) hm)
      _ = _ := by field_simp; ring
  have hmc : Continuous m :=
    marginal_cont b (((hc.smoothX 0).continuousOn.mono subset_closure).pow 2)
  obtain ⟨y,hy,hM,hy'⟩ := choose_center (V:=fun j z => v j z + w j z) (f:=m)
    h hg.length (by positivity : 0 < 8*d/D) hmc (marginal_period hg)
    (pos_of_mul_pos_right (zero_lt_one.trans_le hm) (by positivity))
    (fun j => (hv j).add (hl j))
    (fun _ => (marginal_period hg).add (marginal_period hg))
    (fun j z => add_nonneg (hv' j z) (hl' j z)) he
  refine ⟨y,(√(box h 1 m y))⁻¹,hy,by positivity,?_,?_,?_⟩
  · change _ ^ 2 * box h 1 m y = _
    rw [inv_pow,sq_sqrt hM.le,inv_mul_cancel₀ hM.ne']
  · intro j hj l hℓ
    exact scale_bound hM ((box_le (hv j) ((hv j).add (hl j))
      (fun z => le_add_of_nonneg_right (hl' j z))).trans (hy' _ hj _ hℓ))
  intro j hj l hℓ
  exact scale_bound hM ((box_le (hl j) ((hv j).add (hl j))
    (fun z => le_add_of_nonneg_left (hv' j z))).trans (hy' _ hj _ hℓ))

end Tangential.PowerSelect
