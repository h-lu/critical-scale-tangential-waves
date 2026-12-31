module
public import Proofs.PairLimit.Physical

/-! Lift the limiting first graph coordinate and undo the weight where possible. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace PairMode Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

variable {d : Family g h u R} {f : Field}

variable {θ A : ℕ → ℝ} {z : graph g.Ω} {X : ℕ → space b}

variable {V : ℕ → space d.tube} {p : space d.tube}


lemma lift_eigen (b : Setup g h R) (he : S.Eigen z a) (hz : 0 < ‖J g.Ω z‖^2) :
    ∃ y : space b, front b y = z := by
  obtain ⟨f,hf,hr⟩ := S.as_mode he hz
  obtain ⟨y,hy,_⟩ := PairMode.lift_exists b hr (hf.1.1.mono subset_closure)
  exact ⟨y,hy⟩

lemma fill_endpoint (he : S.Eigen z a) (hz : 0 < ‖J g.Ω z‖^2) (hb : back b x = 0) :
    ∃ y : space b, front b y = z ∧ back b x = ReflectLevel.right 1 • back b y := by
  obtain ⟨y,hy⟩ := lift_eigen b he hz
  have hr₁ : ReflectLevel.right 1 = 0 := by norm_num [ReflectLevel.right]
  exact ⟨y,hy,hb.trans ((congrArg (fun s : ℝ => s • back b y) hr₁).trans
    (zero_smul ℝ (back b y))).symm⟩

lemma restore (hl : Limits θ V z p) (ht : Tendsto θ atTop (𝓝 η))
    (hη : η ∈ Icc (0:ℝ) 1) (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1) (ha : Tendsto A atTop (𝓝 a))
    (hm : ∀ i, UnitMode d.tube d.S (θ i) (A i) (V i)) :
    ∃ y : space d.tube, front d.tube y = z ∧
      back d.tube p = ReflectLevel.right η • back d.tube y := by
  rcases hη.2.eq_or_lt with rfl | hi
  · exact fill_endpoint (recover (d:=d) hl ht hθ ha hm)
      (retained (d:=d) hl ht hθ hm) (erase (d:=d) hl ht)
  have hr : 0 < ReflectLevel.right η := half_pos (sub_pos.mpr hi)
  refine ⟨(ReflectLevel.right η)⁻¹ • p,?_,?_⟩
  · simp only [map_smul,hl.head ht,inv_smul_smul₀ hr.ne']
  · simp only [map_smul,smul_inv_smul₀ hr.ne']

lemma eval_eq {v : space b} (hf : front b v = z)
    (hb : back b x = ReflectLevel.right η • back b v) (L : Form g) (y : space b) :
    eval L η z x y = combination L η v y := by
  simp only [eval,combination,← hf,hb,map_smul,smul_apply,smul_eq_mul]

lemma positive (hη : η ∈ Icc (0:ℝ) 1) (hf : front b x = z) (hz : 0 < ‖J g.Ω z‖^2) :
    0 < ‖injection b η x‖^2 := by
  have hp : 0 < ‖first b x‖^2 := by
    change 0 < ‖J g.Ω (front b x)‖^2
    rwa [hf]
  exact (add_pos_of_pos_of_nonneg (mul_pos (weights hη).1 hp)
    (mul_nonneg (weights hη).2 (sq_nonneg _))).trans_eq (PairSpace.square hη x).symm

lemma limit_mode (hl : Limits θ V z p) (ht : Tendsto θ atTop (𝓝 η))
    (hη : η ∈ Icc (0:ℝ) 1) (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1) (ha : Tendsto A atTop (𝓝 a))
    (hm : ∀ i, UnitMode d.tube d.S (θ i) (A i) (V i)) :
    ∃ y : space d.tube, front d.tube y = z ∧
      g.reflectedMode h u R η a (PairSpace.pair y) := by
  obtain ⟨v,hf,hb⟩ := restore (d:=d) hl ht hη hθ ha hm
  refine ⟨v,hf,((chosen v).mode d.S hη).mpr
    ⟨positive hη hf (retained (d:=d) hl ht hθ hm),fun y => ?_⟩⟩
  exact (eval_eq hf hb d.S.B y).symm.trans ((hl.equation ht hθ ha hm y).trans
    (congrArg ((a+d.S.offset) * ·)
      ((eval_eq hf hb (M g) y).trans (dot hη v y).symm)))

end Tangential.PairLimit
