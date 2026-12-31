module
public import Proofs.Wall.Weak

/-! Density in mass, the shifted inverse with unit potential,
and the unshifted weak Neumann equation in jet coordinates. -/
@[expose] public noncomputable section
namespace Tangential.Wall
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {S : Set Pt} {u v : graph S} {f : H S} {F : Field} {a : Jet}

lemma test_total (hs : IsOpen S) (h : ∀ φ : Test S, ⟪(testL φ).toLp _,f⟫ = 0) : f = 0 := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (μ S)).symm
  rw [EventuallyEq,ae_restrict_iff' hs.measurableSet]
  apply hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero (loc (Lp.memLp f))
  intro g hg hc ht
  let φ : Test S := ⟨g,hg,hc,ht⟩
  have he := h φ
  rw [inner_eq (testL φ).coeFn_toLp EventuallyEq.rfl] at he
  change (∫ p, g p * f p) = 0
  change (∫ p in S, g p * f p) = 0 at he
  simpa only [mul_comm] using (show (∫ p, f p * g p) = 0 by
    rw [← compact_eq ht]; simpa only [mul_comm] using he)

lemma dense (hs : IsOpen S) : DenseRange (J S) := by
  let R := LinearMap.range (J S).toLinearMap
  have he : Rᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply test_total hs
    intro φ
    obtain ⟨v,hv⟩ := encode (test_form hs φ)
    have hh : J S v = (testL φ).toLp _ := Lp.ext (hv.val.trans (testL φ).coeFn_toLp.symm)
    exact (R.mem_orthogonal f).mp hf _ ⟨v,hh⟩
  have ht : R.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,he,Submodule.bot_orthogonal_eq_top]
  change Dense (R : Set (H S))
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,ht,Submodule.top_coe]

def Poisson (u : graph S) (f : H S) : Prop :=
  ∀ v : graph S, ⟪X S u,X S v⟫ + ⟪Y S u,Y S v⟫ = ⟪f,J S v⟫

def equation (S : Set Pt) (a : Jet) (F : Field) : Prop :=
  ∀ b : Jet, HOne S b → (∫ p in S, a.2.1 p*b.2.1 p) + (∫ p in S, a.2.2 p*b.2.2 p) =
    ∫ p in S, F p*b.1 p

lemma poisson_iff (ha : Rep u a) (hf : ⇑f =ᵐ[μ S] F) :
    Poisson u f ↔ equation S a F := by
  constructor
  · intro h b hb
    obtain ⟨v,hv⟩ := encode hb
    rw [← inner_eq ha.x hv.x,← inner_eq ha.y hv.y,← inner_eq hf hv.val]
    exact h v
  intro h v
  rw [inner_eq ha.x EventuallyEq.rfl,inner_eq ha.y EventuallyEq.rfl,inner_eq hf EventuallyEq.rfl]
  exact h _ (represents v).form

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma adj_exists (A : E →L[ℝ] F) : ∃ B : F →L[ℝ] E, ∀ f v, ⟪B f,v⟫ = ⟪f,A v⟫ :=
  ⟨A.adjoint,fun f v => A.adjoint_inner_left v f⟩
end

lemma inverse_exists (S : Set Pt) :
    ∃ R : H S →L[ℝ] graph S, ∀ f v, ⟪R f,v⟫ = ⟪f,J S v⟫ :=
  adj_exists (E:=graph S) (F:=H S) (J S)

def inverse (S : Set Pt) : H S →L[ℝ] graph S := (inverse_exists S).choose

lemma inverse_pair (f : H S) (v : graph S) : ⟪inverse S f,v⟫ = ⟪f,J S v⟫ :=
  (inverse_exists S).choose_spec f v

lemma inverse_poisson (f : H S) : Poisson (inverse S f) (f-J S (inverse S f)) := by
  intro v
  rw [inner_sub_left,← inverse_pair,graph_inner,add_sub_cancel_left]

lemma inverse_bound (f : H S) : ‖inverse S f‖ ≤ ‖f‖ := by
  have he := real_inner_le_norm f (J S (inverse S f))
  rw [← inverse_pair,real_inner_self_eq_norm_sq] at he
  nlinarith only [norm_nonneg f,norm_nonneg (inverse S f),
    he.trans (mul_le_mul_of_nonneg_left (J_le _) (norm_nonneg _))]

lemma inverse_unique (h : Poisson u f) : inverse S (f + J S u) = u := by
  apply ext_inner_right ℝ
  intro v
  rw [inverse_pair,inner_add_left,← h,graph_inner,add_comm]

end Tangential.Wall
