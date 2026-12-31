module
public import Proofs.FrozenFull

/-! The unweighted Neumann form space on an open subset of the
plane. The two distribution identities cut out a closed subspace
of three mass spaces. Tests need compact support in the open set,
but the elements of the form space have no trace constraint. -/
@[expose] public noncomputable section
namespace Tangential.Wall
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

abbrev μ (S : Set Pt) : Measure Pt := volume.restrict S
abbrev H (S : Set Pt) := Lp ℝ 2 (μ S)
abbrev L (S : Set Pt) (f : Field) := MemLp f 2 (μ S)
abbrev Triple (S : Set Pt) := WithLp 2 (H S × WithLp 2 (H S × H S))
abbrev Test (S : Set Pt) := {φ : Field // testOn S φ}

variable {S : Set Pt} {u v : H S} {f g : Field}

lemma loc (h : L S f) : LocallyIntegrableOn f S :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable (by norm_num))

lemma inner_eq (hu : ⇑u =ᵐ[μ S] f) (hv : ⇑v =ᵐ[μ S] g) :
    ⟪u,v⟫ = ∫ p in S, f p*g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with p h k
  simp only [Real.inner_apply,h,k]

lemma inner_rep (u v : H S) : ⟪u,v⟫ = ∫ p in S, u p*v p :=
  inner_eq EventuallyEq.rfl EventuallyEq.rfl

lemma sq_eq (hu : ⇑u =ᵐ[μ S] f) : ‖u‖^2 = sqMass S f := by
  rw [← real_inner_self_eq_norm_sq,inner_eq hu hu]
  simp only [sqMass,sq]

lemma testL (φ : Test S) : L S φ.val :=
  φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
lemma testX (φ : Test S) : L S (dx φ.val) :=
  (dx_smooth φ.property.1).continuous.memLp_of_hasCompactSupport
    (Trace.compact_x (φ.property.1.of_le (by simp)) φ.property.2.1)
lemma testY (φ : Test S) : L S (dy φ.val) :=
  (dy_smooth φ.property.1).continuous.memLp_of_hasCompactSupport
    (Trace.compact_y (φ.property.1.of_le (by simp)) φ.property.2.1)

def valL (S : Set Pt) : Triple S →L[ℝ] H S := WithLp.fstL 2 ℝ _ _
def xL (S : Set Pt) : Triple S →L[ℝ] H S :=
  (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
def yL (S : Set Pt) : Triple S →L[ℝ] H S :=
  (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)

def tx (φ : Test S) : Triple S →L[ℝ] ℝ :=
  (innerSL ℝ ((testL φ).toLp _)).comp (xL S) + (innerSL ℝ ((testX φ).toLp _)).comp (valL S)
def ty (φ : Test S) : Triple S →L[ℝ] ℝ :=
  (innerSL ℝ ((testL φ).toLp _)).comp (yL S) + (innerSL ℝ ((testY φ).toLp _)).comp (valL S)

def graph (S : Set Pt) : Submodule ℝ (Triple S) :=
  ⨅ φ : Test S, (tx φ).ker ⊓ (ty φ).ker

lemma closed (S : Set Pt) : IsClosed (graph S : Set (Triple S)) := by
  rw [graph,Submodule.coe_iInf]
  exact isClosed_iInter fun φ => (tx φ).isClosed_ker.inter (ty φ).isClosed_ker

instance complete (S : Set Pt) : CompleteSpace (graph S) := (closed S).completeSpace_coe

def J (S : Set Pt) : graph S →L[ℝ] H S := (valL S).comp (graph S).subtypeL
def X (S : Set Pt) : graph S →L[ℝ] H S := (xL S).comp (graph S).subtypeL
def Y (S : Set Pt) : graph S →L[ℝ] H S := (yL S).comp (graph S).subtypeL

lemma J_le (u : graph S) : ‖J S u‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.val
lemma X_le (u : graph S) : ‖X S u‖ ≤ ‖u‖ :=
  (WithLp.norm_fst_le _ u.val.snd).trans (WithLp.norm_snd_le _ u.val)
lemma Y_le (u : graph S) : ‖Y S u‖ ≤ ‖u‖ :=
  (WithLp.norm_snd_le _ u.val.snd).trans (WithLp.norm_snd_le _ u.val)

lemma graph_inner (u v : graph S) :
    ⟪u,v⟫ = ⟪J S u,J S v⟫ + (⟪X S u,X S v⟫ + ⟪Y S u,Y S v⟫) := by
  change ⟪u.val,v.val⟫ = _
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]; rfl

lemma graph_norm (u : graph S) :
    ‖u‖^2 = ‖J S u‖^2 + (‖X S u‖^2 + ‖Y S u‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using graph_inner u u

lemma mem_iff {t : Triple S} {w : Jet} (hv : ⇑(valL S t) =ᵐ[μ S] w.1)
    (hx : ⇑(xL S t) =ᵐ[μ S] w.2.1) (hy : ⇑(yL S t) =ᵐ[μ S] w.2.2) :
    t ∈ graph S ↔ HOne S w := by
  have hw : SquareJet S w := ⟨(Lp.memLp _).ae_eq hv,(Lp.memLp _).ae_eq hx,(Lp.memLp _).ae_eq hy⟩
  simp only [graph,Submodule.mem_iInf,Submodule.mem_inf,HOne,WeakJet,hw,loc hw.1,loc hw.2.1,
    loc hw.2.2,true_and,and_true,Subtype.forall]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  let φ : Test S := ⟨g,hg⟩
  change (⟪(testL φ).toLp _,xL S t⟫ + ⟪(testX φ).toLp _,valL S t⟫ = 0 ∧
    ⟪(testL φ).toLp _,yL S t⟫ + ⟪(testY φ).toLp _,valL S t⟫ = 0) ↔ _
  rw [real_inner_comm,real_inner_comm (valL S t) _,real_inner_comm (yL S t) _,
    real_inner_comm (valL S t) _,inner_eq hx (testL φ).coeFn_toLp,
    inner_eq hy (testL φ).coeFn_toLp,inner_eq hv (testX φ).coeFn_toLp,
    inner_eq hv (testY φ).coeFn_toLp,add_eq_zero_iff_eq_neg,add_eq_zero_iff_eq_neg]

end Tangential.Wall
