module
public import Proofs.CapEmbed.Separate

/-! Bounds for the differential and its first variation in both Cartesian phase directions. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

def axes := ({ex,ey} : Set Point)

structure Control (d : Built g c A I₀) (h C : ℝ) : Prop where
  valid : d.Valid h
  pos : 0 < C
  first : ∀ p ∈ zone I₀, ∀ q ∈ axes, ‖col d h q p‖ ≤ C
  second : ∀ p ∈ zone I₀, ∀ q ∈ axes, ∀ w ∈ axes, ‖fderiv ℝ (col d h q) p w‖ ≤ C
  area : ∀ p ∈ zone I₀, |skew (col d h ex p) (col d h ey p) + 1| ≤ 1/4

lemma both {P : Point → Prop} (hx : P ex) (hy : P ey) : ∀ q ∈ axes, P q := by
  rintro q (rfl | h)
  · exact hx
  exact (mem_singleton_iff.mp h).symm ▸ hy

lemma controlled (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Control d h C := by
  obtain ⟨a,ha,h₁⟩ := col_bound d ex
  obtain ⟨b,hb,h₂⟩ := col_bound d ey
  obtain ⟨u,hu,h₃⟩ := second_bound d ex ex
  obtain ⟨v,hv,h₄⟩ := second_bound d ex ey
  obtain ⟨x,hx,h₅⟩ := second_bound d ey ex
  obtain ⟨y,hy,h₆⟩ := second_bound d ey ey
  let M := a+b+u+v+x+y
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,d.valid,area_bound d] with h ha' hb' hu' hv' hx' hy' hh ht
  refine ⟨hh,hM,fun p hp => both ?_ ?_,fun p hp => both (both ?_ ?_) (both ?_ ?_),ht⟩
  all_goals unfold M; linarith [ha' p hp,hb' p hp,hu' p hp,hv' p hp,hx' p hp,hy' p hp]

lemma vector_bound {T : Point →L[ℝ] Space} (_hc : 0 ≤ C) (ht : ∀ q ∈ axes, ‖T q‖ ≤ C) (v : Pt) :
    ‖T (phaseDir v)‖ ≤ 2*C*‖v‖ := by
  rw [along,two_mul,add_mul,mul_comm C]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul (norm_fst_le _) (ht _ (Or.inl rfl)) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le _) (ht _ (Or.inr rfl)) (norm_nonneg _) (norm_nonneg _))

lemma Control.column (hc : Control d h C) (hp : p ∈ zone I₀) (v : Pt) :
    ‖col d h (phaseDir v) p‖ ≤ 2*C*‖v‖ := by
  rw [← sheet_d hc.valid hp]
  exact vector_bound hc.pos.le (fun q hq => by rw [sheet_d hc.valid hp]; exact hc.first _ hp _ hq) v

lemma Control.next (hc : Control d h C) (hp : p ∈ zone I₀) (hq : q ∈ axes) (v : Pt) :
    ‖fderiv ℝ (col d h q) p (phaseDir v)‖ ≤ 2*C*‖v‖ :=
  vector_bound hc.pos.le (hc.second _ hp _ hq) v

end Tangential.CapProject
