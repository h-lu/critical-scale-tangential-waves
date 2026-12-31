module
public import Proofs.CapLimit.Momentum

/-! Exclusion of the entire bounded kernel and the uniform all-orders remainder estimate. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

open PhaseInterior PhaseSection PhaseBracket PhaseFlux
open PhaseDecay hiding wave

open CylColumns PhaseGraph

lemma linear (d : Built g c A I₀) (y I α a b : ℝ) (x : Pt) :
    CylNear.leadE d 1 y I α (a,b) x =
      a * CylNear.leadE d 1 y I α er x + b * CylNear.leadE d 1 y I α et x := by
  have he (θ : ℝ) : dir (a,b) θ = a • dir er θ + b • dir et θ := by
    ext <;> simp [dir,PhaseSection.insert,arm,phaseDir,spin,er,et] <;> ring
  simp only [CylNear.leadE,he,map_add,map_smul,smul_eq_mul]

lemma modes (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀)
    (hf : BoundedField f ∧ ContDiff ℝ 2 f ∧ ∀ x, -lap f x + CylNear.frozen g c 1 y I α x*f x = 0) :
    ∃ Z : Pt, (I = 0 ∨ Z.1 = 0) ∧ f = CylNear.leadE d 1 y I α Z := by
  have hr : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  rcases hi.1.eq_or_lt with h|h
  · obtain ⟨a,b,he⟩ := CylNear.kernel d hr hi hf
    exact ⟨(a,b),.inl h.symm,funext fun x => (he x).trans (linear d y I α a b x).symm⟩
  have hv := (d.act.frozen g d.geo 1 hr y I ⟨hi.1,hi.2.trans_lt d.range.2⟩ α f).mp hf
  rw [ite_eq_left h] at hv
  obtain ⟨b,hb⟩ := hv
  refine ⟨(0,b*√(2*I)),.inr rfl,funext fun x => ?_⟩
  rw [linear,hb,CylNear.angular_column d hr hi,zero_mul,zero_add,mul_assoc]

theorem Limit.impossible (H : Limit w s y I α) : False := by
  obtain ⟨σ,f,hσ,ht,hf,hp⟩ := H.compact
  obtain ⟨Z,hz,rfl⟩ := modes d H.act hf
  have he := detect d (CapEmbed.disk H.act y α) (Z:=spin α Z)
    (fun q hq => by
      have hu := (H.subseq hσ).orthogonal ht hq
      rw [cauchy_lead d H.act hz] at hu
      exact hu)
  have hh := spin_add (-α) α Z
  rw [he,neg_add_cancel] at hh
  have hZ : Z = 0 := by simpa [spin] using! hh
  rw [hZ,show (0 : Pt) = (0,0) from rfl,linear] at hp
  norm_num at hp

theorem absorbed (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    Absorbed d B := by
  by_contra hf
  obtain ⟨a,D,w,s,y,I,α,H⟩ := sequence d hl hb hf
  exact H.impossible

end Tangential.CapSample
