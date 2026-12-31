module
public import Proofs.Radial.Deficit

/-! Tangential half strips and the iterated signs of -∂z W. -/
@[expose] public noncomputable section
namespace Tangential
open Set
open scoped ContDiff

structure HalfStrip (W : Field) (S : Set ℝ) : Prop where
  span : S = Ici 0 ∨ ∃ d : ℝ, 0 < d ∧ S = Icc 0 d
  pos : ∀ s : ℝ, ∀ z ∈ interior S, dy W (s,z) < 0
  ends : ∀ z ∈ S, z ∉ interior S → ∀ s, dy W (s,z) = 0

variable {V : Line} {W : Field} {S : Set ℝ} {x : Pt} {n : ℕ}

lemma WaveOrPulse.strip (h : WaveOrPulse V W) (hV : IsUpper V) :
    ∃ S, HalfStrip W S := by
  have h0 := (h.even hV).dy_zero (h.positive.axial hV).diff
  rcases h with ⟨T,h⟩|⟨h,hc⟩
  · refine ⟨Icc 0 (T/2),.inr ⟨T/2,half_pos h.2.1,rfl⟩,?_,?_⟩
    · rw [interior_Icc]; exact h.2.2.2.2
    rw [interior_Icc]
    intro z hz he
    rcases hz.1.eq_or_lt with hd|hd
    · rw [← hd]; exact h0
    rw [hz.2.eq_or_lt.resolve_right (fun ht => he ⟨hd,ht⟩)]
    exact h.dy_half
  refine ⟨Ici 0,.inl rfl,?_,?_⟩
  · rw [interior_Ici]; exact (h.shape hV hc).2
  rw [interior_Ici]
  intro z hz he
  rw [← (mem_Ici.mp hz).eq_or_lt.resolve_right he]
  exact h0

lemma HalfStrip.closed (h : HalfStrip W S) : IsClosed S := by
  rcases h.span with rfl|⟨_,_,rfl⟩
  · exact isClosed_Ici
  exact isClosed_Icc
lemma HalfStrip.nonneg (h : HalfStrip W S) {z : ℝ} (hz : z ∈ S) : 0 ≤ z := by
  rcases h.span with rfl|⟨_,_,rfl⟩
  · exact hz
  exact hz.1
lemma HalfStrip.start (h : HalfStrip W S) :
    ∃ d : ℝ, 0 < d ∧ Icc 0 d ⊆ S := by
  rcases h.span with rfl|⟨d,hd,rfl⟩
  · exact ⟨1,one_pos,fun _ hx => hx.1⟩
  exact ⟨d,hd,Subset.rfl⟩

lemma Gamma_zero : Gamma 0 = 0 := by
  ext s
  simp [Gamma]

lemma radial_vanish {f : Field} {z : ℝ} (h : ∀ s, f (s,z) = 0) (n : ℕ) (s : ℝ) :
    radial^[n] f (s,z) = 0 := by
  have h0 : (fun s => f (s,z)) = 0 := funext h
  have hh := radial_section f n z
  rw [h0,Function.iterate_fixed Gamma_zero] at hh
  exact congrFun hh s

namespace Radial

lemma lap_velocity (hw : PositiveCell V W) (hV : IsUpper V) :
    lap (-dy W) = (2:ℝ) • ((-dy W) * (liftLine V - W)) := by
  ext x
  rw [lap_neg,Pi.neg_apply,hw.lap_dy_eq hV]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,liftLine]
  ring

lemma velocity_rapid (hw : PositiveCell V W) (hV : IsUpper V) (n : ℕ)
    (b : ℝ) (hb : 0 < b) : Control (-b) (radial^[n] (-dy W)) := by
  rw [(hw.axial hV).dy.iter_neg]
  exact (rapid_iter (hw.axial hV).dy (fun i => (hw.higher hV (i+1)).2.2) n b hb).neg

lemma linear_iter (hw : PositiveCell V W) (hV : IsUpper V) {f : Field} (hf : Axial f)
    (hx : 0 ≤ x.1) (hi : ∀ i < n, 0 ≤ radial^[i] f x) :
    radial^[n] ((2:ℝ) • (f * (liftLine V - W))) x ≤ 2*(V x.1-W x)*radial^[n] f x := by
  have hc := hV.axial.sub (hw.axial hV)
  rw [(hf.mul hc).iter_smul,Pi.smul_apply,smul_eq_mul]
  have hp := hf.prod_right_nonpos hc hi (fun i hh _ => coeff hw hV i hh hx)
  rw [Pi.sub_apply,liftLine] at hp
  linarith only [hp]

theorem velocity (hw : PositiveCell V W) (hV : IsUpper V) (hs : HalfStrip W S)
    (n : ℕ) : ∀ x : Pt, 0 ≤ x.1 → x.2 ∈ S → 0 ≤ radial^[n] (-dy W) x := by
  have hz : ∀ z ∈ S, z ∉ interior S → ∀ s, (-dy W) (s,z) = 0 :=
    fun z hz hi s => by rw [Pi.neg_apply,hs.ends z hz hi s,neg_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · intro x _ hx
      by_cases h : x.2 ∈ interior S
      · exact neg_nonneg.mpr (hs.pos _ _ h).le
      exact (hz _ hx h x.1).ge
    refine max_iter hw hV hn hs.closed (hw.axial hV).dy.neg (velocity_rapid hw hV n)
      (fun x _ hx h => (radial_vanish (hz _ hx h) _ x.1).ge) ?_
    intro y hy h
    rw [lap_velocity hw hV]
    exact linear_iter hw hV (hw.axial hV).dy.neg hy.le
      (fun i hi => ih i hi y hy.le (interior_subset h))

end Radial
end Tangential

