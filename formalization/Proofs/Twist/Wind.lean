module
public import Proofs.Twist.Upper
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! Quasiperiodic extension of a nodal half-period. The multiplier
is constant on each lift. At a seam the extended jet is locally one
constant times the original restricted jet, including on the axis. -/
@[expose] public noncomputable section
namespace Tangential.Twist
open Floquet MeasureTheory Set Repeat Nodal
open scoped Topology
variable {T β : ℝ} {i : ℕ} {f g : Field} {x : Pt}

def wind (T β : ℝ) (f : Field) : CField :=
  fun p => (multiplier β)^⌊p.2/T⌋ * (f p : ℂ)
def windJet (T β : ℝ) (u : Jet) : CJet :=
  (wind T β u.1,wind T β u.2.1,wind T β u.2.2)

lemma wind_period (ht : 0 < T) (hp : Period f T) : Twisted T β (wind T β f) := by
  intro s z
  simp only [wind,add_div,div_self ht.ne',Int.floor_add_one,zpow_add₀ (mul_ne _),
    zpow_one,show f (s,z+T) = _ from congrFun hp (s,z)]
  ring

lemma wind_base (ht : 0 < T) (f : Field) (β : ℝ) (hx : x ∈ slab T) :
    wind T β f x = (f x : ℂ) := by
  have hh : x.2/T ∈ Ico 0 1 := ⟨(div_pos hx.1 ht).le,(div_lt_one ht).mpr hx.2⟩
  rw [wind,Int.floor_eq_zero_iff.mpr hh,zpow_zero,one_mul]

lemma wind_constant (ht : 0 < T) (hi : i < 2) (x : Pt) :
    ∃ (S : TopologicalSpace.Opens Pt) (k : ℤ), x ∈ S ∧
      ∀ y ∈ S, y ∈ arc T (T/2) i → ⌊y.2/T⌋ = k := by
  let a := (i:ℝ)*(T/2)
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico ht x.2 (a-T/4)
  let S : Set Pt := {y | y.2-k • T ∈ Ioo (a-T/2) (a+T)}
  have hS : IsOpen S := isOpen_Ioo.preimage (continuous_snd.sub continuous_const)
  refine ⟨⟨S,hS⟩,k,⟨by linarith only [ht,hk.1],by linarith only [ht,hk.2]⟩,?_⟩
  rintro y (hy : y ∈ S) ⟨m,hm⟩
  have hr : y.2-m • T ∈ Ioo a (a+T/2) := by
    simpa only [a,seg,Nat.cast_succ,add_mul,one_mul] using hm
  have he : m = k := by
    apply le_antisymm
    · by_contra! h
      have h1 : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
      have h2 := hy.2
      have h3 := hr.1
      simp only [zsmul_eq_mul] at h2 h3
      linarith only [h2,h3,mul_le_mul_of_nonneg_right h1 ht.le]
    by_contra! h
    have h1 : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
    have h2 := hy.1
    have h3 := hr.2
    simp only [zsmul_eq_mul] at h2 h3
    linarith only [h2,h3,mul_le_mul_of_nonneg_right h1 ht.le]
  subst m
  have hz := inside (half_pos ht) (show T = ((2:ℕ):ℝ)*(T/2) by push_cast; ring) hi hm
  rw [zsmul_eq_mul,mem_Ioo] at hz
  rw [Int.floor_eq_iff,le_div_iff₀ ht,div_lt_iff₀ ht]
  constructor <;> linarith only [hz.1,hz.2]

lemma wind_partial {e : Pt} (ht : 0 < T) (hi : i < 2) (L : ℂ → ℝ)
    (hL : ∀ z (r : ℝ), L (z*r) = L z * r)
    (hf : Partial e f g) (hs : ∀ x, x ∉ arc T (T/2) i → f x = 0 ∧ g x = 0) :
    Partial e (L ∘ wind T β f) (L ∘ wind T β g) := by
  refine TauCeti.hasWeakLineDerivOn_iff_locally.mpr fun x _ => ?_
  obtain ⟨S,k,hx,hk⟩ := wind_constant ht hi x
  let a := L (multiplier β ^ k)
  have ha {u : Field} (hu : ∀ p, p ∉ arc T (T/2) i → u p = 0) :
      a • u =ᵐ[volume.restrict (S : Set Pt)] L ∘ wind T β u := by
    filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with p hp
    simp only [Function.comp_apply,wind,hL,Pi.smul_apply,smul_eq_mul]
    by_cases he : p ∈ arc T (T/2) i
    · rw [hk p hp he]
    simp [hu p he]
  have h := (hf.const_smul a).mono (show S ≤ ⊤ from le_top)
  exact ⟨S,hx,(h.congr_ae (ha fun p hp => (hs p hp).1)).congr_ae_deriv
    (ha fun p hp => (hs p hp).2)⟩

lemma wind_weak (ht : 0 < T) (hi : i < 2) (h : Side (arc T (T/2) i) f)
    (L : ℂ → ℝ) (hL : ∀ z (r : ℝ), L (z*r) = L z * r) :
    WeakJet univ (splitJet L (windJet T β (part (arc T (T/2) i) f))) := by
  obtain ⟨hx,hy⟩ := weak_jet_iff.mp h.weak
  exact weak_jet_iff.mpr
    ⟨wind_partial ht hi L hL hx (fun x h => by simp [part,h]),
      wind_partial ht hi L hL hy (fun x h => by simp [part,h])⟩

end Tangential.Twist
