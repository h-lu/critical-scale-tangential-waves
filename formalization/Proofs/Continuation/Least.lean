module
public import Proofs.Continuation.Chart

/-! A shorter period must have finite multiplicity bounded uniformly
near the base orbit. Only finitely many closed conditions are excluded. -/
public noncomputable section
namespace Tangential
open Filter Set Galerkin
open scoped Topology
variable {α : Type*} {l : Filter α} {T : ℝ} {W : Field} {V : Line}
    {F : α → Field} {r : α → ℝ}

lemma Least.no_divisor (h : Least W T) (hf : ∀ p, Tendsto (fun i => F i p) l (𝓝 (W p)))
    (n : ℕ) (hn : 2 ≤ n) : ∀ᶠ i in l, ¬Period (F i) (T/n) := by
  have ht : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hp : ¬Period W (T/n) := fun he =>
    (div_lt_self h.1 ht).not_ge (h.2.2 _ (div_pos h.1 (by linarith)) he)
  rw [Period,funext_iff] at hp
  push Not at hp
  obtain ⟨p,hp⟩ := hp
  filter_upwards [((hf (p.1,p.2+T/n)).sub (hf p)).eventually_ne (sub_ne_zero.mpr hp)] with i hi
  exact fun he => hi (sub_eq_zero.mpr (congrFun he p))

lemma Least.stable (h : Least W T) (hV : IsUpper V)
    (hf : ∀ p, Tendsto (fun i => F i p) l (𝓝 (W p))) (hr : Tendsto r l (𝓝 1))
    (hp : ∀ᶠ i in l, Period (F i) T) (hc : ∀ᶠ i in l, PositiveCell V (stretch (r i) (F i))) :
    ∀ᶠ i in l, Least (stretch (r i) (F i)) (T/r i) := by
  obtain ⟨d,hd,hd'⟩ := hV.period_floor
  let N := ⌈2*T/d⌉₊
  have hall : ∀ᶠ i in l, ∀ n ∈ Icc 2 N, ¬Period (F i) (T/n) :=
    (eventually_all_finite (finite_Icc ..)).mpr fun n hn => h.no_divisor hf n hn.1
  filter_upwards [hall,h.no_divisor hf 2 le_rfl,hr.eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),hp,hc] with i hi h2 hr' hp' hc'
  have hr0 : 0 < r i := by linarith
  have hL := div_pos h.1 hr0
  have he := hp'.stretch (show r i * (T/r i) = T from mul_div_cancel₀ _ hr0.ne')
  have hv : Varies (stretch (r i) (F i)) := by
    by_contra hz
    apply h2
    ext p
    have ht (z : ℝ) : stretch (r i) (F i) (p.1,z/r i) = F i (p.1,z) := by
      rw [stretch_apply,mul_div_cancel₀ _ hr0.ne']
    exact not_ne_iff.mp fun hn => hz ⟨p.1,(p.2+T/(2:ℕ))/r i,p.2/r i,by rwa [ht,ht]⟩
  obtain ⟨t,ht⟩ := hc'.least_of_period hV hv hL he
  obtain ⟨n,hn,hen⟩ := ht.repeat hL he
  rcases hn.eq_or_lt with h1|hn'
  · subst n
    rw [Nat.cast_one,one_mul] at hen
    rwa [hen]
  have hn0 : (0:ℝ) < n := by positivity
  have hbound : (n:ℝ) ≤ 2*T/d := by
    rw [le_div_iff₀ hd]
    calc
      (n:ℝ)*d ≤ n*t := mul_le_mul_of_nonneg_left (hd' _ hc' hv _ ht.1 ht.2.1) hn0.le
      _ = T/r i := hen.symm
      _ ≤ 2*T := by rw [div_le_iff₀ hr0]; nlinarith only [h.1,hr']
  have hnN : n ≤ N := by exact_mod_cast hbound.trans (Nat.le_ceil _)
  have hh : (r i)⁻¹*(T/n) = t := by
    rw [← mul_div_assoc,inv_mul_eq_div,hen,mul_div_cancel_left₀ _ hn0.ne']
  have hp0 := ht.2.1.stretch hh
  rw [stretch_inv hr0] at hp0
  exact (hi n ⟨hn',hnN⟩ hp0).elim

end Tangential
