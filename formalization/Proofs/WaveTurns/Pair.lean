module
public import Proofs.WaveTurns.Full
public import Proofs.WaveSpatial.Estimates

/-! Comparison of the derivative pair with the reference rotation counts both types of extrema. -/
@[expose] public noncomputable section
namespace Tangential.WaveTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open  Turns Deformation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ}  {x : Pt} {Z : Pt}

variable {f q θ : Line} {X Y : ℝ → Pt} {i j : ℕ} {L C B e : ℝ} {v : ℝ → ℂ}

def rotor (θ : Line) : ℝ → Pt := fun y => (sin (θ y),cos (θ y))

def Test (f θ : Line) := ∀ y,
    0 < -sin (θ y) * deriv f y ∨ 0 < -cos (θ y) * deriv (deriv f) y

lemma rotor_count (hc : Continuous θ) (hp : ∀ y, θ (y+L) = θ y + n*tau) :
    Loop L (rotor θ) ∧ turns L (rotor θ) = 2*n := by
  have hl : Loop L (rotor θ) := by
    refine ⟨(Real.continuous_sin.comp hc).prodMk (Real.continuous_cos.comp hc),fun t => ?_,fun t he => ?_⟩
    · rw [rotor,rotor,hp,tau]
      exact Prod.ext (sin_periodic.nat_mul n _) (cos_periodic.nat_mul n _)
    have hs : sin (θ t) = 0 := congrArg Prod.fst he
    have ht : cos (θ t) = 0 := congrArg Prod.snd he
    have ha := sin_sq_add_cos_sq (θ t)
    simp [hs,ht] at ha
  have hv : Lift (rotor θ) (fun t => (θ t : ℂ)*Complex.I) :=
    ⟨(Complex.continuous_ofReal.comp hc).mul continuous_const,fun t => Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)⟩
  refine ⟨hl,?_⟩
  have he : θ L = θ 0 + n*tau := by simpa only [zero_add] using hp 0
  rw [hl.count hv,Complex.sub_im]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_one,mul_zero,add_zero,he,add_sub_cancel_left]
  have hh : (n:ℝ)*tau/π = ((2*n:ℕ):ℝ) := by
    push_cast
    rw [tau]
    field_simp
  rw [hh,Int.floor_natCast,Int.toNat_natCast]

lemma segment_ne {a b s : ℝ} (hh : 0 < a*b) (hs : s ∈ Icc (0:ℝ) 1) :
    (1-s)*a+s*b ≠ 0 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hh.ne'
  have hb := mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg a)
  intro he
  rcases hs.1.eq_or_lt with h|h
  · rw [← h] at he
    exact ha (by simpa using he)
  linarith only [mul_pos h hh,hb,congrArg (fun z => a*z) he]

lemma compare (hf : Test f θ) (t : ℝ) :
    Avoids (rotor θ t) (Turns.data 1 (deriv (-f)) t) := by
  intro s hs he
  have hd : deriv (-f) = -deriv f := funext fun _ => deriv.neg
  rw [hd] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,rotor,
    Turns.data,one_mul,Pi.neg_apply,deriv.neg,Prod.fst_zero,Prod.snd_zero] at hx hy
  rcases hf t with h|h
  · exact segment_ne (by rwa [mul_neg,← neg_mul]) hs hx
  exact segment_ne (by rwa [mul_neg,← neg_mul]) hs hy

lemma count (hL : 0 < L) (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f L)
    (hc : Continuous θ) (hp : ∀ y, θ (y+L) = θ y + n*tau) (ht : Test f θ) :
    Maxima f L n ∧ Minima f L n := by
  obtain ⟨hx,hk⟩ := rotor_count hc hp
  have hn : ∀ t, Turns.data 1 (deriv (-f)) t ≠ 0 := fun t => by
    simpa using compare ht t 1 ⟨zero_le_one,le_rfl⟩
  have hneg : Function.Periodic (-f) L := hper.comp Neg.neg
  have hv := Loop.data_of hneg.deriv
    ((contDiff_infty_iff_deriv.mp hf.neg).2.of_le (by simp)) hn
  have hc' := (hx.equal hv (compare ht)).symm.trans hk
  have hm := minima hL hf.neg hv hc'
  have he (t : ℝ) : Turns.data 1 (deriv (-f)) t = (-1:ℝ) • Turns.data 1 (deriv f) t := by
    rw [show deriv (-f) = -deriv f from funext fun _ => deriv.neg]
    simp [Turns.data,deriv.neg]
  have hu : Loop L (Turns.data 1 (deriv f)) := by
    apply Loop.data_of hper.deriv ((contDiff_infty_iff_deriv.mp hf).2.of_le (by simp))
    intro t hz
    exact hn t (by rw [he,hz,smul_zero])
  refine ⟨?_,minima hL hf hu ((hu.scale hv (by norm_num : (-1:ℝ) ≠ 0) he).trans hc')⟩
  have ha (x : ℝ) : IsLocalMin (fun t => -f t) x ↔ IsLocalMax f x :=
    ⟨fun h => by simpa using h.neg,fun h => h.neg⟩
  simpa only [Minima,Maxima,ha] using hm

end Tangential.WaveTurns
