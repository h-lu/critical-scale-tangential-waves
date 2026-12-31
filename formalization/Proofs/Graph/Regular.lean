module
public import Proofs.Graph.Forced

/-! Recovery of the rapid core for the linearized equation with a core
right hand side. The same result covers parameter differentiation. -/
public noncomputable section
namespace Tangential
open Set Rates Galerkin
open scoped ContDiff
variable {V : Line} {c : Cells} {f g w : Field} {T : ℝ}

theorem forced_core (hV : IsUpper V) (hw : Core T w) (hg : Core T g)
    (hf : ContDiff ℝ 2 f) (hp : Period f T) (hB : BoundedField f)
    (he : ∀ x, lap f x = 2*(V x.1-w x)*f x-g x) : Core T f := by
  have hs : ContDiff ℝ ∞ f := by
    let F : ℂ × ℝ → ℝ := fun x => 2*(V (coord x.1).1-w (coord x.1))*x.2-g (coord x.1)
    have hz := coord.contDiff.comp (contDiff_fst (E:=ℂ) (F:=ℝ) (n:=∞))
    have hF : ContDiff ℝ ∞ F :=
      ((contDiff_const.mul ((hV.smooth.comp (contDiff_fst.comp hz)).sub (hw.smooth.comp hz))).mul
        contDiff_snd).sub (hg.smooth.comp hz)
    exact semilinear_smooth hf hF fun z => he (coord z)
  have hr : Rapid (fun _ : Unit => f) := by
    obtain ⟨M,hM⟩ := hw.decay.bounded
    obtain ⟨B,hb⟩ := hB
    intro b hb'
    obtain ⟨C,hC,hg'⟩ := hg.decay.2 b hb'
    have hn : 0 < max B C := hC.trans_le (le_max_right _ _)
    have hh := forced_exp hV hf hM hn hb' (fun x hx => (hb x hx).trans (le_max_left _ _))
      (fun x => (hg' () x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
      he
    exact ⟨_,mul_pos hn (Real.exp_pos _),fun _ x => hh x⟩
  refine ⟨hp,fun n => ?_⟩
  induction n with
  | zero => exact ⟨fun _ => hs,hr⟩
  | succ n ih =>
    apply Higher.next Rapid.gradient ih
    have hx : (fun _ : Unit => lap f) =
        (fun (_ : Unit) (_ : Pt) => (2:ℝ)) *
        ((fun (_ : Unit) => liftLine V) - (fun (_ : Unit) => w)) *
          (fun (_ : Unit) => f) - (fun (_ : Unit) => g) := by
      funext i x; exact he x
    rw [hx]
    exact Higher.sub Rapid.sub (Higher.mul Rapid.add Growth.mul_rapid
      (Higher.mul Growth.add Growth.mul (higher_const Unit 2 n)
        (Higher.sub Growth.sub (upper Unit hV n)
          (Higher.map (fun _ hh => hh.growth) (hw.high n)))) ih) (hg.high n)

namespace Galerkin.Frame
variable (b : Frame c T)

lemma jacobi_core (w a : D T) {x : H T} (h : b.J (b.input w) x = D.embed a) :
    Core T (b.B x) := by
  obtain ⟨hr,he⟩ := b.J_classical w x a h
  refine forced_core b.lines.isUpper w.good a.good hr (b.period x)
    ⟨‖b.B x‖,fun p _ => (b.B x).norm_coe_le_norm p⟩ ?_
  intro p
  have hh := congrFun he p
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine] at hh
  linarith only [hh]

lemma represented {x : H T} (h : Core T (b.B x)) : b.input ⟨_,h⟩ = x :=
  b.B_injective (b.B_val _)

lemma solution_core {r L : ℝ} (hr : 0 < r) (he : r*L = T)
    {x : H T} (h : b.equationMap r x = 0) : Core T (b.B x) := by
  by_cases hz : (b.B x : Field) = 0
  · rw [hz]; exact Core.zero _
  have hs := (b.physical_positive hr he h hz).core b.lines.isUpper ((b.period x).stretch he)
  have hv : r⁻¹*T = L := by rw [← he,inv_mul_cancel_left₀ hr.ne']
  simpa only [stretch_inv hr] using hs.stretch hv

end Galerkin.Frame
end Tangential
