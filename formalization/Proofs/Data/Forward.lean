module
public import Proofs.Data.Functional

/-! A zero of Φ forces the entire forward half-plane to vanish. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Set Rates
open scoped ContDiff
variable {ν : ℝ} {c : Cells} {D w u : Field}

def Even (D : Field) := ∀ s z, D (-s,z) = D (s,z)

structure Background (c : Cells) (w u : Field) : Prop where
  lines : c.Lines
  ranks : c.RankBounds
  left : c.NormalizedDeficit w
  right : c.NormalizedDeficit u

namespace Background
variable (h : Background c w u)
include h

lemma equation (hD : c.DifferenceField w u ν D) (hn : 0 ≤ ν) (z : ℝ) :
    SectionEquation (row (meanPotential c w u) z) (row D z) (row (dx D) z)
      (row (dy (dy D)) z) := by
  have hr := hD.higher h.lines h.left h.right hn 2
  have hg := h.lines.mean_growth h.left h.right 0
  refine ⟨(Control.of_higher hr).slice _,(Control.of_higher (n := 1) hr.2.1).slice _,
    (Control.of_higher (n := 0) hr.2.2.2.2).slice _,fun x => slice_x (hr.diff ()) (x,z),?_,?_⟩
  · intro x
    have he := congrFun hD.eq (x,z)
    have hd := slice_x (hr.2.1.diff ()) (x,z)
    have hd' : dx (dx D) (x,z) = row (meanPotential c w u) z x*row D z x -
        row (dy (dy D)) z x := by
      simp only [lap,Pi.add_apply,Pi.mul_apply] at he
      unfold row
      linarith only [he]
    rw [← hd']
    exact hd
  · refine ⟨(hg.1 ()).continuous.comp (continuous_fst.prodMk continuous_const),?_⟩
    obtain ⟨r,hr',C,hC,hc⟩ := hg.2
    exact ⟨r,hr',C,hC,fun _ x => hc () (x.1,z)⟩

lemma bound (hD : c.DifferenceField w u ν D) (hn : 0 ≤ ν) (he : Even D) (z : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ ∈ Icc (1/20:ℝ) (3/2),
      ε*(norm2 (remove (row D z) (alpha (row D z) (row (dy D) z))) +
        alpha (row D z) (row (dy D) z)^2) ≤ Phi' D z - 2*γ*Phi D z := by
  obtain ⟨_,ε,hε,_,_,_,hp⟩ := h.ranks
  have hs : c.Section (row w z) := ⟨w,h.left,z,fun _ => rfl⟩
  have ht : c.Section (row u z) := ⟨u,h.right,z,fun _ => rfl⟩
  obtain ⟨γ,hγ⟩ := hp _ _ hs ht
  have hq := h.equation hD hn z
  rw [show row (meanPotential c w u) z =
    fun x => c.V x-2*((row w z x+row u z x)/2) by
      ext x; simp only [row,meanPotential,Pi.sub_apply,liftLine]; ring] at hq
  have hv : RapidLine (row (dy D) z) := (Control.of_higher (n := 0)
    (hD.higher h.lines h.left h.right hn 1).2.2).slice _
  exact ⟨ε,hε,γ,hγ.1,cone_bound hγ hq (fun x => he x z) hv⟩

lemma scalar (hD : c.DifferenceField w u ν D) (hn : 0 ≤ ν) (ht : 2*ν < 1/20)
    (he : Even D) : Scalar (Phi D) (Phi' D) := by
  have hr := hD.higher h.lines h.left h.right hn 2
  obtain ⟨C,hC⟩ := Phi_growth hr
  refine ⟨Phi_deriv hr,⟨C,ν+ν,by linarith,hC⟩,?_⟩
  intro z
  obtain ⟨ε,hε,γ,hγ,hg⟩ := h.bound hD hn he z
  have hu := (h.equation hD hn z).val
  let a := alpha (row D z) (row (dy D) z)
  refine ⟨γ,hγ,sub_nonneg.mp ?_⟩
  exact (mul_nonneg hε.le (add_nonneg (hu.remove a).mass (sq_nonneg _))).trans hg

lemma forward (hD : c.DifferenceField w u ν D) (hn : 0 ≤ ν) (ht : 2*ν < 1/20)
    (he : Even D) {z t : ℝ} (hz : Phi D z = 0) (hy : z ≤ t) (s : ℝ) : D (s,t) = 0 := by
  obtain ⟨h1,h2⟩ := (h.scalar hD hn ht he).zero_forward hz hy
  obtain ⟨ε,hε,γ,_,hg⟩ := h.bound hD hn he t
  rw [h1,h2,mul_zero,sub_zero] at hg
  have hu := (h.equation hD hn t).val
  let a := alpha (row D t) (row (dy D) t)
  have hl : norm2 (remove (row D t) a)+a^2 ≤ 0 := nonpos_of_mul_nonpos_right hg hε
  have hp := (hu.remove a).mass
  have ha : a = 0 := by nlinarith only [hp,hl]
  have hh := (hu.remove a).norm_zero (by linarith only [hp,hl,sq_nonneg a])
  rw [ha,remove,zero_smul,sub_zero] at hh
  exact congrFun hh s

end Background
end Tangential.Data
