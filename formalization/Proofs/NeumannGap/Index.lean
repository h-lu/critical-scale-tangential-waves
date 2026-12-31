module
public import Proofs.NeumannGap.Alternative
public import Proofs.Rank.Unit

/-! At most one nonpositive direction on the even line domain. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

def density (U : Line) (u : LineJet) : Line := fun s => u.2 s^2 + U s * u.1 s^2
def proj (u : LineJet) := ∫ s in ray, eGauss s * u.1 s
def Index (U : Line) := ∀ u, LineDomain ray u → 0 < lineMass ray u →
    lineQ ray U u ≤ 0 → proj u ≠ 0

structure Piece (U : Line) (u : LineJet) : Prop where
  domain : LineDomain ray u
  mass : 0 < lineMass ray u
  cost : lineQ ray U u ≤ 0
  int : IntegrableOn (density U u) ray

variable {U V f : Line} {A : LineForm.Weight} {d γ ε : ℝ} {u v : LineJet}

lemma index (hs : Shift (fun s => V s - 2*f s) A d) (he : 0 < ε)
    (ht : RankTest V f γ ε) : Index (fun s => V s - 2*f s) := by
  intro w hw hp hq hz
  have hh := ht.2.2 (lift w) (lifted hw) (Eventually.of_forall (ev_neg _))
  have ho : (∫ s, (lift w).1 s * eGauss s) = 0 := by
    simp only [lift,mul_comm _ (eGauss _)]
    rw [pair_lift (by intro t; simp [eGauss,Rank.E_symm]) Rank.e_l2 hw]
    exact mul_eq_zero_of_right _ hz
  rw [mass_lift hw,cost_lift hs.even (hs.integrable _ (Rank.weighted (lifted hw))) hw,ho,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hh
  exact (mul_pos he (mul_pos (by norm_num) hp)).not_ge (hh.trans
    (sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hq)
      (mul_nonneg (sq_nonneg _) (by positivity)))))

def separate (u v : LineJet) :=
  ∀ s, u.1 s = 0 ∧ u.2 s = 0 ∨ v.1 s = 0 ∧ v.2 s = 0

def mix (u v : LineJet) (r : ℝ) : LineJet :=
  (fun s => u.1 s - r * v.1 s,fun s => u.2 s - r * v.2 s)

lemma mix_sq (h : separate u v) (r s : ℝ) :
    (mix u v r).1 s^2 = u.1 s^2 + r^2 * v.1 s^2 ∧
    (mix u v r).2 s^2 = u.2 s^2 + r^2 * v.2 s^2 := by
  simp only [mix]
  rcases h s with h|h <;> rw [h.1,h.2] <;> constructor <;> ring

lemma mix_pair {a b g : Line} (ha : MemLp a 2 (volume.restrict ray))
    (hb : MemLp b 2 (volume.restrict ray)) (hg : MemLp g 2 (volume.restrict ray)) (r : ℝ) :
    (∫ s in ray, (a s - r*b s)*g s) =
      (∫ s in ray, a s*g s) - r * ∫ s in ray, b s*g s := by
  have hi : IntegrableOn (fun s => a s * g s) ray := ha.integrable_mul hg
  have hj : IntegrableOn (fun s => b s * g s) ray := hb.integrable_mul hg
  simp only [sub_mul,mul_assoc]
  rw [integral_sub hi (hj.integrable.const_mul r),integral_const_mul]

lemma mix_domain (hu : LineDomain ray u) (hv : LineDomain ray v) (h : separate u v)
    (r : ℝ) : LineDomain ray (mix u v r) := by
  refine ⟨hu.1.sub (hv.1.const_mul _),hu.2.1.sub (hv.2.1.const_mul _),?_,fun φ hφ hc ht => ?_⟩
  · apply (hu.2.2.1.add (hv.2.2.1.const_mul (r^2))).congr_fun _ measurableSet_Ioi
    intro s _
    simp only [Pi.add_apply,(mix_sq h r s).1]
    ring
  unfold mix
  dsimp only
  rw [mix_pair hu.2.1 hv.2.1 ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict _),
    mix_pair hu.1 hv.1 (((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv).restrict _),
    hu.2.2.2 _ hφ hc ht,hv.2.2.2 _ hφ hc ht]
  ring

theorem Index.excludes (hi : Index U) (hu : Piece U u) (hv : Piece U v)
    (hs : separate u v) : False := by
  have hn := hi _ hv.domain hv.mass hv.cost
  let r := proj u / proj v
  have hp : 0 < lineMass ray (mix u v r) := by
    have he : lineMass ray (mix u v r) = lineMass ray u + r^2 * lineMass ray v := by
      unfold lineMass
      simp only [(fun s => (mix_sq hs r s).1)]
      rw [integral_add hu.domain.1.integrable_sq (hv.domain.1.integrable_sq.const_mul _),
        integral_const_mul]
    rw [he]
    exact add_pos_of_pos_of_nonneg hu.mass (mul_nonneg (sq_nonneg _) hv.mass.le)
  have hq : lineQ ray U (mix u v r) ≤ 0 := by
    have he : density U (mix u v r) = fun s => density U u s + r^2 * density U v s := by
      funext s
      unfold density
      rw [(mix_sq hs r s).1,(mix_sq hs r s).2]
      ring
    change (∫ s in ray, density U (mix u v r) s) ≤ 0
    rw [he,integral_add hu.int (hv.int.integrable.const_mul _),integral_const_mul]
    exact add_nonpos hu.cost (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv.cost)
  apply hi _ (mix_domain hu.domain hv.domain hs r) hp hq
  have he : proj (mix u v r) = proj u - r * proj v := by
    simp only [proj,mix,mul_comm (eGauss _)]
    exact mix_pair hu.domain.1 hv.domain.1 (Rank.e_l2.restrict _) _
  rw [he,show r * proj v = proj u from div_mul_cancel₀ _ hn,sub_self]

end Tangential.NeumannGap

