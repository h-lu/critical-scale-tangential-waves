module
public import Proofs.Rectangle.Transfer
public import Proofs.Traces.Finish

/-! The matrix test at the left frequency and the central profile
certifies a whole panel. The last one also controls every longer cell. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Set Real PeriodLaw Certificate
variable {c : Cells} {V : Line} {v : Panel} {δ j a t k T : ℝ} {f U : Field}

def profile (f : Field) : Field := fun p => 2*Upper.val p.1 - 2*f (p.1,π*p.2)
def Test (v : Panel) (a : ℝ) := ∃ s r u, Check s r v.left a (profile (v.W unit 0)) u

lemma profile_cont (hf : Continuous f) : Continuous (profile f) := by
  have hv : Continuous Upper.val := continuous_iff_continuousAt.mpr fun x =>
    (Upper.val_D x).continuousAt
  exact (continuous_const.mul (hv.comp continuous_fst)).sub
    (continuous_const.mul (hf.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))))

lemma profile_floor (ha : a ≤ 13/10) (hf : ∀ p, |f p| ≤ 11/2) : floor a (profile f) := by
  intro p _
  rw [profile]
  linarith only [ha,Upper.lower p.1,(abs_le.mp (hf (p.1,π*p.2))).2]

lemma in_central (hk : 0 < k) {p : Pt} (hp : p ∈ sqr) :
    (9*p.1,π/k*p.2) ∈ central (tau/k) := by
  rw [central_mem]
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hp
  constructor
  · change |9*p.1| ≤ 9
    rw [abs_le]; constructor <;> linarith
  change |π/k*p.2| ≤ _
  rw [abs_of_nonneg (by positivity : 0 ≤ π/k*p.2)]
  exact (mul_le_of_le_one_right (by positivity) h₄).trans_eq (by rw [tau]; ring)

lemma pull_phys (hk : 0 < k) {p : Pt} (hp : p ∈ sqr) (f : Field) :
    pull k (physical k f) p = f (p.1,π*p.2) := by
  have hh : |9*p.1| ≤ 9 := ((central_mem _).mp (in_central hk hp)).1
  rw [pull,physical_apply,ite_eq_left hh]
  congr 2
  · ring
  rw [← mul_assoc,mul_div_cancel₀ _ hk.ne']

lemma exterior_zero (hc : c.Lines) (hd : δ ≤ 6/10) {L : ℝ}
    (hz : ∀ p ∈ middle T, p ∉ central L → U p = 0) :
    Exterior c.upper U δ L T := by
  intro p hp hq
  rw [hz p hp hq]
  have h := hc.v₀_gt
  rw [Cells.v₀] at h
  linarith only [hd,h,hc.isUpper.minimum p.1]

lemma profile_compare (h : v.Legal δ j a) (hv : IsUpper V) (ht : |t| ≤ 1)
    (p : Pt) (hp : p ∈ sqr) :
    profile (v.W unit 0) p - a ≤
    potential V (physical (v.k t) (v.W unit t)) (v.k t) p - δ := by
  rw [profile,potential,pull_phys (h.kpos ht) hp]
  have hh : |v.W unit t (p.1,π*p.2) - v.W unit 0 (p.1,π*p.2)| ≤ size 39 unit v.u.tail :=
    drift 39 h.dim unit ht _
  linarith only [h.drift,(abs_le.mp hh).2,(abs_le.mp (Upper.approx hv hp.1)).2]

theorem Test.spectral (hs : Test v a) (hc : c.Lines) (h : v.Legal δ j a) :
    v.Spectral c.upper δ := by
  obtain ⟨s,r,u,hm⟩ := hs
  intro t ht
  have hk := h.kpos ht
  have hp := (h.modes t).dom hc.isUpper (mul_div_cancel₀ tau hk.ne')
  have htau : 0 < tau := by unfold tau; positivity
  have hw : 0 < (v.lo:ℝ) := by exact_mod_cast h.pos
  refine hm.second hk (div_pos htau hk) le_rfl hc.isUpper.continuous hc.isUpper.even
    hp.smooth.continuous ⟨_,h.bound ht _⟩ hp.period hp.normal hp.axial
    (exterior_zero hc h.small ?_) (pow_le_pow_left₀ (by positivity)
    (h.param ht).1 2) (profile_compare h hc.isUpper ht)
  intro p hh hq
  exact physical_zero _ _ _ (lt_of_not_ge fun he => hq ((central_mem _).mpr ⟨he,hh⟩))

theorem Test.long (hs : Test v a) (hc : c.Lines) (h : v.Legal δ j a)
    (he : v.terminal = true) :
    LongGap c.upper (tau/v.k 1) δ (physical (v.k 1) (v.W unit 1)) := by
  obtain ⟨s,r,u,hm⟩ := hs
  intro T ht hL
  have ht' : |(1:ℝ)| ≤ 1 := by norm_num
  have hk := h.kpos ht'
  have hp := h.end_trial hc.isUpper he (mul_div_cancel₀ tau hk.ne')
  have hq := hp.tile_dom hc.isUpper ht hL
  have hw : 0 < (v.lo:ℝ) := by exact_mod_cast h.pos
  refine hm.second hk ht hL hc.isUpper.continuous hc.isUpper.even hq.smooth.continuous
    ⟨_,hp.tile_size ht⟩ hq.period hq.normal hq.axial (exterior_zero hc h.small ?_)
    (pow_le_pow_left₀ (by positivity) (h.param ht').1 2) ?_
  · intro p hh hn
    rw [tile_center ht hp.pos hL hp.dom.period p hh,Certificate.clip]
    split
    · next hy => exact hp.support _ (lt_of_not_ge fun h₀ => hn ((central_mem _).mpr ⟨h₀,hy⟩))
    rfl
  intro p hh
  have hb := ((central_mem _).mp (in_central hk hh)).2
  rw [potential,pull,tile_center ht hp.pos hL hp.dom.period _ (hb.trans (by linarith)),
    Certificate.clip,ite_eq_left (show axial _ ≤ _ from hb)]
  exact profile_compare h hc.isUpper ht' p hh

end Tangential.Rect
