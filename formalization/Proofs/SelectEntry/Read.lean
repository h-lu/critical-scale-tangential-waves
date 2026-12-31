module
public import Proofs.SelectEntry.Strong

/-! At positive stress the limiting physical Cauchy data lie on the frozen disk at exactly the limiting action. -/
@[expose] public noncomputable section
namespace Tangential.SelectEntry
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell SelectAverage SelectLaw

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε I₁ α : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

lemma cell (d : Built g c A I₀) (hw : Matched (c.U W)) (he : c.stress W 0 = a)
    (ha : a ∈ Ioc 0 c.HStar) (hi : g.jy y I = c.j a) :
    ∃ α, W = CapEmbed.cell c (g.jy y I) α := by
  rw [hi]
  obtain ⟨hw,hz,_⟩ := classify d hw he
  rcases ha.2.eq_or_lt with h|h
  · exact ⟨0,by rw [hz h,h,d.act.j_end,CapEmbed.line]⟩
  have ht : a ∈ Ioo 0 c.HStar := ⟨ha.1,h⟩
  have hj := d.act.j_interior.mapsTo ht
  have hk := d.act.k_pos hj
  obtain ⟨t,heq⟩ := hw ht
  have hu : tau / c.k (c.j a) = c.L a := by
    rw [d.act.k_of_stress ht,div_div_eq_mul_div,mul_div_cancel_left₀ _ tau_pos.ne']
  exact ⟨t*c.k (c.j a),by
    rw [CapEmbed.wave_eq d.act hj,hu,mul_div_cancel_right₀ _ hk.ne',heq,Cells.WH]⟩

lemma square (d : Built g c A I₀) (hs : g.SequenceBound A B L U) :
    ∀ᶠ n in atTop, ∀ t, squarePair (d.approx.X g (L n) (data A L U n) t) := by
  filter_upwards [hs.1.eventually d.valid,hs.1.eventually (upper_sol d),bound_data hs]
    with n hh ha hf using (CapField.regular hh (hf.smooth d.geo ha)).square

lemma read_limit (w : Zoom d B L U Y y W) (hi : I ∈ Icc 0 I₀)
    (hw : W = CapEmbed.cell c (g.jy y I) α) :
    Tendsto (fun n => CapProject.read d (L n) (data A L U n) (Y n/L n))
      atTop (𝓝 (CapSpace.frozen d (1,y,polar I α))) := by
  have hv := square d w.seq
  have hp := (PhaseInterior.zone_patch d (CapEmbed.disk hi y α)).1
  have hx := PhaseLine.square (d.coeff.regular d.act d.geo 0).family.param hp
  have hy := PhaseLine.square (d.coeff.momentum d.act d.geo 0).family.param hp
  have hu := damped_strong (Y:=Y) w.seq (value_decay d w.loc w.pos)
    (hv.mono fun n hn => (hn (Y n/L n)).1) hx
  have hm := damped_strong (Y:=Y) w.seq (speed_decay d w.loc w.pos)
    (hv.mono fun n hn => (hn (Y n/L n)).2) hy
  refine (hu ?_).prodMk_nhds (hm ?_)
  · intro s
    have he := w.height 0 s
    rw [CapEmbed.trace d hi]
    simpa only [hw,scale,third_sq (d.geo.pos y),cellPoint,mul_zero] using he
  intro s
  have he := w.momentum_limit 0 s
  rw [CapEmbed.velocity d hi]
  simp only [hw,scale,cellPoint,mul_zero] at he
  rw [← third_sq (d.geo.pos y),mul_comm (dy _ _),← mul_assoc,← pow_succ]
  exact he

lemma sheet_limit (d : Built g c A I₀) (hs : g.SequenceBound A B L U)
    (hy : Tendsto Y atTop (𝓝 y)) (hz : action Z ≤ I₀) :
    Tendsto (fun n => CapSpace.sheet d (L n) (1,Y n,Z)) atTop
      (𝓝 (CapSpace.frozen d (1,y,Z))) := by
  obtain ⟨C,hC,hc⟩ := CapSpace.estimate d
  have hl : Tendsto L atTop (𝓝 0) := hs.1.mono_right nhdsWithin_le_nhds
  have hv : Tendsto (fun n => CapSpace.sheet d (L n) (1,Y n,Z) -
      CapSpace.frozen d (1,Y n,Z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n => C*L n) atTop (𝓝 0) by
      simpa using hl.const_mul C)
    filter_upwards [hs.1.eventually hc] with n hn using hn _ (CapEmbed.in_zone (Y n) hz)
  have he := (CapSpace.frozen_reg d (CapEmbed.in_zone y hz)).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hy.prodMk_nhds tendsto_const_nhds))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hv.add he

end Tangential.SelectEntry
