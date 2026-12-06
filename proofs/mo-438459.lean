import OMAStatements.S_mo_438459
open OMA.S_mo_438459
open MeasureTheory

lemma mo438459_restrict_ae {n : ℕ} (R : ℝ) (u : Global n) :
    restrict R u =ᵐ[(volume : Measure (Ambient n)).restrict (Metric.ball 0 R)] u := by
  unfold restrict
  exact MemLp.coeFn_toLp _

lemma mo438459_restrict_add {n : ℕ} (R : ℝ) (u v : Global n) :
    restrict R (u + v) = restrict R u + restrict R v := by
  apply Lp.ext
  have h : ⇑(u + v) =ᵐ[(volume : Measure (Ambient n)).restrict (Metric.ball 0 R)]
      (fun x => u x + v x) :=
    (ae_mono Measure.restrict_le_self) (Lp.coeFn_add u v)
  filter_upwards [mo438459_restrict_ae R (u + v), mo438459_restrict_ae R u,
    mo438459_restrict_ae R v, h, Lp.coeFn_add (restrict R u) (restrict R v)]
    with x hsum hu hv hadd hlocal
  change (restrict R u + restrict R v) x = restrict R u x + restrict R v x at hlocal
  exact hsum.trans (hadd.trans (by rw [hlocal, hu, hv]))

lemma mo438459_restrict_smul {n : ℕ} (R : ℝ) (c : ℂ) (u : Global n) :
    restrict R (c • u) = c • restrict R u := by
  apply Lp.ext
  have h : ⇑(c • u) =ᵐ[(volume : Measure (Ambient n)).restrict (Metric.ball 0 R)]
      (fun x => c • u x) :=
    (ae_mono Measure.restrict_le_self) (Lp.coeFn_smul c u)
  filter_upwards [mo438459_restrict_ae R (c • u), mo438459_restrict_ae R u,
    h, Lp.coeFn_smul c (restrict R u)] with x hsmul hu hglobal hlocal
  change (c • restrict R u) x = c • restrict R u x at hlocal
  exact hsmul.trans (hglobal.trans (by rw [hlocal, hu]))

theorem OMA.solution : type_of% @OMA.S_mo_438459.main := by
  classical
  intro n R H _ hinj m b ψ
  let f : H →ₗ[ℂ] Local n R :=
    { toFun := fun u => restrict R (u : Global n)
      map_add' := fun u v => mo438459_restrict_add R (u : Global n) (v : Global n)
      map_smul' := fun c u => mo438459_restrict_smul R c (u : Global n) }
  have hb : LinearIndependent ℂ (fun j => f (b j)) :=
    b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hinj)
  have hspan : Submodule.span ℂ (Set.range (fun j => f (b j))) = LinearMap.range f := by
    change Submodule.span ℂ (Set.range (f ∘ b)) = LinearMap.range f
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  change ψ ∈ LinearMap.range f ↔ (Matrix.gram ℂ (Fin.cons ψ (fun j => f (b j)))).det = 0
  have hgram : (Matrix.gram ℂ (Fin.cons ψ (fun j => f (b j)))).det ≠ 0 ↔
      ψ ∉ LinearMap.range f := by
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent, linearIndependent_finCons,
      and_iff_right hb, hspan]
  simpa only [not_not] using (not_congr hgram).symm
