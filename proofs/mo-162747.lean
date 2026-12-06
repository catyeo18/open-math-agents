import OMAStatements.S_mo_162747
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162747.main := by
  let A : Subring ℝ := ⊥
  let I : Ideal A := Ideal.span {(2 : A)}
  have hI : I ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp c.2
    have h1 : ((1 : A) : ℝ) = ((c * 2 : A) : ℝ) := by
      rw [show (c * 2 : A) = 2 * c from mul_comm _ _]
      exact congrArg Subtype.val hc
    simp only [Subring.coe_mul, OneMemClass.coe_one] at h1
    rw [← hn, show ((2 : A) : ℝ) = 2 from rfl] at h1
    have h2 : ((1 : ℤ) : ℝ) = ((n * 2 : ℤ) : ℝ) := by push_cast; simpa using h1
    have h3 := Int.cast_injective h2
    omega
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have h2 : (2 : ℝ) ∈ B.nonunits := hB ⟨2, Ideal.subset_span rfl, rfl⟩
  refine ⟨B.toSubring, ?_, inferInstanceAs (IsFractionRing B ℝ)⟩
  intro htop
  have hhalf : (1/2 : ℝ) ∈ B := by
    show (1/2 : ℝ) ∈ B.toSubring
    rw [htop]; trivial
  have h2B : (2 : ℝ) ∈ B := by
    show (2 : ℝ) ∈ B.toSubring
    rw [htop]; trivial
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at h2
  obtain ⟨h2B', hmax⟩ := h2
  apply (IsLocalRing.maximalIdeal.isMaximal B).ne_top
  rw [Ideal.eq_top_iff_one]
  have : (⟨2, h2B'⟩ : B) * ⟨1/2, hhalf⟩ = 1 := by
    apply Subtype.ext
    show (2 : ℝ) * (1/2) = 1
    norm_num
  rw [← this]
  exact Ideal.mul_mem_right _ _ hmax
