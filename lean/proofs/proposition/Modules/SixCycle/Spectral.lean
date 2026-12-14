import Mathlib

namespace SixCycle

open scoped BigOperators

theorem weighted_bound {ι : Type*} [Fintype ι]
    (hamiltonian : ι → ι → ℂ) (majorant : ι → ι → ℝ)
    (weight : ι → ℝ) (energy : ℝ)
    (hnorm : ∀ i j, ‖hamiltonian i j‖ ≤ majorant i j)
    (hsymm : ∀ i j, majorant i j = majorant j i)
    (hweight : ∀ i, 0 < weight i)
    (hrow : ∀ i, ∑ j, majorant i j * weight j ≤ energy * weight i)
    (v : ι → ℂ) :
    (∑ i, ∑ j, star (v i) * hamiltonian i j * v j).re ≤
      energy * ∑ i, Complex.normSq (v i) := by
  let scaled := fun i => ‖v i‖ / weight i
  have hscaled (i : ι) : scaled i * weight i = ‖v i‖ :=
    div_mul_cancel₀ _ (hweight i).ne'
  have hsq (i : ι) : scaled i ^ 2 * weight i ^ 2 = Complex.normSq (v i) := by
    rw [← mul_pow, hscaled, Complex.sq_norm]
  let entry := fun i j => majorant i j * weight i * weight j
  have hentry (i j : ι) : 0 ≤ entry i j := by
    exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hnorm i j)) (hweight i).le)
      (hweight j).le
  have hterm (i j : ι) :
      2 * (star (v i) * hamiltonian i j * v j).re ≤
        entry i j * (scaled i ^ 2 + scaled j ^ 2) := by
    have hbase := Complex.re_le_norm (star (v i) * hamiltonian i j * v j)
    rw [norm_mul, norm_mul, norm_star] at hbase
    have hmiddle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnorm i j) (norm_nonneg (v i))) (norm_nonneg (v j))
    have hsquare : 2 * scaled i * scaled j ≤ scaled i ^ 2 + scaled j ^ 2 := by
      nlinarith [sq_nonneg (scaled i - scaled j)]
    calc
      2 * (star (v i) * hamiltonian i j * v j).re ≤
          2 * (‖v i‖ * ‖hamiltonian i j‖ * ‖v j‖) := by linarith
      _ ≤ 2 * (‖v i‖ * majorant i j * ‖v j‖) := by linarith
      _ = entry i j * (2 * scaled i * scaled j) := by
        rw [← hscaled i, ← hscaled j]
        dsimp only [entry]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsquare (hentry i j)
  have hswap :
      (∑ i, ∑ j, entry i j * scaled j ^ 2) =
        ∑ i, ∑ j, entry i j * scaled i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he : entry j i = entry i j := by
      dsimp only [entry]
      rw [hsymm j i]
      ring
    rw [he]
  have hrows (i : ι) : ∑ j, entry i j * scaled i ^ 2 ≤
      energy * Complex.normSq (v i) := by
    calc
      ∑ j, entry i j * scaled i ^ 2 =
          (scaled i ^ 2 * weight i) * ∑ j, majorant i j * weight j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [entry]
        ring
      _ ≤ (scaled i ^ 2 * weight i) * (energy * weight i) :=
        mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg (sq_nonneg _) (hweight i).le)
      _ = energy * Complex.normSq (v i) := by rw [← hsq]; ring
  have hdouble : 2 * (∑ i, ∑ j, (star (v i) * hamiltonian i j * v j).re) ≤
      2 * (energy * ∑ i, Complex.normSq (v i)) := by
    calc
      _ = ∑ i, ∑ j, 2 * (star (v i) * hamiltonian i j * v j).re := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, entry i j * (scaled i ^ 2 + scaled j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = 2 * (∑ i, ∑ j, entry i j * scaled i ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [hswap]
        ring
      _ ≤ 2 * (∑ i, energy * Complex.normSq (v i)) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrows i) (by norm_num)
      _ = _ := by simp only [Finset.mul_sum]
  simp only [Complex.re_sum]
  linarith

end SixCycle
