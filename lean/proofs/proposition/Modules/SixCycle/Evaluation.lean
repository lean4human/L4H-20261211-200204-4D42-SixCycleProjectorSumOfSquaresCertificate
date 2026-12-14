import SixCycle.Polynomial

namespace SixCycle

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def scalar (c : Q13) : A :=
  algebraMap ℂ A (toReal c : ℂ)

theorem scalar_zero : scalar (A := A) 0 = 0 := by
  simp [scalar, show (0 : Q13) = qzero from rfl, toReal_zero]

theorem scalar_add (x y : Q13) :
    scalar (A := A) (x + y) = scalar x + scalar y := by
  change scalar (A := A) (qadd x y) = _
  simp [scalar, toReal_add]

theorem scalar_qmul (x y : Q13) :
    scalar (A := A) (qmul x y) = scalar x * scalar y := by
  simp [scalar, toReal_mul]

theorem scalar_one : scalar (A := A) (1, 0) = 1 := by
  norm_num [scalar, toReal]

noncomputable def evaluate (v : Fin 16 → A) : Coefficients →+ A where
  toFun Q := ∑ i, ∑ j, scalar (Q i j) * (v i * v j)
  map_zero' := by
    simp [scalar_zero]
  map_add' Q R := by
    simp only [Pi.add_apply, scalar_add, add_mul, Finset.sum_add_distrib]

theorem evaluate_monomial (v : Fin 16 → A) (i j : Fin 16) (q : Q13) :
    evaluate v (monomial i j q) = scalar q * (v i * v j) := by
  change (∑ a, ∑ b, scalar (monomial i j q a b) * (v a * v b)) = _
  simp only [monomial, ite_and]
  have h (a : Fin 16) :
      (∑ b, scalar (if a = i then if b = j then q else 0 else 0) * (v a * v b)) =
        if a = i then scalar q * (v a * v j) else 0 := by
    split_ifs with hi
    · have h' (b : Fin 16) :
          scalar (if b = j then q else 0) * (v a * v b) =
            if b = j then scalar q * (v a * v b) else 0 := by
        split_ifs <;> simp [scalar_zero]
      simp only [h', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp [scalar_zero]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem evaluate_scale (v : Fin 16 → A) (q : Q13) (Q : Coefficients) :
    evaluate v (scale q Q) = scalar q * evaluate v Q := by
  change (∑ i, ∑ j, scalar (qmul q (Q i j)) * (v i * v j)) =
    scalar q * (∑ i, ∑ j, scalar (Q i j) * (v i * v j))
  simp only [scalar_qmul, Finset.mul_sum, mul_assoc]

theorem evaluate_linearize (v : Fin 16 → A) (hzero : v 0 = 1) (Q : Coefficients) :
    evaluate v (linearize Q) = evaluate v Q := by
  change (∑ i, ∑ j, scalar (linearize Q i j) * (v i * v j)) =
    ∑ i, ∑ j, scalar (Q i j) * (v i * v j)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := 15), linearize, Fin.succ_ne_zero,
    false_and, true_and, not_false_eq_true, ite_true, ite_false, ne_eq, hzero,
    one_mul, mul_one, scalar_zero, zero_mul, zero_add, scalar_add, add_mul,
    Finset.sum_add_distrib]
  simp only [not_true_eq_false, ite_false]
  abel

noncomputable def linearForm (v : Fin 16 → A) (coeff : Fin 16 → Q13) : A :=
  ∑ i, scalar (coeff i) * v i

theorem evaluate_rankOne (v : Fin 16 → A) (coeff : Fin 16 → Q13) :
    evaluate v (fun i j => qmul (coeff i) (coeff j)) =
      linearForm v coeff * linearForm v coeff := by
  change (∑ i, ∑ j, scalar (qmul (coeff i) (coeff j)) * (v i * v j)) = _
  unfold linearForm
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, scalar_qmul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    scalar (coeff i) * scalar (coeff j) * (v i * v j) =
        scalar (coeff i) * ((scalar (coeff j) * v i) * v j) := by simp only [mul_assoc]
    _ = _ := by
      have hc : scalar (A := A) (coeff j) * v i = v i * scalar (coeff j) :=
        Algebra.commutes _ _
      rw [hc]
      simp only [mul_assoc]

theorem reconstructed_sum (i j : Fin 16) :
    scalar (A := A) (reconstructed i j) =
      ∑ k, scalar (qmul (pivots k) (qmul (squareRows k i) (squareRows k j))) := by
  unfold scalar
  change (algebraMap ℂ A) ((toReal (qsum _ _) : ℝ) : ℂ) = _
  rw [toReal_qsum, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [Complex.ofReal_sum, map_sum]

theorem evaluate_gram (v : Fin 16 → A) :
    evaluate v gram =
      ∑ k, scalar (pivots k) * (linearForm v (squareRows k) * linearForm v (squareRows k)) := by
  have hQ : gram = reconstructed := by
    funext i j
    exact (reconstructed_eq i j).symm
  rw [hQ]
  change (∑ i, ∑ j, scalar (reconstructed i j) * (v i * v j)) = _
  simp only [reconstructed_sum, Finset.sum_mul, ← evaluate_rankOne, ← evaluate_scale]
  let term := fun i j k => scalar (qmul (pivots k) (qmul (squareRows k i)
    (squareRows k j))) * (v i * v j)
  change (∑ i, ∑ j, ∑ k, term i j k) = ∑ k, ∑ i, ∑ j, term i j k
  calc
    _ = ∑ i, ∑ k, ∑ j, term i j k := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end SixCycle
