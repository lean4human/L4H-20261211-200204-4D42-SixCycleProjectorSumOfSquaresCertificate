import SixCycle.Evaluation

namespace SixCycle

open scoped BigOperators

abbrev Polynomial := FreeAlgebra ℂ Pair

noncomputable def C : ℂ →+* Polynomial := algebraMap ℂ Polynomial

noncomputable def word : Fin 16 → Polynomial :=
  Fin.cons 1 fun i => FreeAlgebra.ι ℂ (slotPair i)

theorem word_zero : word 0 = 1 := rfl

theorem word_succ (i : Fin 15) : word i.succ = FreeAlgebra.ι ℂ (slotPair i) := rfl

theorem word_pair (p : Pair) : word (pairSlot p).succ = FreeAlgebra.ι ℂ p := by
  rw [word_succ, pairSlot_inv]

noncomputable def projectorAffine [Fintype Pair] (transform : ℂ → ℂ)
    (coeff : Option Pair → ℂ) : Polynomial :=
  C (transform (coeff none)) + ∑ p : Pair, C (transform (coeff (some p))) * FreeAlgebra.ι ℂ p

noncomputable def projectorObjective [Fintype Pair] : Polynomial :=
  ∑ p : Pair, C (if p.val.2.val = p.val.1.val + 1 ∨ p.val = (0, 5) then 1 else 0) *
    FreeAlgebra.ι ℂ p

noncomputable def projectorDiagonal (p : Pair) : Polynomial :=
  FreeAlgebra.ι ℂ p * FreeAlgebra.ι ℂ p - FreeAlgebra.ι ℂ p

noncomputable def projectorOverlap (t : Triple) : Polynomial :=
  let a := FreeAlgebra.ι ℂ (pair t.val.1 t.val.2.1 t.property.1)
  let b := FreeAlgebra.ι ℂ (pair t.val.2.1 t.val.2.2 t.property.2.2)
  let c := FreeAlgebra.ι ℂ (pair t.val.1 t.val.2.2 t.property.2.1)
  a * b + b * a - C (1 / 2) * (a + b - c)

theorem evaluate_diagonal (i : Fin 15) :
    evaluate word (diagonalRelation i) = projectorDiagonal (slotPair i) := by
  simp [diagonalRelation, projectorDiagonal, evaluate_monomial, word_zero, word_succ, scalar_one]

theorem scalar_half : scalar (A := Polynomial) (1 / 2, 0) = C (1 / 2) := by
  norm_num [scalar, toReal, C]

theorem evaluate_overlap (t : Triple) :
    evaluate word (overlapRelation t) = projectorOverlap t := by
  simp only [overlapRelation, projectorOverlap, map_sub, map_add, evaluate_monomial,
    scalar_one, scalar_half, one_mul, word_zero, word_pair]
  rw [mul_sub, mul_add]

theorem evaluate_target [Fintype Pair] :
    evaluate word targetCoefficients = C (energy : ℂ) - projectorObjective := by
  simp only [targetCoefficients, map_sub, map_sum, evaluate_monomial, word_zero,
    one_mul, word_succ]
  have h0 : scalar (A := Polynomial) scaledGramEnergy = C (energy : ℂ) := by
    simp only [scalar, C, toReal_scaledGramEnergy]
  rw [h0, mul_one]
  congr 1
  symm
  unfold projectorObjective
  apply Fintype.sum_equiv pairEquiv
  intro p
  change _ = scalar (if adjacent (pairAt (pairSlot p)) then (1, 0) else 0) *
      FreeAlgebra.ι ℂ (slotPair (pairSlot p))
  have hp : pairAt (pairSlot p) = p.val := congrArg Subtype.val (pairSlot_inv p)
  rw [hp, pairSlot_inv]
  unfold adjacent
  simp only [decide_eq_true_eq]
  split_ifs <;> simp [scalar_zero, scalar_one, C]

noncomputable def gramCoefficient (k : Fin 11) (slot : Fin 16) : ℂ :=
  (Real.sqrt (toReal (pivots k)) * toReal (squareRows k slot) : ℝ)

noncomputable def squareCoefficient (k : Fin 11) (p : Option Pair) : ℂ :=
  gramCoefficient k (p.elim 0 fun x => (pairSlot x).succ)

theorem star_squareCoefficient (k : Fin 11) (p : Option Pair) :
    star (squareCoefficient k p) = squareCoefficient k p := by
  simp [squareCoefficient, gramCoefficient]

theorem projectorAffine_eq [Fintype Pair] (k : Fin 11) :
    projectorAffine id (squareCoefficient k) =
      C (Real.sqrt (toReal (pivots k)) : ℂ) * linearForm word (squareRows k) := by
  unfold projectorAffine linearForm
  rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
  simp only [word_zero, word_succ, id_eq, mul_one]
  congr 1
  · simp [squareCoefficient, gramCoefficient, scalar, C]
  · apply Fintype.sum_equiv pairEquiv
    intro p
    change _ = C (Real.sqrt (toReal (pivots k)) : ℂ) *
      (scalar (squareRows k (pairSlot p).succ) * FreeAlgebra.ι ℂ (slotPair (pairSlot p)))
    rw [pairSlot_inv]
    simp [squareCoefficient, gramCoefficient, scalar, C, mul_assoc]

theorem projectorSquare_eq [Fintype Pair] (k : Fin 11) :
    projectorAffine star (squareCoefficient k) * projectorAffine id (squareCoefficient k) =
      scalar (pivots k) * (linearForm word (squareRows k) * linearForm word (squareRows k)) := by
  have h : projectorAffine star (squareCoefficient k) =
      projectorAffine id (squareCoefficient k) := by
    simp [projectorAffine, star_squareCoefficient]
  rw [h, projectorAffine_eq]
  let a := C (Real.sqrt (toReal (pivots k)) : ℂ)
  let f := linearForm word (squareRows k)
  change (a * f) * (a * f) = _
  have ha : a * a = scalar (A := Polynomial) (pivots k) := by
    unfold a C scalar
    rw [← map_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (pivots_pos k).le]
  have hcomm : f * a = a * f := (Algebra.commutes _ _).symm
  calc
    (a * f) * (a * f) = (a * a) * (f * f) := by
      rw [← mul_assoc (a * f) a f, mul_assoc a f a, hcomm]
      simp only [mul_assoc]
    _ = _ := by rw [ha]

theorem projectorCertificate [Fintype Pair] (hcoeff : certificateCoefficients = targetCoefficients) :
    C (energy : ℂ) - projectorObjective =
      (∑ k : Fin 11, projectorAffine star (squareCoefficient k) * projectorAffine id (squareCoefficient k)) +
      (∑ p : Pair, scalar (-gram (pairSlot p).succ (pairSlot p).succ) * projectorDiagonal p) +
      ∑ t : Triple, scalar (overlapMultiplier t) * projectorOverlap t := by
  rw [← evaluate_target, ← hcoeff]
  simp only [certificateCoefficients, map_add, map_sum, evaluate_linearize word word_zero,
    evaluate_gram, evaluate_scale, evaluate_diagonal, evaluate_overlap, projectorSquare_eq]
  congr 1
  congr 1
  symm
  apply Fintype.sum_equiv pairEquiv
  intro p
  change _ = _ * projectorDiagonal (slotPair (pairSlot p))
  rw [pairSlot_inv]
  rfl

end SixCycle
