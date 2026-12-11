import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let Pair := {p : Fin 6 × Fin 6 // p.1 < p.2}
    letI : Fintype Pair := Fintype.ofFinite Pair
    let pair : (i j : Fin 6) → i ≠ j → Pair := fun i j distinct =>
      if ordered : i < j then ⟨(i, j), ordered⟩
      else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt ordered) (Ne.symm distinct)⟩
    let Triple := {t : Fin 6 × Fin 6 × Fin 6 //
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
    letI : Fintype Triple := Fintype.ofFinite Triple
    let disjoint : Pair → Pair → Prop := fun p q =>
      p.val.1 ≠ q.val.1 ∧ p.val.1 ≠ q.val.2 ∧ p.val.2 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2
    let DisjointPairs := {pq : Pair × Pair // disjoint pq.1 pq.2}
    letI : Fintype DisjointPairs := Fintype.ofFinite DisjointPairs
    let weight : Pair → ℂ := fun p =>
      if p.val.2.val = p.val.1.val + 1 ∨ p.val = (0, 5) then 1 else 0
    let Config := Fin 6 → Bool
    let swapBits : Pair → Config → Config := fun p t =>
      Function.update (Function.update t p.val.1 (t p.val.2)) p.val.2 (t p.val.1)
    let hamiltonian : Config → Config → ℂ := fun s t =>
      Finset.univ.sum (fun p : Pair =>
        weight p * ((if s = t then 1 else 0) - (if s = swapBits p t then 1 else 0)) / 2)
    let normSquared : (Config → ℂ) → ℝ := fun v =>
      Finset.univ.sum (fun s : Config => Complex.normSq (v s))
    let expectation : (Config → ℂ) → ℝ := fun v =>
      (Finset.univ.sum (fun s : Config =>
        Finset.univ.sum (fun t : Config => star (v s) * hamiltonian s t * v t))).re
    let Polynomial := FreeAlgebra ℂ Pair
    let h : Pair → Polynomial := fun p => FreeAlgebra.ι ℂ p
    let scalar : ℂ → Polynomial := algebraMap ℂ Polynomial
    let affine : (ℂ → ℂ) → (Option Pair → ℂ) → Polynomial := fun transform c =>
      scalar (transform (c none)) +
        Finset.univ.sum (fun p : Pair => scalar (transform (c (some p))) * h p)
    let objective : Polynomial :=
      Finset.univ.sum (fun p : Pair => scalar (weight p) * h p)
    let idempotence : Pair → Polynomial := fun p => h p * h p - h p
    let commutator : DisjointPairs → Polynomial := fun pq =>
      h pq.val.1 * h pq.val.2 - h pq.val.2 * h pq.val.1
    let overlapRelation : Triple → Polynomial := fun t =>
      let i := t.val.1
      let j := t.val.2.1
      let k := t.val.2.2
      let a := h (pair i j t.property.1)
      let b := h (pair j k t.property.2.2)
      let c := h (pair i k t.property.2.1)
      a * b + b * a - scalar (1 / 2) * (a + b - c)
    ∃ energy : ℝ,
      IsGreatest {e : ℝ | ∃ v : Config → ℂ, normSquared v = 1 ∧ expectation v = e} energy ∧
      ∃ (squareCount : ℕ) (coefficients : Fin squareCount → Option Pair → ℂ)
        (idempotenceCoefficients : Pair → ℂ) (commutatorCoefficients : DisjointPairs → ℂ)
        (overlapCoefficients : Triple → ℂ),
        scalar (energy : ℂ) - objective =
          Finset.univ.sum (fun i : Fin squareCount =>
            affine star (coefficients i) * affine id (coefficients i)) +
          Finset.univ.sum (fun p : Pair => scalar (idempotenceCoefficients p) * idempotence p) +
          Finset.univ.sum (fun pq : DisjointPairs =>
            scalar (commutatorCoefficients pq) * commutator pq) +
          Finset.univ.sum (fun t : Triple => scalar (overlapCoefficients t) * overlapRelation t)
