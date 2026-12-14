import SixCycle.Physical

namespace SixCycle

open scoped BigOperators

abbrev Triple := {t : Fin 6 × Fin 6 × Fin 6 //
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

def pair (i j : Fin 6) (distinct : i ≠ j) : Pair :=
  if ordered : i < j then ⟨(i, j), ordered⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt ordered) (Ne.symm distinct)⟩

def pairSlot (p : Pair) : Fin 15 :=
  ((List.finRange 15).find? (fun i => pairAt i == p.val)).getD 0

theorem pairAt_lt : ∀ i : Fin 15, (pairAt i).1 < (pairAt i).2 := by decide +kernel

def slotPair (i : Fin 15) : Pair := ⟨pairAt i, pairAt_lt i⟩

theorem pairSlot_inv : ∀ p : Pair, slotPair (pairSlot p) = p := by decide +kernel

theorem slotPair_inv : ∀ i : Fin 15, pairSlot (slotPair i) = i := by decide +kernel

def pairEquiv : Pair ≃ Fin 15 := ⟨pairSlot, slotPair, pairSlot_inv, slotPair_inv⟩

def scaledGramEnergy : Q13 := (5 / 2, 1 / 2)

theorem toReal_scaledGramEnergy : toReal scaledGramEnergy = energy := by
  norm_num [energy, twiceEnergy, scaledGramEnergy, toReal]
  ring

abbrev Coefficients := Fin 16 → Fin 16 → Q13

def monomial (i j : Fin 16) (coefficient : Q13) : Coefficients :=
  fun a b => if a = i ∧ b = j then coefficient else 0

def diagonalRelation (i : Fin 15) : Coefficients :=
  monomial i.succ i.succ (1, 0) - monomial 0 i.succ (1, 0)

def overlapRelation (t : Triple) : Coefficients :=
  let a := pairSlot (pair t.val.1 t.val.2.1 t.property.1)
  let b := pairSlot (pair t.val.2.1 t.val.2.2 t.property.2.2)
  let c := pairSlot (pair t.val.1 t.val.2.2 t.property.2.1)
  monomial a.succ b.succ (1, 0) + monomial b.succ a.succ (1, 0) -
    (monomial 0 a.succ (1 / 2, 0) + monomial 0 b.succ (1 / 2, 0) -
      monomial 0 c.succ (1 / 2, 0))

def overlapMultiplier (t : Triple) : Q13 :=
  let a := pairSlot (pair t.val.1 t.val.2.1 t.property.1)
  let b := pairSlot (pair t.val.2.1 t.val.2.2 t.property.2.2)
  if a < b then -gram a.succ b.succ else 0

def targetCoefficients : Coefficients :=
  monomial 0 0 scaledGramEnergy -
    ∑ i : Fin 15, monomial 0 i.succ (if adjacent (pairAt i) then (1, 0) else 0)

def linearize (Q : Coefficients) : Coefficients :=
  fun i j => if j = 0 ∧ i ≠ 0 then 0
    else if i = 0 ∧ j ≠ 0 then Q 0 j + Q j 0
    else Q i j

def scale (c : Q13) (P : Coefficients) : Coefficients := fun i j => qmul c (P i j)

def certificateCoefficients : Coefficients :=
  linearize gram + (∑ i : Fin 15, scale (-gram i.succ i.succ) (diagonalRelation i)) +
    ∑ t : Triple, scale (overlapMultiplier t) (overlapRelation t)

end SixCycle
