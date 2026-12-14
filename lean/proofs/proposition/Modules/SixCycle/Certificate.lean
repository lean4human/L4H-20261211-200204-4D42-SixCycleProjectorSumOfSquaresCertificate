import Mathlib

namespace SixCycle

abbrev Q13 := ℚ × ℚ

def qzero : Q13 := (0, 0)

def qadd (x y : Q13) : Q13 :=
  (x.1 + y.1, x.2 + y.2)

def qmul (x y : Q13) : Q13 :=
  (x.1 * y.1 + 13 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Table 1 of Zixuan He, doi:10.5281/zenodo.24699478, expanded in
lexicographic pair order with the first slot reserved for the empty word. -/
def gram : Fin 16 → Fin 16 → Q13 :=
![
  ![(5 / 2, 1 / 2), (-23 / 54, -7 / 54), (-11 / 54, -1 / 54), (-11 / 54, -1 / 54), (-11 / 54, -1 / 54), (-23 / 54, -7 / 54), (-23 / 54, -7 / 54), (-11 / 54, -1 / 54), (-11 / 54, -1 / 54), (-11 / 54, -1 / 54), (-23 / 54, -7 / 54), (-11 / 54, -1 / 54), (-11 / 54, -1 / 54), (-23 / 54, -7 / 54), (-11 / 54, -1 / 54), (-23 / 54, -7 / 54)],
  ![(-23 / 54, -7 / 54), (-7 / 108, 19 / 108), (11 / 72, 1 / 72), (11 / 216, 1 / 216), (-11 / 216, -1 / 216), (-7 / 216, 19 / 216), (-7 / 216, 19 / 216), (-11 / 216, -1 / 216), (11 / 216, 1 / 216), (11 / 72, 1 / 72), qzero, qzero, qzero, qzero, qzero, qzero],
  ![(-11 / 54, -1 / 54), (11 / 72, 1 / 72), (103 / 324, 29 / 324), (11 / 216, 1 / 216), (-37 / 648, -23 / 648), (-11 / 216, -1 / 216), (11 / 72, 1 / 72), qzero, qzero, qzero, (-11 / 216, -1 / 216), (-37 / 648, -23 / 648), (11 / 216, 1 / 216), qzero, qzero, qzero],
  ![(-11 / 54, -1 / 54), (11 / 216, 1 / 216), (11 / 216, 1 / 216), (11 / 108, 1 / 108), (11 / 216, 1 / 216), (11 / 216, 1 / 216), qzero, (11 / 216, 1 / 216), qzero, qzero, (11 / 216, 1 / 216), qzero, qzero, (11 / 216, 1 / 216), (11 / 216, 1 / 216), qzero],
  ![(-11 / 54, -1 / 54), (-11 / 216, -1 / 216), (-37 / 648, -23 / 648), (11 / 216, 1 / 216), (103 / 324, 29 / 324), (11 / 72, 1 / 72), qzero, qzero, (11 / 216, 1 / 216), qzero, qzero, (-37 / 648, -23 / 648), qzero, (-11 / 216, -1 / 216), qzero, (11 / 72, 1 / 72)],
  ![(-23 / 54, -7 / 54), (-7 / 216, 19 / 216), (-11 / 216, -1 / 216), (11 / 216, 1 / 216), (11 / 72, 1 / 72), (-7 / 108, 19 / 108), qzero, qzero, qzero, (11 / 72, 1 / 72), qzero, qzero, (11 / 216, 1 / 216), qzero, (-11 / 216, -1 / 216), (-7 / 216, 19 / 216)],
  ![(-23 / 54, -7 / 54), (-7 / 216, 19 / 216), (11 / 72, 1 / 72), qzero, qzero, qzero, (-7 / 108, 19 / 108), (11 / 72, 1 / 72), (11 / 216, 1 / 216), (-11 / 216, -1 / 216), (-7 / 216, 19 / 216), (-11 / 216, -1 / 216), (11 / 216, 1 / 216), qzero, qzero, qzero],
  ![(-11 / 54, -1 / 54), (-11 / 216, -1 / 216), qzero, (11 / 216, 1 / 216), qzero, qzero, (11 / 72, 1 / 72), (103 / 324, 29 / 324), (11 / 216, 1 / 216), (-37 / 648, -23 / 648), (11 / 72, 1 / 72), qzero, qzero, (-11 / 216, -1 / 216), (-37 / 648, -23 / 648), qzero],
  ![(-11 / 54, -1 / 54), (11 / 216, 1 / 216), qzero, qzero, (11 / 216, 1 / 216), qzero, (11 / 216, 1 / 216), (11 / 216, 1 / 216), (11 / 108, 1 / 108), (11 / 216, 1 / 216), qzero, (11 / 216, 1 / 216), qzero, (11 / 216, 1 / 216), qzero, (11 / 216, 1 / 216)],
  ![(-11 / 54, -1 / 54), (11 / 72, 1 / 72), qzero, qzero, qzero, (11 / 72, 1 / 72), (-11 / 216, -1 / 216), (-37 / 648, -23 / 648), (11 / 216, 1 / 216), (103 / 324, 29 / 324), qzero, qzero, (11 / 216, 1 / 216), qzero, (-37 / 648, -23 / 648), (-11 / 216, -1 / 216)],
  ![(-23 / 54, -7 / 54), qzero, (-11 / 216, -1 / 216), (11 / 216, 1 / 216), qzero, qzero, (-7 / 216, 19 / 216), (11 / 72, 1 / 72), qzero, qzero, (-7 / 108, 19 / 108), (11 / 72, 1 / 72), (11 / 216, 1 / 216), (-7 / 216, 19 / 216), (-11 / 216, -1 / 216), qzero],
  ![(-11 / 54, -1 / 54), qzero, (-37 / 648, -23 / 648), qzero, (-37 / 648, -23 / 648), qzero, (-11 / 216, -1 / 216), qzero, (11 / 216, 1 / 216), qzero, (11 / 72, 1 / 72), (103 / 324, 29 / 324), (11 / 216, 1 / 216), (11 / 72, 1 / 72), qzero, (-11 / 216, -1 / 216)],
  ![(-11 / 54, -1 / 54), qzero, (11 / 216, 1 / 216), qzero, qzero, (11 / 216, 1 / 216), (11 / 216, 1 / 216), qzero, qzero, (11 / 216, 1 / 216), (11 / 216, 1 / 216), (11 / 216, 1 / 216), (11 / 108, 1 / 108), qzero, (11 / 216, 1 / 216), (11 / 216, 1 / 216)],
  ![(-23 / 54, -7 / 54), qzero, qzero, (11 / 216, 1 / 216), (-11 / 216, -1 / 216), qzero, qzero, (-11 / 216, -1 / 216), (11 / 216, 1 / 216), qzero, (-7 / 216, 19 / 216), (11 / 72, 1 / 72), qzero, (-7 / 108, 19 / 108), (11 / 72, 1 / 72), (-7 / 216, 19 / 216)],
  ![(-11 / 54, -1 / 54), qzero, qzero, (11 / 216, 1 / 216), qzero, (-11 / 216, -1 / 216), qzero, (-37 / 648, -23 / 648), qzero, (-37 / 648, -23 / 648), (-11 / 216, -1 / 216), qzero, (11 / 216, 1 / 216), (11 / 72, 1 / 72), (103 / 324, 29 / 324), (11 / 72, 1 / 72)],
  ![(-23 / 54, -7 / 54), qzero, qzero, qzero, (11 / 72, 1 / 72), (-7 / 216, 19 / 216), qzero, qzero, (11 / 216, 1 / 216), (-11 / 216, -1 / 216), qzero, (-11 / 216, -1 / 216), (11 / 216, 1 / 216), (-7 / 216, 19 / 216), (11 / 72, 1 / 72), (-7 / 108, 19 / 108)]]

/-- The eleven positive Schur pivots. -/
def pivots : Fin 11 → Q13 :=
![(5 / 2, 1 / 2), (-463 / 2916, 439 / 2916), (845195 / 3054672, 246445 / 3054672), (2347 / 27270, 2759 / 354510), (694793 / 2534544, 40093 / 633636), (4390921 / 101167884, 6599399 / 101167884), (-167891951 / 583829964, 75531635 / 583829964), (36484166 / 236255373, 9968632 / 236255373), (-538843 / 4484156, 173371 / 4484156), (1257 / 7463, 1303 / 22389), (-42 / 263, 33 / 526)]

/-- The coefficients of the affine form from each pivot. -/
def squareRows : Fin 11 → Fin 16 → Q13 :=
![
  ![(1, 0), (-2 / 27, -1 / 27), (-7 / 54, 1 / 54), (-7 / 54, 1 / 54), (-7 / 54, 1 / 54), (-2 / 27, -1 / 27), (-2 / 27, -1 / 27), (-7 / 54, 1 / 54), (-7 / 54, 1 / 54), (-7 / 54, 1 / 54), (-2 / 27, -1 / 27), (-7 / 54, 1 / 54), (-7 / 54, 1 / 54), (-2 / 27, -1 / 27), (-7 / 54, 1 / 54), (-2 / 27, -1 / 27)],
  ![qzero, (1, 0), (264 / 2357, 353 / 4714), (-36 / 2357, 59 / 4714), (-336 / 2357, -235 / 4714), (896 / 2357, -159 / 4714), (896 / 2357, -159 / 4714), (-336 / 2357, -235 / 4714), (-36 / 2357, 59 / 4714), (264 / 2357, 353 / 4714), (-565 / 2357, -159 / 2357), (-186 / 2357, -44 / 2357), (-186 / 2357, -44 / 2357), (-565 / 2357, -159 / 2357), (-186 / 2357, -44 / 2357), (-565 / 2357, -159 / 2357)],
  ![qzero, qzero, (1, 0), (-229 / 505, 974 / 6565), (-2333 / 1515, 6922 / 19695), (1381 / 505, -5498 / 6565), (-2801 / 1515, 11146 / 19695), (113 / 101, -388 / 1313), (1049 / 1515, -3988 / 19695), (403 / 1515, -2156 / 19695), (1342 / 1515, -5348 / 19695), (-2656 / 1515, 7838 / 19695), (-364 / 1515, 2006 / 19695), (-394 / 1515, 1562 / 19695), (1372 / 1515, -4904 / 19695), (-394 / 1515, 1562 / 19695)],
  ![qzero, qzero, qzero, (1, 0), (32033 / 46936, -1251 / 46936), (-19675 / 46936, 7929 / 46936), (1399 / 23468, -4265 / 23468), (295 / 23468, 2875 / 23468), (-21131 / 46936, 4081 / 46936), (-15097 / 46936, 2427 / 46936), (5439 / 23468, -293 / 23468), (7295 / 46936, -2093 / 46936), (-11591 / 46936, 797 / 46936), (23435 / 46936, -4697 / 46936), (3607 / 46936, 4923 / 46936), (-540 / 5867, -589 / 5867)],
  ![qzero, qzero, qzero, qzero, (1, 0), (-1461309 / 2810219, 594444 / 2810219), (4525856 / 2810219, -1184838 / 2810219), (-3081092 / 2810219, 731894 / 2810219), (-341273 / 2810219, 184080 / 2810219), (-996885 / 2810219, 306602 / 2810219), (-164768 / 165307, 32658 / 165307), (4027957 / 2810219, -1534704 / 2810219), (325695 / 2810219, -95012 / 2810219), (-1844351 / 2810219, 218544 / 2810219), (-2791355 / 2810219, 674344 / 2810219), (4021252 / 2810219, -927036 / 2810219)],
  ![qzero, qzero, qzero, qzero, qzero, (1, 0), (-2908808 / 5405833, -152475 / 5405833), (-2464939 / 16217499, 583660 / 16217499), (-1253410 / 5405833, -62613 / 5405833), (4456 / 69603, 4736 / 69603), (-2125229 / 5405833, -66964 / 5405833), (1077 / 23201, -938 / 23201), (718675 / 5405833, 76593 / 5405833), (-176345 / 5405833, -438180 / 5405833), (-2534542 / 16217499, -947606 / 16217499), (4445909 / 5405833, -523691 / 5405833)],
  ![qzero, qzero, qzero, qzero, qzero, qzero, (1, 0), (27916642 / 78751791, 17525875 / 78751791), (-459562 / 2715579, -85885 / 2715579), (-8042662 / 26250597, -1981903 / 26250597), (11007284 / 26250597, 1218071 / 26250597), (1477024 / 26250597, -3193613 / 26250597), (4906805 / 78751791, 2621846 / 78751791), (-4818274 / 8750199, -993913 / 8750199), (-25060714 / 78751791, -1736965 / 78751791), (18337 / 610479, -97670 / 610479)],
  ![qzero, qzero, qzero, qzero, qzero, qzero, qzero, (1, 0), (26668189 / 4484156, -6874967 / 4484156), (-276629 / 1121039, 114553 / 2242078), (-12490326 / 1121039, 3396720 / 1121039), (11162253 / 2242078, -1536777 / 1121039), (-16496887 / 4484156, 4306085 / 4484156), (-37040337 / 2242078, 10223415 / 2242078), (-2679771 / 2242078, 390119 / 2242078), (-12059685 / 2242078, 3429975 / 2242078)],
  ![qzero, qzero, qzero, qzero, qzero, qzero, qzero, qzero, (1, 0), (15739 / 14926, 13667 / 44778), (-31696 / 22389, 5866 / 22389), (75793 / 44778, 2617 / 14926), (2 / 3, 1 / 3), (-7 / 3, 1 / 3), (4375 / 7463, 1389 / 7463), (-20545 / 22389, 1597 / 22389)],
  ![qzero, qzero, qzero, qzero, qzero, qzero, qzero, qzero, qzero, (1, 0), (351 / 1052, 3 / 1052), (-805 / 1052, 119 / 1052), qzero, qzero, (-247 / 1052, -119 / 1052), (-351 / 1052, -3 / 1052)],
  ![qzero, qzero, qzero, qzero, qzero, qzero, qzero, qzero, qzero, qzero, (1, 0), (2 / 3, 1 / 3), qzero, qzero, (-2 / 3, -1 / 3), (-1, 0)]]

def reconstructed (i j : Fin 16) : Q13 :=
  (List.finRange 11).foldl (fun acc k =>
    qadd acc (qmul (pivots k) (qmul (squareRows k i) (squareRows k j)))) qzero

theorem reconstructed_eq : ∀ i j, reconstructed i j = gram i j := by
  decide +kernel

noncomputable def toReal (x : Q13) : ℝ :=
  (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 13

theorem toReal_zero : toReal qzero = 0 := by
  norm_num [toReal, qzero]

theorem toReal_add (x y : Q13) : toReal (qadd x y) = toReal x + toReal y := by
  push_cast [toReal, qadd]
  ring

theorem toReal_mul (x y : Q13) : toReal (qmul x y) = toReal x * toReal y := by
  push_cast [toReal, qmul]
  have hs : Real.sqrt (13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * hs

theorem sqrt13_bounds : (7 / 2 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 4 := by
  have hs : Real.sqrt (13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (13 : ℝ)
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 7 / 2 + Real.sqrt (13 : ℝ) by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4 + Real.sqrt (13 : ℝ) by linarith)]

theorem pivots_pos (i : Fin 11) : 0 < toReal (pivots i) := by
  have hr := sqrt13_bounds.1
  fin_cases i <;> norm_num [pivots, toReal] <;> linarith

def pairAt : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5), (2, 3),
    (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def adjacent (p : Fin 6 × Fin 6) : Bool :=
  decide (p.2.val = p.1.val + 1 ∨ p = (0, 5))

def qsum {α : Type} (xs : List α) (f : α → Q13) : Q13 :=
  xs.foldl (fun acc x => qadd acc (f x)) qzero

def cycleEdges : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]

def swapBits (e : Fin 6 × Fin 6) (x : Fin 6 → Bool) : Fin 6 → Bool :=
  Function.update (Function.update x e.1 (x e.2)) e.2 (x e.1)

def weightThreeMagnitude (x : Fin 6 → Bool) : Q13 :=
  let changes := (cycleEdges.filter fun e => x e.1 != x e.2).length
  if changes = 6 then (1, 1) else if changes = 4 then (2, 0) else (-3, 1)

def amplitude (x : Fin 6 → Bool) : Q13 :=
  if ((List.finRange 6).filter x).length = 3 then
    let mag := weightThreeMagnitude x
    if x 0 ^^ x 2 ^^ x 4 then (-mag.1, -mag.2) else mag
  else qzero

def rowWeight (x : Fin 6 → Bool) : Q13 :=
  if ((List.finRange 6).filter x).length = 3 then weightThreeMagnitude x else (2, 0)

def twiceEnergy : Q13 := (5, 1)

theorem eigenvector_coordinates : ∀ x : Fin 6 → Bool,
    qsum cycleEdges (fun e =>
      let y := amplitude (swapBits e x)
      qadd (amplitude x) (-y.1, -y.2)) = qmul twiceEnergy (amplitude x) := by
  decide +kernel

def rationalLowerBound (c : Q13) : ℚ :=
  c.1 + c.2 * (if 0 ≤ c.2 then 7 / 2 else 4)

theorem rationalLowerBound_le (c : Q13) : (rationalLowerBound c : ℝ) ≤ toReal c := by
  unfold rationalLowerBound toReal
  split_ifs with hc
  · push_cast
    have h := mul_le_mul_of_nonneg_left sqrt13_bounds.1.le
      (show 0 ≤ (c.2 : ℝ) by exact_mod_cast hc)
    linarith
  · push_cast
    have h := mul_le_mul_of_nonpos_left sqrt13_bounds.2.le
      (show (c.2 : ℝ) ≤ 0 by exact_mod_cast (lt_of_not_ge hc).le)
    linarith

theorem rowWeight_lower : ∀ x, 0 < rationalLowerBound (rowWeight x) := by
  decide +kernel

def rowTotal (x : Fin 6 → Bool) : Q13 :=
  qsum cycleEdges fun e =>
    if x e.1 = x e.2 then qzero
    else qadd (rowWeight x) (rowWeight (swapBits e x))

def rowResidual (x : Fin 6 → Bool) : Q13 :=
  let rhs := qmul twiceEnergy (rowWeight x)
  let lhs := rowTotal x
  (rhs.1 - lhs.1, rhs.2 - lhs.2)

theorem rowResidual_lower : ∀ x, 0 ≤ rationalLowerBound (rowResidual x) := by
  decide +kernel

theorem toReal_sub (x y : Q13) :
    toReal (x.1 - y.1, x.2 - y.2) = toReal x - toReal y := by
  push_cast [toReal]
  ring

theorem toReal_qsum {α : Type} (xs : List α) (f : α → Q13) :
    toReal (qsum xs f) = (xs.map (fun x => toReal (f x))).sum := by
  have aux (ys : List α) (a : Q13) :
      toReal (ys.foldl (fun acc x => qadd acc (f x)) a) =
      toReal a + (ys.map (fun x => toReal (f x))).sum := by
    induction ys generalizing a with
    | nil => simp
    | cons x ys ih =>
      simp only [List.foldl_cons, ih, toReal_add, List.map_cons, List.sum_cons, add_assoc]
  rw [qsum, aux, toReal_zero, zero_add]

theorem rowWeight_pos (x : Fin 6 → Bool) : 0 < toReal (rowWeight x) :=
  (show (0 : ℝ) < (rationalLowerBound (rowWeight x) : ℝ) by
    exact_mod_cast rowWeight_lower x).trans_le (rationalLowerBound_le (rowWeight x))

theorem rowTotal_bound (x : Fin 6 → Bool) :
    toReal (rowTotal x) ≤ toReal twiceEnergy * toReal (rowWeight x) := by
  have hl := (show (0 : ℝ) ≤ (rationalLowerBound (rowResidual x) : ℝ) by
    exact_mod_cast rowResidual_lower x).trans (rationalLowerBound_le (rowResidual x))
  rw [rowResidual, toReal_sub, toReal_mul] at hl
  linarith

theorem swapBits_involutive : ∀ e ∈ cycleEdges,
    ∀ x, swapBits e (swapBits e x) = x := by
  decide +kernel

theorem swapBits_fixed : ∀ e ∈ cycleEdges,
    ∀ x, swapBits e x = x ↔ x e.1 = x e.2 := by
  decide +kernel

end SixCycle
