import SixCycle.Certificate
import SixCycle.Spectral

namespace SixCycle

open scoped BigOperators

abbrev Config := Fin 6 → Bool

def edgeSet : Finset (Fin 6 × Fin 6) := cycleEdges.toFinset

theorem edgeSum {R : Type*} [AddCommMonoid R] (f : Fin 6 × Fin 6 → R) :
    ∑ e ∈ edgeSet, f e = (cycleEdges.map f).sum := by
  simp [edgeSet, cycleEdges]

def indicator (x y : Config) : ℝ := if x = y then 1 else 0

def doubledEdge (e : Fin 6 × Fin 6) (s t : Config) : ℝ :=
  indicator s t - indicator s (swapBits e t)

def doubledHamiltonian (s t : Config) : ℂ :=
  ∑ e ∈ edgeSet, (doubledEdge e s t : ℂ)

def edgeMajorant (e : Fin 6 × Fin 6) (s t : Config) : ℝ :=
  if swapBits e s = s then 0 else indicator s t + indicator (swapBits e s) t

def majorant (s t : Config) : ℝ :=
  ∑ e ∈ edgeSet, edgeMajorant e s t

theorem swap_iff {e : Fin 6 × Fin 6} (he : e ∈ edgeSet) (s t : Config) :
    s = swapBits e t ↔ swapBits e s = t := by
  have hin := swapBits_involutive e (List.mem_toFinset.mp he)
  constructor
  · intro h
    rw [h, hin]
  · intro h
    rw [← h, hin]

theorem edgeMajorant_symm {e : Fin 6 × Fin 6} (he : e ∈ edgeSet) (s t : Config) :
    edgeMajorant e s t = edgeMajorant e t s := by
  have hi := swap_iff he s t
  unfold edgeMajorant indicator
  by_cases hst : s = t
  · subst t
    rfl
  by_cases hswap : swapBits e s = t
  · have htswap : swapBits e t = s := (hi.mpr hswap).symm
    simp [hst, Ne.symm hst, hswap, htswap]
  · have htswap : swapBits e t ≠ s := fun h => hswap (hi.mp h.symm)
    simp [hst, Ne.symm hst, hswap, htswap]

theorem norm_doubledEdge_le {e : Fin 6 × Fin 6} (he : e ∈ edgeSet) (s t : Config) :
    ‖(doubledEdge e s t : ℂ)‖ ≤ edgeMajorant e s t := by
  have hi := swap_iff he s t
  rw [Complex.norm_real]
  unfold doubledEdge edgeMajorant indicator
  simp only [hi, Real.norm_eq_abs]
  by_cases hfixed : swapBits e s = s
  · simp [hfixed]
  · rw [ite_eq_right hfixed]
    split_ifs <;> norm_num

theorem norm_doubledHamiltonian_le (s t : Config) :
    ‖doubledHamiltonian s t‖ ≤ majorant s t := by
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun _ he => norm_doubledEdge_le he s t))

theorem majorant_symm (s t : Config) : majorant s t = majorant t s := by
  exact Finset.sum_congr rfl fun _ he => edgeMajorant_symm he s t

theorem edgeMajorant_sum (e : Fin 6 × Fin 6) (s : Config) :
    (∑ t, edgeMajorant e s t * toReal (rowWeight t)) =
      if swapBits e s = s then 0 else toReal (rowWeight s) + toReal (rowWeight (swapBits e s)) := by
  unfold edgeMajorant indicator
  split_ifs with h
  · simp
  · simp [add_mul, Finset.sum_add_distrib, ite_mul]

theorem majorant_row (s : Config) :
    ∑ t, majorant s t * toReal (rowWeight t) = toReal (rowTotal s) := by
  unfold majorant rowTotal
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, toReal_qsum, ← edgeSum]
  apply Finset.sum_congr rfl
  intro e he
  rw [edgeMajorant_sum]
  simp only [swapBits_fixed e (List.mem_toFinset.mp he)]
  split_ifs <;> simp [toReal_zero, toReal_add]

theorem doubledPhysicalBound (v : Config → ℂ) :
    (∑ s, ∑ t, star (v s) * doubledHamiltonian s t * v t).re ≤
      toReal twiceEnergy * (∑ s, Complex.normSq (v s)) :=
  weighted_bound doubledHamiltonian majorant (fun x => toReal (rowWeight x))
    (toReal twiceEnergy) norm_doubledHamiltonian_le majorant_symm rowWeight_pos
    (fun s => by rw [majorant_row]; exact rowTotal_bound s) v

theorem doubled_apply (v : Config → ℂ) (s : Config) :
    ∑ t, doubledHamiltonian s t * v t =
      (cycleEdges.map (fun e => v s - v (swapBits e s))).sum := by
  unfold doubledHamiltonian
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← edgeSum]
  apply Finset.sum_congr rfl
  intro e he
  have h (t : Config) :
      (doubledEdge e s t : ℂ) * v t =
        (if s = t then v t else 0) - (if swapBits e s = t then v t else 0) := by
    simp only [doubledEdge, indicator, swap_iff he s t]
    split_ifs <;> push_cast <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

noncomputable def eigenvector (s : Config) : ℂ := (toReal (amplitude s) : ℂ)

theorem eigenvector_eq (s : Config) :
    ∑ t, doubledHamiltonian s t * eigenvector t = (toReal twiceEnergy : ℂ) * eigenvector s := by
  rw [doubled_apply]
  have h := congrArg toReal (eigenvector_coordinates s)
  have hneg (x y : Q13) : toReal (qadd x (-y.1, -y.2)) = toReal x - toReal y := by
    simpa [qadd, sub_eq_add_neg] using toReal_sub x y
  simp only [toReal_qsum, toReal_mul, hneg] at h
  rw [show (cycleEdges.map (fun e => eigenvector s - eigenvector (swapBits e s))).sum =
      Complex.ofRealHom ((cycleEdges.map (fun e =>
        toReal (amplitude s) - toReal (amplitude (swapBits e s)))).sum) by
    rw [map_list_sum, List.map_map]
    simp [eigenvector, Function.comp_def]]
  rw [h, map_mul]
  rfl

def alternating : Config := fun i => i.val % 2 = 1

theorem amplitude_alternating : amplitude alternating = (1, 1) := by decide +kernel

theorem eigenvector_ne_zero : eigenvector alternating ≠ 0 := by
  have h := sqrt13_bounds.1
  unfold eigenvector
  rw [amplitude_alternating]
  apply Complex.ofReal_ne_zero.mpr
  norm_num [toReal]
  linarith

theorem attaining_vector :
    ∃ v : Config → ℂ,
      (∑ s, Complex.normSq (v s)) = 1 ∧
      (∑ s, ∑ t, star (v s) * doubledHamiltonian s t * v t).re = toReal twiceEnergy := by
  let mass := ∑ s, Complex.normSq (eigenvector s)
  have hm : 0 < mass := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun s => Complex.normSq (eigenvector s))
      (fun s _ => Complex.normSq_nonneg (eigenvector s)) (Finset.mem_univ alternating)
    have hpos : 0 < Complex.normSq (eigenvector alternating) :=
      Complex.normSq_pos.mpr eigenvector_ne_zero
    exact hpos.trans_le h
  let norm := (Real.sqrt mass : ℂ)
  let v := fun s => eigenvector s / norm
  have hnorm : Complex.normSq norm = mass := by
    simpa [norm, Complex.normSq_ofReal, pow_two] using Real.mul_self_sqrt hm.le
  have hv : (∑ s, Complex.normSq (v s)) = 1 := by
    simp only [v, Complex.normSq_div, hnorm, ← Finset.sum_div]
    exact div_self hm.ne'
  have hvEigen (s : Config) :
      ∑ t, doubledHamiltonian s t * v t = (toReal twiceEnergy : ℂ) * v s := by
    change (∑ t, doubledHamiltonian s t * (eigenvector t / norm)) =
      (toReal twiceEnergy : ℂ) * (eigenvector s / norm)
    simp only [← mul_div_assoc, ← Finset.sum_div, eigenvector_eq]
  refine ⟨v, hv, ?_⟩
  calc
    (∑ s, ∑ t, star (v s) * doubledHamiltonian s t * v t).re =
        (∑ s, star (v s) * ((toReal twiceEnergy : ℂ) * v s)).re := by
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      simp only [mul_assoc, ← Finset.mul_sum, hvEigen]
    _ = ∑ s, toReal twiceEnergy * Complex.normSq (v s) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    _ = _ := by rw [← Finset.mul_sum, hv, mul_one]

abbrev Pair := {p : Fin 6 × Fin 6 // p.1 < p.2}

noncomputable def targetHamiltonian [Fintype Pair] (s t : Config) : ℂ :=
  ∑ p : Pair, (if p.val.2.val = p.val.1.val + 1 ∨ p.val = (0, 5) then 1 else 0) *
    ((if s = t then 1 else 0) - (if s = swapBits p.val t then 1 else 0)) / 2

theorem mem_edgeSet : ∀ e : Fin 6 × Fin 6,
    e ∈ edgeSet ↔ e.1 < e.2 ∧ adjacent e = true := by
  decide +kernel

theorem doubledHamiltonian_eq [Fintype Pair] (s t : Config) :
    doubledHamiltonian s t = 2 * targetHamiltonian s t := by
  have hsum :
      (∑ e ∈ edgeSet, (doubledEdge e s t : ℂ)) =
      ∑ p : Pair, if adjacent p.val then (doubledEdge p.val s t : ℂ) else 0 := by
    let f := fun e : Fin 6 × Fin 6 => (doubledEdge e s t : ℂ)
    calc
      _ = ∑ e ∈ Finset.univ.filter (fun e : Fin 6 × Fin 6 => e.1 < e.2),
          if adjacent e then f e else 0 := by
        rw [Finset.sum_filter]
        have h' : edgeSet = (Finset.univ.filter
            (fun e : Fin 6 × Fin 6 => e.1 < e.2)).filter (fun e => adjacent e = true) := by
          ext e
          simp [mem_edgeSet]
        rw [h', Finset.sum_filter, Finset.sum_filter]
      _ = _ := Finset.sum_subtype _ (by simp) _
  rw [doubledHamiltonian, hsum, targetHamiltonian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold adjacent doubledEdge indicator
  simp only [decide_eq_true_eq]
  split_ifs <;> push_cast <;> ring

noncomputable def energy : ℝ := toReal twiceEnergy / 2

theorem targetExpectation_double [Fintype Pair] (v : Config → ℂ) :
    (∑ s, ∑ t, star (v s) * doubledHamiltonian s t * v t).re =
      2 * (∑ s, ∑ t, star (v s) * targetHamiltonian s t * v t).re := by
  have h : (∑ s, ∑ t, star (v s) * doubledHamiltonian s t * v t) =
      2 * (∑ s, ∑ t, star (v s) * targetHamiltonian s t * v t) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [doubledHamiltonian_eq]
    ring
  rw [h, Complex.mul_re]
  norm_num

theorem energy_isGreatest [Fintype Pair] :
    IsGreatest {m : ℝ | ∃ v : Config → ℂ, (∑ s, Complex.normSq (v s)) = 1 ∧
      (∑ s, ∑ t, star (v s) * targetHamiltonian s t * v t).re = m} energy := by
  constructor
  · obtain ⟨v, hv, he⟩ := attaining_vector
    refine ⟨v, hv, ?_⟩
    rw [targetExpectation_double] at he
    unfold energy
    linarith
  · rintro m ⟨v, hnorm, rfl⟩
    have h := doubledPhysicalBound v
    rw [hnorm, mul_one, targetExpectation_double] at h
    unfold energy
    change _ ≤ _
    linarith

end SixCycle
