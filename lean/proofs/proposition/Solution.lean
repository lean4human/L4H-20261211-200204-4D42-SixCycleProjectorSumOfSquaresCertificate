import Target
import SixCycle.Algebra
import SixCycle.CoefficientCheck

open SixCycle

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  dsimp only
  refine ⟨energy, ?_, 11, squareCoefficient,
    (fun p => (toReal (-gram (pairSlot p).succ (pairSlot p).succ) : ℂ)),
    (fun _ => 0), (fun t => (toReal (overlapMultiplier t) : ℂ)), ?_⟩
  · let : Fintype Pair := Fintype.ofFinite Pair
    exact energy_isGreatest
  · let : Fintype Pair := Fintype.ofFinite Pair
    have hcoeff : certificateCoefficients = targetCoefficients :=
      funext fun i => funext (certificateCoefficients_eq i)
    have h := projectorCertificate hcoeff
    simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have ht : Fintype.ofFinite Triple = (inferInstance : Fintype Triple) := Subsingleton.elim _ _
    rw [ht]
    exact h
