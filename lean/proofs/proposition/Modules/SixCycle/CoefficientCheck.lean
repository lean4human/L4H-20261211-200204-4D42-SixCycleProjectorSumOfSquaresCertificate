import SixCycle.Polynomial

namespace SixCycle

private theorem coefficient_row_0 :
    ∀ j, certificateCoefficients 0 j = targetCoefficients 0 j := by
  decide +kernel

private theorem coefficient_row_1 :
    ∀ j, certificateCoefficients 1 j = targetCoefficients 1 j := by
  decide +kernel

private theorem coefficient_row_2 :
    ∀ j, certificateCoefficients 2 j = targetCoefficients 2 j := by
  decide +kernel

private theorem coefficient_row_3 :
    ∀ j, certificateCoefficients 3 j = targetCoefficients 3 j := by
  decide +kernel

private theorem coefficient_row_4 :
    ∀ j, certificateCoefficients 4 j = targetCoefficients 4 j := by
  decide +kernel

private theorem coefficient_row_5 :
    ∀ j, certificateCoefficients 5 j = targetCoefficients 5 j := by
  decide +kernel

private theorem coefficient_row_6 :
    ∀ j, certificateCoefficients 6 j = targetCoefficients 6 j := by
  decide +kernel

private theorem coefficient_row_7 :
    ∀ j, certificateCoefficients 7 j = targetCoefficients 7 j := by
  decide +kernel

private theorem coefficient_row_8 :
    ∀ j, certificateCoefficients 8 j = targetCoefficients 8 j := by
  decide +kernel

private theorem coefficient_row_9 :
    ∀ j, certificateCoefficients 9 j = targetCoefficients 9 j := by
  decide +kernel

private theorem coefficient_row_10 :
    ∀ j, certificateCoefficients 10 j = targetCoefficients 10 j := by
  decide +kernel

private theorem coefficient_row_11 :
    ∀ j, certificateCoefficients 11 j = targetCoefficients 11 j := by
  decide +kernel

private theorem coefficient_row_12 :
    ∀ j, certificateCoefficients 12 j = targetCoefficients 12 j := by
  decide +kernel

private theorem coefficient_row_13 :
    ∀ j, certificateCoefficients 13 j = targetCoefficients 13 j := by
  decide +kernel

private theorem coefficient_row_14 :
    ∀ j, certificateCoefficients 14 j = targetCoefficients 14 j := by
  decide +kernel

private theorem coefficient_row_15 :
    ∀ j, certificateCoefficients 15 j = targetCoefficients 15 j := by
  decide +kernel

theorem certificateCoefficients_eq : ∀ i j, certificateCoefficients i j = targetCoefficients i j := by
  intro i
  fin_cases i
  · exact coefficient_row_0
  · exact coefficient_row_1
  · exact coefficient_row_2
  · exact coefficient_row_3
  · exact coefficient_row_4
  · exact coefficient_row_5
  · exact coefficient_row_6
  · exact coefficient_row_7
  · exact coefficient_row_8
  · exact coefficient_row_9
  · exact coefficient_row_10
  · exact coefficient_row_11
  · exact coefficient_row_12
  · exact coefficient_row_13
  · exact coefficient_row_14
  · exact coefficient_row_15

end SixCycle
