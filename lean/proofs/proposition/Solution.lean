import Target
import ChD

theorem wishpool_solution : wishpool_target_prop := by
  intro w hw
  dsimp only
  intro a b c ha hc hab hbc
  let m : PowerSeries ℝ := PowerSeries.mk (fun n : ℕ => w (Polynomial.X ^ n))
  have h : PowerSeries.constantCoeff m = 1 := by
    unfold m
    rw [PowerSeries.constantCoeff_mk, pow_zero, hw]
  exact ⟨ha.1.trans hab,
    CauchyInterval.result (PowerSeries.constantCoeff_logOf h) ha.2 hc.2 hab hbc⟩
