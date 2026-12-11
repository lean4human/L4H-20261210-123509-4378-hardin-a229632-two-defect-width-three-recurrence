-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229632Strip

theorem wishpool_solution : wishpool_target_prop := by
  have count_eq (n : ℕ) : HardinA229632.a n =
      D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229632Strip.a n := rfl
  intro t
  simpa only [count_eq] using
    D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229632Strip.result t
