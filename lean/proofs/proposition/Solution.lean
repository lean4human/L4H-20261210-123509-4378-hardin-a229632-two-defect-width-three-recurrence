-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229632Strip

open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects

private theorem tailDefects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : HardinA229632.Row q k) (rs : List (HardinA229632.Row q k)) :
    HardinA229632.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
      simp only [HardinA229632.tailDefects, DefectTransfer.tailDefects,
        HardinA229632.bondDefects, DefectTransfer.bondDefects, ih]

private theorem defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (HardinA229632.Row q k)) :
    HardinA229632.defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [HardinA229632.defects, DefectTransfer.defects,
        HardinA229632.bondDefects, DefectTransfer.bondDefects, tailDefects_eq]

private theorem count_eq (n : ℕ) : HardinA229632.a n = HardinA229632Strip.a n := by
  unfold HardinA229632.a HardinA229632Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  let rows : List (HardinA229632.Row 3 3) := List.ofFn fun i j => A (i, j)
  let cellOrder : LinearOrder (Fin n × Fin 3) :=
    LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  -- The recurrence module's private bond sets unfold to these public bond sets.
  have defects_iff :
      HardinA229632.defects HardinA229632.horizontal HardinA229632.between rows = 2 ↔
        DefectTransfer.defects HardinA229581Strip.horizontal HardinA229529Strip.between rows = 2 := by
    simp only [defects_eq, HardinA229632.horizontal, HardinA229581Strip.horizontal,
      HardinA229632.between, HardinA229529Strip.between, HardinA229632.antidiagonal,
      HardinA229581Strip.antidiagonal]
  have canonical_iff :
      @HardinA229632.Canonical _ cellOrder.toLT 3 A ↔
        @HardinA233177Canonical.Canonical _ cellOrder.toLT 3 A := by
    simp only [HardinA229632.Canonical, HardinA233177Canonical.Canonical]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
    exact and_congr defects_iff canonical_iff

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [count_eq] using HardinA229632Strip.result t
