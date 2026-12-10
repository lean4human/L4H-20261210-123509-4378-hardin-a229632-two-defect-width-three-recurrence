import Mathlib

/-- The two horizontal bonds of a row. -/
def HardinA229632.horizontal : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image fun j : Fin 2 => (j.castSucc, j.succ)

/-- The antidiagonal bonds from one row to the next. -/
def HardinA229632.antidiagonal : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image fun j : Fin 2 => (j.succ, j.castSucc)

/-- The four crossed bonds between consecutive rows. -/
def HardinA229632.between : Finset (Fin 3 × Fin 3) :=
  HardinA229632.antidiagonal ∪ HardinA229632.antidiagonal.image Prod.swap

abbrev HardinA229632.Row (q k : ℕ) := Fin k → Fin q

/-- Count the bonds whose endpoint colours agree. -/
def HardinA229632.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : HardinA229632.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229632.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229632.Row q k → List (HardinA229632.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    HardinA229632.bondDefects V r t + HardinA229632.bondDefects H t t +
      HardinA229632.tailDefects H V t ts

def HardinA229632.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229632.Row q k) → ℕ
  | [] => 0
  | r :: rs => HardinA229632.bondDefects H r r + HardinA229632.tailDefects H V r rs

/-- Every smaller colour must occur before a given colour first appears. -/
def HardinA229632.Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- Count row-major canonical colourings with exactly two monochromatic bonds. -/
def HardinA229632.a (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 3 → Fin 3 =>
    @HardinA229632.Canonical (Fin n × Fin 3)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold HardinA229632.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 3 → Fin 3 =>
    HardinA229632.defects HardinA229632.horizontal HardinA229632.between
      (List.ofFn fun i j => A (i, j)) = 2 ∧
    (@HardinA229632.Canonical (Fin n × Fin 3)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The OEIS A229632 recurrence at row counts t + 8. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (HardinA229632.a (t + 8) : ℤ) =
      15 * HardinA229632.a (t + 7) - 81 * HardinA229632.a (t + 6) +
      185 * HardinA229632.a (t + 5) - 162 * HardinA229632.a (t + 4) +
      60 * HardinA229632.a (t + 3) - 8 * HardinA229632.a (t + 2)
