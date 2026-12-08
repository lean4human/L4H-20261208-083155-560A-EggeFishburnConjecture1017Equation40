import Mathlib

/-- The forbidden Fishburn occurrence uses adjacent positions and consecutive values.
Positions are zero-based, while permutation values start at one. -/
def EggeFishburnEq40.isFishburn (p : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < p.length →
    ¬ (p.getD i 0 = p.getD j 0 + 1 ∧ p.getD j 0 + 1 < p.getD (i + 1) 0)

/-- A classical pattern occurs when an increasing relabeling of its ranks gives
a sublist of the permutation. The patterns in the target use ranks from one. -/
def EggeFishburnEq40.occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ p) ∧
    (pattern.map value).Sublist p

/-- The set of Fishburn permutations of `1, …, n` avoiding each listed pattern. -/
def EggeFishburnEq40.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ EggeFishburnEq40.isFishburn p ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburnEq40.occurs pattern p}

/-- Egge, arXiv:2208.01484v1, Conjecture 10.17, equation (40). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    let count := fun patterns => (EggeFishburnEq40.avoiders n patterns).ncard
    let expected := n.choose 2 + 1
    count [[3, 2, 1], [3, 1, 4, 2], [2, 1, 4, 3]] = expected ∧
    count [[3, 2, 1], [1, 4, 2, 3], [2, 1, 4, 3]] = expected ∧
    count [[3, 2, 1], [2, 1, 4, 3], [3, 1, 2, 4]] = expected ∧
    count [[3, 2, 1], [2, 1, 4, 3], [4, 1, 2, 3]] = expected
