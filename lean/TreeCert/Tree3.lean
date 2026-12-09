import TreeCert.Openings

/-!
# Definitions for the top level (`Assembly.lean` has the theorem)

`restBound` bounds the trees after the opening; `Continues o seq` says that `seq` from index 3 on is
a legal continuation of the opening `o`.
-/

/-- Bound on the number of trees after the first three. -/
def restBound : Nat := 3 * 2 ^ 48 - 8 - 3

/-- A continuation of the opening `o`: trees `seq[3], seq[4], …` with the size rule of their
index, none above a tree of `o` or an earlier continuation tree. -/
def Continues (o : List Tree) (seq : List Tree) : Prop :=
  (∀ i (hi : i < seq.length), 3 ≤ i → seq[i].size ≤ i + 1 + 3) ∧
  (∀ i j (hij : i < j) (hj : j < seq.length), 3 ≤ i → ¬ Emb seq[i] seq[j]) ∧
  (∀ x ∈ o, ∀ j (hj : j < seq.length), 3 ≤ j → ¬ Emb x seq[j])
