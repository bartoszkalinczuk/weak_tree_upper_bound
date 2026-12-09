import TreeCert.Tree

/-!
# Bad sequences and the potential-function lemma

`Bad n seq`: no earlier tree embeds into a later one, and `|T_i| ≤ i + 1 + n` (0-based `i`).
A *simulation with potential* relates prefixes of real play to abstract positions `q` carrying a
potential `Φ q`; if every legal real move can be answered by a related abstract position whose
potential is smaller by at least one, the number of remaining moves is at most `Φ`.
-/

/-- Trees `T_0, T_1, …` with `|T_i| ≤ i + 1 + n` and no `T_i` embedding into a later `T_j`. -/
def Bad (n : Nat) (seq : List Tree) : Prop :=
  (∀ i (hi : i < seq.length), seq[i].size ≤ i + 1 + n) ∧
  (∀ i j (hij : i < j) (hj : j < seq.length), ¬ Emb seq[i] seq[j])

/-- A legal move after the prefix `P`: a tree small enough for the next index that no earlier tree
embeds into. -/
def Legal (n : Nat) (P : List Tree) (t : Tree) : Prop :=
  t.size ≤ P.length + 1 + n ∧ ∀ s ∈ P, ¬ Emb s t

theorem Bad.take {n : Nat} {seq : List Tree} (h : Bad n seq) (k : Nat) : Bad n (seq.take k) := by
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · simp only [List.length_take] at hi
    simpa using h.1 i (by omega)
  · simp only [List.length_take] at hj
    simpa using h.2 i j hij (by omega)

theorem Bad.legal {n : Nat} {seq : List Tree} (h : Bad n seq) {k : Nat} (hk : k < seq.length) :
    Legal n (seq.take k) seq[k] := by
  refine ⟨?_, fun s hs => ?_⟩
  · have := h.1 k hk
    simp only [List.length_take]
    have : min k seq.length = k := by omega
    omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    simp only [List.length_take] at hi
    simpa using h.2 i k (by omega) hk

/-- The potential lemma. `R P q`: abstract position `q` covers the prefix `P`. -/
theorem potential_bound {n : Nat} {Q : Type} (R : List Tree → Q → Prop) (Φ : Q → Nat)
    (step : ∀ P q t, R P q → Legal n P t → ∃ q', R (P ++ [t]) q' ∧ Φ q' + 1 ≤ Φ q)
    {seq : List Tree} (hseq : Bad n seq) {k : Nat} {q : Q} (hk : k ≤ seq.length)
    (hR : R (seq.take k) q) : seq.length - k ≤ Φ q := by
  -- induction on the number of remaining trees
  generalize hm : seq.length - k = m
  induction m generalizing k q with
  | zero => omega
  | succ m ih =>
    have hk' : k < seq.length := by omega
    obtain ⟨q', hR', hΦ⟩ := step _ _ _ hR (hseq.legal hk')
    have htake : seq.take k ++ [seq[k]] = seq.take (k + 1) := by
      rw [List.take_succ, List.getElem?_eq_getElem hk']; rfl
    rw [htake] at hR'
    have := ih (k := k + 1) (q := q') (by omega) hR' (by omega)
    omega
