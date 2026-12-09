import TreeCert.Bridge
import TreeCert.Lemma1

/-!
# Paths played last: gains

`gain P N = run P N - N`. The potential is at least `N` plus the gains of all phase lists
(`bestVal_ge_gain`), because gains only grow when a list is played from a larger limit.
-/

namespace Phase

def gain (P : List Nat) (N : Nat) : Nat := run P N - N

theorem gain_mono : ∀ (P : List Nat) {Z Z' : Nat}, Z ≤ Z' → run P Z - Z ≤ run P Z' - Z'
  | [], _, _, _ => by simp [run]
  | o :: P, Z, Z', h => by
    simp only [run]
    have := gain_mono P (g_mono o h)
    have h1 := le_run P (g o Z)
    have h2 := le_run P (g o Z')
    unfold g at *
    omega

theorem run_append_gain (A B : List Nat) (N : Nat) :
    gain A N + gain B N ≤ gain (A ++ B) N := by
  unfold gain
  rw [run_append]
  have := gain_mono B (le_run A N)
  have := le_run A N
  have := le_run B N
  have := le_run B (run A N)
  omega

theorem gain_sort (P : List Nat) (N : Nat) : gain P N ≤ sortRun P N - N := by
  unfold gain; have := run_le_sort P N; unfold sortRun; omega

/-- The best order is at least `N` plus every gain (each growing family entered at `N` at the latest). -/
theorem bestVal_ge_gain (N : Nat) : ∀ (gs : List (Nat → List Nat)) (acc : List Nat), (∀ ph ∈ gs, Grows ph) →
    N + gain acc N + (gs.map fun g => gain (g N) N).sum ≤ bestVal acc gs N
  | [], acc, _ => by
    simp only [bestVal, List.map_nil, List.sum_nil]
    have := gain_sort acc N
    have := le_run (sort acc) N
    unfold sortRun at *
    omega
  | g :: gs, acc, hg => by
    have hch := bestVal_choose acc (g :: gs) N 0 (by simp)
    simp only [List.getElem_cons_zero, List.eraseIdx_cons_zero] at hch
    have ih := bestVal_ge_gain N gs (acc ++ g (sortRun acc N)) (fun ph h => hg ph (by simp [h]))
    -- the entered list contains the list at `N`
    obtain ⟨D, hD⟩ := hg g (by simp) (sortRun acc N) N (show N ≤ sortRun acc N from le_run (sort acc) N)
    have h1 := run_append_gain acc (g (sortRun acc N)) N
    have h2 : gain (g N) N ≤ gain (g (sortRun acc N)) N := by
      rw [hD]
      have := run_append_gain D (g N) N
      omega
    simp only [List.map_cons, List.sum_cons]
    omega
termination_by gs => gs.length

end Phase

namespace Phase

theorem tsum_le_mul (m : Nat) : ∀ n, tsum m n ≤ n * m
  | 0 => by simp [tsum]
  | n + 1 => by simp only [tsum]; have := tsum_le_mul m n; rw [Nat.succ_mul]; omega

theorem pow_ineq_d : ∀ r : Nat, r * r + r + 2 ≤ 2 * 2 ^ r
  | 0 => by decide
  | r + 1 => by
    have h := Phase.pow_ineq_c (r + 1) (by omega)
    have e : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by grind
    rw [e] at h ⊢
    have := Nat.le_mul_self r
    generalize r * r = q at *
    generalize 2 ^ (r + 1) = X at *
    omega

theorem pow_ineq_e : ∀ H : Nat, 3 ≤ H → 4 * (H * H) + 10 * H + 12 ≤ 12 * 2 ^ H
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, h => absurd h (by decide)
  | 3, _ => by decide
  | H + 4, _ => by
    have ih := pow_ineq_e (H + 3) (by omega)
    have e1 : (H + 4) * (H + 4) = H * H + 8 * H + 16 := by grind
    have e2 : (H + 3) * (H + 3) = H * H + 6 * H + 9 := by grind
    have e0 : 2 ^ (H + 4) = 2 * 2 ^ (H + 3) := by rw [Nat.pow_succ]; omega
    rw [e1, e0]; rw [e2] at ih
    generalize H * H = q at *
    generalize 2 ^ (H + 3) = P at *
    omega

theorem gain_ray (o N : Nat) : gain [o] N = N - o := by simp only [gain, run, g]; omega

/-- Ray: the `v - 2` surviving points are paid twice over. -/
theorem ray_surv {o N v : Nat} (ho : o ≤ 4) (hN : 7 ≤ N) (hv : v ≤ N) : v - 2 ≤ 2 * gain [o] N := by
  rw [gain_ray]; omega

theorem strip_core (r l v N o R T P : Nat) (hr : 0 < r) (ho : o ≤ 1) (hl : N - (o + 2 * r - 1) = l)
    (htop : o + 2 * r - 1 ≤ N) (hv : v ≤ N)
    (hts : T ≤ r * (v - 2)) (hc : R + r * 2 + (l + 2) = N + P * (l + 2))
    (hp : r * r + r + 2 ≤ 2 * P) (hP : r + 1 ≤ P) : T ≤ 2 * (R - N) := by
  by_cases hv2 : v < 2
  · have : v - 2 = 0 := by omega
    rw [this, Nat.mul_zero] at hts; omega
  have hm : r * (v - 2 + 2) ≤ r * (l + 2 * r) := Nat.mul_le_mul_left r (by omega)
  have h1 : (r + 1) * l ≤ P * l := Nat.mul_le_mul_right l hP
  have e1 : r * (l + 2 * r) = r * l + 2 * (r * r) := by rw [Nat.mul_add]; grind
  have e4 : r * (v - 2 + 2) = r * (v - 2) + 2 * r := by rw [Nat.mul_add]; omega
  have e5 : (r + 1) * l = r * l + l := by rw [Nat.add_mul, Nat.one_mul]
  have e2 : P * (l + 2) = P * l + 2 * P := by rw [Nat.mul_add, Nat.mul_comm P 2]
  rw [e1, e4] at hm; rw [e5] at h1; rw [e2] at hc
  generalize r * (v - 2) = A at *
  generalize r * l = B at *
  generalize r * r = q at *
  generalize P * l = D at *
  omega

/-- Triangle strip with offset at most 1: the survivors of a path cut are paid twice over. -/
theorem strip_surv {o r N v : Nat} (ho : o ≤ 1) (htop : o + 2 * r - 1 ≤ N) (hv : v ≤ N) :
    tsum (v - 2) r ≤ 2 * gain (chain (o + 2 * r - 1) 2 r) N := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [tsum]
  have hc := run_chain 2 r (o + 2 * r - 1) N htop (by
    have : (r - 1) * 2 = 2 * r - 2 := by rw [Nat.sub_mul]; omega
    omega)
  exact strip_core r _ v N o _ _ _ hr ho rfl htop hv (tsum_le_mul (v - 2) r) hc (pow_ineq_d r) (le_two_pow r)

theorem full_core (H l v N o R T : Nat) (ho : o ≤ 1) (hN : 7 ≤ N) (hv : v ≤ N) (hH : (N - o) / 2 = H)
    (hlx : N - (o + 2 * H - 1) = l)
    (hc : R + 2 * H + (l + 2) = N + 2 ^ H * (l + 2)) (hd : 2 * T = (v - 2) * (v - 2 + 1))
    (hp : 4 * (H * H) + 10 * H + 12 ≤ 12 * 2 ^ H) : T ≤ 2 * (R - N) := by
  have hl3 : 3 ≤ l + 2 := by omega
  have hm : (v - 2) * (v - 2 + 1) ≤ (2 * H) * (2 * H + 1) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : (2 * H) * (2 * H + 1) = 4 * (H * H) + 2 * H := by grind
  have hP1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have h4 : 3 * (2 ^ H - 1) ≤ (l + 2) * (2 ^ H - 1) := Nat.mul_le_mul_right _ hl3
  have e2 : 2 ^ H * (l + 2) = (l + 2) * (2 ^ H - 1) + (l + 2) := by
    rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right (l + 2) (Nat.two_pow_pos H); omega
  rw [e1] at hm; rw [e2] at hc
  generalize (v - 2) * (v - 2 + 1) = A at *
  generalize (l + 2) * (2 ^ H - 1) = B at *
  generalize H * H = q at *
  generalize 2 ^ H = P at *
  omega

/-- A full triangle with offset at most 1 entered at `N ≥ 7`: all its points below `v - 1`. -/
theorem full_surv {o N v : Nat} (ho : o ≤ 1) (hN : 7 ≤ N) (hv : v ≤ N) :
    tsum (v - 2) (v - 2) ≤ 2 * gain (triRows o N) N := by
  unfold triRows gain
  have hH3 : 3 ≤ (N - o) / 2 := by omega
  have hc := run_chain 2 ((N - o) / 2) (o + 2 * ((N - o) / 2) - 1) N (by omega) (by
    have : ((N - o) / 2 - 1) * 2 = 2 * ((N - o) / 2) - 2 := by rw [Nat.sub_mul]; omega
    omega)
  rw [Nat.mul_comm ((N - o) / 2) 2] at hc
  exact full_core _ _ v N o _ _ ho hN hv rfl rfl hc
    (Phase.tsum_diag (v - 2)) (pow_ineq_e _ hH3)

end Phase

/-! ## Models whose paths kill everything above them -/

open Phase

variable {o : List Tree}

/-- How long a path a tree at point `p` contains: `a + 1` vertices, for quadrants `a + b` vertices. -/
def killLen (k : FKind) (p : Pt) : Nat :=
  match k with
  | .quad => p.2.1 + p.2.2 - 1
  | _ => p.2.1

/-- A model with a paths family `pk` (a ray with offset 0, point `v` = path with `v` vertices) such
that every other allowed tree at a point `(i, a, b)` contains the path with `a + 1` vertices. Other
families are rays with offset ≤ 4, triangles with offset ≤ 1, or tokens. -/
structure PModel (o : List Tree) where
  m : Model o
  pk : Nat
  hpk : m.fams.getD pk dfltFam = ⟨.ray, 0⟩
  path_le : ∀ t, Alive o t → (m.pt t).1 = pk → Emb t (pth ((m.pt t).2.1 - 1))
  path_ge : ∀ t, Alive o t → (m.pt t).1 = pk → Emb (pth ((m.pt t).2.1 - 1)) t
  kill : ∀ t, Alive o t → (m.pt t).1 ≠ pk →
    Emb (pth (killLen (m.fams.getD (m.pt t).1 dfltFam).kind (m.pt t))) t
  kinds : ∀ i, i ≠ pk → ((m.fams.getD i dfltFam).kind = .ray ∧ (m.fams.getD i dfltFam).off ≤ 4) ∨
    ((m.fams.getD i dfltFam).kind = .tri ∧ (m.fams.getD i dfltFam).off ≤ 1) ∨
    (∃ k, (m.fams.getD i dfltFam).kind = .tok k) ∨
    ((m.fams.getD i dfltFam).kind = .quad ∧ (m.fams.getD i dfltFam).off ≤ 1)

/-- Potential with the paths played last (if they are still untouched). -/
def phi2 (s : St) (flag : Bool) (M : Nat) : Nat :=
  if flag then 2 * bestVal s.base s.gs (M + s.extra.length) - M else s.phi M

def Rel2 (pm : PModel o) (A : Tree → Prop) (s : St) (flag : Bool) : Prop :=
  (∀ t, A t → Alive o t) ∧ ∀ t, A t → ((flag = true ∧ (pm.m.pt t).1 = pm.pk) ∨ s.Live (pm.m.pt t))

/-- The paths family is not in the state while it is untouched. -/
def Ok2 (pm : PModel o) (s : St) (flag : Bool) (N : Nat) : Prop :=
  s.Ok pm.m N ∧ (flag = true → (∀ off, (pm.pk, off) ∉ s.rays) ∧ (∀ off r, (pm.pk, off, r) ∉ s.strips) ∧
    ∀ off, (pm.pk, off) ∉ s.grow)

theorem gain_flatMap {α : Type} (f : α → List Nat) (N : Nat) :
    ∀ L : List α, (L.map fun x => gain (f x) N).sum ≤ gain (L.flatMap f) N
  | [] => by simp [gain, run]
  | x :: L => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons]
    have := run_append_gain (f x) (L.flatMap f) N
    have := gain_flatMap f N L
    omega

theorem phi_le_of_drop {s s' : St} {M : Nat} (h : s'.phi (M + 1) + 1 ≤ s.phi M) :
    bestVal s'.base s'.gs (M + 1 + s'.extra.length) ≤ bestVal s.base s.gs (M + s.extra.length) := by
  unfold St.phi at h
  have := le_bestVal s'.base s'.gs (M + 1 + s'.extra.length)
  omega

/-- Points `(i, a, b)` with `a, b ≥ 1` and `a + b ≤ v - 1`. -/
def cutQ (i v : Nat) : List Pt :=
  (List.range (v - 2)).flatMap fun a' => (List.range (v - 2 - a')).map fun b' => (i, a' + 1, b' + 1)

theorem mem_cutQ {i v i' a b : Nat} : (i', a, b) ∈ cutQ i v ↔ i' = i ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b + 1 ≤ v := by
  unfold cutQ
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, rfl, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2, h3⟩; exact ⟨a - 1, by omega, b - 1, by omega, rfl, by omega, by omega⟩

theorem length_cutQ (i v : Nat) : (cutQ i v).length = tsum (v - 2) (v - 2) := by
  unfold cutQ
  generalize v - 2 = m
  have : ∀ n, n ≤ m → ((List.range n).flatMap fun a' => (List.range (m - a')).map fun b' => (i, a' + 1, b' + 1)).length
      = tsum m n := by
    intro n
    induction n with
    | zero => simp [tsum]
    | succ n ih => intro h; rw [List.range_succ, List.flatMap_append]; simp [ih (by omega), tsum]
  exact this m (Nat.le_refl _)

/-- Survivors in the columns `a ≤ C` of an opened quadrant: `1 ≤ a ≤ C`, `1 ≤ b`, `a + b ≤ v - 1`. -/
def cutColsQ (i v C : Nat) : List Pt :=
  (List.range C).flatMap fun a' => (List.range (v - 2 - a')).map fun b' => (i, a' + 1, b' + 1)

/-- Survivors in the rows `b ≤ R` above `Cr`: `Cr < a`, `1 ≤ b ≤ R`, `a + b ≤ v - 1`. -/
def cutRowsQ (i v Cr R : Nat) : List Pt :=
  (List.range R).flatMap fun b' => (List.range (v - 2 - Cr - b')).map fun a' => (i, Cr + 1 + a', b' + 1)

theorem mem_cutColsQ {i v C i' a b : Nat} :
    (i', a, b) ∈ cutColsQ i v C ↔ i' = i ∧ 1 ≤ a ∧ a ≤ C ∧ 1 ≤ b ∧ a + b + 1 ≤ v := by
  unfold cutColsQ
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, rfl, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2, h3, h4⟩; exact ⟨a - 1, by omega, b - 1, by omega, rfl, by omega, by omega⟩

theorem mem_cutRowsQ {i v Cr R i' a b : Nat} :
    (i', a, b) ∈ cutRowsQ i v Cr R ↔ i' = i ∧ Cr < a ∧ 1 ≤ b ∧ b ≤ R ∧ a + b + 1 ≤ v := by
  unfold cutRowsQ
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb, a', ha, rfl, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2, h3, h4⟩; exact ⟨b - 1, by omega, a - Cr - 1, by omega, rfl, by omega, by omega⟩

theorem length_box_list (i m : Nat) (f : Nat → Nat → Pt) :
    ∀ n, ((List.range n).flatMap fun a' => (List.range (m - a')).map (f a')).length = tsum m n
  | 0 => by simp [tsum]
  | n + 1 => by rw [List.range_succ, List.flatMap_append]; simp [length_box_list i m f n, tsum]

theorem length_cutColsQ (i v C : Nat) : (cutColsQ i v C).length = tsum (v - 2) C :=
  length_box_list i (v - 2) (fun a' b' => (i, a' + 1, b' + 1)) C

theorem length_cutRowsQ (i v Cr R : Nat) : (cutRowsQ i v Cr R).length = tsum (v - 2 - Cr) R :=
  length_box_list i (v - 2 - Cr) (fun b' a' => (i, Cr + 1 + a', b' + 1)) R

/-- Survivors of a path with `v` vertices: everything at first coordinate `≤ v - 2`. -/
def pathSurv (s : St) (v : Nat) : List Pt :=
  s.rays.flatMap (fun x => cutRay x.1 (v - 1)) ++ s.strips.flatMap (fun x => cutRows x.1 (v - 1) 1 x.2.2) ++
    s.grow.flatMap (fun x => cutRows x.1 (v - 1) 1 (v - 2)) ++ s.qgrow.flatMap (fun x => cutQ x.1 v) ++
    s.qopen.flatMap fun q => cutColsQ q.1 v q.2.2.1 ++ cutRowsQ q.1 v q.2.2.2.1 q.2.2.2.2

theorem length_flatMap_sum {α : Type} (f : α → List Pt) :
    ∀ L : List α, (L.flatMap f).length = (L.map fun x => (f x).length).sum
  | [] => rfl
  | x :: L => by simp [List.flatMap_cons, length_flatMap_sum f L]

theorem sum_le_sum_map {α : Type} {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    ∀ L : List α, (L.map f).sum ≤ (L.map g).sum
  | [] => Nat.le_refl _
  | x :: L => by simp only [List.map_cons, List.sum_cons]; have := sum_le_sum_map h L; have := h x; omega

theorem sum_le_sum_map_mem {α : Type} {f g : α → Nat} :
    ∀ L : List α, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl _
  | x :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_le_sum_map_mem L (fun y hy => h y (by simp [hy]))
    have := h x (by simp); omega

theorem sum_map_two {α : Type} (f : α → Nat) : ∀ L : List α, (L.map fun x => 2 * f x).sum = 2 * (L.map f).sum
  | [] => rfl
  | x :: L => by simp only [List.map_cons, List.sum_cons, sum_map_two f L]; omega

theorem PModel.ray_off (pm : PModel o) {i off : Nat} (h : (pm.m.fams.getD i dfltFam).kind = .ray)
    (ho : (pm.m.fams.getD i dfltFam).off = off) : off ≤ 4 := by
  by_cases hi : i = pm.pk
  · subst hi; rw [pm.hpk] at ho; simp at ho; omega
  · rcases pm.kinds i hi with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨k, h1⟩ | ⟨h1, _⟩
    · omega
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1

theorem PModel.tri_off (pm : PModel o) {i off : Nat} (h : (pm.m.fams.getD i dfltFam).kind = .tri)
    (ho : (pm.m.fams.getD i dfltFam).off = off) : off ≤ 1 := by
  by_cases hi : i = pm.pk
  · subst hi; rw [pm.hpk] at h; simp at h
  · rcases pm.kinds i hi with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨k, h1⟩ | ⟨h1, _⟩
    · rw [h] at h1; simp at h1
    · omega
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1

theorem PModel.quad_off (pm : PModel o) {i off : Nat} (h : (pm.m.fams.getD i dfltFam).kind = .quad)
    (ho : (pm.m.fams.getD i dfltFam).off = off) : off ≤ 1 := by
  by_cases hi : i = pm.pk
  · subst hi; rw [pm.hpk] at h; simp at h
  · rcases pm.kinds i hi with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨k, h1⟩ | ⟨_, h2⟩
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
    · omega

namespace Phase

/-- Gain of a chain of rows (offsets `A, A-1, …`): at least the sum of the single gains. -/
theorem chain_gain_ge : ∀ (n A N : Nat), A ≤ N → n ≤ A + 1 →
    tsum (N - A + n - 1) n ≤ gain (chain A 1 n) N
  | 0, _, _, _, _ => by simp [tsum, gain, chain, run]
  | n + 1, A, N, hA, hn => by
    simp only [chain]
    unfold gain
    simp only [run, g]
    have ih := chain_gain_ge n (A - 1) (N + (N - A)) (by omega) (by omega)
    unfold gain at ih
    have hmono := tsum_mono (show N - A + n ≤ N + (N - A) - (A - 1) + n - 1 by omega) n
    have hle := le_run (chain (A - 1) 1 n) (N + (N - A))
    rw [show N - A + (n + 1) - 1 = N - A + n by omega]
    simp only [tsum]
    omega

theorem qopen_surv {i off C Cr R v N : Nat} (ho : off ≤ 1) (hC : C + off ≤ N) (hR : R + off + Cr ≤ N)
    (hv : v ≤ N) : tsum (v - 2) C + tsum (v - 2 - Cr) R ≤ gain (qPhases (i, off, C, Cr, R)) N := by
  show _ ≤ gain (chain (R + off + Cr) 1 R ++ chain (C + off) 1 C) N
  have h1 := chain_gain_ge R (R + off + Cr) N hR (by omega)
  have h2 := chain_gain_ge C (C + off) N hC (by omega)
  have h3 := run_append_gain (chain (R + off + Cr) 1 R) (chain (C + off) 1 C) N
  have h4 := tsum_mono (show v - 2 ≤ N - (C + off) + C - 1 by omega) C
  have h5 := tsum_mono (show v - 2 - Cr ≤ N - (R + off + Cr) + R - 1 by omega) R
  omega

theorem qgrow_surv {off N v : Nat} (ho : off ≤ 1) (hN : 7 ≤ N) (hv : v ≤ N) :
    tsum (v - 2) (v - 2) ≤ 2 * gain (quadPhases off N) N := by
  unfold quadPhases
  have h1 := chain_gain_ge (N - off - 2) (off + (N - off - 2)) N (by omega) (by omega)
  rw [show N - (off + (N - off - 2)) + (N - off - 2) - 1 = N - off - 1 by omega] at h1
  have h3 := run_append_gain (chain (off + (N - off - 2)) 1 (N - off - 2)) [off + 1] N
  have h4 : tsum (v - 2) (v - 2) ≤ tsum (N - off - 1) (N - off - 1) :=
    Nat.le_trans (tsum_mono (by omega) _) (Phase.tsum_mono_n _ (by omega))
  have h5 : tsum (N - off - 1) (N - off - 1) ≤ 2 * tsum (N - off - 1) (N - off - 2) := by
    obtain ⟨n, hn⟩ : ∃ n, N - off - 2 = n + 1 := ⟨N - off - 3, by omega⟩
    rw [show N - off - 1 = n + 2 by omega, hn]
    simp only [tsum]; omega
  omega

end Phase

/-- The potential with paths last pays for a path move. -/
theorem path_pays (pm : PModel o) (s : St) (M v : Nat) (hok : s.Ok pm.m (M + s.extra.length))
    (hM : 7 ≤ M) (hv : v ≤ M) :
    s.extra.length + (v - 1) + (pathSurv s v).length + 1 ≤ 2 * bestVal s.base s.gs (M + s.extra.length) - M := by
  have hN7 : 7 ≤ M + s.extra.length := by omega
  have hvN : v ≤ M + s.extra.length := by omega
  have hbv := bestVal_ge_gain (M + s.extra.length) s.gs s.base (St.gs_grows s)
  generalize hN : M + s.extra.length = N at hok hN7 hvN hbv
  have hbase : (s.rays.map fun x => gain [x.2] N).sum +
      (s.strips.map fun x => gain (chain (x.2.1 + 2 * x.2.2 - 1) 2 x.2.2) N).sum +
      (s.qopen.map fun q => gain (qPhases q) N).sum ≤ gain s.base N := by
    unfold St.base
    have h1 := gain_flatMap (fun x : Nat × Nat => [x.2]) N s.rays
    have h2 := gain_flatMap (fun x : Nat × Nat × Nat => chain (x.2.1 + 2 * x.2.2 - 1) 2 x.2.2) N s.strips
    have h2q := gain_flatMap qPhases N s.qopen
    have h3 := run_append_gain (s.rays.map (·.2)) (s.strips.flatMap fun x => chain (x.2.1 + 2 * x.2.2 - 1) 2 x.2.2) N
    have h4 := run_append_gain (s.rays.map (·.2) ++ s.strips.flatMap fun x => chain (x.2.1 + 2 * x.2.2 - 1) 2 x.2.2)
      (s.qopen.flatMap qPhases) N
    have e : s.rays.flatMap (fun x : Nat × Nat => [x.2]) = s.rays.map (·.2) := by
      induction s.rays with
      | nil => rfl
      | cons x l ih => simp [List.flatMap_cons, ih]
    rw [e] at h1
    omega
  have hgs : (s.grow.map fun x => gain (triRows x.2 N) N).sum +
      (s.qgrow.map fun x => gain (quadPhases x.2 N) N).sum = (s.gs.map fun g => gain (g N) N).sum := by
    unfold St.gs; simp [List.map_map, Function.comp_def]
  have hr := sum_le_sum_map_mem (f := fun x : Nat × Nat => (cutRay x.1 (v - 1)).length)
    (g := fun x => 2 * gain [x.2] N) s.rays fun x hx => by
      obtain ⟨hk, ho⟩ := hok.1.1 x.1 x.2 hx
      rw [length_cutRay]
      have := ray_surv (pm.ray_off hk ho) hN7 hvN
      omega
  have hs := sum_le_sum_map_mem (f := fun x : Nat × Nat × Nat => (cutRows x.1 (v - 1) 1 x.2.2).length)
    (g := fun x => 2 * gain (chain (x.2.1 + 2 * x.2.2 - 1) 2 x.2.2) N) s.strips fun x hx => by
      obtain ⟨⟨hk, ho⟩, htop⟩ := hok.1.2.1 x.1 x.2.1 x.2.2 hx
      rw [length_cutRows, show v - 1 - 1 = v - 2 by omega]
      exact strip_surv (pm.tri_off hk ho) htop hvN
  have hg := sum_le_sum_map_mem (f := fun x : Nat × Nat => (cutRows x.1 (v - 1) 1 (v - 2)).length)
    (g := fun x => 2 * gain (triRows x.2 N) N) s.grow fun x hx => by
      obtain ⟨hk, ho⟩ := hok.1.2.2 x.1 x.2 hx
      rw [length_cutRows, show v - 1 - 1 = v - 2 by omega]
      exact full_surv (pm.tri_off hk ho) hN7 hvN
  have hq1 := sum_le_sum_map_mem (f := fun x : Nat × Nat => (cutQ x.1 v).length)
    (g := fun x => 2 * gain (quadPhases x.2 N) N) s.qgrow fun x hx => by
      obtain ⟨hk, ho⟩ := hok.2.1 x.1 x.2 hx
      rw [length_cutQ]
      exact qgrow_surv (pm.quad_off hk ho) hN7 hvN
  have hq2 := sum_le_sum_map_mem
    (f := fun q : Nat × Nat × Nat × Nat × Nat => (cutColsQ q.1 v q.2.2.1 ++ cutRowsQ q.1 v q.2.2.2.1 q.2.2.2.2).length)
    (g := fun q => gain (qPhases q) N) s.qopen fun q hq => by
      obtain ⟨⟨hk, ho⟩, -, hR, hC⟩ := hok.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 hq
      rw [List.length_append, length_cutColsQ, length_cutRowsQ]
      exact qopen_surv (pm.quad_off hk ho) hC hR hvN
  rw [sum_map_two] at hr hs hg hq1
  have hlen : (pathSurv s v).length = (s.rays.map fun x => (cutRay x.1 (v - 1)).length).sum +
      (s.strips.map fun x => (cutRows x.1 (v - 1) 1 x.2.2).length).sum +
      (s.grow.map fun x => (cutRows x.1 (v - 1) 1 (v - 2)).length).sum +
      (s.qgrow.map fun x => (cutQ x.1 v).length).sum +
      (s.qopen.map fun q => (cutColsQ q.1 v q.2.2.1 ++ cutRowsQ q.1 v q.2.2.2.1 q.2.2.2.2).length).sum := by
    unfold pathSurv
    simp only [List.length_append, length_flatMap_sum]
  rw [hlen]
  omega

theorem phi_tokens (e : List Pt) (M : Nat) : (St.mk [] [] [] e [] []).phi M = e.length := by
  simp [St.phi, St.base, St.gs, bestVal, sortRun, Phase.sort, Phase.run]

theorem step2 (pm : PModel o) (A : Tree → Prop) (s : St) (flag : Bool) (M : Nat) (hM : 7 ≤ M)
    (hok : s.Ok pm.m (M + s.extra.length)) (hrel : Rel2 pm A s flag) (t : Tree) (ht : A t)
    (hsz : t.size ≤ M) :
    ∃ s' flag', s'.Ok pm.m (M + 1 + s'.extra.length) ∧ Rel2 pm (fun t' => A t' ∧ ¬ Emb t t') s' flag' ∧
      phi2 s' flag' (M + 1) + 1 ≤ phi2 s flag M := by
  obtain ⟨hal, hlive⟩ := hrel
  by_cases hp : flag = true ∧ (pm.m.pt t).1 = pm.pk
  · -- a path move: everything else becomes finite
    obtain ⟨hf, hi⟩ := hp
    subst hf
    have hto := hal t ht
    have hin := pm.m.in_fam t hto
    rw [hi, pm.hpk] at hin
    obtain ⟨hv1, -, hvs⟩ := hin
    generalize hv : (pm.m.pt t).2.1 = v at hv1 hvs
    have hvM : v ≤ M := by omega
    have htle := pm.path_le t hto hi
    rw [hv] at htle
    refine ⟨St.mk [] [] [] (s.extra ++ cutRay pm.pk v ++ pathSurv s v) [] [], false, ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩,
      ⟨fun t' h => hal t' h.1, fun t' ⟨h, hne⟩ => Or.inr (Or.inl (Or.inl ?_))⟩, ?_⟩
    · have ho' := hal t' h
      have hin' := pm.m.in_fam t' ho'
      by_cases hpk' : (pm.m.pt t').1 = pm.pk
      · -- a shorter path
        rw [hpk', pm.hpk] at hin'
        obtain ⟨h1, h2, -⟩ := hin'
        have hlt : (pm.m.pt t').2.1 < v := Classical.byContradiction fun hc =>
          hne (Emb.trans htle (Emb.trans (emb_pth (by omega)) (pm.path_ge t' ho' hpk')))
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rcases e : pm.m.pt t' with ⟨i', a', b'⟩
        rw [e] at hpk' h1 h2 hlt
        simp only at hpk' h1 h2 hlt
        exact mem_cutRay.mpr ⟨hpk', h1, hlt, h2⟩
      · have hk := pm.kill t' ho' hpk'
        have hK : killLen (pm.m.fams.getD (pm.m.pt t').1 dfltFam).kind (pm.m.pt t') + 2 ≤ v :=
          Classical.byContradiction fun hc =>
            hne (Emb.trans htle (Emb.trans (emb_pth (by omega)) hk))
        rcases hlive t' h with ⟨-, hc⟩ | hl
        · exact absurd hc hpk'
        rcases hl with (hx | ⟨off, hr⟩ | ⟨off, r, hs, hbr⟩ | ⟨off, hg⟩) | (⟨off, hq⟩ | ⟨off, C, Cr, R, hq, hlv⟩)
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · obtain ⟨hkind, -⟩ := hok.1.1 _ _ hr
          simp only [InFam, hkind] at hin'
          rw [hkind] at hK; simp only [killLen] at hK
          refine List.mem_append_right _ ?_
          unfold pathSurv
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hr, ?_⟩))))
          rcases e : pm.m.pt t' with ⟨i', a', b'⟩
          rw [e] at hin' hK
          simp only at hin' hK ⊢
          exact mem_cutRay.mpr ⟨rfl, hin'.1, by omega, hin'.2.1⟩
        · obtain ⟨⟨hkind, -⟩, -⟩ := hok.1.2.1 _ _ _ hs
          simp only [InFam, hkind] at hin'
          rw [hkind] at hK; simp only [killLen] at hK
          refine List.mem_append_right _ ?_
          unfold pathSurv
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hs, ?_⟩))))
          rcases e : pm.m.pt t' with ⟨i', a', b'⟩
          rw [e] at hin' hK hbr
          simp only at hin' hK hbr ⊢
          exact mem_cutRows.mpr ⟨rfl, hin'.1, by omega, hin'.2.1, by omega⟩
        · obtain ⟨hkind, -⟩ := hok.1.2.2 _ _ hg
          simp only [InFam, hkind] at hin'
          rw [hkind] at hK; simp only [killLen] at hK
          refine List.mem_append_right _ ?_
          unfold pathSurv
          refine List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hg, ?_⟩)))
          rcases e : pm.m.pt t' with ⟨i', a', b'⟩
          rw [e] at hin' hK
          simp only at hin' hK ⊢
          exact mem_cutRows.mpr ⟨rfl, hin'.1, by omega, hin'.2.1, by omega⟩
        · obtain ⟨hkind, -⟩ := hok.2.1 _ _ hq
          simp only [InFam, hkind] at hin'
          rw [hkind] at hK; simp only [killLen] at hK
          refine List.mem_append_right _ ?_
          unfold pathSurv
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hq, ?_⟩))
          rcases e : pm.m.pt t' with ⟨i', a', b'⟩
          rw [e] at hin' hK
          simp only at hin' hK ⊢
          exact mem_cutQ.mpr ⟨rfl, hin'.1, hin'.2.1, by omega⟩
        · obtain ⟨⟨hkind, -⟩, -⟩ := hok.2.2 _ _ _ _ _ hq
          simp only [InFam, hkind] at hin'
          rw [hkind] at hK; simp only [killLen] at hK
          refine List.mem_append_right _ ?_
          unfold pathSurv
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hq, ?_⟩)
          rcases e : pm.m.pt t' with ⟨i', a', b'⟩
          rw [e] at hin' hK hlv
          simp only at hin' hK hlv ⊢
          rcases hlv with hc | ⟨hc1, hc2⟩
          · exact List.mem_append_left _ (mem_cutColsQ.mpr ⟨rfl, hin'.1, hc, hin'.2.1, by omega⟩)
          · exact List.mem_append_right _ (mem_cutRowsQ.mpr ⟨rfl, hc1, hin'.2.1, hc2, by omega⟩)
    · have hpay := path_pays pm s M v hok hM hvM
      have e2 : phi2 (St.mk [] [] [] (s.extra ++ cutRay pm.pk v ++ pathSurv s v) [] []) false (M + 1) =
          s.extra.length + (v - 1) + (pathSurv s v).length := by
        simp only [phi2, Bool.false_eq_true, ite_false, phi_tokens, List.length_append, length_cutRay]
      have e1 : phi2 s true M = 2 * bestVal s.base s.gs (M + s.extra.length) - M := by simp [phi2]
      rw [e2, e1]
      exact hpay
  · by_cases hf : flag = true
    · subst hf
      have hnp : (pm.m.pt t).1 ≠ pm.pk := fun e => hp ⟨rfl, e⟩
      obtain ⟨s', hok', hrel', hphi⟩ := step pm.m (fun t' => A t' ∧ (pm.m.pt t').1 ≠ pm.pk) s M hok
        ⟨fun t' h => hal t' h.1, fun t' h => (hlive t' h.1).resolve_left fun e => h.2 e.2⟩ t ⟨ht, hnp⟩ hsz
      refine ⟨s', true, hok', ⟨fun t' h => hal t' h.1, fun t' ⟨h, hne⟩ => ?_⟩, ?_⟩
      · by_cases hpk' : (pm.m.pt t').1 = pm.pk
        · exact Or.inl ⟨rfl, hpk'⟩
        · exact Or.inr (hrel'.2 t' ⟨⟨h, hpk'⟩, hne⟩)
      · have hle := phi_le_of_drop hphi
        have := le_bestVal s'.base s'.gs (M + 1 + s'.extra.length)
        simp only [phi2, ite_true]
        omega
    · have hf' : flag = false := by simpa using hf
      subst hf'
      obtain ⟨s', hok', hrel', hphi⟩ := step pm.m A s M hok
        ⟨hal, fun t' h => (hlive t' h).resolve_left fun e => by simp at e⟩ t ht hsz
      exact ⟨s', false, hok', ⟨hrel'.1, fun t' h => Or.inr (hrel'.2 t' h)⟩, by simpa [phi2] using hphi⟩

/-- Initial state: the model's families without the paths ray. -/
def initSt2 (fams : List FSpec) (pk : Nat) : St :=
  { initSt fams with rays := (initSt fams).rays.filter fun x => x.1 != pk }

theorem pmodel_bound (pm : PModel o) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ phi2 (initSt2 pm.m.fams pm.pk) true 7 := by
  suffices key : ∀ n k (s : St) (flag : Bool), seq.length - k = n → 3 ≤ k →
      s.Ok pm.m (k + 4 + s.extra.length) → Rel2 pm (AliveAt o seq k) s flag →
      seq.length - k ≤ phi2 s flag (k + 4) by
    refine key _ 3 _ true rfl (Nat.le_refl _) ?_ ⟨fun t ht => ht.1, fun t ht => ?_⟩
    · have h0 := initSt_ok pm.m (3 + 4 + (initSt pm.m.fams).extra.length)
      refine ⟨⟨fun i off hm => h0.1.1 i off (List.mem_filter.mp hm).1, h0.1.2.1, h0.1.2.2⟩, h0.2⟩
    · by_cases hpk : (pm.m.pt t).1 = pm.pk
      · exact Or.inl ⟨rfl, hpk⟩
      · right
        rcases initSt_live pm.m t ht.1 with (hx | ⟨off, hr⟩ | hs | hg) | hq
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr (Or.inl ⟨off, List.mem_filter.mpr ⟨hr, by simpa using hpk⟩⟩))
        · exact Or.inl (Or.inr (Or.inr (Or.inl hs)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr hg)))
        · exact Or.inr hq
  intro n
  induction n with
  | zero => intro k s flag hn _ _ _; omega
  | succ n ih =>
    intro k s flag hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', flag', hok', hrel', hphi⟩ :=
      step2 pm (AliveAt o seq k) s flag (k + 4) (by omega) hok hrel seq[k] hA hsz
    have hrel'' : Rel2 pm (AliveAt o seq (k + 1)) s' flag' :=
      ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' flag' (by omega) (by omega) hok' hrel''
    omega

