import TreeCert.FamGame
import TreeCert.Decide
import TreeCert.Tree3

/-!
# From real trees to the family game

A `Model o` for an opening `o` puts every tree still allowed after `o` at a point `(i, a, b)` of
family `i`: a ray (points `a ≥ 1`, `b = 0`, size `off + a`), a triangle (points `a ≥ b ≥ 1`, size
`off + a + b`) or a finite token family (points `a < k`, `b = 0`). Points ordered coordinatewise
(tokens: equal) give embeddings. The relaxed state lists the live rays, triangle strips, full
triangles and token points; its potential is `bestVal`. `model_bound`: every continuation of `o`
has at most `Φ(initial)` trees after the opening.
-/

open Phase

inductive FKind where
  | ray
  | tri
  | tok (k : Nat)
  | quad

structure FSpec where
  kind : FKind
  off : Nat

abbrev Pt := Nat × Nat × Nat

def Alive (o : List Tree) (t : Tree) : Prop := ∀ s ∈ o, ¬ Emb s t

/-- Point `p` lies in family `f` and has the size `sz`. -/
def InFam (f : FSpec) (p : Pt) (sz : Nat) : Prop :=
  match f.kind with
  | .ray => 1 ≤ p.2.1 ∧ p.2.2 = 0 ∧ sz = f.off + p.2.1
  | .tri => 1 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ sz = f.off + p.2.1 + p.2.2
  | .tok k => p.2.1 < k ∧ p.2.2 = 0
  | .quad => 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ sz = f.off + p.2.1 + p.2.2

/-- The model order inside a family. -/
def PtLe (f : FSpec) (p q : Pt) : Prop :=
  match f.kind with
  | .tok _ => p.2.1 = q.2.1 ∧ p.2.2 = q.2.2
  | _ => p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2

def dfltFam : FSpec := ⟨.tok 0, 0⟩

structure Model (o : List Tree) where
  fams : List FSpec
  pt : Tree → Pt
  in_fam : ∀ t, Alive o t → InFam (fams.getD (pt t).1 dfltFam) (pt t) t.size
  ord : ∀ t t', Alive o t → Alive o t' → (pt t).1 = (pt t').1 →
    PtLe (fams.getD (pt t).1 dfltFam) (pt t) (pt t') → Emb t t'

/-- Relaxed state: live rays `(i, off)`, triangle strips `(i, off, r)`, full triangles `(i, off)`,
token points. -/
structure St where
  rays : List (Nat × Nat)
  strips : List (Nat × Nat × Nat)
  grow : List (Nat × Nat)
  extra : List Pt
  /-- unopened quadrants `(i, off)` -/
  qgrow : List (Nat × Nat) := []
  /-- opened quadrants `(i, off, C, Cr, R)`: columns `1..C`, rows `1..R` over `a > Cr` -/
  qopen : List (Nat × Nat × Nat × Nat × Nat) := []

/-- Phases of an unopened quadrant entered at `Z`: the rows of the best opening, plus the open step. -/
def quadPhases (off Z : Nat) : List Nat := chain (off + (Z - off - 2)) 1 (Z - off - 2) ++ [off + 1]

def qPhases (q : Nat × Nat × Nat × Nat × Nat) : List Nat :=
  chain (q.2.2.2.2 + q.2.1 + q.2.2.2.1) 1 q.2.2.2.2 ++ chain (q.2.2.1 + q.2.1) 1 q.2.2.1

def St.base (s : St) : List Nat :=
  s.rays.map (·.2) ++ s.strips.flatMap (fun x => chain (x.2.1 + 2 * x.2.2 - 1) 2 x.2.2) ++
    s.qopen.flatMap qPhases

def St.gs (s : St) : List (Nat → List Nat) :=
  s.grow.map (fun x => triRows x.2) ++ s.qgrow.map fun x => quadPhases x.2

/-- Potential at next size limit `M`. -/
def St.phi (s : St) (M : Nat) : Nat := bestVal s.base s.gs (M + s.extra.length) - M

/-- Point `p` is live in the state. -/
def St.LiveA (s : St) (p : Pt) : Prop :=
  p ∈ s.extra ∨ (∃ off, (p.1, off) ∈ s.rays) ∨ (∃ off r, (p.1, off, r) ∈ s.strips ∧ p.2.2 ≤ r) ∨
    (∃ off, (p.1, off) ∈ s.grow)

/-- Point `p` is live in a quadrant of the state. -/
def St.LiveQ (s : St) (p : Pt) : Prop :=
  (∃ off, (p.1, off) ∈ s.qgrow) ∨
    (∃ off C Cr R, (p.1, off, C, Cr, R) ∈ s.qopen ∧ (p.2.1 ≤ C ∨ (Cr < p.2.1 ∧ p.2.2 ≤ R)))

def St.Live (s : St) (p : Pt) : Prop := s.LiveA p ∨ s.LiveQ p

/-- The state's families agree with the model, and every strip is playable at limit `N`. -/
def St.OkA {o : List Tree} (m : Model o) (s : St) (N : Nat) : Prop :=
  (∀ i off, (i, off) ∈ s.rays → (m.fams.getD i dfltFam).kind = .ray ∧ (m.fams.getD i dfltFam).off = off) ∧
  (∀ i off r, (i, off, r) ∈ s.strips →
    ((m.fams.getD i dfltFam).kind = .tri ∧ (m.fams.getD i dfltFam).off = off) ∧ off + 2 * r - 1 ≤ N) ∧
  (∀ i off, (i, off) ∈ s.grow → (m.fams.getD i dfltFam).kind = .tri ∧ (m.fams.getD i dfltFam).off = off)

/-- Quadrants agree with the model; opened ones have `C ≤ Cr` and playable rows and columns. -/
def St.OkQ {o : List Tree} (m : Model o) (s : St) (N : Nat) : Prop :=
  (∀ i off, (i, off) ∈ s.qgrow →
    (m.fams.getD i dfltFam).kind = .quad ∧ (m.fams.getD i dfltFam).off = off) ∧
  (∀ i off C Cr R, (i, off, C, Cr, R) ∈ s.qopen →
    ((m.fams.getD i dfltFam).kind = .quad ∧ (m.fams.getD i dfltFam).off = off) ∧
      C ≤ Cr ∧ R + off + Cr ≤ N ∧ C + off ≤ N)

def St.Ok {o : List Tree} (m : Model o) (s : St) (N : Nat) : Prop := s.OkA m N ∧ s.OkQ m N

theorem St.OkQ.mono {o : List Tree} {m : Model o} {s : St} {N N' : Nat} (h : s.OkQ m N) (hN : N ≤ N') :
    s.OkQ m N' :=
  ⟨h.1, fun i off C Cr R hq => by
    obtain ⟨hk, h1, h2, h3⟩ := h.2 i off C Cr R hq
    exact ⟨hk, h1, by omega, by omega⟩⟩

/-! ## Cut-off points -/

/-- Points `(i, a', b')` of a triangle with `b ≤ b' < b + n`, `b' ≤ a' < a`. -/
def cutRows (i a b n : Nat) : List Pt :=
  (List.range n).flatMap fun k => (List.range (a - (b + k))).map fun j => (i, b + k + j, b + k)

theorem length_cutRows (i a b : Nat) : ∀ n, (cutRows i a b n).length = tsum (a - b) n
  | 0 => by simp [cutRows, tsum]
  | n + 1 => by
    have ih := length_cutRows i a b n
    unfold cutRows at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [tsum]
    omega

theorem mem_cutRows {i a b n i' a' b' : Nat} :
    (i', a', b') ∈ cutRows i a b n ↔ i' = i ∧ b ≤ b' ∧ b' < b + n ∧ b' ≤ a' ∧ a' < a := by
  unfold cutRows
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, j, hj, rfl, rfl, rfl⟩
    omega
  · rintro ⟨rfl, h1, h2, h3, h4⟩
    exact ⟨b' - b, by omega, a' - b', by omega, rfl, by omega, by omega⟩

/-- Points `(i, a', 0)` of a ray with `1 ≤ a' < a`. -/
def cutRay (i a : Nat) : List Pt := (List.range (a - 1)).map fun j => (i, j + 1, 0)

theorem length_cutRay (i a : Nat) : (cutRay i a).length = a - 1 := by simp [cutRay]

theorem mem_cutRay {i a i' a' b' : Nat} :
    (i', a', b') ∈ cutRay i a ↔ i' = i ∧ 1 ≤ a' ∧ a' < a ∧ b' = 0 := by
  unfold cutRay
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2, rfl⟩; exact ⟨a' - 1, by omega, rfl, by omega, rfl⟩

/-! ## The potential drops by at least one with every move -/

theorem phi_drop {s s' : St} {M : Nat} {E acc : List Nat} {gs' : List (Nat → List Nat)}
    (hgs : ∀ ph ∈ gs', Grows ph)
    (hle : bestVal acc gs' (M + s.extra.length) ≤ bestVal s.base s.gs (M + s.extra.length))
    (hp : acc.Perm (E ++ s'.base)) (hgs' : s'.gs = gs')
    (hE : M + 1 + s'.extra.length ≤ run E (M + s.extra.length)) :
    s'.phi (M + 1) + 1 ≤ s.phi M := by
  unfold St.phi
  have h1 := bestVal_ge _ _ gs' hgs acc s'.base E hp hE
  have h2 := le_bestVal s'.base s'.gs (M + 1 + s'.extra.length)
  rw [hgs'] at h2 ⊢
  omega

theorem triRows_grows_all (l : List (Nat × Nat)) : ∀ ph ∈ l.map (fun x => triRows x.2), Grows ph := by
  intro ph h
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
  exact triRows_grows x.2

theorem quadPhases_grows (off : Nat) : Grows (quadPhases off) := by
  intro Z Z' h
  refine ⟨chain (off + (Z - off - 2)) 1 ((Z - off - 2) - (Z' - off - 2)), ?_⟩
  unfold quadPhases
  have := chain_append 1 ((Z - off - 2) - (Z' - off - 2)) (Z' - off - 2) (off + (Z - off - 2))
  have e1 : Z - off - 2 - (Z' - off - 2) + (Z' - off - 2) = Z - off - 2 := by omega
  have e2 : off + (Z - off - 2) - (Z - off - 2 - (Z' - off - 2)) * 1 = off + (Z' - off - 2) := by omega
  rw [e1, e2] at this
  rw [this, List.append_assoc]

theorem St.gs_grows (s : St) : ∀ ph ∈ s.gs, Grows ph := by
  intro ph h
  simp only [St.gs, List.mem_append, List.mem_map] at h
  rcases h with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
  · exact triRows_grows x.2
  · exact quadPhases_grows x.2

theorem chain_split (off r b : Nat) (hb : 1 ≤ b) (hbr : b ≤ r) :
    chain (off + 2 * r - 1) 2 r =
      chain (off + 2 * r - 1) 2 (r - b + 1) ++ chain (off + 2 * (b - 1) - 1) 2 (b - 1) := by
  have := chain_append 2 (r - b + 1) (b - 1) (off + 2 * r - 1)
  have e : r - b + 1 + (b - 1) = r := by omega
  rw [e] at this
  rw [this]
  rcases Nat.lt_or_ge b 2 with h | h
  · have : b - 1 = 0 := by omega
    simp [this, chain]
  · congr 2
    rw [Nat.mul_comm (r - b + 1) 2]
    omega

theorem perm_count {l₁ l₂ : List Nat} (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ :=
  List.perm_iff_count.mpr h

/-- Free-tree move. -/
theorem phi_tok (s : St) (M : Nat) (p : Pt) (hp : p ∈ s.extra) :
    ({ s with extra := s.extra.erase p } : St).phi (M + 1) + 1 ≤ s.phi M := by
  unfold St.phi
  have hb : ({ s with extra := s.extra.erase p } : St).base = s.base := rfl
  have hg : ({ s with extra := s.extra.erase p } : St).gs = s.gs := rfl
  rw [hb, hg]
  simp only
  rw [List.length_erase_of_mem hp]
  have hpos : 0 < s.extra.length := List.length_pos_of_mem hp
  have h := le_bestVal s.base s.gs (M + s.extra.length)
  have e : M + 1 + (s.extra.length - 1) = M + s.extra.length := by omega
  rw [e]
  omega

/-- Ray move at `a`. -/
theorem phi_ray (s : St) (M i off a : Nat) (hr : (i, off) ∈ s.rays) (ha : 1 ≤ a)
    (hsz : off + a ≤ M) :
    ({ s with rays := s.rays.erase (i, off), extra := s.extra ++ cutRay i a } : St).phi (M + 1) + 1
      ≤ s.phi M := by
  refine phi_drop (E := [off]) (acc := s.base) (gs' := s.gs) s.gs_grows (Nat.le_refl _) ?_ rfl ?_
  · unfold St.base
    have hc := List.perm_iff_count.mp ((List.perm_cons_erase hr).map (·.2))
    refine perm_count fun x => ?_
    have := hc x
    simp only [List.map_cons, List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega
  · simp only [List.length_append, length_cutRay]
    have := Phase.ray_move off a (M + s.extra.length) ha (by omega)
    omega

/-- Move `(a, b)` in the triangle strip `(i, off, r)`. -/
theorem phi_strip (s : St) (M i off r a b : Nat) (hst : (i, off, r) ∈ s.strips) (hb : 1 ≤ b)
    (hbr : b ≤ r) (hba : b ≤ a) (hsz : off + a + b ≤ M) (htop : off + 2 * r - 1 ≤ M + s.extra.length) :
    ({ s with strips := s.strips.erase (i, off, r) ++ [(i, off, b - 1)],
              extra := s.extra ++ cutRows i a b (r - b + 1) } : St).phi (M + 1) + 1 ≤ s.phi M := by
  refine phi_drop (E := chain (off + 2 * r - 1) 2 (r - b + 1)) (acc := s.base) (gs' := s.gs)
    s.gs_grows (Nat.le_refl _) ?_ rfl ?_
  · unfold St.base
    have hperm := (List.perm_cons_erase hst).flatMap_right fun x => chain (x.2.1 + 2 * x.2.2 - 1) 2 x.2.2
    simp only [List.flatMap_cons] at hperm
    rw [chain_split off r b hb hbr] at hperm
    have hc := List.perm_iff_count.mp hperm
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine perm_count fun x => ?_
    have := hc x
    simp only [List.count_append] at this ⊢
    omega
  · simp only [List.length_append, length_cutRows]
    have := Phase.tri_strip_move off r a b (M + s.extra.length) hb hbr hba (by omega) htop
    omega

theorem map_eraseIdx' {α β : Type} (f : α → β) : ∀ (l : List α) (k : Nat),
    (l.eraseIdx k).map f = (l.map f).eraseIdx k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: l, k + 1 => by simp [map_eraseIdx' f l k]

/-- First move `(a, b)` into the full triangle `(i, off)`. -/
theorem phi_grow (s : St) (M i off a b : Nat) (hg : (i, off) ∈ s.grow) (hb : 1 ≤ b) (hba : b ≤ a)
    (hsz : off + a + b ≤ M) :
    ({ s with grow := s.grow.erase (i, off), strips := s.strips ++ [(i, off, b - 1)],
              extra := s.extra ++ cutRows i a b (a - b) } : St).phi (M + 1) + 1 ≤ s.phi M := by
  have hk0 : s.grow.idxOf (i, off) < s.grow.length := List.idxOf_lt_length_of_mem hg
  have hgk0 : s.grow[s.grow.idxOf (i, off)] = (i, off) := List.getElem_idxOf hk0
  obtain ⟨k, hkdef⟩ : ∃ k, s.grow.idxOf (i, off) = k := ⟨_, rfl⟩
  have hk : k < s.grow.length := hkdef ▸ hk0
  have hgk : s.grow[k] = (i, off) := by subst hkdef; exact hgk0
  have hkm : k < (s.grow.map fun x => triRows x.2).length := by simp [hk]
  have hlen : k < s.gs.length := by simp only [St.gs, List.length_append]; omega
  have hchoose := bestVal_choose s.base s.gs (M + s.extra.length) k hlen
  have hgsk : s.gs[k] = triRows off := by
    simp only [St.gs]
    rw [List.getElem_append_left hkm]
    simp [hgk]
  rw [hgsk] at hchoose
  have hNZ : M + s.extra.length ≤ sortRun s.base (M + s.extra.length) := le_run _ _
  generalize hZ : sortRun s.base (M + s.extra.length) = Z at hchoose hNZ
  have hH : b ≤ (Z - off) / 2 := by omega
  have hsplit : triRows off Z = chain (off + 2 * ((Z - off) / 2) - 1) 2 ((Z - off) / 2 - b + 1) ++
      chain (off + 2 * (b - 1) - 1) 2 (b - 1) := chain_split off _ b hb hH
  have hsN := chain_split off ((M + s.extra.length - off) / 2) b hb (by omega)
  obtain ⟨D, hD⟩ := triRows_grows off Z (M + s.extra.length) hNZ
  have hD' : chain (off + 2 * ((Z - off) / 2) - 1) 2 ((Z - off) / 2 - b + 1) =
      D ++ chain (off + 2 * ((M + s.extra.length - off) / 2) - 1) 2
        ((M + s.extra.length - off) / 2 - b + 1) := by
    unfold triRows at hD hsplit
    rw [hsplit, hsN, ← List.append_assoc] at hD
    exact List.append_cancel_right hD
  refine phi_drop (E := chain (off + 2 * ((Z - off) / 2) - 1) 2 ((Z - off) / 2 - b + 1))
    (acc := s.base ++ triRows off Z) (gs' := s.gs.eraseIdx k)
    (fun ph h => s.gs_grows ph (List.mem_of_mem_eraseIdx h)) hchoose ?_ ?_ ?_
  · rw [hsplit]
    unfold St.base
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine perm_count fun x => ?_
    simp only [List.count_append]
    omega
  · simp only [St.gs]
    rw [List.eraseIdx_append_of_lt_length hkm, List.erase_eq_eraseIdx_of_idxOf hkdef, map_eraseIdx']
  · simp only [List.length_append, length_cutRows]
    have h1 := Phase.tri_full_move off a b (M + s.extra.length) hb hba (by omega)
    have h2 := run_mono (chain (off + 2 * ((M + s.extra.length - off) / 2) - 1) 2
      ((M + s.extra.length - off) / 2 - b + 1)) (le_run D (M + s.extra.length))
    rw [hD', run_append]
    omega

/-! ## Quadrant moves -/

/-- Points `(i, a0 + u, b0 + v)`, `u < na`, `v < nb`. -/
def cutBox (i a0 na b0 nb : Nat) : List Pt :=
  (List.range na).flatMap fun u => (List.range nb).map fun v => (i, a0 + u, b0 + v)

theorem length_cutBox (i a0 b0 nb : Nat) : ∀ na, (cutBox i a0 na b0 nb).length = na * nb
  | 0 => by simp [cutBox]
  | na + 1 => by
    have ih := length_cutBox i a0 b0 nb na
    unfold cutBox at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

theorem mem_cutBox {i a0 na b0 nb i' a' b' : Nat} :
    (i', a', b') ∈ cutBox i a0 na b0 nb ↔ i' = i ∧ a0 ≤ a' ∧ a' < a0 + na ∧ b0 ≤ b' ∧ b' < b0 + nb := by
  unfold cutBox
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, hv, rfl, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2, h3, h4⟩; exact ⟨a' - a0, by omega, b' - b0, by omega, rfl, by omega, by omega⟩

/-- A move inside an opened quadrant `q`, replaced by `q'`, whose removed phases are `E`. -/
theorem phi_qopen (s : St) (M : Nat) (q q' : Nat × Nat × Nat × Nat × Nat) (cut E : List Nat)
    (cutPts : List Pt) (hq : q ∈ s.qopen) (hp : (qPhases q).Perm (E ++ qPhases q'))
    (hE : M + 1 + (s.extra.length + cutPts.length) ≤ run E (M + s.extra.length)) (_ : cut = []) :
    ({ s with qopen := s.qopen.erase q ++ [q'], extra := s.extra ++ cutPts } : St).phi (M + 1) + 1
      ≤ s.phi M := by
  refine phi_drop (E := E) (acc := s.base) (gs' := s.gs) s.gs_grows (Nat.le_refl _) ?_ rfl ?_
  · unfold St.base
    have hc := List.perm_iff_count.mp ((List.perm_cons_erase hq).flatMap_right qPhases)
    have hc2 := List.perm_iff_count.mp hp
    refine perm_count fun x => ?_
    have := hc x
    have := hc2 x
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.count_append] at *
    omega
  · simpa only [List.length_append] using hE

theorem chain_split1 (A k m : Nat) : chain A 1 (k + m) = chain A 1 k ++ chain (A - k) 1 m := by
  have := chain_append 1 k m A
  rwa [Nat.mul_one] at this

/-- Row move `(a, b)` (`Cr < a`, `b ≤ R`) in the opened quadrant `(i, off, C, Cr, R)`. -/
theorem phi_qrow (s : St) (M i off C Cr R a b : Nat) (hq : (i, off, C, Cr, R) ∈ s.qopen)
    (hCr : Cr < a) (hb : 1 ≤ b) (hbR : b ≤ R) (hsz : off + a + b ≤ M)
    (htop : R + off + Cr ≤ M + s.extra.length) :
    ({ s with qopen := s.qopen.erase (i, off, C, Cr, R) ++ [(i, off, C, Cr, b - 1)],
              extra := s.extra ++ cutBox i (Cr + 1) (a - Cr - 1) b (R - b + 1) } : St).phi (M + 1) + 1
      ≤ s.phi M := by
  refine phi_qopen s M _ _ [] (chain (R + off + Cr) 1 (R - b + 1)) _ hq ?_ ?_ rfl
  · unfold qPhases
    simp only
    have e : R = (R - b + 1) + (b - 1) := by omega
    have hs := chain_split1 (R + off + Cr) (R - b + 1) (b - 1)
    rw [← e] at hs
    have e2 : R + off + Cr - (R - b + 1) = b - 1 + off + Cr := by omega
    rw [e2] at hs
    rw [hs, List.append_assoc]
  · rw [length_cutBox]
    have := Phase.quad_rows_move (R + off + Cr) (R - b + 1) (M + s.extra.length) (a - Cr - 1)
      (by omega) htop (by omega) (by omega)
    rw [Nat.mul_comm] at this
    omega

/-- Column move `(a, b)` (`a ≤ C`) in the opened quadrant `(i, off, C, Cr, R)`: columns `≥ a` lose
their points of height `≥ b`, rows `≥ b` die. -/
theorem phi_qcol (s : St) (M i off C Cr R a b : Nat) (hq : (i, off, C, Cr, R) ∈ s.qopen)
    (ha : 1 ≤ a) (haC : a ≤ C) (hb : 1 ≤ b) (hsz : off + a + b ≤ M)
    (htop : C + off ≤ M + s.extra.length) :
    ({ s with qopen := s.qopen.erase (i, off, C, Cr, R) ++ [(i, off, a - 1, Cr, min R (b - 1))],
              extra := s.extra ++ cutBox i a (C - a + 1) 1 (b - 1) } : St).phi (M + 1) + 1
      ≤ s.phi M := by
  refine phi_qopen s M _ _ [] (chain (R + off + Cr) 1 (R - min R (b - 1)) ++ chain (C + off) 1 (C - a + 1))
    _ hq ?_ ?_ rfl
  · unfold qPhases
    simp only
    have hr := chain_split1 (R + off + Cr) (R - min R (b - 1)) (min R (b - 1))
    have er : R - min R (b - 1) + min R (b - 1) = R := by omega
    have er2 : R + off + Cr - (R - min R (b - 1)) = min R (b - 1) + off + Cr := by omega
    rw [er, er2] at hr
    have hc := chain_split1 (C + off) (C - a + 1) (a - 1)
    have ec : C - a + 1 + (a - 1) = C := by omega
    have ec2 : C + off - (C - a + 1) = a - 1 + off := by omega
    rw [ec, ec2] at hc
    rw [hr, hc]
    refine perm_count fun x => ?_
    simp only [List.count_append]
    omega
  · rw [length_cutBox, run_append]
    have h1 := Phase.quad_rows_move (C + off) (C - a + 1) (M + s.extra.length) (b - 1)
      (by omega) htop (by omega) (by omega)
    have h2 := run_mono (chain (C + off) 1 (C - a + 1))
      (le_run (chain (R + off + Cr) 1 (R - min R (b - 1))) (M + s.extra.length))
    omega

/-- First move `(a, b)` into the unopened quadrant `(i, off)`: columns `1..a-1`, rows `1..b-1`. -/
theorem phi_qfirst (s : St) (M i off a b : Nat) (hg : (i, off) ∈ s.qgrow) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsz : off + a + b ≤ M) :
    ({ s with qgrow := s.qgrow.erase (i, off), qopen := s.qopen ++ [(i, off, a - 1, a - 1, b - 1)] } : St).phi
      (M + 1) + 1 ≤ s.phi M := by
  have hk0 : s.qgrow.idxOf (i, off) < s.qgrow.length := List.idxOf_lt_length_of_mem hg
  have hgk0 : s.qgrow[s.qgrow.idxOf (i, off)] = (i, off) := List.getElem_idxOf hk0
  obtain ⟨k, hkdef⟩ : ∃ k, s.qgrow.idxOf (i, off) = k := ⟨_, rfl⟩
  have hk : k < s.qgrow.length := hkdef ▸ hk0
  have hgk : s.qgrow[k] = (i, off) := by subst hkdef; exact hgk0
  have hA : (s.grow.map fun x => triRows x.2).length ≤ s.grow.length + k := by simp
  have hlen : s.grow.length + k < s.gs.length := by simp only [St.gs, List.length_append, List.length_map]; omega
  have hchoose := bestVal_choose s.base s.gs (M + s.extra.length) _ hlen
  have hgsk : s.gs[s.grow.length + k] = quadPhases off := by
    simp only [St.gs]
    rw [List.getElem_append_right hA]
    simp [hgk]
  rw [hgsk] at hchoose
  have hNZ : M + s.extra.length ≤ sortRun s.base (M + s.extra.length) := le_run _ _
  generalize hZ : sortRun s.base (M + s.extra.length) = Z at hchoose hNZ
  -- the quadrant's phases at entry `Z`: extra rows `D`, the rows and columns after the move, the open step
  have hsplit : quadPhases off Z = chain (off + (Z - off - 2)) 1 (Z - off - 2 - (a + b - 2)) ++
      (chain (b - 1 + off + (a - 1)) 1 (b - 1) ++ chain (a - 1 + off) 1 (a - 1)) ++ [off + 1] := by
    unfold quadPhases
    have h1 := chain_split1 (off + (Z - off - 2)) (Z - off - 2 - (a + b - 2)) (a + b - 2)
    have e1 : Z - off - 2 - (a + b - 2) + (a + b - 2) = Z - off - 2 := by omega
    have e2 : off + (Z - off - 2) - (Z - off - 2 - (a + b - 2)) = b - 1 + off + (a - 1) := by omega
    rw [e1, e2] at h1
    have h2 := chain_split1 (b - 1 + off + (a - 1)) (b - 1) (a - 1)
    have e3 : b - 1 + (a - 1) = a + b - 2 := by omega
    have e4 : b - 1 + off + (a - 1) - (b - 1) = a - 1 + off := by omega
    rw [e3, e4] at h2
    rw [h1, h2]
  refine phi_drop (E := chain (off + (Z - off - 2)) 1 (Z - off - 2 - (a + b - 2)) ++ [off + 1])
    (acc := s.base ++ quadPhases off Z) (gs' := s.gs.eraseIdx (s.grow.length + k))
    (fun ph h => s.gs_grows ph (List.mem_of_mem_eraseIdx h)) hchoose ?_ ?_ ?_
  · rw [hsplit]
    unfold St.base
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, qPhases]
    refine perm_count fun x => ?_
    simp only [List.count_append]
    omega
  · simp only [St.gs]
    rw [List.eraseIdx_append_of_length_le hA, List.erase_eq_eraseIdx_of_idxOf hkdef, map_eraseIdx']
    simp
  · rw [run_append]
    simp only [run, g]
    have := le_run (chain (off + (Z - off - 2)) 1 (Z - off - 2 - (a + b - 2))) (M + s.extra.length)
    omega

/-! ## The relation with real trees, and one step -/

variable {o : List Tree}

def Rel (m : Model o) (A : Tree → Prop) (s : St) : Prop :=
  (∀ t, A t → Alive o t) ∧ ∀ t, A t → s.Live (m.pt t)

theorem PtLe_refl (f : FSpec) (p : Pt) : PtLe f p p := by
  unfold PtLe; split <;> simp

theorem St.OkA.mono {m : Model o} {s : St} {N N' : Nat} (h : s.OkA m N) (hN : N ≤ N') : s.OkA m N' :=
  ⟨h.1, fun i off r hs => ⟨(h.2.1 i off r hs).1, by have := (h.2.1 i off r hs).2; omega⟩, h.2.2⟩

theorem St.LiveA.extra_mono {s s' : St} {p : Pt} (h : s.LiveA p) (he : ∀ x ∈ s.extra, x ∈ s'.extra)
    (hr : s'.rays = s.rays) (hs : s'.strips = s.strips) (hg : s'.grow = s.grow) : s'.LiveA p := by
  rcases h with h | h | h | h
  · exact Or.inl (he _ h)
  · exact Or.inr (Or.inl (hr ▸ h))
  · exact Or.inr (Or.inr (Or.inl (hs ▸ h)))
  · exact Or.inr (Or.inr (Or.inr (hg ▸ h)))

/-- The step for a tree in a quadrant. -/
theorem stepQ (m : Model o) (A : Tree → Prop) (s : St) (M : Nat)
    (hokA : s.OkA m (M + s.extra.length)) (hokQ : s.OkQ m (M + s.extra.length))
    (hal : ∀ t, A t → Alive o t) (hlive : ∀ t, A t → s.Live (m.pt t))
    (t : Tree) (ht : A t) (hsz : t.size ≤ M) (hq : s.LiveQ (m.pt t)) :
    ∃ s', s'.Ok m (M + 1 + s'.extra.length) ∧ Rel m (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  have hto := hal t ht
  have hin := m.in_fam t hto
  have kill : ∀ t', A t' → (m.pt t').1 = (m.pt t).1 →
      PtLe (m.fams.getD (m.pt t).1 dfltFam) (m.pt t) (m.pt t') → Emb t t' := fun t' h e hle =>
    m.ord t t' hto (hal t' h) e.symm hle
  rcases hp : m.pt t with ⟨i, a, b⟩
  rw [hp] at hin kill hq
  -- facts about another live tree of the same quadrant
  have same : ∀ t', A t' → (m.pt t').1 = i → (m.fams.getD i dfltFam).kind = .quad →
      ¬ Emb t t' → 1 ≤ (m.pt t').2.1 ∧ 1 ≤ (m.pt t').2.2 ∧ ¬ (a ≤ (m.pt t').2.1 ∧ b ≤ (m.pt t').2.2) := by
    intro t' h e hk hne
    have hin' := m.in_fam t' (hal t' h)
    rw [e] at hin'
    simp only [InFam, hk] at hin'
    refine ⟨hin'.1, hin'.2.1, fun hle => hne (kill t' h e ?_)⟩
    simp only [PtLe, hk]; exact hle
  rcases hq with ⟨off, hg⟩ | ⟨off, C, Cr, R, hqo, hpos⟩
  · -- first move into an unopened quadrant
    obtain ⟨hkind, hoff⟩ := hokQ.1 i off hg
    simp only [InFam, hkind] at hin
    obtain ⟨ha, hb, hs⟩ := hin
    refine ⟨{ s with qgrow := s.qgrow.erase (i, off), qopen := s.qopen ++ [(i, off, a - 1, a - 1, b - 1)] },
      ⟨hokA.mono (by dsimp only; omega), fun i' off' h => hokQ.1 i' off' (List.mem_of_mem_erase h),
        fun i' off' C' Cr' R' h => ?_⟩, ⟨fun t' h => hal t' h.1, ?_⟩,
      phi_qfirst s M i off a b hg ha hb (by omega)⟩
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨hk', h1, h2, h3⟩ := hokQ.2 i' off' C' Cr' R' h
        exact ⟨hk', h1, by dsimp only; omega, by dsimp only; omega⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨⟨hkind, hoff⟩, Nat.le_refl _, by dsimp only; omega, by dsimp only; omega⟩
    · intro t' ⟨h, hne⟩
      rcases hlive t' h with hA | hQ
      · exact Or.inl hA
      rcases hQ with ⟨off', hg'⟩ | ⟨off', C', Cr', R', hqo', hpos'⟩
      · by_cases e : ((m.pt t').1, off') = (i, off)
        · simp only [Prod.mk.injEq] at e
          obtain ⟨ha', hb', hn⟩ := same t' h e.1 hkind hne
          refine Or.inr (Or.inr ⟨off, a - 1, a - 1, b - 1, ?_, ?_⟩)
          · rw [e.1]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · omega
        · exact Or.inr (Or.inl ⟨off', (List.mem_erase_of_ne e).mpr hg'⟩)
      · exact Or.inr (Or.inr ⟨off', C', Cr', R', List.mem_append_left _ hqo', hpos'⟩)
  · obtain ⟨⟨hkind, hoff⟩, hCCr, hR, hC⟩ := hokQ.2 i off C Cr R hqo
    simp only [InFam, hkind] at hin
    obtain ⟨ha, hb, hs⟩ := hin
    by_cases haC : a ≤ C
    · -- column move
      refine ⟨{ s with qopen := s.qopen.erase (i, off, C, Cr, R) ++ [(i, off, a - 1, Cr, min R (b - 1))],
                       extra := s.extra ++ cutBox i a (C - a + 1) 1 (b - 1) },
        ⟨hokA.mono (by dsimp only; simp only [List.length_append]; omega), fun i' off' h => hokQ.1 i' off' h,
          fun i' off' C' Cr' R' h => ?_⟩, ⟨fun t' h => hal t' h.1, ?_⟩,
        phi_qcol s M i off C Cr R a b hqo ha haC hb (by omega) hC⟩
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · obtain ⟨hk', h1, h2, h3⟩ := hokQ.2 i' off' C' Cr' R' (List.mem_of_mem_erase h)
          exact ⟨hk', h1, by dsimp only; simp only [List.length_append]; omega,
            by dsimp only; simp only [List.length_append]; omega⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨⟨hkind, hoff⟩, by omega, by dsimp only; simp only [List.length_append]; omega,
            by dsimp only; simp only [List.length_append]; omega⟩
      · intro t' ⟨h, hne⟩
        rcases hlive t' h with hA | hQ
        · exact Or.inl (hA.extra_mono (fun x hx => List.mem_append_left _ hx) rfl rfl rfl)
        rcases hQ with ⟨off', hg'⟩ | ⟨off', C', Cr', R', hqo', hpos'⟩
        · exact Or.inr (Or.inl ⟨off', hg'⟩)
        · by_cases e : ((m.pt t').1, off', C', Cr', R') = (i, off, C, Cr, R)
          · simp only [Prod.mk.injEq] at e
            obtain ⟨e1, e2, e3, e4, e5⟩ := e
            subst off' C' Cr' R'
            obtain ⟨ha', hb', hn⟩ := same t' h e1 hkind hne
            by_cases hcol : (m.pt t').2.1 < a
            · refine Or.inr (Or.inr ⟨off, a - 1, Cr, min R (b - 1), ?_, by omega⟩)
              rw [e1]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            · rcases hpos' with hc | ⟨hc1, hc2⟩
              · -- a column point at or right of `a`, below `b`: cut off
                refine Or.inl (Or.inl ?_)
                refine List.mem_append_right _ ?_
                rcases hp' : m.pt t' with ⟨i', a', b'⟩
                rw [hp'] at e1 ha' hb' hn hcol hc
                simp only at e1 ha' hb' hn hcol hc
                exact mem_cutBox.mpr ⟨e1, by omega, by omega, hb', by omega⟩
              · refine Or.inr (Or.inr ⟨off, a - 1, Cr, min R (b - 1), ?_, by omega⟩)
                rw [e1]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · exact Or.inr (Or.inr ⟨off', C', Cr', R', List.mem_append_left _ ((List.mem_erase_of_ne e).mpr hqo'),
              hpos'⟩)
    · -- row move
      have hrow : Cr < a ∧ b ≤ R := by simp only at hpos; omega
      refine ⟨{ s with qopen := s.qopen.erase (i, off, C, Cr, R) ++ [(i, off, C, Cr, b - 1)],
                       extra := s.extra ++ cutBox i (Cr + 1) (a - Cr - 1) b (R - b + 1) },
        ⟨hokA.mono (by dsimp only; simp only [List.length_append]; omega), fun i' off' h => hokQ.1 i' off' h,
          fun i' off' C' Cr' R' h => ?_⟩, ⟨fun t' h => hal t' h.1, ?_⟩,
        phi_qrow s M i off C Cr R a b hqo hrow.1 hb hrow.2 (by omega) hR⟩
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · obtain ⟨hk', h1, h2, h3⟩ := hokQ.2 i' off' C' Cr' R' (List.mem_of_mem_erase h)
          exact ⟨hk', h1, by dsimp only; simp only [List.length_append]; omega,
            by dsimp only; simp only [List.length_append]; omega⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨⟨hkind, hoff⟩, hCCr, by dsimp only; simp only [List.length_append]; omega,
            by dsimp only; simp only [List.length_append]; omega⟩
      · intro t' ⟨h, hne⟩
        rcases hlive t' h with hA | hQ
        · exact Or.inl (hA.extra_mono (fun x hx => List.mem_append_left _ hx) rfl rfl rfl)
        rcases hQ with ⟨off', hg'⟩ | ⟨off', C', Cr', R', hqo', hpos'⟩
        · exact Or.inr (Or.inl ⟨off', hg'⟩)
        · by_cases e : ((m.pt t').1, off', C', Cr', R') = (i, off, C, Cr, R)
          · simp only [Prod.mk.injEq] at e
            obtain ⟨e1, e2, e3, e4, e5⟩ := e
            subst off' C' Cr' R'
            obtain ⟨ha', hb', hn⟩ := same t' h e1 hkind hne
            by_cases hkeep : (m.pt t').2.1 ≤ C ∨ (m.pt t').2.2 < b
            · refine Or.inr (Or.inr ⟨off, C, Cr, b - 1, ?_, by omega⟩)
              rw [e1]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            · refine Or.inl (Or.inl (List.mem_append_right _ ?_))
              rcases hp' : m.pt t' with ⟨i', a', b'⟩
              rw [hp'] at e1 ha' hb' hn hkeep hpos'
              simp only at e1 ha' hb' hn hkeep hpos'
              exact mem_cutBox.mpr ⟨e1, by omega, by omega, by omega, by omega⟩
          · exact Or.inr (Or.inr ⟨off', C', Cr', R', List.mem_append_left _ ((List.mem_erase_of_ne e).mpr hqo'),
              hpos'⟩)

/-- One move of the real game is answered by the relaxed game, with a smaller potential. -/
theorem step (m : Model o) (A : Tree → Prop) (s : St) (M : Nat)
    (hok : s.Ok m (M + s.extra.length)) (hrel : Rel m A s) (t : Tree) (ht : A t) (hsz : t.size ≤ M) :
    ∃ s', s'.Ok m (M + 1 + s'.extra.length) ∧ Rel m (fun t' => A t' ∧ ¬ Emb t t') s' ∧
      s'.phi (M + 1) + 1 ≤ s.phi M := by
  obtain ⟨hal, hlive⟩ := hrel
  obtain ⟨hok, hokQ⟩ := hok
  have hto := hal t ht
  have hin := m.in_fam t hto
  -- dead trees: anything at a point above `pt t` in the same family
  have kill : ∀ t', A t' → (m.pt t').1 = (m.pt t).1 →
      PtLe (m.fams.getD (m.pt t).1 dfltFam) (m.pt t) (m.pt t') → Emb t t' := fun t' h e hle =>
    m.ord t t' hto (hal t' h) e.symm hle
  by_cases hqq : s.LiveQ (m.pt t)
  · exact stepQ m A s M hok hokQ hal hlive t ht hsz hqq
  have hA : s.LiveA (m.pt t) := (hlive t ht).resolve_right hqq
  rcases hp : m.pt t with ⟨i, a, b⟩
  rw [hp] at hin kill hA
  rcases hA with hx | ⟨off, hr⟩ | ⟨off, r, hst, hbr⟩ | ⟨off, hg⟩
  · -- a free tree
    refine ⟨{ s with extra := s.extra.erase (i, a, b) }, ⟨?_, hokQ.mono (by
      dsimp only; rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega)⟩, ⟨fun t' h => hal t' h.1, ?_⟩, phi_tok s M _ hx⟩
    · obtain ⟨h1, h2, h3⟩ := hok
      refine ⟨h1, fun i off r h => ?_, h3⟩
      obtain ⟨hk, hN⟩ := h2 i off r h
      refine ⟨hk, ?_⟩
      have := List.length_erase_of_mem hx
      have := List.length_pos_of_mem hx
      simp only at this ⊢; omega
    · intro t' ⟨h, hne⟩
      rcases hlive t' h with hA | hQ
      case inr => exact Or.inr hQ
      refine Or.inl ?_
      rcases hA with hx' | hr' | hs' | hg'
      · left
        by_cases e : m.pt t' = (i, a, b)
        · exact absurd (kill t' h (by rw [e]) (by rw [e]; exact PtLe_refl _ _)) hne
        · exact (List.mem_erase_of_ne e).mpr hx'
      · exact Or.inr (Or.inl hr')
      · exact Or.inr (Or.inr (Or.inl hs'))
      · exact Or.inr (Or.inr (Or.inr hg'))
  · -- a ray
    obtain ⟨hkind, hoff⟩ := hok.1 i off hr
    simp only [InFam, hkind] at hin
    obtain ⟨ha, hb0, hs⟩ := hin
    subst hoff
    refine ⟨{ s with rays := s.rays.erase (i, (m.fams.getD i dfltFam).off), extra := s.extra ++ cutRay i a }, ⟨?_, hokQ.mono (by dsimp only; simp only [List.length_append]; omega)⟩,
      ⟨fun t' h => hal t' h.1, ?_⟩, phi_ray s M i _ a hr ha (by omega)⟩
    · obtain ⟨h1, h2, h3⟩ := hok
      refine ⟨fun i' off' h => h1 i' off' (List.mem_of_mem_erase h), fun i' off' r' h => ?_, h3⟩
      obtain ⟨hk', hN⟩ := h2 i' off' r' h
      exact ⟨hk', by simp only [List.length_append] at *; omega⟩
    · intro t' ⟨h, hne⟩
      rcases hlive t' h with hA | hQ
      case inr => exact Or.inr hQ
      refine Or.inl ?_
      rcases hA with hx' | ⟨off', hr'⟩ | hs' | hg'
      · exact Or.inl (List.mem_append_left _ hx')
      · by_cases e : ((m.pt t').1, off') = (i, (m.fams.getD i dfltFam).off)
        · -- same ray: smaller points become free trees
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, -⟩ := e
          have ho' := hal t' h
          have hin' := m.in_fam t' ho'
          rcases hp' : m.pt t' with ⟨i', a', b'⟩
          rw [hp'] at e1 hin'
          simp only at e1
          subst e1
          simp only [InFam, hkind] at hin'
          obtain ⟨ha', hb0', -⟩ := hin'
          left
          refine List.mem_append_right _ (mem_cutRay.mpr ⟨rfl, ha', ?_, hb0'⟩)
          refine Classical.byContradiction fun hlt => ?_
          refine hne (kill t' h (by rw [hp']) ?_)
          rw [hp']; simp only [PtLe, hkind]; omega
        · exact Or.inr (Or.inl ⟨off', (List.mem_erase_of_ne e).mpr hr'⟩)
      · exact Or.inr (Or.inr (Or.inl hs'))
      · exact Or.inr (Or.inr (Or.inr hg'))
  · -- a triangle strip
    obtain ⟨⟨hkind, hoff⟩, htop⟩ := hok.2.1 i off r hst
    simp only [InFam, hkind] at hin
    obtain ⟨hb1, hba, hs⟩ := hin
    subst hoff
    refine ⟨{ s with strips := s.strips.erase (i, (m.fams.getD i dfltFam).off, r) ++ [(i, (m.fams.getD i dfltFam).off, b - 1)],
                     extra := s.extra ++ cutRows i a b (r - b + 1) }, ⟨?_, hokQ.mono (by dsimp only; simp only [List.length_append]; omega)⟩,
      ⟨fun t' h => hal t' h.1, ?_⟩, phi_strip s M i _ r a b hst hb1 hbr hba (by omega) htop⟩
    · obtain ⟨h1, h2, h3⟩ := hok
      refine ⟨h1, fun i' off' r' h => ?_, h3⟩
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨hk', hN⟩ := h2 i' off' r' (List.mem_of_mem_erase h)
        exact ⟨hk', by simp only [List.length_append] at *; omega⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨⟨hkind, rfl⟩, by simp only [List.length_append]; omega⟩
    · intro t' ⟨h, hne⟩
      rcases hlive t' h with hA | hQ
      case inr => exact Or.inr hQ
      refine Or.inl ?_
      rcases hA with hx' | hr' | ⟨off', r', hs', hbr'⟩ | hg'
      · exact Or.inl (List.mem_append_left _ hx')
      · exact Or.inr (Or.inl hr')
      · by_cases e : ((m.pt t').1, off', r') = (i, (m.fams.getD i dfltFam).off, r)
        · simp only [Prod.mk.injEq] at e
          obtain ⟨e1, -, rfl⟩ := e
          have ho' := hal t' h
          have hin' := m.in_fam t' ho'
          rcases hp' : m.pt t' with ⟨i', a', b'⟩
          rw [hp'] at e1 hin' hbr'
          simp only at e1 hbr'
          subst e1
          simp only [InFam, hkind] at hin'
          obtain ⟨hb1', hba', -⟩ := hin'
          by_cases hlow : b' < b
          · exact Or.inr (Or.inr (Or.inl ⟨(m.fams.getD i' dfltFam).off, b - 1,
              List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp only; omega⟩))
          · left
            refine List.mem_append_right _ (mem_cutRows.mpr ⟨rfl, by omega, by omega, hba', ?_⟩)
            refine Classical.byContradiction fun hlt => ?_
            refine hne (kill t' h (by rw [hp']) ?_)
            rw [hp']; simp only [PtLe, hkind]; omega
        · exact Or.inr (Or.inr (Or.inl ⟨off', r',
            List.mem_append_left _ ((List.mem_erase_of_ne e).mpr hs'), hbr'⟩))
      · exact Or.inr (Or.inr (Or.inr hg'))
  · -- the first move into a full triangle
    obtain ⟨hkind, hoff⟩ := hok.2.2 i off hg
    simp only [InFam, hkind] at hin
    obtain ⟨hb1, hba, hs⟩ := hin
    subst hoff
    refine ⟨{ s with grow := s.grow.erase (i, (m.fams.getD i dfltFam).off),
                     strips := s.strips ++ [(i, (m.fams.getD i dfltFam).off, b - 1)],
                     extra := s.extra ++ cutRows i a b (a - b) }, ⟨?_, hokQ.mono (by dsimp only; simp only [List.length_append]; omega)⟩,
      ⟨fun t' h => hal t' h.1, ?_⟩, phi_grow s M i _ a b hg hb1 hba (by omega)⟩
    · obtain ⟨h1, h2, h3⟩ := hok
      refine ⟨h1, fun i' off' r' h => ?_, fun i' off' h => h3 i' off' (List.mem_of_mem_erase h)⟩
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨hk', hN⟩ := h2 i' off' r' h
        exact ⟨hk', by simp only [List.length_append] at *; omega⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨⟨hkind, rfl⟩, by simp only [List.length_append]; omega⟩
    · intro t' ⟨h, hne⟩
      rcases hlive t' h with hA | hQ
      case inr => exact Or.inr hQ
      refine Or.inl ?_
      rcases hA with hx' | hr' | ⟨off', r', hs', hbr'⟩ | ⟨off', hg'⟩
      · exact Or.inl (List.mem_append_left _ hx')
      · exact Or.inr (Or.inl hr')
      · exact Or.inr (Or.inr (Or.inl ⟨off', r', List.mem_append_left _ hs', hbr'⟩))
      · by_cases e : ((m.pt t').1, off') = (i, (m.fams.getD i dfltFam).off)
        · simp only [Prod.mk.injEq] at e
          obtain ⟨e1, -⟩ := e
          have ho' := hal t' h
          have hin' := m.in_fam t' ho'
          rcases hp' : m.pt t' with ⟨i', a', b'⟩
          rw [hp'] at e1 hin'
          simp only at e1
          subst e1
          simp only [InFam, hkind] at hin'
          obtain ⟨hb1', hba', -⟩ := hin'
          by_cases hlow : b' < b
          · exact Or.inr (Or.inr (Or.inl ⟨(m.fams.getD i' dfltFam).off, b - 1,
              List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp only; omega⟩))
          · left
            refine List.mem_append_right _ (mem_cutRows.mpr ⟨rfl, by omega, ?_, hba', ?_⟩)
            · refine Classical.byContradiction fun hlt => ?_
              refine hne (kill t' h (by rw [hp']) ?_)
              rw [hp']; simp only [PtLe, hkind]; omega
            · refine Classical.byContradiction fun hlt => ?_
              refine hne (kill t' h (by rw [hp']) ?_)
              rw [hp']; simp only [PtLe, hkind]; omega
        · exact Or.inr (Or.inr (Or.inr ⟨off', (List.mem_erase_of_ne e).mpr hg'⟩))


/-! ## The initial state and the bound -/

def kindRay (f : FSpec) : Bool := match f.kind with | .ray => true | _ => false
def kindTri (f : FSpec) : Bool := match f.kind with | .tri => true | _ => false
def kindQuad (f : FSpec) : Bool := match f.kind with | .quad => true | _ => false
def tokPts (i : Nat) (f : FSpec) : List Pt :=
  match f.kind with | .tok k => (List.range k).map fun a => (i, a, 0) | _ => []

def initSt (fams : List FSpec) : St where
  rays := ((List.range fams.length).filter fun i => kindRay (fams.getD i dfltFam)).map
    fun i => (i, (fams.getD i dfltFam).off)
  strips := []
  grow := ((List.range fams.length).filter fun i => kindTri (fams.getD i dfltFam)).map
    fun i => (i, (fams.getD i dfltFam).off)
  extra := (List.range fams.length).flatMap fun i => tokPts i (fams.getD i dfltFam)
  qgrow := ((List.range fams.length).filter fun i => kindQuad (fams.getD i dfltFam)).map
    fun i => (i, (fams.getD i dfltFam).off)
  qopen := []

theorem initSt_ok (m : Model o) (N : Nat) : (initSt m.fams).Ok m N := by
  refine ⟨⟨fun i off h => ?_, fun i off r h => by simp [initSt] at h, fun i off h => ?_⟩,
    fun i off h => ?_, fun i off C Cr R h => by simp [initSt] at h⟩
  · simp only [initSt, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
    obtain ⟨j, ⟨-, hk⟩, rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    unfold kindRay at hk; split at hk <;> simp_all
  · simp only [initSt, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
    obtain ⟨j, ⟨-, hk⟩, rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    unfold kindTri at hk; split at hk <;> simp_all
  · simp only [initSt, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
    obtain ⟨j, ⟨-, hk⟩, rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    unfold kindQuad at hk; split at hk <;> simp_all

theorem getD_ge_dflt {l : List FSpec} {i : Nat} (h : l.length ≤ i) : l.getD i dfltFam = dfltFam := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem initSt_live (m : Model o) (t : Tree) (ht : Alive o t) : (initSt m.fams).Live (m.pt t) := by
  have hin := m.in_fam t ht
  rcases hp : m.pt t with ⟨i, a, b⟩
  rw [hp] at hin
  by_cases hi : i < m.fams.length
  · cases hk : (m.fams.getD i dfltFam).kind with
    | ray =>
      refine Or.inl (Or.inr (Or.inl ⟨(m.fams.getD i dfltFam).off, ?_⟩))
      simp only [initSt, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
      exact ⟨i, ⟨hi, by unfold kindRay; rw [hk]⟩, rfl, rfl⟩
    | tri =>
      refine Or.inl (Or.inr (Or.inr (Or.inr ⟨(m.fams.getD i dfltFam).off, ?_⟩)))
      simp only [initSt, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
      exact ⟨i, ⟨hi, by unfold kindTri; rw [hk]⟩, rfl, rfl⟩
    | quad =>
      refine Or.inr (Or.inl ⟨(m.fams.getD i dfltFam).off, ?_⟩)
      simp only [initSt, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
      exact ⟨i, ⟨hi, by unfold kindQuad; rw [hk]⟩, rfl, rfl⟩
    | tok k =>
      simp only [InFam, hk] at hin
      left; left
      simp only [initSt, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩
      unfold tokPts; rw [hk, List.mem_map]
      have hb0 : b = 0 := hin.2
      exact ⟨a, List.mem_range.mpr hin.1, by rw [hb0]⟩
  · rw [getD_ge_dflt (by omega)] at hin
    simp [InFam, dfltFam] at hin

/-- Trees still allowed after the opening and the first `k` trees of `seq` (from index 3 on). -/
def AliveAt (o seq : List Tree) (k : Nat) (t : Tree) : Prop :=
  Alive o t ∧ ∀ j (hj : j < seq.length), 3 ≤ j → j < k → ¬ Emb seq[j] t

theorem model_bound (m : Model o) (seq : List Tree) (h : Continues o seq) :
    seq.length - 3 ≤ (initSt m.fams).phi 7 := by
  suffices key : ∀ n k (s : St), seq.length - k = n → 3 ≤ k → s.Ok m (k + 4 + s.extra.length) →
      Rel m (AliveAt o seq k) s → seq.length - k ≤ s.phi (k + 4) by
    exact key _ 3 _ rfl (Nat.le_refl _) (initSt_ok m _)
      ⟨fun t ht => ht.1, fun t ht => initSt_live m t ht.1⟩
  intro n
  induction n with
  | zero => intro k s hn _ _ _; omega
  | succ n ih =>
    intro k s hn hk hok hrel
    have hks : k < seq.length := by omega
    have hA : AliveAt o seq k seq[k] :=
      ⟨fun x hx => h.2.2 x hx k hks hk, fun j hj h3 hjk => h.2.1 j k hjk hks h3⟩
    have hsz : seq[k].size ≤ k + 4 := h.1 k hks hk
    obtain ⟨s', hok', hrel', hphi⟩ := step m (AliveAt o seq k) s (k + 4) hok hrel seq[k] hA hsz
    have hrel'' : Rel m (AliveAt o seq (k + 1)) s' := by
      refine ⟨fun t ht => ht.1, fun t ht => hrel'.2 t ⟨⟨ht.1, fun j hj h3 hjk => ht.2 j hj h3 (by omega)⟩,
        ht.2 k hks hk (by omega)⟩⟩
    have e : k + 4 + 1 = k + 1 + 4 := by omega
    rw [e] at hphi hok'
    have := ih (k + 1) s' (by omega) (by omega) hok' hrel''
    omega
