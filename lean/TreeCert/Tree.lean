/-!
# Rooted unlabeled trees and inf-embedding

A rooted tree is a node with a list of children (the order of children is irrelevant for
everything below). `Emb a b` is the inf-embedding (homeomorphic embedding preserving infima) of
unlabeled rooted trees, in its standard recursive form: `a` embeds into `b` iff `a` embeds into a
child of `b`, or the root of `a` goes to the root of `b` and the children of `a` go injectively to
children of `b`, each embedding into its image.
-/

inductive Tree where
  | node : List Tree → Tree
deriving Inhabited

namespace Tree

def children : Tree → List Tree
  | node cs => cs

def leaf : Tree := node []

/-- Number of vertices. -/
def size : Tree → Nat
  | node cs => 1 + (cs.attach.map fun ⟨c, _⟩ => size c).sum

end Tree

open Tree

inductive Emb : Tree → Tree → Prop where
  | child {a : Tree} {cs : List Tree} {c : Tree} : c ∈ cs → Emb a c → Emb a (node cs)
  | root {as bs : List Tree} (f : Fin as.length → Fin bs.length)
      (inj : ∀ i j, f i = f j → i = j)
      (h : ∀ i, Emb (as.get i) (bs.get (f i))) : Emb (node as) (node bs)

/-- A leaf embeds into every tree. -/
theorem Emb.leaf_emb (b : Tree) : Emb Tree.leaf b := by
  cases b with
  | node bs =>
    exact Emb.root (as := []) (bs := bs) (fun i => absurd i.isLt (by simp))
      (fun i => absurd i.isLt (by simp)) (fun i => absurd i.isLt (by simp))
