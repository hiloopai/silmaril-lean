module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/-!
# Structural erasure on Krishnaswami's concurrent trees

New Silmaril definitions for S12 and decision 45 of *ssa-v2*.
See NOTICES/KrishnaswamiSSA for the underlying theory and permission.
-/

@[expose] public section

namespace SSA.ExecGhost

open Nom

/-- The last class excludes old formers outside the decision 45 language. -/
inductive Kind where
  | run | spec | observe | excluded
  deriving DecidableEq

variable {𝔸 X : Type} {S : ActSig}

/-- Thread and lock nodes are always computational. -/
def classify (p : S.Kind → Kind) : (thrSig 𝔸 S).Kind → Kind :=
  Sum.elim p (fun _ => .run)

abbrev Thread (𝔸 : Type) (S : ActSig) (X : Type) := Tree (thrSig 𝔸 S).R X

/-- Equal visible heads. At a node every result, including both branches
of fork, must lead to related continuations. -/
inductive Head (p : S.Kind → Kind) (R : Thread 𝔸 S X → Thread 𝔸 S X → Prop) :
    Thread 𝔸 S X → Thread 𝔸 S X → Prop
  | bot : Head p R ⊥ ⊥
  | ret (x : X) : Head p R (Tree.ret x) (Tree.ret x)
  | node (a : (thrSig 𝔸 S).Act) (f g : (thrSig 𝔸 S).R a → Thread 𝔸 S X) :
      classify p a.kind = .run → (∀ b, R (f b) (g b)) →
      Head p R (Tree.node a f) (Tree.node a g)

/-- All observation results have the same erasure. The bound applies to
one consecutive prefix only and can change after each visible node. -/
inductive Layer (p : S.Kind → Kind) (R : Thread 𝔸 S X → Thread 𝔸 S X → Prop) :
    ℕ → Thread 𝔸 S X → Thread 𝔸 S X → Prop
  | ready {n t u} : Head p R t u → Layer p R n t u
  | observe {n u} (k : S.Kind) (v : S.Arg k)
      (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X) :
      p k = .observe → (∀ b, Layer p R n (f b) u) →
      Layer p R (n + 1) (Tree.node ⟨.inl k, v⟩ f) u

/-- Greatest fixed point over visible nodes. No bound on steps or forks. -/
def Erases (p : S.Kind → Kind) (t u : Thread 𝔸 S X) : Prop :=
  ∃ R, R t u ∧ ∀ c d, R c d → ∃ n, Layer p R n c d

/-- Least bound on the next observation prefix of a related pair. -/
noncomputable def depth (p : S.Kind → Kind) (t u : Thread 𝔸 S X) : ℕ :=
  sInf {n | Layer p (Erases p) n t u}

end SSA.ExecGhost
