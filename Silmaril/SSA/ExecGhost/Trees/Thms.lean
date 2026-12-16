module

public import Silmaril.SSA.ExecGhost.Trees.Defs
import Silmaril.Proofs.SSA.ExecGhost.Trees

/-! # Local structure of S12 erasure for Neel Krishnaswami's *ssa-v2* -/

public section

namespace SSA.ExecGhost

variable {𝔸 X : Type} {S : ActSig} {p : S.Kind → Kind}
  {R Q : Thread 𝔸 S X → Thread 𝔸 S X → Prop} {t u : Thread 𝔸 S X} {n : ℕ}

theorem layer_mono (h : Layer p R n t u) (f : ∀ c d, R c d → Q c d) :
    Layer p Q n t u :=
  Proofs.layer_mono h f

theorem erases_layer (h : Erases p t u) : Layer p (Erases p) (depth p t u) t u :=
  Proofs.erases_layer h

theorem layer_erases (h : Layer p (Erases p) n t u) : Erases p t u :=
  Proofs.layer_erases h

theorem erases_cases (h : Erases p t u) :
    Head p (Erases p) t u ∨
    ∃ (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X),
      t = Tree.node ⟨.inl k, v⟩ f ∧ p k = .observe ∧
      ∀ b, Erases p (f b) u ∧ depth p (f b) u < depth p t u :=
  Proofs.erases_cases h

theorem head_flip (h : Head p R t u) : Head p (fun x y => R y x) u t :=
  Proofs.head_flip h

theorem head_node {a : (thrSig 𝔸 S).Act} {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X}
    (h : Head p R (Tree.node a f) u) :
    classify p a.kind = .run ∧ ∃ g, u = Tree.node a g ∧ ∀ b, R (f b) (g b) :=
  Proofs.head_node h

theorem head_ret {x : X} (h : Head p R (Tree.ret x) u) : u = Tree.ret x :=
  Proofs.head_ret h

theorem head_bot (h : Head p R ⊥ u) : u = ⊥ :=
  Proofs.head_bot h

theorem head_ended (h : Head p R t u) (hh : Ended t) : Ended u :=
  Proofs.head_ended h hh

end SSA.ExecGhost
