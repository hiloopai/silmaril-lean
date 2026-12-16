module

public import Silmaril.SSA.ImplementationMaps.Expansion.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Expansion.Trees
import Silmaril.Proofs.SSA.ImplementationMaps.Expansion.Iteration
import Silmaril.Proofs.SSA.ImplementationMaps.Expansion.Composition

import Silmaril.Proofs.SSA.ImplementationMaps.Expansion

/-! Reindex least expansion over the nominal set of supported trees to compare runs. -/

public section

namespace SSA.Ref.ImplementationMaps

open Nom Tree

section Trees

variable {S T : ActSig} {X Y Z : Type} (C : Code S T)

theorem expand_bot : expand C (⊥ : Tree S.R X) = ⊥ :=
  Proofs.expand_bot C

theorem expand_ret (x : X) : expand C (ret x) = ret x :=
  Proofs.expand_ret C x

theorem expand_node (a : S.Act) (k : S.R a → Tree S.R X) :
    expand C (node a k) = Tree.bind (C a) fun b => expand C (k b) :=
  Proofs.expand_node C a k

theorem expand_op (a : S.Act) : expand C (op a) = C a :=
  Proofs.expand_op C a

theorem expand_le (φ : Tree S.R X → Tree T.R X)
    (hr : ∀ x, ret x ≤ φ (ret x))
    (hn : ∀ a k, Tree.bind (C a) (fun b => φ (k b)) ≤ φ (node a k)) (e : Tree S.R X) :
    expand C e ≤ φ e :=
  Proofs.expand_le C φ hr hn e

theorem expand_id (e : Tree S.R X) : expand Tree.op e = e :=
  Proofs.expand_id e

theorem expand_bind (e : Tree S.R X) (k : X → Tree S.R Y) :
    expand C (Tree.bind e k) = Tree.bind (expand C e) (fun x => expand C (k x)) :=
  Proofs.expand_bind C e k

theorem expand_dagger (c : X → Tree S.R (Y ⊕ X)) (x : X) :
    expand C (Tree.dagger c x) = Tree.dagger (fun t => expand C (c t)) x :=
  Proofs.expand_dagger C c x

end Trees

section Bind

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X Y : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {N : Machine 𝔸 S W} {M : Machine 𝔸 T W} {c : Tree S.R X} {c' : Tree T.R X} {w : W}

variable {d : X → Tree S.R Y} {d' : X → Tree T.R Y} {s s' t t' : Finset 𝔸}

theorem Preserves.bind (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s' : Set 𝔸) c')
    (hd : FunSupports (↑t : Set 𝔸) d) (hd' : FunSupports (↑t' : Set 𝔸) d')
    (p : Preserves M N c c') (q : ∀ x, Preserves M N (d x) (d' x)) :
    Preserves M N (Tree.bind c d) (Tree.bind c' d') :=
  Proofs.bind en em hn hm hc hc' hd hd' p q

end Bind

section Iteration

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X Y : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {N : Machine 𝔸 S W} {M : Machine 𝔸 T W}
  {c : X → Tree S.R (Y ⊕ X)} {d : X → Tree T.R (Y ⊕ X)}
  {s t : Finset 𝔸}

theorem Preserves.dagger (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (hc : FunSupports (↑s : Set 𝔸) c) (hd : FunSupports (↑t : Set 𝔸) d)
    (p : ∀ x, Preserves M N (c x) (d x)) (x : X) :
    Preserves M N (Tree.dagger c x) (Tree.dagger d x) :=
  Proofs.dagger en em hn hm hc hd p x

end Iteration

section Expansion

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {N : Machine 𝔸 S W} {M : Machine 𝔸 T W} {C : Code S T}

theorem expand_support (h : Natural (𝔸 := 𝔸) C) {e : Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) e) : Supports (↑s : Set 𝔸) (expand C e) :=
  Proofs.expand_support h hs

theorem compare_expansions {U : ActSig} [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
    {N : Machine 𝔸 U W} {B : Code S U}
    (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (hb : Natural (𝔸 := 𝔸) B) (h : Natural (𝔸 := 𝔸) C) (op : ∀ a, Preserves M N (B a) (C a))
    {e : Tree S.R X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e) :
    Preserves M N (expand B e) (expand C e) :=
  Proofs.compare en em hn hm hb h op hs

theorem expansion (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (h : Natural (𝔸 := 𝔸) C) (op : ∀ a, Preserves M N (Tree.op a) (C a))
    {e : Tree S.R X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e) :
    Preserves M N e (expand C e) :=
  Proofs.expansion en em hn hm h op hs

/-- H4 on arbitrary finitely supported source trees, including infinite trees. -/
theorem pull_out (he : M.Equivariant) (hi : M.NoInvent) (h : Natural (𝔸 := 𝔸) C)
    {e : Tree S.R X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e) {w : W}
    (safe : ¬ (pull M C).Faults e w) : (pull M C).out e w = M.out (expand C e) w :=
  expansion (pull_equivariant h he) he (pull_noInvent h hi) hi h pull_op hs w safe

end Expansion

end SSA.Ref.ImplementationMaps
