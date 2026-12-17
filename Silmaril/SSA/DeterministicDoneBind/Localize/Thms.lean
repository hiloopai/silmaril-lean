module

public import Silmaril.SSA.DeterministicDoneBind.Iter.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms
import Silmaril.Proofs.SSA.DeterministicDoneBind.Localize

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p r : Part A W F} {c : Tree (thrSigF A F S).R Z} {z : Z}
  {Mid : Finset A → Set (Z × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}

omit [Infinite A] in
/-- Localize a continuation using support of the prefix and the bind. Its other values may be bottom. -/
theorem localize (hc : Supports (↑D : Set A) c) (hb : Supports (↑D : Set A) (Tree.bind c d)) :
    ∃ k, FunSupports (↑D : Set A) k ∧ Tree.bind c k = Tree.bind c d ∧
      ∀ z, k z = d z ∨ k z = ⊥ :=
  Proofs.localize hc hb

/-- Neither an interactive end nor a clean return is possible at bottom. -/
theorem bottom : DetThruDone M sem D (⊥ : Tree (thrSigF A F S).R Y) p :=
  Proofs.bottom

variable (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hP hE hI hsem

/-- Revised (T4). Run validity supplies all required support, even for an unsupported continuation. -/
theorem seq
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (next : ∀ K z r, D ⊆ K → Supports (↑K : Set A) z → supp r ⊆ K →
      (z, r) ∈ Mid K → DetThruDone M sem K (d z) r)
    (bound : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind c d) p) :
    DetThruDone M sem D (Tree.bind c d) p :=
  Proofs.seq hW hP hE hI hsem valid through next bound

end SSA.Pool.DoneBind
