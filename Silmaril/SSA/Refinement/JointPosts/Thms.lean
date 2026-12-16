module

public import Silmaril.SSA.Refinement.JointPosts.Defs
public import Silmaril.SSA.Refinement.IndexedPosts.Thms
public import Silmaril.SSA.Refinement.NoFault.Thms
public import Silmaril.SSA.Refinement.NaturalOrder.Transfer
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
import Silmaril.Proofs.SSA.Refinement.JointPosts

/-!
# What joint deadlock reveals about an exit

Independent proofs for Neel Krishnaswami's *ssa-v2*, decision 67 at e62cbca4.
Compare the annotated and fault-free domains with the same fifth observation. See
`docs/ssa/ssa-v2/comparisons/refinement-e62cbca4.md`.
-/

public section
namespace SSA.Refinement.JointPosts

open Nom SepAlg Pool Machine Observations
open scoped ProdAlg
universe u

section General
variable {A W F X Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {Sp : Finset A → Set (Part A W F)} {p : Part A W F}
  {P Q : F} {c c' r : Tree (thrSigF A F S).R X} {y : Tree (thrSigF A F S).R Z}
  {κs : (thrSigF A F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF A F S).R X}

/-- The single extra test is Krishnaswami's literal fifth clause at e62cbca4. -/
theorem order_iff : Order M sem {dead} Sp D c c' p ↔
    LeSRev M sem Sp D c c' p ∧ ShowsStuckS M sem Sp D c c' p :=
  ⟨fun h => ⟨h.base, fun E _ K q t T o hd hs ht hf => h.extra E K q t T o hd hs ht hf dead rfl⟩,
   fun h => ⟨h.1, by rintro E _ K q t T o hd hs ht hf _ rfl; exact h.2 E K q t T o hd hs ht hf⟩⟩

/-- For immediate join, the fork needs only run fault freedom and support.
The safe inline tree has only base actions satisfying I0. A nonempty
witness excludes the running-entry case in the simulation. -/
theorem avoids_fork (hc : Tree.ChildStops y)
    (hi : Acts (BaseI0 M F) (y.bind fun _ => r)) (hq : ∃ b ∈ sem Q, b ≠ emp)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (y.bind fun _ => r) p)
    (h : NoFault.Domain M sem Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) p) :
    NoFault.Avoids M sem {dead} Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) p :=
  Proofs.avoids_fork hc hi hq hs h

/-- Every released comparison from a base-only tree satisfying I0
also preserves the joint stuck observation. -/
theorem order_of_base (hc : Acts (BaseI0 M F) c) (h : LeSRev M sem Sp D c c' p) :
    Order M sem {dead} Sp D c c' p :=
  Proofs.order_of_base hc h

/-- The same extension for a fork immediately joined by its parent.
The inline tree is safe and uses only base actions satisfying I0.
Some resource allowed at the child's stop is nonempty. -/
theorem order_of_fork (hc : Tree.ChildStops y)
    (hi : Acts (BaseI0 M F) (y.bind fun _ => r)) (hq : ∃ b ∈ sem Q, b ≠ emp)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (y.bind fun _ => r) p)
    (h : LeSRev M sem Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) c' p) :
    Order M sem {dead} Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs y r)) c' p :=
  Proofs.order_of_fork hc hi hq hs h

/-- With a monotone post, requiring visible support only at the destination
gives exactly the two-sided independence test. Compare the later source
H3 at c4ad7a2. -/
theorem independent_iff_transfer {Post : Finset A → Set (X × Part A W F)} (hm : Monotone Post) :
    Outbox.Independent D Post ↔ ∀ K L z, D ⊆ K → D ⊆ L → supp z ⊆ L →
      z ∈ Post K → z ∈ Post L :=
  Proofs.independent_iff_transfer hm

end General

section Standard
open Outbox.N5

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- N5 with the two broad annotations and its discarded read agrees
with return for all five observations, including beside moving environments. -/
theorem n5 (hl : l ∈ D) :
    Order M sem {dead} (fun _ => ∅) D (wide l) (Tree.ret .unit) (part l (.num 0)) ∧
    Order M sem {dead} (fun _ => ∅) D (Tree.ret .unit) (wide l) (part l (.num 0)) :=
  Proofs.n5 hl

/-- A monotone, equivariant post refutes unrestricted H3 in the standard
model even with the fifth observation. The fork remains known after join. -/
theorem hidden_count (hl : l ∈ D) :
    let Post := IndexedPosts.atLeast (D.card + 1)
    Order M sem {dead} (fun _ => ∅) D (Tree.ret .unit) (wide l) (part l (.num 0)) ∧
      Order M sem {dead} (fun _ => ∅) D (wide l) (Tree.ret .unit) (part l (.num 0)) ∧
      (M).SafeDRev sem Post (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      Outbox.Valid M sem Post (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      ¬ Outbox.Returns M sem Post (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) :=
  ⟨(n5 hl).2, (n5 hl).1, (IndexedPosts.hidden_count hl).2⟩

/-- N6 agrees with immediate return on the enlarged domain with all
five observations. Its hypothetical bad branch excludes it from the
safety domain by `NaturalOrder.N6.outside`. -/
theorem n6 (hl : l ∈ D) :
    NoFault.EquivS M sem (fun _ => ∅) D (NaturalOrder.N6.program l) (Tree.ret .unit) (part l (.num 0)) :=
  Proofs.n6 hl

end Standard
end SSA.Refinement.JointPosts
