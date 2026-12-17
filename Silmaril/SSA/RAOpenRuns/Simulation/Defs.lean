module

public import Silmaril.SSA.RAOpenRuns.History.Thms

/-!
# A view-carrying open pool

Silmaril's operational choice for Neel Krishnaswami's RA-R2 proposal.
The observer chooses moves using its SC control state. Only the machine
reads the history and agent views.
-/

@[expose] public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- A command for each quiet edge. The states may record the instruction
and response. The mark remains a property of the underlying observer. -/
abbrev Plan (S : ActSig.{0}) (E : Pool.Env A W F X) := E.Q → E.Q → Command S

/-- All quiet moves use the abstract resource interpretation. -/
def external (S : ActSig.{0}) (E : Pool.Env A W F X) : Plan S E := fun _ _ => .exchange

/-- A concrete quiet edge must be locally safe and offer its advertised
SC result beside each compatible frame. No condition on RA runs or views. -/
def Compatible (M : Machine A S W) (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q]
    (C : Plan S E) : Prop :=
  ∀ D q q' B N b f w w', E.Named D → Supports (↑D : Set A) q → E.move q B N .quiet b q' →
    Disjoint B (D ∪ supp w) → Join (E.part q).1 f w → Join (E.part q').1 f w' →
    (C q q').Allowed M D (D ∪ N ∪ supp w) B (E.part q).1 w w'

/-- The state of the erased open pool. -/
abbrev Base (S : ActSig.{0}) (E : Pool.Env A W F X) := Finset A × Cfg A S W F X × E.Q

/-- An open RA pool retains the whole history and the slot views. -/
abbrev State (S : ActSig.{0}) (E : Pool.Env A W F X) (Mem : Type) := Base S E × History A Mem

variable (R : Over M Mem) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)

/-- A pool turn. At a memory instruction only an actual RA transition
can advance the tree. The other turns use the annotated token rules. -/
inductive Turn : State S E Mem → State S E Mem → Prop
  | act {D B : Finset A} {σ : Cfg A S W F X} {q : E.Q} {t : A}
      {p e z : Part A W F} {p' : W} {h h' : History A Mem}
      {k : S.Kind} {a : S.Arg k} {b : S.Ret k} {κ : S.Ret k → Tree (thrSigF A F S).R X} :
      FitsAt sem σ (E.part q) z → σ.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p) →
      BigJoin (σ.part (E.part q)) (σ.slots.erase (.thr t)) e → Join p e z →
      R.erase h.mem = z.1 → Disjoint B (D ∪ supp z.1) →
      Executes R (.thr t) h p.1 p' B (.act k a b) h' → Join p' e.1 (R.erase h'.mem) →
      Turn ((D, σ, q), h)
        ((D ∪ (supp z.1 ∪ supp (b, R.erase h'.mem)) ∪ supp z.1, σ.setThr t (κ b) (p', p.2), q), h')
  | sync {D B N : Finset A} {σ σ' : Cfg A S W F X} {q : E.Q} {t a : A}
      {z : Part A W F} {h : History A Mem} {r : Transfer A} :
      FitsAt sem σ (E.part q) z → Pool.Step M sem σ (E.part q) t B N σ' → Disjoint B (D ∪ supp z.1) →
      (B = ∅ ∨ B = {a}) → threadRoute σ t a = some r →
      Turn ((D, σ, q), h) ((D ∪ N ∪ supp z.1, σ', q), h.sync r)

/-- The observer acts at its own view, including when taking a publication. -/
inductive Visit (C : Plan S E) : State S E Mem → Bool → State S E Mem → Prop
  | quiet {D B N : Finset A} {σ : Cfg A S W F X} {q q' : E.Q} {b : Bool}
      {z z' : Part A W F} {h h' : History A Mem} :
      FitsAt sem σ (E.part q) z → E.move q B N .quiet b q' → (E.part q').2 = (E.part q).2 →
      FitsAt sem σ (E.part q') z' → Disjoint B (D ∪ supp z.1) →
      Executes R .env h (E.part q).1 (E.part q').1 B (C q q') h' → R.erase h'.mem = z'.1 →
      Visit C ((D, σ, q), h) b ((D ∪ N ∪ supp z.1, σ, q'), h')
  | sync {D B N : Finset A} {σ σ' : Cfg A S W F X} {q q' : E.Q} {b : Bool}
      {z : Part A W F} {h : History A Mem} {l : MvLbl A W F X} {r : Transfer A} :
      FitsAt sem σ (E.part q) z → E.move q B N l b q' → Move sem σ (E.part q) l σ' (E.part q') →
      Fits sem σ' (E.part q') → Disjoint B (D ∪ supp z.1) → observerRoute σ l = some r →
      Visit C ((D, σ, q), h) b ((D ∪ N ∪ supp z.1, σ', q'), h.sync r)

/-- The two relations distinguish internal progress from marked or unmarked observer moves. -/
def system (C : Plan S E) : Sys (State S E Mem) :=
  ⟨Turn R sem E, Visit R sem E C, fun u => u.1.2.1.AtBot⟩

/-- The invariant at a particular open state. In singleton comparisons
SC soundness follows from run validity. -/
structure Ready [MulAction (FinPerm A) E.Q] (u : State S E Mem) : Prop where
  known : Known E u.1.1 u.1.2.1 u.1.2.2
  sound : Sound M sem E u.1
  current : Current R u.1.1 u.1.2.1 (E.part u.1.2.2) u.2

/-- A failed annotated check or a native memory fault. This includes
the extra fault possible when a thread has a stale view. -/
def FaultAt (u : State S E Mem) : Prop :=
  Pool.Fault M sem u.1.2.1 (E.part u.1.2.2) ∨
    ∃ (t : A) (k : S.Kind) (a : S.Arg k) (κ : S.Ret k → Tree (thrSigF A F S).R X) (p : Part A W F),
      u.1.2.1.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p) ∧
      R.MR.step ⟨k, (a, u.2.view (.thr t))⟩ u.2.mem = none

end SSA.RAOpenRuns
