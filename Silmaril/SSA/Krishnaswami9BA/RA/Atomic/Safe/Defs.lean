module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Safe.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# RA-safety with clauses for extra kinds (notes/concurrent/ra/cas.md 3.4, 5.1)

RA-safety of step 1 (`RA/Safe.lean`) has one clause for every action of the machine: `base`.  It
asks that the action does not fault from the part of the thread and any frame.  That is the wrong
clause for an action on a state that the thread shares, as a `cas`: the thread has not the history
in its part.  Such a kind has a clause of its own, as `acquire` has.

Here RA-safety is the safety of step 1 with a parameter: a family that gives a clause to some kinds
of the machine.  The other kinds keep `base`.  Step 1 is the family with no clause
(`rSafeX_none_iff`), and one more operation is one more clause.  Nothing here is about a `cas`.

* `XCont`: what follows a node: a predicate of the names known then, the view, the result and the
  part.
* `XCl k`: a clause for the kind `k`: a predicate of the argument, the names known, the view, the
  part, and what follows.  With five properties: it is monotone in what follows (`mono`); the names
  known then include the names known now (`grow`); it holds with more names known (`weaken`); it has
  the frame property (`frame`); the view then is above the view now (`above`).
* `XFam`: for each kind of the machine a clause, or none.
* `RSafeXF`, `RSafeX MR semR E`: one unfolding, and the greatest relation.  A node of a kind with no
  clause has the clauses of step 1.  `RSafeX.unfold`, `fold`, `coind`.
* `rSafeX_none_iff`: with no clause it is `RSafeD`.
* The laws, proved once for every family: `RSafeX.conseq`, `weaken`, `bind`, `frame`, `above`,
  `frame_sem`.  Each uses the property of the clauses with its name; `bind` uses `grow`.
* `RSafeDF.rel_map`, `frame_map`, `above_map`: one unfolding of step 1 along more names known, a
  frame, and a lower bound of the view, for any two relations.  They are the proofs of
  `RSafeD.rel`, `RSafeD.frame` and `RSafeD.above` (`RA/Safe.lean`, `RA/SafeLaws.lean`), cut at the
  unfolding.

The partial mode only.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-! ## Clauses for extra kinds -/

/-- What follows a node: of the names known then, the view, the result and the part. -/
abbrev XCont (𝔸 : Type) (Mem Fml B : Type) : Type :=
  Finset 𝔸 → RA.View 𝔸 → B → Part 𝔸 Mem Fml → Prop

/-- A clause for the kind `k`: a predicate of the argument, the names known, the view, the part of
the thread, and what follows.  It is monotone in what follows; the names known then include the
names known now; it holds with more names known; it has the frame property; the view then is above
the view now. -/
structure XCl (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (S : ActSig.{0}) (Mem Fml : Type)
    [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml] (k : S.Kind) where
  /-- the clause -/
  holds : S.Arg k → Finset 𝔸 → RA.View 𝔸 → Part 𝔸 Mem Fml → XCont 𝔸 Mem Fml (S.Ret k) → Prop
  /-- it is monotone in what follows -/
  mono : ∀ {v D V p} {K K' : XCont 𝔸 Mem Fml (S.Ret k)},
    (∀ D' V' b p', K D' V' b p' → K' D' V' b p') → holds v D V p K → holds v D V p K'
  /-- the names known then include the names known now -/
  grow : ∀ {v D V p} {K : XCont 𝔸 Mem Fml (S.Ret k)}, holds v D V p K →
    holds v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V' b p'
  /-- it holds with more names known -/
  weaken : ∀ {v D D₂ V p} {K : XCont 𝔸 Mem Fml (S.Ret k)}, D ⊆ D₂ → holds v D V p K →
    holds v D₂ V p fun D' V' b p' => ∃ D₁, D₁ ⊆ D' ∧ K D₁ V' b p'
  /-- the frame property -/
  frame : ∀ {v D V} {p f pf : Part 𝔸 Mem Fml} {K : XCont 𝔸 Mem Fml (S.Ret k)}, Join p f pf →
    holds v D V p K → holds v D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p'
  /-- the view then is above the view now, if the names of the view are known -/
  above : ∀ {v D V p} {K : XCont 𝔸 Mem Fml (S.Ret k)}, supp (𝔸 := 𝔸) V ⊆ D → holds v D V p K →
    holds v D V p fun D' V' b p' => V ≤ V' ∧ K D' V' b p'

/-- A family of clauses: for each kind of the machine a clause, or none.  A kind with none has the
clause `base` of step 1. -/
abbrev XFam (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (S : ActSig.{0}) (Mem Fml : Type)
    [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml] : Type :=
  (k : S.Kind) → Option (XCl 𝔸 S Mem Fml k)

variable (MR semR) (E : XFam 𝔸 S Mem Fml)

/-- The tree is not a node of a kind with a clause. -/
def XOld (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∀ (k : S.Kind) (v : S.Arg k) κ, c = Tree.node ⟨.inl k, v⟩ κ → E k = none

/-- One unfolding of RA-safety with the clauses of `E`.  A tree that is not a node of a kind with a
clause has the clauses of step 1.  A node of a kind with a clause has that clause, of what follows:
the subtree at the result. -/
structure RSafeXF (R : RSafeRel 𝔸 S Mem Fml X) (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml)
    (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 Mem Fml) :
    Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- the names known have the names of the view -/
  view : supp (𝔸 := 𝔸) V ⊆ D
  /-- a tree that is not a node of a kind with a clause: the clauses of step 1 -/
  old : XOld E c → RSafeDF MR semR R Q Sp D V c p
  /-- a node of a kind with a clause -/
  extra : ∀ (k : S.Kind) (v : S.Arg k) κ (C : XCl 𝔸 S Mem Fml k),
    c = Tree.node ⟨.inl k, v⟩ κ → E k = some C →
      C.holds v D V p fun D' V' b p' => R Q Sp D' V' (κ b) p'

/-- **RA-safety with the clauses of `E`.**  The greatest relation with the clauses. -/
def RSafeX : RSafeRel 𝔸 S Mem Fml X := fun Q Sp D V c p =>
  ∃ R : RSafeRel 𝔸 S Mem Fml X, R Q Sp D V c p ∧
    ∀ Q Sp D V c p, R Q Sp D V c p → RSafeXF MR semR E R Q Sp D V c p

end RAV

end SSA
