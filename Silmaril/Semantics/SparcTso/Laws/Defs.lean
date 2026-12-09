module

public import Silmaril.Semantics.SparcTso.Buffered.Defs

/-!
# SPARC TSO: denotational equivalence of commands

Kavanagh–Brookes (arXiv:1711.00931v4) §3.3.1 writes `C ≡ C'` when
`P_T_L(C) = P_T_L(C')` for every buffer `L`. Pomsets in these sets are identified
up to isomorphism (§2.1) and, for program orders, up to deleting finitely many `δ`
actions (§3.2). The two identifications are separated here:

* `SetEquiv S T`: every element of each set has an element of the other with an
  isomorphic pomset and the same buffer (or value and buffer).
* `CmdEquiv c c'`: `P_T_L(c)` and `P_T_L(c')` are `SetEquiv` for every `L`. This is
  `≡` with set equality read up to isomorphism only.
* `SetEquivSkip` and `CmdEquivSkip`: the same with `SkipEquiv` in place of
  isomorphism, i.e. also up to `δ`-deletion.

`kcomp f g` is `L ↦ f(L) ⊳ g`, the composite used by `P_B(c₁;c₂)`.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

open Pomset

/-- Every element of `S` has an element of `T` with an isomorphic pomset and the same
second component. -/
def SetSim {B : Type*} (S T : Set (TPomset Loc Val × B)) : Prop :=
  ∀ p ∈ S, ∃ q ∈ T, Nonempty (Iso p.1 q.1) ∧ p.2 = q.2

/-- `S` and `T` agree up to isomorphism of their pomsets. -/
def SetEquiv {B : Type*} (S T : Set (TPomset Loc Val × B)) : Prop := SetSim S T ∧ SetSim T S

/-- Every element of `S` has an element of `T` with a `δ`-identified pomset and the
same second component. -/
def SetSimSkip {B : Type*} (S T : Set (TPomset Loc Val × B)) : Prop :=
  ∀ p ∈ S, ∃ q ∈ T, SkipEquiv p.1 q.1 ∧ p.2 = q.2

/-- `S` and `T` agree up to `δ`-identification of their pomsets. -/
def SetEquivSkip {B : Type*} (S T : Set (TPomset Loc Val × B)) : Prop :=
  SetSimSkip S T ∧ SetSimSkip T S

/-- Pointwise `SetEquiv` of buffer-indexed families. -/
def KEquiv {B : Type*} (f g : Buf Loc Val → Set (TPomset Loc Val × B)) : Prop :=
  ∀ L, SetEquiv (f L) (g L)

/-- `L ↦ f(L) ⊳ g`. -/
def kcomp {B : Type*} (f : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (g : Buf Loc Val → Set (TPomset Loc Val × B)) : Buf Loc Val → Set (TPomset Loc Val × B) :=
  fun L => bind (f L) g

variable [DecidableEq Loc]

/-- `c ≡ c'` (§3.3.1), with set equality up to pomset isomorphism. -/
def CmdEquiv (c c' : Cmd Loc Val) : Prop := ∀ L, SetEquiv (c.pt L) (c'.pt L)

/-- `c ≡ c'` (§3.3.1), with set equality up to `δ`-identification. -/
def CmdEquivSkip (c c' : Cmd Loc Val) : Prop := ∀ L, SetEquivSkip (c.pt L) (c'.pt L)

end Silmaril.Semantics.SparcTso
