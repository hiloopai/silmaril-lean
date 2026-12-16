module

public import Silmaril.SSA.AssertionPowerset.HeapRules.Thms
public import Silmaril.SSA.PowersetComparison.Closure.Thms

/-!
# Two specifications of one call

Neel Krishnaswami, *λ_lab with assertions: the calculus, powerset version*,
§§1, 4, 6 and 7.4 (C1). See NOTICES/KrishnaswamiSSA. The signature
extension and the separation example are new to Silmaril.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetC1

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetComparison

variable (D : Data)

abbrev Bit := Unit ⊕ Unit
abbrev Input := D.Loc × D.Val
abbrev argTy : Ty D.Base := .prod (.base D.loc) (.base D.val)
abbrev bitTy : Ty D.Base := .sum .unit .unit

/-- Retain all pure symbols and all four ordinary heap instructions.
The only added symbol, `none`, takes a location and a value and returns a bit.
Declare no new independent pairs. -/
abbrev sig : Sig where
  Base := D.Base
  POp := D.POp
  psrc := D.src
  ptrg := D.trg
  EOp := Option Kind
  esrc
    | some f => D.sig.esrc f
    | none => argTy D
  etrg
    | some f => D.sig.etrg f
    | none => bitTy D

/-- The two programs make exactly the same call. Only the jump argument changes. -/
def forward : Reg (sig D) [argTy D] (.arr (bitTy D)) :=
  .op none (.var .z) (.app .stoup (.var .z))

def constant : Reg (sig D) [argTy D] (.arr (bitTy D)) :=
  .op none (.var .z) (.app .stoup (.inl .unit))

abbrev Call := Input D → Beh D.State Bit

variable [DecidableEq D.Loc]

/-- Both ghosts require emp. The left ghost promises emp for either return.
The right ghost promises a singleton cell on a right return. -/
def probe (a : Input D) : Contract D.State Bit where
  Ghost := Bit
  pre _ := {emp}
  post
    | .inl _, _ => {emp}
    | .inr _, .inl _ => {emp}
    | .inr _, .inr _ => {Heap.cell a.1 a.2}

@[reducible] noncomputable def spec (c : Call D) : Spec D.State (sig D) where
  impl.base := D.base
  impl.pop := D.pop
  impl.eop
    | some f => D.spec.impl.eop f
    | none => c
  contract
    | some f => D.spec.contract f
    | none => probe D

/-- Interpret a syntactic point while allowing the extra action to vary. -/
noncomputable abbrev under {c : Call D} (d : Call D) {L : (sig D).LTy}
    (p : (spec D c).Point L) : Beh D.State ((spec D c).Exit L) :=
  (point (C := spec D c) (spec D d).impl.eop p).eval.1

/-- An upper bound on §4.7 schema leaves. Allow *every* equation of the
fixed heap operations, even with arbitrary continuations, that survives
every replacement of the new action, regardless of its contract. -/
def uniform (c : Call D) : (spec D c).Schemas :=
  fun p q U => ∀ d : Call D, Agree U (under D d p) (under D d q)

/-- Uniform head factorization. The heap laws need no assumption about
the implementation of a symbol nested in the continuation. -/
def Head {c : Call D} {L : (sig D).LTy} (p : (spec D c).Point L) (f : Kind)
    (a : D.Input f) (k : D.Output f → (spec D c).Point L) : Prop :=
  ∀ d : Call D, under D d p = seq (D.spec.impl.eop f a) (fun x => under D d (k x))

end Silmaril.SSA.PowersetC1
