module

public import Silmaril.SSA.AssertionPowerset.Independence.Thms
public import Mathlib.Order.FixedPoints

/-! # Predicate transformers for *derivable* preconditions

Neel Krishnaswami, assertion powersets §§3, 7.1. The transformer
consults the specified contracts. It never inspects their implementations.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open SSA.SepAlg

universe u
variable {H X Y : Type u}

/-- A family of specifications selected by a logical parameter. -/
structure Contract (H X : Type u) where
  Ghost : Type u
  pre : Ghost → Set H
  post : Ghost → Post H X

abbrev Req (H X : Type u) := Post H X →o Set H

/-- Normal form of the operation rule. The existential frame is independent
of the return value. The continuation must work for *all* specified outcomes. -/
def Contract.req [SSA.SepAlg H] (C : Contract H X) : Req H X where
  toFun Q := {h | ∃ e F, h ∈ star (C.pre e) F ∧ ∀ x, star (C.post e x) F ⊆ Q x}
  monotone' := fun _ _ q _ ⟨e, F, p, k⟩ => ⟨e, F, p, fun x => (k x).trans (q x)⟩

namespace Req

def pure (x : X) : Req H X := ⟨fun Q => Q x, fun _ _ h => h x⟩

def bind (c : Req H X) (k : X → Req H Y) : Req H Y :=
  ⟨fun Q => c (fun x => k x Q), fun _ _ h => c.mono (fun x => (k x).mono h)⟩

def step (c : X → Req H (Y ⊕ X)) : Post H Y →o Post H X →o Post H X where
  toFun Q :=
    { toFun I := fun x => c x (Sum.elim Q I)
      monotone' := fun _ _ h x => (c x).mono (fun z => by cases z <;> first | rfl | apply h) }
  monotone' := fun _ _ h _ x => (c x).mono (fun z => by cases z <;> first | rfl | apply h)

/-- The largest inductive invariant is available as a predicate in the meta-logic. -/
def loop (c : X → Req H (Y ⊕ X)) (x : X) : Req H Y :=
  ⟨fun Q => (step c Q).gfp x, fun _ _ h => OrderHom.gfp.mono ((step c).mono h) x⟩

end Req
end Silmaril.SSA.AssertionPowerset
