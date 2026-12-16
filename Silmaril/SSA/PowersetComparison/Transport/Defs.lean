module

public import Silmaril.SSA.AssertionPowerset.Equations.Thms

/-! Neel Krishnaswami's powerset calculus. Replace the action implementations
while retaining the full predicate logic. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison

open _root_.SSA AssertionPowerset

variable {S : Sig} {H : Type} [SepAlg H] (C : Spec H S)

/-- A choice of behaviours for the same operation types and pure interpretation. -/
abbrev Actions := (f : S.EOp) → C.impl.ty (S.esrc f) → Beh H (C.impl.ty (S.etrg f))

/-- Only the operational part of the model changes. -/
@[reducible] noncomputable def replace (a : Actions C) : Spec H S where
  impl := { C.impl with eop := a }
  contract := C.contract

variable {C} (a : Actions C) {L : S.LTy}

/-- Copy an immutable environment, keeping the type interpretation fixed. -/
def env : {Γ : Ctx S} → C.Env Γ → (replace C a).Env Γ
  | [], γ => γ
  | _ :: _, γ => (env γ.1, γ.2)

/-- Reinterpret syntax at exactly the same input. -/
def point (p : C.Point L) : (replace C a).Point L :=
  ⟨p.t, env a p.γ, p.x⟩

/-- The same schema instances in the new model. -/
def transport (G : C.Schemas) : (replace C a).Schemas :=
  fun p q U => ∃ p' q', G p' q' U ∧ point a p' = p ∧ point a q' = q

end Silmaril.SSA.PowersetComparison
