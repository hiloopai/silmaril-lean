module

public import Silmaril.SSA.PowersetComparison.Closure.Thms
public import Silmaril.SSA.AssertionIdeas.Embedding.Thms
public import Silmaril.SSA.AssertionIdeas.State.Thms

/-! The guarded interpretation proposed in Neel Krishnaswami's powerset
note, C1. Compare actual source label terms at every framed input. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison.Guarded

open _root_.SSA AssertionPowerset AssertionIdeas

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S) {Γ : Ctx S}

/-- Precondition on the translated input. A label takes its incoming
argument as the newest variable. -/
def atInput : (P : S.CTy) → C.Refine Γ P → Set (C.impl.ctx (P.ext Γ) × H)
  | .reg, U => {z | z.2 ∈ up (U (C.restore z.1) .unit)}
  | .lab _, U => {z | z.2 ∈ up (U (C.restore z.1.1) z.1.2)}

/-- Keep the primitive name even when two implementations coincide. -/
abbrev Ops (H : Type) (S : Sig) (X Y : Type) := S.EOp × (X → Beh H Y)

noncomputable def symbols : Abstract.Symbols (State.tests H) (Ops H S) S where
  base := C.impl.base
  pop := C.impl.pop
  eop f := .call (f, C.impl.eop f)

noncomputable def concrete (H : Type) (S : Sig) : Abstract.Model (State.tests H) (Ops H S) :=
  State.stateModel id fun p => p.2

/-- The same framed guard in the context of the combinator language. -/
noncomputable def test (P : S.CTy) (U : C.Refine Γ P) :
    (State.tests H).Pred ((symbols C).ctx (P.ext Γ)) :=
  (Abstract.ctx_eq (symbols C) (concrete H S) (P.ext Γ)).symm ▸ atInput C P U

end Silmaril.SSA.PowersetComparison.Guarded
