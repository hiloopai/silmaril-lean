module

public import Silmaril.SSA.HandlerChains.Walk.Defs
public import Silmaril.SSA.RecordDerivations.Defs
public import Silmaril.SSA.TypedCompleteness.Existing.Defs

/-! # Which senders and outer label proofs admit the binary construction?

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

@[expose] public noncomputable section

namespace SSA.HandlerChains
open Ref SSA.Std Nom BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A B : sig.Ty} {l : sig.LTy}
local notation "I" => model N

open Silmaril.SSA.AssertionCompleteness (realize)
open TypedCompleteness.Existing (existing)

/-- Rule test for extracting stages along label equations.
The check stops at region equations and typings. -/
def StageRule : Rule → Prop
  | .andBeta1 | .andBeta2 | .arrEta | .stoupBetaLab | .fixBeta | .fixUnique | .fixSim => False
  | _ => True

/-- At an inhale every name in an offered value or heap is supported by
the family itself. There may be many offers, or none. -/
def NoPrivate (U : Assn I (A :: Γ)) : Prop :=
  ∀ γ x w, w ∈ U.sat (γ, x) → supp (𝔸 := N) (x, w) ⊆ supp (U.fam γ)

/-- Finite control on existing cells, optionally preceded by visible
acquisitions. The last handler can use arbitrary code. -/
inductive Sender (N : Type) [DecidableEq N] [Infinite N] :
    {Γ : Ctx sig} → {l : sig.LTy} → RTm (model N) Γ l .reg → Prop
  | real {Γ : Ctx sig} {l : sig.LTy} {r : Reg sig Γ l} : existing r → Sender N (realize (model N) r)
  | inhale {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
      {U : Assn (model N) (A :: Γ)} {r : RTm (model N) (A :: Γ) l .reg} :
      NoPrivate U → Sender N r → Sender N (.inhale A U r)

/-- Check at least one endpoint at each jump. The side may change
between consecutive stages. -/
def Supported : {A : sig.Ty} → {bs : List sig.Ty} → Chain N Γ l A bs → Chain N Γ l A bs → Prop
  | _, [], _, _ => True
  | _, _ :: _, p, q => (Sender N p.1 ∨ Sender N q.1) ∧ Supported p.2 q.2

/-- Every semantic partial typing of this sender has a derivation. -/
def Complete (S : Specs I) (r : RTm I Γ l .reg) : Prop :=
  ∀ (L : LTyR I Γ l) P, TypReg L r P → D S (.reg .part L r P Fx.none)

/-- At each jump either sender suffices. There is no completeness
requirement on the final region or on transitivity intermediates. -/
def Anchors (S : Specs I) :
    {A : sig.Ty} → {bs : List sig.Ty} → Chain N Γ l A bs → Chain N Γ l A bs → Prop
  | _, [], _, _ => True
  | _, _ :: _, p, q => (Complete S p.1 ∨ Complete S q.1) ∧ Anchors S p.2 q.2

variable {bs : List sig.Ty}

/-- Run the left sender followed by the right handlers. The two
equations can use different typings for this jump. -/
def cross (p q : Chain N Γ l A (B :: bs)) : RTm I Γ l (.lab (.arr A)) :=
  .slet (label q.2) (.lam p.1)

/-- Extend the five standard contracts by taking only the region equations from T. -/
def extended (T : Specs I) : Specs I := { specs N with ax := T.ax }

end SSA.HandlerChains
