module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# Typed SSA observation of Sail schedules

The underlying λ_iter calculus and relational model are by Neel Krishnaswami.
The dialect below is a Silmaril adapter. Each command has its own packet
sort. Issuing a command does not constrain its reply. A subsequent partial
test filters by the observed reply and event.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect

open _root_.SSA Institution

variable {I : Interface.{0, 0}} {T E : Type}

inductive Op (I : Interface.{0, 0}) (T E : Type) where
  | issue (t : T) (c : I.Cmd)
  | test (c : I.Cmd) (r : I.Reply c) (e : E)
  | env

abbrev stateTy : Ty (Option I.Cmd) := .base none
abbrev packetTy (c : I.Cmd) : Ty (Option I.Cmd) := .base (some c)

abbrev sig (I : Interface.{0, 0}) (T E : Type) : Sig where
  Base := Option I.Cmd
  POp := Empty
  EOp := Op I T E
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc := fun | .test c .. => packetTy c | _ => stateTy
  etrg := fun | .issue _ c => packetTy c | _ => stateTy

def interp (M : Extension.Model I T E) : Interp (sig I T E) TypeModel.rel where
  base := fun | none => M.State | some c => I.Reply c × E × M.State
  pop p := nomatch p
  eop
    | .issue t c => fun s => {p : I.Reply c × E × M.State | M.handle t c p.1 p.2.1 s p.2.2}
    | .test _ r e => fun p => {u | p = (r, e, u)}
    | .env => fun s => {u | M.env s u}

variable {Γ : Ctx (sig I T E)}

abbrev Block (Γ : Ctx (sig I T E)) := Tm (sig I T E) .imp (stateTy :: Γ) stateTy

/-- The newest SSA variable is the predecessor state. -/
def step : Letter I T E → Block Γ
  | .call t c r e => .eop (S := sig I T E) (.test c r e) (.eop (S := sig I T E) (.issue t c) (.var .z))
  | .env => .eop (S := sig I T E) .env (.var .z)

/-- Fresh let-bound states are passed linearly by this translation. -/
def compile {Γ : Ctx (sig I T E)} : List (Letter I T E) → Block Γ
  | [] => .var .z
  | a :: w => .let_ (step a) (compile (Γ := stateTy :: Γ) w)

def runs (M : Extension.Model I T E) (b : Block Γ)
    (γ : (interp M).ctx Γ) (s u : M.State) : Prop :=
  u ∈ ((interp M).interp b (γ, s) : Set M.State)

def valid (M : Extension.Model I T E) (p : Sentence I T E) : Prop :=
  ∀ s u, runs M (compile (Γ := []) p.premise) PUnit.unit s u →
    ∃ w ∈ p.conclusions, runs M (compile (Γ := []) w) PUnit.unit s u

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect
