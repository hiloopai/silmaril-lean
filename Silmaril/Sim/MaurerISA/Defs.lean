module

public import Silmaril.Semantics.MaurerMachine.Defs

/-! Two Maurer presentations of an ISA with a deterministic retirement rule. -/

@[expose] public section

namespace Silmaril.Sim.MaurerISA

open Silmaril.Semantics.MaurerMachine

variable {α σ ω : Type}

/-- A terminal observation keeps the pre-state as well as the complete ISA outcome.
In particular, an outcome carrying a post-return state retains it. -/
inductive Config (σ ω : Type) where
  | live (state : σ)
  | halt (before : σ) (outcome : ω)

def Config.live? : Config σ ω → Option σ
  | .live s => some s
  | .halt .. => none

/-- Only a retirement continues. A stop or fault is absorbing. -/
def advance (next : ω → Option σ) (exec : σ → ω) : Config σ ω → Config σ ω
  | .live s =>
    let o := exec s
    match next o with
    | some t => .live t
    | none => .halt s o
  | .halt s o => .halt s o

/-- Address false holds the complete configuration. Address true holds the reply.
Allow both bits independently of the configuration to ensure splice closure. -/
def memories (σ ω : Type) : Set (Bool → Config σ ω ⊕ Bool) :=
  {v | (v false).isLeft ∧ (v true).isRight}

abbrev Memory (σ ω : Type) := ↥(memories σ ω)

def pack (c : Config σ ω) (b : Bool) : Memory σ ω :=
  ⟨fun i => if i then .inr b else .inl c, rfl, rfl⟩

def read (v : Memory σ ω) : Config σ ω := (v.val false).getLeft v.property.1

def bit (v : Memory σ ω) : Bool := (v.val true).getRight v.property.2

/-- Canonical memory. The reply answers whether execution can continue. -/
def store (c : Config σ ω) : Memory σ ω := pack c c.live?.isSome

def update (step : α → Config σ ω → Config σ ω) (a : α) (v : Memory σ ω) :
    Memory σ ω :=
  store (step a (read v))

/-- Operations are extensional functions. Aliases in the action alphabet are allowed. -/
def computer (step : α → Config σ ω → Config σ ω) : Computer where
  M := Bool
  B := Config σ ω ⊕ Bool
  S := memories σ ω
  O := Set.range (update step)
  base_nontrivial := ⟨⟨.inr false, .inr true, by simp⟩⟩
  splice s t v h :=
    ⟨(h false).elim (fun e => e.symm ▸ s.property.1) (fun e => e.symm ▸ t.property.1),
     (h true).elim (fun e => e.symm ▸ s.property.2) (fun e => e.symm ▸ t.property.2)⟩
  finiteDiff _ _ := Set.toFinite _

def machine (step : α → Config σ ω → Config σ ω) : Machine where
  computer := computer step
  memory_nonempty := ⟨false⟩
  A := α
  interp a := (⟨update step a, a, rfl⟩, true)
  encode := Sum.inr
  encode_injective := fun _ _ h => Sum.inr.inj h
  reply_valid _ s := ⟨bit s, (Sum.inr_getRight _ s.property.2).symm⟩

/-- The fetch premise refers to the current state, including current memory. -/
structure Bridge (α σ ω : Type) where
  next : ω → Option σ
  exec : α → σ → ω
  tick : σ → ω
  fetched : α → σ → Prop
  agrees : ∀ a s, fetched a s → tick s = exec a s

namespace Bridge

variable (D : Bridge α σ ω)

def step (a : α) := advance D.next (D.exec a)

def clock (_ : Unit) := advance D.next D.tick

/-- Feed decoded instructions in list order. -/
def decoded := machine D.step

/-- Each unit action performs one actual PC-driven fetch/decode/execute step. -/
def clocked := machine D.clock

/-- The supplied word follows the actual fetches up to and including the
first non-retiring instruction. No fetch is required after termination. -/
def Fetches : List α → Config σ ω → Prop
  | [], _ => True
  | _ :: _, .halt .. => True
  | a :: w, .live s => D.fetched a s ∧ Fetches w (D.step a (.live s))

end Bridge
end Silmaril.Sim.MaurerISA
