module

public import Silmaril.Machine.BPF.Translation.Defs

/-! One symbolic operation with two read modes. Its tags are operands of
this model ABI. There is no designated Linux helper number. -/

@[expose] public section
namespace Silmaril.Machine.BPF.PlatformTranslation
open ISA (Imm SmallSize)
variable {H K σ : Type}

inductive Read where
  | packet (size : SmallSize)
  | absolute (size : SmallSize)
  deriving DecidableEq, Repr

def Read.tag : Read → Imm
  | .packet .b => 0
  | .packet .h => 1
  | .packet .w => 2
  | .absolute .b => 3
  | .absolute .h => 4
  | .absolute .w => 5

def Read.ofTag? (v : Extended.Word) : Option Read :=
  match v.toNat with
  | 0 => some (.packet .b)
  | 1 => some (.packet .h)
  | 2 => some (.packet .w)
  | 3 => some (.absolute .b)
  | 4 => some (.absolute .h)
  | 5 => some (.absolute .w)
  | _ => none

/-- R1 is an effective 32-bit offset, R2 the read tag. Absolute mode
also takes A, X and the classic instruction index in R3, R4 and R5.
Neither mode has access to the program or the classic scratch store. -/
def read? (e : Classic.Env) (args : Fin 5 → Option Extended.Word) :
    Option (Except Classic.Halt Imm) := do
  let k := (← args 0).setWidth 32
  match ← Read.ofTag? (← args 1) with
  | .packet size => return Classic.packetLoad e size k
  | .absolute size =>
    let a := (← args 2).setWidth 32
    let x := (← args 3).setWidth 32
    let pc := (← args 4).toNat
    return Classic.absLoad e { a, x, pc } size k

/-- The VM can terminate a filter on a failed read. In particular a
missing device returns the incoming A for IFINDEX and HATYPE. -/
def reply (e : Classic.Env) (args : Fin 5 → Option Extended.Word)
    (world : Extended.World σ) : Extended.Reply σ :=
  match read? e args with
  | none => .fail (.rejected .external)
  | some (.ok v) => .returned (v.setWidth 64) world
  | some (.error h) => .terminate (h.value.setWidth 64) world

/-- Only the identifier chosen by the caller is constrained. -/
def HostContract (reader : H) (e : Classic.Env) (d : Extended.Driver H K σ) : Prop :=
  ∀ n req, req.target = .inl reader → d n req = reply e req.args req.world

/-- An executable interpretation of the single symbolic operation. -/
def host (e : Classic.Env) : Extended.Driver Unit Empty σ :=
  fun _ req => reply e req.args req.world

/-- Reference driver after relocation. Other identifiers retain their
original interpretation. -/
def install [DecidableEq H] (reader : H) (e : Classic.Env) (fallback : Extended.Driver H K σ) :
    Extended.Driver H K σ := fun n req =>
  match req.target with
  | .inl id => if id = reader then reply e req.args req.world else fallback n req
  | .inr _ => fallback n req

end Silmaril.Machine.BPF.PlatformTranslation
