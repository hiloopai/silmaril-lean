module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Defs

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
open Vex

abbrev Rel := Guest → Codec.Regs → Prop

/-- Same caller (including event trace), related registers, or matching projected faults. -/
def Result (R : Rel) : Except Fault (Guest × Codec.State) →
    Except Codec.Fault (Codec.Regs × Codec.State) → Prop
  | .ok (g,s), .ok (r,t) => R g r ∧ s = t
  | .error e, .error d => fault e = d
  | _, _ => False

def vstep (bs : List Raw.Block) (l : Codec.Layout) (pc : Nat) (g : Guest) (s : Codec.State) : Except Fault Flow :=
  match bs.find? (·.address == pc) with
  | none => .error (.badPC pc)
  | some b => execBlock .withMemory l b g s

def cstep (is : List Codec.Instr) (l : Codec.Layout) (pc : Nat) (r : Codec.Regs) (s : Codec.State) : Except Codec.Fault Codec.Flow :=
  match is.find? (·.pc == pc) with
  | none => .error .badPC
  | some i => i.step l r s

/-- Exactly k instruction attempts, stopping on the final attempt only. -/
inductive Path (is : List Codec.Instr) (l : Codec.Layout) :
    Nat → Nat → Codec.Regs → Codec.State → Except Codec.Fault Codec.Flow → Prop where
  | one : Path is l 1 pc r s (cstep is l pc r s)
  | more : cstep is l pc r s = .ok (.next q t u) →
      Path is l k q t u out → Path is l (k+1) pc r s out

def Matches (R : Rel) : Except Fault Flow → Except Codec.Fault Codec.Flow → Prop
  | .ok (.next p g s), .ok (.next q r t) => p = q ∧ R g r ∧ s = t
  | .ok (.done g s), .ok (.done r t) => R g r ∧ s = t
  | .error e, .error d => fault e = d
  | _, _ => False

/-- Boundary PCs may exclude internal packet addresses. Next steps must re-enter the boundary. -/
def Boundary (B : Nat → Prop) : Except Fault Flow → Prop
  | .ok (.next p ..) => B p
  | _ => True

def Macro (B : Nat → Prop) (R : Rel) (limit : Nat)
    (bs : List Raw.Block) (is : List Codec.Instr) (l : Codec.Layout) : Prop :=
  ∀ pc g r s, B pc → R g r →
    ∃ k out, 0 < k ∧ k ≤ limit ∧ Path is l k pc r s out ∧
      Boundary B (vstep bs l pc g s) ∧ Matches R (vstep bs l pc g s) out

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
