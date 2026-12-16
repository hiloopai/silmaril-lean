module

public import Silmaril.Dwarf.Macros.Defs
import Silmaril.Proofs.Dwarf.Macros.Trace
import Silmaril.Proofs.Dwarf.Macros.Grammar
import Silmaril.Proofs.Dwarf.Macros.Directives
import Silmaril.Proofs.Dwarf.Macros.History
import Silmaril.Proofs.Dwarf.Macros.Operands

/-! # Import expansion and file-stack validation -/

public section
namespace Silmaril.Dwarf.Macros

/-- Every successful read has a complete byte derivation, and conversely. -/
theorem Rule.read_iff {α : Type} (g : Rule α) (c : Wire.Cursor) (x : α) (r : Wire.Cursor) :
    g.read c = .ok (x, r) ↔ g.Matches c x r :=
  Proofs.Dwarf.Macros.read_iff g c x r

/-- Whole-section equivalence, with no assumption of successful parsing. -/
theorem scanSection_iff (e : Wire.Endian) (p : Profile) (bs : ByteArray) (us : List Records) :
    scanSection e p bs = .ok us ↔ Encodes e p bs us :=
  Proofs.Dwarf.Macros.scanSection_iff e p bs us

theorem trace_iff (units : List MacroUnit) (root : Nat) (evs : List Event) :
    (∃ k, trace units root k = .ok evs) ↔ Expands units [.includeUnit root] evs :=
  Silmaril.Proofs.Dwarf.Macros.trace_iff units root evs

theorem balanced_iff (depth : Nat) (evs : List Event) :
    balanced depth evs = true ↔ Nested depth evs :=
  Silmaril.Proofs.Dwarf.Macros.balanced_iff depth evs

theorem validate_iff (actual expected : List Event) :
    validate actual expected = true ↔ Nested 0 actual ∧ actual = expected :=
  Silmaril.Proofs.Dwarf.Macros.validate_iff actual expected

/-- Standard and producer-specific spelling share the same state transitions. -/
theorem Directives.check_iff (mode : Directives.Spelling) (primary : Nat) (events : List Resolved)
    (script : List Directives.Action) (s : Directives.State) :
    Directives.check mode primary events script = some s ↔ Directives.Models mode primary events script s :=
  Proofs.Dwarf.Macros.check_iff mode primary events script s

/-- A name's last definition or removal determines its final value,
including effects inside headers that have since closed. -/
theorem Directives.lookup_lastWrite {primary : Nat} {s t : Directives.State}
    {script : List Directives.Action} (exec : Directives.Executes primary s script t)
    (name : Directives.Text) :
    t.lookup name = (Directives.lastWrite name script).getD (s.lookup name) :=
  Proofs.Dwarf.Macros.lookup_lastWrite exec name

variable {image : Line.Image} {c : Context} {obs : Line.Inputs} {start k : Nat}
  {split : Bool} {other : Option Line.Image}

/-- The CU and macro pointer belong to this image. Any supplementary
macro contributions come from the paired object. -/
theorem openObjects_sound (ok : openObjects image start split other = .ok c) :
    FromObjects image start split other c :=
  Proofs.Dwarf.Macros.openObjects_sound ok

/-- String operands retain evidence in the correct section and object. -/
theorem text_sound {home : Home} {peer : Option Peer} {owner : Bool} {op : Operand} {bs : Bytes}
    (ok : text home peer owner op = .ok bs) : OperandBytes home peer owner op bs :=
  Proofs.Dwarf.Macros.text_sound ok

/-- Every import has a unique unit boundary and every file has a witnessed compiler read. -/
theorem history_sound {h : Line.History} {evs : List Resolved}
    (w : Line.Witnessed h image c.home.source.cu.header.id obs)
    (ok : history c obs k = .ok evs) :
    Derives c h obs.invocation (c.home.macros.root.located false) evs :=
  Proofs.Dwarf.Macros.history_sound w ok

/-- With independent evidence for the compiler reads and actions, agreement
certifies the entire history, its provenance and the surviving definitions. -/
theorem checkHistory_sound {run : Compilation} {script : List Directives.Action}
    {mode : Directives.Spelling} {s : Directives.State}
    (objects : openObjects image start split other = .ok c)
    (files : Line.Witnessed run.files image c.home.source.cu.header.id obs)
    (actions : run.actions script) (ok : checkHistory c obs k script mode = .ok s) :
    Correct run image start split other c obs.invocation mode script s :=
  Proofs.Dwarf.Macros.checkHistory_sound objects files actions ok

end Silmaril.Dwarf.Macros
end
