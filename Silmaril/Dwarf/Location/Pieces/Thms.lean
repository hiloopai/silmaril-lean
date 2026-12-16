module

public import Silmaril.Dwarf.Location.Pieces.Defs
public import Silmaril.Dwarf.Location.Control.Thms
public import Silmaril.Dwarf.Location.ByteLists.Thms
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Proofs.Dwarf.Location.Pieces.Observation
import Silmaril.Proofs.Dwarf.Location.Pieces.Model
import Silmaril.Proofs.Dwarf.Location.Pieces.Decode
import Silmaril.Proofs.Dwarf.Location.Pieces.Selection

/-! # DWARF composite locations and independent allocation checks -/

public section

namespace Silmaril.Dwarf.Location.Pieces

open Wire (Cursor)

/-- For width-bounded pieces, reconstruction agrees exactly with digit projection. -/
theorem assemble_iff (ps : List Part) (x : Nat) (h : ∀ p ∈ ps, Fits p) :
    assemble ps = some x ↔ Digits ps x :=
  Proofs.Dwarf.Location.Pieces.assemble_iff ps x h

/-- An observed value fits the declared fragment width. -/
theorem piece_fits (piece : Piece) (m : Machine) (fb : Option Nat) (p : Part)
    (h : piece.read m fb = .ok p) : Fits p :=
  Proofs.Dwarf.Location.Pieces.piece_fits piece m fb p h

/-- Every successful ordinary read admits the independent bit-field specification. -/
theorem matches_iff (d : Description) (m : Machine) (fb : Option Nat)
    (e : Expected) (ps : List Part) (h : d.read m fb e.bits = .ok ps) :
    e.Matches ps ↔ Agrees e ps :=
  Proofs.Dwarf.Location.Pieces.matches_iff d m fb e ps h

/-- A computed simple location requires a terminating execution in the given snapshot. -/
theorem recover_iff (m : Machine) (fb : Option Nat) (fuel : Nat) (src : Source) (s : Simple) :
    recover m fb fuel src = .ok s ↔ Denotes m fb fuel src s :=
  Proofs.Dwarf.Location.Pieces.recover_iff m fb fuel src s

/-- Materialization preserves the order, widths and offsets of all fragments. -/
theorem describe_iff (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat) (d : Description) :
    describe l m fb fuel = .ok d ↔ Describes l m fb fuel d :=
  Proofs.Dwarf.Location.Pieces.describe_iff l m fb fuel d

/-- Piece delimiters follow whole instructions and each program tiles its subblock. -/
theorem readLocal_spec (ctx : Context) (c : Cursor) (l : Local) (h : readLocal ctx c = .ok l) :
    Parsed ctx c l :=
  Proofs.Dwarf.Location.Pieces.readLocal_spec ctx c l h

/-- Select all bounded copies or use the default only when no copy applies. -/
theorem select_iff (ls : Locals) (pc : Nat) (c : Cursor) :
    c ∈ ls.select pc ↔ ls.Applies pc c :=
  Proofs.Dwarf.Location.Pieces.select_iff ls pc c

/-- Every active frame and local agrees with independent state at this PC. -/
theorem checkAtPC_sound (ls : Locals) (frames : Locations) (scope : List Span) (m : Machine)
    (base fuel : Nat) (e : Expected) (h : checkAtPC ls frames scope m base fuel e = .ok true) :
    AtPC ls frames scope m base fuel e :=
  Proofs.Dwarf.Location.Pieces.checkAtPC_sound ls frames scope m base fuel e h

/-- Verify every projected bit field and, when requested, the physical layout. -/
theorem check_iff (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat) (e : Expected) :
    check l m fb fuel e = .ok true ↔ TrueWithin l m fb fuel e :=
  Proofs.Dwarf.Location.Pieces.check_iff l m fb fuel e

/-- A fragment reads exactly the matching register, memory, value or hole. -/
theorem obtains_iff (f : Piece) (m : Machine) (fb : Option Nat) (p : Part) :
    f.read m fb = .ok p ↔ Obtains m fb f p :=
  Proofs.Dwarf.Location.Pieces.obtains_iff f m fb p

/-- Cover all object bits with independently specified slices in address order. -/
theorem observes_iff (d : Description) (m : Machine) (fb : Option Nat) (bits : Nat)
    (ps : List Part) : d.read m fb bits = .ok ps ↔ Observes d m fb bits ps :=
  Proofs.Dwarf.Location.Pieces.observes_iff d m fb bits ps

/-- Read and cast the generic result according to integer signedness and width. -/
theorem suffix_iff (s : Suffix) (m : Machine) (fb : Option Nat) (x y : Nat) :
    (s.term x).eval m fb = .ok y ↔ s.Rel m x y :=
  Proofs.Dwarf.Location.Pieces.suffix_iff s m fb x y

/-- The local blocks and fallback originate at a checked list boundary. -/
theorem readList_spec (ctx : Context) (src : Cursor) (ref : ListRef) (initial : Option Nat)
    (ls : Locals) (h : readList ctx src ref initial = .ok ls) :
    FromList ctx src ref initial ls := by
  simp only [readList, Proofs.Dwarf.Location.Pieces.bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨l, hl, bs, hb, rfl⟩ := h
  exact ⟨rfl, l, ByteLists.lookup_spec _ _ _ _ hl, (ByteLists.rows_iff ..).mp hb, rfl⟩

/-- Sufficient verification rule for a compiler invariant. The client must
establish the check on every reachable live state. -/
theorem list_corresponds {State : Type} (live : State → Prop) (machine : State → Machine)
    (base : State → Nat) (expected : State → Expected) (scope : List Span)
    (frames : Locations) (ls : Locals) (fuel : Nat) (ctx : Context) (src : Cursor)
    (ref : ListRef) (initial : Option Nat) (read : readList ctx src ref initial = .ok ls)
    (h : ∀ s, live s → checkAtPC ls frames scope (machine s) (base s) fuel (expected s) = .ok true) :
    FromList ctx src ref initial ls ∧ Corresponds live machine base expected scope frames ls fuel :=
  ⟨readList_spec _ _ _ _ _ read, fun s hs => checkAtPC_sound _ _ _ _ _ _ _ (h s hs)⟩

end Silmaril.Dwarf.Location.Pieces
