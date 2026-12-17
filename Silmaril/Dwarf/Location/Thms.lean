module

public import Silmaril.Dwarf.Location.Pieces.Thms
public import Silmaril.Dwarf.Location.Defs
public import Silmaril.Dwarf.Location.ByteLists.Thms
public import Silmaril.Dwarf.Location.RangeLists.Thms
public import Silmaril.Dwarf.Location.GnuViews.Thms
public import Silmaril.Dwarf.Location.GnuClient.Thms
import Silmaril.Proofs.Dwarf.Location.Evaluation
import Silmaril.Proofs.Dwarf.Location.Correspondence
import Silmaril.Proofs.Dwarf.Location.Selection
import Silmaril.Proofs.Dwarf.Location.Ranges
import Silmaril.Proofs.Dwarf.Location.Sections
import Silmaril.Proofs.Dwarf.Location.Locations
import Silmaril.Proofs.Dwarf.Location.Scalar

/-! # Verification of DWARF location claims against independent machine states -/

public section

namespace Silmaril.Dwarf.Location

/-- Every byte of a successful little-endian read was present, in bounds and has the indicated digit. -/
theorem load_spec (m : Machine) (addr n x : Nat) (h : m.load addr n = .ok x) :
    x < 256 ^ n ∧ ∀ i < n, addr + i < m.size.modulus ∧
      ∃ b, m.mem (addr + i) = some b ∧ (x / 256 ^ i) % 256 = b.toNat :=
  Proofs.Dwarf.Location.load_spec m addr n x h

/-- Successful evaluation respects the type index, including after a conversion. -/
theorem eval_lt (m : Machine) (fb : Option Nat) {ty : Ty} (e : Expr ty) (x : Nat)
    (h : e.eval m fb = .ok x) : x < (ty.size m.size).modulus :=
  Proofs.Dwarf.Location.eval_lt m fb e x h

/-- Exact local correspondence, with an optional physical layout check. -/
theorem verify_iff (d : Description) (m : Machine) (fb : Option Nat) (e : Expected) :
    verify d m fb e = .ok true ↔ LocalTrue d m fb e :=
  Proofs.Dwarf.Location.verify_iff d m fb e

/-- Accept only when both the frame address and the local observation agree. -/
theorem verifyFrameLocal_iff (frame d : Description) (m : Machine) (base : Nat)
    (e : Expected) :
    verifyFrameLocal frame d m base e = .ok true ↔ FrameLocalTrue frame d m base e :=
  Proofs.Dwarf.Location.verifyFrameLocal_iff frame d m base e

/-- One unavailable part prevents reconstruction, even if every other part is known. -/
theorem hole_unavailable (parts : List Part) (p : Part)
    (hp : p ∈ parts) (hole : p.value = none) : assemble parts = none :=
  Proofs.Dwarf.Location.hole_unavailable parts p hp hole

/-- Verify a spill from the independent frame, allocation and memory facts. -/
theorem frameSlot_true (frame : Description) (m : Machine) (base addr bits x : Nat)
    (offset : Int) (hf : frame.frameBase m = .ok base)
    (hb : base < m.size.modulus) (ha : m.size.wrap ((base : Int) + offset) = addr)
    (hw : 0 < bits ∧ bits ≤ maxBits)
    (hm : m.load addr ((bits + 7) / 8) = .ok x) :
    FrameLocalTrue frame (frameSlot offset) m base
      ⟨bits, x % 2 ^ bits, some [⟨.memory addr, bits, 0⟩]⟩ :=
  Proofs.Dwarf.Location.frameSlot_true frame m base addr bits x offset hf hb ha hw hm

/-- Find all simultaneous locations and apply a default only in gaps. -/
theorem mem_select_iff (ls : Locations) (pc : Nat) (d : Description) :
    d ∈ ls.select pc ↔ ls.Applies pc d :=
  Proofs.Dwarf.Location.mem_select_iff ls pc d

/-- Success requires a valid PC in scope and a nonempty set of truthful copies. -/
theorem verifyAtPC_iff (scope : List Span) (ls : Locations) (m : Machine)
    (fb : Option Nat) (e : Expected) :
    verifyAtPC scope ls m fb e = .ok true ↔ AtPCTrue scope ls m fb e :=
  Proofs.Dwarf.Location.verifyAtPC_iff scope ls m fb e

/-- Jointly check all applicable frame and local descriptions at the same PC. -/
theorem plan_check_iff (p : Plan) (scope : List Span) (m : Machine) (base : Nat)
    (e : Expected) :
    p.check scope m base e = .ok true ↔ p.TrueAt scope m base e :=
  Proofs.Dwarf.Location.plan_check_iff p scope m base e

/-- A pointwise verification rule for a client's reachable-state invariant. -/
theorem corresponds_iff {State : Type} (live : State → Prop) (machine : State → Machine)
    (base : State → Nat) (expected : State → Expected) (scope : List Span) (p : Plan) :
    Corresponds live machine base expected scope p ↔
      ∀ s, live s → p.check scope (machine s) (base s) (expected s) = .ok true := by
  simp only [Corresponds, plan_check_iff]

/-- Checking adjacency after sorting is equivalent to pairwise disjointness for valid spans. -/
theorem validRanges_iff (size : Size) (rs : List Span) :
    validRanges size rs = true ↔ ValidRanges size rs :=
  Proofs.Dwarf.Location.validRanges_iff size rs

/-- Finite endpoint comparison decides exact PC coverage against an independent IR scope. -/
theorem sameScope_iff (reported actual : List Span) :
    sameScope reported actual = true ↔ SameScope reported actual :=
  Proofs.Dwarf.Location.sameScope_iff reported actual

/-- The indexed address has the exact digits of its bounded slot. -/
theorem addressAt_spec (size : Size) (entries : Wire.Cursor) (i x : Nat)
    (h : addressAt size entries i = some x) :
    ∃ c rest, c.data = entries.data ∧ c.limit = entries.limit ∧
      c.pos = entries.pos + i * size.bytes ∧ Wire.Field .little size.bytes c x rest :=
  Proofs.Dwarf.Location.addressAt_spec size entries i x h

/-- A successful list reference stays in the payload and uses the specified offset or slot. -/
theorem resolve_spec (t : Table) (ref : ListRef) (out : Wire.Cursor)
    (h : t.resolve ref = .ok out) :
    out.data = t.lists.data ∧ out.limit = t.lists.limit ∧
      t.lists.pos ≤ out.pos ∧ out.pos < t.lists.limit ∧ t.Targets ref out.pos :=
  Proofs.Dwarf.Location.resolve_spec t ref out h

/-- Decoding a range list gives nonempty, in-bounds, pairwise disjoint spans. -/
theorem decodeRanges_valid (ctx : Context) (sectionBytes : Wire.Cursor) (ref : ListRef)
    (initial : Option Nat) (rs : List Span)
    (h : decodeRanges ctx sectionBytes ref initial = .ok rs) : ValidRanges ctx.size rs :=
  Proofs.Dwarf.Location.decodeRanges_valid ctx sectionBytes ref initial rs h

/-- Lowering preserves CU width and resolves both attributes in the same context. -/
theorem decodePlan_iff (ctx : Context) (initial : Option Nat) (frame localClaim : Claim)
    (p : Plan) :
    decodePlan ctx initial frame localClaim = .ok p ↔
      ctx.size = p.size ∧ frame.resolve ctx initial = .ok p.frames ∧
      localClaim.resolve ctx initial = .ok p.locals :=
  Proofs.Dwarf.Location.decodePlan_iff ctx initial frame localClaim p

/-- Every retained location entry is nonempty and stays in the address space. -/
theorem decodeLocations_valid (ctx : Context) (sectionBytes : Wire.Cursor) (ref : ListRef)
    (initial : Option Nat) (ls : Locations)
    (h : decodeLocations ctx sectionBytes ref initial = .ok ls) : ValidLocations ctx.size ls :=
  Proofs.Dwarf.Location.decodeLocations_valid ctx sectionBytes ref initial ls h

/-- The Frame entry point succeeds only with an unsigned result at the requested width. -/
theorem evalScalar_lt (width : Nat) (reg load : Nat → Option Nat) (initial : Option Nat)
    (bytes : List UInt8) (x : Nat) (h : evalScalar width reg load initial bytes = .ok x) :
    (width = 4 ∨ width = 8) ∧ x < 2 ^ (8 * width) :=
  Proofs.Dwarf.Location.evalScalar_lt width reg load initial bytes x h

/-- Both packed references and independent frame and local observations are verified. -/
theorem ByteLists.plan_verified (ctx : Context) (src : Wire.Cursor) (fr lr : ListRef)
    (initial : Option Nat) (p : Plan) (scope : List Span) (m : Machine) (base : Nat)
    (e : Expected) (width : p.size = ctx.size)
    (hf : ByteLists.decode ctx src fr initial = .ok p.frames)
    (hl : ByteLists.decode ctx src lr initial = .ok p.locals)
    (hc : p.check scope m base e = .ok true) :
    ByteLists.LocationsFrom ctx src fr initial p.frames ∧
      ByteLists.LocationsFrom ctx src lr initial p.locals ∧ ctx.size = m.size ∧
      p.TrueAt scope m base e := by
  have ok := (plan_check_iff ..).mp hc
  exact ⟨ByteLists.decode_spec _ _ _ _ _ hf, ByteLists.decode_spec _ _ _ _ _ hl,
    width.symm.trans ok.1, ok⟩

end Silmaril.Dwarf.Location
