module

public import Silmaril.Machine.ArchFragment.X86.StateImage.FPU.Defs

/-! # XSAVE geometry given external component metadata -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.XSave

abbrev Mask := BitVec 64

/-- CPUID.(0Dh,id): EAX, EBX, ECX[1], ECX[0]. -/
structure Component where
  id : Nat
  size : Nat
  standard : Nat
  align64 : Bool := false
  supervisor : Bool := false
  deriving Repr, DecidableEq

def componentName (id : Nat) : String := "component" ++ toString id

inductive Form where
  | standard | compactUser | compactSupervisor
  deriving DecidableEq

def round64 (n : Nat) : Nat := (n + 63) / 64 * 64

def Component.start (c : Component) (form : Form) (cursor : Nat) : Nat :=
  if form = .standard then c.standard
  else if c.align64 then round64 cursor else cursor

def header : Layout :=
  ⟨1, fields 8 ["xfeatures", "xcomp_bv"] ++ [⟨"reserved", 48, .reserved⟩]⟩

def xregsPrefix : Layout := ⟨64, fields 512 ["i387"] ++ fields 64 ["header"]⟩

/-- Build from an ordered sequence, keeping every hole as an explicit field. -/
def place? (form : Form) (cursor : Nat) : List Component → Option (List Field)
  | [] => some []
  | c :: cs => do
    let start := c.start form cursor
    guard (cursor ≤ start && c.size > 0)
    let tail ← place? form (start + c.size) cs
    let body := { name := componentName c.id, size := c.size } :: tail
    if cursor == start then return body
    return ⟨"gap" ++ toString cursor, start - cursor, .unspecified⟩ :: body

/-- One descriptor per *allocated* extended component. The caller selects
the storage mask independently of XSTATE_BV. Unselected metadata is ignored. -/
def layout? (form : Form) (storage : Mask) (metadata : List Component) : Option Layout := do
  guard (!storage.getLsbD 63)
  let ids := ((List.range 63).drop 2).filter storage.getLsbD
  let selected ← ids.mapM fun id => do
    let [c] := metadata.filter (fun c => c.id == id) | none
    guard (!c.supervisor || form == .compactSupervisor)
    return c
  let ordered := if form == .standard then
    selected.mergeSort (fun a b => decide (a.standard ≤ b.standard)) else selected
  let fs ← place? form 576 ordered
  return ⟨64, xregsPrefix.fields ++ fs⟩

def compMask (form : Form) (storage : Mask) : Mask :=
  if form = .standard then 0 else storage ||| 0x8000000000000000

/-- A storage profile is supplied by the producer. Layout construction
does not establish processor support or legal enablement. -/
structure Profile where
  form : Form
  storage : Mask
  metadata : List Component
  pointers : FPU.Pointers := .flat64

def Profile.layout? (p : Profile) : Option Layout := XSave.layout? p.form p.storage p.metadata

/-- C objects in Linux v6.12. The 832-byte declarations stop at YMMH. -/
def userHeader : Layout := ⟨8, fields 8 ["xfeatures"] ++
  [⟨"reserved1", 16, .reserved⟩, ⟨"reserved2", 40, .reserved⟩]⟩

def userXstate : Layout := ⟨8, xregsPrefix.fields ++ fields 256 ["ymmh"]⟩
def signalXstate : Layout :=
  ⟨8, fields 512 ["fpstate"] ++ fields 64 ["xstate_hdr"] ++ fields 256 ["ymmh"]⟩

def swBytes : Layout := ⟨8, fields 4 ["magic1", "extended_size"] ++ fields 8 ["xfeatures"] ++
  fields 4 ["xstate_size"] ++ [⟨"padding", 28, .reserved⟩]⟩

def layoutRecord : Layout :=
  ⟨1, fields 4 ["type", "size", "offset"] ++ [⟨"flags", 4, .reserved⟩]⟩

def ymmHigh : Layout := ⟨1, fields 256 ["hi_ymm"]⟩
def bounds : Layout := ⟨1, fields 64 ["bndreg"]⟩
def boundsControl : Layout :=
  ⟨1, fields 16 ["bndcsr"] ++ [⟨"_tail", 48, .padding⟩]⟩
def opmasks : Layout := ⟨1, fields 64 ["opmask_reg"]⟩
def zmmHigh : Layout := ⟨1, fields 512 ["zmm_upper"]⟩
def high16 : Layout := ⟨1, fields 1024 ["hi16_zmm"]⟩
def pkruLayout : Layout := ⟨1, fields 4 ["pkru"] ++ [⟨"pad", 4, .padding⟩]⟩
def cetUser : Layout := ⟨8, fields 8 ["user_cet", "user_ssp"]⟩
def tileConfig : Layout := ⟨1, fields 64 ["tcfg"]⟩
def tile : Layout := ⟨1, fields 1024 ["tmm"]⟩

end Silmaril.Machine.ArchFragment.X86.StateImage.XSave
