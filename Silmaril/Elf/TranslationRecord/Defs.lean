module

public import Silmaril.Formats.Dasl.TranslationRecord.Defs
public import Silmaril.X86.PureLeaf.Contract.Defs
public import Silmaril.X86.BufferLeaf.Defs

@[expose] public section

namespace Silmaril.Elf.TranslationRecord

open Silmaril.Formats.Dasl.TranslationRecord
open Silmaril.Formats.Dasl.CallGraph (Provenance)
open Silmaril.X86

def Target : Kind → Type
  | .pure => PureLeaf.Program
  | .buffer => BufferLeaf.Rule

/-- The consumer supplies its typed accumulator program catalog. Buffer references
select the existing big-endian recipes. -/
def resolve (programs : String → Option PureLeaf.Program) : (kind : Kind) → String → Option (Target kind)
  | .pure, ref => programs ref
  | .buffer, "be-get4/v1" => some .get4
  | .buffer, "be-put4/v1" => some .put4
  | .buffer, _ => none

def modelId : String := "x86-ext-sequential-first-return/v1"

def pureProfile (takesI32 : Bool) : Profile :=
  ⟨"x86-64", "pure-accumulator/v1", if takesI32 then "i32->i32" else "()->i32",
    "sysv64", "no-imports/v1", "eax-flags-ret-slot/v1"⟩

def bufferProfile : BufferLeaf.Rule → Profile
  | .get4 => ⟨"x86-64", "buffer-recipe/v1", "ptr->u32", "sysv64", "no-imports/v1", "read4-ret-slot/v1"⟩
  | .put4 => ⟨"x86-64", "buffer-recipe/v1", "ptr,u32->void", "sysv64", "no-imports/v1", "write4-ret-slot/v1"⟩

def code (d : Decl) : List Byte := d.sourceBytes.map (fun b => BitVec.ofNat 8 b.toNat)

def pureObject (d : Decl) : PureLeaf.FunctionObject :=
  ⟨⟨d.extent.va.toNat, code d⟩, 0, .sysv64, []⟩

def readsArg : PureLeaf.Op → Bool
  | .set (.addArg _) => true
  | _ => false

def PureRelates (d : Decl) (program : PureLeaf.Program) : Prop :=
  (d.profile = pureProfile true ∨
    d.profile = pureProfile false ∧ program.ops.any readsArg = false) ∧
    PureLeaf.check (pureObject d) program = true

def BufferRelates (d : Decl) (rule : BufferLeaf.Rule) : Prop :=
  d.profile = bufferProfile rule ∧ code d = rule.bytes

def Relates (d : Decl) : Target d.kind → Prop :=
  match d.kind with
  | .pure => PureRelates d
  | .buffer => BufferRelates d

def decides (d : Decl) (target : Target d.kind) : Decidable (Relates d target) :=
  match d, target with
  | ⟨_, .pure, _, _, _, _⟩, _ => inferInstanceAs (Decidable ((_ ∨ _ ∧ _) ∧ _))
  | ⟨_, .buffer, _, _, _, _⟩, _ => inferInstanceAs (Decidable (_ ∧ _))

def checker (programs : String → Option PureLeaf.Program) : BodyChecker :=
  ⟨Target, resolve programs, Relates, decides⟩

structure Invocation where
  bias : Word
  initial : MState
  exit : Word

def Invocation.entry (i : Invocation) (d : Decl) : Word :=
  i.bias + BitVec.ofNat 64 d.extent.va.toNat

/-- Code mapping and the return frame for each invocation. The buffer
observation additionally exposes its data access premises. -/
def RuntimeReady (i : Invocation) (d : Decl) : Prop :=
  match d.kind with
  | .pure => PureLeaf.EntryMapped (pureObject d) i.bias.toNat i.initial ∧ PureLeaf.CallReady i.initial i.exit
  | .buffer =>
    (i.entry d).toNat = i.bias.toNat + d.extent.va.toNat ∧
    Ext.Loaded i.initial.memory (i.entry d) (code d) ∧ BufferLeaf.Entry i.initial (i.entry d) i.exit

def Observes (i : Invocation) (d : Decl) : Target d.kind → Prop :=
  match d.kind with
  | .pure => fun p =>
    PureLeaf.FirstReturn i.exit (i.initial.core.read .rsp).toNat p.ops.length i.initial
      (p.final i.initial i.exit)
  | .buffer => fun rule => BufferLeaf.Effect rule (i.entry d) (code d) i.initial i.exit

def semantics (programs : String → Option PureLeaf.Program) (invoke : Decl → Invocation)
    (model : Prop) (bound : Provenance → Decl → Prop) (required : Decl → Prop) :
    Semantics (checker programs) where
  Model := model
  Bound := bound
  Required := required
  Memory d := RuntimeReady (invoke d) d
  Observes d := Observes (invoke d) d

end Silmaril.Elf.TranslationRecord
