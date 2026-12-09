module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs

@[expose] public section

/-! # Proposals a target module uses beyond WebAssembly 3.0

The Wax target covers WebAssembly 3.0 and the post-3.0 proposals below. Each proposal
needs its own validator or bridge track, and two of them must be switched on in the
reference compiler (`-X custom-descriptors`; the compact import section is an encoding
choice, `Encoding.importGroups`). `Module.proposals` computes, from the payload alone,
which proposals a module uses. A module that uses none is in the Core 3.0 subset that
the certified Silmaril stack can carry (track T7).

The branch-hinting and compilation-hints proposals live in `Metadata` and are not
listed: they never affect validation.
-/

namespace Silmaril.Wasm.Wax.Full.Target

inductive Proposal where
  /-- Shared memories and atomic instructions. -/
  | threads
  /-- Continuation types and `cont.*`, `suspend`, `resume*`, `switch`. -/
  | stackSwitching
  /-- `i64.add128`, `i64.sub128`, `i64.mul_wide_*`. -/
  | wideArithmetic
  /-- Exact heap types, `descriptor`/`describes`, the `*_desc` instructions, exact
  function imports. -/
  | customDescriptors
  /-- A memory with an explicit page size (written with the `0x08` limits flag). -/
  | customPageSizes
  /-- `try`/`catch`/`catch_all` (legacy exception handling). -/
  | legacyExceptions
  deriving Repr, DecidableEq, Inhabited

def Proposal.all : List Proposal :=
  [.threads, .stackSwitching, .wideArithmetic, .customDescriptors, .customPageSizes,
   .legacyExceptions]

def HeapType.proposals {ι : Type} : HeapType ι → List Proposal
  | .cont | .noCont => [.stackSwitching]
  | .exact _ => [.customDescriptors]
  | _ => []

def RefType.proposals {ι : Type} (r : RefType ι) : List Proposal := r.typ.proposals

def ValType.proposals {ι α : Type} : ValType ι α → List Proposal
  | .ref r => r.proposals
  | _ => []

def StorageType.proposals {ι α : Type} : StorageType ι α → List Proposal
  | .value v => v.proposals
  | .packed _ => []

def CompType.proposals {ι α : Type} : CompType ι α → List Proposal
  | .func f => f.params.toList.flatMap (·.2.proposals) ++ f.results.toList.flatMap (·.proposals)
  | .struct fs => fs.toList.flatMap (·.2.typ.proposals)
  | .array f => f.typ.proposals
  | .cont _ => [.stackSwitching]

def SubType.proposals {ι α : Type} (s : SubType ι α) : List Proposal :=
  s.typ.proposals ++
    (if s.descriptor.isSome || s.describes.isSome then [.customDescriptors] else [])

def Limits.proposals (l : Limits) : List Proposal :=
  (if l.shared then [.threads] else []) ++
    -- Any explicit page size, 64 KiB included: only the custom-page-sizes flag (`0x08`)
    -- can encode it, and the writer emits that flag whenever the size is given.
    (if l.pageSizeLog2.isSome then [.customPageSizes] else [])

def BlockType.proposals : Option (BlockType Spelling.binary) → List Proposal
  | some (.valType v) => v.proposals
  | _ => []

/-- The proposals an instruction itself uses (not its nested instructions). -/
def Instr.ownProposals : BInstr → List Proposal
  | .block _ t _ | .loop _ t _ | .if _ t _ _ | .tryTable _ t _ _ => BlockType.proposals t
  | .try _ t _ _ _ => .legacyExceptions :: BlockType.proposals t
  | .contNew _ | .contBind .. | .suspend _ | .resume .. | .resumeThrow ..
  | .resumeThrowRef .. | .switch .. => [.stackSwitching]
  | .add128 | .sub128 | .mulWide _ => [.wideArithmetic]
  | .atomic .. | .atomicFence => [.threads]
  | .brOnCastDescEq .. | .brOnCastDescEqFail .. | .refCastDescEq _ | .refGetDesc _
  | .structNewDesc _ | .structNewDefaultDesc _ => [.customDescriptors]
  | .brOnCast _ r₁ r₂ | .brOnCastFail _ r₁ r₂ => r₁.proposals ++ r₂.proposals
  | .refNull h => h.proposals
  | .refTest r | .refCast r => r.proposals
  | .select (some ts) => ts.flatMap (·.proposals)
  | _ => []

def exprProposals (e : List BInstr) : List Proposal :=
  (preorderList e).flatMap Instr.ownProposals

def ImportDesc.proposals : ImportDesc → List Proposal
  | .func exact _ => if exact then [.customDescriptors] else []
  | .table t => t.reftype.proposals
  | .memory l => l.proposals
  | .global g => g.typ.proposals
  | .tag _ => []

def SegmentMode.exprs : SegmentMode → List BInstr
  | .active _ off => off
  | _ => []

/-- Every proposal the payload uses, without repetition, in `Proposal.all` order. -/
def Module.proposals (m : Module) : List Proposal :=
  let used :=
    m.types.flatMap (fun g => g.toList.flatMap (·.2.proposals)) ++
    m.imports.flatMap (·.desc.proposals) ++
    m.tables.flatMap (fun t => t.type.reftype.proposals ++ (t.init.map exprProposals).getD []) ++
    m.memories.flatMap Limits.proposals ++
    m.globals.flatMap (fun g => g.type.typ.proposals ++ exprProposals g.init) ++
    m.elem.flatMap (fun e => e.type.proposals ++ e.init.flatMap exprProposals ++
      exprProposals e.mode.exprs) ++
    m.code.flatMap (fun c => c.locals.flatMap (·.proposals) ++ exprProposals c.body) ++
    m.data.flatMap (fun d => exprProposals d.mode.exprs)
  Proposal.all.filter (used.contains ·)

end Silmaril.Wasm.Wax.Full.Target
