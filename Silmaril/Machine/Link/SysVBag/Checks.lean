module

import Silmaril.Machine.Abi.SystemV.Execution.Thms
meta import Silmaril.Machine.Abi.SystemV.Execution.Defs
import Silmaril.Machine.Execution
meta import Silmaril.Machine.Execution
meta import Silmaril.X86.Str9FsXN.Defs
import Silmaril.Machine.Link.SysVBag.Thms
import Silmaril.Semantics.FunctionBag.Thms

namespace Silmaril.Machine.Link.SysVBag.Checks

open Silmaril.Formats.ELF
open Silmaril.Formats.ELF.Link (Layout)
open Silmaril.Machine.Link.Unit (TU Entry linkUnits)
open Silmaril.Machine.Lemon.Native
open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Silmaril.X86.Linking.Relocation (accepts relocate)

private def header : Header := ⟨0, 0, 1, 62, 1, 0, 0, 0, 0, 64, 0, 0, 64, 2, 0⟩
private def nullPart : ObjectSection := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, [], #[]⟩
private def nullSymbol : ObjectSymbol := ⟨⟨0, 0, 0, 0, 0, 0⟩, []⟩
private def undefined : ObjectSymbol := ⟨⟨0, 16, 0, 0, 0, 0⟩, [102]⟩

private def text (bytes : Bytes) : ObjectSection :=
  ⟨⟨0, 1, 6, 0, 0, bytes.size, 0, 0, 1, 0⟩, [], bytes⟩

private def definition (name : NameBytes) (size : Nat) : ObjectSymbol :=
  ⟨⟨0, 18, 0, 1, 0, size⟩, name⟩

/-- sub rsp, 8; call f; add rsp, 8; ret. The displacement is an ELF PC32 relocation. -/
private def callerObj : ObjectFile :=
  ⟨header, [nullPart, text #[0x48, 0x83, 0xec, 8, 0xe8, 0, 0, 0, 0, 0x48, 0x83, 0xc4, 8, 0xc3]],
    [nullSymbol, undefined, definition [103] 14], [⟨1, 5, 1, 2, -4⟩]⟩

/-- mov eax, 42; ret. -/
private def providerObj : ObjectFile :=
  ⟨header, [nullPart, text #[0xb8, 42, 0, 0, 0, 0xc3]], [nullSymbol, definition [102] 6], []⟩

private def contract : Spec Unit Unit :=
  ⟨fun _ _ => True, fun _ _ ret => resultAt ret.2 (some (.int 42))⟩

private def f : Entry Abi.Conv (Spec Unit Unit) := ⟨[102], .sysv64, contract⟩
private def g : Entry Abi.Conv (Spec Unit Unit) := ⟨[103], .sysv64, contract⟩

private def caller : TU Abi.Conv (Spec Unit Unit) :=
  { object := callerObj, exports := [g], imports := [f], owned := [1] }
private def provider : TU Abi.Conv (Spec Unit Unit) :=
  { object := providerObj, exports := [f], owned := [1] }
private def units := [caller, provider]
private def layout : Layout := [⟨⟨0, 1⟩, 0x1000⟩, ⟨⟨1, 1⟩, 0x1020⟩]

private def linked : Deployment Unit Unit units where
  layout := layout
  absolute := []
  image := [
    ⟨⟨0, 1⟩, 0x1000, 6, 14, #[0x48, 0x83, 0xec, 8, 0xe8, 0x17, 0, 0, 0, 0x48, 0x83, 0xc4, 8, 0xc3]⟩,
    ⟨⟨1, 1⟩, 0x1020, 6, 6, #[0xb8, 42, 0, 0, 0, 0xc3]⟩]
  linked := rfl

open Silmaril.Semantics.FunctionBag (Shape Import Export Binding LinkPolicy LinkWitness)

private def required : Import Abi.Conv Unit :=
  ⟨⟨"call.f", (⟨0, 0⟩, 0), some ⟨1, 0⟩⟩, "f", .sysv64, []⟩
private def offered : Export Abi.Conv Unit :=
  ⟨⟨"f", ⟨1, 0⟩, some (⟨0, 0⟩, 0)⟩, "f", .sysv64, []⟩
private def shape : Shape Abi.Conv Unit :=
  ⟨[⟨0, 0⟩, ⟨1, 0⟩], [], [required], [offered], []⟩
private def policy : LinkPolicy Abi.Conv Unit Unit := ⟨fun _ => True, fun _ _ => True⟩
private def cut : LinkWitness shape policy :=
  ⟨[⟨required, offered⟩], (), by decide, fun _ _ => trivial, trivial⟩

example : cut.remaining = [] ∧ cut.flatten.wires = [⟨⟨0, 0⟩, 0, ⟨1, 0⟩⟩] := by decide

private theorem closed : Internalizes linked cut (fun slot => 1 - slot) := by
  intro slot u installed i imported
  cases slot with
  | zero =>
    have same : caller = u := Option.some.inj installed
    subst u
    have entry : i = f := List.mem_singleton.mp imported
    subst i
    exact ⟨⟨required, offered⟩, List.mem_cons_self, rfl, rfl, rfl, rfl, by decide,
      provider, rfl, f, List.mem_cons_self, rfl, rfl, fun _ _ pre => ⟨pre, fun _ h => h⟩, 0x1020, rfl⟩
  | succ slot =>
    cases slot with
    | zero =>
      have same : provider = u := Option.some.inj installed
      subst u
      exact False.elim (List.not_mem_nil imported)
    | succ slot => simp [units] at installed

/-- The concrete ABI-checked link realizes the structural binding. -/
example : linked.Imports (logic Unit Unit) (fun slot => 1 - slot) [] :=
  closed.imports

/-- A nondecreasing provider order cannot discharge the same import. -/
example : ¬ linked.Imports (logic Unit Unit) (fun _ => 0) [] := by
  intro imports
  obtain ⟨_, _, alternatives⟩ := imports 0 caller rfl f List.mem_cons_self
  rcases alternatives with ⟨_, _, _, decrease, _⟩ | ⟨x, listed, _⟩
  · exact (Nat.lt_irrefl 0 decrease)
  · exact List.not_mem_nil listed

example : linkUnits accepts relocate (abiPolicy [])
    [caller, {provider with exports := [{f with tag := .ms64}]}] layout [] = none := rfl

private def initial : XState :=
  let bytes := linked.image.foldl (fun data part =>
    Silmaril.Process.Memory.install data part.address part.data.toList) ∅
  let stack := Silmaril.Process.Memory.install bytes 0x20f8
    (Silmaril.Machine.LittleEndian.encodeWords [0x1040])
  ⟨⟨{ regs := fun r => if r = .rsp then 0x20f8 else 0, rip := 0x1000,
      flags := ⟨none, none, none, none, none, none⟩ },
    ⟨[⟨0x1000, 0x41, ⟨true, false, true⟩⟩, ⟨0x2000, 0x100, ⟨true, true, false⟩⟩], stack⟩⟩, fun _ => 0⟩

-- Run the relocated caller and provider in the concrete x86 step model.
#guard (Execution.run Silmaril.X86.Str9FsXN.step 6 initial).map
    (fun s => (pc s, sp s, s.m.core.read .rax)) == some (0x1040, 0x2100, 42)

end Silmaril.Machine.Link.SysVBag.Checks
