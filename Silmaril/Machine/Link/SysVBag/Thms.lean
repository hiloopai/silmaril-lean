module

public import Silmaril.Machine.Link.SysVBag.Defs
import Silmaril.Proofs.Machine.Link.SysVBag.Compose

@[expose] public section
namespace Silmaril.Machine.Link.SysVBag

open Contract (Image)
open Silmaril.Machine.Lemon.Native
open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Silmaril.Formats.ELF (NameBytes)
open Silmaril.Formats.ELF.Link (AbsoluteSymbols Layout)
open Silmaril.Machine.Link.Unit (TU Entry)

/-- Reuse the relocated sections obtained from a static ELF validation.
The caller supplies the independent ABI annotations for those same objects. -/
theorem abiLink_of_relocation {Request Hook : Type} {units : List (TU Abi.Conv (Spec Request Hook))}
    {tags : List (NameBytes × Abi.Conv)} {layout : Layout} {absolute : AbsoluteSymbols} {image : Image}
    (actual : Silmaril.X86.Linking.Relocation.link (units.map TU.object) layout absolute = some image)
    (abi : Contract.AbiCompatible (abiPolicy tags) units)
    (externalTags : Abi.externalsTag (abiPolicy tags) absolute = true) :
    Unit.linkUnits Silmaril.X86.Linking.Relocation.accepts Silmaril.X86.Linking.Relocation.relocate
      (abiPolicy tags) units layout absolute = some image :=
  Proofs.abiLink actual abi externalTags

open Silmaril.Semantics.FunctionBag (Shape LinkPolicy LinkWitness)

/-- A concrete realization of the structural cut discharges the corresponding
ELF import contracts without any external function assumptions. -/
theorem Internalizes.imports {Request Hook Effect Place : Type}
    {units : List (TU Abi.Conv (Spec Request Hook))} {absoluteTags : List (NameBytes × Abi.Conv)}
    {link : Deployment Request Hook units absoluteTags}
    {shape : Shape Abi.Conv Effect} {policy : LinkPolicy Abi.Conv Effect Place}
    {cut : LinkWitness shape policy} {rank : Nat → Nat} (bound : Internalizes link cut rank) :
    link.Imports (logic Request Hook) rank [] :=
  Proofs.importsOfCut bound

/-- A call may modify its writable frame while keeping the common immutable
instruction and table image available to its continuation. -/
theorem Spec.Admitted.loaded_of_writesWithin {Request Hook : Type} {spec : Spec Request Hook}
    {address : Nat} {image : Image} {req : Request} {c : Call Hook}
    (admitted : spec.Admitted address image req c) {memory : Silmaril.Process.Memory}
    (frame : c.state.m.memory.WritesWithin memory (fun a => (c.bounds image).scratch a ∨ c.writes a)) :
    Loaded image memory :=
  Proofs.loaded admitted frame

variable {Request Method R IRHook Hook Obs : Type} [DecidableEq R]
  {ir : Canonical Request Method R IRHook Obs}

/-- Lift an upstream Lir refinement result into the canonical method contract.
Every admitted Lir input must represent an admissible upstream input. Each
refined return must justify the public observation from that same Lir run. -/
theorem Canonical.Contract.of_refinement {HighInput : Type}
    {represents : Request → Lir.Memory → HighInput → Prop}
    {post : Request → Lir.Memory → HighInput → List (Lir.Receipt IRHook) →
      List Lir.Word → Lir.Memory → Prop}
    (installed : ir.bag.Installed ir.installation)
    (imports : ∀ req, ir.bag.Imports ir.installation (ir.watch req))
    (entry : ∀ req mem, ir.pre req mem → ∃ input, represents req mem input)
    (refined : ∀ req mem input, represents req mem input →
      ∃ f, ir.bag.entry ir.method = some f ∧
        ir.bag.MethodContract ir.installation (ir.watch req) f (ir.args req) mem (post req mem input))
    (observes : ∀ req mem input calls values out, represents req mem input →
      post req mem input calls values out → ir.guarantee req (ir.observe req mem calls values out)) :
    ir.Contract :=
  Proofs.ofRefinement installed imports entry refined observes

/-- The canonical body proof is reused for an independently placed native artifact. -/
theorem Compiles.sound {view : View Request Hook Obs} {address : Nat} {image : Image}
    (validation : Compiles ir view address image) (correct : ir.Contract) :
    Spec.Total address (view.spec ir.guarantee) image :=
  Proofs.sound validation correct

/-- Translate the composed Lir bag or independently validate its members and
link them. Both admitted exports meet the same semantic contract. On the
separately translated side the only body obligations are local to the units
and may assume the declared imports at their resolved addresses. -/
theorem compose_vs_link
    {wholeUnits separateUnits : List (TU Abi.Conv (Spec Request Hook))}
    {wholeTags separateTags : List (NameBytes × Abi.Conv)}
    {whole : Deployment Request Hook wholeUnits wholeTags}
    {separate : Deployment Request Hook separateUnits separateTags}
    {wholeView separateView : View Request Hook Obs}
    (wholeEntry : ExportAt whole ir.symbol (wholeView.spec ir.guarantee))
    (separateEntry : ExportAt separate ir.symbol (separateView.spec ir.guarantee))
    (correct : ir.Contract) (compiled : Compiles ir wholeView wholeEntry.address whole.image)
    {rank : Nat → Nat} {external : List (Entry Abi.Conv (Spec Request Hook))}
    (bodies : separate.Local (logic Request Hook) separate.image)
    (imports : separate.Imports (logic Request Hook) rank external)
    (externals : separate.Externals (logic Request Hook) separate.image external) :
    Spec.Total wholeEntry.address (wholeView.spec ir.guarantee) whole.image ∧
      Spec.Total separateEntry.address (separateView.spec ir.guarantee) separate.image :=
  ⟨compiled.sound correct, Proofs.linked separateEntry bodies imports externals⟩

/-- Use the resolved import's total contract at the actual call step and
continue at its concrete return. The caller proves admission and the
continuation under the provider's ABI and postcondition. -/
theorem Spec.Total.invoke {spec : Spec Request Hook} {address : Nat} {image : Image} {req : Request}
    {c : Call Hook} {outerHigh : Nat} {before : XState} {exit : Word} {kind : Transfer}
    (total : Spec.Total address spec image) (admitted : spec.Admitted address image req c)
    (step : ({ c.bounds image with stackHigh := outerHigh } : Bounds).Step before c.state)
    (_transfer : callInstruction before kind c.exit) (pushed : sp c.state + 8 = sp before)
    (continuation : ∀ trace after, returned c.state c.exit after → spec.post req c (trace, after) →
      ∃ tail final, Run c.watch { c.bounds image with stackHigh := outerHigh } exit after tail final) :
    ∃ trace final, Run c.watch { c.bounds image with stackHigh := outerHigh } exit before trace final :=
  Proofs.invoke total admitted step _transfer pushed continuation

/-- A single-valued shared postcondition gives equality of observable returns
at any two admitted calls for the same logical request. -/
theorem Spec.observations_agree {left right : View Request Hook Obs} {a b : Nat} {image image' : Image}
    {guarantee : Request → Obs → Prop} {req : Request} {c c' : Call Hook}
    (unique : ∀ x y, guarantee req x → guarantee req y → x = y)
    (leftTotal : Spec.Total a (left.spec guarantee) image)
    (rightTotal : Spec.Total b (right.spec guarantee) image')
    (admitLeft : (left.spec guarantee).Admitted a image req c)
    (admitRight : (right.spec guarantee).Admitted b image' req c') (o : Obs) :
    (∃ r, c.runs image r ∧ left.observe req c r = o) ↔
      (∃ r, c'.runs image' r ∧ right.observe req c' r = o) :=
  Proofs.observations unique leftTotal rightTotal admitLeft admitRight o

end Silmaril.Machine.Link.SysVBag
