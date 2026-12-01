module

public import Silmaril.Machine.Link.SysVBag.Defs
public import Silmaril.Machine.CBackend.Lir.Bag.Translation.Thms
import Silmaril.Machine.CBackend.Lir.Bag.Thms
public import Silmaril.Machine.Link.Total.Thms
public import Silmaril.Machine.Link.Unit.Thms
public import Silmaril.Machine.Link.Contract.Thms
public import Silmaril.Machine.Abi.SystemV.Execution.Thms

@[expose] public section
namespace Silmaril.Machine.Link.SysVBag.Proofs

open Silmaril.Machine.Lemon.Native
open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Contract (Image)
open Silmaril.Formats.ELF (NameBytes)
open Silmaril.Formats.ELF.Link (AbsoluteSymbols Layout)
open Silmaril.X86.Linking.Relocation (accepts relocate)
open Silmaril.Machine.Link.Unit (TU Entry)

theorem abiLink {Request Hook : Type} {units : List (TU Abi.Conv (Spec Request Hook))}
    {tags : List (NameBytes × Abi.Conv)} {layout : Layout} {absolute : AbsoluteSymbols} {image : Image}
    (actual : Silmaril.X86.Linking.Relocation.link (units.map TU.object) layout absolute = some image)
    (abi : Contract.AbiCompatible (abiPolicy tags) units)
    (externalTags : Abi.externalsTag (abiPolicy tags) absolute = true) :
    Unit.linkUnits accepts relocate (abiPolicy tags) units layout absolute = some image := by
  unfold Contract.AbiCompatible at abi
  simpa [Unit.linkUnits, Abi.linkAbi, abi, externalTags] using Unit.x86_link_some actual

open Silmaril.Semantics.FunctionBag (Shape LinkPolicy LinkWitness)

theorem importsOfCut {Request Hook Effect Place : Type}
    {units : List (TU Abi.Conv (Spec Request Hook))} {absoluteTags : List (NameBytes × Abi.Conv)}
    {link : Deployment Request Hook units absoluteTags}
    {shape : Shape Abi.Conv Effect} {policy : LinkPolicy Abi.Conv Effect Place}
    {cut : LinkWitness shape policy} {rank : Nat → Nat} (bound : Internalizes link cut rank) :
    link.Imports (logic Request Hook) rank [] := by
  intro slot u installed i imported
  obtain ⟨b, listed, _, required, _, _, smaller, provider, owns, e, exported, offered, _, sub, a, addr⟩ :=
    bound slot u installed i imported
  have symbol := (cut.checked.2 b listed).2.2.2.1
  have same : e.name = i.name := offered.trans ((congrArg symbolBytes symbol).symm.trans required.symm)
  exact ⟨a, same ▸ addr, Or.inl ⟨b.wire.target.owner, provider, owns, smaller, e, exported, same, sub⟩⟩

theorem loaded {Request Hook : Type} {spec : Spec Request Hook}
    {address : Nat} {image : Image} {req : Request} {c : Call Hook}
    (admitted : spec.Admitted address image req c) {memory : Silmaril.Process.Memory}
    (frame : c.state.m.memory.WritesWithin memory (fun a => (c.bounds image).scratch a ∨ c.writes a)) :
    Loaded image memory := by
  intro a byte flags held immutable
  obtain ⟨positive, canonical, backed, read, write, fetch⟩ := admitted.loaded a byte flags held immutable
  have outside : ¬ ((c.bounds image).scratch a ∨ c.writes a) := by
    intro inside
    have writable := admitted.separated a inside
    simp [write] at writable
  exact ⟨positive, canonical, (frame.2 a outside).trans backed,
    (frame.permits .read a).trans read, (frame.permits .write a).trans write,
    fun exe => (frame.permits .execute a).trans (fetch exe)⟩

variable {Request Method R IRHook Hook Obs : Type} [DecidableEq R]
  {ir : Canonical Request Method R IRHook Obs}

theorem ofRefinement {HighInput : Type}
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
    ir.Contract := by
  refine ⟨installed, imports, fun req mem ready => ?_⟩
  obtain ⟨input, related⟩ := entry req mem ready
  obtain ⟨f, publicEntry, returns⟩ := refined req mem input related
  exact ⟨f, publicEntry, returns.mono fun calls values out => observes req mem input calls values out related⟩

theorem sound {view : View Request Hook Obs} {address : Nat} {image : Image}
    (validation : Compiles ir view address image) (correct : ir.Contract) :
    Spec.Total address (view.spec ir.guarantee) image := by
  intro req c admitted
  obtain ⟨_, mem, related, ready⟩ := validation.entry req c admitted
  obtain ⟨f, exported, canonical⟩ := correct.2.2 req mem ready
  have transferred := canonical.transfer
    (fun start starts => validation.simulation req c mem f start admitted related exported starts)
    (targetPost := fun ret => returned c.state c.exit ret.2 ∧ (view.spec ir.guarantee).post req c ret)
    (fun calls values out ret ⟨abi, rep, observation⟩ post => ⟨abi, rep, observation.symm ▸ post⟩)
  obtain ⟨⟨⟨calls, final⟩, run⟩, all⟩ := transferred
  exact ⟨⟨calls, final, run⟩, fun calls final run => all (calls, final) run⟩

omit [DecidableEq R] in
theorem linked {units : List (TU Abi.Conv (Spec Request Hook))} {absoluteTags : List (NameBytes × Abi.Conv)}
    {link : Deployment Request Hook units absoluteTags}
    {view : View Request Hook Obs} (e : ExportAt link ir.symbol (view.spec ir.guarantee))
    {rank : Nat → Nat} {external : List (Entry Abi.Conv (Spec Request Hook))}
    (bodies : link.Local (logic Request Hook) link.image)
    (imports : link.Imports (logic Request Hook) rank external)
    (externals : link.Externals (logic Request Hook) link.image external) :
    Spec.Total e.address (view.spec ir.guarantee) link.image := by
  have exports := link.compose Unit.x86_sectionLocal (Contract.Extends.refl _) bodies imports externals
  have address : link.address e.row.name = some e.address := by rw [e.name]; exact e.symbolAt
  have atAddress := exports e.slot e.unit e.installed e.row e.exported e.address address
  change Spec.Total e.address e.row.spec link.image at atAddress
  simpa only [e.describes] using atAddress

theorem invoke {spec : Spec Request Hook} {address : Nat} {image : Image} {req : Request}
    {c : Call Hook} {outerHigh : Nat} {before : XState} {exit : Word} {kind : Transfer}
    (total : Spec.Total address spec image) (admitted : spec.Admitted address image req c)
    (step : ({ c.bounds image with stackHigh := outerHigh } : Bounds).Step before c.state)
    (_transfer : callInstruction before kind c.exit) (pushed : sp c.state + 8 = sp before)
    (continuation : ∀ trace after, returned c.state c.exit after → spec.post req c (trace, after) →
      ∃ tail final, Run c.watch { c.bounds image with stackHigh := outerHigh } exit after tail final) :
    ∃ trace final, Run c.watch { c.bounds image with stackHigh := outerHigh } exit before trace final := by
  obtain ⟨⟨trace, after, body⟩, all⟩ := total req c admitted
  have post := all trace after body
  obtain ⟨tail, final, rest⟩ := continuation trace after post.1 post.2
  have beforeSp : sp before ≤ outerHigh := step.2.2.1
  have fits : sp c.state + 8 ≤ outerHigh := by omega
  refine ⟨trace ++ tail, final, .next (fun reached => ?_) step (fun reached => ?_) admitted.watchEntry ?_⟩
  · have stops : sp before = outerHigh + 8 := reached.2
    omega
  · have stops : sp c.state = outerHigh + 8 := reached.2
    omega
  · exact body.continueAfter fits admitted.watchExit rest

theorem observations {left right : View Request Hook Obs} {a b : Nat} {image image' : Image}
    {guarantee : Request → Obs → Prop} {req : Request} {c c' : Call Hook}
    (unique : ∀ x y, guarantee req x → guarantee req y → x = y)
    (leftTotal : Spec.Total a (left.spec guarantee) image)
    (rightTotal : Spec.Total b (right.spec guarantee) image')
    (admitLeft : (left.spec guarantee).Admitted a image req c)
    (admitRight : (right.spec guarantee).Admitted b image' req c') (o : Obs) :
    (∃ r, c.runs image r ∧ left.observe req c r = o) ↔
      (∃ r, c'.runs image' r ∧ right.observe req c' r = o) := by
  obtain ⟨⟨calls, final, run⟩, all⟩ := leftTotal req c admitLeft
  obtain ⟨⟨calls', final', run'⟩, all'⟩ := rightTotal req c' admitRight
  constructor
  · rintro ⟨⟨trace, stop⟩, retires, rfl⟩
    exact ⟨(calls', final'), run', unique _ _ (all' _ _ run').2.2 (all _ _ retires).2.2⟩
  · rintro ⟨⟨trace, stop⟩, retires, rfl⟩
    exact ⟨(calls, final), run, unique _ _ (all _ _ run).2.2 (all' _ _ retires).2.2⟩

end Silmaril.Machine.Link.SysVBag.Proofs
