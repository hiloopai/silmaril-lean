module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Standard
public import Silmaril.Logic.Lem.Scheduling.Execution.Standard

/-! # Find the exact arithmetic suffix in a Standard source development -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic

open Source Source.Comparison
open Elaboration (World Job Scope Publication compileWith Code Files)

variable {t : Surface.Target} (config : Setup t) {w v : World} {jobs : List Job}

/-- The two jobs are in the development's own list, and their certified
runtime is the actual final world, including the nominal carriers. -/
structure Found (v : World) (jobs : List Job) where
  supply : Adapter.Full config.prepared.types
  before : World
  ext : Prefix (w := before) config
  s : Scope
  d : Surface.Decl
  p : Publication
  u : Scope
  e : Surface.Decl
  q : Publication
  chain : Chain supply t before s d p u e q
  suffix : [.install s d p, .install u e q] <:+ jobs
  final : v = chain.world

def Found.prepend (xs : List Job) (h : Found config v jobs) : Found config v (xs ++ jobs) :=
  {h with suffix := h.suffix.trans ⟨xs, rfl⟩}

def suffix? (ext : Prefix (w := w) config) (fuel : Nat) (js : List Job)
    (ok : ∃ code, compileWith fuel w (config.hooks.forward ext) js = .ok ⟨v, code⟩) :
    Option (Found config v js) :=
  match js with
  | [.install s d p, .install u e q] =>
    match config.prepared.predicates? with
    | none => none
    | some supply =>
      match chain? supply t w s d p u e q with
      | none => none
      | some c =>
        match c.certify? config ext fuel with
        | none => none
        | some h =>
          have eq : v = c.world := by obtain ⟨_, he⟩ := ok; exact c.compiled_world config ext fuel h.down he
          some ⟨supply, w, ext, s, d, p, u, e, q, c, ⟨[], rfl⟩, eq⟩
  | _ => none

/-- The original file has only installation jobs ahead of the two
predicates. Other forms in this prefix are outside this check. -/
def code? {w jobs} (ext : Prefix (w := w) config) (fuel : Nat) (code : Code w jobs v)
    (ok : compileWith fuel w (config.hooks.forward ext) jobs = .ok ⟨v, code⟩) :
    Option (Found config v jobs) :=
  match code with
  | @Code.install _ _ s d p _ i _ rest =>
    match suffix? config ext fuel _ ⟨_, ok⟩ with
    | some h => some h
    | none =>
      (code? (ext.comp i.extension) fuel rest (Elaboration.compileWith_install_tail ok)).map
        (Found.prepend config [.install s d p])
  | _ => none

def files? {u w v reg out fs} (ext : Prefix (w := w) config) (files : Files u reg w fs out v)
    (ok : files.Executed (config.hooks.forward ext)) : Option (Found config v files.jobs) :=
  match files with
  | .nil .. => none
  | @Files.cons _ _ _ f _ _ _ _ a (.nil ..) =>
    if a.name == "Indreln2" then
      (code? config ext (Elaboration.fileBudget f) a.code ok.1).map
        fun h => {h with suffix := by simpa [Files.jobs] using h.suffix}
    else none
  | .cons a rest =>
    (files? (ext.comp a.code.extension) rest ok.2).map (Found.prepend config a.jobs)

/-- Applies also to opt-in handlers combined with Standard. -/
def linkedFiles? {fs} {d : Elaboration.DevelopmentWith config.rules config.prepared.types fs}
    (ok : Elaboration.linkFilesWith config.rules config.prepared.types config.hooks fs = .ok d) :
    Option (Found config d.world d.files.jobs) :=
  files? config (.id _) d.files (Elaboration.linkFilesWith_executed ok)

/-- A successful result connects the typed schedules to the exact
returned development. No logical operation is executed. -/
def linked? {ss full rr profile} {b : Standard.Linked t ss}
    (ok : Standard.linkSources t ss full rr profile = .ok b) :
    Option (Found (.standard b.prepared) b.development.world b.development.files.jobs) :=
  files? (.standard b.prepared) (.id _) b.development.files (Standard.linkSources_executed ok)

/-- A statement solely about the four keys and their values in the
returned world. No equality between natural and nominal types is needed. -/
def Outputs (v : World) : Prop :=
  letI := v.types
  ∃ (f : Core.Hom Peano.fragment v.frag) (plus times : v.frag.Const Chain.ternaryScheme),
    v.lookup ["Indreln2", "Z"] = some ⟨_, f _ .z⟩ ∧
    v.lookup ["Indreln2", "S"] = some ⟨_, f _ .s⟩ ∧
    v.lookup ["Indreln2", "add"] = some ⟨_, plus⟩ ∧
    v.lookup ["Indreln2", "mul"] = some ⟨_, times⟩ ∧
    let N := Peano.numeral (v.runtime.reduct f)
    ∀ a b (z : Peano.Carrier v.types),
      (z ∈ (Scheduled.addRows a b).map N ↔ v.runtime _ plus Fin.elim0 (N a) (N b) z = true) ∧
      (z ∈ (Scheduled.mulRows a b).map N ↔ v.runtime _ times Fin.elim0 (N a) (N b) z = true)

theorem Chain.outputs {D : Core.TypeModel} {Q : Adapter.Full D} {s d p u e q}
    (c : Chain Q t w s d p u e q) : Outputs c.world :=
  ⟨fun ty x => c.second.hom ty (.inl (.inl x)), c.addSymbol, c.mulSymbol,
   c.second.lookup_old Q c.plainMul (c.first.lookup_old Q c.plainAdd c.zero),
   c.second.lookup_old Q c.plainMul (c.first.lookup_old Q c.plainAdd c.succ),
   c.lookup_add, c.lookup_mul, fun a b z => ⟨c.add_outputs a b z, c.mul_outputs a b z⟩⟩

theorem Found.outputs (h : Found config v jobs) : Outputs v :=
  h.final.symm ▸ h.chain.outputs

theorem linkedFiles_outputs {fs} {d : Elaboration.DevelopmentWith config.rules config.prepared.types fs}
    (ok : Elaboration.linkFilesWith config.rules config.prepared.types config.hooks fs = .ok d)
    (h : (linkedFiles? config ok).isSome) : Outputs d.world :=
  Found.outputs config ((linkedFiles? config ok).get h)

theorem linked_outputs {ss full rr profile} {b : Standard.Linked t ss}
    (ok : Standard.linkSources t ss full rr profile = .ok b) (h : (linked? ok).isSome) :
    Outputs b.development.world :=
  Found.outputs (.standard b.prepared) ((linked? ok).get h)

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic
