module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Read
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Local.Multiple

/-! # Local recursive readers for a containing policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Local
open Elaboration Reconstruction
open Recursion.Source.Written (decl)
variable {w v : World} {r : Elaboration.Rules} {s : Scope} {span : Surface.Span} {ts : Surface.Targets}
  {p : Publication} {a b : Source.Binding} {bs : List Source.Binding}

theorem multiple (hr : w.rules = some r)
    (only : Owns r w.frame s (decl span ts (a :: b :: bs)) p v.frame)
    (auth : Authorized w v s (decl span ts (a :: b :: bs)) p) :
    Source.GroupDeclares r.target w.frame s (decl span ts (a :: b :: bs)) p v.frame ∨
    ∃ cs, Spine.Step r.target w.frame s (decl span ts (a :: b :: bs)) p v.frame cs ∧
      ∀ c ∈ cs, c.Lowered (w := w) :=
  Proofs.multiple hr only auth

theorem interpreted (hr : w.rules = some r)
    (only : Owns r w.frame s (decl span ts (a :: b :: bs)) p v.frame)
    (absent : ∀ n ∈ p.values, (v.frame.bodyAt (s.key n)).isNone)
    (auth : Authorized w v s (decl span ts (a :: b :: bs)) p) :
    Source.GroupDeclares r.target w.frame s (decl span ts (a :: b :: bs)) p v.frame :=
  Proofs.interpreted hr only absent auth

def read? {d : Surface.Decl} (hr : w.rules = some r) (i : CheckedInstallation w s d p)
    (only : Owns r w.frame s d p i.world.frame) :
    Option (PLift (∃ x : Whole.Installation (contract r.target) i.extension s d p, law r.target x)) :=
  match d, i, only with
  | ⟨_, .value (.recursive _ [b])⟩, i, h =>
    if ok : Source.Written.Curried.readable w.frame i.world.frame s b then
      some ⟨job i.extension hr h ok i.justified⟩
    else none
  | ⟨_, .value (.recursive _ (_ :: _ :: _))⟩, i, h =>
    if absent : ∀ n ∈ p.values, (i.world.frame.bodyAt (s.key n)).isNone then
      have on : w.rules.isSome := by simp [hr]
      let src := Source.Written.aligned (C := Source.Written.Curried.all r.target) i.extension
        (fun _ a => .inl a) ⟨w.dataLaw on, w.listsLaw on⟩ (interpreted hr h absent i.justified)
      some ⟨src.elim fun x hx => ⟨x.left, .inl ⟨x, rfl, .inl hx⟩⟩⟩
    else none
  | _, _, _ => none

/-- Direct callback. Use `Owns.source` when a node-specific
`Source.Governed r d.val` proof is already available. -/
def input? {d : Surface.Decl} (hr : w.rules = some r) (i : CheckedInstallation w s d p)
    (only : Owns r w.frame s d p i.world.frame) :
    Option (PLift (∃ x : Whole.Installation (contract r.target) i.extension s d p,
      Lem.Standard.Denotation.Whole.inputLaw Development.pinned (Inputs.meaning r.target) x)) :=
  (read? hr i only).bind fun h => Inputs.justify? i h.down

def reader (pick : Selector r) : Whole.InstallReader (law r.target) (some r) :=
  fun {w s d p} hr i => match d, i with
    | ⟨span, .value (.recursive ts bs)⟩, i =>
      (pick w.frame s span ts bs p i.world.frame).bind fun h => read? hr i h.down
    | _, _ => none

def pinned? (pick : Selector r) :
    Whole.InstallReader (Lem.Standard.Denotation.Whole.inputLaw Development.pinned (Inputs.meaning r.target)) (some r) :=
  Inputs.reader (reader pick)

def bundle (pick : Selector r) (D : Core.TypeModel) : Whole.Bundle (some r) D :=
  .ofInstall (Whole.InstallReader.atTypes (pinned? pick) D)

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Local
