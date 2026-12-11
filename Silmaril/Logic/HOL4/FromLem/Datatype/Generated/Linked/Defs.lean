module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Thms
public import Silmaril.Logic.Lem.Standard.Variant.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Output.Check

@[expose] public section

/-! # Matching a generated HOL4 group to a linked Lem declaration -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Generated

open Lem
open Lem.Datatype.Adapter (Schema anchor)
open Lem.Directives.Linker (address)
open Lem.Directives.Linker.Output (Rows identifier ofBuild)
open Lem.Standard.Variant (Exported Unique)

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss) (k : Schema)
  {O : TypeOps} (B : Library O) (thy : String) (old : List QName) (p : Mapping.Plan) (S : Signature O)

/-- Read replacement subjects in the original directive scope. Fail closed on unresolved names. -/
def reserved : Elaboration.Job → Option (List Directives.Subject)
  | .install s ⟨_, .directive (.typeRep .hol x ..)⟩ _
  | .install s ⟨_, .directive (.sorts .hol x ..)⟩ _ => do
    let k ← (address s.visible .ty x).toOption
    return [⟨.ty, k.val⟩]
  | .install s ⟨_, .directive (.termRep .hol .function x ..)⟩ _ => do
    let k ← (address s.visible .function x).toOption
    return [⟨.function, k.val⟩]
  | _ => some []

/-- Ignore optional ASCII aliases. Accept only the ordinary
flat qualified spelling. Supply a separate plan for a name freshened by the backend. -/
def spelled (h : Directives.Linker.Output.History) (taken : List Directives.Subject)
    (x : Directives.Subject) (q : QName) : Bool :=
  !taken.contains x && (identifier h .hol x false).any (fun id => id.path == [q.thy, q.name])

def matchesNames (h : Directives.Linker.Output.History) (taken : List Directives.Subject) : Bool :=
  (List.finRange k.header.names.length).all (fun i =>
    spelled h taken ⟨.ty, k.header.modulePath ++ [(k.header.head i).name]⟩ (B.name ⟨k.header.head i, anchor⟩)) &&
  p.val.all (fun r => spelled h taken ⟨.function, r.source⟩ r.target)

def settings (h : Directives.Linker.Output.History) : List Directives.Update :=
  h.reverse.map fun (x, op) => ⟨default, x, [.hol], .inl op⟩

structure Published where
  lengthFree : k.header.lengths = 0
  origin : ∃ a b ds, Elaboration.InSources d.source.inputs k.header.modulePath (.types (a :: b :: ds)) ∧
    (Lem.Datatype.Source.inductives (a :: b :: ds)).map (·.name.val) = k.header.names
  unique : Unique d.prepared.groups k
  exported : Exported d.development.world k
  history : Rows .hol d.source.inputs d.development.files.jobs.reverse
  taken : List Directives.Subject
  read : (d.development.files.jobs.mapM reserved).map List.flatten = some taken
  spellings : matchesNames k B p history.val taken
  intro : Introduction k.group anchor B thy (settings history.val) old p S

/-- Look for an ordinary simultaneous declaration with precisely this
allocated schema. A matching name alone cannot establish its layout. -/
def published? : Option (Published d k B thy old p S) := do
  let h ← (ofBuild d.development).toOption
  let taken ← ((d.development.files.jobs.mapM reserved).map List.flatten).attach
  if ok : k.header.lengths = 0 ∧ Unique d.prepared.groups k ∧ matchesNames k B p h.val taken.val then
    let g ← check k.group anchor B thy (settings h.val) old p S
    d.development.files.jobs.attach.findSome? fun
      | ⟨.install scope ⟨_, .types (a :: b :: ds)⟩ _, m⟩ =>
        if e : scope.path = k.header.modulePath ∧
          (Lem.Datatype.Source.inductives (a :: b :: ds)).map (·.name.val) = k.header.names then
          have src := e.1 ▸ (d.development.install_origin m).1
          have law := (d.datatypes src (by simp) (by simp)).regular e.2 ok.2.1
          some ⟨ok.1, ⟨a, b, ds, src, e.2⟩, ok.2.1, law.elim (fun layout ops => ⟨layout, ops⟩),
            h, taken.val, taken.property, ok.2.2, g⟩
        else none
      | _ => none
  else none

end Silmaril.Logic.HOL4.FromLem.Datatype.Generated
