module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Complete coverage of imported classes and a polymorphic default -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
open Lem.Reconstruction CrossTarget
open scoped Shallow
set_option maxRecDepth 16384

def files := lem_files% [
  "base.lem" => "
class (C 'a)
  val keep : 'a -> bool
  val {coq} secret : 'a -> bool
end
instance (C bool)
  let secret b = false
  let keep (b:bool) : bool = b
end
",
  "client.lem" => "open import Base
class (D 'a)
  val yes : 'a -> bool
  val {hol} no : 'a -> bool
  val {coq} hidden : 'a -> bool
end
default_instance forall 'a. C 'a => (D 'a)
  let hidden x = secret x
  let no x = false
  let yes x = keep x
end
class (E 'a)
  val test : 'a -> bool
end
instance (E bool)
  let test x = yes x
end
"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def project (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)

theorem linked (isa : Bool) : Standard.linkSources (target isa) _ = .ok (project isa) :=
  files.standard_ok _

/-- The installed methods have their own operand vocabularies.
Every other job must use the ordinary expression language. -/
def reader {t} (p : Standard.Prepared t) :=
  ((Whole.Reader.ordinary (some p.rules)).atTypes p.types).union (installReader p)

theorem covers (isa : Bool) :
    let b := project isa
    ∃ x : Whole.BatchTree (Whole.Profile.ordinary.union (contract b.prepared.classes))
      b.prepared.rules.target b.source.inputs (eraseBuild b.development),
      x.Matches (Whole.Alignment.ordinary.union (law b.prepared.classes)) :=
  (reader (project isa).prepared).covers _ rfl rfl (by cases isa <;> lem_rfl)

def slots {t D r inc w v hr f s d p}
    (g : @Evidence t D r inc w v hr f s d p) : List (Option Nat) :=
  match g with
  | .inl _ => []
  | .inr u => List.ofFn fun i => (u.rows i).slot.map Fin.val

def declarations {r D ss} (b : Elaboration.SourceDevelopmentWith r D ss) :=
  (Scheduled.sites b.development.files).filter fun a => a.decl.val matches .classDef .. | .instanceDef ..

/-- Outer `none` means the entire declaration declined. Inner `none`
means the written method was checked but has no live slot. -/
def observedWith {t r ss} (p : Standard.Prepared t) (inc : Elaboration.Component p.rules r p.types)
    (hooks : Elaboration.Hooks (some r) p.types) (b : Elaboration.SourceDevelopmentWith r p.types ss) :=
  (declarations b).map fun a => (scheduledWith? p inc b a (hooks := hooks)).map slots

def observed {t ss} (b : Standard.Linked t ss) :=
  observedWith b.prepared (.refl _) b.prepared.hooks b.source

/-- Recover the original method trees and selections from a successful
read of the entire class schedule. No assumption about the slots is needed. -/
def evidenceAt {t r ss} (p : Standard.Prepared t) (inc : Elaboration.Component p.rules r p.types)
    (hooks : Elaboration.Hooks (some r) p.types) (b : Elaboration.SourceDevelopmentWith r p.types ss)
    (ok : (observedWith p inc hooks b).all Option.isSome)
    (a : Scheduled.Site b.development.world) (job : a ∈ declarations b) :=
  (scheduledWith? p inc b a (hooks := hooks)).get (by
    have h := List.all_eq_true.mp ok _ (List.mem_map_of_mem job)
    simpa only [Option.isSome_map] using h)

theorem permutation (isa : Bool) : observed (project isa) =
    [some [], some [none, some 0], some [], some [none, if isa then none else some 1, some 0],
      some [], some [some 0]] := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
