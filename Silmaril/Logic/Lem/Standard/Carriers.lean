module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Check
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Prepare
public import Silmaril.Logic.Lem.Library.Collections.Types.Defs
public import Silmaril.Logic.Lem.Library.Numbers.FixedTypes
public import Silmaril.Logic.Lem.Numeric.Source.Defs
public import Silmaril.Logic.Lem.Numeric.Vector.Thms
public import Silmaril.Logic.Lem.Sugar.Sets.Defs

/-! # Preparing one type interpretation for a Lem development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard

open Core Elaboration
open Indreln.Source.Adapter (Layouts Results maybeHead unitHead)
open Library

/-- No source spelling is introduced for a qualified head until its declaration. -/
def builtins := Numeric.vectorHead :: Sugar.Sets.head :: scalarTypes
def fixed := [Numeric.vectorHead, Sugar.Sets.head, Collections.mapHead] ++ Scalar.heads ++ Numbers.FixedTypes.heads

@[instance_reducible] def base : TypeModel :=
  let collections := (TypeModel.unit.bind Collections.mapHead Collections.mapMeaning).bind
    Sugar.Sets.head Sugar.Sets.meaning
  Numbers.FixedTypes.types (Numeric.Vector.types
    (collections.bind maybeHead (fun _ args => ⟨Option (args (0 : Fin 1)).carrier, none⟩)))

/-- Datatype and witness evidence refers to the *same* final carrier table. -/
structure Prepared (target : Surface.Target) where
  groups : Datatype.Adapter.Prepared
  layouts : Layouts
  retained : Datatype.Agrees fixed groups.types base
  witnesses : Datatype.Agrees layouts.heads groups.types (layouts.extend base)
  results? : Option (Results groups.types)

variable {t : Surface.Target} (p : Prepared t)

abbrev Prepared.types := p.groups.types

theorem Prepared.scalars : Scalar.Realizes p.types :=
  (Scalar.realizes_types _).congr fun c hc => p.retained c (by simp [fixed, hc])

theorem Prepared.words : Numbers.FixedTypes.Realizes p.types :=
  fun c hc => (p.retained c (List.mem_append_right _ hc)).trans (Numbers.FixedTypes.realizes_types _ c hc)

theorem Prepared.maps : Collections.Maps p.types :=
  p.retained Collections.mapHead (by decide)

theorem Prepared.vectors : Numeric.Vector.types p.types = p.types :=
  Numeric.Vector.types_eq _ (p.retained Numeric.vectorHead (by decide)) (p.retained Numeric.bitHead (by decide))

theorem Prepared.sets : Sugar.Sets.Realizes p.types :=
  p.retained Sugar.Sets.head (by decide)

/-- Generated functions need a representation of their optional results.
Leave a source-defined Maybe.maybe free for actual datatype allocation. -/
def reservedHeads (fs : List Surface.File) : List TypeCtor :=
  if fs.any (fun f => moduleName f == some "Maybe" && f.decls.any fun d =>
      match d.val with
      | .types ds => ds.any fun decl => decl.name.val == "maybe" && !(decl.body matches .opaque)
      | _ => false) then [] else [maybeHead]

def resultCarriers {D : TypeModel} (u : D.interpret unitHead = base.interpret unitHead)
    (m : D.interpret maybeHead = base.interpret maybeHead) : Results D where
  unit := Equiv.cast (congrArg (fun f : unitHead.Meaning => (f Fin.elim0 Fin.elim0).carrier) u.symm)
  maybe a := Equiv.cast (congrArg (fun f : maybeHead.Meaning => (f Fin.elim0 (fun _ => a)).carrier) m.symm)

/-- First propose witness layouts, then allocate datatype groups in file
order. Neither pass installs any values or accepts a declaration for the linker. -/
def prepare (target : Surface.Target) (fs : List Surface.File) : Check (Prepared target) :=
  if !(target matches .hol | .isabelle) then reject default "expected a HOL or Isabelle target"
  else (Layouts.prepare target fs).bind fun ls =>
    let hs := fixed ++ reservedHeads fs
    if fresh : ∀ c ∈ hs, (ls.lookup c).isNone then
      let initial := Datatype.Source.Env.initial.external [] "vector" Numeric.Source.vectorProfile
      (Datatype.Adapter.prepareOver target (ls.extend base) fs (hs ++ ls.heads) builtins initial).map
        fun (q : Datatype.Adapter.Protected (ls.extend base) (hs ++ ls.heads)) =>
        have same : Datatype.Agrees hs q.plan.types base := fun c hc =>
          (q.agrees c (List.mem_append_left _ hc)).trans
            (ls.extend_agrees base hs (fun k hk => Option.isNone_iff_eq_none.mp (fresh k hk)) c hc)
        have kept : Datatype.Agrees fixed q.plan.types base := fun c hc => same c (List.mem_append_left _ hc)
        { groups := q.plan, layouts := ls, retained := kept
          witnesses := fun c hc => q.agrees c (List.mem_append_right _ hc)
          results? := if h : maybeHead ∈ hs then
            some (resultCarriers (kept unitHead (by decide)) (same maybeHead h)) else none }
    else reject default "relation witness conflicts with a protected library type"

end Silmaril.Logic.Lem.Standard
