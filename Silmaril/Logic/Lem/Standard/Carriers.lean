module

public import Silmaril.Logic.Lem.Standard.Abstract.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Prepare
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Logical
public import Silmaril.Logic.Lem.Library.Structural.Description
public import Silmaril.Logic.Lem.Library.Numbers.Rational
public import Mathlib.Basic.Real.Basic
public import Silmaril.Logic.Lem.Library.Structural.Views
public import Silmaril.Logic.Lem.Library.Word.Prepared
public import Silmaril.Logic.Lem.Library.Word.Configuration.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Defs
public import Silmaril.Logic.Lem.Numeric.Vector.Thms
public import Silmaril.Logic.Lem.Sugar.Sets.Defs
import Silmaril.Logic.Lem.Library.Numbers.Fields.Defs

/-! # Preparing one type interpretation for a Lem development -/

public section
namespace Silmaril.Logic.Lem.Standard

open Core Elaboration
open Indreln.Source.Adapter (Layouts Results maybeHead unitHead)
open Library

-- Keep the executable carrier transparent without publicly importing
-- the real-analysis closure of the mathematical operation list.
abbrev realHead := Scalar.head ["Num"] "real"

@[expose, instance_reducible] def realBase (D : TypeModel) : TypeModel :=
  D.bind realHead (fun _ _ => ⟨ℝ, 0⟩)

/-- The real catalogue under the published prover profiles. Choose zero
for HOL4 square roots with no witness. -/
noncomputable def realOperations (t : Surface.Target) (D : TypeModel) :
    List (Numbers.Op (Numbers.Rational.types (realBase D))) :=
  match t with
  | .hol => Numbers.Fields.operations (.hol (fun _ => 0) id) (0 : ℝ) D
  | .isabelle => Numbers.Fields.operations .isabelle () D
  | _ => []

@[expose] section

/-- A checking client may carry the operations without executing them.
The whole list, including the semantic functions, must be certified. -/
abbrev RealModel (t : Surface.Target) :=
  (D : TypeModel) → {ops : List (Numbers.Op (Numbers.Rational.types (realBase D))) // ops = realOperations t D}

noncomputable def fullReals (t : Surface.Target) : RealModel t :=
  fun D => ⟨realOperations t D, rfl⟩

theorem RealModel.eq_full {t} (model : RealModel t) : model = fullReals t :=
  funext fun D => Subtype.ext (model D).property

/-- The unused float types preserve their bit patterns. There are no
floating-point operations or resolved native type printers. -/
def float32Head := Scalar.head ["Num"] "float32"
def float64Head := Scalar.head ["Num"] "float64"

/-- No source spelling is introduced for a qualified head until its declaration. -/
def builtins := Numeric.vectorHead :: Sugar.Sets.head :: scalarTypes
def fixed : List TypeCtor := [Numeric.vectorHead, Sugar.Sets.head, Collections.mapHead,
  Numbers.Rational.head, realHead, float32Head, float64Head, Word.wordHead, Word.itselfHead] ++ Scalar.heads ++ Numbers.FixedTypes.heads

/-- The executable word profile admits one declared phantom width. If
there is no such name, only Word's fixed int32/int64 operations are used. -/
abbrev Width := {n : Nat // 0 < n}

/-- The first declared width still controls automatic selection and the
absence check. An explicit configuration controls all carrier equations. -/
structure WordSelection where
  first : Option Width
  config? : Option Word.Configuration := none

instance : Coe (Option Width) WordSelection where coe w := ⟨w, none⟩

def WordSelection.isNone (s : WordSelection) := s.first.isNone

def wordProfile : WordSelection → Word.Profile
  | ⟨_, some c⟩ => c.profile
  | ⟨some n, none⟩ => Word.fixed n.val n.property
  | ⟨none, none⟩ => { Word.fixed 1 (by decide) with admits := fun _ => false, size := by simp }

def widthHeads : WordSelection → List TypeCtor
  | ⟨_, some c⟩ => c.heads
  | ⟨w, none⟩ => w.toList.map fun n => Scalar.head ["Machine_word"] ("ty" ++ toString n.val)

def declaredWidth? (x : String) : Option Width := do
  let n := Word.widthCandidate x
  if h : 0 < n then
    guard ((Word.fixed n h).lookup x == some n)
    return ⟨n, h⟩
  else none

def wordSize (fs : List Surface.File) : Option Width := do
  let f ← fs.find? fun f => moduleName f == some "Machine_word"
  f.decls.findSome? fun d => do
    let .types [⟨x, [], none, .opaque⟩] := d.val | none
    declaredWidth? x.val

theorem width_mem {size name n} (h : (wordProfile size).lookup name = some n) :
    Scalar.head ["Machine_word"] name ∈ widthHeads size := by
  rcases size with ⟨w, _ | c⟩
  · obtain ⟨rfl, _, same⟩ := Word.Profile.lookup_some h
    cases w <;> simp_all [wordProfile, Word.fixed, widthHeads]
  · exact Word.Configuration.head_mem h

@[instance_reducible] def base (size : WordSelection) : TypeModel :=
  let bits := (TypeModel.unit.bind float32Head (fun _ _ => ⟨BitVec 32, 0⟩)).bind
    float64Head (fun _ _ => ⟨BitVec 64, 0⟩)
  let collections := ((realBase bits).bind Collections.mapHead Collections.mapMeaning).bind
    Sugar.Sets.head Sugar.Sets.meaning
  (wordProfile size).types (Numbers.Rational.extend (Numeric.Vector.types
    (collections.bind maybeHead (fun _ args => ⟨Option (args (0 : Fin 1)).carrier, none⟩))))

/-- Full quantification is optional and has no finite sampling implementation. -/
abbrev Predicates (D : TypeModel) :=
  {q : @Model D ⟨Indreln.Compile.Quantifier⟩ // q = @Indreln.Compile.quantifierModel D}

/-- A completion can only fill the unspecified part of a partial
operation. In particular it cannot interpret a foreign printer or
override lookup at the prepared Maybe codec. -/
def partialChoices (t : Surface.Target) {D : TypeModel} (off : Collections.Supply D) :
    Collections.Supply D :=
  fun o => if o.needs t = .offDomain then off o else none

/-- Empty choice uses the carrier point. Infinite enumerations are empty,
infinite size is zero and an infinite fold returns its seed. -/
def collectionDefaults (D : TypeModel) : Collections.Supply D
  | .choose => some fun (δ : TyEnv 1) _ => (δ 0).point
  | .size => some fun _ _ => (0 : Nat)
  | .toList => some fun _ _ => []
  | .ordered => some fun _ _ _ => []
  | .entries => some fun _ _ => []
  | .fold => some fun _ _ _ z => z
  | _ => none

/-- Certify the entire catalogue on each final table, including the chosen
behavior outside the specified domains. -/
structure CollectionModel (t : Surface.Target) where
  off : (D : TypeModel) → Collections.Supply D
  supply : (D : TypeModel) → (h : Collections.Carriers D) → (r : Option (Results D)) →
    {ops : Collections.Supply D // ops = h.mathematical t r (partialChoices t (off D))}

noncomputable def fullCollections (t : Surface.Target)
    (off : (D : TypeModel) → Collections.Supply D := collectionDefaults) : CollectionModel t :=
  ⟨off, fun _ h r => ⟨h.mathematical t r (partialChoices t (off _)), rfl⟩⟩

theorem CollectionModel.eq_full {t} (m : CollectionModel t) : m = fullCollections t m.off := by
  cases m with | mk off supply =>
    unfold fullCollections; congr 1
    funext D h r; exact Subtype.ext (supply D h r).property

/-- Each optional interpretation is independent of the others. -/
structure Profile (target : Surface.Target) where
  predicates? : Option ((D : TypeModel) → Predicates D) := none
  reals? : Option (RealModel target) := none
  description? : Option Structural.Description.Operator := none
  collections? : Option (CollectionModel target) := none
  words? : Option Word.Configuration := none

/-- Datatype and witness evidence refers to the *same* final carrier table. -/
structure Prepared (target : Surface.Target) where
  groups : Datatype.Adapter.Prepared
  layouts : Layouts
  size : WordSelection
  backend : Word.Backend
  selected : backend.target = target
  retained : Datatype.Agrees fixed groups.types (base size)
  widths : Datatype.Agrees (widthHeads size) groups.types (base size)
  witnessFields : List TypeCtor
  witnesses : layouts.Realizes witnessFields groups.types
  abstracts : List (Directives.Linker.Carriers.Binding groups.types groups.ledger.heads) := []
  results? : Option (Results groups.types)
  predicates? : Option (Predicates groups.types) := none
  reals? : Option (RealModel target) := none
  description? : Option Structural.Description.Operator := none
  collections? : Option (CollectionModel target) := none

variable {t : Surface.Target} (p : Prepared t)

abbrev Prepared.types := p.groups.types

/-- Select the classical predicate model before starting the first file.
The executable preparation leaves this component empty. -/
noncomputable def fullPredicates (D : TypeModel) : Predicates D :=
  ⟨@Indreln.Compile.quantifierModel D, rfl⟩

/-- Classical predicates, exact reals, unique description and the
mathematical collection catalogue. Foreign operations remain absent. -/
noncomputable def mathematical (t : Surface.Target) : Profile t where
  predicates? := some fullPredicates
  reals? := some (fullReals t)
  description? := some Structural.Description.full
  collections? := some (fullCollections t)

theorem Predicates.eq_full {D} (model : Predicates D) : model = fullPredicates D :=
  Subtype.ext model.property

def Prepared.withPredicates (full? : Option ((D : TypeModel) → Predicates D)) : Prepared t :=
  match full? with
  | none => p
  | some q => { p with predicates? := some (q p.types) }

theorem Prepared.scalars : Scalar.Realizes p.types :=
  (Scalar.realizes_types _).congr fun c hc => p.retained c (by simp [fixed, hc])

theorem Prepared.words : Numbers.FixedTypes.Realizes p.types :=
  fun c hc => (p.retained c (List.mem_append_right _ hc)).trans (Numbers.FixedTypes.realizes_types _ c hc)

theorem Prepared.rationals : Numbers.Rational.Realizes p.types :=
  ⟨⟨p.scalars, p.words⟩, p.retained Numbers.Rational.head (by decide)⟩

theorem Prepared.realTypes : Numbers.Rational.types (realBase p.types) = p.types :=
  Numbers.Fields.Realizes.eq_types ⟨p.rationals, p.retained realHead (by decide)⟩

theorem Prepared.machine : (wordProfile p.size).Realizes p.types :=
  ⟨p.scalars, p.words, p.retained Word.wordHead (by decide), p.retained Word.itselfHead (by decide),
    fun _ _ h => (p.widths _ (width_mem h)).trans ((wordProfile p.size).index_operator _ _ _ h)⟩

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

def resultCarriers {D : TypeModel} {size} (u : D.interpret unitHead = (base size).interpret unitHead)
    (m : D.interpret maybeHead = (base size).interpret maybeHead) : Results D where
  unit := Equiv.cast (congrArg (fun f : unitHead.Meaning => (f Fin.elim0 Fin.elim0).carrier) u.symm)
  maybe a := Equiv.cast (congrArg (fun f : maybeHead.Meaning => (f Fin.elim0 (fun _ => a)).carrier) m.symm)

/-- Freeze the datatype interpretation before installing nominal witness
trees. The protected heads include the library and all allocated groups. -/
structure Allocation (I : TypeModel) (hs : List TypeCtor) (ls : Layouts) extends Abstract.Plan I hs where
  fields : List TypeCtor
  realizes : ls.Realizes fields plan.types

def allocate {I : TypeModel} {hs : List TypeCtor} (ls : Layouts) (original : Datatype.Adapter.Protected I hs) :
    Check (Allocation I hs ls) :=
  let q := Abstract.allocate original
  if empty : ls.isEmpty then
    .ok ⟨q, [], by have := List.isEmpty_iff.mp empty; subst ls; intro _ _ _ _ _ _ h; cases h⟩
  else
    let old := q.plan.ledger.heads
    if fresh : ∀ c ∈ old, (ls.lookup c).isNone then
      have same := ls.over_agrees q.plan.types old (fun k hk => Option.isNone_iff_eq_none.mp (fresh k hk))
      let r := q.extend (ls.over q.plan.types) (ls.heads ++ old) (fun _ hc => List.mem_append_right _ hc) same
      .ok ⟨r, old, ls.over_realizes q.plan.types old same⟩
    else reject default "relation witness conflicts with a protected type"

/-- Build all runtime codecs at the final carrier interpretation. -/
def finish (profile : Profile t) (full? : Option ((D : TypeModel) → Predicates D)) (reals? : Option (RealModel t))
    (backend : {b : Word.Backend // b.target = t}) (ls : Layouts) (size : WordSelection)
    (reserved : List TypeCtor) (a : Allocation (base size) (fixed ++ (widthHeads size ++ reserved)) ls) : Prepared t :=
  let base := Standard.base size
  let hs := fixed ++ (widthHeads size ++ reserved)
  let q := a.toPlan
  have same : Datatype.Agrees hs q.plan.types base := q.agrees
  have kept : Datatype.Agrees fixed q.plan.types base := fun c hc => same c (List.mem_append_left _ hc)
  { groups := q.plan, abstracts := q.bindings, layouts := ls, retained := kept
    size, backend := backend.val, selected := backend.property
    reals? := reals? <|> profile.reals?
    description? := profile.description?
    collections? := profile.collections?
    predicates? := (full? <|> profile.predicates?).map (fun model => model q.plan.types)
    widths := fun c hc => same c (List.mem_append_right _ (List.mem_append_left _ hc))
    witnessFields := a.fields, witnesses := a.realizes
    results? := if h : maybeHead ∈ hs then
      some (resultCarriers (kept unitHead (by decide)) (same maybeHead h))
    else (Structural.findGroup q.plan Structural.Maybe.schema).map fun g =>
      Structural.Maybe.results g.property (Equiv.cast
        (congrArg (fun f : unitHead.Meaning => (f Fin.elim0 Fin.elim0).carrier)
          (kept unitHead (by decide)).symm)) }

/-- The scalar and word backend of a standard selection. -/
def backend? (t : Surface.Target) : Option {b : Word.Backend // b.target = t} :=
  match t with
  | .hol => some ⟨.hol ⟨fun _ _ => 0⟩, rfl⟩
  | .isabelle => some ⟨.isabelle, rfl⟩
  | _ => none

def initialEnv := Datatype.Source.Env.initial.external [] "vector" Numeric.Source.vectorProfile

/-- First propose witness layouts, then allocate datatype groups in file
order. Neither pass installs any values or accepts a declaration for the linker. -/
def prepare (target : Surface.Target) (fs : List Surface.File)
    (full? : Option ((D : TypeModel) → Predicates D) := none)
    (reals? : Option (RealModel target) := none) (profile : Profile target := {}) : Check (Prepared target) :=
  match backend? target with
  | none => reject default "expected a HOL or Isabelle target"
  | some backend => (Layouts.prepare target fs).bind fun ls =>
    let size := WordSelection.mk (wordSize fs) profile.words?
    let base := Standard.base size
    let hs := fixed ++ (widthHeads size ++ reservedHeads fs)
    match Datatype.Adapter.prepareOver target base fs hs builtins initialEnv with
    | .ok plan => (allocate ls plan).map (finish profile full? reals? backend ls size (reservedHeads fs))
    | .error e => .error e

end
end Silmaril.Logic.Lem.Standard
