module

public import Silmaril.Logic.Lem.Elaboration.Scope.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Basis
public import Silmaril.Logic.Lem.Recursion.Iteration.Kernel
public import Silmaril.Logic.Lem.Recursion.NatMatch.Program
import Silmaril.Logic.Lem.Core.Thms

/-! # Typed linking by conservative, nonrecursive definition extensions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

abbrev Entry (F : Fragment) := Σ s : Scheme, F.Const s

def Entry.map {F G : Fragment} (f : Hom F G) (c : Entry F) : Entry G :=
  ⟨c.1, f _ c.2⟩

inductive Single (s : Scheme) : Scheme → Type where
  | fresh : Single s s

def single (s : Scheme) : Fragment := ⟨Single s⟩

def Single.symbolEq (s : Scheme) : (single s).SymbolEq
  | _, .fresh, .fresh => some ⟨rfl⟩

abbrev Body (F : Fragment) (s : Scheme) := Term F (Fin.elim0 : Ctx s.arity 0) s.body

def define {F : Fragment} {s : Scheme} (t : Body F s) : Definitions F (single s)
  | _, .fresh => t

/-- The canonical symbol and a closed, well-typed expansion in precisely
the current fragment. Agreement is at every type assignment. -/
structure SavedBody {D : TypeModel} {F : Fragment} (M : @Model D F)
    (lookup : Key → Option (Entry F)) (k : Key) where
  scheme : Scheme
  sym : F.Const scheme
  found : lookup k = some ⟨scheme, sym⟩
  term : Body F scheme
  agrees : ∀ δ, M scheme sym δ = @Term.value _ D F _ M term δ

def SavedBody.map {D : TypeModel} {F G : Fragment} {M : @Model D F} {N : @Model D G}
    {before after k} (i : @Pattern.Includes D G F N M) (b : SavedBody M before k)
    (h : after k = some ⟨b.scheme, i.hom _ b.sym⟩) : SavedBody N after k :=
  ⟨b.scheme, i.hom _ b.sym, h, b.term.map i.hom, by
    intro δ
    simp only [Term.value, Term.eval_map, i.agrees]
    exact (congrFun (congrFun (congrFun i.agrees b.scheme) b.sym) δ).trans (b.agrees δ)⟩

/-- Keep the scheme and expansion together when comparing terms
across extension boundaries. -/
abbrev Expansion (F : Fragment) := Σ s : Scheme, Body F s

def Expansion.map {F G : Fragment} (f : Hom F G) (b : Expansion F) : Expansion G :=
  ⟨b.1, b.2.map f⟩

def SavedBody.expansion {D : TypeModel} {F : Fragment} {M : @Model D F} {lookup k}
    (b : SavedBody M lookup k) : Expansion F :=
  ⟨b.scheme, b.term⟩

/-- Families occupy the same lexical namespace as ordinary symbols.
No specialization stands in for the identity of a family. -/
abbrev FamilyTable (F : Fragment) := List (Key × Numeric.Family F)

def mapFamilies {F G} (f : Hom F G) (xs : FamilyTable F) : FamilyTable G :=
  xs.map fun (k, b) => (k, b.map f)

/-- The chosen interpretation is shared by all adapters in one development.
In particular, a datatype adapter can require a realization at these carriers. -/
structure Frame where
  frag : Fragment
  data : Hom Data.fragment frag
  lists : Hom Lists.fragment frag
  lookup : Key → Option (Entry frag)
  types : TypeModel
  runtime : @Model types frag
  bodyAt : (k : Key) → Option (SavedBody runtime lookup k) := fun _ => none
  Note : Type := Empty
  notes : List Note := []
  families : FamilyTable frag := []

def Frame.familyAt (w : Frame) (k : Key) : Option (Numeric.Family w.frag) := w.families.lookup k

def Frame.runtimeAt (w : Frame) {D : TypeModel} (h : w.types = D) : @Model D w.frag :=
  h ▸ w.runtime

/-- One child judgment, including the locals in scope beneath any binders. -/
structure Premise (F : Fragment) (ps : List String) where
  locals : List String
  ctx : Ctx ps.length locals.length
  node : Surface.ExprNode
  type : Ty ps.length
  term : Term F ctx type

/-- A declaration premise records its frozen scope, type parameters
and the complete typed judgment. -/
structure DeclPremise (F : Fragment) where
  scope : Namespace
  params : List String
  child : Premise F params

/-- A source-facing scheme may omit dictionary arguments. Its declaring
component proposes the extra universally quantified inputs at a use. -/
abbrev SourceInputs (s : Scheme) :=
  {n : Nat} → (Fin s.arity → Ty n) → List (String × Ty n)

/-- A failed search refuses the whole use, including composite prerequisites. -/
abbrev ClaimInputs (s : Scheme) :=
  {n : Nat} → (Fin s.arity → Ty n) → Option (List (String × Ty n))

/-- A qualified family can expose an explicit prefix of hidden arguments.
The reader checks the reconstructed profile against the installed family. -/
structure FamilyInputs where
  plain : Numeric.FamilyProfile
  hidden : List (Numeric.Ty plain.arity plain.lengths)

def FamilyInputs.lower (x : FamilyInputs) : Numeric.FamilyProfile :=
  ⟨_, _, x.plain.scheme.ranges, x.hidden.foldr Numeric.Ty.arr x.plain.scheme.body⟩

/-- Fix admissible source rules *before* running a checker. Rules are
predicates on actual syntax, scope, symbols and the designated model. -/
structure Rules where
  target : Surface.Target
  Note : Type := Empty
  builtins : List TypeCtor := scalarTypes
  typeBindings : List (String × Datatype.Source.Entry) := []
  basis : (D : TypeModel) → Basis D := Basis.empty
  /-- Recover a public scheme from a visible declaration and its current
  installed scheme. Used only to propose type arguments in claims. -/
  sourceScheme : Namespace → Key → Scheme → Option (Σ s, SourceInputs s) := fun _ _ _ => none
  /-- Project the history at this job. A component may recover the
  original qualification even when the spelling has since changed. -/
  claimScheme : List Note → Frame → Namespace → Key → Scheme → Option (Σ s, ClaimInputs s) :=
    fun _ _ ns k s => (sourceScheme ns k s).map fun ⟨q, args⟩ => ⟨q, fun σ => some (args σ)⟩
  /-- Project the original qualified family from a typed declaration note. -/
  familyInputs : Note → Option (Key × FamilyInputs) := fun _ => none
  /-- Reserve overlapping forms (such as overloaded names) for recursive
  hook dispatch even when a surrounding tree could be inferred in one pass. -/
  reserved : Namespace → Surface.ExprNode → Bool := fun _ _ => false
  expression : (w : Frame) → Namespace → (ps ls : List String) →
    (Γ : Ctx ps.length ls.length) → Surface.ExprNode → (a : Ty ps.length) →
    Term w.frag Γ a → Prop := fun _ _ _ _ _ _ _ _ => False
  step : (w : Frame) → Namespace → (ps ls : List String) →
    (Γ : Ctx ps.length ls.length) → Surface.ExprNode → (a : Ty ps.length) →
    Term w.frag Γ a → List (Premise w.frag ps) → Prop := fun _ _ _ _ _ _ _ _ _ => False
  declaration : Frame → Scope → Surface.Decl → Publication → Frame → Prop :=
    fun _ _ _ _ _ => False
  declarationStep : (w : Frame) → Scope → Surface.Decl → Publication → Frame →
    List (DeclPremise w.frag) → Prop := fun _ _ _ _ _ _ => False

def Rules.initialTypes (r : Rules) : Publication :=
  {types := r.builtins, typeBindings := r.typeBindings}

def Rules.validTypes (r : Rules) : Bool :=
  validBuiltins r.builtins && r.initialTypes.valid {path := [], visible := .mk [] [] []}

def NoteType : Option Rules → Type
  | none => Empty
  | some r => r.Note

/-- Visibility is file-local. This table contains only canonical identities. -/
structure World where
  frag : Fragment
  symbolEq : frag.SymbolEq := .unknown
  data : Hom Data.fragment frag
  lists : Hom Lists.fragment frag
  lookup : Key → Option (Entry frag)
  model : [TypeModel] → Model frag
  types : TypeModel := TypeModel.unit
  runtime : @Model types frag := @model types
  observe : Observe runtime := .unknown
  bodyAt : (k : Key) → Option (SavedBody runtime lookup k) := fun _ => none
  /-- Preferred certified expansion. The frame always retains the original body. -/
  inlineAt : (k : Key) → Option (SavedBody runtime lookup k) := bodyAt
  rules : Option Rules := none
  notes : List (NoteType rules) := []
  /-- Groupings established after layout. Visibility still requires a
  resolution in the current namespace. Store only ambiguous schemes. -/
  inferred : List (Key × Shape.Binding) := []
  families : FamilyTable frag := []
  dataLaw : rules.isSome → @Model.reduct types _ _ data runtime = @Data.model types :=
    by intro h; cases h
  listsLaw : rules.isSome → @Model.reduct types _ _ lists runtime = @Lists.model types :=
    by intro h; cases h
  basis : (r : Rules) → rules = some r →
    @Pattern.Includes types _ _ runtime (r.basis types).reference := by intro r h; cases h

def World.frame (w : World) : Frame :=
  ⟨w.frag, w.data, w.lists, w.lookup, w.types, w.runtime, w.bodyAt, NoteType w.rules, w.notes, w.families⟩

def World.familyAt (w : World) (k : Key) : Option (Numeric.Family w.frag) := w.families.lookup k

def World.validFamilies (w : World) : Bool :=
  let keys := w.families.map Prod.fst
  decide keys.Nodup && keys.all fun k => validKey k && (w.lookup k).isNone

/-- Check a batch of ordinary names before choosing their implementation.
No private or public slot may overlap a numeric family. -/
def World.compatibleNames {F : Fragment} (w : World) (names : Key → Option (Entry F)) : Bool :=
  w.validFamilies && (w.families.map Prod.fst).all (fun k => (names k).isNone)

/-- Change expansion at exactly one canonical key. The symbol, runtime,
original definition and metadata are untouched. -/
def World.replace (w : World) (k : Key) (b : SavedBody w.runtime w.lookup k) : World :=
  {w with inlineAt := fun x => if h : k = x then some (h ▸ b) else w.inlineAt x}

/-- Read the newest notes first. Metadata confers no source visibility. -/
def World.notesFor (w : World) {r} (hr : w.rules = some r) : List r.Note :=
  w.notes.map (cast (congrArg NoteType hr))

def World.prepend (w : World) (n : NoteType w.rules) : World :=
  {w with notes := n :: w.notes}

def World.noteOf (w : World) {r} (hr : w.rules = some r) (n : r.Note) : NoteType w.rules :=
  cast (congrArg NoteType hr.symm) n

/-- View the designated runtime on the common carriers of an earlier world. -/
def World.runtimeAt (w : World) {D : TypeModel} (h : w.types = D) : @Model D w.frag :=
  h ▸ w.runtime

/-- Both hooks receive exactly the two equalities needed here. -/
def World.includes (w : World) {r D} (hr : w.rules = some r) (hd : w.types = D) :
    @Pattern.Includes D _ _ (w.runtimeAt hd) (r.basis D).reference :=
  match D, hd with
  | _, rfl => w.basis r hr

def World.dataIncludes (w : World) {r D} (hr : w.rules = some r) (hd : w.types = D) :
    @Pattern.Includes D _ _ (w.runtimeAt hd) (@Data.model D) :=
  match D, hd with
  | _, rfl => @Pattern.Includes.mk w.types _ _ w.runtime (@Data.model w.types) w.data (w.dataLaw (by simp [hr]))

def World.listsIncludes (w : World) {r D} (hr : w.rules = some r) (hd : w.types = D) :
    @Pattern.Includes D _ _ (w.runtimeAt hd) (@Lists.model D) :=
  match D, hd with
  | _, rfl => @Pattern.Includes.mk w.types _ _ w.runtime (@Lists.model w.types) w.lists (w.listsLaw (by simp [hr]))

def World.initial : World where
  frag := Data.fragment.sum Lists.fragment
  symbolEq := Data.symbolEq.sum Lists.symbolEq
  data := Hom.left
  lists := Hom.right
  lookup _ := none
  model := fun [_] => Data.model.sum Lists.model

def World.start (r : Rules) (D : TypeModel) : World where
  frag := World.initial.frag.sum (r.basis D).frag
  symbolEq := World.initial.symbolEq.sum (r.basis D).symbolEq
  data := World.initial.data.comp Hom.left
  lists := World.initial.lists.comp Hom.left
  lookup _ := none
  types := D
  rules := some r
  listsLaw _ := rfl
  dataLaw _ := rfl
  model := fun [_] => World.initial.model.sum (r.basis D).abstractModel
  runtime := @Model.sum D _ _ (@World.initial.model D) (r.basis D).implementation
  observe := Observe.sum .unknown (r.basis D).observe
  basis _ h := (Option.some.inj h) ▸ ⟨Hom.right, (r.basis D).correct⟩

def World.extendAt (w : World) (k : Key) (s : Scheme) (t : Body w.frag s)
    (saved : (x : Key) → Option (SavedBody w.runtime w.lookup x)) (x : Key) :
    Option (SavedBody (@Definitions.extend w.types _ _ (define t) w.runtime)
      (fun y => if y = k then some ⟨s, .inr .fresh⟩ else (w.lookup y).map (Entry.map Hom.left)) x) :=
  letI := w.types
  if h : x = k then
    some ⟨s, .inr .fresh, by simp [h], t.map Hom.left, by
      intro δ
      simp only [Term.value, Term.eval_map]
      rfl⟩
  else (saved x).map fun b => b.map ⟨Hom.left, rfl⟩ (by simp [h, b.found, Entry.map])

def World.extend (w : World) (k : Key) (s : Scheme) (t : Body w.frag s)
    (group : Option (Shape.Scheme s) := none) : World where
  inferred := match group with
    | none => w.inferred
    | some x => (k, ⟨s, x⟩) :: w.inferred
  frag := w.frag.sum (single s)
  symbolEq := w.symbolEq.sum (Single.symbolEq s)
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup x := if x = k then some ⟨s, .inr .fresh⟩ else (w.lookup x).map (Entry.map Hom.left)
  model := fun [_] => (define t).extend w.model
  types := w.types
  runtime := @Definitions.extend w.types _ _ (define t) w.runtime
  observe := w.observe.sum (fun _ _ => .definition k)
  families := mapFamilies Hom.left w.families
  bodyAt := w.extendAt k s t w.bodyAt
  inlineAt := w.extendAt k s t w.inlineAt
  rules := w.rules
  notes := w.notes
  listsLaw := w.listsLaw
  dataLaw := w.dataLaw
  basis r hr :=
    letI := w.types
    includeThrough (N := w.runtime) ⟨Hom.left, rfl⟩ (w.basis r hr)

/-- Optional evidence for an installed monomorphic fixed point.
The checked body lives in the preceding world with just the recursive
function bound. The law names the actual implementation symbol. -/
structure FixedBody (w : World) (F : Fragment) (a : Ty 0) where
  sym : F.Const ⟨0,a⟩
  body : Term w.frag (Ctx.push Fin.elim0 a) a

def FixedBody.Equation {w : World} {F : Fragment} {a : Ty 0}
    (b : FixedBody w F a) (M : @Model w.types F) : Prop :=
  letI := w.types
  let f := M _ b.sym Fin.elim0
  f = (Term.lam b.body).value w.runtime Fin.elim0 f

/-- A polymorphic natural-number program with inputs in the preceding world. -/
structure NatProgram (w : World) (F : Fragment) (k : Recursion.NatMatch.Kind) where
  key : Key
  sym : F.Const ⟨1,k.type⟩
  program : Recursion.NatMatch.Program w.frag k

def NatProgram.Equation {w : World} {F : Fragment} {k}
    (p : NatProgram w F k) (names : Key → Option (Entry F)) (M : @Model w.types F) : Prop :=
  letI := w.types
  names p.key = some ⟨_,p.sym⟩ ∧ ∀ δ, M _ p.sym δ = p.program.value w.runtime δ

/-- Share the two terms of an installed iteration with clients.
The law fixes the implementation at *every* type and dictionary. -/
structure IterationProgram (w : World) (F : Fragment) (k : Recursion.Iteration.Kind) where
  key : Key
  arity : Nat
  dict : Ty arity
  state : Ty arity
  sym : F.Const ⟨arity, .arr dict (k.type state)⟩
  kernel : Recursion.Iteration.Kernel w.frag dict state

def IterationProgram.Equation {w F k} (p : IterationProgram w F k)
    (names : Key → Option (Entry F)) (M : @Model w.types F) : Prop :=
  letI := w.types
  names p.key = some ⟨_,p.sym⟩ ∧ ∀ δ, p.kernel.Implements w.runtime δ k (M _ p.sym δ)

abbrev BoundedProgram (w : World) (F : Fragment) := IterationProgram w F .bounded

def BoundedProgram.Equation {w : World} {F : Fragment} (p : BoundedProgram w F)
    (names : Key → Option (Entry F)) (M : @Model w.types F) : Prop :=
  letI := w.types
  names p.key = some ⟨_,p.sym⟩ ∧ ∀ δ, M _ p.sym δ = p.kernel.bounded w.runtime δ

/-- A batch of fresh primitives. Its implementation must equal the
reference on *all* symbols and type assignments. The adapter rule must
justify that reference against the source at the selected target. -/
structure Primitives (w : World) where
  frag : Fragment
  symbolEq : frag.SymbolEq := .unknown
  names : Key → Option (Entry frag)
  fresh : ∀ k c, names k = some c → w.lookup k = none
  unique : ∀ k l c, names k = some c → names l = some c → k = l
  reference : @Model w.types frag
  implementation : @Model w.types frag
  correct : implementation = reference
  /-- Interpretations at arbitrary carriers for the generic term fold.
  Evaluation of adapted sources uses the designated implementation. -/
  abstractModel : [TypeModel] → Model frag
  families : FamilyTable frag := []
  /-- Retain a proved equation without changing lookup, reduction or runtime. -/
  fixedBody? : Option (Σ a, FixedBody w frag a) := none
  fixedLaw : ∀ x ∈ fixedBody?, x.2.Equation reference := by simp
  iteration? : Option (Σ k, IterationProgram w frag k) := none
  iterationLaw : ∀ x ∈ iteration?, x.2.Equation names reference := by simp
  natProgram? : Option (Σ k, NatProgram w frag k) := none
  natLaw : ∀ x ∈ natProgram?, x.2.Equation names reference := by simp

def Primitives.iterationAt? {w} (p : Primitives w) (k : Recursion.Iteration.Kind) :
    Option {z : IterationProgram w p.frag k // z.Equation p.names p.reference} := do
  let ⟨⟨j, z⟩, seen⟩ ← p.iteration?.attach
  if h : j = k then
    return ⟨h ▸ z, by cases h; exact p.iterationLaw ⟨_, z⟩ seen⟩
  else none

def Primitives.bounded? {w} (p : Primitives w) : Option (BoundedProgram w p.frag) :=
  (p.iterationAt? .bounded).map Subtype.val

theorem Primitives.boundedLaw {w} (p : Primitives w) (z : BoundedProgram w p.frag)
    (seen : z ∈ p.bounded?) : BoundedProgram.Equation z p.names p.reference := by
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp seen
  exact a.property

def World.batchAt (w : World) {F : Fragment} (names : Key → Option (Entry F)) (M : @Model w.types F)
    (saved : (x : Key) → Option (SavedBody w.runtime w.lookup x)) (x : Key) :
    Option (SavedBody (@Model.sum w.types _ _ w.runtime M)
      (fun y => match names y with
        | some c => some (c.map Hom.right)
        | none => (w.lookup y).map (Entry.map Hom.left)) x) :=
  letI := w.types
  if h : names x = none then
    (saved x).map fun b => b.map ⟨Hom.left, rfl⟩ (by simp [h, b.found, Entry.map])
  else none

/-- Share the same frame construction between certified primitive batches
and the model used to specify a batch independently of its implementation. -/
def World.batch (w : World) {F : Fragment} (names : Key → Option (Entry F))
    (M : @Model w.types F) (generic : [TypeModel] → Model F)
    (families : FamilyTable F := []) (symbolEq : F.SymbolEq := .unknown) : World where
  frag := w.frag.sum F
  symbolEq := w.symbolEq.sum symbolEq
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup k := match names k with
    | some c => some (c.map Hom.right)
    | none => (w.lookup k).map (Entry.map Hom.left)
  model := fun [_] => w.model.sum generic
  types := w.types
  runtime := @Model.sum w.types _ _ w.runtime M
  observe := w.observe.sum .unknown
  families := mapFamilies Hom.left w.families ++ mapFamilies Hom.right families
  inferred := w.inferred
  bodyAt := w.batchAt names M w.bodyAt
  inlineAt := w.batchAt names M w.inlineAt
  rules := w.rules
  notes := w.notes
  listsLaw := w.listsLaw
  dataLaw := w.dataLaw
  basis r hr :=
    letI := w.types
    includeThrough (N := w.runtime) ⟨Hom.left, rfl⟩ (w.basis r hr)

def World.install (w : World) (p : Primitives w) : World :=
  w.batch p.names p.implementation p.abstractModel p.families p.symbolEq

/-- Evidence for the successive additions made while linking declarations and files. -/
inductive Extension : World → World → Type 1 where
  | id (w : World) : Extension w w
  | note (w : World) (n : NoteType w.rules) : Extension w (w.prepend n)
  | replace (w : World) (k : Key) (b : SavedBody w.runtime w.lookup k) : Extension w (w.replace k b)
  | add (w : World) (k : Key) (s : Scheme) (t : Body w.frag s)
      (fresh : w.lookup k = none) (group : Option (Shape.Scheme s) := none) : Extension w (w.extend k s t group)
  | install (w : World) (p : Primitives w) (enabled : w.rules.isSome) :
      Extension w (w.install p)
  | comp {u v w} : Extension u v → Extension v w → Extension u w

def Extension.hom {u v : World} : Extension u v → Hom u.frag v.frag
  | .id _ | .note .. | .replace .. => Hom.id _
  | .add .. | .install .. => Hom.left
  | .comp e f => e.hom.comp f.hom

/-- The designated observation follows its symbol through every later
extension, including renaming across fresh primitive batches. -/
theorem Extension.observe {w v : World} (e : Extension w v) (s : Scheme) (c : w.frag.Const s) :
    HEq (v.observe s (e.hom s c)) (w.observe s c) := by
  induction e with
  | id | note | replace | add | install => rfl
  | comp f g ih jh => exact (jh _).trans (ih _)

/-- An alternate expansion is stable until the next replacement at its own key. -/
def Extension.replaced {w v : World} : Extension w v → List Key
  | .replace _ k _ => [k]
  | .comp f g => f.replaced ++ g.replaced
  | _ => []

theorem Extension.rules_eq {w v : World} (f : Extension w v) : v.rules = w.rules := by
  induction f with
  | id | note | replace | add | install => rfl
  | comp _ _ h g => exact g.trans h

theorem Extension.types_eq {w v : World} (f : Extension w v) : v.types = w.types := by
  induction f with
  | id | note | replace | add | install => rfl
  | comp _ _ h g => exact g.trans h

/-- A proposal for one declaration, checked against the policy from the
initial world. The linker checks the advertised symbols separately. -/
structure Installation (w : World) (s : Scope) (d : Surface.Decl) (p : Publication) where
  world : World
  extension : Extension w world
  justified : ∃ r, w.rules = some r ∧ r.declaration w.frame s d p world.frame

def Publication.providedValues (p : Publication) (s : Scope) (before after : World) : Bool :=
  p.values.all fun x =>
    (before.lookup (s.key x)).isNone && match after.lookup (s.key x) with
    | none => false
    | some sym => (s.pending.lookup x).all fun sig => decide (sig.scheme = sym.1)

def Publication.providedFamilies (p : Publication) (s : Scope) (before after : World) : Bool :=
  after.validFamilies && p.families.all fun x =>
    (before.familyAt (s.key x)).isNone && match after.familyAt (s.key x) with
    | none => false
    | some fam => (s.pendingFamilies.lookup x).all fun sig => decide (sig.profile = fam.profile)

/-- Alternate spellings share a preceding identity or a primary spelling
explicitly advertised by the same job. Check the two channels separately. -/
def Publication.provided (p : Publication) (s : Scope) (before after : World) : Bool :=
  p.providedValues s before after && p.providedFamilies s before after &&
    p.aliases.all fun (_, k) =>
      (((before.lookup k).isSome || (p.values.map s.key).contains k) && (after.lookup k).isSome) ||
      (((before.familyAt k).isSome || (p.families.map s.key).contains k) && (after.familyAt k).isSome)

abbrev ClosedBool (F : Fragment) := Term F (Fin.elim0 : Ctx 0 0) .bool

end Silmaril.Logic.Lem.Elaboration
