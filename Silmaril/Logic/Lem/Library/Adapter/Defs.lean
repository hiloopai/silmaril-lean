module

public import Silmaril.Logic.Lem.Elaboration.World.Carriers
public import Silmaril.Logic.Lem.Library.Adapter.Equations
public import Silmaril.Logic.Lem.Library.Adapter.Source
public import Silmaril.Logic.Lem.Library.Scalar.Symbols
public import Silmaril.Logic.Lem.Directives.Elaborate

/-! # Standard library policy for the extensible source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration

def symbols : List Symbol :=
  externals ++ Boolean.ops.map .boolean

def Symbol.name (e : Symbol) : String := e.key.getLastD ""

def Symbol.publication (e : Symbol) : Publication := {values := [e.name]}

def booleanAlias (s : Scope) (o : Boolean.Op) :=
  s.aliases.find? fun x => s.exports.values.lookup x == some o.key

/-- An external symbol is an explicit interpretation of a scoped val. A Boolean
definition has the additional obligation to justify its own selected body. -/
inductive Origin (t : Surface.Target) (w : Frame) (s : Scope) (d : Surface.Decl) : Symbol → Prop
  | external {e} : SpecifiesExternal s.visible s.path e d.val →
      s.available e.name = true → Origin t w s d e
  | boolean {o x rhs} : Boolean.binding? t d.val = some (x, rhs) → s.key x.val = o.key →
      booleanAlias s o = o.names.2 → (s.pending.lookup x.val).map Signature.scheme = some ⟨0, o.ty⟩ →
      Equation s.visible o rhs w → Origin t w s d (.boolean o)

/-- Record only presentation and replacement sites for these library modules.
The full node remains in the installation job. No foreign text acquires a meaning. -/
def libraryModule (path : Key) : Bool :=
  [["Assert_extra"], ["Bool"], ["Debug"], ["Num"], ["String"]].contains path

/-- These theory imports remain obligations. They add no keys to the runtime. -/
def failureImports : Surface.Target → Option (List String)
  | .hol => some ["stringTheory", "lemTheory"]
  | .isabelle => some ["$LIB_DIR/Lem"]
  | _ => none

/-- Selected open imports of the primitive library modules. Preserve
the source order and exact module path. Nothing here interprets a theory. -/
def primitiveImports : Surface.Target → Key → Option (List String)
  | t, ["Assert_extra"] => failureImports t
  | .hol, ["Basic_classes"] => some ["ternaryComparisonsTheory"]
  | .hol, ["String"] => some ["lemTheory", "stringTheory"]
  | .hol, ["Num"] => some ["integerTheory", "intReduce", "wordsTheory", "wordsLib",
      "ratTheory", "realTheory", "intrealTheory", "transcTheory"]
  | .isabelle, ["Num"] => some ["HOL-Library.Word", "Complex_Main"]
  | _, _ => none

/-- Top-level library names at rems-project/lem 3802cb0. Keep their
dedicated import policies, including the groups with several theories. -/
def libraryOwners : List String :=
  ["Assert_extra", "Basic_classes", "Bool", "Debug", "Either", "Function", "Function_extra",
   "List", "List_extra", "Machine_word", "Map", "Map_extra", "Maybe", "Maybe_extra", "Num",
   "Num_extra", "Pervasives", "Pervasives_extra", "Relation", "Set", "Set_extra", "Set_helpers",
   "Show", "Show_extra", "Sorting", "String", "String_extra", "Transform", "Tuple", "Word"]

/-- The client imports illustrated by the Lem manual (§4.3.2 and §8.1).
Record only the exact selected singleton. The token is never expanded or evaluated. -/
def clientImports : Surface.Target → Option (List String)
  | .hol => some ["set_relationTheory"]
  | .isabelle => some ["$LIB_DIR/Lem"]
  | _ => none

def theoryImports (t : Surface.Target) : Key → Option (List String)
  | [owner] => if owner ∈ libraryOwners then primitiveImports t [owner] else clientImports t
  | _ => none

def importSite : Publication := {metadata := ["backend imports"]}
def renameSite : Publication := {metadata := ["module rename"]}
def repSite (e : Symbol) : Publication := {metadata := ["target_rep " ++ e.name]}

inductive Declaration (t : Surface.Target) (base : TypeModel) (w : Frame) (s : Scope) :
    Surface.Decl → Publication → Frame → Prop where
  | symbol {e d v} : Origin t w s d e → w.lookup e.key = none →
      e.Realized base v → Declaration t base w s d e.publication v
  | opaqueType {span decl c} : Scalar.Declares s.path decl c →
      Declaration t base w s ⟨span, .types [decl]⟩ {types := [c]} w
  | imports {span ts names} : selected t ts = true → theoryImports t s.path = some names →
      Declaration t base w s ⟨span, .backendModules .openImport ts names⟩ importSite w
  | rename {span ts name} : libraryModule s.path = true → selected t ts = true →
      Declaration t base w s ⟨span, .directive (.renameModule ts name)⟩ renameSite w
  | representation {span dst id xs rhs} (e : Symbol) : selected t (.only [dst]) = true →
      s.key e.name = e.key → s.visible.Resolves (components id) e.key → (w.lookup e.key).map Sigma.fst = some e.scheme →
      Directives.operandsOK .function (Directives.arity e.scheme.body) xs rhs →
      Declaration t base w s ⟨span, .directive (.termRep dst .function id xs rhs)⟩ (repSite e) w

/-- Descent may use these three integer operations after unfolding
aliases and selecting dictionary fields. No source names enter the evidence. -/
def scalarObservations (base : TypeModel) : Observe (Scalar.model base)
  | _, .external (.comparison .integer .gt) => .integer Scalar.integer .gt rfl rfl (fun _ => HEq.rfl)
  | _, .external (.arithmetic .integer .add) => .integer Scalar.integer .add rfl rfl (fun _ => HEq.rfl)
  | _, .external (.arithmetic .integer .minus) => .integer Scalar.integer .sub rfl rfl (fun _ => HEq.rfl)
  | _, _ => .opaque

def rules (target : Surface.Target) (base : TypeModel) : Rules where
  target := target
  basis D := {Basis.observed (model base) ((scalarObservations base).sum .unknown) D with
    symbolEq := (Basis.onWith (model base) (Scalar.symbolEq.sum .unknown) D).symbolEq}
  reserved _ node := reserved node
  expression fr _ _ _ Γ node a b :=
    ∃ h : fr.types = Scalar.types base, Literal (fr.runtimeAt h) Γ node a b
  declaration w s d p v := prover target = true ∧ Declaration target base w s d p v

/-- Invert a shared policy at one lexical installation. Check both kinds
of rules, including rules with source-expression premises. -/
def Governed (r : Rules) (base : TypeModel) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∀ w v, (r.declaration w s d p v ∨ ∃ cs, r.declarationStep w s d p v cs) →
    (rules r.target base).declaration w s d p v

/-- Every adapter rule applicable to this node respects the scalar equations. -/
def GovernedLiteral (r : Rules) (base : TypeModel) (node : Surface.ExprNode) : Prop :=
  ∀ w ns ps ls Γ a b, (r.expression w ns ps ls Γ node a b ∨ ∃ cs, r.step w ns ps ls Γ node a b cs) →
    (rules r.target base).expression w ns ps ls Γ node a b

/-- A combined policy must include both the permitted rules and the
library interpretation. Rule inclusion alone supplies no symbol meanings. -/
abbrev BasisIn (base : TypeModel) (r : Rules) :=
  @Pattern.Includes (Scalar.types base) _ _ (r.basis (Scalar.types base)).reference (model base)

def ownBasis (target : Surface.Target) (base : TypeModel) : BasisIn base (rules target base) :=
  Basis.onSelf (model base)

variable {t : Surface.Target} {base : TypeModel} {r : Rules}
  (inc : (rules t base).Included r) (basis : BasisIn base r)

def importsAt {D : TypeModel} (h : Scalar.types base = D) (i : Component (rules t base) r D)
    {w : World} (hr : w.rules = some r) (hd : w.types = D) : Imports base w (hd.trans h.symm) :=
  Basis.includeAt (model base) h hd (i.includes hr hd)

theorem importsAt_eq {D : TypeModel} (h : Scalar.types base = D) (i : Component (rules t base) r D)
    {w : World} (hr : w.rules = some r) (hd : w.types = D) :
    importsAt h i hr hd =
      includeThrough ((cast (congrArg (Component (rules t base) r) h.symm) i).includes hr (hd.trans h.symm))
        (ownBasis t base) := by cases h; rfl

def expressionUsing (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base)
    (i : Imports base w hd) :
    ExpressionHook w := fun ns ps _ ls Γ e _ =>
  if !reserved e.val then none else some do
    let ⟨⟨a, u⟩, hu⟩ ← lowerLiteral w i Γ e
    let proof := inc.2.1 w.frame ns ps ls Γ e.val a u ⟨hd, hu⟩
    return ⟨a, Checked.adapt u hr proof⟩

def expression (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base) :
    ExpressionHook w :=
  expressionUsing inc w hr hd (includeThrough (w.includes hr hd) basis)

def representation? (s : Scope) (p : Surface.Path) : Option Symbol := do
  let k ← (s.visible.resolve p.root.span (components p)).toOption
  symbols.find? fun e => e.key == k.val && e.key == s.key e.name

def proposal (t : Surface.Target) (s : Scope) (d : Surface.Decl) : Option Publication := do
  guard (prover t && active t d.val)
  match d.val with
  | .types [decl] => return {types := [(← Scalar.opaque? s.path decl).val]}
  | .spec x .. =>
    let e ← externals.find? fun e => e.key == s.key x.val
    return e.publication
  | .value _ =>
    let (x, _) ← Boolean.binding? t d.val
    let o ← Boolean.ops.find? fun o => o.key == s.key x.val
    return (Symbol.boolean o).publication
  | .backendModules .openImport _ names =>
    guard (theoryImports t s.path == some names)
    return importSite
  | .directive (.renameModule ..) =>
    guard (libraryModule s.path)
    return renameSite
  | .directive (.termRep _ .function p ..) => return repSite (← representation? s p)
  | _ => none

def symbolDefinitionUsing (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base)
    (i : Imports base w hd) :
    (e : Symbol) → {u : Body w.frag e.scheme // e.Realized base (w.extend e.key e.scheme u).frame}
  | .boolean o => ⟨(Symbol.booleanBody o).map w.data, Symbol.realizeBoolean w hr hd o⟩
  | e =>
    letI := Scalar.types base
    ⟨e.body.map i.hom, e.realize i⟩

def symbolDefinition (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base) :=
  symbolDefinitionUsing w hr hd (includeThrough (w.includes hr hd) basis)

/-- Install by definition over the unnamed basis. Ordinary linker freshness
and publication checks apply to every newly named symbol. -/
def exportSymbolUsing (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base)
    (i : Imports base w hd)
    (s : Scope) (d : Surface.Decl) (p : Publication) (ht : prover t = true)
    (e : Symbol) (source : Origin t w.frame s d e) : Check (Installation w s d p) :=
  letI := Scalar.types base
  if pub : p = e.publication then
    match fresh : w.lookup e.key with
    | some _ => reject d.span "duplicate library symbol"
    | none =>
      let body := symbolDefinitionUsing w hr hd i e
      let u := body.val
      let v := w.extend e.key e.scheme u
      have law : Declaration t base w.frame s d p v.frame :=
        pub.symm ▸ .symbol source fresh body.property
      .ok ⟨v, .add w e.key e.scheme u fresh, r, hr, inc.2.2.1 _ _ _ _ _ ⟨ht, law⟩⟩
  else reject d.span "wrong library publication"

def exportSymbol (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base) :=
  exportSymbolUsing inc w hr hd (includeThrough (w.includes hr hd) basis)

def unchanged (w : World) (hr : w.rules = some r) (s : Scope) (d : Surface.Decl)
    (p : Publication) (ht : prover t = true) (h : Declaration t base w.frame s d p w.frame) :
    Check (Installation w s d p) :=
  if p.metadata.any (fun name => (s.exports.symbols.sources.lookup (s.key name)).isSome) then
    reject d.span "duplicate library metadata"
  else .ok ⟨w, .id _, r, hr, inc.2.2.1 _ _ _ _ _ ⟨ht, h⟩⟩

def installUsing (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base)
    (i : Imports base w hd)
    (s : Scope) (d : Surface.Decl) (p : Publication) (ht : prover t = true)
    (go : Recur w s.visible []) : Check (Installation w s d p) :=
  match d with
  | ⟨span, .types [decl]⟩ =>
    match Scalar.opaque? s.path decl with
    | some ⟨c, h⟩ =>
      if pub : p = {types := [c]} then
        unchanged inc w hr s _ p ht (pub.symm ▸ .opaqueType h)
      else reject span "wrong type publication"
    | none => reject span "unknown opaque scalar type"
  | ⟨span, .backendModules .openImport ts names⟩ =>
    if ok : selected t ts = true ∧ theoryImports t s.path = some names ∧ p = importSite then
      unchanged inc w hr s _ p ht (ok.2.2.symm ▸ .imports ok.1 ok.2.1)
    else reject span "unexpected external theory import"
  | ⟨span, .directive (.renameModule ts name)⟩ =>
    if ok : libraryModule s.path = true ∧ selected t ts = true ∧ p = renameSite then
      unchanged inc w hr s ⟨span, .directive (.renameModule ts name)⟩ p ht
        (ok.2.2.symm ▸ .rename ok.1 ok.2.1)
    else reject span "wrong library rename"
  | ⟨span, .directive (.termRep dst .function id xs rhs)⟩ =>
    match representation? s id, s.visible.resolve span (components id) with
    | some e, .ok ⟨k, resolves⟩ =>
      if ok : selected t (.only [dst]) = true ∧ s.key e.name = e.key ∧ k = e.key ∧ p = repSite e ∧
          (w.lookup e.key).map Sigma.fst = some e.scheme ∧
          Directives.operandsOK .function (Directives.arity e.scheme.body) xs rhs then
        unchanged inc w hr s _ p ht (by
          obtain ⟨on, owner, key, pub, found, operands⟩ := ok
          exact pub.symm ▸ .representation e on owner (key ▸ resolves) found operands)
      else reject span "invalid library representation"
    | _, _ => reject span "unresolved library representation"
  | d =>
    if d.val matches .spec .. then
      (checkSpec s.visible s.path (1 + (d.span.stop.offset - d.span.start.offset)) d).bind fun ⟨e, h⟩ =>
        if free : s.available e.name then
          exportSymbolUsing inc w hr hd i s d p ht e (.external h free)
        else reject d.span "conflicting external specification"
    else
      match hb : Boolean.binding? t d.val with
      | none => reject d.span "expected a selected Bool definition"
      | some (x, rhs) =>
        match Boolean.ops.find? (fun o => o.key == s.key x.val) with
        | none => reject d.span "unknown Bool definition"
        | some o =>
          if ok : s.key x.val = o.key ∧ booleanAlias s o = o.names.2 ∧
              (s.pending.lookup x.val).map Signature.scheme = some ⟨0, o.ty⟩ then
            (equation w s.visible o rhs go).bind fun h =>
              exportSymbolUsing inc w hr hd i s d p ht (.boolean o) (.boolean hb ok.1 ok.2.1 ok.2.2 h.down)
          else reject x.span "missing or incorrect Bool specification"

def install (w : World) (hr : w.rules = some r) (hd : w.types = Scalar.types base) :=
  installUsing inc w hr hd (includeThrough (w.includes hr hd) basis)

/-- Use the same incoming symbol map in literal expressions and saved
definitions. Carrier equality is needed only in its agreement proof. -/
def hooksUsing {D} (kept : Scalar.types base = D)
    (input : (w : World) → w.rules = some r → (hd : w.types = D) → Imports base w (hd.trans kept.symm)) :
    Hooks (some r) D where
  expression w hr hd := expressionUsing inc w hr (hd.trans kept.symm) (input w hr hd)
  plan target s d := (proposal target s d).map Except.ok
  install w hr hd s d p go :=
    if ht : prover t then
      if proposal t s d == some p then some (installUsing inc w hr (hd.trans kept.symm) (input w hr hd) s d p ht (go []))
      else none
    else none

def hooks : Hooks (some r) (Scalar.types base) :=
  hooksUsing inc rfl fun w hr hd => includeThrough (w.includes hr hd) basis

/-- Composes by the common linker's `Adapter.combine`. -/
def adapter (target : Surface.Target) (base : TypeModel) :
    Elaboration.Adapter (rules target base) (Scalar.types base) :=
  fun _ c => hooks c.rules (includeThrough c.primitives (ownBasis target base))

/-- A prepared table may extend the initial scalar model, for example with
datatype carriers. Only the eight scalar heads must be preserved. -/
def adapterAt (target : Surface.Target) {D : TypeModel} (h : Scalar.Realizes D) :
    Elaboration.Adapter (rules target D) D :=
  cast (congrArg (Elaboration.Adapter (rules target D)) h.eq_types) (adapter target D)

def standard (target : Surface.Target) (base : TypeModel) :=
  (adapter target base).hooks

end Silmaril.Logic.Lem.Library.Adapter
