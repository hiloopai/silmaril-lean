module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Ranges
public import Silmaril.Logic.Lem.Reconstruction.Language.Compilation
public import Silmaril.Logic.Lem.Reconstruction.Language.Composition
public import Silmaril.Logic.Lem.Reconstruction.Language.Text
public import Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed.Targets
public import Silmaril.Logic.Lem.Reconstruction.Language.Operations
public import Silmaril.Logic.Lem.Reconstruction.Language.Inactive
public import Silmaril.Logic.Lem.Reconstruction.Language.Ordinary
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternNamed
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternNumber
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternNumberRead
public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Implementation
public import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesThms
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Emit
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Ordered
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Imports
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed.Thms

/-! # Lem source families, typing rules and realization obligations

The family classifiers match every constructor of the source datatypes.
Double backticks resolve declarations during elaboration. Each list
describes possible rules for the family. Admission of a particular
occurrence still requires a derivation. `at_job` connects the family
to the typed job at an exact position of a reconstructed file.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Audit
open Elaboration

inductive Evidence where
  | rule (declaration : Lean.Name)
  | expansion (operation checkedBy : Lean.Name)
  | law (declaration : Lean.Name)
  | premise (condition : Lean.Name) (detail : String)
  | requires (condition : Lean.Name) (detail : String)
  | obligation (statement : Lean.Name) (detail : String)
  | retains (declaration : Lean.Name) (detail : String)
  | limit (rule : Lean.Name) (detail : String)
  | invalid (check : Lean.Name) (detail : String)
  deriving Repr, DecidableEq

abbrev Report := List Evidence

def parameter : Surface.Param → Report
  | .ty .. => [.rule ``TypeIn.var, .rule ``Numeric.Source.partition]
  | .length .. => [.rule ``Numeric.Source.LengthOf.var, .rule ``Numeric.Source.partition]

def length : Surface.LengthNode → Report
  | .var .. => [.rule ``Numeric.Source.LengthOf.var]
  | .const .. => [.rule ``Numeric.Source.LengthOf.lit]
  | .paren .. => [.rule ``Numeric.Source.LengthOf.paren]
  | .times .. => [.rule ``Numeric.Source.LengthOf.mul]
  | .plus .. => [.rule ``Numeric.Source.LengthOf.add]

def range : Surface.RangeConstraint → Report
  | .fixed .. => [.rule ``Numeric.Source.RangesOf.fixed, .law ``Numeric.Source.Meaning.admits_iff]
  | .bounded .. => [.rule ``Numeric.Source.RangesOf.bounded, .law ``Numeric.Source.Meaning.admits_iff]

def type : Surface.TypeNode → Report
  | .wild => [.rule ``Patterns.Annotation, .premise ``SpecifiesIn "A hole is an ascription. Signatures need formed types."]
  | .var .. => [.rule ``TypeIn.var]
  | .app .. => [.rule ``TypeIn.bool, .rule ``TypeIn.nat, .rule ``TypeIn.list, .rule ``TypeIn.named,
      .rule ``TypeIn.binding, .rule ``Numeric.Source.TypeIn.binding]
  | .backend .. => [.rule ``Settings.TypeRhs.token,
      .requires ``Settings.TypeRhs.Agrees "The outer native type in a representation needs a matching carrier."]
  | .length .. => [.rule ``TypeArgs.size, .rule ``Numeric.Source.TypeArgs.size]
  | .paren .. => [.rule ``TypeIn.paren, .rule ``Numeric.Source.TypeIn.paren]
  | .tuple .. => [.rule ``TypeIn.prod, .rule ``TypeIn.tuple, .rule ``Numeric.Source.TypeIn.prod]
  | .arrow .. => [.rule ``TypeIn.arr, .rule ``Numeric.Source.TypeIn.arr]

def predicate : Surface.Param → Report
  | .ty .. => [.rule ``Qualified.classes, .rule ``Numeric.Class.Qualified.Constraints.ordinary]
  | .length .. => [.rule ``Qualified.classes, .rule ``Numeric.Class.Qualified.Constraints.cons]

def constraint : Surface.Path × Surface.Param → Report
  | (_, .ty ..) => [.rule ``Numeric.Class.Qualified.Constraints.ordinary, .rule ``Qualified.Argument.ordinary]
  | (_, .length ..) => [.rule ``Numeric.Class.Qualified.Constraints.cons, .rule ``Qualified.Argument.bound,
      .rule ``Qualified.Argument.instanceDef]

def scheme (s : Surface.Scheme) : Report :=
  let q := s.quant.getD ⟨[], [], []⟩
  [.rule ``SpecifiesIn, .rule ``Classes.Source.SignatureIn, .rule ``Qualified.Specifies] ++
    q.params.flatMap parameter ++ q.classes.flatMap (predicate ·.2) ++ q.ranges.flatMap range ++ type s.body.val

def numberPattern : Report :=
  [.rule ``Patterns.Number.Methods, .law ``Patterns.Number.Methods.selected,
   .law ``Patterns.Number.table_after, .law ``Patterns.Number.agrees_retained,
   .expansion ``Patterns.Number.Methods.code ``Patterns.Number.Methods.converted,
   .limit ``Patterns.Number.Methods "Overloaded patterns need closed evidence for the original three methods.",
   .requires ``Patterns.Number.Method.eval "Interpret the registered factory keys and the primitive projections."]

/-- Expression rules and pattern tests have different restrictions. -/
def literal : Surface.Literal → Report × Report
  | .bool .. => ([.rule ``Judges.bool], [.rule ``Patterns.Spells.bool])
  | .num .. => ([.rule ``Extras.Atoms.number, .premise ``Extras.Conversion "Resolve the numeral method and dictionary."],
      [.rule ``Patterns.Spells.num, .rule ``Patterns.Reads.number, .law ``Patterns.Implements.number] ++ numberPattern)
  | .str .. => ([.rule ``Extras.Atoms.string], [.rule ``Patterns.Spells.str])
  | .char .. => ([.rule ``Extras.Atoms.char], [.rule ``Patterns.Spells.char])
  | .unit => ([.rule ``Extras.Atoms.unit], [.rule ``Patterns.Spells.unit])
  | .bit .. => ([.rule ``Numeric.Source.Meaning.Vectors.bit], [.rule ``Patterns.Spells.bit])

def pattern (p : Surface.PatternNode) : Report :=
  [.rule ``Patterns.Binds, .law ``Patterns.Binds.match_iff, .law ``Patterns.strict_iff,
   .expansion ``Patterns.step ``Patterns.agrees] ++ match p with
  | .wild => [.rule ``Patterns.Reads.wild]
  | .app .. => [.rule ``Patterns.Reads.bind, .rule ``Patterns.Reads.constant, .rule ``Patterns.Reads.ctor,
      .rule ``Patterns.Constructor, .law ``Variable.nullary,
      .requires ``Patterns.Implements.ctor "Test and unpack the original constructor."]
  | .typed .. => [.rule ``Patterns.Reads.typed]
  | .alias .. => [.rule ``Patterns.Reads.alias]
  | .add .. => [.rule ``Patterns.Reads.offset, .rule ``Patterns.Reads.naturalOffset,
      .rule ``Patterns.Reads.signedOffset, .rule ``Patterns.Reads.shifted, .law ``Patterns.Implements.shifted] ++ numberPattern
  | .record .. => [.rule ``Patterns.Reads.record, .law ``Patterns.Implements.field]
  | .vector .. => [.rule ``Patterns.Reads.vector]
  | .vectorConcat .. => [.rule ``Patterns.Reads.segments]
  | .tuple .. => [.rule ``Patterns.Reads.tuple]
  | .list .. => [.rule ``Patterns.Reads.list]
  | .paren .. => [.rule ``Patterns.Reads.paren]
  | .cons .. => [.rule ``Patterns.Reads.cons]
  | .lit v => .rule ``Patterns.Reads.literal :: (literal v).2

def head : Surface.BindingHead → Report
  | .value p => [.rule ``Named, .rule ``Qualified.Body.value] ++ pattern p.val
  | .function .. => [.expansion ``bindingRhs ``Action.value, .rule ``Qualified.Body.function]

def binder : Surface.Binder Surface.Expr → Report
  | .name .. => [.rule ``Extras.Ranges.name, .premise ``Extras.Query.unordered "A bare name needs a quantifier or set comprehension."]
  | .set .. => [.rule ``Extras.Ranges.set, .law ``Extras.Branches.image]
  | .list .. => [.rule ``Extras.Ranges.list, .law ``Extras.Branches.collect]

theorem list_domain {g ns ps sizes l seen b bs a e p n} {qs : Fin n → Expression.Site ps}
    (h : Extras.Ranges g ns ps sizes l seen (b :: bs) (.collect a e p) qs) :
    ∃ x d, b = .list x d := by
  cases h with
  | list => exact ⟨_, _, rfl⟩
  | name bad | set bad => exact bad.elim

def listBinder : Surface.Binder Surface.Expr → Report
  | .name .. | .set .. => [.invalid ``list_domain "List comprehensions require list domains."]
  | .list .. => [.rule ``Extras.Ranges.list, .law ``Extras.Branches.collect]

def expression (e : Surface.ExprNode) : Report :=
  [.law ``Demand.judges_iff, .law ``Emission.lowers, .law ``Emission.eval_after] ++ match e with
  | .ident .. => [.rule ``Judges.var, .rule ``Judges.global, .rule ``Qualified.Form.call, .rule ``Qualified.Argument,
      .expansion ``Qualified.step ``Qualified.agrees, .rule ``GlobalArgs, .rule ``Extras.Records.split,
      .limit ``Qualified.Head.Clear "A qualified call needs unambiguous grouping and ordered dictionary evidence."]
  | .backend .. => [.rule ``Extras.Atoms.backend,
      .requires ``TokenEnv "A representation site, declared token scheme and interpretation are required."]
  | .lengthVar .. => [.rule ``Extras.Atoms.size]
  | .lit v => [.expansion ``Extras.Atoms.step ``Extras.Atoms.agrees, .expansion ``Extras.Vectors.step ``Extras.Vectors.agrees] ++ (literal v).1
  | .app .. => [.rule ``Judges.app]
  | .binop .. => [.expansion ``operatorApp ``Judges.binop]
  | .cons .. => [.expansion ``operatorApp ``Judges.cons]
  | .typed .. => [.rule ``Judges.typed, .rule ``Extras.Atoms.typed]
  | .paren .. => [.rule ``Judges.paren]
  | .block .. => [.rule ``Judges.block]
  | .tuple .. => [.rule ``Judges.pair, .rule ``Judges.tuple, .premise ``Qualified.Head.Clear "An erased product cannot settle an ambiguous class call."]
  | .list .. => [.rule ``Judges.nil, .rule ``Judges.list]
  | .set .. => [.rule ``Extras.Binders.set, .law ``Extras.Binders.display]
  | .vector .. => [.rule ``Numeric.Source.Meaning.Vectors.literal, .expansion ``Extras.Vectors.step ``Extras.Vectors.agrees]
  | .access _ _ none => [.rule ``Numeric.Source.Meaning.Vectors.index, .expansion ``Extras.Vectors.step ``Extras.Vectors.agrees]
  | .access _ _ (some _) => [.rule ``Numeric.Source.Meaning.Vectors.slice, .expansion ``Extras.Vectors.step ``Extras.Vectors.agrees]
  | .record none _ => [.rule ``Extras.Records.make, .law ``Extras.Supplied.make_iff, .law ``Extras.Records.agrees]
  | .record (some _) _ => [.rule ``Extras.Records.update, .law ``Extras.Supplied.replace_iff, .law ``Extras.Records.agrees]
  | .field .. => [.rule ``Extras.Records.get, .rule ``Extras.Records.split]
  | .ite .. => [.rule ``Judges.ite]
  | .lambda .. => [.expansion ``curry ``Judges.lam, .rule ``Patterns.Form.function, .law ``Patterns.Arms.selects]
  | .cases none _ => [.rule ``Patterns.Form.function, .law ``Patterns.Aligned.evaluation]
  | .cases (some _) _ => [.rule ``Patterns.Input.cases, .law ``Patterns.Aligned.evaluation]
  | .letIn b _ => [.rule ``Judges.letIn, .expansion ``Patterns.localBinding ``Patterns.Input.letIn,
      .law ``Judges.applied_constructor, .law ``Patterns.Reads.local_function, .law ``Patterns.Input.resolver_role] ++ head b.head
  | .quant _ bs _ => [.rule ``Extras.Binders.quant, .law ``Extras.Ranges.evaluation, .law ``Extras.Binders.agrees] ++ bs.flatMap binder
  | .comprehension false _ bs _ =>
    [.expansion ``Sugar.Source.setBinders ``Extras.Binders.image, .law ``Extras.Ranges.evaluation] ++ bs.flatMap binder
  | .comprehension true _ bs _ =>
    [.rule ``Extras.Binders.collect, .law ``Extras.Ranges.evaluation] ++ bs.flatMap listBinder
  | .doBlock .. => [.rule ``Extras.Binders.action, .rule ``Extras.Lines.bind, .law ``Extras.Lines.evaluation,
      .requires ``Extras.Exports "Use the specified module's bind and return. A completion gives no hit guarantee."]

/-- Source selections and semantic destinations are separate parameters. -/
def target : Surface.Target → Report
  | .hol | .isabelle | .ocaml | .coq | .tex | .html | .lem =>
      [.rule ``Selection.target, .retains ``active "Source selection makes no claim about native output."]

def destination (v : Language.Destination) : Report :=
  [.law ``Destination.valid_iff, .law ``targetStatements_eq, .law ``Development.targets,
   .law ``Emission.equation_iff, .law ``Development.compiled, .law ``Sized.Mixed.Files.targets] ++ match v with
  | .hol => [.expansion ``ToHOL.sentence ``Lem.Development.hol_entails]
  | .hol4 .. => [.expansion ``HOL4.FromLem.Family.sentence ``obligation_targets]
  | .isabelle => [.expansion ``ToIsabelle.translate ``obligation_targets]

def targets : Surface.Targets → Report
  | .all => [.rule ``selected, .rule ``claimTargets, .rule ``active]
  | .only ts | .except ts => [.rule ``selected, .rule ``Directives.raw] ++ ts.flatMap target
  | .nonExec => [.rule ``selected, .rule ``claimTargets]

def modules (a : Surface.ModuleAction) : Report :=
  [.rule ``Action.modules, .rule ``ModuleGroup, .rule ``Scope.useModules] ++ match a with
  | .openOnly => [.rule ``Namespace.overlay]
  | .includeOnly => [.rule ``Scope.publish]
  | .importOnly => [.rule ``Surface.File.imports, .rule ``Boundary.ready]
  | .openImport => [.rule ``Surface.File.imports, .rule ``Boundary.ready, .rule ``Namespace.overlay]
  | .includeImport => [.rule ``Surface.File.imports, .rule ``Boundary.ready, .rule ``Scope.publish]

def typeBody (b : Surface.TypeBody) : Report :=
  [.rule ``Header.types, .rule ``Datatypes.Group.declared, .rule ``Datatype.Source.SupportedSection] ++ match b with
  | .opaque => [.rule ``Datatype.Source.Declares.opaque, .requires ``Core.TypeModel "Supply the nominal carrier."]
  | .abbrev .. => [.expansion ``Datatype.Source.Env.bind ``Datatype.Source.Declares.abbrev]
  | .record .. => [.rule ``Datatype.Source.Declares.record, .rule ``Datatypes.Group.field,
      .law ``Datatypes.Group.selector_type, .requires ``Datatypes.Group.Means "Record bijection, layout laws and induction."]
  | .variant .. => [.rule ``Datatype.Source.Declares.variant, .rule ``Datatypes.Group.ctor,
      .law ``Datatypes.Group.constructor_type, .law ``Datatypes.Group.node_eq_iff,
      .requires ``Datatypes.Group.Means "Constructor equations, bijection and well-founded child relation.",
      .limit ``Datatypes.Within "Descent through an external nominal wrapper needs separate laws."]

theorem transform_all {t s g sp ts b z u}
    (ok : DeclTyped t s g ⟨sp, .value (.transform ts b)⟩ z u) : ts = .all := by
  cases ok with | atomic act _ _ => cases act with
    | install _ yes => cases ts <;> first | rfl | contradiction
    | inactive _ found => cases found

def value : Surface.ValueDef → Report
  | .plain _ b => [.rule ``JobTyped.definition, .rule ``Defines, .expansion ``bindingRhs ``Action.value,
      .rule ``Qualified.Rule.value, .rule ``Qualified.Rule.sizeValue, .rule ``Groups.Rule.pattern,
      .rule ``Directives.Linker.TemplateAt.aliasDefinition, .law ``Groups.Destructure.iff_hits,
      .requires ``Groups.Destructure.Means "Destructuring must hit the initializer at every instantiation."] ++ head b.head
  | .inline .. => [.rule ``Settings.Rule.template, .law ``Settings.template_fresh, .law ``Settings.template_replace,
      .expansion ``Settings.implementation ``Settings.fresh_implements,
      .rule ``Qualified.Rule.value, .rule ``Qualified.Rule.replacement, .law ``Qualified.Spec.equation_iff]
  | .transform .all _ => [.rule ``Directives.Linker.BindingAt.transform, .rule ``Settings.Rule.template,
      .rule ``Qualified.BindingAt.transform, .law ``Settings.template_iff]
  | .transform (.only ..) _ | .transform (.except ..) _ | .transform .nonExec _ =>
      [.invalid ``transform_all "lem_transform forbids target options."]
  | .recursive .. => [.rule ``Groups.Rule.recursive, .rule ``Groups.Rows, .rule ``Groups.Recursive.site,
      .expansion ``Groups.Recursive.emit ``Groups.Recursive.emit_agrees,
      .law ``Groups.Recursive.Decisions.targets_iff,
      .requires ``Groups.Recursive.Equations "Supply a simultaneous solution with an ordered hit at every input.",
      .rule ``Groups.Order, .law ``Groups.Sized.ofOrdered_promised, .law ``Groups.Sized.forward,
      .expansion ``Groups.Sized.refs ``Groups.Sized.public_refs,
      .expansion ``Groups.Requirements.refs ``Groups.Requirements.public_refs,
      .limit ``Groups.Members "Peers share parameters, a width domain and class requirements up to permutation."]

def component : Surface.Component → Report
  | .function => [.rule ``Directives.Linker.Address.value]
  | .field => [.rule ``Namespace.fieldAt, .rule ``Settings.Selector]
  | .ty => [.rule ``Directives.Linker.Address.ty, .rule ``Directives.Linker.Address.builtin]
  | .mod => [.rule ``Directives.Linker.Address.mod]

def fixity : Surface.Fixity → Report
  | .default | .right .. | .left .. | .nonAssoc .. =>
      [.retains ``FileTree.erase_eq "The spelling and fixity belong to the original source."]

def termRep : Surface.Component → Surface.TermRep → Report
  | .function, .undefined => [.rule ``Settings.Header.unavailable, .rule ``Unavailable.Effect.confirm,
      .retains ``Unavailable.Effect.spec "Confirm an unavailable local signature without a value."]
  | .field, .undefined => [.rule ``Settings.Header.fieldUndefined]
  | .function, .operator fx _ => [.rule ``Settings.Header.operator,
      .requires ``Settings.Live.Agrees "The typed token implements the existing function."] ++ fixity fx
  | .field, .operator fx _ => [.rule ``Settings.Header.fieldOperator,
      .requires ``Settings.Selector.Agrees "The typed token implements the record projection."] ++ fixity fx
  | .function, .replacement .. => [.rule ``Settings.Rule.template, .rule ``Settings.Destination.fresh,
      .rule ``Settings.Destination.replace, .rule ``Settings.Destination.printer,
      .rule ``Settings.Rule.sized, .rule ``Settings.Rule.forward,
      .expansion ``Settings.implementation ``Settings.Opening.lowers, .law ``Settings.template_implements_iff,
      .law ``Settings.fresh_implements, .law ``Settings.Live.stable, .law ``Settings.template_iff,
      .requires ``Settings.Rule.Means "Close the original body. A live override must agree at all hidden dictionaries.",
      .rule ``Settings.Rule.indexed, .rule ``Settings.Indexed.Subject.pending, .rule ``Settings.Indexed.Subject.live,
      .law ``Settings.Indexed.quotation_denote, .law ``Settings.Indexed.sound,
      .requires ``Settings.Indexed.FamilyAgrees "Supply the family equation at every admitted width and dictionary."]
  | .field, .replacement .. => [.rule ``Settings.Rule.field, .law ``Settings.Opening.value,
      .requires ``Settings.Selector.Agrees "The closed body must implement the existing projection.",
      .rule ``Settings.Rule.indexed, .rule ``Settings.Indexed.Subject.field, .law ``Settings.Indexed.Selector.visible,
      .law ``Settings.Indexed.Projection.on_build, .law ``Settings.Indexed.sound,
      .requires ``Settings.Indexed.Subject.Agrees "One allocated slot must agree with the template at every width."]
  | .function, .special .. => [.rule ``Settings.Rule.special, .rule ``Settings.holes,
      .requires ``Settings.Factors "Supply the typed format on the ordered holes for the live subject."]
  | .field, .special .. => [.rule ``Settings.Rule.fieldSpecial,
      .requires ``Settings.Factors "Supply the typed format on the ordered holes for the actual selector."]
  | .ty, _ | .mod, _ => [.invalid ``Surface.TermRep "The grammar requires a function or field for a term RHS."]

def directive : Surface.Directive → Report
  | .compileMessage .. => [.rule ``Settings.Header.admin, .retains ``Directives.Linker.Metadata.message "Diagnostic text."]
  | .renameModule .. => [.rule ``Settings.Header.admin, .rule ``Directives.Linker.Metadata.current]
  | .rename _ k .. => component k ++
      if k == .field then [.rule ``Settings.Header.fieldRename] else [.rule ``Settings.Header.admin]
  | .asciiRep _ .function .. => [.rule ``Settings.Header.admin, .rule ``Directives.Linker.adminPub,
      .rule ``Unavailable.Effect.alias]
  | .asciiRep _ .field .. => [.rule ``Settings.Header.fieldAlias, .rule ``Namespace.aliasFieldKeys]
  | .asciiRep _ .ty .. | .asciiRep _ .mod .. =>
      [.rule ``Settings.Header.asciiLabel, .rule ``Settings.Ascii.typed, .law ``Settings.Ascii.Label.read_self,
       .retains ``Settings.Ascii.install_eq "A printer name, without a source alias. The pinned checker leaves this open.",
       .law ``Settings.Ascii.transition]
  | .termRep _ k _ _ rhs => termRep k rhs
  | .typeRep .. => [.rule ``Settings.Header.carrier, .expansion ``Settings.typeArgs ``Settings.Saturates.implicit,
      .requires ``Settings.TypeRhs.Agrees "The fully applied carrier must agree for every length and type assignment."]
  | .sorts .. => [.rule ``Settings.Header.sorts,
      .requires ``Directives.Linker.External.Sorts.requires "Supply membership at every named sort position."]
  | .flag .. => [.retains ``Settings.Header.flag "The flag supplies no equation."]
  | .termination .. => [.rule ``Settings.Header.admin,
      .retains ``Directives.Linker.Metadata.termination "The request supplies no termination proof."]
  | .patternMatch .. => [.rule ``Settings.Header.family, .rule ``Settings.Header.familyAt,
      .requires ``Settings.Families.Registration.Realizes
        "Separation, promised coverage, and eliminator equations on hits and misses at every width and dictionary tuple.",
      .law ``Settings.Families.Registration.case_iff,
      .expansion ``Directives.Family.Indexed.Winner.Use.step ``Directives.Family.Indexed.Winner.Use.target_iff,
      .premise ``Directives.Family.Indexed.Winner "Select the latest applicable family for this column.",
      .requires ``Directives.Family.Indexed.Winner.Use.Named.Realizes "Justify this named call at the selected dictionaries.",
      .expansion ``Directives.Family.Indexed.Winner.Use.Named.call ``Patterns.Arms.named,
      .law ``Directives.Family.Indexed.Winner.Use.Named.agree_after]

def claim (k : Surface.ClaimKind) : Report :=
  [.rule ``Action.claim, .rule ``JobTyped.claim, .rule ``Closure.written, .rule ``ClaimParams,
   .rule ``matrix, .law ``Transition.statements,
   .obligation ``Item.statements "Prove the Boolean matrix for every assignment."] ++ match k with
  | .lemma | .theorem => [.rule ``Closure.dictionaries, .rule ``JobTyped.sized,
      .premise ``Sized.Schema.justified "Project ranges from resolved plain calls or prove every typable assignment satisfies them.",
      .law ``Sized.Schema.admits, .law ``Sized.Schema.typable_iff, .law ``Sized.Schema.exists_typable,
      .law ``Sized.Mixed.emitted_iff, .law ``Sized.Matches.induced, .law ``Sized.Matches.targets, .law ``Sized.Mixed.Visits.sites,
      .obligation ``Sized.Schema.Holds "Prove each admissible grounding of an indexed matrix."]
  | .assertion => [.law ``JobTyped.assertion, .law ``Sized.Schema.no_assertion]

def auxiliaries (r : Surface.Relation) : Report :=
  (if r.witness.isSome then [.rule ``Groups.Relations.Requests.calls, .rule ``Indreln.Source.Adapter.Item.ctor] else []) ++
  (if r.check.isSome then [.rule ``Groups.Relations.Requests.checker, .rule ``Indreln.Source.Adapter.Item.checker] else []) ++
  (if r.functions.isEmpty then [] else [.rule ``Groups.Relations.Requests.mode, .rule ``Indreln.Source.Adapter.Item.fn])

def relations (rs : List Surface.Relation) : Report :=
  [.rule ``Groups.Rule.relations, .rule ``Groups.RuleHead, .rule ``Groups.Relations.required, .rule ``Groups.Relations.outer,
   .expansion ``Groups.Relations.emit ``Groups.Relations.emit_agrees,
   .requires ``Groups.Relations.Means "Supply least closed predicates at each width, type and dictionary assignment.",
   .requires ``Indreln.Positive.consequences "The operator must be monotone to construct the least model this way.",
   .law ``Groups.Relations.Code.closed_iff, .law ``Groups.Relations.Code.least, .law ``Groups.Relations.Code.targets] ++
  if Indreln.Source.generates rs then
    [.rule ``Groups.Relations.Exports.generated, .rule ``Groups.Relations.Requests.extra,
     .requires ``Groups.Relations.Exports.Auxiliary "Supply a finite presentation, witness carriers, checker and search laws.",
     .rule ``Groups.Relations.Profile.mono, .rule ``Groups.Relations.Profile.checkers,
     .rule ``Groups.Relations.Profile.lists, .law ``Groups.Relations.Requests.fixed,
     .law ``Groups.Relations.Exports.of_interprets, .law ``Groups.Relations.Exports.of_program,
     .rule ``Groups.Relations.Rigid.Typed, .law ``Groups.Relations.Rigid.Binding.installed,
     .rule ``Header.rigidModes, .rule ``Qualified.Form.rigid, .law ``Installed.rigidModes_iff,
     .law ``Groups.Relations.Rigid.Modes.sound, .law ``Groups.Relations.Rigid.Modes.Means.read,
     .law ``Groups.Relations.Rigid.Modes.retained, .law ``Groups.Relations.Rigid.Modes.Saved.chain,
     .limit ``Groups.Relations.Rigid.Modes "Qualified and sized groups can export witness-free list modes. Each assignment needs open rule agreement and ordered search laws.",
     .rule ``Header.rigidCheckers, .law ``Installed.rigidCheckers_iff, .law ``Groups.Relations.Rigid.Checkers.ctor_at,
     .law ``Groups.Relations.Rigid.Checkers.sound, .law ``Groups.Relations.Rigid.Checkers.Means.complete,
     .law ``Groups.Relations.Rigid.Checkers.Means.read, .law ``Groups.Relations.Rigid.Operation.Saved.chain,
     .limit ``Groups.Relations.Rigid.Checkers "Each member requests a fixed witness and checker without search. Every assignment must realize the constructors and checks with the imported Maybe."] ++ rs.flatMap auxiliaries
  else [.rule ``Groups.Relations.Exports.predicates]

def instanceRow : Surface.ValueDef → Report
  | .plain .all b => [.rule ``Qualified.Rows.original, .rule ``Qualified.Rows.body] ++ head b.head
  | .plain (.only ..) _ | .plain (.except ..) _ | .plain .nonExec _
  | .recursive .. | .inline .. | .transform .. =>
      [.invalid ``Qualified.Rows.original "Instance methods must be unrestricted plain bindings."]

/-- Routes for declarations when selected. A nested module's body has
the child layout and is classified independently at each occurrence. -/
def declaration : Surface.DeclNode → Report
  | .types ds => [.rule ``Header.types] ++ ds.flatMap (typeBody ·.body)
  | .value v => value v
  | .spec _ _ ty => [.rule ``Action.spec, .rule ``Action.scopedSpec, .rule ``Header.input, .rule ``Qualified.Rule.spec,
      .rule ``Qualified.Rule.sizeSpec, .rule ``Settings.Rule.reserve, .rule ``Settings.Header.spelling,
      .rule ``Settings.Header.unavailable, .rule ``Settings.Header.qualifiedUnavailable, .rule ``Layout.done,
      .requires ``Basis.native "An input needs a value of the declared scheme. A local promise needs discharge."] ++ scheme ty
  | .moduleDef .. => [.rule ``DeclTyped.nest, .rule ``Layout.nest, .rule ``Scope.enter, .rule ``Scope.leave, .law ``Whole.block_iff]
  | .moduleAlias .. => [.rule ``Action.alias]
  | .modules a _ => modules a
  | .backendModules .. => [.rule ``Settings.Header.backend,
      .requires ``Settings.Header.Means "The named backend modules must be supplied separately from source imports."]
  | .relations _ rs _ => relations rs
  | .classDef _ _ (.ty ..) _ => [.rule ``Qualified.Rule.cls, .rule ``Classes.Adapter.activeMethods,
      .law ``Qualified.selectors, .requires ``Qualified.Selectors "Project the selected dictionary fields."]
  | .classDef _ _ (.length ..) _ => [.rule ``Qualified.Rule.lengthClass,
      .requires ``Qualified.LengthSelectors "Project the selected dictionary fields at every width."]
  | .instanceDef _ _ _ _ ds => [.rule ``Qualified.Rule.instanceDef, .rule ``Qualified.Rule.lengthInstance,
      .law ``Qualified.Rows.holds_pack_iff, .law ``Patterns.Number.agrees_of_table,
      .requires ``Qualified.FactoryAgrees "Patterns and qualified calls share the same registered ordinary factory.",
      .requires ``Qualified.Rule.Means "Implement each selected method. Algebraic laws require separate proofs."] ++
      ds.flatMap instanceRow
  | .claim k .. => claim k
  | .directive d => directive d

/-- Activation precedes the choice of typing rule. Unsupported inactive
reservations fail in the actual incoming scope. -/
def site (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) : Report :=
  if active t d then declaration d
  else if d matches .claim .. then [.rule ``Action.inactiveClaim]
  else if d matches .value (.transform ..) then declaration d
  else match reservations s d with
    | none => [.limit ``reservations "Layout needs known binder roles, named inline or recursive heads, and fresh witness types."]
    | some xs =>
      if xs.any s.aliases.contains then [.limit ``Action.inactive "A reserved name clashes with a local ASCII alias."]
      else [.rule ``Action.inactive, .rule ``reservations, .law ``Inactive.decl_iff, .law ``Inactive.trace_iff,
          .law ``Inactive.lookup, .law ``Inactive.unavailable] ++
        match d with
        | .value (.plain ..) => [.law ``Inactive.destructure, .law ``Inactive.binders]
        | .relations .. => [.law ``Inactive.relations, .law ``Inactive.constructor, .law ``Inactive.witness]
        | _ => []

theorem scheduled {t s d j} (h : Whole.Route t s d [j]) :
    site t s d.val = declaration d.val := by
  have yes : active t d.val = true := by cases h <;> assumption
  simp only [site, yes, ite_true]

/-- Locate the family in a reconstructed file, even when two distinct
occurrences have identical text. The job has a typing derivation in
the incoming and outgoing stores at that index. -/
theorem at_job {a reg g f b u} (x : FileTree a reg g f b u) (i : Fin b.jobs.length) :
    ∃ d s, x.block.schedule[i.val]? = some (d, b.jobs.get i) ∧ Whole.Route a.target s d [b.jobs.get i] ∧
      JobTyped a.target (x.trace.get i).1 (b.jobs.get i) (x.trace.get i).2.1 ∧
      site a.target s d.val = declaration d.val := by
  obtain ⟨d, s, eq, via, h⟩ := x.position i
  exact ⟨d, s, eq, via, h, scheduled via⟩

def files : Report :=
  [.expansion ``parseSources ``parses_iff, .rule ``Parses, .rule ``Boundary, .rule ``Layout, .rule ``Outline.register, .rule ``Installs,
   .law ``declTyped_iff, .law ``uncons, .law ``fileTyped_iff, .law ``FileTree.erase_eq, .law ``FileTree.position,
   .law ``FileTree.operands_eq, .law ``linked_iff, .law ``Development.input_permutation,
   .expansion ``FileTree.lower ``FileTree.sound, .expansion ``Development.lower ``Development.sound,
   .requires ``NameRestriction.Inspected "Discharge restrictions on variable spellings for the actual lowered file.",
   .requires ``Installed.Realized "Interpret the emitted operands and justify the meaning of their publication.",
   .law ``Header.sound, .law ``Installed.sound, .law ``Transition.means, .law ``Run.models, .law ``History.models, .law ``History.append,
   .law ``Trace.models_append, .law ``Development.models_append, .law ``Emission.form_realized,
   .law ``Ordinary.definition, .law ``Ordinary.concrete, .law ``Ordinary.schema,
   .law ``Symbols.exported, .law ``FileTree.unrealizable, .law ``Development.continues, .law ``Development.targets,
   .law ``Sized.Mixed.Visits.ready, .law ``Sized.Mixed.Files.sound]

example (s : Scope) (x : Surface.Name) (e : Surface.Expr) :
    site .ocaml s (.claim .lemma .all x e) = [.rule ``Action.inactiveClaim] := rfl

example (s : Scope) (x : Surface.Name) (e : Surface.Expr) :
    site .ocaml s (.claim .assertion .all x e) = claim .assertion := rfl

example (t s us b) : site t s (.value (.transform (.only us) b)) =
    [.invalid ``transform_all "lem_transform forbids target options."] := rfl

example (x) : binder (.name x) ≠ listBinder (.name x) := by
  intro h
  have bad := congrArg List.length h
  simp [binder, listBinder] at bad

example : termRep .function .undefined ≠ termRep .field .undefined := by
  intro h
  have bad := congrArg List.length h
  simp [termRep] at bad

end Silmaril.Logic.Lem.Reconstruction.Language.Audit
