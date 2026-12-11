module

public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Classes.Interpretation.Thms
public import Silmaril.Logic.Lem.Classes.Grouping.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Grouped
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Projections
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Targets
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Notes
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Claims
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Bodies
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Coverage

public section
namespace Silmaril.Logic.Lem.Classes
open Core

variable {T : TypeModel} {F : Fragment}

/-- The installed selector projects exactly its field. -/
theorem Class.selector_eval (c : Class) (i : c.Field) (ops : Hom Data.fragment F)
    (M : Model F) (hm : M.reduct ops = Data.model) (δ : TyEnv 1) (ds : Val δ (c.dict (.param 0))) :
    (c.selector i ops).value M δ ds =
      (c.field_param i ▸ Dictionary.get δ ds i : Val δ (c.methods.get i).2) :=
  Adapter.Proofs.selector_eval c i ops M hm δ ds

namespace Adapter

open Elaboration (World Key Namespace Extension)

variable {w : World} {ctx : Context} {ns : Namespace}

/-- Each successful class input belongs to the actual symbol and the
ordered factories visible in the preceding world. -/
theorem claimScheme_admissible {t notes f k s n} {p : Σ a, Elaboration.ClaimInputs a}
    (h : (rules t).claimScheme notes f ns k s = some p)
    {σ : Fin p.1.arity → Ty n} {xs} (ok : p.2 σ = some xs) :
    AdmissibleInputs f (inventory notes ns) k s p.1 σ xs := Proofs.offered h ok

/-- Selection fixes the entire prefix, including order and multiplicity. -/
theorem ClaimLeaves.unique {rs : List (Entry F)} {q : Qualified} {n} {σ : Fin q.plain.arity → Ty n}
    {xs ys} (hx : ClaimLeaves rs q σ xs) (hy : ClaimLeaves rs q σ ys) : xs = ys :=
  Proofs.uniqueLeaves hx hy

/-- The checked scope can actually supply a Core dictionary at every
position. No inhabitance or coherence postulate is needed. -/
theorem ClaimLeaves.realized {rs : List (Entry F)} {q : Qualified} {n} {σ : Fin q.plain.arity → Ty n}
    {xs extra : List (String × Ty n)} (h : ClaimLeaves rs q σ xs) {ls : List String} (Γ : Ctx n ls.length)
    (valid : Elaboration.validInputs extra ls) (covers : xs ⊆ extra) (i : Fin q.needs.length) :
    ∃ e : Evidence F (q.goals σ i), ∃ t, Selected rs e ∧
      Builds (dictionaries (Elaboration.inputNames extra ls) (Elaboration.inputCtx Γ extra)).env e t :=
  Proofs.realized h Γ valid covers i

/-- The proposed carrier types both operands in the resolved source view. -/
theorem comparison_operands {ls e} (c : Elaboration.Comparison w ns ls e) :
    ∃ r x y, c.matrix = .app (.app (.global r) x) y ∧ r.sym.2.isSome ∧
      r.type = c.carrier.arr (c.carrier.arr .bool) ∧
      HasType Elaboration.claimSymbols c.domains.ctx x c.carrier ∧
      HasType Elaboration.claimSymbols c.domains.ctx y c.carrier := Proofs.operands c

open Elaboration (claimSymbols pairLetHint inputProposals Inspects)

/-- In the signature view, typing the entire Boolean application tree
is equivalent to typing both operands at every comparison site. -/
theorem comparisons_iff {n d} {m : Linked claimSymbols n d} {b} (t : Elaboration.ComparisonTree m b)
    (Γ : Ctx n d) (c : Ty n) :
    HasType claimSymbols Γ m c ↔ c = b ∧ t.Operands Γ := Proofs.comparisons_iff t Γ c

/-- The shared binder domains and the carriers together determine
all generalized arguments. No two comparisons need have the same carrier. -/
theorem comparisons_determine {ls e n} (p : Elaboration.Comparisons w ns ls e)
    (σ τ : Fin p.domains.params.length → Ty n)
    (domains : ∀ i, (p.domains.ctx i).subst σ = (p.domains.ctx i).subst τ)
    (carriers : ∀ a ∈ p.tree.carriers, a.subst σ = a.subst τ) : σ = τ := by
  apply Elaboration.Signature.UsesParams.unique_args p.visible
  simp only [Ty.subst_arrows, domains, Proofs.sameCarriers _ _ _ carriers]

open Elaboration in
/-- A set in a comparison resolves exactly when the nominal constructor
is visible and each original element resolves in the shared scope. -/
theorem comparisonSet_iff {ls} (xs : List Surface.Expr) (u : Inference.Expr claimSymbols ls.length) :
    ComparisonSource w ns ls (.set xs) u ↔ ns.typeAt ["set"] = some Sugar.Sets.head ∧
      ∃ ts : List (Surface.Expr × Inference.Expr claimSymbols ls.length), ts.map Prod.fst = xs ∧
        (∀ p ∈ ts, ComparisonSource w ns ls p.1.val p.2) ∧ setHint (ts.map Prod.snd) = u :=
  Proofs.comparisonSet_iff xs u

/-- A typed proposal for a nominal set is equivalent to separate
typings of all its elements at one type, with exactly the dictionary
premises of the elements concatenated in source order. -/
theorem setHint_iff {n d} (Γ : Ctx n d) (xs : List (Inference.Expr claimSymbols d))
    (a : Ty n) (extra : List (String × Ty n)) :
    (∃ u, Inference.forget u = Elaboration.setHint xs ∧ HasType claimSymbols Γ u (Sugar.Sets.ty a) ∧
      inputProposals u = some extra) ↔
    ∃ ts : List (Linked claimSymbols n d × List (String × Ty n)),
      ts.map (fun p => Inference.forget p.1) = xs ∧
      (∀ p ∈ ts, HasType claimSymbols Γ p.1 a ∧ inputProposals p.1 = some p.2) ∧
      ts.flatMap Prod.snd = extra :=
  Proofs.setHint_iff Γ xs a extra

/-- A pair pattern has one right-hand side, two ordered monomorphic
locals and exactly the inputs from the two children. -/
theorem pairLetHint_iff {n d : Nat} (Γ : Ctx n d) (rhs : Inference.Expr claimSymbols d)
    (body : Inference.Expr claimSymbols (d + 2)) (c : Ty n) (xs : List (String × Ty n)) :
    (∃ l, Inference.forget l = pairLetHint rhs body ∧
      HasType claimSymbols Γ l c ∧ inputProposals l = some xs) ↔
    (∃ a b x t us vs, TupleShape.clear (.prod a b) ∧
      Inference.forget x = rhs ∧ HasType claimSymbols Γ x (.prod a b) ∧
      Inference.forget t = body ∧ HasType claimSymbols ((Γ.push a).push b) t c ∧
      inputProposals x = some us ∧ inputProposals t = some vs ∧ xs = us ++ vs) :=
  Proofs.pairLetHint_iff Γ rhs body c xs

open Elaboration in
/-- A ground ascription in the inference view fixes the operand and
result at its lowered type. It preserves exactly the operand's ordered
dictionary inputs, even when they do not occur in the result type. -/
theorem ascriptionInputs_iff {w : World} {ns : Namespace} {ls : List String} {n}
    (Γ : Ctx n ls.length) (s : Surface.Span) (e : Surface.Expr) (ty : Surface.Ty)
    (fuel : Nat) (b : Ty n) (xs : List (String × Ty n)) :
    (∃ l, matrixHint w ns ls (fuel+1) ⟨s, .typed e ty⟩ = some (Inference.forget l) ∧
      HasType claimSymbols Γ l b ∧ inputProposals l = some xs) ↔
    ∃ a t, (lowerTypeIn ns [] (fuel+1) ty).toOption = some a ∧ b = a.val.subst Fin.elim0 ∧
      matrixHint w ns ls fuel e = some (Inference.forget t) ∧ HasType claimSymbols Γ t b ∧
      inputProposals t = some xs :=
  Proofs.ascriptionInputs_iff Γ s e ty fuel b xs

open Elaboration in
/-- In the inference view an unrestricted binder adds exactly one
monomorphic local. Its body must be Boolean, and its dictionary
premises survive in their original order. -/
theorem quantifierInputs_iff {w : World} {ns : Namespace} {ls : List String} {n}
    (Γ : Ctx n ls.length) (s : Surface.Span) (all : Bool) (x : Surface.Name)
    (bs : List (Surface.Binder Surface.Expr)) (body : Surface.Expr) (fuel : Nat) (xs : List (String × Ty n)) :
    (∃ l, matrixHint w ns ls (fuel+1) ⟨s, .quant all (.name x :: bs) body⟩ = some (Inference.forget l) ∧
      HasType claimSymbols Γ l .bool ∧ inputProposals l = some xs) ↔
    ns.constructorAt [x.val] = none ∧ ∃ a t,
      matrixHint w ns (x.val :: ls) fuel (if bs.isEmpty then body else ⟨s, .quant all bs body⟩) =
        some (Inference.forget t) ∧ HasType claimSymbols (Γ.push a) t .bool ∧ inputProposals t = some xs :=
  Proofs.quantifierInputs_iff Γ s all x bs body fuel xs

/-- Recover the actual qualified symbol and the consuming predicate,
even under a sequence of unary Boolean operations. -/
theorem inspected_argument {n d : Nat} (Γ : Ctx n d) {m k a} (h : @Inspects n d m k a)
    (ht : HasType claimSymbols Γ m .bool) :
    ∃ (ops : List (Ref claimSymbols n)) (f : Linked claimSymbols n d) (r : Ref claimSymbols n),
      m = ops.foldr (fun op t => .app (.global op) t) (.app f (.global r)) ∧
      (∀ op ∈ ops, op.type = .arr .bool .bool) ∧ HasType claimSymbols Γ f (.arr a .bool) ∧
      r.sym.1 = k ∧ k ≠ [] ∧ r.sym.2.isSome ∧ r.type = a :=
  Proofs.inspected_argument Γ h ht

/-- The leading domains and the operand fix every free type argument. -/
theorem predicate_determines {ls e n} (p : Elaboration.QualifiedPredicate w ns ls e)
    (σ τ : Fin p.domains.params.length → Ty n)
    (domains : ∀ i, (p.domains.ctx i).subst σ = (p.domains.ctx i).subst τ)
    (operand : p.carrier.subst σ = p.carrier.subst τ) : σ = τ := by
  apply Elaboration.Signature.UsesParams.unique_args p.visible
  simp only [Ty.subst_arrows, domains, operand]

/-- The final matrix reads every private input, even for an arbitrary
composed hook and regardless of the origin of its proposals. -/
theorem checked_inputs (fuel : Nat) (hook : Elaboration.GroupExpressionHook w)
    (k : Surface.ClaimKind) (e : Surface.Expr) {c : Elaboration.ClaimBody w ns e.val}
    (h : Elaboration.checkClaimKeys fuel w hook ns k e = .ok c) :
    c.usesInputs := Proofs.checked_inputs fuel w hook ns k e h

/-- A selected dictionary denotes exactly the value of the original
factory tree, including the original symbol at every prerequisite. -/
theorem Argument.eval_iff {n d} {Γ : Ctx n d} {env : Given F Γ} {rs args} {s : Scheme}
    {u : Symbol F s} {σ : Fin s.arity → Ty n} {i t} (h : Argument env rs args u σ i t)
    (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) (x) :
    ArgumentValue M δ ρ env rs args u σ i x ↔ x = t.eval M δ ρ :=
  Proofs.argument_eval h M δ ρ x

/-- The lowered application applies precisely those dictionaries and
the denotations of the typed children in source order. -/
theorem Application.denotes {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {e cs a} {t : Term w.frag Γ a} (h : Application w ctx ns ps ls Γ e t cs)
    (enabled : w.rules.isSome) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ApplicationValue w ctx ns ps ls Γ e cs δ ρ a (t.eval w.runtime δ ρ) :=
  Proofs.application h enabled δ ρ

/-- A single arm and its pattern lambda make the same qualified scheme
proposal. Installation still checks the original body via `Mixed.value`. -/
theorem proposeWith_function (atom : Surface.Expr → Option (Elaboration.Entry (source w.frag)))
    (fuel : Nat) (s : Surface.Span) (p : Surface.Pattern) (body : Surface.Expr) :
    proposeWith w ctx ns atom fuel ⟨s, .cases none [(p, body)]⟩ =
      proposeWith w ctx ns atom fuel ⟨s, .lambda [p] body⟩ := rfl

/-- When the ordinary resolver stops at an operand, cons hints retain
the constraints of the actual operator in this scope. -/
theorem hintsIn_cons {ps ls : List String} (Γ : Fin ls.length → Inference.Pattern ps.length)
    (fuel start : Nat) (s : Surface.Span) (x xs : Surface.Expr)
    (miss : Elaboration.resolveExpr (hintWorld w ctx) ns (fuel+1) ls ⟨s, .cons x xs⟩ = none) :
    hintsIn w ctx ns ps ls Γ (fuel+1) start ⟨s, .cons x xs⟩ =
      hintsIn w ctx ns ps ls Γ fuel start ⟨s, Elaboration.operatorApp x ⟨x.span, "::"⟩ xs⟩ := by
  rw [hintsIn, miss]

open Inference in
/-- A rigid application proposal is satisfiable. Every solution of the
joint equations, under every interpretation of remaining variables,
gives the same head, operand and result. -/
theorem Hints.solveArrow_types {n} {l r : Hints n} {b : Pattern n} {dom cod}
    (h : l.solveArrow r b = some (dom, cod)) :
    (∃ μ, Solves μ (l.problem r b)) ∧
    ∀ (σ : Subst (@Head.arity n)), Solves σ (l.problem r b) →
      ∀ (ρ : Nat → Ty n), Pattern.decode Ty.param ρ (l.type.subst σ) = .arr dom cod ∧
        Pattern.decode Ty.param ρ (r.type.subst σ) = dom ∧ Pattern.decode Ty.param ρ (b.subst σ) = cod :=
  Proofs.solveArrow_types h

/-- Recover both checked children and their agreement on source tuple
grouping. The resulting Core term applies exactly these two terms. -/
theorem mixedApp_children {ps ls : List String} {Γ : Ctx ps.length ls.length} {δ : Elaboration.Shape.Locals Γ}
    {fuel f x hint out} (go : Elaboration.Recur w ns ps)
    (h : mixedApp w ns ps ls Γ ctx go fuel f x hint δ = some (.ok out)) :
    ∃ (a : Ty ps.length) (fn : Elaboration.Checked w ns ps ls Γ f.val (.arr a out.1))
        (arg : Elaboration.Checked w ns ps ls Γ x.val a),
      DomainAgrees w ctx ns ps ls Γ δ f.val x.val a ∧ out.2.term = .app fn.term arg.term :=
  Proofs.mixed_children go h

theorem SchemeAt.unique {k s} {x y : Elaboration.Shape.Scheme s}
    (h : SchemeAt ctx ns k x) (j : SchemeAt ctx ns k y) : x = y :=
  Proofs.scheme_unique h j

/-- With the same operand keys and expected result, every substitution
satisfying the original scheme selects the same entire factory tree. -/
theorem ChosenAt.selected_tree {ctx : Context} {ns : Elaboration.Namespace} {name : Elaboration.Key}
    {n d} {Γ : Ctx n d} {s : Scheme} {env : Given F Γ} {rs : List (Entry F)}
    {body : Elaboration.Shape.Scheme s} {σ : Fin s.arity → Ty n} {ds b expected}
    (declared : SchemeAt ctx ns name body)
    (inst : Elaboration.Shape.Specialization body σ ds b expected)
    (r : Requirement s.arity) {t} (h : ChosenAt env rs (r.at σ) (inst.args r.param) t) :
    ∃ p : Evidence F (r.at σ), Builds env p t ∧
      ∀ (other : Elaboration.Shape.Scheme s) τ a, SchemeAt ctx ns name other →
        Elaboration.Shape.Fits other.val ds (expected.map Subtype.val) τ a →
        ∀ q : Evidence F (r.at σ), Grouping.Choice rs (τ r.param) q ↔ q = p :=
  Proofs.selected_tree declared inst r h

theorem ChosenAt.eval_iff {n d} {Γ : Ctx n d} {env : Given F Γ} {rs g k t} (h : ChosenAt env rs g k t)
    (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) (x) :
    ValueAt M δ ρ env rs g k x ↔ x = t.eval M δ ρ :=
  Proofs.chosen_eval h M δ ρ x

/-- Every source operand agrees with the same grouped substitution.
The selected dictionaries determine the checked term's denotation. -/
theorem KeyedApplication.denotes {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {R locals e cs a key} {t : Term w.frag Γ a} (h : KeyedApplication w ctx ns ps ls Γ R locals e key t cs)
    (enabled : w.rules.isSome) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    KeyedValue w ctx ns ps ls Γ R locals e cs δ ρ key (t.eval w.runtime δ ρ) :=
  Proofs.keyed h enabled δ ρ

section
variable {ps ls : List String} {Γ : Ctx ps.length ls.length} {locals : Elaboration.Shape.Locals Γ}
  {f x : Surface.Expr} {b : Ty ps.length}

/-- In the language of source types the entire referenced scheme has
exactly one substitution at the receiving domain. -/
theorem KeyedReference.domain_iff (ref : KeyedReference w ctx ns ps ls Γ locals f x b)
    (τ : Fin ref.scheme.arity → Ty ps.length) :
    ref.body.val.subst τ = ref.domain.val ↔ τ = fun i => (ref.inst.args i).val :=
  Proofs.reference_domain ref τ

/-- Evaluate the original symbol at the uniquely interpreted factory
arguments and supply its value to the receiving function. -/
theorem KeyedReference.denotes (ref : KeyedReference w ctx ns ps ls Γ locals f x b)
    (head : Term w.frag Γ (.arr (ref.scheme.body.subst ref.args) b))
    (enabled : w.rules.isSome) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ∃ ds : Env δ (ref.symbol.signature.domains ref.args),
      (∀ i v, ValueAt w.runtime δ ρ (dictionaries ls Γ).env ref.entries (ref.symbol.signature.goals ref.args i)
        (ref.inst.args (ref.symbol.needs.get i).param) v ↔ v = ds i) ∧
      (ref.apply head).eval w.runtime δ ρ =
        head.eval w.runtime δ ρ (ref.symbol.meaning w.runtime δ ref.args ds) :=
  Proofs.reference_eval ref head enabled δ ρ

end

/-- A different binding name discharges exactly the pending local
key selected by the visible ASCII alias. -/
theorem primary_eq_iff {s : Elaboration.Scope} {x : Surface.Name} {y : String} (ne : x.val ≠ y) :
    primary s x = y ↔ x.val ∈ s.aliases ∧ s.visible.values.lookup x.val = some (s.key y) ∧
      (s.pending.lookup y).isSome :=
  Proofs.primary_eq_iff ne

/-- Recover the selected original method names and their types, in
source order, from the fields of the runtime dictionary. -/
theorem targetClass_fields {path flag name p ms c}
    (h : Source.ClassIn ns path (.classDef flag name (.ty p) ms) c) (t : Surface.Target) :
    Source.FieldsIn ns p.val (activeMethods t ms)
      (targetClass c (activeFields t (.classDef flag name (.ty p) ms) c)).methods :=
  Proofs.targetFields h t

/-- A proper selection is recorded under the complete class descriptor. -/
theorem selection_add (info : Inventory) (c : Class) (is : List c.Field) (h : properSelection c is) :
    (info.add (.cls c is)).context.selection? c = some is := by
  simp [Inventory.add, Context.selection?, h, Fin.cast_refl]

/-- The indices that need a hidden check are exactly those that cannot
be observed at any position of the restricted dictionary. -/
theorem otherFields_iff (c : Class) (is : List c.Field) (i : c.Field) :
    i ∈ otherFields c is ↔ ¬∃ j, sourceField c is j = i := by
  rw [Proofs.sourceField_mem]
  simp [otherFields]

/-- Specialization and body selection refer to the same original field. -/
theorem restrictInstance_field (a : Source.ParsedInstance) (is : List a.profile.cls.Field)
    (j : (restrictClass a.profile.cls is).Field) :
    let r := a.profile
    let i := sourceField r.cls is j
    (restrictInstance a is).profile.cls.field r.spec.plain.body j = r.cls.field r.spec.plain.body i ∧
      (restrictInstance a is).bodies j = a.bodies i := by
  exact ⟨congrArg (fun x => x.2.subst (fun _ => a.profile.spec.plain.body)) (restrictClass_get _ _ j), rfl⟩

/-- Selecting fields preserves the instance head, prerequisites and default status. -/
theorem FactoryFields.profile {raw a cs} (h : FactoryFields w ctx ns raw a cs) :
    a.profile.cls = ctx.carrierClass raw.profile.cls ∧ a.profile.spec = raw.profile.spec ∧
    a.profile.isDefault = raw.profile.isDefault ∧ a.params = raw.params :=
  Proofs.factoryProfile h

/-- Each omitted body has a private typing and dictionary insertion, or
an independent lowering in the preceding composed policy. -/
theorem Hidden.checked {a B js cs} (h : Hidden w ctx ns a B js cs)
    (hc : ∀ c ∈ cs, c.Lowered (w := w)) (i : a.profile.cls.Field) (hi : i ∈ js) :
    InactiveField w ctx ns ns.unavailable a B i ∨
      ∃ (u : Term w.frag a.profile.spec.ctx (a.profile.cls.field a.profile.spec.plain.body i))
        (c : Elaboration.DeclPremise w.frag),
        ChildOf ns a.params (slots a.profile.spec) (a.bodies i).val u c ∧ c.Lowered (w := w) :=
  Proofs.hidden h hc i hi

/-- Every new definition keeps its interpretation through arbitrary
later linker extensions, including continuation from typed imports. -/
theorem installed_value {v : World} (k : Key) (s : Core.Scheme) (t : Body w.frag s)
    (ext : Extension (w.extend k s t) v) :
    ∃ c : v.frag.Const s, v.lookup k = some ⟨s, c⟩ ∧
      ∀ δ, v.runtimeAt ext.types_eq s c δ = @Term.value _ w.types _ _ w.runtime t δ :=
  Proofs.installed k s t ext

theorem active_empty (target : Surface.Target) (d : Surface.DeclNode) (c : Class) :
    activeFields target d c = [] ↔ ∀ i : c.Field, Source.visible d target (c.methods.get i).1 i.val = false := by
  simp [activeFields]

theorem erased_iff (notes : List Note) (ns : Elaboration.Namespace) (c : Class) :
    c ∈ (inventory notes ns).context.erased ↔ Note.cls c [] ∈ notes :=
  Proofs.erased_iff notes ns c

/-- The empty dictionary is independent of all private method
interpretations and remains empty through every checked extension. -/
theorem installed_empty {z : World} (k : Key) (r : Profile)
    (e : Extension (w.extend k _ (emptyBody r)) z) :
    EmptyInstalled z (D := w.types) e.types_eq k r :=
  Proofs.installed_empty k r e

/-- The private view uses the canonical key and the original unavailable
scheme, with no dictionary arguments or executable factory. -/
theorem Context.unavailable_symbol {k : Key} {sig : Scheme}
    (hidden : ctx.inactive.lookup k = none) (absent : ctx.names w k = none)
    (origin : ns.unavailable k = some sig) (plain : constraintCount? k ns = some 0)
    (free : ctx.typeOnly.lookup k = none) :
    (ctx.checkView w ns ns.unavailable).lookup k =
      some ⟨sig, Symbol.qualified ⟨sig, []⟩ (.inr k)⟩ := by
  change ctx.checkNames w ns ns.unavailable k = _
  simp [Context.checkNames, Context.privateSpec, hidden, absent, origin, plain, free]
  rfl

/-- The source body has a unique meaning for *each* interpretation
of the private symbols. No such interpretation is exported. -/
theorem InactiveField.denotes {unavailable a B i} (h : InactiveField w ctx ns unavailable a B i)
    (enabled : w.rules.isSome) (he : B.data = w.data) :
    letI := w.types
    let r := a.profile
    ∃ (t : Term (source (w.frag.sum privateNames)) Fin.elim0 (r.cls.field r.spec.plain.body i)),
      TypedAt (ctx.checkView w ns unavailable) (ctx.inactiveScope ns) a.params (a.bodies i).val _ t ∧
      ∀ (extra : Model privateNames) (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        ∃! x, Denotes (w.runtime.sum extra) (B.instances.map (Entry.map Hom.left)) δ (r.spec.arguments ds)
          t (fun j => j.elim0) x :=
  Proofs.inactive_denotes h enabled he

theorem InactiveFields.denotes {unavailable a} (h : InactiveFields w ctx ns unavailable a)
    (enabled : w.rules.isSome) (i : a.profile.cls.Field) :
    letI := w.types
    let r := a.profile
    ∃ (rs : List (Entry w.frag))
      (t : Term (source (w.frag.sum privateNames)) Fin.elim0 (r.cls.field r.spec.plain.body i)),
      Installed w ctx.factories rs ∧
      TypedAt (ctx.checkView w ns unavailable) (ctx.inactiveScope ns) a.params (a.bodies i).val _ t ∧
      ∀ (extra : Model privateNames) (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        ∃! x, Denotes (w.runtime.sum extra) (rs.map (Entry.map Hom.left)) δ (r.spec.arguments ds)
          t (fun j => j.elim0) x := by
  obtain ⟨B, he, hr, fields⟩ := h
  obtain ⟨t, ht, hu⟩ := (fields i).denotes enabled he
  exact ⟨B.instances, t, hr, ht, hu⟩

theorem Projections.lookup_eval {v z : World} {c : Class} {is : List c.Field} (h : Projections c w is v)
    (enabled : w.rules.isSome) (ext : Extension v z) (i : c.Field) (hi : i ∈ is) :
    letI := w.types
    ∃ (e : z.types = w.types) (sym : z.frag.Const (c.signature i).lower),
      z.lookup (methodKey c i) = some ⟨_, sym⟩ ∧
      ∀ (δ : TyEnv 1) (ds : Val δ (c.dict (.param 0))),
        z.runtimeAt e _ sym δ ds =
          (c.field_param i ▸ Dictionary.get δ ds i : Val δ (c.methods.get i).2) :=
  Proofs.projections h enabled ext i hi

theorem Installed.unique {ps : List (Key × Profile)} {rs ts : List (Entry w.frag)}
    (hr : Installed w ps rs) (ht : Installed w ps ts) : rs = ts :=
  Proofs.table_unique hr ht

/-- Every reported ordinary override has a preceding symbol of the same class.
A previously declared tuple must have the new tuple’s arity. -/
theorem Reports.previous {p old} (h : Reports w ctx p (some old)) :
    ∃ (k : Elaboration.Key) (sym : w.frag.Const old.builder.lower),
      (k, old) ∈ ctx.factories ∧ w.lookup k = some ⟨_, sym⟩ ∧
      old.cls = p.cls ∧ old.isDefault = false ∧
      (old.tupleArity = none ∨ old.tupleArity = p.tupleArity) :=
  Proofs.reports_previous h

theorem Reports.unique {p x y} (hx : Reports w ctx p x) (hy : Reports w ctx p y) : x = y :=
  Proofs.reports_unique hx hy

/-- Installing a class declaration prepends exactly its own note. The
statement holds for the same component used to read the preceding log. -/
theorem Installs.read_step {t D r s d p v n} (i : Elaboration.Component (rules t) r D)
    (hr : w.rules = some r) (f : Extension w v)
    (h : Installs t w s d (inventory (i.readNotes hr) s.visible) p v n) :
    let hv := f.rules_eq.trans hr
    i.readNotes (w := v.prepend (i.note hv n)) hv = n :: i.readNotes hr :=
  Proofs.read_step i hr f h

/-- The optional source key and original declaration are retained together. -/
theorem read_record {t r D} {w : World} (i : Elaboration.Component (rules t) r D)
    (hr : w.rules = some r) (n : Note) (extra : Option Note) :
    i.readNotes ((recording w hr i.notes n extra).rules_eq.trans hr) =
      extra.toList ++ n :: i.readNotes hr := by
  cases extra with
  | none => exact i.read_note hr n
  | some x => exact (i.read_note (w := w.prepend (i.note hr n)) hr x).trans (congrArg (List.cons x) (i.read_note hr n))

theorem Context.exposes {k g} (h : ctx.names w k = some g) : Exposes w ctx k g := by
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact v.property

/-- In an adapted world the linker already guarantees the data-model
hypothesis. No interpretation of the syntax-only view is used. -/
theorem Expression.denotes {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {e : Surface.ExprNode} {a : Ty ps.length} {out : Term w.frag Γ a}
    (h : Expression w ctx ns ps ls Γ e a out) (enabled : w.rules.isSome) :
    letI := w.types
    ∃ (rs : List (Entry w.frag)) (t : Term (source w.frag) Γ a),
      Installed w ctx.factories rs ∧
      Elaboration.Resolved (Link.view w (ctx.names w)) ns ls e (Inference.forget t.erase) ∧
      ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ) v,
        Denotes w.runtime rs δ ((dictionaries ls Γ).values ρ) t ρ v ↔ v = out.eval w.runtime δ ρ := by
  obtain ⟨rs, t, hr, he, _, ht⟩ := h
  exact ⟨rs, t, hr, he, fun _ ρ v => ht.eval_iff (w.dataLaw enabled) ρ v⟩

theorem Defines.denotes {rhs spec out} (h : Defines w ctx ns rhs spec out) (enabled : w.rules.isSome) :
    letI := w.types
    ∃ (B : Backend w.frag) (t : Body (source w.frag) out.1.plain),
      Installed w ctx.factories B.instances ∧
      Admitted w ctx ns rhs spec B out.1 t ∧
      ∀ (δ : TyEnv out.1.plain.arity) (ds : Env δ (out.1.domains Ty.param)),
        Denotes w.runtime B.instances δ (out.1.arguments ds) t (fun i => i.elim0)
          (Curried.uncurry δ (out.1.domains Ty.param) out.1.plain.body (out.2.value w.runtime δ) ds) :=
  Proofs.defines h enabled

theorem Constructs.denotes {v out} (h : Constructs w ctx ns v out)
    (enabled : w.rules.isSome) (i : v.profile.cls.Field) :
    letI := w.types
    let r := v.profile
    ∃ (rs : List (Entry w.frag)) (t : Term (source w.frag) Fin.elim0 (r.cls.field r.spec.plain.body i)),
      Installed w ctx.factories rs ∧
      TypedAt (ctx.fieldView w v.profile.cls i) (ctx.fieldScope ns v.profile.cls i) v.params (v.bodies i).val _ t ∧
      ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        Denotes w.runtime rs δ (r.spec.arguments ds) t (fun j => j.elim0)
          (Dictionary.get δ (Curried.uncurry δ (r.spec.domains Ty.param) (r.cls.dict r.spec.plain.body)
            (out.value w.runtime δ) ds) i) :=
  Proofs.constructs h enabled i

/-- Qualified definitions keep their source interpretation through later
extensions, even when subsequent lookups choose other instances. -/
theorem Defines.installed_denotes {rhs spec out k v} (h : Defines w ctx ns rhs spec out)
    (enabled : w.rules.isSome) (ext : Extension (w.extend k _ out.2) v) :
    letI := w.types
    ∃ (sym : v.frag.Const out.1.lower) (B : Backend w.frag) (t : Body (source w.frag) out.1.plain),
      v.lookup k = some ⟨_, sym⟩ ∧ Installed w ctx.factories B.instances ∧
      Admitted w ctx ns rhs spec B out.1 t ∧
      ∀ (δ : TyEnv out.1.plain.arity) (ds : Env δ (out.1.domains Ty.param)),
        Denotes w.runtime B.instances δ (out.1.arguments ds) t (fun i => i.elim0)
          (Curried.uncurry δ (out.1.domains Ty.param) out.1.plain.body
            (v.runtimeAt ext.types_eq _ sym δ) ds) := by
  obtain ⟨sym, hk, hv⟩ := installed_value k _ out.2 ext
  obtain ⟨rs, t, hr, he, ht⟩ := h.denotes enabled
  exact ⟨sym, rs, t, hk, hr, he, fun δ ds => by rw [hv δ]; exact ht δ ds⟩

/-- The new factory symbol denotes each checked source method. -/
theorem Constructs.installed_denotes {j out k v} (h : Constructs w ctx ns j out)
    (enabled : w.rules.isSome) (ext : Extension (w.extend k _ out) v) (i : j.profile.cls.Field) :
    letI := w.types
    let r := j.profile
    ∃ (sym : v.frag.Const r.builder.lower) (rs : List (Entry w.frag))
      (t : Term (source w.frag) Fin.elim0 (r.cls.field r.spec.plain.body i)),
      v.lookup k = some ⟨_, sym⟩ ∧ Installed w ctx.factories rs ∧
      TypedAt (ctx.fieldView w j.profile.cls i) (ctx.fieldScope ns j.profile.cls i) j.params (j.bodies i).val _ t ∧
      ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        Denotes w.runtime rs δ (r.spec.arguments ds) t (fun j => j.elim0)
          (Dictionary.get δ (Curried.uncurry δ (r.spec.domains Ty.param) (r.cls.dict r.spec.plain.body)
            (v.runtimeAt ext.types_eq _ sym δ) ds) i) := by
  obtain ⟨sym, hk, hv⟩ := installed_value k _ out ext
  obtain ⟨rs, t, hr, he, ht⟩ := h.denotes enabled i
  exact ⟨sym, rs, t, hk, hr, he, fun δ ds => by rw [hv δ]; exact ht δ ds⟩

section
open Indreln.Binders
variable {z : World} {keys : List (Key × Profile)} {before : List (Entry w.frag)}
  {n d m : Nat} {Γ : Ctx n d} {Δ : Ctx n m} {a : Ty n}

theorem Installed.map (e : Extension w z) (h : Installed w keys before) :
    Installed z keys (before.map (Entry.map e.hom)) := Proofs.installed_map e h

/-- For the same ordered factory keys and profiles, rechecking a
transported typed body agrees with its eager interpretation in the
earlier world. No assumption of global instance coherence is needed. -/
theorem reinsert_after (e : Extension w z) (enabled : w.rules.isSome)
    (B : Backend z.frag) (data : B.data = z.data)
    (h₁ : Installed w keys before) (h₂ : Installed z keys B.instances)
    {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source w.frag) Γ a} {u : Term w.frag Δ a}
    (old : Translates w.data before r b t u) (hd : B.Decided (t.map (Symbol.map e.hom))) :
    letI := w.types
    ∃ v, B.translate r b (t.map (Symbol.map e.hom)) = some v ∧
      ∀ (δ : TyEnv n) (ρ : Env δ Δ), u.eval w.runtime δ ρ = v.eval (z.runtimeAt e.types_eq) δ ρ :=
  Proofs.reinsert_after e enabled B data h₁ h₂ old hd

end

theorem Converted.denotes {base} {hd : w.types = Library.Scalar.types base} {lib : Library.Adapter.Imports base w hd}
    {n d k} {Γ : Ctx n d} {a : Ty n} {u : Term w.frag Γ a}
    {b : Bindings Γ} (h : Converted ctx ns lib b k u) (enabled : w.rules.isSome) :
    letI := Library.Scalar.types base
    ∃ rs, Installed w ctx.factories rs ∧ ∃ p : Evidence w.frag ⟨numeralClass, a⟩, Selected rs p ∧
      ∀ (δ : TyEnv n) (ρ : Env δ Γ), ∃ v : Val δ (numeralClass.dict a),
        p.interpret (w.runtimeAt hd) δ (fun r => (b.env r).map fun t => t.eval (w.runtimeAt hd) δ ρ) = some v ∧
        u.eval (w.runtimeAt hd) δ ρ = (Dictionary.get δ v conversion : Nat → Val δ a) k :=
  Proofs.converted h enabled

/-- An instance of the plain type fixes every implicit argument of
an unsigned mixed binding, including parameters used in dictionaries.
This does not assert principality for the proposed source scheme. -/
theorem Destination.unsigned_unique_args {s info node x rhs ps q k p n}
    (h : Destination w s info node rhs (ps, q) k p (.definition k q))
    (src : binding node = some (x, rhs)) (unsigned : info.spec s (primary s x) = none)
    {σ τ : Fin q.plain.arity → Ty n} (eq : q.plain.body.subst σ = q.plain.body.subst τ) : σ = τ :=
  Proofs.uniqueUnsigned h src unsigned eq

theorem Mixed.realizes {s d info p v note cs z} (h : Mixed w s d info p v note cs)
    (hc : ∀ c ∈ cs, Elaboration.DeclPremise.Lowered (w := w) c)
    (enabled : w.rules.isSome) (ext : Elaboration.Extension v z) :
    ∃ hd, Realizes w s d info z hd p note :=
  Proofs.mixed h hc enabled ext

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel} {inputs : List Surface.File}

/-- A standalone class policy has no additional step or declaration rules. -/
theorem governed (d : Surface.DeclNode) : Governed (rules t) d :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩

/-- Applies to all class jobs, including explicitly signed and inferred values. -/
theorem reachedIn (b : Elaboration.DevelopmentWith r D inputs) {s d p}
    (only : Governed r d.val) (job : Elaboration.Job.install s d p ∈ b.files.jobs) :
    Reached r.target b.world s d p :=
  Proofs.reached b.files.extension.rules_eq only (b.installed job)

/-- Every required source occurrence receives the class interpretation,
even inside a nested module or a typed import. -/
theorem declaredIn (b : Elaboration.DevelopmentWith r D inputs) {k d} (only : Governed r d)
    (required : Required d) (src : Elaboration.InSources inputs k d) : Declared r.target b.world k d :=
  Proofs.declared b only required src

theorem declared (b : Elaboration.DevelopmentWith (rules t) D inputs) {k d}
    (required : Required d) (src : Elaboration.InSources inputs k d) : Declared t b.world k d :=
  declaredIn b (governed d) required src

/-- A registered class specification must be discharged in its own block
and have the full lowered scheme in the final world. -/
theorem discharged (b : Elaboration.DevelopmentWith r D inputs) {s x ascii ty span lookup}
    (a : Source.SignatureIn s.visible lookup ty)
    (job : Elaboration.Job.install s ⟨span, .spec x ascii ty⟩ (signatureNames x.val ascii a) ∈ b.files.jobs) :
    ∃ c, b.world.lookup (s.key x.val) = some ⟨a.qualified.lower, c⟩ :=
  b.pending job rfl

end Adapter
end Silmaril.Logic.Lem.Classes
