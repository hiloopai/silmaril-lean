module

public import Silmaril.Logic.Lem.Classes.Adapter.Declaration
public import Silmaril.Logic.Lem.Classes.Adapter.TupleMethod
public import Silmaril.Logic.Lem.Classes.Adapter.Structured.Defs
public import Silmaril.Logic.Lem.Elaboration.Resolve.Proposal
public import Silmaril.Logic.Lem.Elaboration.Code.Claims
import all Init.Data.List.Sort.Basic

/-! # Qualified declarations with premises checked by the enclosing policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Scope DeclPremise Extension Check reject)

/-- Core introduces the last dictionary at local index zero. -/
def slots (q : Qualified) : List String := q.needs.reverse.map dictionaryName

/-- Identification of a child by its exact namespace, type parameters,
source node, dictionary locals, context, result type and term. -/
inductive ChildOf {F : Fragment} (ns : Namespace) (ps ls : List String) (e : Surface.ExprNode) :
    {n d : Nat} → {Γ : Ctx n d} → {a : Ty n} → Term F Γ a → DeclPremise F → Prop where
  | mk {Γ a} (t : Term F Γ a) : ChildOf ns ps ls e t ⟨ns, ps, ls, Γ, e, a, t⟩

abbrev CheckChildren (w : World) (ns : Namespace) := (ps : List String) → Elaboration.RecurKeys w ns ps

/-- For a qualified alias or a partially applied comparator, check the
plain grouped interface before delegating the original term. Otherwise
the enclosing checker must see the expected grouping unchanged. -/
def childKey {n} {a : Ty n} (w : World) (ctx : Context) (ns : Namespace) (ls : List String) (e : Surface.Expr)
    (key : Option (TupleShape.Key a)) :
    {g // g = key.map Subtype.val ∨ g = none ∧ ∃ k, key = some k ∧ Forwarded w ctx ns ls e.val k} :=
  match key with
  | none => ⟨none, .inl rfl⟩
  | some k =>
    match forwarded w ctx ns ls e.val k with
    | some h => ⟨none, .inr ⟨rfl, k, rfl, h.down⟩⟩
    | none => ⟨some k.val, .inl rfl⟩

def checkChild {w : World} {ns : Namespace} (go : CheckChildren w ns) (ctx : Context) (ps ls : List String)
    (e : Surface.Expr) {n d : Nat} (Γ : Ctx n d) (a : Ty n) (key : Option (TupleShape.Key a)) :
    Check {v : Term w.frag Γ a × DeclPremise w.frag //
      ChildOf ns ps ls e.val v.1 v.2 ∧ v.2.Lowered (w := w)} :=
  if h : n = ps.length ∧ d = ls.length then
    match n, d, h.1, h.2, Γ, a, key with
    | _, _, rfl, rfl, Γ, a, key => do
      let group := childKey w ctx ns ls e key
      let ⟨ty, child⟩ ← go ps ls Γ (.empty Γ) e (some a) group.val
      if eq : ty = a then
        let c := eq ▸ child
        return ⟨(c.term, c.declPremise), .mk _, c.lowers⟩
      else reject e.span "incorrect type of qualified body"
  else reject e.span "inconsistent dictionary telescope"

/-- A mixed implicit scheme is a proposal. Only checking the original
expression at that scheme permits installation. -/
inductive Destination (w : World) (s : Scope) (info : Inventory) (node : Surface.DeclNode) :
    Surface.Expr → Spec → Elaboration.Key → Elaboration.Publication → Note → Prop where
  | value (x rhs ps q) :
      binding node = some (x, rhs) → replacement s node = none →
      (info.spec s (primary s x) = some (ps, q) ∨
        info.spec s (primary s x) = none ∧ ps = Elaboration.inferredNames q.plain.arity ∧
          ∀ i : Fin q.plain.arity, i.val ∈ parameters q.plain) →
      Destination w s info node rhs (ps, q) (s.key (primary s x))
        (definitionNames (primary s x)) (.definition (s.key (primary s x)) q)
  | replacement (k rhs req) (sym : w.frag.Const req.2.lower) :
      replacement s node = some (k, rhs) → info.original s k = some req → w.lookup k = some ⟨_, sym⟩ →
      Destination w s info node rhs req (alternative k) (replacementNames k) (.replacement k)

abbrev Fields (w : World) (r : Profile) :=
  ∀ i, Term w.frag r.spec.ctx (r.cls.field r.spec.plain.body i)

/-- Keep the head, default flag and prerequisites of the full instance.
Index each retained body by its original position, including after a gap. -/
def restrictInstance (a : Source.ParsedInstance) (is : List a.profile.cls.Field) : Source.ParsedInstance where
  params := a.params
  profile := {a.profile with cls := restrictClass a.profile.cls is}
  valid := a.valid
  bodies j := a.bodies (sourceField a.profile.cls is j)

/-- A hidden body either checks using type-only imports or has its own
premise in the ordinary policy. Neither route adds a runtime field. -/
inductive Hidden (w : World) (ctx : Context) (ns : Namespace) (a : Source.ParsedInstance) (B : Backend w.frag) :
    List a.profile.cls.Field → List (DeclPremise w.frag) → Prop where
  | nil : Hidden w ctx ns a B [] []
  | typed {i is cs} : InactiveField w ctx ns ns.unavailable a B i → Hidden w ctx ns a B is cs →
      Hidden w ctx ns a B (i :: is) cs
  | child {i is c cs} (u : Term w.frag a.profile.spec.ctx (a.profile.cls.field a.profile.spec.plain.body i)) :
      ChildOf ns a.params (slots a.profile.spec) (a.bodies i).val u c → Hidden w ctx ns a B is cs →
      Hidden w ctx ns a B (i :: is) (c :: cs)

def checkHidden {w ns} (go : CheckChildren w ns) (ctx : Context) (a : Source.ParsedInstance)
    (B : Backend w.frag) (fuel : Nat) : (is : List a.profile.cls.Field) →
    Check {cs // Hidden w ctx ns a B is cs ∧ ∀ c ∈ cs, c.Lowered (w := w)}
  | [] => .ok ⟨[], .nil, by simp⟩
  | i :: is => do
    let ⟨cs, checked, ok⟩ ← checkHidden go ctx a B fuel is
    match checkInactiveField w ctx ns ns.unavailable a B i fuel with
    | .ok h => return ⟨cs, .typed h.down checked, ok⟩
    | .error _ =>
      let r := a.profile
      let ⟨(u, c), h, hc⟩ ← checkChild go ctx a.params (slots r.spec) (a.bodies i)
        r.spec.ctx (r.cls.field r.spec.plain.body i) (fieldKey ns r i)
      return ⟨c :: cs, .child u h checked, by simpa using And.intro hc ok⟩

/-- Given the complete instance checked by `Source.InstanceUsing`,
identify the fields to install and check the complement. -/
inductive FactoryFields (w : World) (ctx : Context) (ns : Namespace) (a : Source.ParsedInstance) :
    Source.ParsedInstance → List (DeclPremise w.frag) → Prop where
  | whole : a.profile.cls ∉ ctx.erased → ctx.selection? a.profile.cls = none →
      FactoryFields w ctx ns a a []
  | selected {is cs} (B : Backend w.frag) : a.profile.cls ∉ ctx.erased →
      ctx.selection? a.profile.cls = some is → B.data = w.data → Installed w ctx.factories B.instances →
      Hidden w ctx ns a B (otherFields a.profile.cls is) cs →
      FactoryFields w ctx ns a (restrictInstance a is) cs

/-- All retained bodies are premises in the preceding world. Hidden
bodies can also refer to unavailable names in the private typing rule. -/
inductive Mixed (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory) :
    Elaboration.Publication → World → Note → List (DeclPremise w.frag) → Prop where
  | value {e ps q k p note c} (u : Term w.frag q.ctx q.plain.body) :
      Destination w s info d.val e (ps, q) k p note → q.Valid → w.lookup k = none →
      ChildOf s.visible ps (slots q) e.val u c →
      Mixed w s d info p (w.extend k q.lower (abstractArgs (q.domains Ty.param) u)) note [c]
  | factory (a : Source.ParsedInstance) (xs : Fields w a.profile)
      (cs : a.profile.cls.Field → DeclPremise w.frag) {old raw extra} :
      info.Instance s.visible d.val raw → FactoryFields w info.context s.visible raw a extra →
      freshInstance s info.context a.profile → w.lookup (s.key (factoryName d.span)) = none →
      Reports w info.context a.profile old →
      (∀ i, ChildOf s.visible a.params (slots a.profile.spec) (a.bodies i).val (xs i) (cs i)) →
      Mixed w s d info (instanceNames d.span)
        (w.extend (s.key (factoryName d.span)) a.profile.builder.lower
          (abstractArgs (a.profile.spec.domains Ty.param) (Dictionary.pack w.data xs)))
        (.factory (s.key (factoryName d.span)) a.profile old) (extra ++ List.ofFn cs)
  | inactive (a : Source.ParsedInstance) (xs : Fields w a.profile)
      (cs : a.profile.cls.Field → DeclPremise w.frag) {old} :
      info.Instance s.visible d.val a → a.profile.cls ∈ info.context.erased →
      freshInstance s info.context a.profile → w.lookup (s.key (factoryName d.span)) = none →
      Reports w info.context (emptyProfile a.profile) old →
      (∀ i, ChildOf s.visible a.params (slots a.profile.spec) (a.bodies i).val (xs i) (cs i)) →
      Mixed w s d info (instanceNames d.span)
        (w.extend (s.key (factoryName d.span)) _ (emptyBody a.profile))
        (.factory (s.key (factoryName d.span)) (emptyProfile a.profile) old) (List.ofFn cs)

structure CheckedChange (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory) where
  world : World
  extension : Extension w world
  publication : Elaboration.Publication
  note : Note
  children : List (DeclPremise w.frag)
  rule : Mixed w s d info publication world note children
  checked : ∀ c ∈ children, c.Lowered (w := w)

variable {w : World} {s : Scope} {d : Surface.Decl} {info : Inventory}

def mixedValue (go : CheckChildren w s.visible) (name : Option Elaboration.Key) {e ps q k p note}
    (h : Destination w s info d.val e (ps, q) k p note) : Check (CheckedChange w s d info) :=
  if hv : q.Valid ∧ (w.lookup k).isNone then
    (expectedKey s.visible name q.plain e.span).bind fun signed =>
    -- Use the same source evidence as the inferred interface note
    -- while checking the fresh formals of an unsigned permutation.
    let key := if name.isNone && !TupleShape.clear q.plain.body then
      let src := interfaceSource e.val
      (inferKey info.context s.visible src.1 src.2 q.plain).map Subtype.val
      else signed
    (checkChild go info.context ps (slots q) e q.ctx q.plain.body key).bind fun ⟨(t, c), ht, hc⟩ => do
    have hf := Option.isNone_iff_eq_none.mp hv.2
    return ⟨_, .add w k _ _ hf, _, _, _, .value t h hv.1 hf ht, by simpa using hc⟩
  else reject d.span "invalid qualified scheme or duplicate definition"

/-- Check every retained body at its specialized type in the original
world. The hidden checks supply no terms to `Dictionary.pack`. -/
def mixedFields (go : CheckChildren w s.visible) (fuel : Nat) (a : Source.ParsedInstance)
    {extra : List (DeclPremise w.frag)} (okExtra : ∀ c ∈ extra, c.Lowered (w := w))
    {raw} (src : info.Instance s.visible d.val raw)
    (fieldsFor : PSum (FactoryFields w info.context s.visible raw a extra)
      (raw = a ∧ a.profile.cls ∈ info.context.erased)) :
    Check (CheckedChange w s d info) :=
  let r := a.profile
  let k := s.key (factoryName d.span)
  if h : freshInstance s info.context r ∧ (w.lookup k).isNone then
    have hf := Option.isNone_iff_eq_none.mp h.2
    let check := fun i => checkChild go info.context a.params (slots r.spec) (a.bodies i) r.spec.ctx
      (r.cls.field r.spec.plain.body i) (fieldKey s.visible r i)
    (Elaboration.gather check).bind fun fields =>
    let xs := fun i => (fields i).val.1
    let cs := fun i => (fields i).val.2
    have ok : ∀ c ∈ List.ofFn cs, c.Lowered (w := w) := by
      intro c hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact (fields i).property.2
    match fieldsFor with
    | .inr ⟨ha, he⟩ =>
      (overlap w info.context (emptyProfile r) d.span fuel).bind fun ⟨_, ho⟩ =>
      .ok ⟨_, .add w k _ _ hf, _, _, _,
        .inactive a xs cs (ha ▸ src) he h.1 hf ho (fun i => (fields i).property.1), ok⟩
    | .inl ha =>
      (overlap w info.context r d.span fuel).bind fun ⟨_, ho⟩ =>
      .ok ⟨_, .add w k _ _ hf, _, _, _, .factory a xs cs src ha h.1 hf ho (fun i => (fields i).property.1),
        fun c hc => (List.mem_append.mp hc).elim (okExtra c) (ok c)⟩
  else reject d.span "duplicate instance identity"

def mixedFactory (go : CheckChildren w s.visible) (fuel : Nat) : Check (CheckedChange w s d info) :=
  (info.readInstance s.visible fuel d).bind fun ⟨a, ha⟩ =>
  if he : a.profile.cls ∈ info.context.erased then
    mixedFields go fuel a (extra := []) (by simp) ha (.inr ⟨rfl, he⟩)
  else
    match hs : info.context.selection? a.profile.cls with
    | none => mixedFields go fuel a (extra := []) (by simp) ha (.inl (.whole he hs))
    | some is => do
      let some ⟨rs, hr⟩ := load w info.context.factories | reject d.span "invalid class instance table"
      let B : Backend w.frag := ⟨w.data, rs, fuel⟩
      (checkHidden go info.context a B fuel (otherFields a.profile.cls is)).bind fun ⟨_, hh, ok⟩ =>
        mixedFields go fuel (restrictInstance a is) ok ha (.inl (.selected B he hs rfl hr hh))

/-- Recover arguments in order from the flattened inferred arrow. -/
def tupleDomain {n} : Nat → Ty n → Option (Ty n × Ty n)
  | 1, .arr a b => some (a, b)
  | k+2, .arr a b => do
    let (c, r) ← tupleDomain (k+1) b
    return (.prod a c, r)
  | _, _ => none

def regroup {n} : List Nat → Ty n → Option (Ty n)
  | [], a => some a
  | k :: ks, a => do
    let (x, b) ← tupleDomain k a
    return .arr x (← regroup ks b)

/-- Read a constant only from a successful check of the literal itself
in the preceding world. No synthetic spelling enters the namespace. -/
def literalSymbol {w : World} {ns : Namespace} (go : CheckChildren w ns) (e : Surface.Expr) :
    Option (Elaboration.Entry (source w.frag)) := do
  let t ← (go [] [] Fin.elim0 (.empty _) e none none).toOption
  let ⟨r, _⟩ ← Elaboration.Synth.monoRef t
  return ⟨r.scheme, .plain r.sym⟩

/-- Only the inferred plain scheme and requirements cross back to the
checker of the original binding. -/
def inferGroups {F : Fragment} (B : Backend F) (widths : List Nat)
    (expr : Inference.Expr (source F) 0) : Option Qualified := do
  let ⟨sig, t⟩ ← Inference.generalize expr
  let needs ← B.requirements t
  let ty ← regroup widths sig.body
  return ⟨⟨sig.arity, ty⟩, needs.eraseDups⟩

/-- Lem enumerates residual constraints by module path, class name
and parameter. Parameters here use their inferred indices. -/
def requirementOrder {n} (x y : Requirement n) : Bool :=
  match compare x.cls.path.dropLast y.cls.path.dropLast with
  | .lt => true
  | .gt => false
  | .eq => match compare x.cls.path.getLast? y.cls.path.getLast? with
    | .lt => true
    | .gt => false
    | .eq => x.param.val ≤ y.param.val

def orderedRequirements.triple {α} (le : α → α → Bool) (x y z : α) : List α :=
  let insert := fun a b => if le a z then a :: (if le b z then [b,z] else [z,b]) else [z,a,b]
  if le x y then insert x y else insert y x

private theorem order3 {α} (le : α → α → Bool) (x y z : α) :
    [x,y,z].mergeSort le = orderedRequirements.triple le x y z := by
  rw [show [x,y,z] = [x,y] ++ [z] from rfl, List.mergeSort_append _ _ (by simp) (by simp),
    List.mergeSort_pair, List.mergeSort_singleton]
  unfold orderedRequirements.triple; split <;> simp [List.merge]

/-- Small dictionary tables reduce directly in kernel proofs of linked exports. -/
def orderedRequirements {n} (xs : List (Requirement n)) :=
  match xs with
  | [] | [_] => xs
  | [x, y] => if requirementOrder x y then xs else [y, x]
  | [x, y, z] => orderedRequirements.triple requirementOrder x y z
  | _ => xs.mergeSort requirementOrder

theorem orderedRequirements_eq {n} (xs : List (Requirement n)) :
    orderedRequirements xs = xs.mergeSort requirementOrder := by
  unfold orderedRequirements
  split <;> simp only [List.mergeSort_nil, List.mergeSort_singleton, List.mergeSort_pair, order3]

theorem orderedRequirements_perm {n} (xs : List (Requirement n)) :
    (orderedRequirements xs).Perm xs := by
  rw [orderedRequirements_eq]; exact List.mergeSort_perm ..

/-- The result of a set image requires SetType of the *projected*
element. Let ordinary instance search discharge or decompose that
goal. If Basic_classes.SetType is absent, only the plain type is proposed. -/
def Context.imageResult (ctx : Context) (F : Fragment) :
    Symbol (F.sum Elaboration.claimSymbols) Elaboration.Restriction.PairImage.result :=
  match ctx.setType? with
  | none => .plain (.inr ([], none))
  | some c => .qualified ⟨Elaboration.Restriction.PairImage.result, [⟨c, (0 : Fin 1)⟩]⟩ (.inr ([], none))

theorem Context.imageResult_needs (ctx : Context) (F : Fragment) :
    (ctx.imageResult F).needs = ctx.setType?.toList.map (fun c => ⟨c, (0 : Fin 1)⟩) := by
  unfold Context.imageResult; cases ctx.setType? <;> rfl

def proposeWith (w : World) (ctx : Context) (ns : Namespace)
    (atom : Surface.Expr → Option (Elaboration.Entry (source w.frag))) (fuel : Nat) (rhs : Surface.Expr) :
    Option Qualified := do
  let (ps, body) := match (proposalHead rhs).val with
    | .lambda args b => (args, b)
    | _ => ([], rhs)
  let v := hintWorld w ctx
  let rs ← load w ctx.factories
  let B := Backend.mk w.data rs.val fuel
  let lift : Hom w.frag (w.frag.sum Elaboration.claimSymbols) := Hom.left
  -- Anonymous symbols stay in the inference fragment. Only the
  -- guarded result of a set image can add a class requirement.
  let withPredicates := fun ls src =>
    let hint : (s : Scheme) → (source (w.frag.sum Elaboration.claimSymbols)).Const s :=
      fun _ => .plain (.inr ([], none))
    Elaboration.proposalTree v ns (Symbol.map lift) atom
      (fun _ => some (hint _)) fuel ls src (some ⟨hint _, ctx.imageResult w.frag⟩)
  let groups := (ps.mapM formalGroup).filter fun gs =>
    !gs.flatten.any (Pattern.Linker.needsPattern ns)
  let some groups := groups | do
    let q ← if let some problem := Structured.collect w ns fuel ps (fun ls =>
        Elaboration.literalProposal v ns atom fuel ls body) then
        Structured.infer B problem
      else do
        let problem ← Structured.collect w ns fuel ps (fun ls => withPredicates ls body)
        Structured.infer (B.map lift) problem
    return {q with needs := orderedRequirements q.needs}
  let input := Elaboration.curry groups.flatten body
  let widths := groups.map List.length
  if let some expr := Elaboration.literalProposal v ns atom fuel [] input then
    inferGroups B widths expr
  else
    let expr ← withPredicates [] input
    let q ← inferGroups (B.map lift) widths expr
    return {q with needs := orderedRequirements q.needs}

def propose (w : World) (ctx : Context) (ns : Namespace) (fuel : Nat) (rhs : Surface.Expr) :
    Option Qualified :=
  proposeWith w ctx ns (fun _ => none) fuel rhs

def mixed (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory)
    (go : CheckChildren w s.visible) (fuel : Nat) : Check (CheckedChange w s d info) :=
  if d.val matches .instanceDef .. then mixedFactory go fuel
  else match hr : replacement s d.val with
    | some (k, e) =>
      match hs : info.original s k with
      | none => reject d.span "missing original overload"
      | some (ps, q) =>
        match Link.qualified? w k q with
        | none => reject d.span "missing original symbol"
        | some sym => mixedValue go (some k) (.replacement k e (ps, q) sym.val hr hs sym.property)
    | none =>
      match hb : binding d.val with
      | none => reject d.span "expected a qualified binding"
      | some (x, rhs) =>
        match hs : info.spec s (primary s x) with
        | some (ps, q) => mixedValue go (some (s.key (primary s x))) (.value x rhs ps q hb hr (.inl hs))
        | none =>
          let check := fun (q : Qualified) =>
            if used : ∀ i : Fin q.plain.arity, i.val ∈ parameters q.plain then
              mixedValue go none (.value x rhs _ q hb hr (.inr ⟨hs, rfl, used⟩))
            else reject d.span "unused type parameter in inferred class signature"
          match (tupleMethod? w info.context s.visible fuel rhs).bind (fun q => (check q).toOption) with
          | some a => .ok a
          | none =>
            match proposeWith w info.context s.visible (literalSymbol go) fuel rhs with
            | none => reject d.span "cannot infer mixed constrained binding"
            | some q => check q

end Silmaril.Logic.Lem.Classes.Adapter
