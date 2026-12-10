module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
public import Silmaril.Logic.Lem.Development.Continuation.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Thms
public import Silmaril.Logic.Lem.Library.Adapter.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Thms
public import Silmaril.Logic.Lem.Library.Boolean.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Thms

/-! # Inverting standard installations and retaining their model contract -/

namespace Silmaril.Logic.Lem.Standard.Proofs
open Elaboration

/-- Only dedicated declaration nodes have an exclusive owner.
Immediately interpreted specifications are catalog symbols or List.(::). -/
private def owner {t} (a : Prepared t) (w : Frame) (s : Scope) (d : Surface.Decl)
    (p : Publication) (v : Frame) (cs : Option (List (DeclPremise w.frag))) : Prop :=
  match d.val with
  | .spec .. => p.values ≠ [] → (∀ x ∈ p.values, s.key x ≠ Recursion.Spine.Cons.key) →
    (Library.Adapter.rules t a.types).declaration w s d p v ∨ a.numbers.rules.declaration w s d p v
  | .types ds => (∀ x c, ds = [x] → ¬ Library.Scalar.Declares s.path x c) →
    Datatype.Adapter.Declaration a.groups w s d p v
  | .directive (.termRep ..) => match cs with
    | none => p.metadata ≠ [] ∧
      (Library.Adapter.Declaration t a.types w s d p w ∨ Library.Lists.Records t w s d.val p)
    | some xs => p.metadata = [] ∧ Directives.Linker.Installs t w s d p v xs
  | .relations .. => Indreln.Source.Adapter.Justified t w s d p v
  | .value (.plain ..) => p.families ≠ [] → Numeric.Adapter.Declaration t a.types w s d.val p v
  | .value (.recursive ..) => match cs with
    | none => (Recursion.Source.policy t).declaration w s d p v
    | some xs => (Recursion.Source.policy t).declarationStep w s d p v xs
  | .classDef .. | .instanceDef .. => match cs with
    | none => Classes.Adapter.DeclarationRule t w s d p v
    | some xs => Classes.Adapter.StepRule w s d p v xs
  | _ => True

variable {t : Surface.Target} {w v : Frame} {s : Scope} {d : Surface.Decl} {p : Publication}

variable {a : Prepared t}

private theorem lib (h : (Library.Adapter.rules t a.types).declaration w s d p v) :
    owner a w s d p v none := by
  have orig := h
  cases h.2 <;> try trivial
  case representation => exact ⟨List.cons_ne_nil _ _, .inl orig.2⟩
  case opaqueType decl => exact fun ex => (ex _ _ rfl decl).elim
  case symbol =>
    cases ‹Library.Adapter.Origin ..› with
    | external eq _ => cases d; cases eq; exact fun _ _ => .inl orig
    | boolean eq _ _ _ _ =>
      unfold Library.Boolean.binding? at eq
      split at eq <;> simp_all [owner, Library.Adapter.Symbol.publication]

private theorem recurs (h : (Recursion.Source.policy t).declaration w s d p v) : owner a w s d p v none := by
  cases d
  cases Recursion.Source.policy_form h with
  | recursive => exact h
  | termination => trivial
  | spec =>
    rcases h with ⟨_, _, _, _, _, _, e, _⟩ |
      ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, x, _, _, _, _, key, _, _, _, _, pub, _⟩
    all_goals try cases e
    subst p
    exact fun _ other => (other x.val (by simp) key).elim

private theorem classes (h : Classes.Adapter.DeclarationRule t w s d p v) : owner a w s d p v none := by
  have orig := h
  cases h with
  | mk _ _ _ _ inst =>
    cases inst with
    | cls _ eq _ _ _ => simpa [owner, eq] using orig
    | instanceDef _ _ e _ _ _ _ => cases d; cases e; exact orig
    | inactive _ e _ _ _ _ _ => cases d; cases e; exact orig
    | specification _ _ _ _ eq => simp [owner, eq, Classes.Adapter.signatureNames]
    | replacement _ _ _ _ _ eq _ _ _ _ =>
      unfold Classes.Adapter.replacement at eq
      split at eq <;> simp_all [owner]
    | value _ _ _ eq _ _ =>
      unfold Classes.Adapter.binding at eq
      split at eq <;> simp_all [owner, Classes.Adapter.definitionNames]

private theorem mixed {cs} (h : Classes.Adapter.StepRule w s d p v cs) :
    owner a w s d p v (some cs) := by
  have orig := h
  cases h with
  | mk _ _ _ _ inst =>
    cases inst with
    | factory _ _ _ e _ _ _ _ => cases d; cases e; exact orig
    | inactive _ _ _ e _ _ _ _ _ => cases d; cases e; exact orig
    | value _ dest _ _ _ =>
      cases dest with
      | replacement _ _ _ _ eq _ _ =>
        unfold Classes.Adapter.replacement at eq
        split at eq <;> simp_all [owner]
      | value _ _ _ _ eq _ _ =>
        unfold Classes.Adapter.binding at eq
        split at eq <;> simp_all [owner, Classes.Adapter.definitionNames]

private theorem dirs {cmd cs} (h : Directives.Linker.Plans t s d.val cmd)
    (temp : ∀ k x n e, cmd = .template k x n e →
      match cs with
      | none => False
      | some xs => Directives.Linker.Installs t w s d (cmd.publication s) v xs) :
    owner a w s d (cmd.publication s) v cs := by
  cases d
  cases h <;> try trivial
  case spec => exact fun ne => (ne rfl).elim
  case admin h => cases h <;> trivial
  case typeRep eq => cases eq; trivial
  case template eq =>
    cases eq
    case infixName | replacement =>
      have checked := temp _ _ _ _ rfl
      cases cs
      · contradiction
      · exact ⟨rfl, checked⟩
    case aliasDefinition => exact fun ne => (ne rfl).elim
    case binding => cases ‹Directives.Linker.BindingAt ..› <;> trivial

private theorem template {cs} (h : Directives.Linker.Installs t w s d p v cs) :
    owner a w s d p v (some cs) := by
  have orig := h
  cases h <;> refine dirs ‹Directives.Linker.Plans ..› ?_ <;> exact fun _ _ _ _ _ => orig

private theorem direct (a : Prepared t) (h : a.rules.declaration w s d p v) :
    owner a w s d p v none := by
  rcases h with arith | ((l | ls | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  · have orig := arith
    cases d; cases arith with
    | symbol spec _ _ => cases spec; exact fun _ _ => .inr orig
    | opaqueType _ name => exact (List.not_mem_nil name).elim
    | imports => trivial
  · exact lib l
  · have rep := ls.2.1
    cases d; cases ls.2.1 with
    | imports => trivial
    | rep => exact ⟨List.cons_ne_nil _ _, .inr rep⟩
  · exact recurs r
  · have orig : Datatype.Adapter.Declaration a.groups w s d p v := dt
    obtain ⟨_, _, _, e, _⟩ := dt
    simp only [owner, e]; exact fun _ => orig
  · have orig : Numeric.Adapter.Declaration t a.types w s d.val p v := n
    cases d; cases n with
    | spec h => cases h; exact fun ne => (ne rfl).elim
    | binding => exact fun _ => orig
  · exact pat.elim
  · exact sug.elim
  · exact classes cls
  · have orig : Indreln.Source.Adapter.Justified t w s d p v := rel
    obtain ⟨_, src, _⟩ := rel
    simpa [owner, src.original] using orig
  · cases d; cases ord.1; trivial
  · cases dir <;> refine dirs ‹Directives.Linker.Plans ..› ?_ <;> intro _ _ _ _ bad <;> cases bad
  · exact tok.elim
  · exact comb.elim

private theorem step (a : Prepared t) {cs} (h : a.rules.declarationStep w s d p v cs) :
    owner a w s d p v (some cs) := by
  rcases h with arith | ((l | ls | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  all_goals try contradiction
  · obtain ⟨_, _, eq⟩ := Recursion.Source.step_form r
    simp only [owner, eq]
    exact r
  · obtain ⟨_, _, _, _, _, _, eq, _, _, _, _, _, _, _, pub, _⟩ := pat
    unfold Pattern.Linker.lhs? at eq
    split at eq <;> simp_all [owner, Pattern.Linker.publication]
  · exact mixed cls
  · exact template ord.1
  · exact template dir

private theorem dispatch (a : Prepared t)
    (h : a.rules.declaration w s d p v ∨ ∃ cs, a.rules.declarationStep w s d p v cs) :
    ∃ cs, owner a w s d p v cs :=
  h.elim (fun law => ⟨_, direct a law⟩) (fun ⟨_, law⟩ => ⟨_, step a law⟩)

private theorem separate (e : Library.Adapter.Symbol) : e.key ≠ Recursion.Spine.Cons.key := by
  cases e with
  | scalar z => cases z <;> simp [Library.Adapter.Symbol.key, Library.Scalar.External.key, Recursion.Spine.Cons.key]
  | boolean o => simp [Library.Adapter.Symbol.key, Library.Boolean.Op.key, Recursion.Spine.Cons.key]
  | failwith => decide

private def otherKeys := Recursion.Spine.Cons.key :: Library.Adapter.symbols.map Library.Adapter.Symbol.key

private theorem symbolKey (e : Library.Adapter.Symbol) : e.key ∈ otherKeys := by
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  cases e with
  | boolean op => exact List.mem_append_right _ (List.mem_map_of_mem op.mem_ops)
  | failwith => exact List.mem_append_left _ (List.mem_cons_self ..)
  | scalar e =>
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    apply List.mem_map_of_mem
    cases e <;> try decide
    case fromNumeral k => cases k <;> decide
    case arithmetic k o => cases k <;> cases o <;> decide
    case comparison k o => cases k <;> cases o <;> decide

/-- Check the finite naming tables, independent of the allocated carriers. -/
private def apart (p : Library.Numbers.Profile) (D : Core.TypeModel) :=
  ((Library.Numbers.catalogue p D).operations.map Library.Numbers.Op.key).all fun k => !otherKeys.contains k

set_option maxRecDepth 4096 in
private theorem tables (p : Library.Numbers.Profile) (D : Core.TypeModel) : apart p D := by
  have digits : toString (32 : Nat) = "32" ∧ toString (64 : Nat) = "64" := by
    constructor <;> cbv <;> rw [Nat.repr_of_ge (by decide), Nat.repr_of_lt (by decide)]
    all_goals simp only [String.singleton_eq_ofList, ← String.ofList_append]; congr 1; simp
  cases p
  · change apart holNumbers .unit = true
    simp only [apart, Library.Numbers.catalogue, Library.Numbers.words, Library.Numbers.wordOps, digits.1, digits.2]
    decide +kernel
  · change apart .isabelle .unit = true
    simp only [apart, Library.Numbers.catalogue, Library.Numbers.words, Library.Numbers.wordOps, digits.1, digits.2]
    decide +kernel

private theorem numberKey (a : Prepared t) {k e} (found : a.numbers.lookup k = some e) :
    k ∉ otherKeys := by
  have test : (a.numbers.operations.map Library.Numbers.Op.key).all fun k => !otherKeys.contains k := by
    cases t <;> first | rfl | exact tables holNumbers _ | exact tables .isabelle _
  have mem := List.mem_of_find?_eq_some found
  have matchKey := List.find?_some found
  have eq : e.key = k := eq_of_beq matchKey
  have h := List.all_eq_true.mp test e.key (List.mem_map_of_mem mem)
  simpa [eq] using h

public theorem spec (a : Prepared t) {l x y ty} {e : Library.Adapter.Symbol} (key : s.key e.name = e.key) :
    Library.Adapter.Governed a.rules a.types s ⟨l, .spec x y ty⟩ e.publication := by
  intro _ _ h
  obtain ⟨_, law⟩ := dispatch a h
  have diff : ∀ x ∈ e.publication.values, s.key x ≠ Recursion.Spine.Cons.key := by
    simpa only [Library.Adapter.Symbol.publication, List.forall_mem_singleton, key] using separate e
  rcases law (List.cons_ne_nil _ _) diff with scalar | arith
  · exact scalar
  · generalize hp : e.publication = pub at arith
    cases arith with
    | symbol spec _ _ =>
      cases spec with
      | intro found eq _ _ _ =>
        have name := congrArg (fun k : Key => k.getLastD "") eq
        simp [Scope.key, Library.Numbers.Op.key] at name
        have same := (List.cons.inj (congrArg Publication.values hp)).1
        exact (numberKey a found (by rw [name, ← same, key]; exact symbolKey e)).elim

private theorem installed {ss} (b : Linked t ss) (h : Installed b.development.world s d p) :
    ∃ (w v : World) (_ : Extension w v) (_ : Extension v b.development.world) (cs : Option (List (DeclPremise w.frag))),
      owner b.prepared w.frame s d p v.frame cs ∧
        ∀ xs, cs = some xs → ∀ c ∈ xs, DeclPremise.Lowered (w := w) c := by
  obtain ⟨before, i, tail, _⟩ := h
  have hr : before.rules = some b.prepared.rules :=
    (i.extension.comp tail).rules_eq.symm.trans b.development.files.extension.rules_eq
  obtain ⟨_, reg, law⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  refine ⟨before, i.world, i.extension, tail, ?_⟩
  rcases law with dec | ⟨cs, dec, checked⟩
  · exact ⟨none, direct b.prepared dec, by simp⟩
  · exact ⟨some cs, step b.prepared dec, fun _ eq => Option.some.inj eq ▸ checked⟩

public theorem number {ss} (d : Linked t ss) {s l x ty e}
    (job : Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ d.development.files.jobs)
    (found : d.prepared.numbers.lookup (s.key x.val) = some e) :
    Library.Numbers.Specifies d.prepared.numbers s e (.spec x none ty) ∧
      e.Realized d.development.world.frame := by
  have different := numberKey d.prepared found
  have matchKey := List.find?_some found
  have eq : e.key = s.key x.val := eq_of_beq matchKey
  have name := congrArg (fun k : Key => k.getLastD "") eq
  simp [Scope.key, Library.Numbers.Op.key] at name
  obtain ⟨w, v, _, tail, _, rule, _⟩ := installed d (d.development.installed job)
  have diff : ∀ z ∈ e.publication.values, s.key z ≠ Recursion.Spine.Cons.key := by
    simp only [Library.Numbers.Op.publication, List.forall_mem_singleton, name]
    exact fun bad => different (bad ▸ List.mem_cons_self ..)
  rcases rule (List.cons_ne_nil _ _) diff with scalar | arith
  · have ex : s.key x.val ∉ Library.Adapter.externals.map Library.Adapter.Symbol.key := by
      rintro mem
      obtain ⟨u, _, eq⟩ := List.mem_map.mp mem
      exact different (eq ▸ symbolKey u)
    exact ((Library.Numbers.scalar_excludes ex _ _).1 scalar).elim
  · generalize hp : e.publication = pub at arith
    cases arith with
    | symbol spec _ real =>
      have src := spec
      cases spec with
      | intro key _ _ _ _ =>
        cases Option.some.inj (key.symm.trans found)
        exact ⟨src, real.map tail⟩

public theorem numeric {ss} (d : Linked t ss) {s l ts b p}
    (job : Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ d.development.files.jobs)
    (family : p.families ≠ []) :
    ∃ before x rhs, bindingRhs b = some (x, rhs) ∧ p.families = [x.val] ∧
      Numeric.Adapter.Defines d.prepared.types before s x.val rhs d.development.world.frame := by
  obtain ⟨w, v, _, tail, _, rule, _⟩ := installed d (d.development.installed job)
  have h : Numeric.Adapter.Declaration t d.prepared.types w.frame s (.value (.plain ts b)) p v.frame := rule family
  generalize ew : w.frame = start at h
  cases h with
  | spec h => cases h
  | binding _ eq body => exact ⟨_, _, _, eq, rfl, body.later tail⟩

public theorem printer {ss} (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.foreignSites) :
    ∃ w : World, Nonempty (Extension w d.development.world) ∧
      (Library.Adapter.Declaration t d.prepared.types w.frame s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub w.frame ∨
        Library.Lists.Records t w.frame s (.directive (.termRep dst kind path xs rep)) pub) := by
  obtain ⟨mem, foreign⟩ := List.mem_filter.mp job
  obtain ⟨w, _, first, tail, cs, rule, _⟩ := installed d (d.development.installed mem)
  cases cs with
  | none => exact ⟨w, ⟨first.comp tail⟩, rule.2⟩
  | some _ => simp [foreignSite, rule.1] at foreign

public theorem replacement {ss} (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.development.files.jobs)
    (certified : pub.metadata = []) :
    Directives.Linker.Realized t s (.directive (.termRep dst kind path xs rep)) pub d.development.world := by
  obtain ⟨w, _, first, tail, cs, rule, checked⟩ := installed d (d.development.installed job)
  cases cs with
  | none => exact (rule.1 certified).elim
  | some children => exact Directives.Linker.Installs.realized rule.2 (checked children rfl) first tail

public theorem types {ss} (d : Linked t ss) {k ds}
    (src : InSources d.source.inputs k (.types ds))
    (localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares k x c) :
    Datatype.Adapter.Declared d.prepared.groups d.development.world k ds := by
  obtain ⟨scope, span, pub, key, valid, h⟩ := d.development.adapted src rfl rfl
  obtain ⟨before, v, _, tail, _, rule, _⟩ := installed d h
  obtain ⟨_, _, _, shape, a, eq, meaning⟩ := Datatype.Adapter.Declaration.after tail (rule (key.symm ▸ localType))
  cases Surface.DeclNode.types.inj shape
  exact ⟨scope, key, a, eq ▸ valid, meaning⟩

public theorem relations (a : Prepared t) : Indreln.Source.Adapter.OwnsRelations a.rules :=
  fun _ _ _ _ _ _ _ _ h => (dispatch a h).elim (fun _ law => law)

public theorem recursion (a : Prepared t) (ts bs) :
    Recursion.Source.Governed a.rules (.value (.recursive ts bs)) :=
  ⟨fun _ _ _ _ _ h => direct a h, fun _ _ _ _ _ _ h => step a h⟩

public theorem classDef (a : Prepared t) (flag x arg ms) :
    Classes.Adapter.Governed a.rules (.classDef flag x arg ms) :=
  ⟨fun _ _ _ _ _ h => direct a h, fun _ _ _ _ _ _ h => step a h⟩

public theorem instanceDef (a : Prepared t) (flag q c arg ds) :
    Classes.Adapter.Governed a.rules (.instanceDef flag q c arg ds) :=
  ⟨fun _ _ _ _ _ h => direct a h, fun _ _ _ _ _ _ h => step a h⟩

public theorem continues {ss more} {d : Linked t ss} {next : Linked t (ss ++ more)}
    (ok : Standard.linkAfter d more = .ok next) : Development.Continues d.development next.development := by
  unfold Standard.linkAfter at ok
  split at ok
  · cases ok
  · rename_i fs parsed
    cases h : Elaboration.linkAfter d.prepared.hooks d.development fs with
    | error err => rw [h] at ok; cases ok
    | ok suffix =>
      rw [h] at ok
      cases Except.ok.inj ok
      exact Development.linkAfter_continues h

end Silmaril.Logic.Lem.Standard.Proofs
