module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
public import Silmaril.Logic.Lem.Development.Continuation.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Thms
public import Silmaril.Logic.Lem.Library.Adapter.Thms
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
    (Library.Adapter.rules t a.types).declaration w s d p v
  | .types ds => (∀ x c, ds = [x] → ¬ Library.Scalar.Declares s.path x c) →
    Datatype.Adapter.Declaration a.groups w s d p v
  | .directive (.termRep ..) => p.metadata = [] → match cs with
    | none => False
    | some xs => Directives.Linker.Installs t w s d p v xs
  | .relations .. => Indreln.Source.Adapter.Justified t w s d p v
  | .value (.plain ..) => p.families ≠ [] → Numeric.Adapter.Declaration t a.types w s d.val p v
  | .value (.recursive ..) => (Recursion.Source.policy t).declaration w s d p v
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
  case representation => exact fun bad => List.cons_ne_nil _ _ bad
  case opaqueType decl => exact fun ex => (ex _ _ rfl decl).elim
  case symbol =>
    cases ‹Library.Adapter.Origin ..› with
    | external eq _ => cases d; cases eq; exact fun _ _ => orig
    | boolean eq _ _ _ _ =>
      unfold Library.Boolean.binding? at eq
      split at eq <;> simp_all [owner, Library.Adapter.Symbol.publication]

private theorem recurs (h : (Recursion.Source.policy t).declaration w s d p v) : owner a w s d p v none := by
  cases d
  cases Recursion.Source.policy_form h with
  | recursive => exact h
  | termination => trivial
  | spec =>
    rcases h with (⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, e, _⟩) |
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
      | some xs => Directives.Linker.Installs t w s d cmd.publication v xs) :
    owner a w s d cmd.publication v cs := by
  cases d
  cases h <;> try trivial
  case spec => exact fun ne => (ne rfl).elim
  case admin h => cases h <;> trivial
  case typeRep eq => cases eq; trivial
  case template eq =>
    cases eq
    case infixName => exact fun _ => temp _ _ _ _ rfl
    case replacement => exact fun _ => temp _ _ _ _ rfl
    case aliasDefinition => exact fun ne => (ne rfl).elim
    case binding => cases ‹Directives.Linker.BindingAt ..› <;> trivial

private theorem template {cs} (h : Directives.Linker.Installs t w s d p v cs) :
    owner a w s d p v (some cs) := by
  have orig := h
  cases h <;> refine dirs ‹Directives.Linker.Plans ..› ?_ <;> exact fun _ _ _ _ _ => orig

private theorem direct (a : Prepared t) (h : a.rules.declaration w s d p v) :
    owner a w s d p v none := by
  rcases h with ((l | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  · exact lib l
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
  rcases h with ((l | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  all_goals try contradiction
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

public theorem spec (a : Prepared t) {l x y ty} {e : Library.Adapter.Symbol} (key : s.key e.name = e.key) :
    Library.Adapter.Governed a.rules a.types s ⟨l, .spec x y ty⟩ e.publication := by
  intro _ _ h
  obtain ⟨_, law⟩ := dispatch a h
  apply law (List.cons_ne_nil _ _)
  simpa only [Library.Adapter.Symbol.publication, List.forall_mem_singleton, key] using separate e

private theorem installed {ss} (b : Linked t ss) (h : Installed b.development.world s d p) :
    ∃ (w v : World) (_ : Extension v b.development.world), ∃ cs, owner b.prepared w.frame s d p v.frame cs := by
  obtain ⟨before, i, tail, _⟩ := h
  have hr : before.rules = some b.prepared.rules :=
    (i.extension.comp tail).rules_eq.symm.trans b.development.files.extension.rules_eq
  obtain ⟨_, reg, law⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  exact ⟨before, i.world, tail, dispatch b.prepared (law.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩)⟩

public theorem numeric {ss} (d : Linked t ss) {s l ts b p}
    (job : Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ d.development.files.jobs)
    (family : p.families ≠ []) :
    ∃ before x rhs, bindingRhs b = some (x, rhs) ∧ p.families = [x.val] ∧
      Numeric.Adapter.Defines d.prepared.types before s x.val rhs d.development.world.frame := by
  obtain ⟨w, v, tail, _, rule⟩ := installed d (d.development.installed job)
  have h : Numeric.Adapter.Declaration t d.prepared.types w.frame s (.value (.plain ts b)) p v.frame := rule family
  generalize ew : w.frame = start at h
  cases h with
  | spec h => cases h
  | binding _ eq body => exact ⟨_, _, _, eq, rfl, body.later tail⟩

public theorem replacement {ss} (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.development.files.jobs)
    (certified : pub.metadata = []) :
    Directives.Linker.Realized t s (.directive (.termRep dst kind path xs rep)) pub d.development.world := by
  obtain ⟨w, i, tail, _⟩ := d.development.installed job
  obtain ⟨r, hr, law⟩ := i.justified
  have eq : r = d.prepared.rules := Option.some.inj
    (hr.symm.trans ((i.extension.comp tail).rules_eq.symm.trans d.development.files.extension.rules_eq))
  subst r
  rcases law with raw | ⟨cs, installed, checked⟩
  · exact (direct d.prepared raw certified).elim
  · exact Directives.Linker.Installs.realized (step d.prepared installed certified) checked i.extension tail

public theorem types {ss} (d : Linked t ss) {k ds}
    (src : InSources d.source.inputs k (.types ds))
    (localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares k x c) :
    Datatype.Adapter.Declared d.prepared.groups d.development.world k ds := by
  obtain ⟨scope, span, pub, key, valid, h⟩ := d.development.adapted src rfl rfl
  obtain ⟨before, v, tail, _, rule⟩ := installed d h
  obtain ⟨_, _, _, shape, a, eq, meaning⟩ := Datatype.Adapter.Declaration.after tail (rule (key.symm ▸ localType))
  cases Surface.DeclNode.types.inj shape
  exact ⟨scope, key, a, eq ▸ valid, meaning⟩

public theorem relations (a : Prepared t) : Indreln.Source.Adapter.OwnsRelations a.rules :=
  fun _ _ _ _ _ _ _ _ h => (dispatch a h).elim (fun _ law => law)

public theorem recursion (a : Prepared t) (ts bs) :
    Recursion.Source.Governed a.rules (.value (.recursive ts bs)) :=
  fun _ _ _ _ _ h => (dispatch a h).elim (fun _ law => law)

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
