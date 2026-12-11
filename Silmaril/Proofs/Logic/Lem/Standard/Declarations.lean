module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
public import Silmaril.Logic.Lem.Development.Continuation.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Thms
public import Silmaril.Logic.Lem.Library.Adapter.Thms
public import Silmaril.Logic.Lem.Library.Basic.Thms
public import Silmaril.Logic.Lem.Library.Structural.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Thms
public import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
public import Silmaril.Logic.Lem.Library.Word.Correspondence
import Silmaril.Proofs.Logic.Lem.Standard.Keys
public import Silmaril.Logic.Lem.Numeric.Adapter.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Thms

/-! # Inverting standard installations and retaining their model contract -/

namespace Silmaril.Logic.Lem.Standard.Proofs
open Elaboration

private def specRule {t} (a : Prepared t) (w : Frame) (s : Scope) (d : Surface.Decl)
    (p : Publication) (v : Frame) : Prop :=
  match area s.path with
  | .ordinary => (Library.Adapter.rules t a.types).declaration w s d p v ∨ a.numbers.rules.declaration w s d p v
  | .word => a.wordRules.declaration w s d p v
  | .collections => Library.Collections.Declaration a.collections t w s d p v
  | .basic => (Library.Basic.rules t).declaration w s d p v
  | .description => (Library.Structural.Description.rulesFor t (some a.groups)).declaration w s d p v

/-- A family promise must check the written scheme in the visible namespace.
Immediately interpreted specifications are catalog symbols or List.(::). -/
private def owner {t} (a : Prepared t) (w : Frame) (s : Scope) (d : Surface.Decl)
    (p : Publication) (v : Frame) (cs : Option (List (DeclPremise w.frag))) : Prop :=
  match d.val with
  | .spec _ _ ty => match p.pendingFamily with
    | none => p.values ≠ [] → (∀ x ∈ p.values, s.key x ≠ Recursion.Spine.Cons.key) →
      specRule a w s d p v
    | some (_, _, sig) =>
      (Numeric.Adapter.Declaration t a.types w s d.val p v ∨ Numeric.Adapter.Constrained.Declaration t a.types w s d.val p v) ∧
      if Classes.Source.predicates ty = [] then Numeric.Source.SpecifiesIn s.visible ty sig
      else ∃ (before : World) (i : Numeric.Adapter.Constrained.Site before) (q : Numeric.Adapter.Constrained.Signature),
        q.Specifies s.visible (i.lookup s.visible) ty ∧ q.lower = sig
  | .types ds => (∀ x c, ds = [x] → ¬ Library.Scalar.Declares s.path x c) →
    (s.path = ["Machine_word"] → ∀ x, ds = [x] → Library.Word.opaque? (wordProfile a.size) x = none) →
    Datatype.Adapter.Declaration a.groups w s d p v
  | .directive (.typeRep _ _ _ rhs) => (rhs.val matches .backend ..) = false → p.metadata = [] →
    ∃ k, p = Directives.Linker.annotateKey k ∧ Directives.Linker.Carriers.Site t w.types s d.val k
  | .directive (.termRep _ .field ..) | .directive (.asciiRep _ .field ..) =>
    ∃ xs, cs = some xs ∧ Directives.Linker.Field.Step a.groups t w s d.val p v xs
  | .directive (.termRep _ _ _ _ rhs) => match cs with
    | none => (p.metadata ≠ [] ∧ a.Printer w s d p) ∨
        (p.metadata = [] ∧ ((rhs = .undefined ∧ Unavailable.Effect t s d.val p) ∨
          (p.families ≠ [] ∧ Numeric.Adapter.Declaration t a.types w s d.val p v)))
    | some xs => p.metadata = [] ∧ Directives.Linker.Installs t w s d p v xs
  | .relations .. => Indreln.Source.Adapter.Justified t w s d p v
  | .value (.plain ..) => p.families ≠ [] →
      Numeric.Adapter.Declaration t a.types w s d.val p v ∨ Numeric.Adapter.Constrained.Declaration t a.types w s d.val p v
  | .value (.inline ..) => OrdinaryInline s d.val p → match cs with
    | none => Directives.Linker.Fallback.Defers t w s d.val p v
    | some xs => Directives.Linker.Installs t w s d p v xs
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
  case representation => exact .inl ⟨List.cons_ne_nil _ _, .inl orig.2⟩
  case opaqueType decl => exact fun ex => (ex _ _ rfl decl).elim
  case symbol =>
    cases ‹Library.Adapter.Origin ..› with
    | external eq _ =>
      cases d; cases eq with
      | intro _ key _ _ =>
        intro _ _
        rw [specRule, (areaAt (s := s) key).trans (symbolArea _)]
        exact .inl orig
    | boolean eq key _ _ _ =>
      have path := congrArg List.dropLast key
      simp [Scope.key, Library.Boolean.Op.key] at path
      unfold Library.Boolean.binding? at eq
      split at eq <;> simp_all [owner, OrdinaryInline, Library.Adapter.Symbol.publication]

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
      split at eq <;> simp_all [owner, OrdinaryInline, Classes.Adapter.replacement]
    | value _ _ _ eq _ _ =>
      unfold Classes.Adapter.binding at eq
      split at eq <;> simp_all [owner, OrdinaryInline, Classes.Adapter.definitionNames]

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
        split at eq <;> simp_all [owner, OrdinaryInline, Classes.Adapter.replacement]
      | value _ _ _ _ eq _ _ =>
        unfold Classes.Adapter.binding at eq
        split at eq <;> simp_all [owner, OrdinaryInline, Classes.Adapter.definitionNames]

private theorem dirs {cmd cs} (h : Directives.Linker.Plans t s d.val cmd)
    (adm : ∀ sym op, cmd = .admin sym op → Directives.Linker.known w s sym)
    (temp : ∀ k x n e, cmd = .template k x n e →
      match cs with
      | none => False
      | some xs => Directives.Linker.Installs t w s d (cmd.publication s) v xs) :
    owner a w s d (cmd.publication s) v cs := by
  cases d
  cases h <;> try trivial
  case spec => exact fun ne => (ne rfl).elim
  case admin h =>
    have known := adm _ _ rfl
    cases h <;> trivial
  case typeRep eq =>
    cases eq with
    | mk on addr ps uniq lhs rhs => exact fun _ _ => ⟨_, rfl, .mk on addr ps uniq lhs rhs fun _ => rfl⟩
  case template eq =>
    cases eq
    case infixName | replacement | fromSpec =>
      have checked := temp _ _ _ _ rfl
      cases cs
      · contradiction
      · exact ⟨rfl, checked⟩
    case aliasDefinition => exact fun ne => (ne rfl).elim
    case binding =>
      cases ‹Directives.Linker.BindingAt ..› with
      | transform => trivial
      | inline =>
        intro _
        have checked := temp _ _ _ _ rfl
        cases cs
        · contradiction
        · exact checked

private theorem template {cs} (h : Directives.Linker.Installs t w s d p v cs) :
    owner a w s d p v (some cs) := by
  have orig := h
  cases h <;> refine dirs ‹Directives.Linker.Plans ..› (by intro _ _ bad; cases bad) ?_ <;> exact fun _ _ _ _ _ => orig

private theorem machine (h : a.wordRules.declaration w s d p v) : owner a w s d p v none := by
  have orig := h
  cases h with
  | symbol src _ _ =>
    cases d; cases src with
    | intro _ _ path _ _ _ _ _ =>
      intro _ _
      rw [specRule, path, wordArea]
      exact orig
  | inactive _ src => cases d; cases src; exact fun no => (no rfl).elim
  | site site _ _ =>
    unfold Library.Word.site? at site
    split at site <;> simp_all [owner, Prepared.Printer]
    all_goals simp [Option.bind_eq_some_iff, guard] at site
    · obtain ⟨_, _, _, _, _, rfl, _⟩ := site
      trivial
    · obtain ⟨_, path, _, found, _⟩ := site
      intro _ ordinary
      rw [ordinary path] at found
      cases found
    · obtain ⟨_, _, _, _, rfl, _⟩ := site
      exact fun _ bad => (List.cons_ne_nil _ _ bad).elim
    · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := site
      exact .inl (List.cons_ne_nil _ _)

private theorem direct (a : Prepared t) (h : a.rules.declaration w s d p v) :
    owner a w s d p v none := by
  change ((a.numberRules.declaration w s d p v ∨ a.externalRules.declaration w s d p v) ∨
    Numeric.Adapter.Constrained.Declaration t a.types w s d.val p v) ∨
    a.sourceRules.declaration w s d p v at h
  rw [a.external_iff, Prepared.numberRules, numbersAt_rules] at h
  rcases h with ((arith | (rep | wait | absent | missing) | ((sites | basic | structural | desc) | word) | coll) | qualified) | ((l | ls | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  · have orig := arith
    cases d; cases arith with
    | symbol spec _ _ =>
      cases spec with
      | intro found _ _ _ _ =>
        intro _ _
        rw [specRule, (areaAt rfl).trans (numberKey a found).2]
        exact .inr orig
    | opaqueType _ name => exact (List.not_mem_nil name).elim
    | imports => trivial
  · obtain ⟨k, site, pub, _⟩ := rep
    have orig := site
    cases d; cases site; exact fun _ _ => ⟨k, pub, orig⟩
  · have orig := wait
    cases d; cases wait; exact fun _ => orig
  · have orig := absent.1
    cases d; cases absent.1 with
    | spec | qualified => exact fun ne => (ne rfl).elim
    | confirm => exact .inr ⟨rfl, .inl ⟨rfl, orig⟩⟩
    | «alias» => trivial
  · cases d
    rcases missing.1 with unbound | extremum
    · cases unbound; exact fun ne => (ne rfl).elim
    · have orig := extremum
      cases extremum with
      | spec => exact fun ne => (ne rfl).elim
      | printer => exact .inl ⟨List.cons_ne_nil _ _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl orig)))))))⟩
  · have orig := sites.1
    cases d; cases sites.1 with
    | missing => exact fun ne => (ne rfl).elim
    | termPrinter => exact .inl ⟨List.cons_ne_nil _ _, .inr (.inr (.inr (.inr (.inr (.inl orig)))))⟩
    | typePrinter => exact fun _ bad => (List.cons_ne_nil _ _ bad).elim
    | warning => trivial
  · have orig := basic
    cases d; cases basic.2 with
    | printer => exact .inl ⟨List.cons_ne_nil _ _, .inr (.inr (.inr (.inl orig.2)))⟩
    | unavailable spec _ => cases spec; exact fun ne => (ne rfl).elim
    | value spec _ _ =>
      cases spec with
      | intro path _ _ _ _ =>
        intro _ _
        rw [specRule, path]
        exact orig
  · obtain ⟨rfl, metadata, _⟩ := Library.Structural.retains structural
    have form := structural.1
    unfold Library.Structural.siteKind at form
    split at form <;> simp_all [owner, Prepared.Printer]
    cases ‹Surface.Component› <;> try trivial
    obtain ⟨_, found, _⟩ := structural.2
    rw [‹d.val = _›] at found
    simp [Library.Structural.identify] at found
  · cases desc.2.2.2.1
    cases d; cases desc.2.1 with
    | mk key _ _ _ =>
      intro _ _
      rw [specRule, areaAt key]
      exact desc
  · exact machine word
  · have orig := coll
    cases coll with
    | mapType => intro bad; cases bad
    | imports | family => trivial
    | printer => exact .inl ⟨List.cons_ne_nil _ _, .inr (.inr (.inr (.inr (.inr (.inr (.inl orig))))))⟩
    | op _ _ _ o _ _ h _ _ =>
      cases d; cases h with
      | spec _ _ key _ _ _ _ =>
        intro _ _
        rw [specRule, (areaAt key).trans (collectionArea o)]
        exact orig
  · have orig := qualified
    cases d; cases qualified with
    | spec before i mixed formed =>
      refine ⟨.inr orig, ?_⟩
      split
      · simp_all [Numeric.Adapter.Constrained.mixed]
      · exact ⟨before, i, _, formed, rfl⟩
    | binding => exact fun _ => .inr orig
  · exact lib l
  · have rep := ls.2.1
    cases d; cases ls.2.1 with
    | stringType => intro bad; cases bad
    | imports | patterns => trivial
    | missing => exact fun ne => (ne rfl).elim
    | rep => exact .inl ⟨List.cons_ne_nil _ _, .inr (.inl rep)⟩
  · exact recurs r
  · have orig : Datatype.Adapter.Declaration a.groups w s d p v := dt
    obtain ⟨_, _, _, e, _⟩ := dt
    simp only [owner, e]; exact fun _ _ => orig
  · have orig : Numeric.Adapter.Declaration t a.types w s d.val p v := n
    cases d; cases n with
    | spec h =>
      cases h with
      | @family _ _ ty _ formed =>
        have plain : Classes.Source.predicates ty = [] := by
          cases ty with | mk q _ => cases q <;> exact formed.1
        refine ⟨.inl orig, ?_⟩
        simpa only [ite_eq_left plain] using formed
    | binding => exact fun _ => .inl orig
    | representation => exact .inr ⟨rfl, .inr ⟨List.cons_ne_nil _ _, orig⟩⟩
  · exact pat.elim
  · exact sug.elim
  · exact classes cls
  · have orig : Indreln.Source.Adapter.Justified t w s d p v := rel
    obtain ⟨_, src, _⟩ := rel
    simpa [owner, src.original] using orig
  · cases d; cases ord.1; intro bad; cases bad
  · cases dir <;> refine dirs ‹Directives.Linker.Plans ..› ?_ (by intro _ _ _ _ bad; cases bad) <;>
      intro _ _ eq <;> cases eq
    assumption
  · exact tok.elim
  · exact comb.elim

private theorem step (a : Prepared t) {cs} (h : a.rules.declarationStep w s d p v cs) :
    owner a w s d p v (some cs) := by
  rcases h with imp | ((l | ls | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  all_goals try contradiction
  · exact (a.noImportDeclStep imp).elim
  · obtain ⟨_, _, eq⟩ := Recursion.Source.step_form r
    simp only [owner, eq]
    exact r
  · obtain ⟨_, _, _, _, _, _, eq, _, _, _, _, _, _, _, pub, _⟩ := pat
    unfold Pattern.Linker.lhs? at eq
    split at eq <;> simp_all [owner, Pattern.Linker.publication]
  · exact mixed cls
  · exact template ord.1
  · rcases dir with dir | field
    · exact template dir
    · cases d; have law := field; cases field <;> exact ⟨_, rfl, law⟩

private theorem dispatch (a : Prepared t)
    (h : a.rules.declaration w s d p v ∨ ∃ cs, a.rules.declarationStep w s d p v cs) :
    ∃ cs, owner a w s d p v cs :=
  h.elim (fun law => ⟨_, direct a law⟩) (fun ⟨_, law⟩ => ⟨_, step a law⟩)

public theorem basic (a : Prepared t) {l x y ty} (scope : s.path = ["Basic_classes"]) :
    Library.Basic.Governed a.rules s ⟨l, .spec x y ty⟩ Library.Basic.structuralSite := by
  intro _ _ h
  obtain ⟨_, law⟩ := dispatch a h
  have diff : ∀ x ∈ Library.Basic.structuralSite.values, s.key x ≠ Recursion.Spine.Cons.key := by
    simp [Scope.key, scope, Recursion.Spine.Cons.key]
  have spec := law (List.cons_ne_nil _ _) diff
  rw [specRule, scope] at spec
  exact spec

public theorem spec (a : Prepared t) {l x y ty} {e : Library.Adapter.Symbol} (key : s.key e.name = e.key) :
    Library.Adapter.Governed a.rules a.types s ⟨l, .spec x y ty⟩ e.publication := by
  intro _ _ h
  obtain ⟨_, law⟩ := dispatch a h
  have diff : ∀ x ∈ e.publication.values, s.key x ≠ Recursion.Spine.Cons.key := by
    simpa only [Library.Adapter.Symbol.publication, List.forall_mem_singleton, key] using separate e
  have spec := law (List.cons_ne_nil _ _) diff
  rw [specRule, (areaAt key).trans (symbolArea e)] at spec
  rcases spec with scalar | arith
  · exact scalar
  · generalize hp : e.publication = pub at arith
    cases arith with
    | symbol spec _ _ =>
      cases spec with
      | intro found eq _ _ _ =>
        have name := congrArg (fun k : Key => k.getLastD "") eq
        simp [Scope.key, Library.Numbers.Op.key] at name
        have same := (List.cons.inj (congrArg Publication.values hp)).1
        exact ((numberKey a found).1 (by rw [name, ← same, key]; exact symbolKey e)).elim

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

public theorem numberIn (a : Prepared t) {r fs s l x ty e}
    (b : Elaboration.DevelopmentWith r a.types fs)
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ b.files.jobs)
    (found : a.numbers.lookup (s.key x.val) = some e)
    (only : ∀ w v,
      (r.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, r.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs) →
      (a.rules.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, a.rules.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs)) :
    Library.Numbers.Specifies a.numbers s e (.spec x none ty) ∧ e.Realized b.world.frame := by
  obtain ⟨different, here⟩ := numberKey a found
  have matchKey := List.find?_some found
  have eq : e.key = s.key x.val := eq_of_beq matchKey
  have name := congrArg (fun k : Key => k.getLastD "") eq
  simp [Scope.key, Library.Numbers.Op.key] at name
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr : w.rules = some r := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, law⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  obtain ⟨_, rule⟩ := dispatch a (only _ _ (law.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩))
  have diff : ∀ z ∈ e.publication.values, s.key z ≠ Recursion.Spine.Cons.key := by
    simp only [Library.Numbers.Op.publication, List.forall_mem_singleton, name]
    exact fun bad => different (bad ▸ List.mem_cons_self ..)
  have spec := rule (List.cons_ne_nil _ _) diff
  rw [specRule, (areaAt rfl).trans here] at spec
  rcases spec with scalar | arith
  · have ex : s.key x.val ∉ Library.Adapter.externals.map Library.Adapter.Symbol.key := by
      rintro mem
      obtain ⟨u, _, eq⟩ := List.mem_map.mp mem
      exact different (eq ▸ symbolKey u)
    exact ((Library.Numbers.scalar_excludes ex _ _).1 scalar).elim
  · generalize i.world = v at arith tail
    generalize hp : e.publication = pub at arith
    cases arith with
    | symbol spec _ real =>
      have src := spec
      cases spec with
      | intro key _ _ _ _ =>
        cases Option.some.inj (key.symm.trans found)
        exact ⟨src, real.map tail⟩

public theorem wordSpec (a : Prepared t) {w v s l x ty} {e : Library.Word.Symbol}
    (key : s.key x.val = e.key)
    (h : a.rules.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs) :
    Library.Word.Declaration a.backend (wordProfile a.size) a.types w s ⟨l, .spec x none ty⟩ e.publication v := by
  have here : area s.path = .word := by rw [areaAt key]; simpa [Library.Word.Symbol.key] using wordArea e
  obtain ⟨_, rule⟩ := dispatch a h
  have spec := rule (List.cons_ne_nil _ _) (fun x _ => distinctCons (by rw [here]; decide) x)
  rw [specRule, here] at spec
  exact spec

public theorem wordIn (a : Prepared t) {r fs s l x ty e}
    (b : Elaboration.DevelopmentWith r a.types fs)
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ b.files.jobs)
    (found : Library.Word.find? t (s.key x.val) = some e)
    (only : ∀ w v,
      (r.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, r.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs) →
      (a.rules.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, a.rules.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs)) :
    Library.Word.Origin t s e (.spec x none ty) ∧
      e.Realized a.backend (wordProfile a.size) a.types b.world.frame := by
  have matchKey := List.find?_some found
  have eq : s.key x.val = e.key := (eq_of_beq (Bool.and_eq_true_iff.mp matchKey).2).symm
  have name : x.val = e.name := by
    simpa [Scope.key, Library.Word.Symbol.key] using congrArg (fun k : Key => k.getLastD "") eq
  have key : Library.Word.find? a.backend.target (s.key e.name) = some e := by
    rwa [a.selected, ← name]
  have law := Library.Word.installedOf (P := wordProfile a.size) (D := a.types) b job key
    (fun _ _ h => wordSpec a eq (only _ _ h))
  rw [a.selected] at law
  exact law

open Library.Structural.Description in
public theorem descriptionRule (a : Prepared t) {w s l x ty v}
    (h : a.rules.declaration w s ⟨l, .spec x none ty⟩ publication v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .spec x none ty⟩ publication v cs)
    (scope : s.path = ["Function_extra"]) :
    Specifies s (.spec x none ty) ∧ w.lookup key = none ∧ AtPlan a.groups v := by
  obtain ⟨_, rule⟩ := dispatch a h
  have spec := rule (List.cons_ne_nil _ _) (fun x _ => distinctCons (by rw [scope]; decide) x)
  rw [specRule, scope] at spec
  exact ⟨spec.2.1, spec.2.2.1, spec.2.2.2.2⟩

open Library.Structural.Description in
public theorem descriptionAt {ss} (d : Linked t ss) {s l x ty}
    (job : Job.install s ⟨l, .spec x none ty⟩ publication ∈ d.development.files.jobs)
    (scope : s.path = ["Function_extra"]) :
    Specifies s (.spec x none ty) ∧ AtPlan d.prepared.groups d.development.world.frame := by
  obtain ⟨_, i, tail, _⟩ := d.development.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans d.development.files.extension.rules_eq
  obtain ⟨_, reg, law⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  obtain ⟨spec, _, h⟩ := descriptionRule d.prepared (law.imp_right fun ⟨cs, ok, _⟩ => ⟨cs, ok⟩) scope
  exact ⟨spec, h.after tail⟩

open Library.Structural.Description in
public theorem description {ss} (d : Linked t ss) {s l x ty}
    (job : Job.install s ⟨l, .spec x none ty⟩ publication ∈ d.development.files.jobs)
    (scope : s.path = ["Function_extra"]) :
    Specifies s (.spec x none ty) ∧ Realized d.development.world.frame := by
  obtain ⟨src, old, _, law⟩ := descriptionAt d job scope
  exact ⟨src, old, law⟩

section
open Library.Structural
open Description (meaning)

private theorem descriptionTransport {w : World} {D : Core.TypeModel} (hd : w.types = D)
    {old : List Core.TypeCtor} (h : (Maybe.group old).Realizes w.types)
    (c : w.frag.Const descriptionScheme) (law : w.runtime _ c = meaning h) :
    w.runtimeAt hd _ c = meaning (hd ▸ h) := by
  cases hd
  exact law

public theorem descriptionValue {ss path} (d : Linked t ss) {s l x ty}
    (job : Job.install s ⟨l, .spec x none ty⟩ Description.publication ∈ d.development.files.jobs)
    (scope : s.path = ["Function_extra"]) (u : Shallow.Value d.development path descriptionScheme)
    (canonical : u.key = Description.key) :
    ∃ (old : List Core.TypeCtor) (h : (Maybe.group old).Realizes d.prepared.types),
      ∀ δ, u.apply δ = meaning h δ := by
  obtain ⟨old, h, c, found, law⟩ := (description d job scope).2
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj
    (u.found.symm.trans ((congrArg d.development.world.lookup canonical).trans found)))).2
  have hd : d.development.world.types = d.prepared.types := d.development.files.extension.types_eq
  exact ⟨old, hd ▸ h, fun δ => congrFun (descriptionTransport hd h _ law) δ⟩

end

public theorem collectionSpec (a : Prepared t) {s l x ascii ty} {o : Library.Collections.Op}
    (key : s.key x.val = o.slot.key)
    {w v} (h : a.rules.declaration w s ⟨l, .spec x ascii ty⟩ o.publication v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .spec x ascii ty⟩ o.publication v cs) :
    Library.Collections.Declaration a.collections t w s ⟨l, .spec x ascii ty⟩ o.publication v := by
  have here := (areaAt key).trans (collectionArea o)
  obtain ⟨_, rule⟩ := dispatch a h
  have spec := rule (List.cons_ne_nil _ _) (fun x _ => distinctCons (by rw [here]; decide) x)
  rw [specRule, here] at spec
  exact spec

public theorem collection {ss} (d : Linked t ss) {s l x ascii ty} {o : Library.Collections.Op}
    (job : Job.install s ⟨l, .spec x ascii ty⟩ o.publication ∈ d.development.files.jobs)
    (key : s.key x.val = o.slot.key) :
    ∃ info f, Library.Collections.Origin t s info o (.spec x ascii ty) ∧
      d.prepared.collections o = some f ∧ Library.Collections.Realized o f d.development.world.frame := by
  have here := (areaAt key).trans (collectionArea o)
  obtain ⟨_, _, _, tail, _, rule, _⟩ := installed d (d.development.installed job)
  have spec := rule (List.cons_ne_nil _ _) (fun x _ => distinctCons (by rw [here]; decide) x)
  rw [specRule, here] at spec
  obtain ⟨cs, f, src, supplied, realized⟩ := Library.Collections.named spec key
  exact ⟨cs, f, src, supplied, realized.map tail⟩

public theorem familySpec (a : Prepared t) {w s l x ascii ty p v}
    (h : a.rules.declaration w s ⟨l, .spec x ascii ty⟩ p v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .spec x ascii ty⟩ p v cs)
    (site : p.pendingFamily.isSome) :
    Numeric.Adapter.Declaration t a.types w s (.spec x ascii ty) p v ∨
      Numeric.Adapter.Constrained.Declaration t a.types w s (.spec x ascii ty) p v := by
  obtain ⟨_, rule⟩ := dispatch a h
  obtain ⟨_, someSig⟩ := Option.isSome_iff_exists.mp site
  simp only [owner, someSig] at rule
  exact rule.1

public theorem familyBinding (a : Prepared t) {w s l ts b p v}
    (h : a.rules.declaration w s ⟨l, .value (.plain ts b)⟩ p v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .value (.plain ts b)⟩ p v cs)
    (site : p.families ≠ []) :
    Numeric.Adapter.Declaration t a.types w s (.value (.plain ts b)) p v ∨
      Numeric.Adapter.Constrained.Declaration t a.types w s (.value (.plain ts b)) p v := by
  obtain ⟨_, rule⟩ := dispatch a h
  exact rule site

public theorem numericSpec {ss} (d : Linked t ss) {k ns ty}
    (spec : d.development.familySpec k = some (ns, ty)) (plain : Classes.Source.predicates ty = []) :
    ∃ (sig : Numeric.Source.Signature) (f : Numeric.Family d.development.world.frag),
      Numeric.Source.SpecifiesIn ns ty sig ∧ d.development.world.familyAt k = some f ∧ sig.profile = f.profile := by
  obtain ⟨_, _, _, _, _, _, _, _, job, rfl, _, pending, found, eq⟩ := d.development.familySpec_origin spec
  obtain ⟨_, _, _, _, _, rule, _⟩ := installed d (d.development.installed job)
  simp only [owner, pending, ite_eq_left plain] at rule
  exact ⟨_, _, rule.2, found, eq⟩

open Numeric.Adapter.Constrained in
public theorem qualifiedNumericSpec {ss} (d : Linked t ss) {k ns ty}
    (spec : d.development.familySpec k = some (ns, ty)) (needs : Classes.Source.predicates ty ≠ []) :
    ∃ (w : World) (i : Site w) (q : Numeric.Adapter.Constrained.Signature) (f : Numeric.Family d.development.world.frag),
      q.Specifies ns (i.lookup ns) ty ∧ d.development.world.familyAt k = some f ∧ q.lower.profile = f.profile := by
  obtain ⟨_, _, _, _, _, _, _, _, job, rfl, _, pending, found, eq⟩ := d.development.familySpec_origin spec
  obtain ⟨_, _, _, _, _, rule, _⟩ := installed d (d.development.installed job)
  simp only [owner, pending, ite_eq_right needs] at rule
  obtain ⟨w, i, q, formed, rfl⟩ := rule.2
  exact ⟨w, i, q, _, formed, found, eq⟩

public theorem numeric {ss} (d : Linked t ss) {s l ts b p}
    (job : Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ d.development.files.jobs)
    (family : p.families ≠ []) :
    ∃ x rhs, bindingRhs b = some (x, rhs) ∧ p.families = [x.val] ∧
      ((∃ before, Numeric.Adapter.Defines d.prepared.types before s x.val rhs d.development.world.frame) ∨
       ∃ w i, Numeric.Adapter.Constrained.Defines (w := w) d.prepared.types i s x.val rhs d.development.world.frame) := by
  obtain ⟨w, v, _, tail, _, rule, _⟩ := installed d (d.development.installed job)
  rcases rule family with h | h
  · generalize ew : w.frame = start at h
    cases h with
    | spec h => cases h
    | binding _ eq body => exact ⟨_, _, eq, rfl, .inl ⟨_, body.later tail⟩⟩
  · generalize ew : w.frame = start at h
    cases h with
    | binding _ _ _ eq body => exact ⟨_, _, eq, rfl, .inr ⟨_, _, body.later tail⟩⟩

public theorem qualifiedNumeric {ss} (d : Linked t ss) {s l ts b p x rhs ns ty}
    (job : Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ d.development.files.jobs)
    (family : p.families ≠ []) (shape : bindingRhs b = some (x, rhs))
    (spec : s.familySpecs.lookup x.val = some (ns, ty)) (needs : Classes.Source.predicates ty ≠ []) :
    ∃ w i, Numeric.Adapter.Constrained.Defines (w := w) d.prepared.types i s x.val rhs d.development.world.frame := by
  obtain ⟨_, _, _, tail, _, rule, _⟩ := installed d (d.development.installed job)
  obtain ⟨_, _, h⟩ := Numeric.Adapter.Constrained.binding_of_classes (rule family) shape spec needs
  exact ⟨_, _, h.later tail⟩

public theorem typeReplacement {ss} (d : Linked t ss) {s l dst path xs rhs pub}
    (job : Job.install s ⟨l, .directive (.typeRep dst path xs rhs)⟩ pub ∈ d.development.files.jobs)
    (source : (rhs.val matches .backend ..) = false) (checked : pub.metadata = []) :
    ∃ k, pub = Directives.Linker.annotateKey k ∧
      Directives.Linker.Carriers.Site t d.development.world.types s (.directive (.typeRep dst path xs rhs)) k := by
  obtain ⟨_, _, first, tail, _, rule, _⟩ := installed d (d.development.installed job)
  obtain ⟨k, pub, site⟩ := rule source checked
  exact ⟨k, pub, (first.comp tail).types_eq.symm ▸ site⟩

public theorem printer {ss} (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.foreignSites) :
    ∃ w : World, Nonempty (Extension w d.development.world) ∧
      d.prepared.Printer w.frame s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub := by
  obtain ⟨mem, foreign⟩ := List.mem_filter.mp job
  obtain ⟨w, _, first, tail, cs, rule, _⟩ := installed d (d.development.installed mem)
  cases kind
  case field =>
    obtain ⟨_, _, site⟩ := rule
    rw [site.frame_eq] at site
    refine ⟨w, ⟨first.comp tail⟩, ?_⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, site⟩)))))))
  all_goals cases cs with
  | none =>
    rcases rule with ⟨_, law⟩ | ⟨empty, _⟩
    · exact ⟨w, ⟨first.comp tail⟩, law⟩
    · simp [foreignSite, empty] at foreign
  | some _ => simp [foreignSite, rule.1] at foreign

open Directives.Linker in
public theorem fieldPolicy (a : Prepared t) {w v : Frame} {s : Scope} {d : Surface.Decl} {pub}
    (form : Field.IsDirective d.val) :
    ¬ a.rules.declaration w s d pub v ∧
    ∀ cs, a.rules.declarationStep w s d pub v cs → Field.Step a.groups t w s d.val pub v cs := by
  have extract (cs) (law : owner a w s d pub v cs) :
      ∃ xs, cs = some xs ∧ Field.Step a.groups t w s d.val pub v xs := by
    cases d; cases form <;> exact law
  constructor
  · intro h
    obtain ⟨_, bad, _⟩ := extract _ (direct a h)
    cases bad
  · intro cs h
    obtain ⟨_, eq, law⟩ := extract _ (step a h)
    exact Option.some.inj eq.symm ▸ law

open Directives.Linker in
public theorem fieldAscii {ss} (d : Linked t ss) {s l ts path name pub}
    (job : Job.install s ⟨l, .directive (.asciiRep ts .field path name)⟩ pub ∈ d.development.files.jobs) :
    ∃ k, s.visible.fieldAt (components path) = some k ∧ Directives.simpleAscii name ∧ pub = annotateKey k := by
  obtain ⟨_, _, _, _, _, ⟨_, _, site⟩, _⟩ := installed d (d.development.installed job)
  generalize ‹World›.frame = frame at site
  cases site with
  | ascii _ hk spelling => exact ⟨_, hk, spelling, rfl⟩

open Directives.Linker in
public theorem fieldRepresentation {ss} (d : Linked t ss) {s l dst path xs rep pub}
    (job : Job.install s ⟨l, .directive (.termRep dst .field path xs rep)⟩ pub ∈ d.development.files.jobs) :
    ∃ q : Field.Subject d.prepared.groups t s path xs rep, pub = annotateKey q.key ∧
      (Field.tokenOnly rep ∨ ∃ (e : Surface.Expr) (b : Body d.development.world.frag q.sig.scheme),
        rep = .replacement e ∧ Lowers d.development.world s.visible q.sig.params [] Fin.elim0
          (Field.template xs e).val q.sig.result b.erase) := by
  obtain ⟨w, v, first, tail, _, ⟨cs, hc, site⟩, checked⟩ := installed d (d.development.installed job)
  have good := checked cs hc
  rw [site.frame_eq] at site
  cases site with
  | external q _ ext => exact ⟨q, rfl, .inl ext⟩
  | typed q b _ _ =>
    let closed : Body w.frag q.sig.scheme := q.args.formals.close b
    refine ⟨q, rfl, .inr ⟨_, closed.map (first.comp tail).hom, rfl, ?_⟩⟩
    rw [Core.Term.erase_map]
    exact Lowers.map (first.comp tail) (q.args.formals.lowers b (good _ (.head _)))

private theorem sizedSite {dst kind path xs rep pub}
    (h : Numeric.Adapter.Declaration t a.types w s (.directive (.termRep dst kind path xs rep)) pub v) :
    ∃ e x, kind = .function ∧ rep = .replacement e ∧ pub = {families := [x]} := by
  cases h with
  | spec bad => cases bad
  | representation => exact ⟨_, _, rfl, rfl, rfl⟩

public theorem replacement_cases {ss} (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.development.files.jobs)
    (defined : rep ≠ .undefined)
    (certified : foreignSite (.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub) = false) :
    (pub.families = [] ∧ Directives.Linker.Realized t s (.directive (.termRep dst kind path xs rep)) pub d.development.world) ∨
      ∃ e x, kind = .function ∧ rep = .replacement e ∧ pub = {families := [x]} := by
  obtain ⟨w, _, first, tail, cs, rule, checked⟩ := installed d (d.development.installed job)
  cases kind <;> simp [foreignSite] at certified
  all_goals cases cs with
  | none =>
    rcases rule with h | ⟨_, h | h⟩
    · exact (h.1 certified).elim
    · exact (defined h.1).elim
    · exact .inr (sizedSite h.2)
  | some children =>
    have ordinary : pub.families = [] := by
      obtain ⟨_, _, _, _, _, eq, _⟩ := Directives.Linker.Installs.realized rule.2 (checked children rfl) first tail
      rw [eq]; cases ‹Option String› <;> rfl
    exact .inl ⟨ordinary, Directives.Linker.Installs.realized rule.2 (checked children rfl) first tail⟩

public theorem familyRepresentation (a : Prepared t) {w s l dst id xs e p v}
    (h : a.rules.declaration w s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩ p v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩ p v cs)
    (internal : p.metadata = []) (sized : p.families ≠ []) :
    Numeric.Adapter.Declaration t a.types w s (.directive (.termRep dst .function id xs (.replacement e))) p v := by
  obtain ⟨cs, rule⟩ := dispatch a h
  cases cs with
  | none =>
    rcases rule with printer | ⟨_, unavailable | family⟩
    · exact (printer.1 internal).elim
    · cases unavailable.1
    · exact family.2
  | some cs => cases rule.2 <;> exact (sized rfl).elim

public theorem definesPromise {ss} (d : Linked t ss) {s l dst id xs e x}
    (job : Job.install s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩
      {values := [x]} ∈ d.development.files.jobs) :
    Directives.Linker.DefinesPromise t dst s x id xs e d.development.world := by
  obtain ⟨_, _, first, tail, cs, rule, checked⟩ := installed d (d.development.installed job)
  cases cs with
  | none =>
    rcases rule with h | ⟨_, h | h⟩
    · exact (h.1 rfl).elim
    · cases h.1
    · exact (h.1 rfl).elim
  | some children => exact Directives.Linker.Installs.definesPromise rule.2 rfl (checked children rfl) first tail

section
open Core Directives.Linker
variable {a : Fallback.Bare} {o : Fallback.Override}

public theorem inlineBinding {ss l ts b} (d : Linked t ss)
    (job : Job.install s ⟨l, .value (.inline ts b)⟩ p ∈ d.development.files.jobs)
    (ordinary : OrdinaryInline s (.value (.inline ts b)) p)
    (nonbare : (Fallback.bare? (.value (.inline ts b))).isNone) :
    Realized t s (.value (.inline ts b)) p d.development.world := by
  obtain ⟨_, v, first, tail, cs, rule, checked⟩ := installed d (d.development.installed job)
  have law := rule ordinary
  cases cs with
  | none =>
    generalize hv : v.frame = frame at law
    cases law; cases nonbare
  | some children => exact Installs.realized law (checked children rfl) first tail

/-- An override of a deferred key must be fresh, with the still-pending
signature. No other symbol or source body can discharge the promise. -/
private theorem implements {w v z : World} {sig k m pub cs} (typed : Fallback.Typed s a sig k)
    (chosen : o.matches t a.name.val)
    (e : Extension w v) (f : Extension v z)
    (rule : Installs t w.frame (s.install (annotateKey (s.key a.name.val)) a.node) ⟨m, o.node⟩ pub v.frame cs)
    (checked : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c) : Fallback.Implements z s a o := by
  obtain ⟨_, x, rhs, eq, name⟩ := chosen
  refine ⟨sig, k, x, rhs, typed, eq, name, ?_⟩
  let u := s.install (annotateKey (s.key a.name.val)) a.node
  have primary : x.val ∉ u.aliases := name ▸ typed.primary
  have fresh : x.val ∉ u.defined := name ▸ typed.fresh
  have key {key y count body} (plan : Plans t u o.node (.template key y count body)) :
      y = some x.val ∧ body = rhs := by
    cases plan with
    | template site =>
      cases site with
      | binding h decl dest =>
        cases h; cases Option.some.inj (decl.symm.trans eq)
        cases dest <;> simp_all
  have pending : u.pending.lookup x.val = some sig := by
    simpa [u, name, Scope.install, Scope.advance, annotateKey] using typed.pending
  generalize hv : v.frame = frame at rule
  cases rule with
  | replace _ plan => cases (key plan).1
  | fresh b plan _ _ promised den =>
    obtain ⟨same, rfl⟩ := key plan
    cases Option.some.inj same
    change u.pending.lookup x.val = none ∨ u.pending.lookup x.val = _ at promised
    rw [pending] at promised
    cases Option.some.inj (promised.resolve_left (by simp))
    subst frame
    refine ⟨b.map (e.comp f).hom, ?_, name ▸ den.map e f⟩
    change Body w.frag _ at b
    rw [Term.erase_map]
    exact Lowers.map (e.comp f) (checked _ (.head _))

public theorem inlineDefault {ss l} (b : Linked t ss)
    (job : Job.install s ⟨l, a.node⟩ p ∈ b.development.files.jobs)
    (first : OrdinaryInline s a.node p)
    (second : ∀ m o q, Fallback.Site t b.source.inputs s l a m o →
      Job.install (s.install p a.node) ⟨m, o.node⟩ q ∈ b.development.files.jobs →
      OrdinaryInline (s.install p a.node) o.node q) :
    Realized t s a.node p b.development.world ∨ Fallback.Discharged b.development s l a p := by
  obtain ⟨w, v, e, f, cs, rule, checked⟩ := installed b (b.development.installed job)
  cases cs with
  | some xs => exact .inl (Installs.realized (rule first) (checked xs rfl) e f)
  | none =>
    have wait : Fallback.Defers t w.frame s a.node p v.frame := rule first
    generalize hv : v.frame = frame at wait
    cases a; cases wait with
    | missing pair typed =>
      obtain ⟨m, q, site, next⟩ := Fallback.next_job b.development job pair
      obtain ⟨_, _, h, h', children, override, good⟩ := installed b (b.development.installed next)
      have law := override (second m _ q site next)
      cases children with
      | none => cases law
      | some ys =>
        exact .inr ⟨rfl, m, _, q, site, next, Installs.realized law (good ys rfl) h h',
          implements typed site.selected h h' law (good ys rfl)⟩

end

public theorem datatypeDecl (a : Prepared t) {w s l ds pub v}
    (h : a.rules.declaration w s ⟨l, .types ds⟩ pub v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .types ds⟩ pub v cs)
    (localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares s.path x c)
    (localWord : s.path = ["Machine_word"] → ∀ x, ds = [x] → Library.Word.opaque? (wordProfile a.size) x = none) :
    Datatype.Adapter.Declaration a.groups w s ⟨l, .types ds⟩ pub v := by
  obtain ⟨_, law⟩ := dispatch a h
  exact law localType localWord

public theorem types {ss} (d : Linked t ss) {k ds}
    (src : InSources d.source.inputs k (.types ds))
    (localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares k x c)
    (localWord : k = ["Machine_word"] → ∀ x, ds = [x] → Library.Word.opaque? (wordProfile d.prepared.size) x = none) :
    Datatype.Adapter.Declared d.prepared.groups d.development.world k ds := by
  obtain ⟨scope, span, pub, key, valid, h⟩ := d.development.adapted src rfl rfl
  obtain ⟨before, v, _, tail, _, rule, _⟩ := installed d h
  obtain ⟨_, _, _, shape, a, eq, meaning⟩ := Datatype.Adapter.Declaration.after tail (rule (key.symm ▸ localType) (key.symm ▸ localWord))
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

public theorem prepare_profile {fs full rr profile p} (ok : prepare t fs full rr profile = .ok p) :
    p.collections? = profile.collections? ∧ p.description? = profile.description? ∧
    p.reals? = (rr <|> profile.reals?) ∧
    p.predicates? = (full <|> profile.predicates?).map (fun q => q p.types) := by
  unfold prepare at ok
  dsimp only at ok
  split at ok
  · cases ok
  · unfold Except.bind at ok
    split at ok <;> try cases ok
    dsimp only at ok
    split at ok
    · unfold Except.map at ok
      split at ok <;> cases ok
      exact ⟨rfl, rfl, rfl, rfl⟩
    · cases ok

public theorem filesResult {fs p b full rr profile} (ok : linkFiles t fs full rr profile = .ok ⟨p, b⟩) :
    prepare t fs full rr profile = .ok p ∧ b.separated := by
  unfold linkFiles at ok
  cases hp : prepare t fs full rr profile with
  | error => rw [hp] at ok; cases ok
  | ok q =>
    rw [hp] at ok
    cases hb : linkFilesWith q.rules q.types q.hooks fs with
    | error => simp [bind, Except.bind, hb] at ok
    | ok v =>
      simp only [bind, Except.bind, hb] at ok
      cases Except.ok.inj ok
      exact ⟨rfl, Elaboration.linkAfter_separated hb⟩

public theorem sourcesResult {ss full rr profile} {d : Linked t ss}
    (ok : Standard.linkSources t ss full rr profile = .ok d) :
    prepare t d.source.inputs full rr profile = .ok d.prepared ∧ d.development.separated := by
  unfold Standard.linkSources at ok
  split at ok
  · cases ok
  · rename_i fs _
    cases h : linkFiles t fs full rr profile with
    | error => rw [h] at ok; cases ok
    | ok batch =>
      cases batch
      rw [h] at ok
      cases Except.ok.inj ok
      exact filesResult h

public theorem startResult {ss} {p : Prepared t} {d : Linked t ss}
    (ok : p.start ss = .ok d) : d.prepared = p ∧ d.development.separated := by
  unfold Prepared.start at ok
  cases h : linkSourcesWith p.rules p.types p.hooks ss <;> rw [h] at ok
  · cases ok
  · cases Except.ok.inj ok
    exact ⟨rfl, linkSourcesWith_separated h⟩

public theorem after {ss more} {d : Linked t ss} {next : Linked t (ss ++ more)}
    (ok : Standard.linkAfter d more = .ok next) :
    next.prepared = d.prepared ∧ Development.Continues d.development next.development ∧
    next.development.separated := by
  unfold Standard.linkAfter at ok
  split at ok
  · cases ok
  · rename_i fs parsed
    cases h : Elaboration.linkAfter d.prepared.hooks d.development fs with
    | error err => rw [h] at ok; cases ok
    | ok suffix =>
      rw [h] at ok
      cases Except.ok.inj ok
      exact ⟨rfl, Development.linkAfter_continues h, Elaboration.linkAfter_separated h⟩

end Silmaril.Logic.Lem.Standard.Proofs
