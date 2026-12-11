module

import Silmaril.Logic.HOL4.FromLem.Shared.Source
import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
import Silmaril.Logic.Lem.Shallow.Focused
import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.HOL4.FromLem.Shared.Source
meta import Lean.Util.CollectAxioms

/-! # Two constructors with the same field type, one polymorphic history -/

namespace Silmaril.Logic.HOL4.FromLem.Shared.Tests
open Lem
open Lem.ToHOL.Shared (Goal collect entries goalSite)
open scoped Shallow
set_option maxRecDepth 30000

private def files := lem_files% [
  "switch.lem" => "type state 'a = Cold of 'a | Warm of 'a
val hot : forall 'a. state 'a -> bool
let hot t = match t with | Warm _ -> true | _ -> false end
val read : forall 'a. state 'a -> 'a
let read t = match t with | Warm x -> x | Cold y -> y end",
  "probe.lem" => "open import Switch
lemma always : forall x. hot (Warm x)
lemma never : forall x. hot (Cold x)
assert first : read (Warm true)
assert second : read (Cold true)"]

private def texts {ss} (_ : Shallow.Parsed ss) := ss
public def sources : List (String × String) := texts files

private def project := lem_standard% files .hol
private abbrev b := project.development

private theorem linked : Lem.Standard.linkSources .hol _ = .ok project :=
  files.standard_ok _

private def always := Goal.ofNamed b (lem_goal% b ["Probe", "always"])
private def never := Goal.ofNamed b (lem_goal% b ["Probe", "never"])
private def first := Goal.ofNamed b (lem_goal% b ["Probe", "first"])
private def second := Goal.ofNamed b (lem_goal% b ["Probe", "second"])

private theorem labels :
    (collect b).equations.map Prod.fst = [["Switch", "hot"], ["Switch", "read"]] ∧
    b.obligations = [always.val, never.val, first.val, second.val] :=
  ⟨by lem_rfl, by lem_rfl⟩

private theorem poly : always.val.sentence.params = 1 ∧ Development.installs b.files.extension = true :=
  ⟨by lem_rfl, by lem_rfl⟩

open Lem.ToIsabelle.Variant.Indexed.Uniform (Unary layer)
private def g := (project.prepared.groups.families[0]'(by decide +kernel)).schema
attribute [local irreducible] project g
private theorem exports : Lem.Standard.Variant.Exported b.world g :=
  Lem.Standard.Variant.exported project g (by lem_rfl) (by decide +kernel) (by decide +kernel)

attribute [local irreducible] always never first second

private abbrev i : g.header.Index := ⟨0, by decide +kernel⟩
private abbrev cold : g.group.Tag i := ⟨0, by decide +kernel⟩
private abbrev warm : g.group.Tag i := ⟨1, by decide +kernel⟩

private def C (a : HOL.Pointed) : Unary (.regular exports.layout) i (Datatype.Adapter.anchor, fun _ => a) a.carrier :=
  ⟨cold, by lem_rfl, by lem_rfl⟩
private def W (a : HOL.Pointed) : Unary (.regular exports.layout) i (Datatype.Adapter.anchor, fun _ => a) a.carrier :=
  ⟨warm, by lem_rfl, by lem_rfl⟩

private noncomputable def state (a : HOL.Pointed) := layer (C a) (W a)
  (by change cold ≠ warm; decide +kernel) (by change ∀ c, c = cold ∨ c = warm; decide +kernel)
private noncomputable def rev (a : HOL.Pointed) := layer (W a) (C a)
  (by change warm ≠ cold; decide +kernel) (by change ∀ c, c = warm ∨ c = cold; decide +kernel)

private abbrev bit : HOL.Pointed := ⟨Bool, false⟩

private theorem curry (q : Goal b) : q.val.sentence.holds (Development.runtime b.world) =
    Shallow.curriedOrigin q.val :=
  (Shallow.holds_origin _).trans (Shallow.curriedOrigin_eq _).symm

private def guard (hit : Bool) := if hit then true else false
private noncomputable def hot (a : HOL.Pointed) (v : a.carrier ⊕ a.carrier) :=
  guard (guard ((state a).hit ((state a).pack v)))

private theorem positive : always.val.sentence.holds (Development.runtime b.world) := by
  rw [curry]
  lem_show ∀ (δ : Core.TyEnv 1) (x : (δ 0).carrier), hot (δ 0) (.inr x) = true
  simp [hot, guard]

private theorem negative : ¬never.val.sentence.holds (Development.runtime b.world) := by
  rw [curry]
  lem_show ¬∀ (δ : Core.TyEnv 1) (x : (δ 0).carrier), hot (δ 0) (.inl x) = true
  intro h
  simpa [hot, guard] using (h (fun _ => bit) false)

private noncomputable def read (v : bit.carrier ⊕ bit.carrier) :=
  let x := (state bit).pack v
  if guard ((state bit).hit x) then (state bit).get x
  else if guard ((rev bit).hit x) then (rev bit).get x else (state bit).get x

private theorem first_ok : first.val.sentence.holds (Development.runtime b.world) := by
  rw [curry]
  lem_show ∀ _ : Core.TyEnv 0, read (.inr true) = true
  simp [read, guard]

private theorem second_ok : second.val.sentence.holds (Development.runtime b.world) := by
  rw [curry]
  lem_show ∀ _ : Core.TyEnv 0, read (.inl true) = true
  have eq : (state bit).pack (.inl true) = (rev bit).pack (.inr true) := rfl
  simp [read, guard]; simp [eq]

-- The two projections have the same scheme but distinct identities.
private theorem checked : recognized b := by lem_rfl
noncomputable local instance ids : DecidableEq (Seen b) := equality (b := b) checked

private def fromLen {t reg w fs} (d : Elaboration.Build t reg w fs) (eq : 23 = (used d).length)
    (j : Fin 23) : Seen d := ⟨(used d).get (Fin.cast eq j), List.get_mem _ _⟩

private theorem len : (used b).length = 23 := by lem_rfl
private noncomputable def seen : Fin 23 → Seen b := fromLen b len.symm

private theorem distinct : (seen 9).val.1 = (seen 13).val.1 ∧ seen 9 ≠ seen 13 :=
  ⟨by lem_rfl, by decide +kernel⟩
private theorem reuse : seen 0 = seen 15 ∧ seen 5 = seen 19 ∧ seen 16 = seen 20 :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

open Lem.Standard.VerifiedTargets (restore restore_free includeImports)
open Development (InstallPolicy)

private def testType {n} : Core.Ty n → Bool
  | .arr (.named k _ _) .bool => k.modulePath == ["Switch"] && k.name == "state"
  | _ => false

private def miss {F} (I : Core.Interpretation F) : Core.Interpretation F :=
  letI := I.types
  ⟨I.types, fun s c δ => if testType s.body then (s.body.denote δ).point else I.terms s c δ⟩

private def free : InstallPolicy := fun _ => ⟨Set.univ, ∅⟩

private def change {t reg w fs} (b : Elaboration.Build t reg w fs) : (Development.linked b free ⟨Set.univ, ∅⟩).Model :=
  let e := b.files.extension
  let I := miss ((Development.runtime b.world).reduct (includeImports e))
  ⟨restore e I, (restore_free e I).1⟩

private def changed := change b

private theorem falsify {F} (M : Core.Interpretation F) (p : Core.Sentence F)
    (h : letI := M.types; ∀ δ ρ, p.body.eval M.terms δ ρ = false) : ¬p.holds M := by
  let _ := M.types
  let δ : Core.TyEnv p.params := fun _ => bit
  let ρ : Core.Env δ p.ctx := fun i => ((p.ctx i).denote δ).point
  exact fun ok => Bool.false_ne_true ((h δ ρ).symm.trans (ok δ ρ))

private theorem counter : ¬always.val.sentence.holds changed.val :=
  falsify _ _ (by intro δ ρ; lem_rfl)

variable (V : Family.Vocabulary (capacity b))
private noncomputable abbrev sig := signature b V.lib
private noncomputable abbrev scope := allocate b V.lib
private def accepts (N : Model (sig V)) (q : Goal b) :=
  ∀ σ, (room (sig V)).Sat (.mk N) (sentence (scope V) (goalSite b q) σ)

-- One qualifying model distinguishes true and false polymorphic schemas.
private theorem joint :
    ∃ N, Fits (scope V) (Development.runtime b.world) N ∧ Represents (scope V) (Development.runtime b.world) N ∧
      accepts V N always ∧ accepts V N first ∧ accepts V N second ∧ ¬ accepts V N never := by
  have wit := generated (b := b) (Development.adaptedModel b) V
  let N := wit.choose
  have fit := wit.choose_spec.1
  have h := wit.choose_spec.2.2
  have test (q : Goal b) := (h (goalSite b q)).trans (ToHOL.Shared.goal_iff b _ q)
  exact ⟨N, fit, wit.choose_spec.2.1, (test _).mpr positive, (test _).mpr first_ok, (test _).mpr second_ok,
    fun e => negative ((test _).mp e)⟩

private def vocab := Family.generated (ToHOL.Shared.Schema.width (entries b))
private def valid (q : Goal b) :=
  let L := allocate b vocab.lib
  (jointRoom Development.pinned (Development.fixed _) L vocab.parameters).Entails ∅ (conclusion L vocab.parameters q)

private theorem verdict (q : Goal b) : valid q ↔ q.val.sentence.holds (Development.runtime b.world) :=
  adapted_iff b _ vocab.parameters vocab.separated (allocate_inj b vocab.lib) q

private theorem standard : valid always ∧ valid first ∧ valid second ∧ ¬ valid never :=
  ⟨(verdict _).mpr positive, (verdict _).mpr first_ok, (verdict _).mpr second_ok, mt (verdict _).mp negative⟩

-- Same carriers and native equations. Changing the primitive tests
-- invalidates 'always' and violates the designated input contract.
private theorem missing :
    ∃ N, Fits (scope V) changed.val N ∧ ¬ accepts V N always ∧
      ¬ Inputs (scope V) (Development.runtime b.world) N := by
  have wit := generated (b := b) changed V
  let N := wit.choose
  have fit := wit.choose_spec.1
  have h := wit.choose_spec.2.2
  have no := mt ((h (goalSite b always)).trans (ToHOL.Shared.goal_iff b _ always)).mp counter
  exact ⟨N, fit, no, fun hi => no (preserves_goal _ N (Development.adaptedModel b)
    ⟨fit.standard, hi, fit.equations⟩ always positive)⟩

private def phantom : Core.Scheme := ⟨1, .bool⟩

private theorem tagged (O : TypeOps) (B : Library O) : shape B phantom = .tagged := by
  unfold shape; split
  · rename_i h; exact (List.not_mem_nil (h ⟨0, by decide⟩)).elim
  · rfl

private theorem noCollapse (O : TypeOps) (B : Library O) :
    (shape B phantom).type.subst (fun _ => (Fam.bool : Ty O 0)) ≠
      (shape B phantom).type.subst (fun _ => (Fam.ind : Ty O 0)) := by
  rw [tagged]
  intro h; cases h

run_cmd do
  for n in [``linked, ``labels, ``poly, ``checked, ``distinct, ``reuse, ``joint, ``standard, ``missing, ``noCollapse,
      ``schema_occurrences, ``sentence_occurrences, ``emit_occurrences,
      ``allocate_inj, ``names_key, ``compile_prepare, ``forget_restrict, ``equation_labels, ``goal_labels, ``goals_eq, ``axioms_iff, ``Port.read_subst, ``sat_iff,
      ``aligned_iff, ``fits_restore_iff, ``agreement, ``preserves_goal, ``ground_iff, ``expand_at, ``Joint.hol_iff, ``expansive,
      ``nonempty_iff, ``entails_at, ``entails_iff, ``reflect, ``of_proves, ``simultaneous, ``generated,
      ``Represents.uses, ``eval_emit, ``input_iff, ``native_entails_iff, ``adapted_iff, ``original_goals, ``original_iff, ``original_instance,
      ``initial, ``installation, ``ofLink_hit_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

end Silmaril.Logic.HOL4.FromLem.Shared.Tests
