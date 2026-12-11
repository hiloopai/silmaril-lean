module

import Silmaril.Logic.Lem.ToIsabelle.Shared.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.ToIsabelle.Shared.Thms
meta import Lean.Util.CollectAxioms

/-! # One presentation of a linked higher-order client -/

namespace Silmaril.Logic.Lem.ToIsabelle.Shared.Tests
open Core
open scoped Shallow

private def files := lem_files% [
  "a.lem" => "val keep : bool -> bool
let keep x = x",
  "b.lem" => "import A
let twice x = A.keep (A.keep x)
assert yes : twice true
assert no : twice false
val apply : (bool -> bool) -> bool
let apply f = twice (f true)
lemma another : apply A.keep"]

private def project := lem_standard% files .isabelle
private abbrev b := project.development

private theorem accepted : Standard.linkSources .isabelle _ = .ok project :=
  files.standard_ok _

private theorem checked : simple b := by lem_rfl
private theorem onlyDefs : definitionsOnly b := by lem_rfl
private theorem ordinary : Development.installs b.files.extension = false := by lem_rfl
private theorem g : Ground b := ground_of_simple checked

private def yes := Goal.ofNamed b (lem_goal% b ["B", "yes"])
private def no := Goal.ofNamed b (lem_goal% b ["B", "no"])
private def another := Goal.ofNamed b (lem_goal% b ["B", "another"])

private theorem all_jobs :
    (collect b).equations.map Prod.fst = [["A", "keep"], ["B", "twice"], ["B", "apply"]] ∧
      b.obligations = [yes.val, no.val, another.val] := by
  constructor <;> lem_rfl

private theorem uses : (occurrences g).length = 10 := by lem_rfl

private theorem repeated : (occurrences g)[2]? = (occurrences g)[3]? := by lem_rfl

open Standard.VerifiedTargets.Emitted (Equation)

private def ref {t reg w fs k a} (d : Elaboration.Build t reg w fs)
    (v : Shallow.Value d k ⟨0, a⟩) : Ref d.world.frag 0 := ⟨_, v.symbol, Fin.elim0⟩

private def fn : Ty 0 := .arr .bool .bool

private def named : List (Ref b.world.frag 0) :=
  [ref b (lem_export% b ["A", "keep"] ⟨0, fn⟩),
   ref b (lem_export% b ["B", "twice"] ⟨0, fn⟩),
   ref b (lem_export% b ["B", "apply"] ⟨0, .arr fn .bool⟩)]

private theorem listed : Equation.covers b.world.symbolEq named (occurrences g) := by lem_rfl
private theorem used : Equation.covers b.world.symbolEq (occurrences g) named := by lem_rfl

private def code (r : Ref b.world.frag 0) :=
  named.map fun s => (Directives.Linker.sameRef b.world.symbolEq r s).isSome

private theorem distinct : named.Nodup := List.Nodup.of_map code (by decide +kernel)

private theorem truth : yes.val.sentence.holds (Development.runtime b.world) ∧
    another.val.sentence.holds (Development.runtime b.world) := by
  constructor <;> intro δ ρ <;> lem_rfl

private theorem falsify {F} (M : Interpretation F) (p : Sentence F)
    (e : letI := M.types; ∀ δ ρ, p.body.eval M.terms δ ρ = false) : ¬p.holds M := by
  let _ := M.types
  let δ : TyEnv p.params := fun _ => ⟨Bool, false⟩
  let ρ : @Env _ _ M.types δ p.ctx := fun i => ((p.ctx i).denote δ).point
  exact fun h => Bool.false_ne_true ((e δ ρ).symm.trans (h δ ρ))

private theorem falsity : ¬no.val.sentence.holds (Development.runtime b.world) :=
  falsify (Development.runtime b.world) no.val.sentence (by intro δ ρ; lem_rfl)

private def poly := lem_standard% (lem_files% ["id.lem" => "let keep x = x assert yes : keep true"]) .isabelle

-- A single observed Boolean call cannot cover the saved polymorphic definition.
private theorem rejected : simple poly.development = false := by lem_rfl

noncomputable section
open Classical

private theorem perm {t reg w fs} {d : Elaboration.Build t reg w fs} (h : Ground d) {ns}
    (f : Equation.covers d.world.symbolEq ns (occurrences h))
    (r : Equation.covers d.world.symbolEq (occurrences h) ns) (uniq : ns.Nodup) :
    (binding h).refs.Perm ns :=
  (List.perm_ext_iff_of_nodup (List.nodup_dedup _) uniq).mpr fun _ =>
    List.mem_dedup.trans ⟨fun p => Equation.covers_subset f p, fun p => Equation.covers_subset r p⟩

private theorem slots : (binding g).refs.Perm named := perm g listed used distinct

private theorem count : (layout g).sig.consts.length = 3 := by
  rw [Lem.ToHOL.Layout.sig, List.length_map, ← (binding g).types, List.length_map, slots.length_eq]
  rfl

private abbrev R := (Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign
private abbrev conclude (q : Goal b) := judgment g (goalSite b q)

private theorem valid (q : Goal b) :
    R.Entails (presentation g).axioms (conclude q) ↔ q.val.sentence.holds (Development.runtime b.world) :=
  adapted_iff b checked onlyDefs ordinary q

private theorem positive : R.Entails (presentation g).axioms (conclude another) :=
  (valid another).mpr truth.2

private theorem witness : ∃ M ∈ R.modelsOf (presentation g).axioms,
    R.Sat M (conclude yes) ∧ R.Sat M (conclude another) ∧ ¬R.Sat M (conclude no) := by
  refine ⟨expand g (Development.runtime b.world), expand_admitted g _ _ (Development.adaptedModel b), ?_⟩
  have test (q : Goal b) := (expand_sat g (Development.runtime b.world) (goalSite b q)).trans
    (goal_iff b (Development.runtime b.world) q)
  exact ⟨(test yes).mpr truth.1, (test another).mpr truth.2, fun h => falsity ((test no).mp h)⟩

private theorem counterexample : ¬R.Entails ((presentation g).axioms ∪ {conclude yes}) (conclude no) := by
  obtain ⟨M, hm, hy, _, hn⟩ := witness
  exact fun h => hn (h M (fun p hp => hp.elim (hm p) (fun e => (Set.mem_singleton_iff.mp e).symm ▸ hy)))

end

-- If A is only an input, the name A.keep alone cannot impose the identity law.
namespace Suffix
open Standard.VerifiedTargets (includeImports restore restore_free)
open Development (linked InstallPolicy)

private def a := (Shallow.success (Elaboration.linkFiles .isabelle (files.val.take 1)) (by decide +kernel)).val
private def d := (Shallow.success (Elaboration.build .isabelle a.exports a.world 1 (files.val.drop 1))
  (by decide +kernel)).val

private theorem ok : simple d := by lem_rfl
private theorem freeImport : definitionsOnly d = false := by lem_rfl
private theorem ordinary : Development.installs d.files.extension = false := by lem_rfl

private def q := Goal.ofNamed d (lem_goal% d ["B", "another"])
private def policy : InstallPolicy := fun _ => ⟨Set.univ, ∅⟩
private def sig : Scheme := ⟨0, fn⟩
private def keep := lem_export% a ["A", "keep"] sig

-- Change just the imported identity to the constant false function.
private def change {F} (eq : Fragment.SymbolEq F) (k : F.Const sig) (M : Interpretation F) : Interpretation F :=
  letI := M.types
  ⟨M.types, fun s c δ =>
    if h : s = sig then
      if (eq sig (h ▸ c) k).isSome then (s.body.denote δ).point else M.terms s c δ
    else M.terms s c δ⟩

private def changed : (linked d policy ⟨Set.univ, ∅⟩).Model :=
  let v := change d.world.symbolEq (d.files.extension.hom _ keep.symbol) (Development.runtime d.world)
  let i := v.reduct (includeImports d.files.extension)
  ⟨restore d.files.extension i, (restore_free d.files.extension i).1⟩

private theorem fails : ¬q.val.sentence.holds changed.val :=
  falsify _ _ (by intro δ ρ; lem_rfl)

noncomputable section
open Classical

private theorem missing :
    let g := ground_of_simple ok
    ¬((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).Entails
      (presentation g).axioms (judgment g (goalSite d q)) := by
  intro g h
  exact fails (((Readback.unrestricted ok).valid_iff policy ordinary q).mpr h changed (fun _ he => he.elim))

end
end Suffix

run_cmd do
  for n in [``accepted, ``all_jobs, ``uses, ``repeated, ``slots, ``count, ``rejected, ``positive, ``witness, ``counterexample,
    ``Suffix.freeImport, ``Suffix.missing, ``decode_hit, ``decode_miss, ``representation, ``equations_eq, ``goals_eq,
    ``sat_iff, ``expand_admitted,
    ``Readback.unrestricted, ``Readback.ofDefinitions, ``Readback.native_expansive, ``Readback.admitted_iff,
    ``Readback.consistent, ``Readback.outcomes_iff, ``Readback.hol_entails_iff, ``Readback.entails_iff, ``adapted_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

end Silmaril.Logic.Lem.ToIsabelle.Shared.Tests
