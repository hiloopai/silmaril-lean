module

public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Shallow.Manual
public import Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Shallow.Checkpoint
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Reusing the imported list equations and a handwritten proof -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.FocusedExamples
open Core

lem_file left "left.lem" => "open import Basic_classes List
theorem empty: forall l. [] ++ l = l"

lem_file right "right.lem" => "open import Basic_classes List
theorem empty: forall l. l ++ [] = l"

noncomputable section
def linked := lem_after% Manual.imports (left.append right) Manual.hooks
def first := lem_goal% linked.development ["Left", "empty"]
def second := lem_goal% linked.development ["Right", "empty"]

theorem prepend_nil (δ : TyEnv 1) (ρ : Fin 1 → List (δ 0).carrier) :
    Manual.cmp ⟨List (δ 0).carrier, []⟩ (Manual.append δ [] (ρ 0)) (ρ 0) = true := by
  rw [Manual.cmp_iff, Manual.append_nil]

theorem left_empty : first.Holds := by lem_apply prepend_nil

private theorem prepend (δ : TyEnv 1) (xs : List (δ 0).carrier) :
    Manual.cmp ⟨List (δ 0).carrier, []⟩ (Manual.append δ [] xs) xs = true :=
  prepend_nil δ (fun _ => xs)

example : first.Holds := by lem_apply_curried prepend

/-- A single conversion for lookup and statement, including type instantiation.
The imported theorem is used at the other module's qualified key. -/
theorem same : proposition? linked.development ["Right", "empty"] = some Manual.goal.Holds := by
  lem_rfl

theorem right_empty : second.Holds := by lem_apply Manual.append_empty via same

/-- An independent proof using Lean's list operation. -/
def join (δ : TyEnv 1) (xs ys : List (δ 0).carrier) := xs ++ ys

theorem join_eq (δ : TyEnv 1) (xs ys : List (δ 0).carrier) :
    join δ xs ys = Manual.append δ xs ys := (Manual.append_eq δ xs ys).symm

theorem join_nil (δ : TyEnv 1) (ρ : Fin 1 → List (δ 0).carrier) :
    Manual.cmp ⟨List (δ 0).carrier, []⟩ (join δ (ρ 0) []) (ρ 0) = true := by
  rw [Manual.cmp_iff, join, List.append_nil]

theorem via_lists : second.Holds := by lem_apply join_nil using [join_eq]

private theorem join_empty (δ : TyEnv 1) (xs : List (δ 0).carrier) :
    Manual.cmp ⟨List (δ 0).carrier, []⟩ (join δ xs []) xs = true :=
  join_nil δ (fun _ => xs)

example : second.Holds := by lem_apply_curried join_empty using [join_eq]

-- Substituting an unqualified name or a refuted body cannot justify the transfer.
example : proposition? linked.development ["empty"] = none := by lem_rfl
example : proposition? linked.development ["Right", "empty"] ≠ some Manual.bad.Holds :=
  fun h => Manual.constant_false ((second.holds_eq h).mp right_empty)

end

open Elaboration

lem_file funcs "func.lem" => "val id : forall 'a. 'a -> 'a
let id x = x"
def lib := lem_link% funcs
def typ : Scheme := ⟨1, .arr (.param 0) (.param 0)⟩
def v := lem_export% lib.development ["Func", "id"] typ
def term : Body lib.development.world.frag typ := .lam (.var 0)
theorem selected : ((lib.development.world.inlineAt v.key).map SavedBody.expansion) =
    some ⟨typ, term⟩ := by lem_rfl

theorem identity (δ : TyEnv 1) : v.apply δ = id := by
  obtain ⟨a, _, eq⟩ := Option.map_eq_some_iff.mp selected
  exact v.apply_saved a term eq δ

def expected := lem_ast% "tiny.lem" "(* Unicode λ *) let x = true"
lem_scan tokens "tiny.lem" => "(* Unicode λ *) let x = true"
lem_file sample "tiny.lem" => "(* Unicode λ *) let x = true" using expected scanned_by tokens

example : Surface.parseFileNamed "tiny.lem" "(* Unicode λ *) let x = true" ≠
    .ok (lem_ast% "tiny.lem" "let x = true") := by
  rw [sample.parse]; intro e
  have bad := congrArg (fun f : Surface.File => (f.decls.head?.map (·.span.start.offset))) (Except.ok.inj e)
  exact absurd bad (by decide +kernel)

end Silmaril.Logic.Lem.Shallow.FocusedExamples
end

namespace Silmaril.Logic.Lem.Shallow.FocusedExamples.Batches
set_option maxRecDepth 8192
noncomputable section

-- The ordinary scheduler must process Lib first. Each definition and
-- each goal occupies a distinct batch.
def inputs := lem_files% ["main.lem" => "open import Lib
theorem yes : forall x. keep true (id x)
assert no : keep false ([] : list 'a)", "lib.lem" => "val id : forall 'a. 'a -> 'a
let id x = x
let keep b y = b"]
def prep := lem_prepare% .hol inputs.val
def begin := Checkpoint.start 1 prep.val inputs.val
lem_checkpoint cutOne from begin
lem_cache batch from cutOne
def linked := inputs.cached prep.val batch
example : Standard.linkSources .hol _ = .ok linked := inputs.cached_ok prep.val batch prep.property
def yes := lem_goal% linked.development ["Main", "yes"]
def no := lem_goal% linked.development ["Main", "no"]
private theorem holds (δ : Core.TyEnv 1) (_ : Fin 1 → (δ 0).carrier) : true = true := rfl
example : yes.Holds := by lem_apply holds
example : ¬no.Holds := by
  lem_show ¬ ∀ (δ : Core.TyEnv 1) (_ : @Core.Env 1 0 linked.development.world.types δ Fin.elim0), false = true
  exact fun h => Bool.noConfusion (h (fun _ => ⟨Bool, false⟩) (fun i => i.elim0))

-- Continue with the same carriers and policy, saving one entire file.
def extra := lem_files% ["more.lem" => "open import Lib
theorem again : forall x. keep true (id x)"]
def cursor := Checkpoint.continueFrom 0 linked extra.val
lem_cache suffix from cursor
def combined := extra.cachedAfter linked suffix
example : Standard.linkAfter linked _ = .ok combined := extra.cachedAfter_ok linked suffix
def again := lem_goal% combined.development ["More", "again"]
example : again.Holds := by lem_apply holds

def rejected := lem_files% ["test.lem" => "let id x = x
assert bad : id unknown"]
def pending := Checkpoint.start 1 prep.val rejected.val
lem_checkpoint prefixOK from pending
example : (Elaboration.linkFilesWith prep.val.rules prep.val.types prep.val.hooks rejected.val).isOk = false := by
  rw [prefixOK.same]; lem_rfl

end
end Silmaril.Logic.Lem.Shallow.FocusedExamples.Batches

namespace Silmaril.Logic.Lem.Shallow.FocusedExamples.Shared
set_option maxRecDepth 8192
noncomputable section

-- Use depends on the second file. Color is allocated before either root is linked.
def common := lem_files% ["use.lem" => "open import Lib
let yes = id true", "lib.lem" => "let id x = x"]
def colors := lem_files% ["color.lem" => "type color = Red | Blue
val observeColor : color -> bool
let observeColor c = true"]
def a := (lem_files% ["a.lem" => "open import Use Color
assert pass : observeColor Red"]).append colors
def b := colors.append (lem_files% ["b.lem" => "open import Use Color
assert fail : false"])
def profile := Standard.mathematical .hol
lem_plan plan for .hol from (common.append a).val with profile
attribute [local irreducible] plan Standard.Prepared.rules
def start := Checkpoint.start 0 plan common.val
lem_cache saved from start
def shared : Checkpoint.Cache plan common.val := saved
def imports := common.cached plan shared
def aCursor := Checkpoint.continueFrom 0 imports a.val
def aCache := shared.append (aCursor.finish (by lem_rfl))
def aLink := (common.append a).cached plan aCache
example : Standard.linkSources .hol _ (profile := profile) = .ok aLink :=
  (common.append a).cached_ok plan aCache plan.checked

def bCursor := Checkpoint.continueFrom 0 imports b.val
-- Compose existing Prepared.start and Standard.linkAfter certificates directly.
def tailB := bCursor.finish (by lem_rfl)
def bLink := b.cachedAfter imports tailB
theorem started : imports.prepared.start _ = .ok imports := Checkpoint.start_iff.mpr shared.property
theorem both : bLink.prepared.start _ = .ok bLink :=
  Checkpoint.extend_ok started (b.cachedAfter_ok imports tailB)
example : Standard.linkSources .hol _ (profile := profile) = .ok bLink :=
  Checkpoint.source_iff.mpr ⟨by lem_rfl, Checkpoint.start_iff.mp both⟩

def sorted := shared.reindex (.of_ordered shared.scheduled.ordered)
example : sorted.val.world = shared.val.world := rfl

example : aLink.development.order.map Surface.File.filename =
    ["lib.lem", "use.lem", "color.lem", "a.lem"] := by lem_rfl
example : (lem_claim% aLink.development ["A", "pass"]).Holds := by lem_rfl
example : ¬(lem_claim% bLink.development ["B", "fail"]).Holds := by
  lem_show ¬ (false = true)
  decide
example : (Elaboration.linkAfter plan.hooks shared.val common.val).isOk = false := by lem_rfl

example : Standard.prepare .hol common.val (profile := profile) ≠ .ok plan := by
  intro same
  have wrong := congrArg (fun r => r.toOption.map (fun p => p.groups.families.length)) same
  exact (by lem_show some 0 ≠ some 1; decide : _ ≠ _) wrong
end
end Silmaril.Logic.Lem.Shallow.FocusedExamples.Shared

namespace Silmaril.Logic.Lem.Shallow.FocusedExamples.Layout
open Elaboration Checkpoint
set_option maxRecDepth 8192
noncomputable section

lem_file lib "lib.lem" => "let keep x = x"
lem_file main "main.lem" => "open import Lib
val f : bool -> bool
let f x = keep x
module Inner = struct let pass = f true end
assert test : Inner.pass"
def inputs := lib.append main
lem_plan plan for .isabelle from inputs.val with (Standard.mathematical .isabelle)
attribute [local irreducible] plan Standard.Prepared.rules
def first : Cache plan lib.val := (start 0 plan lib.val).finish (by lem_rfl)
def w := World.start plan.rules plan.types
def registry := (Declarations.registry plan.hooks.plan plan.rules.target w [] lib.val).getD []
theorem order : Scheduling.Schedule [] lib.val lib.val :=
  .of_ordered (.cons (name := "Lib") (by lem_rfl) (by simp)
    (by rw [show dependencies lib.ast = [] by lem_rfl]; simp) .nil)
theorem registry_ok : registry = first.val.exports :=
  congrArg (fun r => r.getD []) (first.registry_eq order)

def s := fileScope registry w main.ast "Main"
def fuel := 4 * main.ast.source.utf8ByteSize + 1
-- The cut falls between a signature and its body. Keep the pending signature.
def pending := Declarations.take plan.hooks.plan plan.rules.target 2 fuel s main.ast.decls
lem_scope names from pending leaving (fuel - 2) and (main.ast.decls.drop 2)
example : Declarations.boundary? pending ≠ some (fuel, names.scope, main.ast.decls.drop 2) := by
  intro h; have bad := congrArg (fun r => r.map Prod.fst) h
  exact absurd bad (by decide +kernel)

def checked := Declarations.rescope (first.fileScope_eq registry_ok main.ast "Main") names
def rest := success (traceLayout plan.hooks.plan plan.rules.target (origin main.ast)
  (fuel - 2) names.scope (main.ast.decls.drop 2)) (by lem_rfl)
def full := Declarations.prepend checked rest
-- Send the whole checked layout to one request, then compile each job.
def c := continueFrom 1 (lib.cached plan first) main.val (layoutSize := main.ast.decls.length)
lem_checkpoint tail from c using (Declarations.lifted full)
lem_cache result from tail
def batch := first.append result
def linked := inputs.cached plan batch
example : Standard.linkSources .isabelle _ (profile := Standard.mathematical .isabelle) = .ok linked :=
  inputs.cached_ok plan batch plan.checked
example : (lem_claim% linked.development ["Main", "test"]).Holds := by lem_rfl

-- The module opened before the cut prevents a second definition after it.
def duplicate := lem_files% ["test.lem" => "module M = struct let a = true end
module M = struct let b = false end"]
def invalid := start 0 plan duplicate.val (layoutSize := 1)
lem_checkpoint nested from invalid
example : (linkFilesWith plan.rules plan.types plan.hooks duplicate.val).isOk = false := by
  rw [nested.same]; lem_rfl

end
end Silmaril.Logic.Lem.Shallow.FocusedExamples.Layout
