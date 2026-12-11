module

public import Silmaril.Logic.Lem.Library.Lists.Index.Continuation
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Compiler
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Installation
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Silmaril.Logic.Lem.Shallow.Standard

/-! Relate the two separate file checks to Standard continuation of the parsed imports. -/

namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Recursion.Spine
open scoped Shallow
noncomputable section
set_option maxRecDepth 60000
attribute [local irreducible] project Index.origin
variable (isa : Bool)

private theorem chain {t reg u v f} (h : Hooks u.rules u.types) (a : TypedFile t reg u f v)
    (ok : elaborateFileWith t reg u h f a.ready = .ok ⟨v, a⟩) (g : Surface.File) :
    (buildWith t reg u h 2 [f, g]).toOption.map (fun d => (d.world, d.exports)) =
      (buildWith t a.register v (h.forward a.code.extension) 1 [g]).toOption.map (fun d => (d.world, d.exports)) := by
  have pick₁ : pick reg [f, g] = some ⟨f, [g], a.ready, .refl _⟩ := by
    simp [pick, Scheduling.pull, a.ready]
  unfold buildWith
  rw [buildChain, pick₁]
  simp only [ok, Bind.bind, Except.bind]
  cases buildChain t a.register v (h.forward a.code.extension) 1 [g] with
  | error _ => rfl
  | ok x =>
    dsimp only [pure, Except.pure]
    simp only [Build.separated]
    by_cases hs : (x.exports.unavailable.all fun y => x.world.vacant y.1) = true <;>
      simp only [hs, ↓reduceIte] <;> rfl

private theorem unmap {α : Type _} {β : α → Type _} {r : Check (Sigma β)} {x : α}
    (h : r.toOption.map Sigma.fst = some x) : ∃ v, r = .ok ⟨x, v⟩ := by
  cases r with
  | error _ => cases h
  | ok c =>
    obtain ⟨y, v⟩ := c
    have : y = x := Option.some.inj h
    cases this
    exact ⟨v, rfl⟩

abbrev reg := (project isa).development.exports
abbrev w := world isa
abbrev t := Extra.Literal.target isa
abbrev js := (layout isa).2
abbrev fin := (layout isa).1

theorem ready : Ready (reg isa) file := by apply of_decide_eq_true; cases isa <;> lem_rfl

def fstFile := elaborateFileWith (t isa) (reg isa) (w isa) (hooks isa) file (ready isa)

-- Isolate the first file's code. The empty name table makes the last check trivial.
def unpackCode (c : Σ v, Code (w isa) (js isa) v) : Σ v, TypedFile (t isa) (reg isa) (w isa) file v :=
  let laid := (Shallow.success (layoutWith (hooks isa).plan (t isa) (Elaboration.origin file) fuel
    (fileScope (reg isa) (w isa) file "List") file.decls) (by cases isa <;> lem_rfl)).val
  ⟨c.1, "List", by lem_rfl, by cases isa <;> lem_rfl, ready isa, fin isa, js isa, laid.property, c.2,
    fun ne => (ne (by cases isa <;> lem_rfl)).elim⟩

theorem fst_eq : fstFile isa = (buildCode isa).bind (fun c => .ok (unpackCode isa c)) := by cases isa <;> lem_rfl

private theorem lowered : ∃ q, lower isa = .ok ⟨Index.origin isa, q⟩ := by
  obtain ⟨q, eq⟩ := Option.isSome_iff_exists.mp (compiles isa)
  have h : elaborateWith (world isa) (s isa) (go isa) (binding isa) = .ok (Index.origin isa) :=
    by unfold Index.origin; exact (Shallow.success _ _).property
  refine ⟨q, ?_⟩
  unfold lower lowerWith
  rw [h]
  simp only [Bind.bind, Except.bind]
  erw [eq]
  rfl

private def allFiles := buildWith (t isa) (reg isa) (w isa) (hooks isa) 2 [file, nextFile]

private theorem built : ∃ q, (allFiles isa).toOption.map (fun d => (d.world, d.exports)) =
    some (finalWorld isa (body isa q), (linked isa (body isa q)).val.exports) := by
  obtain ⟨q, eq⟩ := lowered isa
  let b := body isa (normalize isa q)
  obtain ⟨code, ok⟩ := unmap (code_ok isa q eq)
  let c := (unpackCode isa ⟨start isa b, code⟩).2
  have done : fstFile isa = .ok ⟨start isa b, c⟩ := by rw [fst_eq, ok]; rfl
  refine ⟨normalize isa q, ?_⟩
  unfold allFiles
  rw [chain _ c done nextFile]
  change (checkFile isa b).toOption.map (fun d => (d.world, d.exports)) = _
  rw (occs := .pos [1]) [(linked isa b).property]
  rfl

private def resume := Elaboration.linkAfter (project isa).prepared.hooks (project isa).development files.val

private theorem after_eq : (resume isa).toOption.map (fun d => (d.world, d.exports)) =
    (allFiles isa).toOption.map (fun d => (d.world, d.exports)) := by
  have h : resume isa = (allFiles isa).bind (fun d => .ok ((project isa).development.append d)) :=
    by cases isa <;> lem_rfl
  rw [h]
  cases allFiles isa <;> rfl

public theorem linked_ok : ∃ (q : Compiled (arms isa))
    (ok : (Elaboration.linkAfter (project isa).prepared.hooks (project isa).development files.val).toOption.isSome),
    let d := files.resume (project isa) ok
    Standard.linkAfter (project isa) _ = .ok d ∧
      d.development.world = finalWorld isa (body isa q) ∧
      d.development.exports = (linked isa (body isa q)).val.exports := by
  obtain ⟨q, h⟩ := built isa
  rw [← after_eq] at h
  have ok : (resume isa).toOption.isSome := by
    cases e : resume isa with
    | ok _ => rfl
    | error _ => rw [e] at h; cases h
  refine ⟨q, ok, files.resume_ok _ ok, ?_⟩
  have eq := (Shallow.success (resume isa) ok).property
  rw [eq] at h
  exact Prod.mk.inj (Option.some.inj h)

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
