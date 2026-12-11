module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Files
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Syntax

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
open Elaboration
variable {P : Profile} {w v : World} {t : Surface.Target} {f : Surface.File} {reg out : Registry}
  {fs : List Surface.File} {js : List Job}

theorem ctx {c : Context} {ns e} : c.Typed w ns e ↔ Nonempty (c.Tree w ns e) :=
  ⟨fun h => h.intrinsic (fun _ _ ok => ok), fun ⟨x⟩ => x.typing⟩

theorem plan {s d} (q : Plan d) : q.Typed w s ↔ Nonempty (q.Trees w s) :=
  ⟨fun h => ⟨fun i ν => Classical.choice (ctx.mp (h i ν))⟩, fun ⟨x⟩ i ν => (x i ν).typing⟩

theorem covered {C : Contract} {s d p} (f : Extension w v) :
    Covered C f s d p ↔ Nonempty (Installation C f s d p) := by
  constructor
  · rintro ⟨q, auth, h⟩
    obtain ⟨trees⟩ := (plan q).mp h
    exact ⟨⟨q, auth, trees⟩⟩
  · rintro ⟨x⟩
    exact ⟨x.plan, x.authorized, (plan _).mpr ⟨x.trees⟩⟩

theorem typed_row {j} (x : Row j) : x.Typed P ↔ Nonempty (x.Tree P) := by
  cases x with
  | install f => exact covered f
  | claim | definition =>
    constructor
    · intro h
      obtain ⟨x⟩ := ctx.mp h
      exact ⟨⟨x⟩⟩
    · rintro ⟨⟨x⟩⟩
      exact x.typing

theorem all_typed (a : Script w js v) : AllTyped P a ↔ Nonempty (Trees P a) :=
  ⟨fun h => ⟨fun i => Classical.choice ((typed_row _).mp (h i))⟩,
    fun ⟨x⟩ i => (typed_row _).mpr ⟨x i⟩⟩

theorem file (a : File w v) : FileTyped P t reg f a ↔ Nonempty (FileTree P t reg f a) := by
  constructor
  · rintro ⟨checked, h⟩
    obtain ⟨b⟩ := block checked.layout rfl
    obtain ⟨trees⟩ := (all_typed _).mp h
    exact ⟨⟨checked, b, trees⟩⟩
  · rintro ⟨x⟩
    exact ⟨x.checked, (all_typed _).mpr ⟨x.trees⟩⟩

theorem chain (a : Chain reg w fs out v) : ChainTyped P t a ↔ Nonempty (ChainTree P t a) := by
  induction a with
  | nil => exact ⟨fun _ => ⟨.unit⟩, fun _ => trivial⟩
  | cons a _ ih =>
    rw [ChainTyped, ChainTree, ih, file a]
    exact ⟨fun ⟨⟨x⟩, ⟨y⟩⟩ => ⟨x, y⟩, fun ⟨x⟩ => ⟨⟨x.1⟩, ⟨x.2⟩⟩⟩

theorem batch (b : Batch reg w) : BatchTyped P t fs b ↔ Nonempty (BatchTree P t fs b) := by
  rw [BatchTyped, chain]
  exact ⟨fun ⟨perm, ⟨files⟩⟩ => ⟨perm, files⟩, fun ⟨x⟩ => ⟨x.perm, ⟨x.files⟩⟩⟩

theorem erase_file {a : File w v} (x : FileTree P t reg f a) : x.erase = f := by
  unfold FileTree.erase
  rw [erase x.block]

theorem erase_chain (a : Chain reg w fs out v) (x : ChainTree P t a) : ChainTree.erase a x = fs := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [ChainTree.erase, erase_file, ih]

theorem jobs_chain (a : Chain reg w fs out v) (x : ChainTree P t a) :
    (ChainTree.schedule a x).map Prod.snd = a.jobs := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [ChainTree.schedule, Chain.jobs, List.map_append, jobs, ih]

theorem sites_chain (a : Chain reg w fs out v) (x : ChainTree P t a) :
    (ChainTree.schedule a x).flatMap (fun r => operands r.1.val) =
      fs.flatMap (fun f => selectedOperands t f.decls) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [ChainTree.schedule, List.flatMap_append, List.flatMap_cons, sites, ih]

theorem append {mid u xs ys} (a : Chain reg w xs mid u) (b : Chain mid u ys out v) :
    ChainTyped P t (a.append b) ↔ ChainTyped P t a ∧ ChainTyped P t b := by
  induction a with
  | nil => simp [ChainTyped, Chain.append]
  | cons _ _ ih => simp only [Chain.append, ChainTyped, ih, and_assoc]

private theorem installed_row {s d p} (r : Row (.install s d p)) (h : r.Typed P) :
    ∃ (u z : World) (e : Extension u z), Covered P.install e s d p := by
  cases r with | install e => exact ⟨_, _, e, h⟩

theorem require_install {s d p} (a : Chain reg w fs out v) (h : ChainTyped P t a)
    (job : Job.install s d p ∈ a.jobs) :
    ∃ (u z : World) (e : Extension u z), Covered P.install e s d p := by
  induction a with
  | nil => cases job
  | cons a tail ih =>
    rcases List.mem_append.mp job with left | right
    · obtain ⟨i, he⟩ := List.get_of_mem left
      have hr : ∃ r : Row (a.jobs.get i), r.Typed P := ⟨_, h.1.2 i⟩
      rw [he] at hr
      exact hr.elim installed_row
    · exact ih h.2 right

end Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
