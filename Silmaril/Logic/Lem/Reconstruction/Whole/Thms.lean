module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Files
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Syntax
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Typing

/-! # Exact source and positional coverage of an entire Lem development -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration
variable {P : Profile} {t : Surface.Target} {s u : Scope} {ds : List Surface.Decl} {js : List Job}
  {w v : World} {reg out : Registry} {f : Surface.File} {fs : List Surface.File}

/-- Initial file and child scopes have the original block at the cursor.
This condition forces even the outer span of an installed declaration. -/
theorem block_iff (cursor : s.remaining = ds) :
    Layout t s ds u js ↔ Nonempty (Block t s ds u js) :=
  ⟨fun h => Proofs.block h cursor, fun ⟨b⟩ => Proofs.layout b⟩

theorem Block.erase_eq (b : Block t s ds u js) : b.erase = ds := Proofs.erase b

theorem Block.jobs_eq (b : Block t s ds u js) : b.schedule.map Prod.snd = js := Proofs.jobs b

/-- Exact lists preserve order and multiplicity, including equal source terms. -/
theorem Block.operands_eq (b : Block t s ds u js) :
    b.schedule.flatMap (fun r => operands r.1.val) = selectedOperands t ds :=
  Proofs.sites b

theorem Block.routed (b : Block t s ds u js) {d j} (h : (d, j) ∈ b.schedule) :
    ∃ sc, Route t sc d [j] :=
  Proofs.routed b h

theorem Plan.typed_iff {s d} (q : Plan d) : q.Typed w s ↔ Nonempty (q.Trees w s) :=
  Proofs.plan q

theorem covered_iff {C : Contract} {s d p} (f : Extension w v) :
    Covered C f s d p ↔ Nonempty (Installation C f s d p) :=
  Proofs.covered f

theorem Row.typed_iff {j} (x : Row j) : x.Typed P ↔ Nonempty (x.Tree P) :=
  Proofs.typed_row x

theorem allTyped_iff (a : Script w js v) : AllTyped P a ↔ Nonempty (Trees P a) :=
  Proofs.all_typed a

theorem fileTyped_iff (a : File w v) : FileTyped P t reg f a ↔ Nonempty (FileTree P t reg f a) :=
  Proofs.file a

theorem chainTyped_iff (a : Chain reg w fs out v) : ChainTyped P t a ↔ Nonempty (ChainTree P t a) :=
  Proofs.chain a

theorem batchTyped_iff (b : Batch reg w) : BatchTyped P t fs b ↔ Nonempty (BatchTree P t fs b) :=
  Proofs.batch b

theorem FileTree.erase_eq {a : File w v} (x : FileTree P t reg f a) : x.erase = f :=
  Proofs.erase_file x

theorem ChainTree.erase_eq (a : Chain reg w fs out v) (x : ChainTree P t a) : ChainTree.erase a x = fs :=
  Proofs.erase_chain a x

theorem ChainTree.jobs_eq (a : Chain reg w fs out v) (x : ChainTree P t a) :
    (ChainTree.schedule a x).map Prod.snd = a.jobs :=
  Proofs.jobs_chain a x

theorem ChainTree.operands_eq (a : Chain reg w fs out v) (x : ChainTree P t a) :
    (ChainTree.schedule a x).flatMap (fun r => operands r.1.val) =
      fs.flatMap (fun f => selectedOperands t f.decls) :=
  Proofs.sites_chain a x

theorem chainTyped_append {mid u xs ys} (a : Chain reg w xs mid u) (b : Chain mid u ys out v) :
    ChainTyped P t (a.append b) ↔ ChainTyped P t a ∧ ChainTyped P t b :=
  Proofs.append a b

theorem BatchTree.input_permutation {b : Batch reg w} (x : BatchTree P t fs b) :
    fs.Perm (ChainTree.erase b.chain x.files) := by
  rw [ChainTree.erase_eq]; exact x.perm

end Silmaril.Logic.Lem.Reconstruction.Whole
