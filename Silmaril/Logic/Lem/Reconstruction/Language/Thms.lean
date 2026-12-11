module

public import Silmaril.Logic.Lem.Reconstruction.Language.Files
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Files

/-! # Reconstruction and exact erasure of model-independent Lem source syntax -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Elaboration
variable {t : Surface.Target} {a : Selection} {g u : Store} {s z : Scope} {j : Job} {js : List Job}
    {reg out : Registry} {f : Surface.File} {b : Outline} {fs : List Surface.File}

theorem jobTyped_iff : JobTyped t g j u ↔ Nonempty (Item t g j u) := Proofs.item

theorem checks_iff : Checks t g js u ↔ Nonempty (Language.Trace t g js u) := Proofs.trace

theorem declTyped_iff {d : Surface.Decl} :
    DeclTyped t s g d z u ↔ ∃ x : Declaration t s g z u, x.source = d :=
  Proofs.declaration

/-- Expose the first original declaration, including a module or a
declaration with no job, and continue from its actual boundary. -/
theorem uncons {d ds} (block : Whole.Block t s (d :: ds) z js) (h : Language.Trace t g js u) :
    ∃ m v ys, ∃ x : Declaration t s g m v, ∃ rest : Language.Trace t v ys u,
      x.source = d ∧ x.jobs ++ ys = js ∧ HEq (x.trace.append rest) h ∧ Nonempty (Whole.Block t m ds z ys) :=
  Proofs.uncons block h

theorem fileTyped_iff : FileTyped a reg g f b u ↔ Nonempty (FileTree a reg g f b u) := Proofs.file

theorem chainTyped_iff : ChainTyped a reg g fs out u ↔ Nonempty (ChainTree a reg g fs out u) := Proofs.chain

theorem linked_iff : Linked a reg g fs out u ↔ ∃ x : Language.Development a reg g out u, x.inputs = fs := by
  constructor
  · rintro ⟨ys, h, ts⟩; exact ⟨⟨fs, ys, h, (chainTyped_iff.mp ts).some⟩, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x.order, x.perm, chainTyped_iff.mpr ⟨x.files⟩⟩

theorem FileTree.erase_eq (x : FileTree a reg g f b u) : x.erase = f := by
  unfold erase; rw [x.block.erase_eq]

theorem ChainTree.erase_eq (x : ChainTree a reg g fs out u) : x.erase = fs := by
  induction x with
  | nil => rfl
  | cons y _ ih => simp only [erase, y.erase_eq, ih]

theorem Development.input_permutation (x : Language.Development a reg g out u) :
    x.inputs.Perm x.files.erase := by rw [x.files.erase_eq]; exact x.perm

theorem FileTree.operands_eq (x : FileTree a reg g f b u) :
    x.block.schedule.flatMap (fun r => Whole.operands r.1.val) = Whole.selectedOperands a.target f.decls :=
  x.block.operands_eq

/-- The exact scheduled declaration and the incoming and outgoing
stores of its typed rule belong to the same occurrence. -/
theorem FileTree.position (x : FileTree a reg g f b u) (i : Fin b.jobs.length) :
    ∃ d sc, x.block.schedule[i.val]? = some (d, b.jobs.get i) ∧ Whole.Route a.target sc d [b.jobs.get i] ∧
      JobTyped a.target (x.trace.get i).1 (b.jobs.get i) (x.trace.get i).2.1 := by
  obtain ⟨d, sc, atPos, via⟩ := x.block.position i
  exact ⟨d, sc, atPos, via, jobTyped_iff.mpr ⟨(x.trace.get i).2.2⟩⟩

end Silmaril.Logic.Lem.Reconstruction.Language
