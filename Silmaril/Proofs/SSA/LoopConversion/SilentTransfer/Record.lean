module

public import Silmaril.SSA.LoopConversion.Store.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Fs.Thms

/-! Before an owned write, read the old value and prepend an inverse write.
The accumulator is one of Neel Krishnaswami's finitely supported trees. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X]

abbrev Undo (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] := FsTree A (model A).sig X

def writeLoc : (model A).sig.Act → Option A
  | ⟨.inl Std.SEOpD16.write, v⟩ => some v.1
  | _ => none

theorem writeLoc_smul (π : FinPerm A) (a : (model A).sig.Act) :
    writeLoc (π • a) = (writeLoc a).map π := by
  obtain ⟨f|g, v⟩ := a
  · cases f <;> rfl
  · rfl

def prepend (l : A) (v : Val A) (r : Undo A X) : Undo A X :=
  Tree.fs A (Tree.node (writeA l v) fun _ => r.1)

theorem smul_prepend (π : FinPerm A) (l : A) (v : Val A) (r : Undo A X) :
    π • prepend l v r = prepend (π l) (π • v) (π • r) := by
  unfold prepend
  rw [Tree.smul_fs, Tree.smul_node]
  rfl

theorem prepend_val (l : A) (v : Val A) (r : Undo A X) :
    (prepend l v r).1 = Tree.node (writeA l v) fun _ => r.1 := by
  apply Tree.fs_val (s := {l} ∪ supp v ∪ supp r)
  intro π hp
  rw [Tree.smul_node, ← FsTree.smul_val, supp_supports r π (fun a h => hp a (by simp [h]))]
  change Tree.node (writeA (π l) (π • v)) _ = _
  rw [hp l (by simp), supp_supports v π (fun a h => hp a (by simp [h]))]
  rfl

def before {V : Type} (o : Option A) (r : Undo A X) (k : Undo A X → (model A).T V) : (model A).T V :=
  match o with
  | none => k r
  | some l => Tree.node (readA l) (fun v => k (prepend l v r))

private theorem smul_before {V : Type} [MulAction (FinPerm A) V]
    (π : FinPerm A) (o : Option A) (r : Undo A X) (k k' : Undo A X → (model A).T V)
    (h : ∀ z, π • k z = k' (π • z)) :
    π • before o r k = before (o.map π) (π • r) k' := by
  cases o with
  | none => exact h r
  | some l =>
    simp only [before, Option.map_some, Tree.smul_node]
    congr 1
    funext v
    change Val A at v
    change π • k (prepend l (π⁻¹ • v) r) = _
    rw [h, smul_prepend, smul_inv_smul]

abbrev Work (A X Y : Type) [DecidableEq A] [Infinite A] [Nominal A X] := (model A).T Y × Undo A X

def tick (z : Work A X Y) : (model A).T ((Y × Undo A X) ⊕ Work A X Y) :=
  z.1.elim (fun y => Tree.ret (.inl (y, z.2)))
    (fun a κ => before (writeLoc a) z.2 (fun r => Tree.node a fun b => Tree.ret (.inr (κ b, r)))) ⊥

def record (c : (model A).T Y) (r : Undo A X) : (model A).T (Y × Undo A X) :=
  Tree.dagger tick (c, r)

theorem record_ret (y : Y) (r : Undo A X) : record (Tree.ret y) r = Tree.ret (y, r) := by
  rw [record, Tree.dagger_fix]
  simp only [tick, Tree.elim_ret, Tree.ret_bind, Sum.elim_inl]

theorem record_bot (r : Undo A X) : record (⊥ : (model A).T Y) r = ⊥ := by
  rw [record, Tree.dagger_fix]
  simp only [tick, Tree.elim_bot, Tree.bot_bind]

theorem record_node (a : (model A).sig.Act) (κ : (model A).sig.R a → (model A).T Y) (r : Undo A X) :
    record (Tree.node a κ) r = before (writeLoc a) r (fun s => Tree.node a fun b => record (κ b) s) := by
  unfold record
  rw [Tree.dagger_fix]
  simp only [tick, Tree.elim_node]
  cases writeLoc a <;> simp only [before, Tree.bind_node, Tree.ret_bind, Sum.elim_inr]

theorem smul_record [Nominal A Y] (π : FinPerm A) (c : (model A).T Y) (r : Undo A X) :
    π • record c r = record (π • c) (π • r) := by
  apply Tree.smul_dagger
  rintro ⟨t, u⟩
  change π • tick (t, u) = tick (π • t, π • u)
  rcases Tree.cases t with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · simp only [tick, Tree.elim_bot, Tree.smul_bot]
  · simp only [tick, Tree.elim_ret, Tree.smul_ret]; rfl
  · simp only [tick, Tree.smul_node, Tree.elim_node]
    erw [writeLoc_smul π a]
    apply smul_before
    intro s
    simp only [Tree.smul_node, Tree.smul_ret]
    rfl

end
end SSA.LoopConversion.SilentTransfer.Proofs
