module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Written
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

/-! # Exact original file, four saved operands and two named families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe
open scoped Shallow
open Tick (policy start t D cls extra on header previous)

theorem shape : decl.val = .value (.recursive .all group.binding) := by lem_rfl
def installation := Ordered.install cls extra.rules on group program shape (by lem_rfl)

def schedule := planned.val.val.2.dropLast ++ [Elaboration.Job.install scope decl header.publication]
theorem issued : planned.val.val.2 = schedule := by lem_rfl

def code : Elaboration.Code start schedule installation.world :=
  Shallow.Checkpoint.joinCode (common ▸ prelude.val.2) (.install installation.checked (by lem_rfl) (.done _))

def typed : Elaboration.TypedFile t [] start file installation.world :=
  ⟨"Mutual", by lem_rfl, rfl, by decide +kernel, planned.val.val.1, schedule, issued ▸ planned.val.property,
   code, fun bad => (bad (by lem_rfl)).elim⟩

def development : Elaboration.DevelopmentWith policy D files.val :=
  ⟨_, .refl _, _, _, .cons typed (.nil _ _)⟩

theorem matched : ∃ x : Reconstruction.Whole.Installation (Written.contract t) installation.extension scope
    decl header.publication, Written.law t x :=
  Ordered.issued cls on group program extra.rules shape (by lem_rfl)

theorem targets : letI := previous.types
    ClosedTargets (group.sides program.vectors) development.world.runtime :=
  group.installed cls program on

theorem original : Solves group program.types
    (@Core.Model.reduct previous.types _ _ Core.Hom.right development.world.runtime) :=
  (source_iff group program _).mpr rfl

def left := (Shallow.family? development ["Mutual", "leftalias"] (header.spec 0).lower.profile).get (by lem_rfl)
def right := (Shallow.family? development ["Mutual", "tickright"] (header.spec 1).lower.profile).get (by lem_rfl)

theorem results (v : header.Index) (δ : Core.TyEnv 1) (b : Bool) (x : (δ 0).carrier) (xs : Fin (v.val 0) → Bool)
    (f : (δ 0).carrier → Bool) (g : (Fin (v.val 0) → Bool) → Bool) (p q : Bool) :
    left.apply v.val v.property δ (f, p) (g, q) b x xs = (if b then f x else g xs) ∧
    right.apply v.val v.property δ (g, q) (f, p) b x xs = (if b then g xs else f x) := by
  constructor <;> lem_rfl

/-- On this input the later wildcard would use the other export at
the same flag and give the opposite answer. -/
theorem priority (v : header.Index) (δ : Core.TyEnv 1) (x : (δ 0).carrier) (xs : Fin (v.val 0) → Bool) :
    left.apply v.val v.property δ (fun _ => true, false) (fun _ => false, false) true x xs ≠
      right.apply v.val v.property δ (fun _ => false, false) (fun _ => true, false) true x xs := by
  obtain ⟨l, r⟩ := results v δ true x xs (fun _ => true) (fun _ => false) false false
  exact fun e => Bool.noConfusion (show true = false from l.symm.trans (e.trans r))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe
