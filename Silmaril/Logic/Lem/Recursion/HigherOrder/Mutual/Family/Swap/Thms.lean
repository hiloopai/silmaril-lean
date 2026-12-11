module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap

/-! # Finite demand for the original group and a nonunique looping variant -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
open Core

variable {D : TypeModel} {F : Fragment} (isa cycle : Bool) (M : Model (start isa).frag) (δ : TyEnv 2)

theorem no_shared (as : List String) (R : Signature as.length 3) :
    ¬ Nonempty (Origin (previous isa) (scope isa cycle) as xs R) :=
  Proofs.no_shared isa cycle as R

theorem applied :
    (origin isa cycle).denote ((defs isa).extend M) δ = (group cycle _).step (m := Id) ((defs isa).extend M) :=
  Proofs.applied isa cycle δ M

theorem of_equations (N : Interpretation (previous isa).frag)
    (h : N ∈ (Development.definitions (defs isa)).admitted) :
    letI := N.types; (origin isa cycle).denote N.terms δ = (group cycle _).step (m := Id) N.terms := by
  rw [(Development.definitions_iff (defs isa) N).mp h]
  exact applied isa cycle _ δ

theorem bounded (N : Model F) (x : Key sig δ) :
    (group false F).eval N δ 3 x = some (table exports.instances (candidate false) δ x) :=
  Proofs.bounded δ N x

theorem graph (N : Model F) (x : Key sig δ) :
    table exports.instances (candidate false) δ x ∈ (group false F).denote N δ x :=
  ((group false F).mem_denote_iff N δ x _).mpr ⟨3, bounded δ N x⟩

theorem total (N : Model F) : (group false F).Total N δ := fun x => (graph δ N x).1

theorem domain (N : Model F) (i : Fin 3) (b : Bool) :
    ((group true F).denote N δ ⟨i,b⟩).Dom ↔ b = true ∨ i = 1 :=
  Proofs.domain δ N i b

variable (hd : M.reduct (start isa).data = Data.model) (hl : M.reduct (start isa).lists = Lists.model)

include hd hl in
theorem agreement :
    step (origin isa cycle).bodies ((defs isa).extend M) δ = (group cycle _).step (m := Id) ((defs isa).extend M) :=
  ((origin isa cycle).step_eq ((defs isa).extend M) δ hd hl).trans (applied isa cycle M δ)

def solution : Solution exports.instances (origin isa false).bodies ((defs isa).extend M) :=
  let N := (defs isa).extend M
  let all := fun η => Mutual.Solution.ofTotal (agreement isa false M η hd hl) (total η N)
    (table exports.instances (candidate false) η) (fun x _ h => Part.mem_unique (graph η N x) h)
  ofInstances exports all (candidate false) fun _ => rfl

def implementation : Implementation (origin isa false) :=
  ⟨solution isa (start isa).runtime rfl rfl, fun [_] => solution isa (start isa).model rfl rfl⟩

include hd hl in
theorem looping_solves (extra : Bool) :
    solutions exports.instances (origin isa true).bodies ⟨D, (defs isa).extend M⟩ (candidate extra) := by
  intro η
  rw [agreement isa true M η hd hl]
  exact Proofs.solves η _ extra

include hd hl in
/-- Each table solves the typed looping group. Taken together they
would require checkbit false to inspect a type parameter it lacks. -/
theorem inconsistent_choices :
    ∃ t : ∀ δ, Table sig δ Id,
      (∀ δ, step (origin isa true).bodies ((defs isa).extend M) δ (t δ) = t δ) ∧
      ¬ ∃ v, table exports.instances v = t := by
  obtain ⟨t, solves, missing⟩ := Proofs.inconsistent_choices ((defs isa).extend M)
  exact ⟨t, fun δ => (congrFun (agreement isa true M δ hd hl) _).trans (solves δ), missing⟩

theorem distinct : @candidate D false ≠ candidate true :=
  fun h => Bool.false_ne_true (congrArg (fun v : Model exports.fragment => v _ (exports.symbol 2) Fin.elim0 false) h)

theorem no_implementation : ¬ Nonempty (Implementation (origin isa true)) := by
  rintro ⟨q⟩
  have eq (b) := (q.runtime.solves_iff _).mp (looping_solves isa (start isa).runtime rfl rfl b)
  exact distinct ((eq false).trans (eq true).symm)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
