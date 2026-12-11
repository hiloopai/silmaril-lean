module

public import Silmaril.Logic.Lem.Shallow.Manual.Zip.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Shallow.Manual.Zip.Proofs
open Core
open scoped Shallow
set_option Elab.async false
set_option maxRecDepth 60000
noncomputable section
variable (isa : Bool) (δ : TyEnv 2)

private theorem zip_agrees : zip isa δ = (Recursion.Spine.Ordered.Zip.value isa).apply δ := by
  cases isa <;> lem_rfl

theorem zip_linked : zip isa δ = List.zip :=
  (zip_agrees isa δ).trans (Recursion.Spine.Ordered.Zip.linked isa δ)

/-- The fold retains the current suffix as the input to its partial application. -/
private def table {α β : Type} (xs : List (α × β)) : List (α × β) × (List (α × β) → List α × List β) :=
  xs.foldr (fun x p => (x :: p.1, fun _ => (x.1 :: (p.2 p.1).1, x.2 :: (p.2 p.1).2))) ([], fun _ => ([], []))

private theorem unfoldUnzip (xs) : unzip isa δ xs = (table xs).2 xs := by
  cases isa <;> lem_rfl

private theorem table_fst {α β : Type} (xs : List (α × β)) : (table xs).1 = xs := by
  induction xs <;> simp_all [table]

private theorem step (x y xs) :
    unzip isa δ ((x, y) :: xs) = (x :: (unzip isa δ xs).1, y :: (unzip isa δ xs).2) := by
  rw [unfoldUnzip, unfoldUnzip]
  change (x :: ((table xs).2 (table xs).1).1, y :: ((table xs).2 (table xs).1).2) = _
  rw [table_fst]

theorem unzip_linked (xs) : unzip isa δ xs = xs.unzip := by
  rw [List.unzip_eq_map]
  exact Library.Lists.Equations.unzip_eq _ (unfoldUnzip isa δ []) (step isa δ) xs

theorem recover_iff (xs ys) : unzip isa δ (zip isa δ xs ys) = (xs, ys) ↔ xs.length = ys.length := by
  rw [zip_linked, unzip_linked]
  refine ⟨fun h => ?_, List.unzip_zip⟩
  have left := congrArg (fun p => p.1.length) h
  have right := congrArg (fun p => p.2.length) h
  simp only [List.unzip_fst, List.unzip_snd, List.length_map] at left right
  exact left.symm.trans right

theorem comparison (ρ : @Env _ _ (model isa).types δ ctx) :
    result isa δ ρ = some (Manual.cmp ⟨List (δ 0).carrier × List (δ 1).carrier, ([], [])⟩
      (unzip isa δ (zip isa δ (ρ 2) (ρ 3))) (ρ 2, ρ 3)) := by
  cases isa <;> lem_rfl

theorem true_iff (ρ : @Env _ _ (model isa).types δ ctx) :
    result isa δ ρ = some true ↔ (ρ 2).length = (ρ 3).length := by
  rw [comparison, Option.some.injEq, Manual.cmp_iff]
  exact recover_iff isa δ _ _

private theorem project_true {F : Fragment} (M : Interpretation F) (s : Sentence F) (δ : TyEnv 2)
    (ρ : @Env _ _ M.types δ ctx) (h : s.holds M) {b} (ok : project M s δ ρ = some b) : b = true := by
  unfold project at ok
  split at ok
  · split at ok
    · exact (Option.some.inj ok).symm.trans (h _ _)
    · cases ok
  · cases ok

private def bits : TyEnv 2 := fun _ => ⟨Bool, false⟩

private def inputs (D : TypeModel) : @Env _ _ D bits ctx :=
  letI := D
  let dict := ((fun (x y : Bool) => x == y), (fun (x y : Bool) => x != y), false)
  let ys : Env bits (fun _ : Fin 1 => rights) := fun _ => []
  ((ys.push (a := lefts) [true]).push (a := StandardClaims.Tuple.dict (.param 1)) dict).push
    (a := StandardClaims.Tuple.dict (.param 0)) dict

attribute [local irreducible] linked goal

theorem refuted : ¬ (goal isa).Holds := by
  intro h
  let ρ := inputs (model isa).types
  have hit := comparison isa bits ρ
  have yes := project_true (model isa) (goal isa).claim.sentence bits ρ h hit
  have equal := (true_iff isa bits ρ).mp (hit.trans (congrArg some yes))
  exact Nat.noConfusion equal

end
end Silmaril.Logic.Lem.Shallow.Manual.Zip.Proofs
