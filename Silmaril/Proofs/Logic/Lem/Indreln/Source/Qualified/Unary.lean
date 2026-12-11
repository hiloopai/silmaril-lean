module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Proofs
open Core
variable {w : Elaboration.World} {c : Context w} {ns : Elaboration.Namespace} {m : Surface.Relation}
  {b : Domain c ns m} {r : Row} (u : Guard b r) {T : TypeModel} (M : @Model T w.frag)
  (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
  (v : b.header.Index) (δ : TyEnv b.base.params.types.length) (ds : b.header.Dictionaries (T := T) v δ)

include data lists in
theorem step (X : Relations T (b.header.sig v) δ) (i : Fin 1) (xs : Args T (b.header.sig v) δ i) :
    xs ∈ Indreln.Positive.consequencesAt M δ ds (u.family.group v).clauses X i ↔
      u.method v M δ ds (xs (0 : Fin 1)) = true := by
  cases Fin.eq_zero i
  have eq := (u.family.agrees M v δ data lists).contributesAt ds X (0 : Fin 1) xs
  apply eq.trans
  constructor
  · rintro ⟨k, ρ, yes, hit⟩
    cases Fin.eq_zero k
    have same := congrArg (fun z : Fact T (b.header.sig v) δ =>
      show Val δ (b.arg.erase v.val) from z.2 (0 : Fin 1)) hit
    change ρ (0 : Fin 1) = xs (0 : Fin 1) at same
    rw [← same]; exact yes
  · intro yes
    refine ⟨(0 : Fin 1), fun _ => xs (0 : Fin 1), yes, ?_⟩
    apply congrArg (Sigma.mk (0 : Fin 1))
    funext j; cases Fin.eq_zero j; rfl

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Proofs
