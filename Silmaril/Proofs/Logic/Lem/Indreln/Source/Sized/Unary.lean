module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Unary.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Unary.Proofs
open Core Reconstruction.Expression
variable {m : Surface.Relation} {ns : Elaboration.Namespace}
  {w : Elaboration.World} {T : TypeModel} (M : @Model T w.frag)
  (u : Domain ns m) (r : Row m) (v : u.header.Index) (δ : TyEnv u.params.types.length)

theorem step (X : Relations T (u.header.sig v) δ) (i : Fin 1) (xs : Args T (u.header.sig v) δ i) :
    xs ∈ Indreln.Positive.consequences M δ (group w u r v).clauses X i ↔ r.test = true := by
  cases Fin.eq_zero i
  let c := (rule w u r v).emit noForms
  have rows : (group w u r v).clauses = [c] := by rfl
  rw [rows]
  constructor
  · rintro ⟨a, ha, ρ, yes, _⟩
    obtain rfl := List.mem_singleton.mp ha
    exact yes
  · intro yes
    refine ⟨c, by simp, (fun _ => xs (0 : Fin 1)), yes, ?_⟩
    apply congrArg (Sigma.mk (0 : Fin 1))
    funext j
    cases Fin.eq_zero j
    rfl

end Silmaril.Logic.Lem.Indreln.Source.Sized.Unary.Proofs
