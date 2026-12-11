module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Basic Silmaril.Logic.HOL4.FromLem.Basic.Lowering
open Lem.Library.Basic (Op)

private theorem pair_heq {A B C X Y : Type} (e : A = X) (f : B = Y) (h : C = (A × B))
    (mk : A → B → C) (law : ∀ x y, HEq (mk x y) (x, y)) : HEq mk (@Prod.mk X Y) := by
  subst X; subst Y; subst C
  exact heq_of_eq (funext fun x => funext fun y => eq_of_heq (law x y))

variable {O : TypeOps} {p : Mapping.Plan} {w : Elaboration.World} {L : Library O} {S : Signature O}
  {n : Nat} {N : Model S} (std : @Standard O w.types L N.families) (σ : Fin n → Ty O 0)

include std in
theorem leaf (r : Core.Ref (fragment p w L S) n) (ok : Required N σ r) :
    letI := w.types
    Globals.AgreesAt globals (w.runtime.reduct (forget p w L S)) N σ r := by
  let _ := w.types
  obtain ⟨s, sym, args⟩ := r
  cases sym with
  | named c =>
      exact AgreesAt.globals (L := Mapping.link p w L S) (M := w.runtime.reduct (Mapping.forget p w L S))
        std σ ⟨_, c, args⟩ ok
  | equality c found =>
      intro Δ η
      let a := args (0 : Fin 1)
      have one : args = fun _ => a := funext fun (i : Fin 1) => congrArg args (Subsingleton.elim i 0)
      rw [one]
      exact (eqT_heq_iff N _ η (value_ty std σ a) _).2
        (structural_true (w := w.frame) (Γ := Fin.elim0) ok found (params N.families σ) (fun i => i.elim0))
  | pair h =>
      intro Δ η
      let a := args (0 : Fin 2)
      let b := args (1 : Fin 2)
      let τ := fun i => (ty L (args i)).subst σ
      let δ := fun i => (args i).denote (params N.families σ)
      change HEq (N.value _ _ h τ) ((w.runtime.reduct w.data) pairScheme .pair δ)
      rw [ok.1]
      exact pair_heq (value_ty std σ a) (value_ty std σ b) (Product.carrier _ _ std) _ ok.2

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering
