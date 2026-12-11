module

public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Ranked.Accumulator.Term

/-! # The whole accumulator-first body has a unique solution -/

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
open Core
variable {F : Fragment} {a i : Ty 0} {D : TypeModel} (M : Model F)

theorem Template.corresponds (q : Template F a i) (g : Hom Data.fragment F) (data : M.reduct g = Data.model)
    (u : Signed.Body F a i) (eq : Directives.Linker.beta u = q.term g) :
    Corresponds M (q.arms g) u :=
  Proofs.corresponds M q g data u eq

variable (e : Arms F i a a) (r : ∀ δ, e.Rank M δ) {u : Signed.Body F a i}

theorem solves_iff (ok : Corresponds M e u) (f : @Signed.V D (Signed.type a i)) :
    f = Signed.unfoldBody M u f ↔ f = table M e r _ .fresh Fin.elim0 :=
  Proofs.solves_iff M e r ok f

theorem valid_iff (ok : Corresponds M e u) (v : Model (Spine.decl (Signed.type a i))) :
    Signed.Valid u (M.sum v) ↔ v = table M e r := by
  refine (solves_iff M e r ok _).trans ⟨fun h => ?_, fun h => by cases h; rfl⟩
  funext s c δ
  cases c; cases (show (Fin.elim0 : TyEnv 0) = δ from funext fun j => j.elim0); exact h

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
