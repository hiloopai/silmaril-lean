module

public import Silmaril.Calculi.SSABridge.Reflection.Thms

/-! # Using the comparison without importing implementation proofs -/

public section

namespace Silmaril.Calculi.SSABridge.Reflection.Checks

open Isotope.LetIter.LocallyNameless CategoryTheory

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A B : S.Ty}

-- Erasure hides the type of the right summand of the loop state.
-- Return a left payload and feed a right payload back to the loop.
private def tagged (X : S.Ty) (a : SSA.Tm S .imp Γ A) : SSA.Tm S .imp Γ A :=
  .iter (.inl (B := X) a) (.case (.var .z) (.inl (.var .z)) (.inr (.inr (.var .z))))

example (a : SSA.Tm S .imp Γ A) (X Y : S.Ty) : SSA.Eqv (tagged X a) (tagged Y a) :=
  eqv_of_code_eq rfl

-- Prove a native equation by checking the two loops in a single model.
-- The initializers, state types and loop bodies can all differ.
example {X Y : S.Ty} {a b : Tm Empty (Op S) Γ.length}
    {l r : Tm Empty (Op S) (Γ.length + 1)}
    (ha : Typed Γ a X) (hb : Typed Γ b Y)
    (hl : Typed (X :: Γ) l (.sum A X)) (hr : Typed (Y :: Γ) r (.sum A Y)) :
    AbortEquiv false .nil (context Γ) (.iter a l) (.iter b r) (typeCode A) ↔
      (SSA.Syn.K S).bind (eval (SSA.Syn.interp S) ha) ((SSA.Syn.K S).iter (eval (SSA.Syn.interp S) hl)) =
        (SSA.Syn.K S).bind (eval (SSA.Syn.interp S) hb) ((SSA.Syn.K S).iter (eval (SSA.Syn.interp S) hr)) := by
  rw [← eval_termModel_eq_iff (A := A) (.iter ha hl) (.iter hb hr), eval_iter, eval_iter]

-- The effectful scrutinee can itself contain loops. Sequence every abort
-- before asking the historical theory to derive the source binding law.
example (x : SSA.Tm S .imp Γ .zero) :
    Equiv false .nil (context Γ)
      (AbortNormalization.sequenceAborts (toIter (.abort (A := A) x)))
      (AbortNormalization.sequenceAborts (toIter (.let_ x (.abort (A := A) (.var .z))))) (typeCode A) :=
  sequenceAborts_eqv_iff.mpr (.abort_bind x)

-- Return a value, erase it, and recover the actual indexed computation.
example {X Y : SSA.Syn S} (v : X ⟶ Y) :
    (computationHomEquiv X Y).symm (includePure (valueHomEquiv X Y v)) = (SSA.Syn.K S).pure v := by
  rw [← computationHomEquiv_pure, Equiv.symm_apply_apply]

-- No native graph equality is needed to compare results of D.
example {L : S.LTy} {P : S.CTy} (u v : SSA.LTm S Γ L P)
    (h : ¬ SSA.LEqv u v) :
    ¬ AbortEquiv false .nil (context (P.ext Γ)) (toIter u.D) (toIter v.D) (typeCode L.erase) :=
  fun k => h (toIter_D_eqv_iff.mp k)

end Silmaril.Calculi.SSABridge.Reflection.Checks
