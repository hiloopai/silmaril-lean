module

public import Silmaril.SSA.BasePreservation.ProducerTest.Thms

/-!
# Observable restrictions of exits in the base judgment

New S2 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.ExitGuard

open Ref SSA.Std SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- An admitted footprint and a rejected footprint cannot both be found in
one heap at the same environment. A ghost observation can distinguish them. -/
def Separates (U V : Assn (model N) Γ) : Prop :=
  ∀ γ x y a b w, x ∈ U.sat γ → y ∈ V.sat γ → Join a x w → Join b y w → y ∈ U.sat γ

/-- Restrict the admitted arguments and heaps at each exit. Keep the exit effects. -/
def Restricts : {l : sig.LTy} → LTyR (model N) Γ l → LTyR (model N) Γ l → Prop
  | _, .top, .top => True
  | _, .prod K₁ K₂, .prod L₁ L₂ => Restricts K₁ L₁ ∧ Restricts K₂ L₂
  | _, .arr _ U φ, .arr _ V ψ => φ = ψ ∧ U.Entails V ∧ Separates U V

end SSA.BasePreservation.ExitGuard
