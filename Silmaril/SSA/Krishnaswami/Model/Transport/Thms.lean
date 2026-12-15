module

public import Silmaril.SSA.Krishnaswami.Model.Transport.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.Transport

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Transport.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
  (I : Interp S K) (e : K.toIndexedFreyd.Equiv K'.toIndexedFreyd)

theorem map_var : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → HEq ((I.map e).var x) (I.var x) :=
  @proof_map_var V _ _ _ S K K' I e

/-- Pure terms have the same denotation. -/
theorem map_interpP : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    HEq ((I.map e).interpP v) (I.interpP v) :=
  @proof_map_interpP V _ _ _ S K K' I e

variable (he : ∀ {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)), e.fwd (K.iter g) = K'.iter (e.fwd g))

include he in
/-- The denotation of a term of λ_iter in the transported interpretation is the transported
denotation.  The equation is heterogeneous only because of `map_ctx`. -/
theorem map_interp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((I.map e).interp a) (e.fwd (I.interp a)) :=
  proof_map_interp I e he a

include he in
/-- The denotation of a label term or region of λ_lab in the transported interpretation is the
transported denotation.  The equation is heterogeneous only because of `map_ctx`. -/
theorem map_interpL {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq ((I.map e).interpL u) (I.mapL e P (I.interpL u)) :=
  proof_map_interpL I e he u

end Interp

end SSA
