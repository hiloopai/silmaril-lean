module

public import Silmaril.SSA.Krishnaswami.Model.Transport.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Model.TransportMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Semantics/Model/Transport.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- An isomorphism of indexed Freyd categories commutes with `abort`. -/
theorem IndexedFreyd.Equiv.fwd_abort_via_toMap {K : IndexedFreyd.{w} V}
    {K' : IndexedFreyd.{w'} V} (e : K.Equiv K') {Δ C : V} :
    e.fwd (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K'.abort :=
  e.toMap.fwd_abort

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
  (I : Interp S K) (e : K.toIndexedFreyd.Equiv K'.toIndexedFreyd)

/-- The interpretation transported along an isomorphism of indexed Freyd categories: the same base
types and pure instructions, and `⟦f⟧' = e(⟦f⟧)`. -/
@[reducible]
def map_via_toMap : Interp S K' := I.along e.toMap

/-- The two interpretations give the same object to each context.  The equality is not
definitional, because the object of a context is defined by recursion on the context; this is
why the statements below are heterogeneous equalities. -/
theorem map_ctx_via_toMap (Γ : Ctx S) : (I.map_via_toMap e).ctx Γ = I.ctx Γ := I.along_ctx e.toMap Γ

theorem map_var_via_toMap {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) : HEq ((I.map_via_toMap e).var x) (I.var x) :=
  I.along_var e.toMap x

/-- Pure terms have the same denotation. -/
theorem map_interpP_via_toMap {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    HEq ((I.map_via_toMap e).interpP v) (I.interpP v) :=
  I.along_interpP e.toMap v

variable (he : ∀ {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)), e.fwd (K.iter g) = K'.iter (e.fwd g))

include he in
/-- The denotation of a term of λ_iter in the transported interpretation is the transported
denotation.  The equation is heterogeneous only because of `map_ctx_via_toMap`. -/
theorem map_interp_via_toMap {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((I.map_via_toMap e).interp a) (e.fwd (I.interp a)) :=
  I.along_interp e.toMap he a

/-- The transport of the denotation of a label term or of a region. -/
def mapL_via_toMap {X l : V} (P : S.CTy) (t : I.LSem X l P) : (I.map_via_toMap e).LSem X l P :=
  I.alongL e.toMap P t

include he in
/-- The denotation of a label term or region of λ_lab in the transported interpretation is the
transported denotation.  The equation is heterogeneous only because of `map_ctx_via_toMap`. -/
theorem map_interpL_via_toMap {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq ((I.map_via_toMap e).interpL u) (I.mapL_via_toMap e P (I.interpL u)) :=
  I.along_interpL e.toMap he u

end Interp

end SSA
