module

public import Silmaril.SSA.KrishnaswamiProtocols.Model.TransportMap.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.Model.TransportMap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/TransportMap.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
  (I : Interp S K) (m : K.toIndexedFreyd.Map K'.toIndexedFreyd)

theorem along_var : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → HEq ((I.along m).var x) (I.var x) :=
  @proof_along_var V _ _ _ S K K' I m

/-- Pure terms have the same denotation. -/
theorem along_interpP : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    HEq ((I.along m).interpP v) (I.interpP v) :=
  @proof_along_interpP V _ _ _ S K K' I m

variable (he : ∀ {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)), m.fwd (K.iter g) = K'.iter (m.fwd g))

include he in
/-- The denotation of a term of λ_iter in the transported interpretation is the transported
denotation.  The equation is heterogeneous only because of `along_ctx`. -/
theorem along_interp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((I.along m).interp a) (m.fwd (I.interp a)) :=
  proof_along_interp I m he a

include he in
/-- The denotation of a label term or region of λ_lab in the transported interpretation is the
transported denotation.  The equation is heterogeneous only because of `along_ctx`. -/
theorem along_interpL {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq ((I.along m).interpL u) (I.alongL m P (I.interpL u)) :=
  proof_along_interpL I m he u

end Interp

end SSA
