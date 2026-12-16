module

public import Silmaril.SSA.Krishnaswami.Lab.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Cat.HEqCongr.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Cat.FreydMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/TransportMap.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# Interpretations along a map of indexed Freyd categories
(notes/concurrent/bridge.md 2.3, Morphisms, (Mo2))

A map of indexed Freyd categories that commutes with iteration carries the interpretation of
λ_iter and of λ_lab in one structure to the interpretation in the other.  The map need not have
an inverse.  `Model/Transport.lean` has the same statements for an isomorphism
(`IndexedFreyd.Equiv`); an isomorphism is a map (`IndexedFreyd.Equiv.toMap`), so those are the
case of these.

* `Interp.along I m`: the interpretation in `K'` obtained from an interpretation `I` in `K` and
  a map `m` from `K` to `K'`: the same base types and pure instructions, and `⟦f⟧' = m(⟦f⟧)`.
* `Interp.along_interp`: `⟦a⟧' = m(⟦a⟧)` for every term `a` of λ_iter.
* `Interp.along_interpL`: `⟦u⟧' = m(⟦u⟧)` for every label term or region `u` of λ_lab.

The two interpretations assign the same object to every context, but this equality
(`Interp.along_ctx`) is proved by induction on the context and is not definitional.  The two
theorems are therefore stated with `HEq`, as in `Model/Transport.lean`.
-/

@[expose] public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
  (I : Interp S K) (m : K.toIndexedFreyd.Map K'.toIndexedFreyd)

/-- The interpretation transported along a map of indexed Freyd categories: the same base
types and pure instructions, and `⟦f⟧' = m(⟦f⟧)`. -/
@[reducible]
def along : Interp S K' where
  base := I.base
  pop := I.pop
  eop f := m.fwd (I.eop f)

/-- The two interpretations give the same object to each context.  The equality is not
definitional, because the object of a context is defined by recursion on the context; this is
why the statements below are heterogeneous equalities. -/
theorem along_ctx : (Γ : Ctx S) → (I.along m).ctx Γ = I.ctx Γ
  | [] => rfl
  | A :: Γ => congrArg (fun X => X ⊗ I.ty A) (along_ctx Γ)

variable (he : ∀ {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)), m.fwd (K.iter g) = K'.iter (m.fwd g))

/-- The transport of the denotation of a label term or of a region. -/
def alongL {X l : V} : (P : S.CTy) → I.LSem X l P → (I.along m).LSem X l P
  | .lab _, t => m.fwd t
  | .reg, r => m.fwd r

end Interp

end SSA
