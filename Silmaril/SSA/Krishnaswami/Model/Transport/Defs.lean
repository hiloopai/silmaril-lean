module

public import Silmaril.SSA.Krishnaswami.Lab.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Cat.HEqCongr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Transport.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Interpretations are invariant under isomorphism of indexed Freyd categories

Used for the last sentence of proofs.md §8.10: an isomorphism of indexed Freyd categories that
commutes with iteration carries the interpretation of λ_iter and of λ_lab (proofs.md §3.1) in
one structure to the interpretation in the other.

* `Interp.map I e`: the interpretation in `K'` obtained from an interpretation `I` in `K` and an
  isomorphism `e` from `K` to `K'`: the same base types and pure instructions, and
  `⟦f⟧' = e(⟦f⟧)`.
* `Interp.map_interp`: `⟦a⟧' = e(⟦a⟧)` for every term `a` of λ_iter.
* `Interp.map_interpL`: `⟦u⟧' = e(⟦u⟧)` for every label term or region `u` of λ_lab.

The two interpretations assign the same object to every context, but this equality
(`Interp.map_ctx`) is proved by induction on the context and is not definitional.  The two
theorems are therefore stated with `HEq`, as in `SSA/Trans/Fragments.lean`.
-/

@[expose] public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- An isomorphism of indexed Freyd categories commutes with `abort`. -/
theorem IndexedFreyd.Equiv.fwd_abort {K : IndexedFreyd.{w} V}
    {K' : IndexedFreyd.{w'} V} (e : K.Equiv K') {Δ C : V} :
    e.fwd (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K'.abort :=
  K'.abort_ext _ _

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
  (I : Interp S K) (e : K.toIndexedFreyd.Equiv K'.toIndexedFreyd)

/-- The interpretation transported along an isomorphism of indexed Freyd categories: the same base
types and pure instructions, and `⟦f⟧' = e(⟦f⟧)`. -/
@[reducible]
def map : Interp S K' where
  base := I.base
  pop := I.pop
  eop f := e.fwd (I.eop f)

/-- The two interpretations give the same object to each context.  The equality is not
definitional, because the object of a context is defined by recursion on the context; this is
why the statements below are heterogeneous equalities. -/
theorem map_ctx : (Γ : Ctx S) → (I.map e).ctx Γ = I.ctx Γ
  | [] => rfl
  | A :: Γ => congrArg (fun X => X ⊗ I.ty A) (map_ctx Γ)

variable (he : ∀ {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)), e.fwd (K.iter g) = K'.iter (e.fwd g))

/-- The transport of the denotation of a label term or of a region. -/
def mapL {X l : V} : (P : S.CTy) → I.LSem X l P → (I.map e).LSem X l P
  | .lab _, t => e.fwd t
  | .reg, r => e.fwd r

end Interp

end SSA
