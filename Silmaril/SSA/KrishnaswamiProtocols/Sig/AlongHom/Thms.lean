module

public import Silmaril.SSA.KrishnaswamiProtocols.Seg.ElgotFreydMap.Thms
public import Silmaril.SSA.Krishnaswami.Seg.SegHom.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Model.TransportMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/AlongHom.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# The semantics of λ_lab along a morphism of complete Elgot monads
(notes/concurrent/bridge.md 2.3, Morphisms)

For a morphism `F : M.Hom N` of complete Elgot monads on nominal sets and an interpretation `I`
of a signature in the indexed Elgot Freyd category of `M` (`Seg/ElgotFreyd.lean`):

* `Interp.alongHom I F`: the interpretation in `N`, with the base types and the pure
  instructions of `I` and `⟦f⟧ = F ∘ ⟦f⟧_I` at an action `f`.
* `Interp.alongHom_interpL`: **`⟦u⟧ = F ∘ ⟦u⟧_I` for every label term and region `u` of λ_lab.**
* `Interp.alongHom_interp`: the same for every term of λ_iter.
* `Machine.seg_interpL`: the case of `seg`: the segment of the semantics in the trees with finite
  support is the semantics in the segments.

It is `Model/TransportMap.lean` at the map of `Seg/ElgotFreydMap.lean`.  The equations are
heterogeneous for the reason given there.  The morphism `toRes` to the outcomes
(`Seg/Res.lean`) is a case by application; that file is of the layer SC, so it is not named here.
-/

@[expose] public section

universe a u v w

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Nom

namespace Interp

variable {𝔸 : Type a} [DecidableEq 𝔸] {M : ElgotMonad.{a, u, v} 𝔸} {N : ElgotMonad.{a, u, w} 𝔸}
  {S : Sig} (I : Interp S M.toIndexed) (F : M.Hom N)

/-- The interpretation in `N` along a morphism `F` from `M`: the base types and the pure
instructions of `I`, and `⟦f⟧ = F ∘ ⟦f⟧_I`. -/
@[reducible]
def alongHom : Interp S N.toIndexed := I.along F.toIndexedMap

/-- **The semantics of λ_lab commutes with a morphism of complete Elgot monads.** -/
theorem alongHom_interpL {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq ((I.alongHom F).interpL u) (I.alongL F.toIndexedMap P (I.interpL u)) :=
  I.along_interpL F.toIndexedMap (fun g => F.toIndexedMap_iter g) u

/-- The semantics of λ_iter commutes with a morphism of complete Elgot monads. -/
theorem alongHom_interp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((I.alongHom F).interp a) (F.toIndexedMap.fwd (I.interp a)) :=
  I.along_interp F.toIndexedMap (fun g => F.toIndexedMap_iter g) a

end Interp

namespace Machine

open SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {R : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (R.Arg k)] [∀ k, Nominal 𝔸 (R.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 R W) {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **`seg` is a morphism of models of λ_lab**: for an interpretation `I` of a signature in the
trees with finite support, the segment beside `E` of the semantics of a term is its semantics in
the segments beside `E`, at the interpretation `seg ∘ I`. -/
theorem seg_interpL (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {S : Sig} (I : Interp S (fsTree 𝔸 R).toIndexed)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq ((I.alongHom (M.seg hE hI hW hN)).interpL u)
      (I.alongL (M.seg hE hI hW hN).toIndexedMap P (I.interpL u)) :=
  I.alongHom_interpL (M.seg hE hI hW hN) u

end Machine

end SSA
