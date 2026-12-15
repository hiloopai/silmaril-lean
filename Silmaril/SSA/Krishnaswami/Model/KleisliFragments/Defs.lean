module

public import Silmaril.SSA.Krishnaswami.Model.KleisliModel.Thms
public import Silmaril.SSA.Krishnaswami.Model.Transport.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/KleisliFragments.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The two fragments in a Kleisli model (proofs.md §8.10, last sentence)

proofs.md §8.10 ends: "So by 8.9 the direct fragment and the label fragment are interpreted in
`𝓜_T` exactly as in section 3."  This file states and proves that sentence.

Let `T` be a strong Elgot monad on types and `I` an interpretation of a signature in the Elgot
model `𝓜_T` (`KleisliModel.elgotModel T`).  Through the isomorphisms `K_d ≅ Kleisli(T)` and
`K_l ≅ Kleisli(T)` of `SSA/Model/KleisliModel.lean`, `I` gives two interpretations in the Kleisli
structure of `T`, in the sense of section 3 (`SSA.Interp`):

* `KleisliModel.directInterp T I`, with `⟦f⟧` the Kleisli map corresponding to `⟦f⟧_d`;
* `KleisliModel.labelInterp T I`, with `⟦f⟧` the Kleisli map corresponding to `⟦f⟧_l`.

Then:

* `KleisliModel.interp_direct`: for a term `a` of λ_iter, the Kleisli map corresponding to the
  denotation of `E⟦a⟧` in `𝓜_T` is the denotation of `a` in the indexed Elgot Freyd category of `T`;
* `KleisliModel.interp_label_lbl`, `KleisliModel.interp_label_reg`: the same for a label term
  and for a region of λ_lab, through the Kleisli forms of proofs.md §8.4(c).

The equations are heterogeneous for the reason given in `SSA/Trans/Fragments.lean`: the object
denoted by a context is defined by recursion on the context, separately for each semantics.

For the interpretation `KleisliModel.interp` of `SSA/Model/KleisliModel.lean`, built from one
Kleisli map `⟦f⟧` for each effectful instruction, both `directInterp` and `labelInterp` have
that map as the interpretation of `f` (`directInterp_interp_eop`, `labelInterp_interp_eop`):
this is the case `⟦f⟧_d = ⟦f⟧_l = ⟦f⟧` of proofs.md.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-- An isomorphism of indexed Elgot Freyd categories respects heterogeneous equality. -/
theorem IndexedFreyd.Equiv.fwd_heq {V : Type*} [Category V] [CartesianMonoidalCategory V]
    [Distributive V] {K : IndexedFreyd V} {K' : IndexedFreyd V} (e : K.Equiv K')
    {Δ Δ' A A' : V} (hΔ : Δ = Δ') (hA : A = A') {f : K.Hom Δ A} {f' : K.Hom Δ' A'}
    (h : HEq f f') : HEq (e.fwd f) (e.fwd f') := by
  subst hΔ hA; rw [eq_of_heq h]

namespace KleisliModel

open EEC

variable (T : StrongElgotMonad (Type u)) {S : Sig} (I : EEC.Interp S (elgotModel T))

/-- The interpretation of λ_iter in the indexed Elgot Freyd category of `T` that corresponds to the
direct
side of `I`: `⟦f⟧` is the Kleisli map corresponding to `⟦f⟧_d`. -/
noncomputable def directInterp : SSA.Interp S T.toIndexedElgotFreyd := I.toD.map (kdEquivElgot T)

/-- The interpretation of λ_lab in the indexed Elgot Freyd category of `T` that corresponds to the
label
side of `I`: `⟦f⟧` is the Kleisli map corresponding to `⟦f⟧_l`. -/
noncomputable def labelInterp : SSA.Interp S T.toIndexedElgotFreyd := I.toL.map (klEquivElgot T)

/-- The direct fragment is interpreted in `𝓜_T` as in section 3: for a term `a` of λ_iter, the
Kleisli map of `T` corresponding to `⟦E⟦a⟧⟧` is the denotation of `a` in the indexed Elgot Freyd
category
of `T`. -/
theorem interp_direct {ε : Eff} {Γ : SSA.Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((kdEquivElgot T).fwd (I.interpC a.E)) ((directInterp T I).interp a) :=
  ((kdEquivElgot T).fwd_heq (I.ctx_toD Γ) (I.vt_toD A) (I.interpC_E a)).trans
    (SSA.Interp.map_interp I.toD (kdEquivElgot T) (fun g => elgotModel_itD T g) a).symm

/-- The label fragment is interpreted in `𝓜_T` as in section 3, for label terms: the Kleisli map
of `T` corresponding to the Kleisli form of `⟦t⟧` is the denotation of `t` in the Kleisli
structure of `T`. -/
theorem interp_label_lbl {Γ : SSA.Ctx S} {L N : S.LTy} (t : LTm S Γ L (.lab N)) :
    HEq ((klEquivElgot T).fwd (I.kl (ofLTy L) (ofLTy N) t.toCmp))
      ((labelInterp T I).interpL t) :=
  ((klEquivElgot T).fwd_heq (HEqC.tensor_eq (I.ctx_toL Γ) (I.car_toL N)) (I.car_toL L)
    (I.kform_toCmp t)).trans
    (SSA.Interp.map_interpL I.toL (klEquivElgot T) (fun g => elgotModel_itL T g) t).symm

/-- The label fragment is interpreted in `𝓜_T` as in section 3, for regions. -/
theorem interp_label_reg {Γ : SSA.Ctx S} {L : S.LTy} (r : LTm S Γ L .reg) :
    HEq ((klEquivElgot T).fwd (I.kr (ofLTy L) r.toCmp)) ((labelInterp T I).interpL r) :=
  ((klEquivElgot T).fwd_heq (I.ctx_toL Γ) (I.car_toL L) (I.kform_toCmp r)).trans
    (SSA.Interp.map_interpL I.toL (klEquivElgot T) (fun g => elgotModel_itL T g) r).symm

end KleisliModel

end SSA
