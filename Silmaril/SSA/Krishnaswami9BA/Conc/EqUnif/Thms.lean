module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqUnif.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section Rules

variable {E : EqSemD16 T} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The rule `eq-∃` for label terms. -/
theorem CEqLab9BA.exLab {A : S.Ty} {M : LTyRD16 T.parts (A :: Γ) k} {t t' : CTm9BA T Γ ξ l (.lab k)}
    (h : CEqLab9BA E L.wk t.wkG t'.wkG M) : CEqLab9BA E L t t' M.ex :=
  CEqLab9BA.proof_exLab h

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The rule `fix-unif`**, of an equality with `EqSem.UnifOn P`.  `h` is pure, so it is a map
`τ` of exits, and `P` is asked of it, with the names of the environment and the invariant `M`; the
typing of `h` puts the invariant `M` inside `M'` along `τ`; the typings of `t` and `t'` say that
the bodies are safe from their invariants; and the premise is the equation of the bodies. -/
theorem CEqLab9BA.fixUnifOn
    {P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hU : E.UnifOn P) {m m' : S.LTy} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'} {s : CTm9BA T Γ ξ l (.lab k)}
    {h : CTm9BA T Γ ξ m' (.lab m)} {t : CTm9BA T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm9BA T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ e, h.den γ e = Tree.ret (τ e)) → P (supp γ) (postDD16 M γ o) τ)
    (hs : CValidLab9BA L s K)
    (ht : CValidLab9BA (.prod K M) t M) (ht' : CValidLab9BA (.prod K M') t' M')
    (hh : CValidLab9BA M' h M)
    (he : CEqLab9BA E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab9BA E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab9BA.proof_fixUnifOn hE hW1 hU hp hk hs ht ht' hh he

/-- **The rule `fix-unif`**, of an equality with `EqSem.Unif`: nothing is asked of `h` but that it
is pure. -/
theorem CEqLab9BA.fixUnif (hU : E.Unif) {m m' : S.LTy} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'} {s : CTm9BA T Γ ξ l (.lab k)}
    {h : CTm9BA T Γ ξ m' (.lab m)} {t : CTm9BA T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm9BA T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure) (hs : CValidLab9BA L s K)
    (ht : CValidLab9BA (.prod K M) t M) (ht' : CValidLab9BA (.prod K M') t' M')
    (hh : CValidLab9BA M' h M)
    (he : CEqLab9BA E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab9BA E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab9BA.fixUnifOn hE hW1 hU hp (fun _ _ _ _ => trivial) hs ht ht' hh he

/-- **The rule `fix-unif` for names**, of an equality with `EqSem.UnifN`, for a pure `h` that
keeps the names of `M` (`CTm.KeepsNames`, `Conc/TermPure.lean`). -/
theorem CEqLab9BA.fixUnifN (hU : E.UnifN) {m m' : S.LTy} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'} {s : CTm9BA T Γ ξ l (.lab k)}
    {h : CTm9BA T Γ ξ m' (.lab m)} {t : CTm9BA T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm9BA T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : CValidLab9BA L s K) (ht : CValidLab9BA (.prod K M) t M)
    (ht' : CValidLab9BA (.prod K M') t' M') (hh : CValidLab9BA M' h M)
    (he : CEqLab9BA E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab9BA E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab9BA.fixUnifOn hE hW1 hU hp
    (fun γ o τ hτ x p ⟨O, hO⟩ => hk γ x (τ x) (p, o.set O) hO (hτ x)) hs ht ht' hh he

end Rules

end Ref

end SSA
