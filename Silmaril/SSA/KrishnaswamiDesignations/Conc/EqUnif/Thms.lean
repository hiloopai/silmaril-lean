module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqUnif.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- "Both sides are safe" has what the rule `fix-unif` asks: each loop is safe from its
invariant. -/
theorem _root_.SSA.Designated.SC.EqSem.ofSafe_unif (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (EqSem.ofSafe T hE hW1).Unif :=
  _root_.SSA.Designated.SC.EqSem.proof_ofSafe_unif hE hW1

section Rules

variable {E : EqSem T} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- The rule `eq-meet`: an equation at `M` and at `M'` is one at `M ∧ M'`. -/
theorem _root_.SSA.Designated.SC.CEqLab.meet {M M' : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLab E L t t' M) (h' : CEqLab E L t t' M') : CEqLab E L t t' (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

/-- The rule `eq-∃` for label terms. -/
theorem _root_.SSA.Designated.SC.CEqLab.exLab {A : S.Ty} {M : LTyR T.parts (A :: Γ) k}
    {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLab E L.wk t.wkG t'.wkG M) : CEqLab E L t t' M.ex :=
  _root_.SSA.Designated.SC.CEqLab.proof_exLab h

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The rule `fix-unif`**, of an equality with `EqSem.UnifOn P`.  `h` is pure, so it is a map
`τ` of exits, and `P` is asked of it, with the names of the environment and the invariant `M`; the
typing of `h` puts the invariant `M` inside `M'` along `τ`; the typings of `t` and `t'` say that
the bodies are safe from their invariants; and the premise is the equation of the bodies. -/
theorem _root_.SSA.Designated.SC.CEqLab.fixUnifOn
    {P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hU : E.UnifOn P) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ e, h.den γ e = Tree.ret (τ e)) → P (supp γ) (postD M γ o) τ)
    (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M)
    (he : CEqLab E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab E L (.fix s t) (h.ssubst (.fix s t')) M :=
  _root_.SSA.Designated.SC.CEqLab.proof_fixUnifOn hE hW1 hU hp hk hs ht ht' hh he

/-- **The rule `fix-unif`**, of an equality with `EqSem.Unif`: nothing is asked of `h` but that it
is pure. -/
theorem _root_.SSA.Designated.SC.CEqLab.fixUnif (hU : E.Unif) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure) (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M)
    (he : CEqLab E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab.fixUnifOn hE hW1 hU hp (fun _ _ _ _ => trivial) hs ht ht' hh he

/-- **The rule `fix-unif` for names**, of an equality with `EqSem.UnifN`, for a pure `h` that
keeps the names of `M` (`CTm.KeepsNames`, `Generic/Calculus/Conc/TermPure.lean`). -/
theorem _root_.SSA.Designated.SC.CEqLab.fixUnifN (hU : E.UnifN) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab.fixUnifOn hE hW1 hU hp
    (fun γ o τ hτ x p ⟨O, hO⟩ => hk γ x (τ x) (p, o.set O) hO (hτ x)) hs ht ht' hh he

end Rules

end Ref

end SSA.Designated
