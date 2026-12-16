module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqUnif.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- "Both sides are safe" has what the rule `fix-unif` asks: each loop is safe from its
invariant. -/
theorem EqSemD16.ofSafe_unif (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (EqSemD16.ofSafe T hE hW1).Unif :=
  EqSemD16.proof_ofSafe_unif hE hW1

section Rules

variable {E : EqSemD16 T} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The rule `eq-meet`: an equation at `M` and at `M'` is one at `M ∧ M'`. -/
theorem CEqLabD16.meet {M M' : LTyRD16 T.parts Γ k} {t t' : CTmD16 T Γ l (.lab k)}
    (h : CEqLabD16 E L t t' M) (h' : CEqLabD16 E L t t' M') : CEqLabD16 E L t t' (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyRD16.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

/-- The rule `eq-∃` for label terms. -/
theorem CEqLabD16.exLab {A : S.Ty} {M : LTyRD16 T.parts (A :: Γ) k} {t t' : CTmD16 T Γ l (.lab k)}
    (h : CEqLabD16 E L.wk t.wk t'.wk M) : CEqLabD16 E L t t' M.ex :=
  CEqLabD16.proof_exLab h

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The rule `fix-unif`**, of an equality with `EqSem.UnifOn P`.  `h` is pure, so it is a map
`τ` of exits, and `P` is asked of it, with the names of the environment and the invariant `M`; the
typing of `h` puts the invariant `M` inside `M'` along `τ`; the typings of `t` and `t'` say that
the bodies are safe from their invariants; and the premise is the equation of the bodies. -/
theorem CEqLabD16.fixUnifOn
    {P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hU : E.UnifOn P) {m m' : S.LTy} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'} {s : CTmD16 T Γ l (.lab k)}
    {h : CTmD16 T Γ m' (.lab m)} {t : CTmD16 T Γ (.prod k m) (.lab m)}
    {t' : CTmD16 T Γ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ e, h.den γ e = Tree.ret (τ e)) → P (supp γ) (postDD16 M γ o) τ)
    (hs : CValidLabD16 L s K)
    (ht : CValidLabD16 (.prod K M) t M) (ht' : CValidLabD16 (.prod K M') t' M')
    (hh : CValidLabD16 M' h M)
    (he : CEqLabD16 E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabD16 E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabD16.proof_fixUnifOn hE hW1 hU hp hk hs ht ht' hh he

/-- **The rule `fix-unif`**, of an equality with `EqSem.Unif`: nothing is asked of `h` but that it
is pure. -/
theorem CEqLabD16.fixUnif (hU : E.Unif) {m m' : S.LTy} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'} {s : CTmD16 T Γ l (.lab k)}
    {h : CTmD16 T Γ m' (.lab m)} {t : CTmD16 T Γ (.prod k m) (.lab m)}
    {t' : CTmD16 T Γ (.prod k m') (.lab m')} (hp : h.Pure) (hs : CValidLabD16 L s K)
    (ht : CValidLabD16 (.prod K M) t M) (ht' : CValidLabD16 (.prod K M') t' M')
    (hh : CValidLabD16 M' h M)
    (he : CEqLabD16 E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabD16 E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabD16.fixUnifOn hE hW1 hU hp (fun _ _ _ _ => trivial) hs ht ht' hh he

/-- **The rule `fix-unif` for names**, of an equality with `EqSem.UnifN`, for a pure `h` that
keeps the names of `M` (`CTm.KeepsNames`, `Conc/TermPure.lean`). -/
theorem CEqLabD16.fixUnifN (hU : E.UnifN) {m m' : S.LTy} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'} {s : CTmD16 T Γ l (.lab k)}
    {h : CTmD16 T Γ m' (.lab m)} {t : CTmD16 T Γ (.prod k m) (.lab m)}
    {t' : CTmD16 T Γ (.prod k m') (.lab m')} (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : CValidLabD16 L s K) (ht : CValidLabD16 (.prod K M) t M)
    (ht' : CValidLabD16 (.prod K M') t' M') (hh : CValidLabD16 M' h M)
    (he : CEqLabD16 E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabD16 E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabD16.fixUnifOn hE hW1 hU hp
    (fun γ o τ hτ x p ⟨O, hO⟩ => hk γ x (τ x) (p, o.set O) hO (hτ x)) hs ht ht' hh he

end Rules

end Ref

end SSA
