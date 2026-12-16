module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqUnif.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqUnif.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- "Both sides are safe" has what the rule `fix-unif` asks: each loop is safe from its
invariant. -/
theorem EqSemRev.ofSafe_unif (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (EqSemRev.ofSafe T hE hW1).Unif :=
  EqSemRev.proof_ofSafe_unif hE hW1

section Rules

variable {E : EqSemRev T} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- The rule `eq-meet`: an equation at `M` and at `M'` is one at `M ∧ M'`. -/
theorem CEqLabRev.meet {M M' : LTyR T.parts Γ k} {t t' : CTm T Γ l (.lab k)}
    (h : CEqLabRev E L t t' M) (h' : CEqLabRev E L t t' M') : CEqLabRev E L t t' (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

/-- The rule `eq-∃` for label terms. -/
theorem CEqLabRev.exLab {A : S.Ty} {M : LTyR T.parts (A :: Γ) k} {t t' : CTm T Γ l (.lab k)}
    (h : CEqLabRev E L.wk t.wk t'.wk M) : CEqLabRev E L t t' M.ex :=
  CEqLabRev.proof_exLab h

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The rule `fix-unif`**, of an equality with `EqSem.Unif`.  `h` is pure, so it is a map `τ` of
exits; the typing of `h` puts the invariant `M` inside `M'` along `τ`; the typings of `t` and `t'`
say that the bodies are safe from their invariants; and the premise is the equation of the
bodies. -/
theorem CEqLabRev.fixUnif (hU : E.Unif) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ l (.lab k)}
    {h : CTm T Γ m' (.lab m)} {t : CTm T Γ (.prod k m) (.lab m)}
    {t' : CTm T Γ (.prod k m') (.lab m')} (hp : h.Pure) (hs : CValidLabRev L s K)
    (ht : CValidLabRev (.prod K M) t M) (ht' : CValidLabRev (.prod K M') t' M')
    (hh : CValidLabRev M' h M)
    (he : CEqLabRev E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRev E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabRev.proof_fixUnif hE hW1 hU hp hs ht ht' hh he

end Rules

end Ref

end SSA
