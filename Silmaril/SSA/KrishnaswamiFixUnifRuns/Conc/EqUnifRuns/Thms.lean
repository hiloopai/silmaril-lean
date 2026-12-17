module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqUnifRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The names that support the body of a loop and its entry support the loop. -/
theorem _root_.SSA.Ref.supports_dagger_of {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {sc D : Finset 𝔸}
    {c : X → T.Tr (Y ⊕ X)} (hc : FunSupports (↑sc : Set 𝔸) c) (hsc : sc ⊆ D) {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) :
    Supports (↑D : Set 𝔸) (Tree.dagger c x) := fun π hπ => by
  rw [hc.dagger π (fun a ha => hπ a (Finset.mem_coe.2 (hsc (Finset.mem_coe.1 ha)))) x]
  congr 1
  exact Tree.ret_inj ((Tree.smul_ret π x).symm.trans (hx π hπ))

export _root_.SSA.Ref (supports_dagger_of)

section Rules

variable {E : EqSemRuns T} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- An equation at both entry records holds at their meet. -/
theorem _root_.SSA.SC.CEqLabRuns.meet {M M' : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLabRuns E L t t' M) (h' : CEqLabRuns E L t t' M') : CEqLabRuns E L t t' (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

/-- Hide a witness in the entry record of an equation between weakened labels. -/
theorem _root_.SSA.SC.CEqLabRuns.exLab {A : S.Ty} {M : LTyR T.parts (A :: Γ) k}
    {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLabRuns E L.wk t.wkG t'.wkG M) : CEqLabRuns E L t t' M.ex :=
  FixUnifProofs.exLab h

variable (hW1 : NomSepAlg.W1 𝔸 W)
include hW1

/-- Lift tree uniformity to label terms. Purity gives the feedback map `τ`.
The run typing of `h` transports the invariant at parts that admit a start.
The equation compares one round followed by the map with the map followed by one round. -/
theorem _root_.SSA.SC.CEqLabRuns.fixUnifOn
    {P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hU : E.UnifOn P) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ e, h.den γ e = Tree.ret (τ e)) → P (supp γ) (postD M γ o) τ)
    (hs : (scRuns T).ValidLab L s K)
    (ht : (scRuns T).ValidLab (.prod K M) t M) (ht' : (scRuns T).ValidLab (.prod K M') t' M')
    (hh : (scRuns T).ValidLab M' h M)
    (he : CEqLabRuns E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRuns E L (.fix s t) (h.ssubst (.fix s t')) M :=
  FixUnifProofs.fixUnifOn hW1 hU hp hk hs ht ht' hh he

/-- For a semantics satisfying `Unif`, the feedback map needs purity and a run typing.
There is no name-retention premise. -/
theorem _root_.SSA.SC.CEqLabRuns.fixUnif (hU : E.Unif) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure) (hs : (scRuns T).ValidLab L s K)
    (ht : (scRuns T).ValidLab (.prod K M) t M) (ht' : (scRuns T).ValidLab (.prod K M') t' M')
    (hh : (scRuns T).ValidLab M' h M)
    (he : CEqLabRuns E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRuns E L (.fix s t) (h.ssubst (.fix s t')) M :=
  _root_.SSA.SC.CEqLabRuns.fixUnifOn hW1 hU hp (fun _ _ _ _ => trivial) hs ht ht' hh he

/-- Apply name-preserving uniformity to a pure, run-typed label term
that keeps the names of entries in `M`. -/
theorem _root_.SSA.SC.CEqLabRuns.fixUnifN (hU : E.UnifN) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : (scRuns T).ValidLab L s K) (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (he : CEqLabRuns E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRuns E L (.fix s t) (h.ssubst (.fix s t')) M :=
  _root_.SSA.SC.CEqLabRuns.fixUnifOn hW1 hU hp
    (fun γ o τ hτ x p ⟨O, hO⟩ => hk γ x (τ x) (p, o.set O) hO (hτ x)) hs ht ht' hh he

end Rules

end SSA.Designated.Ref

namespace SSA.Designated.SC.CEqLabRuns
export _root_.SSA.SC.CEqLabRuns (meet exLab fixUnifOn fixUnif fixUnifN)
end SSA.Designated.SC.CEqLabRuns
