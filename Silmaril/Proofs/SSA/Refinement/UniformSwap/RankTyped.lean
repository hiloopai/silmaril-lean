module

public import Silmaril.SSA.Refinement.UniformSwap.RankTyped.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.MarkedCuts

/-!
# Adding the common exit to ranked feedback

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.poolR T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

namespace Proofs

omit hs in
theorem not_bodyRank_iff_gap : ¬ BodyRank M t t' h ↔ BodyGap M t t' h := by
  have body (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m')
      (map : ∀ x, h.den γ x = Tree.ret (τ x)) :
      ¬ Pool.UniformSwap.RoundRank I.Mt T.sem (Machine.namesPost (postD M γ o)) (supp γ) (t.den γ) (t'.den γ) τ ↔
        Pool.UniformSwap.RoundGap I.Mt T.sem (Machine.namesPost (postD M γ o)) (supp γ) (t.den γ) (t'.den γ) τ := by
    obtain ⟨τ', map', sp⟩ := pure.exists_map γ
    have e : τ' = τ := funext fun x => Tree.ret_inj ((map' x).symm.trans (map x))
    subst τ'
    have old := RunUniformity.forget_square he hi hw hl eq
    have H := typed_square he hi hw hl (identity_valid K) ht ht' hh old γ o τ map sp
    rw [identity_round, identity_round] at H
    exact Pool.UniformSwap.not_roundRank_iff_gap H
  constructor
  · intro fail
    unfold BodyRank at fail
    push Not at fail
    obtain ⟨γ, o, τ, map, no⟩ := fail
    exact ⟨γ, o, τ, map, (body γ o τ map).mp no⟩
  · rintro ⟨γ, o, τ, map, no⟩ ok
    exact (body γ o τ map).mpr no (ok γ o τ map)

theorem feedback_of_bodyRank (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ I.lab m'))
    (rank : BodyRank M t t' h) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M := by
  let i : CTm T Γ ξ k (.lab k) := .stoup
  have vi : CValidLab K i K := identity_valid K
  apply feedback_after_identity he hi hw hl hs
  apply (RunUniformity.feedback_iff_pool he hi hw hl pure vi ht ht' hh eq).mpr
  have old := RunUniformity.forget_square he hi hw hl eq
  apply (feedback_iff_infinite he hi hw hl pure vi ht ht' hh old).mpr
  intro γ x q hx D env _
  constructor
  · intro E act U z j V opt sub st _ fit e yes
    exact (feedback_divAt he hi hw hl pure vi ht ht' hh old hf hx (env.trans sub) st fit).mp yes
  · intro E act U z j V opt sub st _ fit yes
    obtain ⟨τ, map, sp⟩ := pure.exists_map γ
    have H := typed_square he hi hw hl vi ht ht' hh old γ q.2 τ map sp
    obtain ⟨O, hO⟩ := q.2.exists_set
    have entry : (x, q.1) ∈ postD M γ q.2 := ⟨O, by rw [hO]; exact hx⟩
    rw [round_loop] at fit yes
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop]
    have cmp := rank γ q.2 τ map
    rw [← identity_round t γ, ← identity_round t' γ] at cmp
    exact Pool.UniformSwap.infs_of_roundRank H.toUnifHypRev cmp (env.trans sub) ⟨entry, st.part⟩ st fit yes

end Proofs

end SSA.Designated.Ref.UniformSwap
