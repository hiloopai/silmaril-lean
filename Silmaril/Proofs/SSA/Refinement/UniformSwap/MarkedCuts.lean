module

public import Silmaril.SSA.Refinement.UniformSwap.MarkedCuts.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Typed

/-!
# All five observations of typed feedback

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

theorem feedback_of_exitCuts (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    (points : MarkedCuts M (withExit s t) h) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M := by
  apply (RunUniformity.feedback_iff_pool he hi hw hl pure hs ht ht' hh eq).mpr
  have old := RunUniformity.forget_square he hi hw hl eq
  apply (feedback_iff_infinite he hi hw hl pure hs ht ht' hh old).mpr
  intro γ x q hx D env _
  constructor
  · intro E act U z i V opt sub st _ fit e yes
    exact (feedback_divAt he hi hw hl pure hs ht ht' hh old hf hx (env.trans sub) st fit).mp yes
  · intro E act U z i V opt sub st _ fit yes
    obtain ⟨τ, map, sp⟩ := pure.exists_map γ
    have H := typed_square he hi hw hl hs ht ht' hh old γ q.2 τ map sp
    obtain ⟨O, hO⟩ := q.2.exists_set
    have entry : (x, q.1) ∈ postD M γ q.2 := ⟨O, by rw [hO]; exact hx⟩
    rw [round_loop] at fit yes
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop]
    exact Pool.UniformSwap.infs_of_checkpoints H (points γ q.2 τ map) (env.trans sub) entry st fit yes

omit he hi hw hl pure hs ht ht' hh eq in
theorem identity_valid (K : LTyR T.parts Γ k) :
    CValidLab K (CTm.stoup : CTm T Γ ξ k (.lab k)) K := by
  intro γ x q hq D hD _
  obtain ⟨O, ho⟩ := q.2.exists_set
  exact Machine.safeD_retRev (supports_ret_of (Finset.subset_union_right.trans hD)) ⟨O, by rw [ho]; exact hq⟩

omit he hi hw hl pure hs ht ht' hh eq in
theorem identity_round (t : CTm T Γ ξ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (withExit .stoup t).den γ = t.den γ := by
  let i : CTm T Γ ξ k (.lab k) := .stoup
  funext x
  change Tree.bind (t.den γ x) ((afterExit i m).den γ) = _
  have back : (afterExit i m).den γ = Tree.ret := by
    funext z
    cases z with
    | inl y => exact Tree.ret_bind _ _
    | inr a => rfl
  rw [back, Tree.bind_ret]

omit pure ht ht' hh eq in
/-- Postcompose a feedback equation by the common, possibly effectful exit. -/
theorem feedback_after_identity
    (unif : CEqLab (EqSem.poolR T he hi hw hl) K (.fix .stoup t) (h.ssubst (.fix .stoup t')) M) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M := by
  let i : CTm T Γ ξ k (.lab k) := .stoup
  change CEqLab _ K (.fix i t) (h.ssubst (.fix i t')) M at unif
  have both := (CEqLab.refl he hw hs).slet unif
  intro γ x q hx D env part
  have ok := both γ x q hx D env part
  change RelAt _ _ _ _ (Tree.bind ((CTm.fix i t).den γ x) (s.den γ))
    (Tree.bind ((h.ssubst (.fix i t')).den γ x) (s.den γ)) _ at ok
  rw [CTm.den_ssubst_lab, Tree.bind_assoc] at ok
  have left : (CTm.fix i t).den γ x = Tree.dagger (t.den γ) x := Tree.bind_ret _
  have right : ∀ y, (CTm.fix i t').den γ y = Tree.dagger (t'.den γ) y := fun _ => Tree.bind_ret _
  simp only [left, right] at ok
  rw [CTm.den_ssubst_lab]
  exact ok

theorem feedback_of_markedCuts (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ I.lab m'))
    (points : MarkedCuts M t h) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M := by
  let i : CTm T Γ ξ k (.lab k) := .stoup
  have vi : CValidLab K i K := identity_valid K
  have ip : MarkedCuts M (withExit i t) h := by
    intro γ o τ map
    have same := identity_round t γ
    rw [same]
    exact points γ o τ map
  have unif := feedback_of_exitCuts he hi hw hl pure vi ht ht' hh eq hf ip
  exact feedback_after_identity he hi hw hl hs unif

omit hs in
theorem not_markedCuts_iff :
    ¬ MarkedCuts M t h ↔ ∃ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ x, h.den γ x = Tree.ret (τ x)) ∧
        Pool.UniformSwap.RecurringOverlap I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ := by
  have test (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m')
      (map : ∀ x, h.den γ x = Tree.ret (τ x)) :
      ¬ Pool.UniformSwap.Checkpoints I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ ↔
        Pool.UniformSwap.RecurringOverlap I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ := by
    obtain ⟨τ', map', sp⟩ := pure.exists_map γ
    have e : τ' = τ := funext fun x => Tree.ret_inj ((map' x).symm.trans (map x))
    subst τ'
    have old := RunUniformity.forget_square he hi hw hl eq
    have H := typed_square he hi hw hl (identity_valid K) ht ht' hh old γ o τ map sp
    rw [identity_round, identity_round] at H
    exact Pool.UniformSwap.not_checkpoints_iff_overlap H
  constructor
  · intro fail
    unfold MarkedCuts at fail
    push Not at fail
    obtain ⟨γ, o, τ, map, no⟩ := fail
    exact ⟨γ, o, τ, map, (test γ o τ map).mp no⟩
  · rintro ⟨γ, o, τ, map, overlap⟩ ok
    exact (test γ o τ map).mpr overlap (ok γ o τ map)

end Proofs

end SSA.Designated.Ref.UniformSwap
