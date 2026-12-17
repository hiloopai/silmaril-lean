module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Labels.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.MarkedCuts

/-!
# Extending uniformity through a common exit

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `952a19cc2f180390b1094bccffd6788e76e9a6da`.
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

namespace Proofs

include he hi hw hl in
theorem feedback_of_not_recurs (hp : h.Pure) (hs : (scRuns T).ValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ I.lab m'))
    (no : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'), (∀ a, h.den γ a = Tree.ret (τ a)) →
      ¬ Pool.UniformSwap.Contact.Recurs I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ) :
    PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M := by
  let i : CTm T Γ ξ k (.lab k) := .stoup
  have vi : CValidLab K i K := identity_valid K
  -- Recover the old typing fields only. The equation itself is
  -- semantic and has no premise about its derivation.
  let R := EqSem.poolR T he hi hw hl
  have id := CEqLab.refl (E := R) he hw (identity_valid (ξ := ξ) (.prod K M'))
  have ch := CEqLab.refl (E := R) he hw hh
  have snd : CEqLab R (.prod K M') (h.ssubst (.snd .stoup)) (h.ssubst (.snd .stoup)) M := by
    intro γ x q hx D e p
    rw [CTm.den_ssubst]
    exact (id.snd.slet ch) γ x q hx D e p
  have l := (id.fst.pair snd).slet (CEqLab.refl he hw ht)
  have r := (CEqLab.refl he hw ht').slet ch
  have eq : UniformDer.Square R K M M' t t' h := fun γ x q hx D e p =>
    ⟨by rw [CTm.den_ssubst]; exact (l γ x q hx D e p).1,
      by rw [CTm.den_ssubst]; exact (r γ x q hx D e p).1, (sq γ x q hx D e p).2.2⟩
  have old := RunUniformity.forget_square he hi hw hl eq
  have loop : CEqLab R K (.fix i t) (h.ssubst (.fix i t')) M := by
    apply (RunUniformity.feedback_iff_pool he hi hw hl hp vi ht ht' hh eq).mpr
    apply (feedback_iff_infinite he hi hw hl hp vi ht ht' hh old).mpr
    intro γ x q hx D env _
    constructor
    · intro E act U z j V opt sub st _ fit a yes
      exact (feedback_divAt he hi hw hl hp vi ht ht' hh old hf hx (env.trans sub) st fit).mp yes
    · intro E act U z j V opt sub st _ fit yes
      apply feedback_infs_of_not_recurs he hi hw hl hp _ _ _ sq hx (no γ q.2) (env.trans sub) st fit yes
      · exact fun a b c d e f g => (ht a b c d e f g).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      · exact fun a b c d e f g => (ht' a b c d e f g).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      · exact fun a b c d e f g => (hh a b c d e f g).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  -- Congruence on runs needs only run validity of the exit.
  have current : CEqLabRuns (EqSemRuns.pool T he hi hw hl) K (.fix i t) (h.ssubst (.fix i t')) M := by
    intro γ x q hx D env part
    obtain ⟨u, v, cmp⟩ := loop γ x q hx D env part
    exact ⟨u.validRuns (fun _ _ h => monotone_namesPost _ h) (fun _ _ _ => subset_rfl),
      v.validRuns (fun _ _ h => monotone_namesPost _ h) (fun _ _ _ => subset_rfl), cmp⟩
  have both := (CEqLabRuns.refl hw hs).slet current
  intro γ x q hx D env part
  have ok := both γ x q hx D env part
  change RelAtRuns _ _ _ _ (Tree.bind ((CTm.fix i t).den γ x) (s.den γ))
    (Tree.bind ((h.ssubst (.fix i t')).den γ x) (s.den γ)) _ at ok
  rw [CTm.den_ssubst_lab, Tree.bind_assoc] at ok
  have left : (CTm.fix i t).den γ x = Tree.dagger (t.den γ) x := Tree.bind_ret _
  have right : ∀ y, (CTm.fix i t').den γ y = Tree.dagger (t'.den γ) y := fun _ => Tree.bind_ret _
  simp only [left, right] at ok
  rw [CTm.den_ssubst_lab]
  exact ok

end Proofs
end SSA.Designated.Ref.UniformSwap
