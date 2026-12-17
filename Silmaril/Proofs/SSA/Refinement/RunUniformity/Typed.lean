module

public import Silmaril.SSA.Refinement.RunUniformity.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Paths.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Footprint.Thms

/-!
# Feedback for a typed square on runs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunUniformity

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

omit pure hs ht ht' hh in
theorem forget_square : Square (EqSem.pool T he hi hw hl) K M M' t t' h := by
  exact fun γ x q hx D hd hp => PoolRelR.poolRel (eq γ x q hx D hd hp)

omit pure in
private theorem exit_runs (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m')
    (map : ∀ x, h.den γ x = Tree.ret (τ x)) (sp : FunSupports (↑(supp (𝔸 := A) γ) : Set A) τ) :
    let J := Machine.namesPost (postD M γ o)
    let J' := Machine.namesPost (postD M' γ o)
    let c := (withExit s t).den γ
    let c' := (withExit s t').den γ
    UnifHypRev I.Mt T.sem J J' (supp γ) c c' τ ∧
      ∀ U y p, supp γ ⊆ U → Supports (↑U : Set A) (Tree.ret y : T.Tr (I.lab m)) →
        (y, p) ∈ J U → EquivRet I.Mt T.sem U (Tree.bind (c y) (Tree.rmap τ)) (c' (τ y)) p := by
  have sq := forget_square he hi hw hl eq
  refine ⟨(withExit_square he hi hw hl hs ht ht' hh sq γ o τ map sp).1, ?_⟩
  rintro U y p hg hy ⟨⟨O, hO⟩, hp⟩
  have id : CValidLab (.prod L M') (CTm.stoup : CTm T Γ ξ (.prod l m') (.lab (.prod l m'))) (.prod L M') :=
    SafeRel.ValidLab.stoup scPart_ret _
  have i := CEqLab.refl (E := EqSem.poolR T he hi hw hl) he hw id
  have cmp := ((i.fst.slet (CEqLab.refl he hw hs)).pair i.snd).slet eq
  have v := (cmp γ y (p, o.set O) hO U (Finset.union_subset hg (supp_of_supports_ret hy)) hp).2.2
  change EquivRet I.Mt T.sem U
    (Tree.bind ((t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ y) ((afterExit s m').den γ))
    (Tree.bind ((h.ssubst t').den γ y) ((afterExit s m').den γ)) p at v
  rw [CTm.den_ssubst_lab, Tree.bind_assoc, CTm.den_ssubst_lab, map, Tree.ret_bind] at v
  change EquivRet I.Mt T.sem U
    (Tree.bind (Tree.bind (t.den γ y) ((afterExit s m).den γ)) (Tree.rmap τ))
    (Tree.bind (t'.den γ (τ y)) ((afterExit s m').den γ)) p
  rw [Tree.bind_assoc]
  convert v using 2
  funext z
  cases z with
  | inl a =>
    change Tree.bind (Tree.bind (s.den γ a) (fun w => Tree.ret (Sum.inl w))) _ =
      Tree.bind (Tree.ret (Sum.inl a)) _
    rw [Tree.ret_bind, Tree.bind_assoc]
    simp only [Tree.ret_bind]
    rfl
  | inr b =>
    change Tree.bind (Tree.ret (Sum.inr b)) _ = Tree.bind ((h.ssubst (.snd .stoup)).den γ b) _
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind]
    erw [Tree.ret_bind, Tree.ret_bind]
    rfl

theorem feedback_stuck (γ : I.env Γ) (x : I.lab m) (q : LPart A W T.Fml) (admitX : q ∈ M.at γ x)
    (D : Finset A) (env : supp γ ∪ supp x ⊆ D) (part : supp q.1 ⊆ D) :
    let u := (CTm.fix s t).den γ x
    let v := (h.ssubst (.fix s t')).den γ x
    ShowsStuckS I.Mt T.sem (fun _ => ∅) D u v q.1 ∧ LeRet I.Mt T.sem D v u q.1 := by
  obtain ⟨τ, map, sp⟩ := pure.exists_map γ
  obtain ⟨H, step⟩ := exit_runs he hi hw hl hs ht ht' hh eq γ q.2 τ map sp
  obtain ⟨O, hO⟩ := q.2.exists_set
  have inv : (x, q.1) ∈ Machine.namesPost (postD M γ q.2) D := ⟨⟨O, by rw [hO]; exact admitX⟩, part⟩
  have dx : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)) :=
    supports_ret_of (Finset.subset_union_right.trans env)
  have dg := Finset.subset_union_left.trans env
  dsimp only
  rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop, round_loop]
  exact ⟨Pool.RunUniformity.stuck_forward H (fun a b c d e f => (step a b c d e f).1) dg dx inv,
    LeRet.unif' H (fun a b c d e f => (step a b c d e f).2) dg dx inv⟩

theorem feedback_iff_pool :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M := by
  constructor
  · intro run γ x q hx D dx dp
    exact PoolRelR.poolRel (run γ x q hx D dx dp)
  · intro old γ x q hx D dx dp
    obtain ⟨u, v, cmp, _⟩ := old γ x q hx D dx dp
    obtain ⟨stuck, rev⟩ := feedback_stuck he hi hw hl pure hs ht ht' hh eq γ x q hx D dx dp
    exact ⟨u, v, ⟨rev.valid', rev.valid, cmp.shows, stuck⟩, rev⟩

end Proofs

end SSA.Designated.Ref.RunUniformity
