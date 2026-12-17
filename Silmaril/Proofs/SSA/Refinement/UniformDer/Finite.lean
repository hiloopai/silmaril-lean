module

public import Silmaril.SSA.Refinement.UniformDer.Finite.Defs
public import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms

/-!
# Finite and reverse comparisons after exit substitution

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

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

include he hw in
private theorem afterEq {E : EqSem T} (hs : CValidLab L s K) :
    CEqLab E (.prod L M) (afterExit s m) (afterExit s m) (.prod K M) := by
  have id : CValidLab (.prod L M) (CTm.stoup : CTm T Γ ξ (.prod l m) (.lab (.prod l m))) (.prod L M) := by
    intro γ x q hq D hD _
    obtain ⟨O, ho⟩ := q.2.exists_set
    exact Machine.safeD_retRev (supports_ret_of (Finset.subset_union_right.trans hD)) ⟨O, by rw [ho]; exact hq⟩
  have i := CEqLab.refl (E := E) he hw id
  exact (i.fst.slet (CEqLab.refl he hw hs)).pair i.snd

theorem round_loop (γ : I.env Γ) (x : I.lab m) :
    (CTm.fix s t).den γ x = Tree.dagger ((withExit s t).den γ) x := by
  change Tree.bind (Tree.dagger (t.den γ) x) (s.den γ) = _
  rw [Tree.dagger_bind]
  congr 1
  funext y
  change _ = Tree.bind (t.den γ y) ((afterExit s m).den γ)
  congr 1
  funext u
  cases u <;> rfl

variable {γ : I.env Γ} {τ : I.lab m → I.lab m'}

private theorem move_map (map : ∀ x, h.den γ x = Tree.ret (τ x)) (x : I.lab m) :
    Tree.bind ((t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ x)
      ((afterExit s m').den γ) = Tree.bind ((withExit s t).den γ x) (Tree.rmap τ) := by
  rw [CTm.den_ssubst_lab, Tree.bind_assoc]
  change _ = Tree.bind (Tree.bind (t.den γ x) ((afterExit s m).den γ)) (Tree.rmap τ)
  rw [Tree.bind_assoc]
  congr 1
  funext y
  cases y with
  | inl a =>
    change Tree.bind (Tree.ret (Sum.inl a)) _ =
      Tree.bind (Tree.bind (s.den γ a) (fun z => Tree.ret (Sum.inl z))) _
    rw [Tree.ret_bind, Tree.bind_assoc]
    simp only [Tree.ret_bind]
    rfl
  | inr b =>
    change Tree.bind ((h.ssubst (.snd .stoup)).den γ b) _ = Tree.bind (Tree.ret (Sum.inr b)) _
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind]
    erw [Tree.ret_bind, Tree.ret_bind]
    rfl

include he hw in
private theorem round_safe (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    {o : Obs} {D : Finset A} {x : I.lab m} {p : Part A W T.Fml} (hg : supp γ ⊆ D)
    (hx : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)))
    (hm : (x, p) ∈ Machine.namesPost (postD M γ o) D) :
    I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (Machine.namesPost (postD M γ o) D))
      (fun _ => ∅) D ((withExit s t).den γ x) p := by
  obtain ⟨⟨O, hO⟩, hp⟩ := hm
  have r := (afterEq (E := EqSem.ofSafe T he hw) he hw hs).slet (CEqLab.refl he hw ht)
  have v := (r.left γ x (p, o.set O) hO D
    (Finset.union_subset hg (supp_of_supports_ret hx)) hp).names he hw hg hp
  rw [postD_set] at v
  exact v.conseq (by rintro _ ⟨_ | _, _⟩ hy; exact trivial; exact hy) (fun _ => subset_rfl)

include he hi hw hl in
theorem withExit_square (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h)
    (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m')
    (map : ∀ x, h.den γ x = Tree.ret (τ x)) (mapSupp : FunSupports (↑(supp (𝔸 := A) γ) : Set A) τ) :
    let J := Machine.namesPost (postD M γ o)
    let J' := Machine.namesPost (postD M' γ o)
    let c := (withExit s t).den γ
    let c' := (withExit s t').den γ
    UnifHypRev I.Mt T.sem J J' (supp γ) c c' τ ∧
      ∀ U y p, supp γ ⊆ U → Supports (↑U : Set A) (Tree.ret y : T.Tr (I.lab m)) →
        (y, p) ∈ J U → EquivRev I.Mt T.sem U (Tree.bind (c y) (Tree.rmap τ)) (c' (τ y)) p := by
  let J := Machine.namesPost (postD M γ o)
  let J' := Machine.namesPost (postD M' γ o)
  have toJ : ∀ U y p, (y, p) ∈ J U → (τ y, p) ∈ J' U := by
    rintro U y p ⟨⟨O, hO⟩, hp⟩
    have r := hh γ y (p, o.set O) hO ((supp γ ∪ supp y) ∪ supp p)
      Finset.subset_union_left Finset.subset_union_right
    unfold SC.SafeAt at r
    rw [map, postD_set] at r
    exact ⟨r.unfold.ret _ rfl, hp⟩
  have H : UnifHypRev I.Mt T.sem J J' (supp γ) ((withExit s t).den γ) ((withExit s t').den γ) τ :=
    { hW := hw
      hM := Model.mt_persAct hl hw
      hE := Model.mt_equivariant he
      hI := Model.mt_noInvent hi hw
      hsem := T.sem_smul
      hJ := fun _ _ h _ a => ⟨a.1, a.2.trans h⟩
      hJ' := fun _ _ h _ a => ⟨a.1, a.2.trans h⟩
      hcs := (withExit s t).funSupports_den γ
      hcs' := (withExit s t').funSupports_den γ
      hτs := mapSupp
      hc := fun _ _ _ => round_safe he hw hs ht
      hc' := fun _ _ _ => round_safe he hw hs ht'
      hτJ := toJ }
  have body (U : Finset A) (y : I.lab m) (p : Part A W T.Fml) (hg : supp γ ⊆ U)
      (hy : Supports (↑U : Set A) (Tree.ret y : T.Tr (I.lab m))) (hm : (y, p) ∈ J U) :
      EquivRev I.Mt T.sem U (Tree.bind ((withExit s t).den γ y) (Tree.rmap τ))
        ((withExit s t').den γ (τ y)) p := by
    obtain ⟨⟨O, hO⟩, hp⟩ := hm
    have cmp := (afterEq he hw hs).slet eq
    have v := (cmp γ y (p, o.set O) hO U (Finset.union_subset hg (supp_of_supports_ret hy)) hp).2.2
    change EquivRev I.Mt T.sem U
      (Tree.bind ((t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ y) ((afterExit s m').den γ))
      (Tree.bind ((h.ssubst t').den γ y) ((afterExit s m').den γ)) p at v
    rw [move_map map, CTm.den_ssubst_lab, map, Tree.ret_bind] at v
    exact v
  exact ⟨H, body⟩

include he hi hw hl in
theorem feedback_partial (pure : h.Pure) (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h)
    (γ : I.env Γ) (x : I.lab m) (q : LPart A W T.Fml) (had : q ∈ M.at γ x)
    (D : Finset A) (env : supp γ ∪ supp x ⊆ D) (part : supp q.1 ⊆ D) :
    let u := (CTm.fix s t).den γ x
    let v := (h.ssubst (.fix s t')).den γ x
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D u v q.1 ∧ Pool.LeRev I.Mt T.sem D v u q.1 := by
  obtain ⟨τ, map, mapSupp⟩ := pure.exists_map γ
  let J := Machine.namesPost (postD M γ q.2)
  obtain ⟨H, body⟩ := withExit_square he hi hw hl hs ht ht' hh eq γ q.2 τ map mapSupp
  obtain ⟨O, hO⟩ := q.2.exists_set
  have inv : (x, q.1) ∈ J D := ⟨⟨O, by rw [hO]; exact had⟩, part⟩
  have hx : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)) :=
    supports_ret_of (Finset.subset_union_right.trans env)
  have hg := Finset.subset_union_left.trans env
  dsimp only
  rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop, round_loop]
  exact ⟨showsFin_unifRev H (fun a b c d e f => (body a b c d e f).1) hg hx inv,
    LeRev.unif' H (fun a b c d e f => (body a b c d e f).2) hg hx inv⟩

include he hi hw hl in
theorem feedback_iff_infinite (pure : h.Pure) (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h) :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      ∀ γ x, ∀ q ∈ M.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
        Pool.ShowsInfS I.Mt T.sem (fun _ => ∅) D
          ((CTm.fix s t).den γ x) ((h.ssubst (.fix s t')).den γ x) q.1 := by
  constructor
  · intro r γ x q a D env part
    have v := (r γ x q a D env part).2.2.1.shows
    exact ⟨v.divAt, v.infs⟩
  · intro inf γ x q a D env part
    obtain ⟨fin, rev⟩ := feedback_partial he hi hw hl pure hs ht ht' hh eq γ x q a D env part
    have v := inf γ x q a D env part
    have left := (CEqLab.refl (E := EqSem.pool T he hi hw hl) he hw hs).fix (CEqLab.refl he hw ht)
    have right := unfolding he hw hs ht' eq
    exact ⟨(left γ x q a D env part).1, (right γ x q a D env part).1,
      ⟨rev.safe', rev.safe, ⟨fin.ends, fin.covers, v.divAt, v.infs⟩⟩, rev⟩

end Proofs

end SSA.Designated.Ref.UniformDer
