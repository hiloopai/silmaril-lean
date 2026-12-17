module

public import Silmaril.SSA.LoopConversion.Alternatives.Defs
import Silmaril.Proofs.SSA.LoopConversion.Backup
import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms

/-! Keep the chosen alternative in a tag until the entry is restored. -/

public section
namespace SSA.LoopConversion.Labels.Proofs
open Nom Designated.SC Designated.Ref
open scoped ProdAlg
noncomputable section

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {k m z z' : S.LTy} {U : S.Ty}

private def tag (b : Bool) : CTm T (U :: Γ) ξ.c (.prod (.arr U) (.arr U)) .reg :=
  .app (if b then .fst .stoup else .snd .stoup) (.var .z)

private def plain : CTm T (U :: Γ) ξ.c (.arr U) .reg :=
  .app .stoup (.var .z)

private theorem tag_den (b : Bool) (γ : I.env Γ) (x : I.ty U) :
    (tag (T := T) (ξ := ξ) b).den (γ, x) = Tree.ret (if b then .inl x else .inr x) := by
  cases b <;> simp only [tag, Bool.false_eq_true, ↓reduceIte, CTm.den] <;> lg_simp <;> rw [val_var_z]

private theorem plain_den (γ : I.env Γ) (x : I.ty U) :
    (plain (T := T) (ξ := ξ)).den (γ, x) = Tree.ret x := by
  simp only [plain, CTm.den]
  lg_simp
  rw [val_var_z]

theorem choose_den (h g : CTm T Γ ξ m (.lab (.arr U))) (γ : I.env Γ) (x : I.ty U) :
    (choose h g).den γ x =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) (I.flipS.pick (h.den γ x) (g.den γ x)) := by
  change Tree.bind ((CTm.choice (tag true) (tag false)).den (γ, x)) ((h.pair g).den γ) = _
  rw [CTm.den_choice, tag_den, tag_den, Tree.bind_assoc]
  congr 1
  funext b
  rcases I.flipS_cases b with rfl | rfl <;>
    simp only [Machine.Sched.pick_l, Machine.Sched.pick_r, Tree.ret_bind] <;> rfl

section Outcomes

variable {h g : CTm T Γ ξ m (.lab (.arr U))}

theorem choose_total {M : LTyR T.parts Γ m} {J : LTyR T.parts Γ (.arr U)}
    (vh : CValidLabT M h J) (vg : CValidLabT M g J) : CValidLabT M (choose h g) J := by
  intro γ x q hq D hd hp n O hn
  have known := (((choose h g).funSupports_den γ).apply x).mono (Finset.coe_subset.mpr hd)
  rw [choose_den, I.flipS.thrF_op_bind] at known ⊢
  apply Machine.safeDTot_baseRev known
  intro f w hj
  obtain ⟨s, step, hs⟩ := I.flipS.step_nonempty w
  refine ⟨by rw [step]; exact Option.some_ne_none _, fun _ bad => ?_, ?_⟩
  · exact hs.ne_empty (Option.some.inj (step.symm.trans bad))
  rintro B b w' ⟨_, st, hm, hb, _⟩ _
  obtain ⟨rfl, rfl, side⟩ := I.flipS.mem_inv st hm hb
  refine ⟨_, hj, ?_⟩
  have inc : D ⊆ D ∪ supp w' ∪ supp (b, w') := Finset.subset_union_left.trans Finset.subset_union_left
  rcases side with rfl | rfl
  · rw [I.flipS.pick_l]
    exact vh γ x q hq _ (hd.trans inc) (hp.trans inc) n O hn
  · rw [I.flipS.pick_r]
    exact vg γ x q hq _ (hd.trans inc) (hp.trans inc) n O hn

private theorem choose_base (γ : I.env Γ) (x : I.ty U) :
    base (choose h g) γ x = Tree.node I.flipS.ch (I.flipS.pick (base h γ x) (base g γ x)) := by
  unfold base
  rw [choose_den, I.flipS.thrF_op_bind, Tree.exits_node]
  exact congrArg (Tree.node I.flipS.ch) (funext (I.flipS.pick_map Tree.exits _ _))

theorem choose_private (ph : Private h) (pg : Private g) : Private (choose h g) := by
  refine ⟨⟨⟨ph.1, pg.1⟩, ?_⟩, fun γ x => ?_⟩
  · exact ⟨trivial, trivial⟩
  rw [choose_base]
  have stable : StableAct I.Mt I.flipS.ch := by
    refine ⟨I.flipS.localAct, ?_⟩
    intro _ _ _ _ _ st hb hs
    obtain ⟨rfl, rfl, _⟩ := I.flipS.mem_inv st hb hs
    exact ⟨rfl, fun _ fit => fit⟩
  refine Machine.Acts.node_intro stable fun b => ?_
  rcases I.flipS_cases b with rfl | rfl
  · rw [I.flipS.pick_l]
    exact ph.2 γ x
  · rw [I.flipS.pick_r]
    exact pg.2 γ x

theorem choose_exits (γ : I.env Γ) (x : I.ty U) (w : W) (D : Finset A) (y : I.lab m) (v : W) :
    I.Mt.Exits (base (choose h g) γ x) w D y v ↔
      I.Mt.Exits (base h γ x) w D y v ∨ I.Mt.Exits (base g γ x) w D y v := by
  have hs := Tree.supports_exits (((choose h g).funSupports_den γ).apply x)
  change Supports _ (base (choose h g) γ x) at hs
  rw [choose_base] at hs
  rw [choose_base, Machine.exits_node_iff]
  constructor
  · rintro ⟨F, b, _, G, ⟨_, st, hm, hs, _⟩, _, ex, eq⟩
    obtain ⟨rfl, rfl, side⟩ := I.flipS.mem_inv st hm hs
    rw [Finset.empty_union] at eq
    subst G
    rcases side with rfl | rfl
    · exact .inl (by rwa [I.flipS.pick_l] at ex)
    · exact .inr (by rwa [I.flipS.pick_r] at ex)
  · rintro (ex | ex)
    · exact ⟨∅, I.flipS.l, w, D, ⟨_, I.flipS.step_eq w, .inl rfl, Finset.empty_subset _, by simp⟩,
        ⟨_, hs, Finset.disjoint_empty_left _⟩, by rwa [I.flipS.pick_l], by simp⟩
    · exact ⟨∅, I.flipS.r, w, D, ⟨_, I.flipS.step_eq w, .inr rfl, Finset.empty_subset _, by simp⟩,
        ⟨_, hs, Finset.disjoint_empty_left _⟩, by rwa [I.flipS.pick_r], by simp⟩
end Outcomes

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

local notation "𝓡" => PoolOrders.SC.EqSem.pool T he hi hw hl

private theorem identity (M : LTyR T.parts Γ m) : CEqLab (ξ := ξ) 𝓡 M .stoup .stoup M :=
  CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret M)

include he hi hw hl h0
private theorem tag_laws (J : LTyR T.parts Γ (.arr U)) :
    CValidLab (ξ := ξ) (.prod J J) tags J ∧
    Ordered (ξ := ξ) J (.fst .stoup) tags ∧ Ordered (ξ := ξ) J (.snd .stoup) tags ∧
    CEqLab (ξ := ξ) 𝓡 J (choose .stoup .stoup) .stoup J := by
  cases J with
  | arr _ P φ =>
    let J : LTyR T.parts Γ (.arr U) := .arr U P φ
    have vt (b : Bool) : CValidReg (ξ := ξ.c) (LTyR.prod J J).wk (tag (ξ := ξ) b) P := by
      rintro ⟨γ, x⟩ q hq D hd hp
      have hn := supports_denD (tag (T := T) (ξ := ξ) b) (γ, x) hd
      unfold SafeAt
      rw [postD_wk, tag_den]
      rw [tag_den] at hn
      apply Machine.safeD_retRev hn
      obtain ⟨O, ho⟩ := q.2.exists_set
      refine ⟨O, ?_⟩
      rw [ho]
      cases b <;> exact hq
    have vc := cValidReg_choice_iff.mpr ⟨vt true, vt false⟩
    have vs : CValidLab (ξ := ξ) (.prod J J) tags J :=
      (CEqLab.lam φ (CEqReg.refl (E := 𝓡) he hw vc)).left
    have ord (b : Bool) : Ordered (ξ := ξ) J (if b then .fst .stoup else .snd .stoup) tags := by
      have r : PoolLeAtR (tag (ξ := ξ) b) (.choice (tag (ξ := ξ) true) (tag (ξ := ξ) false)) P := by
        cases b
        · exact poolLeAtR_choice_right he hi hw h0 _ (vt false)
        · exact poolLeAtR_choice_left he hi hw h0 (vt true) _
      intro γ x q hq D hx hp
      have l := r.leR (vt b) vc (γ, x) q hq D (by rwa [supp_prod]) hp
      rw [tag_den] at l
      cases b <;> exact l
    refine ⟨vs, ord true, ord false, ?_⟩
    have sid := identity (ξ := ξ) he hi hw hl J
    have v : CValidReg J.wk (plain (ξ := ξ)) P := by
      rintro ⟨γ, x⟩ q hq D hd hp
      unfold SafeAt
      rw [postD_wk, plain_den]
      exact sid.left γ x q hq D (by rwa [supp_prod] at hd) hp
    have eq := (ceqReg_poolR_le_iff' he hi hw h0 hl).mpr
      ⟨v, v, fun γ q hq D hx hp => (CEqReg.refl (E := 𝓡) he hw v γ q hq D hx hp).2.2.1⟩
    intro γ x q hq D hx hp
    have rr := eq (γ, x) q hq D (by rwa [supp_prod]) hp
    rw [CTm.den_choice, plain_den] at rr
    rw [choose_den]
    exact rr

variable {J : LTyR T.parts Γ (.arr U)} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {h g : CTm T Γ ξ k (.lab (.arr U))}

-- Literal distribution of a continuation over the branch, followed by two
-- branch comparisons. The order never needs to choose a branch uniformly.
private theorem after_choice {q : CTm T Γ ξ m (.lab k)} {b c : CTm T Γ ξ m (.lab (.arr U))}
    (f : CEqLab 𝓡 M (h.ssubst q) b J) (s : CEqLab 𝓡 M (g.ssubst q) c J) :
    CEqLab 𝓡 M ((choose h g).ssubst q) (choose b c) J := by
  have tagEq := CEqLab.refl (E := 𝓡) he hw (tag_laws (ξ := ξ) he hi hw hl h0 J).1
  have join := (f.pair s).slet tagEq
  intro γ x w hs D hx hp
  have e := join γ x w hs D hx hp
  change RelAt 𝓡 M γ D ((choose (h.ssubst q) (g.ssubst q)).den γ x) _ w at e
  rw [choose_den, CTm.den_ssubst_lab, CTm.den_ssubst_lab] at e
  rw [CTm.den_ssubst_lab, choose_den, Tree.bind_assoc]
  have eq : (fun v => Tree.bind (I.flipS.pick (h.den γ x) (g.den γ x) v) (q.den γ)) =
      I.flipS.pick (Tree.bind (h.den γ x) (q.den γ)) (Tree.bind (g.den γ x) (q.den γ)) := by
    exact funext fun v => I.flipS.pick_map (Tree.bind · (q.den γ)) _ _ v
  rw [eq]
  exact e

theorem branches (vh : CValidLab K h J) (vg : CValidLab K g J) :
    Ordered J h (choose h g) ∧ Ordered J g (choose h g) := by
  obtain ⟨vt, ol, or, _⟩ := tag_laws (ξ := ξ) he hi hw hl h0 J
  have i := identity (ξ := ξ) he hi hw hl (.prod J J)
  have cont := (CEqLab.refl (E := 𝓡) he hw vh).pair (CEqLab.refl he hw vg)
  have extend {c : CTm T Γ ξ (.prod (.arr U) (.arr U)) (.lab (.arr U))}
      (vc : CValidLab (.prod J J) c J) (ord : Ordered J c tags) :
      Ordered J (c.ssubst (.pair h g)) (choose h g) := by
    intro γ x p m D s n
    rw [CTm.den_ssubst_lab]
    exact Pool.LeRet.bind_left hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul ((h.pair g).funSupports_den γ) (Finset.subset_union_left.trans s)
      (ord γ x p m D s n) (cont.slet (CEqLab.refl he hw vc) γ x p m D s n).2.2.1.valid
      (cont.slet (CEqLab.refl he hw vt) γ x p m D s n).2.2.1.valid
  exact ⟨extend i.fst.left ol, extend i.snd.left or⟩

omit he hi hw hl h0
private theorem tagged_left {a : CTm T Γ ξ z (.lab (.arr U))}
    {f : CTm T Γ ξ m (.lab z)} {g : CTm T Γ ξ m (.lab z')} (γ : I.env Γ) :
    ((a.ssubst (.fst .stoup)).ssubst (.pair f g)).den γ = (a.ssubst f).den γ := by
  funext x
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc]
  congr 1
  funext y
  exact Tree.ret_bind _ _

private theorem tagged_right {b : CTm T Γ ξ z' (.lab (.arr U))}
    {f : CTm T Γ ξ m (.lab z)} {g : CTm T Γ ξ m (.lab z')} (γ : I.env Γ) :
    ((b.ssubst (.snd .stoup)).ssubst (.pair f g)).den γ = (b.ssubst g).den γ := by
  funext x
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc]
  congr 1
  funext y
  exact Tree.ret_bind _ _

include he hi hw hl h0
theorem choice_backup (left : ForwardBackup 𝓡 J K h) (right : ForwardBackup 𝓡 J K g) :
    ForwardBackup 𝓡 J K (choose h g) := by
  obtain ⟨z, Z, a, r, π, va, vr, vp, pp, trip, rep, ord⟩ := left
  obtain ⟨w, W', b, s, ρ, vb, vs, vq, pq, undo, eq, le⟩ := right
  let A' := a.ssubst (.fst (.stoup : CTm T Γ ξ (.prod z w) (.lab (.prod z w))))
  let B' := b.ssubst (.snd (.stoup : CTm T Γ ξ (.prod z w) (.lab (.prod z w))))
  have i := identity (ξ := ξ) he hi hw hl (.prod Z W')
  have ab := (seq (CEqLab.refl he hw va) i.fst).pair (seq (CEqLab.refl he hw vb) i.snd)
  have tagsEq := tag_laws (ξ := ξ) he hi hw hl h0 J
  have save := ab.slet (CEqLab.refl he hw tagsEq.1)
  refine ⟨.prod z w, .prod Z W', choose A' B', .pair r s, .pair π ρ, save.left,
    ((CEqLab.refl (E := 𝓡) he hw vr).pair (CEqLab.refl he hw vs)).left,
    ((CEqLab.refl (E := 𝓡) he hw vp).pair (CEqLab.refl he hw vq)).left, .pair pp pq, ?_, ?_, ?_⟩
  · refine (after_choice he hi hw hl h0 ?_ ?_).trans tagsEq.2.2.2
    · intro γ x p m D hd hp
      dsimp only [A']
      rw [tagged_left]
      exact trip γ x p m D hd hp
    · intro γ x p m D hd hp
      dsimp only [B']
      rw [tagged_right]
      exact undo γ x p m D hd hp
  · refine after_choice he hi hw hl h0 ?_ ?_
    · intro γ x p m D hd hp
      dsimp only [A']
      rw [tagged_left]
      exact rep γ x p m D hd hp
    · intro γ x p m D hd hp
      dsimp only [B']
      rw [tagged_right]
      exact eq γ x p m D hd hp
  · obtain ⟨leH, leG⟩ := branches he hi hw hl h0 rep.right eq.right
    intro γ y p m D hd hp
    cases y with
    | inl x =>
      rw [supp_inl] at hd
      exact (ord γ x p m D hd hp).trans (prefix_order he hw vr hi hl leH γ x p m D hd hp)
    | inr x =>
      rw [supp_inr] at hd
      exact (le γ x p m D hd hp).trans (prefix_order he hw vs hi hl leG γ x p m D hd hp)

end
end SSA.LoopConversion.Labels.Proofs
