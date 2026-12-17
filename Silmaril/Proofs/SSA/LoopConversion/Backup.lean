module

public import Silmaril.SSA.LoopConversion.Alternatives.Defs
public import Silmaril.SSA.LoopConversion.Factor.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Branching.Thms
import Silmaril.SSA.Refinement.RunUniformity.Typed.Thms
import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms

/-! Roll feedback in both directions to reduce an effectful square to a projected one. -/

public section
namespace SSA.LoopConversion.Labels.Proofs
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' z : S.LTy}

variable {E : EqSem T} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'} {Z : LTyR T.parts Γ z}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {a : CTm T Γ ξ z (.lab m)} {r : CTm T Γ ξ m (.lab z)} {π : CTm T Γ ξ m' (.lab z)}

theorem seq {b b' : CTm T Γ ξ k (.lab m)} {c c' : CTm T Γ ξ l (.lab k)}
    (p : CEqLab E K b b' J) (q : CEqLab E L c c' K) : CEqLab E L (b.ssubst c) (b'.ssubst c') J := by
  intro γ x w hw D hd hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  exact q.slet p γ x w hw D hd hp

private theorem assoc (b : CTm T Γ ξ k (.lab m)) (c : CTm T Γ ξ l (.lab k))
    (d : CTm T Γ ξ z (.lab l)) (γ : I.env Γ) :
    ((b.ssubst c).ssubst d).den γ = (b.ssubst (c.ssubst d)).den γ := by
  funext x
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc, CTm.den_ssubst_lab]
  congr 1
  exact funext fun y => (CTm.den_ssubst_lab c d γ y).symm

private theorem edge_seq (γ : I.env Γ) :
    ((edge (k := k) a).ssubst (edge π)).den γ = (edge (k := k) (a.ssubst π)).den γ := by
  funext w
  rw [CTm.den_ssubst_lab]
  cases w with
  | inl b => exact Tree.ret_bind _ _
  | inr x =>
    change Tree.bind ((a.ssubst (.snd .stoup)).den γ x) _ = ((a.ssubst π).ssubst (.snd .stoup)).den γ x
    rw [CTm.den_ssubst_lab, Tree.bind_assoc, assoc, CTm.den_ssubst_lab]
    congr 1
    funext y
    exact Tree.ret_bind _ _

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
include he hw

private theorem on_edge {b : CTm T Γ ξ m' (.lab m)}
    (eq : CEqLab E J' b h J) : CEqLab E (.prod K J') (edge b) (edge h) (.prod K J) := by
  have idK : CEqLab (ξ := ξ) E (.prod K J') .stoup .stoup (.prod K J') :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  exact idK.fst.pair (seq eq idK.snd)

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
  (undo : CEqLab E J (a.ssubst r) .stoup J) (forget : CEqLab E J' (r.ssubst h) π Z)

include E va vr vt in
private theorem backup_valid : CValidLab (.prod K Z) ((r.ssubst t).ssubst (edge a)) Z :=
  (seq (seq (CEqLab.refl (E := E) he hw vr) (CEqLab.refl he hw vt))
    (on_edge he hw (CEqLab.refl he hw va))).left

include vh va undo forget in
private theorem project : CEqLab E J' (a.ssubst π) h J := by
  have Aeq := CEqLab.refl (E := E) he hw va
  intro γ x w hw' D hd hp
  have p := seq Aeq forget.symm γ x w hw' D hd hp
  have q := seq undo (CEqLab.refl he hw vh) γ x w hw' D hd hp
  rw [assoc, CTm.den_ssubst_lab .stoup h] at q
  change RelAt E J' γ D _ (Tree.bind (Tree.ret x) (h.den γ)) w at q
  rw [Tree.ret_bind] at q
  exact p.trans q

-- Separate the original and converted sides of the auxiliary round.
-- The equalities do not depend on a comparison of the original bodies.
include vt vr in
private theorem saved_round (rep : CEqLab E J' (a.ssubst π) h J) :
    CEqLab E (.prod K J') (((r.ssubst t).ssubst (edge a)).ssubst (edge π))
      (r.ssubst (t.ssubst (edge h))) Z := by
  have f := seq (seq (CEqLab.refl (E := E) he hw vr) (CEqLab.refl he hw vt))
    (on_edge he hw rep)
  intro γ x w hs D hx hp
  have p := f γ x w hs D hx hp
  rw [assoc r t (edge h), CTm.den_ssubst_lab] at p
  rw [assoc, CTm.den_ssubst_lab, edge_seq]
  exact p

include vu forget in
private theorem converted_round : CEqLab E (.prod K J') (π.ssubst u) (r.ssubst (h.ssubst u)) Z := by
  intro γ x w hs D hx hp
  rw [← assoc]
  exact seq forget.symm (CEqLab.refl he hw vu) γ x w hs D hx hp

include vt vu vh va vr undo forget in
theorem backup_square (sq : UniformDer.Square E K J J' t u h) :
    UniformDer.Square E K Z J' ((r.ssubst t).ssubst (edge a)) u π :=
  ((saved_round he hw vt vr (project he hw vh va undo forget)).trans (seq (CEqLab.refl he hw vr) sq)).trans
    (converted_round he hw vu forget).symm

-- Roll the initial restore around the loop. The save followed by restore
-- now cancels on each backedge at the original invariant.
include ve vt vr va undo in
private theorem restore_loop :
    CEqLab E L (.fix e ((r.ssubst t).ssubst (edge a))) (r.ssubst (.fix e t)) Z := by
  have vb := backup_valid (E := E) he hw vt va vr
  refine factored he hw ve vr (b := t.ssubst (edge a)) (CEqLab.of_eq he hw vb (assoc r t (edge a))) ?_
  have p := seq (CEqLab.refl he hw vt) (on_edge he hw undo)
  intro γ x w hw' D hd hp
  have q := p γ x w hw' D hd hp
  have id : (edge (k := k) (.stoup : CTm T Γ ξ m (.lab m))).den γ = Tree.ret := by
    funext y
    cases y <;> rfl
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, id, Tree.bind_ret] at q
  rw [assoc, CTm.den_ssubst_lab, edge_seq]
  exact q

include ve vt vu vh va vr undo forget in
theorem backup_iff :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J ↔
      CEqLab E L (.fix e ((r.ssubst t).ssubst (edge a))) (π.ssubst (.fix e u)) Z := by
  have Ueq := (CEqLab.refl (E := E) he hw ve).fix (CEqLab.refl he hw vu)
  constructor
  · intro old
    have lhs := (restore_loop he hw ve vt va vr undo).trans (seq (CEqLab.refl he hw vr) old)
    have rhs := seq forget Ueq
    intro γ x w hw' D hd hp
    have q := rhs γ x w hw' D hd hp
    rw [assoc] at q
    exact (lhs γ x w hw' D hd hp).trans q
  · intro new
    have lhs := (wrap he hw ve vt va vr undo).trans (seq (CEqLab.refl he hw va) new)
    have rhs := seq (project he hw vh va undo forget) Ueq
    intro γ x w hw' D hd hp
    have q := rhs γ x w hw' D hd hp
    rw [assoc] at q
    exact (lhs γ x w hw' D hd hp).trans q

theorem with_backup (unif : E.UnifN)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
    (undo : CEqLab E J (a.ssubst r) .stoup J) (forget : CEqLab E J' (r.ssubst h) π Z)
    (pure : π.Pure) (names : π.KeepsNames Z)
    (sq : UniformDer.Square E K J J' t u h) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J := by
  apply (backup_iff he hw ve vt vu vh va vr undo forget).mpr
  exact CEqLab.fixUnifN he hw unif pure names ve (backup_valid (E := E) he hw vt va vr) vu forget.right
    (backup_square he hw vt vu vh va vr undo forget sq)

variable (hi : I.mach.NoInvent) (hl : ∀ b, I.mach.LocalAct b)
  (trip : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J (a.ssubst r) .stoup J)
  (proj : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J' (r.ssubst h) π Z)
  (pure : π.Pure) (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)

include hi hl va in
theorem prefix_order {v w : CTm T Γ ξ l (.lab z)} (h : Ordered Z v w) :
    Ordered J (a.ssubst v) (a.ssubst w) := by
  intro γ x q hq D hx hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  have hv := (va γ x q hq D hx hp).names he hw (Finset.subset_union_left.trans hx) hp
  refine Pool.LeR.bind_right hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (Q := Machine.namesPost (postD Z γ q.2))
    (fun _ _ h _ he => ⟨he.1, he.2.trans h⟩) (fun _ _ _ => subset_rfl)
    (v.funSupports_den γ) (w.funSupports_den γ) (Finset.subset_union_left.trans hx) hv ?_
  rintro U y p sub hy ⟨⟨O, hin⟩, hp⟩
  exact h γ y (p, q.2.set O) hin U
    (Finset.union_subset ((Finset.subset_union_left.trans hx).trans sub) (SSA.Ref.supp_of_supports_ret hy)) hp

-- Instantiate Krishnaswami's directional rules on the bodies, before the
-- common exit. A backedge must satisfy the postcondition with names known.
omit hi hl va
private theorem backedge_safe (vt : CValidLab (.prod K J) t J)
    {γ : I.env Γ} {o : Obs} {D : Finset A} {x : I.lab m} {p : Part A W T.Fml}
    (hg : supp γ ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)))
    (hxj : (x, p) ∈ Machine.namesPost (postD J γ o) D) :
    I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (Machine.namesPost (postD J γ o) D))
      (fun _ => ∅) D (t.den γ x) p := by
  obtain ⟨⟨O, hO⟩, hp⟩ := hxj
  have v := (vt γ x (p, o.set O) hO D
    (Finset.union_subset hg (SSA.Ref.supp_of_supports_ret hx)) hp).names he hw hg hp
  rw [postD_set] at v
  exact v.conseq (by rintro _ ⟨_ | _, _⟩ hy; exact trivial; exact hy) (fun _ => subset_rfl)

include hi hl ve vt vu vh
private theorem pure_comparisons (pureH : h.Pure)
    (γ : I.env Γ) (x : I.lab m) (q : LPart A W T.Fml) (hq : q ∈ J.at γ x)
    (D : Finset A) (hx : supp γ ∪ supp x ⊆ D) (hp : supp q.1 ⊆ D) :
    let old := (CTm.fix e t).den γ x
    let new := (h.ssubst (.fix e u)).den γ x
    (Ordered J (h.ssubst u) (t.ssubst (edge h)) → Pool.LeRet I.Mt T.sem D new old q.1) ∧
    (Ordered J (t.ssubst (edge h)) (h.ssubst u) → h.KeepsNames J → Pool.LeRet I.Mt T.sem D old new q.1) := by
  obtain ⟨τ, map, known⟩ := pureH.exists_map γ
  have forwards : ∀ U y p, (y, p) ∈ Machine.namesPost (postD J γ q.2) U →
      (τ y, p) ∈ Machine.namesPost (postD J' γ q.2) U := by
    rintro U y p ⟨⟨O, hO⟩, hp⟩
    have v := vh γ y (p, q.2.set O) hO (supp γ ∪ supp y ∪ supp p)
      Finset.subset_union_left Finset.subset_union_right
    unfold SafeAt at v
    rw [map, postD_set] at v
    exact ⟨v.unfold.ret _ rfl, hp⟩
  have H : Pool.UnifHypRev I.Mt T.sem (Machine.namesPost (postD J γ q.2))
      (Machine.namesPost (postD J' γ q.2)) (supp γ) (t.den γ) (u.den γ) τ :=
    ⟨hw, Model.mt_persAct hl hw, Model.mt_equivariant he, Model.mt_noInvent hi hw, T.sem_smul,
      fun _ _ sub _ ha => ⟨ha.1, ha.2.trans sub⟩, fun _ _ sub _ ha => ⟨ha.1, ha.2.trans sub⟩,
      t.funSupports_den γ, u.funSupports_den γ, known, fun _ _ _ => backedge_safe he hw vt,
      fun _ _ _ => backedge_safe he hw vu, forwards⟩
  have fb : (edge (k := k) h).den γ = Tree.rmap τ := by
    funext y
    cases y with
    | inl a => rfl
    | inr b =>
      change (h.ssubst (.snd .stoup)).den γ b = _
      rw [CTm.den_ssubst_lab, map, Tree.ret_bind]
      rfl
  have hg := Finset.subset_union_left.trans hx
  have hr : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)) :=
    SSA.Ref.supports_ret_of (Finset.subset_union_right.trans hx)
  obtain ⟨O, hO⟩ := q.2.exists_set
  have mem : (x, q.1) ∈ Machine.namesPost (postD J γ q.2) D := ⟨⟨O, by rw [hO]; exact hq⟩, hp⟩
  let R := PoolOrders.SC.EqSem.pool T he hi hw hl
  have Eeq := CEqLab.refl (E := R) he hw ve
  have v := (Eeq.fix (CEqLab.refl he hw vt) γ x q hq D hx hp).2.2.1.valid
  have w := (seq (CEqLab.refl he hw vh) (Eeq.fix (CEqLab.refl he hw vu)) γ x q hq D hx hp).2.2.1.valid
  dsimp only
  rw [CTm.den_ssubst_lab, map, Tree.ret_bind] at w ⊢
  constructor
  · intro cmp
    refine Pool.LeRet.bind_left hw H.hM H.hE H.hI H.hsem (e.funSupports_den γ) hg
      (Pool.LeRet.unif' H ?_ hg hr mem) w v
    rintro U y p sub hy ⟨⟨V, hv⟩, hpart⟩
    have r := cmp γ y (p, q.2.set V) hv U (Finset.union_subset sub (SSA.Ref.supp_of_supports_ret hy)) hpart
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, fb, map, Tree.ret_bind] at r
    exact r
  · intro cmp keep
    refine Pool.LeRet.bind_left hw H.hM H.hE H.hI H.hsem (e.funSupports_den γ) hg
      (Pool.LeRet.unif H ?_ ?_ ?_ hg hr mem) v w
    · intro perm fixes y p hm
      rw [← supports_postD J γ q.2 perm fixes]
      exact Set.smul_mem_smul_set hm
    · exact fun y p ⟨V, hv⟩ => keep γ y (τ y) (p, q.2.set V) hv (map y)
    · rintro U y p sub hy ⟨⟨V, hv⟩, hpart⟩
      have r := cmp γ y (p, q.2.set V) hv U (Finset.union_subset sub (SSA.Ref.supp_of_supports_ret hy)) hpart
      rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, fb, map, Tree.ret_bind] at r
      exact r

omit ve vt vu vh in
private theorem replace_order {a b c d : CTm T Γ ξ l (.lab m)}
    (left : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L a b J)
    (right : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L c d J)
    (cmp : Ordered J b d) : Ordered J a c := by
  intro γ x p m D s n
  exact ((left γ x p m D s n).2.2.1.trans (cmp γ x p m D s n)).trans (right γ x p m D s n).2.2.2

omit vh
-- On a restored state, just one of the conversion's possible outcomes
-- has to reproduce the current projection. Bind the new body to this order.
include hi hl ve vt vu
theorem forward_backup (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h)
    (cmp : Ordered J (h.ssubst u) (t.ssubst (edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) := by
  let R := PoolOrders.SC.EqSem.pool T he hi hw hl
  obtain ⟨z, Z, a, r, π, va, vr, vp, pure, undo, rep, possible⟩ := aux
  have Ueq := CEqLab.refl (E := R) he hw vu
  have peq := CEqLab.refl (E := R) he hw vp
  have rh := seq (CEqLab.refl (E := R) he hw vr) (CEqLab.refl he hw rep.right)
  have old := saved_round he hw vt vr rep
  have round : Ordered Z (π.ssubst u) (((r.ssubst t).ssubst (edge a)).ssubst (edge π)) := by
    intro γ x w hs D hx hp
    have rhs := (prefix_order he hw vr hi hl cmp γ x w hs D hx hp).trans
      (old γ x w hs D hx hp).2.2.2
    rw [← assoc r h u, CTm.den_ssubst_lab] at rhs
    rw [CTm.den_ssubst_lab]
    exact (Pool.LeRet.bind_left hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul (u.funSupports_den γ) (Finset.subset_union_left.trans hx)
      (possible γ x w hs D hx hp) (Ueq.slet peq γ x w hs D hx hp).2.2.1.valid
      (Ueq.slet rh γ x w hs D hx hp).2.2.1.valid).trans rhs
  have src := wrap he hw ve vt va vr undo
  have tgt : CEqLab R L (h.ssubst (.fix e u)) (a.ssubst (π.ssubst (.fix e u))) J := by
    intro γ x w hs D hx hp
    rw [← assoc]
    exact seq rep.symm ((CEqLab.refl he hw ve).fix Ueq) γ x w hs D hx hp
  apply replace_order he hw hi hl tgt src
  have feedback := pure_comparisons he hw ve (backup_valid (E := R) he hw vt va vr) vu vp hi hl pure
  exact prefix_order he hw va hi hl fun γ x w hs D hx hp => (feedback γ x w hs D hx hp).1 round

omit ve vt vu
include vh va vr trip proj pure
theorem forward_backup_of_eq : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h :=
  ⟨_, _, a, r, π, va, vr, proj.right, pure, trip, project he hw vh va trip proj,
    fun γ x p m D s n => (proj γ x p m D s n).2.2.2⟩

include ve vt vu
theorem backup_forward_of_le (cmp : Ordered J (h.ssubst u) (t.ssubst (edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) :=
  forward_backup he hw ve vt vu hi hl (forward_backup_of_eq he hw vh va vr hi hl trip proj pure) cmp

theorem backup_backward_of_le (cmp : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (names : π.KeepsNames Z) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  let R := PoolOrders.SC.EqSem.pool T he hi hw hl
  have rep := project he hw vh va trip proj
  have old := saved_round he hw vt vr rep
  have new := converted_round he hw vu proj
  have src := wrap he hw ve vt va vr trip
  have tgt : CEqLab R L (h.ssubst (.fix e u)) (a.ssubst (π.ssubst (.fix e u))) J := by
    intro γ x w hs D hx hp
    rw [← assoc]
    exact seq rep.symm ((CEqLab.refl he hw ve).fix (CEqLab.refl he hw vu)) γ x w hs D hx hp
  have feedback := pure_comparisons he hw ve (backup_valid (E := R) he hw vt va vr) vu proj.right hi hl pure
  have round := replace_order he hw hi hl old new (prefix_order he hw vr hi hl cmp)
  apply replace_order he hw hi hl src tgt
  exact prefix_order he hw va hi hl fun γ x w hs D hx hp => (feedback γ x w hs D hx hp).2 round names

include sq
theorem backup_forward : Ordered J (h.ssubst (.fix e u)) (.fix e t) :=
  backup_forward_of_le he hw ve vt vu vh va vr hi hl trip proj pure
    fun γ x w hs D hx hp => (sq γ x w hs D hx hp).2.2.2

theorem backup_iff_no_isolation :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ¬ UniformSwap.IsolatedInput Z (.fix e ((r.ssubst t).ssubst (edge a))) π := by
  have vb := backup_valid (E := PoolOrders.SC.EqSem.pool T he hi hw hl) he hw vt va vr
  have psq := backup_square he hw vt vu vh va vr trip proj sq
  exact (backup_iff he hw ve vt vu vh va vr trip proj).trans
    ((RunUniformity.feedback_iff_pool he hi hw hl pure ve vb vu proj.right psq).trans
      (UniformSwap.feedback_iff_no_isolation he hi hw hl pure ve vb vu proj.right
        (RunUniformity.forget_square he hi hw hl psq)))

theorem backup_iff_no_marked (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m')) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ∀ γ x q y b, q ∈ Z.at γ x → π.den γ x = Tree.ret y →
        b ∈ supp x → b ∉ supp γ ∪ supp y ∪ supp q.1 →
        ¬ Pool.UniformSwap.Signal.marked.isolates I.Mt T.sem
          ((CTm.fix e ((r.ssubst t).ssubst (edge a))).den γ) (supp γ) x q.1 b := by
  have vb := backup_valid (E := PoolOrders.SC.EqSem.pool T he hi hw hl) he hw vt va vr
  have psq := backup_square he hw vt vu vh va vr trip proj sq
  exact (backup_iff he hw ve vt vu vh va vr trip proj).trans
    ((RunUniformity.feedback_iff_pool he hi hw hl pure ve vb vu proj.right psq).trans
      (UniformSwap.feedback_iff_no_marked he hi hw hl pure ve vb vu proj.right
        (RunUniformity.forget_square he hi hw hl psq) hf))

end SSA.LoopConversion.Labels.Proofs
