module

public import Silmaril.SSA.LoopConversion.Cuts.Defs

import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifR.Thms
import Silmaril.SSA.Refinement.Context.Cut.Thms
import Silmaril.SSA.Refinement.UniformDer.Finite.Thms
import Silmaril.SSA.LoopConversion.Labels.Thms

/-! Move the conversion through typed finite rounds and replay finite observations. -/

public section
universe u
namespace SSA.LoopConversion.Cuts
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {p : Part A W F} {D : Finset A}

variable {c : X → Tree (thrSigF A F S).R (Y ⊕ X)}
  {a : Tree (thrSigF A F S).R (Y ⊕ X)} {d : X → Tree (thrSigF A F S).R Y}

private theorem reach {E : Pool.Env A W F Y} {U T t o q q' σ}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.bind a (Sum.elim Tree.ret (Tree.dagger c))) p o, q)
      (U, σ, q')) :
    ∃ n τ, (sys M sem E).Reach
      (D, Cfg.one T t (Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d n))) p o, q) (U, τ, q') ∧
      (σ.pool.dom = ∅ → τ = σ) := by
  obtain ⟨n, h⟩ := cut_reach (c := c) d hr (Cfg.one T t a p o)
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  obtain ⟨τ, _, hr', a, b⟩ := h (Cfg.one T t (Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d n))) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨n, le_rfl, rfl⟩, rfl⟩, MRel.empty, rfl⟩
  exact ⟨n, τ, hr', a.eq_of_empty b⟩

private theorem stuck {E : Pool.Env A W F Y} {T t o q q'}
    (h : StuckAt M sem E D (Cfg.one T t (Tree.bind a (Sum.elim Tree.ret (Tree.dagger c))) p o) q q') :
    ∃ n, StuckAt M sem E D
      (Cfg.one T t (Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d n))) p o) q q' := by
  obtain ⟨U, σ, hr, hn, hd⟩ := h
  obtain ⟨n, h⟩ := Refinement.Context.cut_heads (c := c) (σ₀ := Cfg.one T t a p o) hr
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩ hd.1
  obtain ⟨τ, hr', rel⟩ := h d (Cfg.one T t (Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d n))) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨n, le_rfl, rfl⟩, rfl⟩, MRel.empty, rfl⟩
  exact ⟨n, U, τ, hr', rel.pool.dom_eq.symm ▸ hn, Refinement.Context.same_dead rel hd⟩

variable [Nominal A Y] {v : Tree (thrSigF A F S).R Y}

private theorem limit
    (cmp : ∀ n, FiniteTests M sem D (Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d n))) v p) :
    FiniteTests M sem D (Tree.bind a (Sum.elim Tree.ret (Tree.dagger c))) v p := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro E _ U q t T o sub st ok fit σ q' ⟨em, W, hr⟩
    obtain ⟨n, τ, hr', same⟩ := reach (d := d) hr
    rw [same em] at hr'
    exact (cmp n).1.ends E U q t T o sub st ok (fits_one_iff.mp fit) σ q' ⟨em, W, hr'⟩
  · rintro E _ U q t T o sub st ok fit q' ⟨W, σ, hr⟩
    obtain ⟨n, τ, hr', _⟩ := reach (d := d) hr
    exact (cmp n).1.covers E U q t T o sub st ok (fits_one_iff.mp fit) q' ⟨W, τ, hr'⟩
  · intro E _ U q t T o sub st ok fit q' h
    obtain ⟨n, hs⟩ := stuck (d := d) h
    exact (cmp n).2 E U q t T o sub st ok (fits_one_iff.mp fit) q' hs

variable [∀ k, Nominal A (S.Arg k)]

private theorem uncut {n : ℕ} {x : X} (h : LeRet M sem D v (Tree.cutOff c (fun _ => ⊥) n x) p) :
    FiniteTests M sem D v (Tree.dagger c x) p := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro E _ U q t T o sub st ok fit σ q' done
    obtain ⟨em, W, hr⟩ := h.shows.ends E U q t T o sub st ok fit σ q' done
    obtain ⟨τ, hr', eq⟩ := botCut_reach_one n hr
    exact ⟨em, W, eq em ▸ hr'⟩
  · intro E _ U q t T o sub st ok fit q' done
    obtain ⟨W, σ, hr⟩ := h.shows.covers E U q t T o sub st ok fit q' done
    obtain ⟨τ, hr', _⟩ := botCut_reach_one n hr
    exact ⟨W, τ, hr'⟩
  · intro E _ U q t T o sub st ok fit q' done
    exact stuck_botCut n (h.stuck E U q t T o sub st ok fit q' done)

end SSA.LoopConversion.Cuts

namespace SSA.LoopConversion.Labels.Proofs
open Nom SepAlg Pool Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {d : CTm T Γ ξ l (.lab m)} {f : CTm T Γ ξ l (.lab m')}

private theorem unfold_den (γ : I.env Γ) (n : ℕ) :
    (unfoldN e t d n).den γ = Tree.cutOff ((UniformDer.withExit e t).den γ) (d.den γ) n := by
  induction n with
  | zero => exact funext fun x => (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (d.den γ))).symm
  | succ n ih =>
    funext x
    rw [Tree.cutOff_succ, ← ih]
    change Tree.bind (t.den γ x) _ =
      Tree.bind (Tree.bind (t.den γ x) ((UniformDer.afterExit e m).den γ)) _
    rw [Tree.bind_assoc]
    congr 1
    funext z
    cases z with
    | inl y =>
      change e.den γ y = Tree.bind (Tree.bind (e.den γ y) (fun z => Tree.ret (Sum.inl z))) _
      simp only [Tree.bind_assoc, Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]
    | inr y => exact (Tree.ret_bind (Sum.inr y) (Sum.elim Tree.ret ((unfoldN e t d n).den γ))).symm

private theorem spin_den (γ : I.env Γ) :
    (CTm.fix e (.snd .stoup) : CTm T Γ ξ l (.lab m)).den γ = fun _ => ⊥ := by
  funext x
  change Tree.bind (Tree.dagger (fun x : I.lab m => Tree.ret (.inr x)) x) _ = _
  rw [Tree.dagger_silent (next := fun a => a) (fun _ => rfl), Tree.bot_bind]

private theorem pre_den (γ : I.env Γ) (x : I.lab m) :
    (h.ssubst f).den γ x = Tree.bind
      (Tree.bind (h.den γ x) (fun y => Tree.ret (Sum.inr y))) (Sum.elim Tree.ret (f.den γ)) := by
  rw [CTm.den_ssubst_lab, Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inr]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)

private theorem order_of_eq {a b : CTm T Γ ξ l (.lab m)}
    (eq : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L a b J) : Ordered J a b :=
  fun γ x q hq D hx hp => (eq γ x q hq D hx hp).2.2.1

private theorem ord_trans {a b c : CTm T Γ ξ l (.lab m)}
    (f : Ordered J a b) (g : Ordered J b c) : Ordered J a c :=
  fun γ x q hq D hx hp => (f γ x q hq D hx hp).trans (g γ x q hq D hx hp)

include he hi hw hl
private theorem tail_mono {a b : CTm T Γ ξ l (.lab m)} (ve : CValidLab L e K)
    (vt : CValidLab (.prod K J) t J) (cmp : Ordered J a b) :
    Ordered J (.slet (.pair e a) t) (.slet (.pair e b) t) := by
  intro γ x q hq D hx hp
  have hv := (vt γ x q hq D hx hp).names he hw (Finset.subset_union_left.trans hx) hp
  refine LeR.bind_right hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (Q := Machine.namesPost (postD (.prod K J) γ q.2))
    (fun _ _ h _ he => ⟨he.1, he.2.trans h⟩) (fun _ _ _ => subset_rfl)
    ((e.pair a).funSupports_den γ) ((e.pair b).funSupports_den γ)
    (Finset.subset_union_left.trans hx) hv ?_
  rintro U z p sub hz ⟨⟨O, hin⟩, hp⟩
  have env := (Finset.subset_union_left.trans hx).trans sub
  cases z with
  | inl y =>
    exact order_of_eq he hi hw hl (CEqLab.refl he hw ve) γ y (p, q.2.set O) hin U
      (Finset.union_subset env (SSA.Ref.supp_of_supports_ret (Machine.supports_ret_inl.mp hz))) hp
  | inr y =>
    exact cmp γ y (p, q.2.set O) hin U
      (Finset.union_subset env (SSA.Ref.supp_of_supports_ret (Machine.supports_ret_inr.mp hz))) hp

private theorem extend_order {a b : CTm T Γ ξ k (.lab m)}
    (cmp : Ordered J a b) (va : CValidLab K a J) (vb : CValidLab K b J) (ve : CValidLab L e K) :
    Ordered J (.slet e a) (.slet e b) := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have r := CEqLab.refl (E := E) he hw ve
  have ma := order_of_eq he hi hw hl (r.slet (CEqLab.refl he hw va))
  have mb := order_of_eq he hi hw hl (r.slet (CEqLab.refl he hw vb))
  intro γ x q hq D hx hp
  exact LeRet.bind_left hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (e.funSupports_den γ) (Finset.subset_union_left.trans hx)
    (cmp γ x q hq D hx hp) (ma γ x q hq D hx hp).valid (mb γ x q hq D hx hp).valid

omit hi hl in
private theorem chain {a : CTm T Γ ξ k (.lab m)} (va : CValidLab K a J) (ve : CValidLab L e K) :
    CValidLab L (a.ssubst e) J := by
  intro γ x q hq D hx hp
  rw [CTm.den_ssubst_lab]
  exact SafeAt.bind he hw (e.funSupports_den γ) (Finset.subset_union_left.trans hx) hp
    (va γ x q hq D hx hp) (ve γ)

private theorem tails (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vd : CValidLab L d J)
    (n : ℕ) : CValidLab L (unfoldN e t d n) J := by
  induction n with
  | zero => exact vd
  | succ n ih =>
    let E := PoolOrders.SC.EqSem.pool T he hi hw hl
    exact (((CEqLab.refl (E := E) he hw ve).pair (CEqLab.refl he hw ih)).slet (CEqLab.refl he hw vt)).left

omit he hi hw hl in
private theorem compose_edge (γ : I.env Γ) (x : I.lab m) :
    (CTm.slet (.pair e f) (t.ssubst (edge h))).den γ x =
      (CTm.slet (.pair e (h.ssubst f)) t).den γ x := by
  change Tree.bind ((t.ssubst (edge h)).den γ x) ((e.pair f).den γ) = _
  rw [CTm.den_ssubst_lab, Tree.bind_assoc]
  congr 1
  funext z
  cases z with
  | inl y => exact Tree.ret_bind _ _
  | inr y =>
    change Tree.bind ((h.ssubst (.snd .stoup)).den γ y) _ = (h.ssubst f).den γ y
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc]
    congr 1
    funext a
    exact Tree.ret_bind _ _

omit he hi hw hl in
private theorem compose_front (γ : I.env Γ) (x : I.lab m) :
    (CTm.slet (.pair e f) (h.ssubst u)).den γ x = (h.ssubst (.slet (.pair e f) u)).den γ x := by
  change Tree.bind ((h.ssubst u).den γ x) ((e.pair f).den γ) = _
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc]
  rfl

private theorem edge_valid (vh : CValidLab J' h J) :
    CValidLab (.prod K J') (edge h) (.prod K J) := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have r : CEqLab (ξ := ξ) E (.prod K J') .stoup .stoup (.prod K J') :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  exact (r.fst.pair (CEqLab.refl he hw (chain he hw vh r.snd.left))).left

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
include ve vt vu vh

theorem unroll_forward (sq : Ordered J (h.ssubst u) (t.ssubst (edge h)))
    (vf : CValidLab L f J') (base : Ordered J (h.ssubst f) d) (n : ℕ) :
    Ordered J (h.ssubst (unfoldN e u f n)) (unfoldN e t d n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have a := chain he hw vh vu
    have b := chain he hw vt (edge_valid (K := K) he hi hw hl vh)
    have r := CEqLab.refl (E := PoolOrders.SC.EqSem.pool T he hi hw hl) he hw ve
    have k := (r.pair (CEqLab.refl he hw (tails he hi hw hl ve vu vf n))).left
    have cmp := extend_order he hi hw hl sq a b k
    refine ord_trans ?_ (tail_mono he hi hw hl ve vt ih)
    intro γ x q hq D hx hp
    have step := cmp γ x q hq D hx hp
    rw [compose_front, compose_edge] at step
    exact step

theorem unroll_backward (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u))
    (vf : CValidLab L f J') (base : Ordered J d (h.ssubst f)) (n : ℕ) :
    Ordered J (unfoldN e t d n) (h.ssubst (unfoldN e u f n)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have a := chain he hw vh vu
    have b := chain he hw vt (edge_valid (K := K) he hi hw hl vh)
    have r := CEqLab.refl (E := PoolOrders.SC.EqSem.pool T he hi hw hl) he hw ve
    have k := (r.pair (CEqLab.refl he hw (tails he hi hw hl ve vu vf n))).left
    have cmp := extend_order he hi hw hl sq b a k
    refine ord_trans (tail_mono he hi hw hl ve vt ih) ?_
    intro γ x q hq D hx hp
    have step := cmp γ x q hq D hx hp
    rw [compose_edge, compose_front] at step
    exact step

theorem finite_forward (sq : Ordered J (h.ssubst u) (t.ssubst (edge h)))
    (quiet : SilentAt l J h) :
    FiniteAt J (h.ssubst (.fix e u)) (.fix e t) := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have id : CEqLab (ξ := ξ) E (.prod K J') .stoup .stoup (.prod K J') :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  have stop := ((CEqLab.refl he hw ve).fix id.snd).left
  have base : Ordered J (h.ssubst (.fix e (.snd .stoup))) (.fix e (.snd .stoup)) := by
    intro γ x q hq D hx hp
    rw [CTm.den_ssubst_lab, spin_den, spin_den]
    exact quiet γ x q hq D hx hp
  intro γ x q hq D hx hp
  have idg : (CTm.fix e u).den γ = Tree.dagger ((UniformDer.withExit e u).den γ) :=
    funext (UniformDer.round_loop γ)
  rw [pre_den, idg, UniformDer.round_loop]
  apply Cuts.limit (d := fun _ => ⊥)
  intro n
  have cmp := unroll_forward he hi hw hl ve vt vu vh sq stop base n γ x q hq D hx hp
  rw [pre_den, unfold_den, unfold_den, spin_den, spin_den] at cmp
  exact Cuts.uncut cmp

theorem finite_backward (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) :
    FiniteAt J (.fix e t) (h.ssubst (.fix e u)) := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have vu' := ((CEqLab.refl (E := E) he hw ve).fix (CEqLab.refl he hw vu)).left
  have refl := order_of_eq he hi hw hl (CEqLab.refl he hw (chain he hw vh vu'))
  intro γ x q hq D hx hp
  let c := (UniformDer.withExit e t).den γ
  let d := (h.ssubst (.fix e u)).den γ
  let pref : T.Tr (I.lab l ⊕ I.lab m) := Tree.ret (.inr x)
  have into : Tree.dagger c x = Tree.bind pref (Sum.elim Tree.ret (Tree.dagger c)) :=
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm
  rw [UniformDer.round_loop, into]
  apply Cuts.limit (d := d)
  intro n
  have cmp := unroll_backward he hi hw hl ve vt vu vh sq vu' refl n γ x q hq D hx hp
  have idg : (CTm.fix e u).den γ = Tree.dagger ((UniformDer.withExit e u).den γ) :=
    funext (UniformDer.round_loop γ)
  have rn : (unfoldN e u (.fix e u) n).den γ = (CTm.fix e u).den γ := by
    rw [unfold_den, idg]
    exact funext (Tree.dagger_cutOff _ n)
  rw [unfold_den, CTm.den_ssubst_lab, rn, ← CTm.den_ssubst_lab] at cmp
  simp only [pref, Tree.ret_bind, Sum.elim_inr]
  exact ⟨cmp.shows.fin, cmp.stuck⟩

theorem feedback_iff_infinite
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (quiet : SilentAt l J h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      InfiniteAt J (.fix e t) (h.ssubst (.fix e u)) ∧ InfiniteAt J (h.ssubst (.fix e u)) (.fix e t) := by
  constructor
  · intro eq
    exact ⟨fun γ x q hq D hx hp => (eq γ x q hq D hx hp).2.2.1.shows.inf,
      fun γ x q hq D hx hp => (eq γ x q hq D hx hp).2.2.2.shows.inf⟩
  rintro ⟨a, b⟩ γ x q hq D hx hp
  have old := finite_backward he hi hw hl ve vt vu vh (order_of_eq he hi hw hl sq) γ x q hq D hx hp
  have new := finite_forward he hi hw hl ve vt vu vh (order_of_eq he hi hw hl sq.symm) quiet γ x q hq D hx hp
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have ex := CEqLab.refl (E := E) he hw ve
  have v1 := ex.fix (CEqLab.refl he hw vt) γ x q hq D hx hp
  have v2 := CEqLab.refl (E := E) he hw (chain he hw vh (ex.fix (CEqLab.refl he hw vu)).left)
    γ x q hq D hx hp
  exact ⟨v1.1, v2.1, ⟨v1.2.2.1.valid, v2.2.2.1.valid, old.1.shows (a γ x q hq D hx hp), old.2⟩,
    ⟨v2.2.2.1.valid, v1.2.2.1.valid, new.1.shows (b γ x q hq D hx hp), new.2⟩⟩

omit ve vt vu vh
theorem silent_of_private (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (pr : Private h) (v : CValidLabT J' h J) :
    SilentAt l J h := by
  intro γ x q hq D hx hp
  have lift := Refinement.UniformDer.lift_local (CTm.den_local hl hw h pr.1 γ x)
  have H : Bridge I.Mt T.sem :=
    ⟨hw, Model.mt_equivariant he, Model.mt_noInvent hi hw, T.sem_smul, h0⟩
  have k := total he hi hw hl pr v γ
  have ow : Owned J γ x q.1.1 := ⟨_, _, hq⟩
  have cmp := (silent (Y := I.lab l) H k ow).1
  rw [supp_prod] at hp
  have cmp' := cmp.mono (Finset.union_subset hx (Finset.subset_union_left.trans hp))
  let bot : I.lab m' → I.T (I.lab l) := fun _ => ⊥
  have st : FunSupports (↑(supp (𝔸 := A) γ) : Set A) bot := fun π _ _ => Tree.smul_bot π
  have sc := ((support_bind k.support st).apply x).mono (Finset.coe_subset.mpr hx)
  have hf := prefix_safe H.eqv k ow (f := bot) (fun _ => Machine.Acts.bot _)
    (fun _ _ _ => Machine.not_faults_bot _)
  have j : Join ((q.1.1, emp) : Part A W T.Fml) (emp, q.1.2) q.1 := ⟨join_emp _, join_comm (join_emp _)⟩
  have r := LeRet.frame (p := (q.1.1, emp)) hw H.formulas (safe hw sc hf)
    (Machine.safeD_botRev _ _ _ _) cmp' j
  rw [lift]
  rw [Tree.thrF_bind] at r
  simpa only [bot, Tree.thrF_bot, base] using r

end SSA.LoopConversion.Labels.Proofs
