module

public import Silmaril.SSA.LoopConversion.Divergence.Thms
public import Silmaril.SSA.LoopConversion.Alternatives.Thms
public import Silmaril.Proofs.SSA.LoopConversion.Ranked.Walk
public import Silmaril.Proofs.SSA.LoopConversion.Ranked.Rounds

/-!
# Backward simulation for Neel Krishnaswami’s loop square

Independent extension of Silmaril's pure-map rank comparison and
finite loop cuts. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LoopConversion.Ranked.Proofs

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
open Sys.MarkRank Pool.UniformSwap Divergence.Proofs
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)

private theorem spin (γ : I.env Γ) :
    (CTm.fix e (.snd .stoup) : CTm T Γ ξ l (.lab m)).den γ = fun _ => ⊥ := by
  funext x
  change Tree.bind (Tree.dagger (fun x : I.lab m => Tree.ret (.inr x)) x) _ = _
  rw [Tree.dagger_silent (next := fun a => a) (fun _ => rfl), Tree.bot_bind]

include he hi hw hl in
/-- The immediate feedback instance of the forward rule forces silence. -/
theorem silent (L : LTyR T.parts Γ l)
    (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h) :
    SilentAt l J h := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have ident {m} (M : LTyR T.parts Γ m) : CEqLab (ξ := ξ) E M .stoup .stoup M :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret M)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := show ForwardBackup E J J' h from aux
  have vh := eq.right
  let a : CTm T Γ ξ (.prod l m) (.lab m) := .snd .stoup
  let b : CTm T Γ ξ (.prod l m') (.lab m') := .snd .stoup
  have head : CValidLab (.prod L J') (h.ssubst b) J := by
    intro γ x p ha D hx hp
    rw [CTm.den_ssubst_lab]
    exact SafeAt.bind he hw (b.funSupports_den γ) (Finset.subset_union_left.trans hx) hp
      (vh γ x p ha D hx hp) ((ident (.prod L J')).snd.left γ)
  have cmp : Ordered J (h.ssubst b) (a.ssubst (edge h)) := by
    intro γ x p ha D hx hp
    rw [CTm.den_ssubst_lab a (edge h)]
    change LeRet _ _ _ _ (Tree.bind (Tree.ret (Sum.inr x : I.lab l ⊕ I.lab m)) _) _
    rw [Tree.ret_bind]
    exact (CEqLab.refl (E := E) he hw head γ x p ha D hx hp).2.2.1
  intro γ x p ha D hx hp
  have le := aux.forward (ident L).left (ident (.prod L J)).snd.left (ident (.prod L J')).snd.left cmp
    γ x p ha D hx hp
  rwa [CTm.den_ssubst_lab, spin, spin] at le

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
  (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u))
  (rank : Designated.Ref.UniformSwap.NoRankDrop J (t.ssubst (edge h)) (h.ssubst u))

include he hi hw hl ve vt vu vh sq rank

theorem backward_tests {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A}
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (j : Test) :
    RankAt I.Mt T.sem j D ((CTm.fix e t).den γ x) ((h.ssubst (.fix e u)).den γ x) p.1 := by
  intro E _ U i o q st fit yes
  let H := invariant he hi hw hl (round_valid he hw ve vt) γ p.2
  obtain ⟨O, hO⟩ := p.2.exists_set
  have inv : (x, p.1) ∈ Machine.namesPost (postD J γ p.2) D := ⟨⟨O, by rw [hO]; exact had⟩, st.part⟩
  have cmp := demands H (d := (h.ssubst (.fix e u)).den γ)
    (rounds he hi hw hl ve vt vu vh sq rank γ p.2)
    (fun n V a r hg ha mem => (orders he hi hw hl ve vt vu vh γ p.2 n V a r hg ha mem).2 sq)
    (Finset.subset_union_left.trans env) (SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env)) inv j
  rw [← UniformDer.round_loop] at cmp
  exact cmp E U i o q st fit yes

theorem backward (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (quiet : SilentAt l J h) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  have inf : InfiniteAt J (.fix e t) (h.ssubst (.fix e u)) := by
    intro γ x p mem D hx _
    constructor
    · intro E _ V q i U o inc st _ fit _
      exact Divergence.backward_divAt he hi hw hl ve vt vu vh fin sq quiet mem (hx.trans inc) st fit
    · intro E _ V q i U o inc st _ fit yes
      exact inf_iff.mpr fun j =>
        backward_tests he hi hw hl ve vt vu vh sq rank mem (hx.trans inc) j E U i o q st fit (inf_iff.mp yes j)
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have ex := CEqLab.refl (E := E) he hw ve
  have old := ex.fix (CEqLab.refl he hw vt)
  have new := (ex.fix (CEqLab.refl he hw vu)).slet (CEqLab.refl he hw vh)
  intro γ x p mem D hx hp
  have finite := finite_backward he hi hw hl ve vt vu vh sq γ x p mem D hx hp
  have valid := (new γ x p mem D hx hp).2.2.1.valid
  change ValidRuns _ _ _ _ _ (Tree.bind (h.den γ x) _) _ at valid
  rw [← CTm.den_ssubst_lab] at valid
  exact ⟨(old γ x p mem D hx hp).2.2.1.valid, valid, finite.1.shows (inf γ x p mem D hx hp), finite.2⟩

omit sq vh in
theorem simulation (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := show ForwardBackup _ _ _ _ from aux
  have quiet := silent he hi hw hl L aux
  have f := aux.forward ve vt vu (fun γ x p mem D g r => (sq γ x p mem D g r).2.2.2)
  have b := backward he hi hw hl ve vt vu eq.right (fun γ x p mem D g r => (sq γ x p mem D g r).2.2.1)
    rank fin quiet
  apply (feedback_iff_infinite he hi hw hl ve vt vu eq.right sq quiet).mpr
  exact ⟨fun γ x p hq D hx hp => (b γ x p hq D hx hp).shows.inf,
    fun γ x p hq D hx hp => (f γ x p hq D hx hp).shows.inf⟩

end SSA.LoopConversion.Ranked.Proofs
