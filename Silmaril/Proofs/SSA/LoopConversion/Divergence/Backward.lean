module

public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Stationary
public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Interaction

/-!
# Divergence after interaction in Neel Krishnaswami's loop square

Independent extension of the finite cuts in `SSA.LoopConversion.Labels`.
See *ssa-v2*, `notes/concurrent/ghost.md`, case (c) at
`40205948d21147ae5b2b42aff969102051e0c930`, and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LoopConversion.Divergence.Proofs

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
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

variable {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
  {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A} {q : E.Q}
  {σ : Cfg A I.sig W T.Fml (I.lab l)} {i : A} {v : T.Tr (I.lab l)}

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
include he hi hw hl ve vt vu vh

theorem orders
    (γ : I.env Γ) (o : Obs) (n : ℕ) (D : Finset A) (x : I.lab m) (r : Part A W T.Fml)
    (env : supp γ ⊆ D) (ent : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)))
    (inv : (x, r) ∈ Machine.namesPost (postD J γ o) D) :
    let d := (h.ssubst (.fix e u)).den γ
    let cut := Tree.cutOff ((UniformDer.withExit e t).den γ) d n x
    (Ordered J (h.ssubst u) (t.ssubst (edge h)) → Pool.Le I.Mt T.sem D (d x) cut r) ∧
    (Ordered J (t.ssubst (edge h)) (h.ssubst u) → Pool.Le I.Mt T.sem D cut (d x) r) := by
  let eqv := PoolOrders.SC.EqSem.pool T he hi hw hl
  let target := CTm.fix e u
  let y := h.ssubst target
  have valid := ((CEqLab.refl (E := eqv) he hw ve).fix (CEqLab.refl he hw vu)).left
  have vy : CValidLab L y J := by
    intro g a p ha U hu hp
    rw [show y = h.ssubst target from rfl, CTm.den_ssubst_lab]
    exact SafeAt.bind he hw (target.funSupports_den g) (Finset.subset_union_left.trans hu) hp
      (vh g a p ha U hu hp) (valid g)
  have vy' : ∀ n, CValidLab L (unfoldN e t y n) J := by
    intro j
    induction j with
    | zero => exact vy
    | succ j ih =>
      exact (((CEqLab.refl (E := eqv) he hw ve).pair (CEqLab.refl he hw ih)).slet (CEqLab.refl he hw vt)).left
  have base : Ordered J y y :=
    fun g a p ha U hu hp => (CEqLab.refl (E := eqv) he hw vy g a p ha U hu hp).2.2.1
  obtain ⟨⟨O, hO⟩, hp⟩ := inv
  have hx := Finset.union_subset env (SSA.Ref.supp_of_supports_ret ent)
  have eq : (CTm.fix e u).den γ = Tree.dagger ((UniformDer.withExit e u).den γ) :=
    funext (UniformDer.round_loop γ)
  have loop : (unfoldN e u (.fix e u) n).den γ = (CTm.fix e u).den γ := by
    rw [unfold_den, eq]
    exact funext (Tree.dagger_cutOff _ n)
  have safe {a : CTm T Γ ξ l (.lab m)} (va : CValidLab L a J) :
      SafeRet I.Mt T.sem D (a.den γ x) r :=
    (va γ x (r, o.set O) hO D hx hp).toPinned.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  dsimp only
  rw [← unfold_den]
  constructor
  · intro sq
    have res := unroll_forward he hi hw hl ve vt vu vh sq valid base n γ x (r, o.set O) hO D hx hp
    rw [CTm.den_ssubst_lab, loop, ← CTm.den_ssubst_lab] at res
    exact ⟨safe vy, safe (vy' n), res.shows⟩
  · intro sq
    have res := unroll_backward he hi hw hl ve vt vu vh sq valid base n γ x (r, o.set O) hO D hx hp
    rw [CTm.den_ssubst_lab, loop, ← CTm.den_ssubst_lab] at res
    exact ⟨safe (vy' n), safe vy, res.shows⟩

theorem backward_divAt (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D)
    {U : Tbl A W T.Fml} {o : Option T.Fml} {q' : E.Q}
    (hs : Start E D U i p.1 o q) (hf : Fits T.sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q)) :
    DivAt I.Mt T.sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q q' →
      DivAt I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q q' := by
  let H := invariant he hi hw hl (round_valid he hw ve vt) γ p.2
  obtain ⟨O, hO⟩ := p.2.exists_set
  have inv : (x, p.1) ∈ Machine.namesPost (postD J γ p.2) D := ⟨⟨O, by rw [hO]; exact had⟩, hs.part⟩
  rw [UniformDer.round_loop] at hf ⊢
  intro hd
  refine observed H (d := (h.ssubst (.fix e u)).den γ)
    (fun n D a r hg ha mem => (orders he hi hw hl ve vt vu vh γ p.2 n D a r hg ha mem).2 sq) ?_
    (Finset.subset_union_left.trans env) (SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env))
    inv hs hf hd
  rintro D σ a r hg ha ⟨⟨O, hin⟩, hp⟩ ht hk good div
  rw [← UniformDer.round_loop] at ht
  have hx := Finset.union_subset hg (SSA.Ref.supp_of_supports_ret ha)
  have cmp := (stationary he hi hw hl ve vt vu vh quiet (p := (r, p.2.set O)) hin hx hp ht hk good).2 fin sq
  dsimp only at cmp
  rw [Cfg.setThr_self ht] at cmp
  exact cmp div

end SSA.LoopConversion.Divergence.Proofs
