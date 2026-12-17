module

public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Backward
public import Silmaril.SSA.Refinement.UniformSwap.RankBound.Thms
public import Silmaril.SSA.Refinement.RunUniformity.Stall.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankSquare.Thms

/-!
# Well-founded tests of Neel Krishnaswami's effectful square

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

variable {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A}

/-- Run inclusion supplies all finite counts and infinite success.
Only a strict decrease between two infinite ordinals can remain. -/
private theorem tests {a b : CTm T Γ ξ l (.lab m)}
    (le : Ordered J a b) (rank : Designated.Ref.UniformSwap.NoRankDrop J a b)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (j : Test) :
    RankAt I.Mt T.sem j D (a.den γ x) (b.den γ x) p.1 := by
  intro E act U t o q st fit yes
  have cmp := le γ x p had D env st.part
  have words := ((PoolTraces.History.shows_iff.mp cmp.shows) E D q t U o subset_rfl
    st (stopOk_empty _) fit).1
  have inf := cmp.shows.infs E D q t U o subset_rfl st (stopOk_empty _) fit
  by_contra no
  have finite := fun n h => (count_iff n).mpr (PoolTraces.MarkBudget.can_of_histories words ((count_iff n).mp h))
  obtain ⟨s, r, high, drop⟩ := gap_iff_rank.mp ((not_below_iff finite inf).mp (fun ok => no (ok j yes)))
  exact not_lt_of_ge (rank γ x p had D env E U t o q st fit s r high) drop

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
  (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u))
  (rank : Designated.Ref.UniformSwap.NoRankDrop J (t.ssubst (edge h)) (h.ssubst u))

include he hi hw hl ve vt vu vh sq rank

/-- Compare finite original unrollings with their fallback, the entire
converted loop. First shorten the continuation to the fallback. Then
compare the heads under the same continuation on the converted sum. -/
theorem rounds (γ : I.env Γ) (o : Obs) (n : ℕ) (D : Finset A) (x : I.lab m) (r : Part A W T.Fml)
    (env : supp γ ⊆ D) (ent : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)))
    (inv : (x, r) ∈ Machine.namesPost (postD J γ o) D) (j : Test) :
    let d := (h.ssubst (.fix e u)).den γ
    RankAt I.Mt T.sem j D (Tree.cutOff ((UniformDer.withExit e t).den γ) d n x) (d x) r := by
  let eqv := PoolOrders.SC.EqSem.pool T he hi hw hl
  let target := CTm.fix e u
  let d := h.ssubst target
  let after := CTm.pair e target
  have valid := ((CEqLab.refl (E := eqv) he hw ve).fix (CEqLab.refl he hw vu)).left
  have vy : CValidLab L d J := by
    intro g a p ha U hu hp
    rw [show d = h.ssubst target from rfl, CTm.den_ssubst_lab]
    exact SafeAt.bind he hw (target.funSupports_den g) (Finset.subset_union_left.trans hu) hp
      (vh g a p ha U hu hp) (valid g)
  have vy' : ∀ n, CValidLab L (unfoldN e t d n) J := by
    intro b
    induction b with
    | zero => exact vy
    | succ b ih =>
      exact (((CEqLab.refl (E := eqv) he hw ve).pair (CEqLab.refl he hw ih)).slet (CEqLab.refl he hw vt)).left
  have ma := Model.mt_persAct hl hw
  have eqm := Model.mt_equivariant he
  have ni := Model.mt_noInvent hi hw
  dsimp only
  rw [← unfold_den]
  change RankAt I.Mt T.sem j D ((unfoldN e t d n).den γ x) (d.den γ x) r
  induction n generalizing D x r j with
  | zero => exact fun _ _ _ _ _ _ _ _ h => h
  | succ n ih =>
    obtain ⟨⟨O, had⟩, hp⟩ := inv
    let p := (r, o.set O)
    have hx := Finset.union_subset env (SSA.Ref.supp_of_supports_ret ent)
    have safe (i : ℕ) : SafeRetRev I.Mt T.sem D ((unfoldN e t d i).den γ x) r :=
      ((vy' i γ x p had D hx hp).names he hw env hp).conseq
        (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
    have tail : RankAt I.Mt T.sem j D ((unfoldN e t d (n + 1)).den γ x) ((unfoldN e t d 1).den γ x) r := by
      have hv := (vt γ x p had D hx hp).names he hw env hp
      refine rank_bind_right hw ma eqm ni T.sem_smul j (Q := Machine.namesPost (postD (.prod K J) γ p.2))
        (e := (CTm.pair e d).den γ) ?_ (fun _ _ h _ he => ⟨he.1, he.2.trans h⟩)
        ((e.pair (unfoldN e t d n)).funSupports_den γ) env hv (safe (n + 1)) (safe 1)
      rintro i V base z w ⟨⟨R, hm⟩, part⟩ hz
      have ok := ((CEqLab.refl (E := eqv) he hw ve).pair (CEqLab.refl he hw (vy' n))).left
      have sv := (ok γ z (w, p.2.set R) hm V (Finset.union_subset base hz) part).names he hw base part
      refine ⟨sv.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl), ?_⟩
      cases z with
      | inl y => exact fun _ _ _ _ _ _ _ _ h => h
      | inr b =>
        have hs : Supports (↑V : Set A) (Tree.ret (Sum.inr b) : T.Tr (I.lab (.prod k m))) :=
          SSA.Ref.supports_ret_of hz
        change (w, (o.set O).set R) ∈ J.at γ b at hm
        rw [Obs.set_set] at hm
        exact ih V b w base (Machine.supports_ret_inr.mp hs) ⟨⟨R, hm⟩, part⟩ i
    have eq₁ : Tree.bind ((t.ssubst (edge h)).den γ x) (after.den γ) = (unfoldN e t d 1).den γ x := by
      rw [CTm.den_ssubst_lab, Tree.bind_assoc]
      change Tree.bind _ _ = Tree.bind _ _
      congr 1
      funext z
      cases z with
      | inl y => exact Tree.ret_bind _ _
      | inr y =>
        change Tree.bind ((h.ssubst (.snd .stoup)).den γ y) _ = (h.ssubst target).den γ y
        rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc]
        congr 1
        funext a
        exact Tree.ret_bind _ _
    have eq₂ : Tree.bind ((h.ssubst u).den γ x) (after.den γ) = d.den γ x := by
      rw [CTm.den_ssubst_lab, Tree.bind_assoc, show d = h.ssubst target from rfl, CTm.den_ssubst_lab]
      change Tree.bind _ ((unfoldN e u target 1).den γ) = Tree.bind _ (target.den γ)
      rw [unfold_den, show target.den γ = _ from funext (UniformDer.round_loop γ)]
      exact congrArg _ (funext (Tree.dagger_cutOff _ 1))
    have head := rank_bind_left hw ma eqm ni T.sem_smul j (tests sq rank (p := p) had hx j)
      (after.funSupports_den γ) env (eq₁.symm ▸ safe 1)
    rw [eq₁, eq₂] at head
    exact fun E _ U t o q st fit yes =>
      head E U t o q st (fits_one_iff.mp fit) (tail E U t o q st fit yes)

end SSA.LoopConversion.Ranked.Proofs
