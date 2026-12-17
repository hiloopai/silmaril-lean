module

public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Backward
public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Frontier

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

theorem forward_divAt (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (sq : Ordered J (h.ssubst u) (t.ssubst (edge h))) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D)
    {U : Tbl A W T.Fml} {o : Option T.Fml} {q' : E.Q} {n : ℕ}
    (hs : Start E D U i p.1 o q) (hf : Fits T.sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q))
    (no : ¬ LiveFeedback I.Mt T.sem ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n) :
    DivAt I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q q' →
      DivAt I.Mt T.sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q q' := by
  let H := invariant he hi hw hl (round_valid he hw ve vt) γ p.2
  obtain ⟨O, hO⟩ := p.2.exists_set
  have inv : (x, p.1) ∈ Machine.namesPost (postD J γ p.2) D := ⟨⟨O, by rw [hO]; exact had⟩, hs.part⟩
  have hg := Finset.subset_union_left.trans env
  have ha : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)) :=
    SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env)
  let c := (UniformDer.withExit e t).den γ
  intro hd
  have cmp := (orders he hi hw hl ve vt vu vh γ p.2 n D x p.1 hg ha inv).1 sq
  have mid := cmp.shows.divAt E D q i U o subset_rfl hs (stopOk_empty _) (fits_one_iff.mp hf) q' hd
  rw [UniformDer.round_loop, ← Tree.dagger_cutOff c n x]
  refine div_front H hg ha inv hs cmp.safe' (fits_one_iff.mp hf) no ?_ mid
  rintro V σ b r hsupp ent hin ht hk good
  refine ⟨Machine.SafeD.dagger H.hcs H.hc hsupp ent hin, fun div => ?_⟩
  obtain ⟨⟨O, hm⟩, hp⟩ := hin
  have hx := Finset.union_subset hsupp (SSA.Ref.supp_of_supports_ret ent)
  have cmp := (stationary he hi hw hl ve vt vu vh quiet (p := (r, p.2.set O)) hm hx hp ht hk good).1 fin sq
  dsimp only at cmp
  rw [Cfg.setThr_self ht, UniformDer.round_loop] at cmp
  exact cmp div

theorem marked
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D)
    {U : Tbl A W T.Fml} {o : Option T.Fml} {n : ℕ}
    (hs : Start E D U i p.1 o q) (hf : Fits T.sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q))
    (no : ¬ LiveFeedback I.Mt T.sem ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n) :
    let old := Infs I.Mt T.sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q
    let new := Infs I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q
    (Ordered J (h.ssubst u) (t.ssubst (edge h)) → new → old) ∧
    (Ordered J (t.ssubst (edge h)) (h.ssubst u) → old → new) := by
  let H := invariant he hi hw hl (round_valid he hw ve vt) γ p.2
  obtain ⟨O, hO⟩ := p.2.exists_set
  have inv : (x, p.1) ∈ Machine.namesPost (postD J γ p.2) D := ⟨⟨O, by rw [hO]; exact had⟩, hs.part⟩
  have hg := Finset.subset_union_left.trans env
  have ha : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)) :=
    SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env)
  let c := (UniformDer.withExit e t).den γ
  have cmp := orders he hi hw hl ve vt vu vh γ p.2 n D x p.1 hg ha inv
  dsimp only
  rw [UniformDer.round_loop, ← Tree.dagger_cutOff c n x]
  constructor
  · intro sq hi
    have mid := (cmp.1 sq).shows.infs E D q i U o subset_rfl hs (stopOk_empty _) (fits_one_iff.mp hf) hi
    exact marks H hg ha inv hs (cmp.1 sq).safe' (fits_one_iff.mp hf) no mid
  · intro sq hi
    have ok : SafeRet I.Mt T.sem D (Tree.cutOff c (Tree.dagger c) n x) p.1 := by
      rw [Tree.dagger_cutOff]
      exact Machine.SafeD.dagger H.hcs H.hc hg ha inv
    exact (cmp.2 sq).shows.infs E D q i U o subset_rfl hs (stopOk_empty _) (fits_one_iff.mp hf)
      (marks H hg ha inv hs ok (fits_one_iff.mp hf) no hi)

end SSA.LoopConversion.Divergence.Proofs
