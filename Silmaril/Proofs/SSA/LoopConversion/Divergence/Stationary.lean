module

public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Compactness
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms

/-!
# Divergence with a fixed observer in Neel Krishnaswami's loop square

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

-- These denotation identities follow the finite unrolling proof in LoopConversion.Cuts.
variable {d : CTm T Γ ξ l (.lab m)}

theorem unfold_den (γ : I.env Γ) (n : ℕ) :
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

variable {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
  {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A} {q : E.Q}
  {σ : Cfg A I.sig W T.Fml (I.lab l)} {i : A} {v : T.Tr (I.lab l)}

include he hi hw hl in
private theorem frozen {a b : T.Tr (I.lab l)}
    (le : LeRet I.Mt T.sem D a b p.1)
    (sa : SafeRet I.Mt T.sem D a p.1) (sb : SafeRet I.Mt T.sem D b p.1)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q))
    (hd : (sys I.Mt T.sem E).Div (D, σ.setThr i a p.1, q)) :
    (sys I.Mt T.sem E).Div (D, σ.setThr i b p.1, q) := by
  have cmp : Pool.Le I.Mt T.sem D a b p.1 := ⟨sa, sb, le.shows⟩
  have hk' : Known E.noMv D σ q := ⟨hk.env.noMv, hk.pool, hk.state⟩
  have h := Le.replace hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    T.sem_smul cmp subset_rfl (FMap.val_insert_self _ _ _) (hk'.setThr ht sa.supports)
    (hg.setThr ht sa subset_rfl (stopOk_empty _))
  rw [Cfg.setThr_setThr] at h
  obtain ⟨_, _, path, div⟩ := h.2.2.1 q ⟨_, _, .refl _, hd⟩
  exact Sys.Div.of_sreach (noMv_sreach path) (noMv_div div)

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
include he hi hw hl ve vt vu vh

theorem stationary (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    let run := fun w => (sys I.Mt T.sem E).Div (D, σ.setThr i w p.1, q)
    let old := (CTm.fix e t).den γ x
    let new := (h.ssubst (.fix e u)).den γ x
    (LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m) →
      Ordered J (h.ssubst u) (t.ssubst (edge h)) → run new → run old) ∧
    (LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')) →
      Ordered J (t.ssubst (edge h)) (h.ssubst u) → run old → run new) := by
  obtain ⟨O, hO⟩ := p.2.exists_set
  have inv : (x, p.1) ∈ Machine.namesPost (postD J γ p.2) D := ⟨⟨O, by rw [hO]; exact had⟩, part⟩
  have old := fixed_cuts he hi hw hl (round_valid he hw ve vt)
    (SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env)) (Finset.subset_union_left.trans env)
    inv ht hk hg
  have new := prefixed_cuts he hi hw hl vh (round_valid he hw ve vu) had env part ht hk hg
  let eqv := PoolOrders.SC.EqSem.pool T he hi hw hl
  have id : CEqLab (ξ := ξ) eqv (.prod K J') .stoup .stoup (.prod K J') :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  have stop := ((CEqLab.refl he hw ve).fix id.snd).left
  have a : Ordered J (h.ssubst (.fix e (.snd .stoup))) (.fix e (.snd .stoup)) := by
    intro g y r hr U hu hp
    rw [CTm.den_ssubst_lab, spin_den, spin_den]
    exact quiet g y r hr U hu hp
  have b : Ordered J (.fix e (.snd .stoup)) (h.ssubst (.fix e (.snd .stoup))) := by
    intro g y r hr U hu hp
    rw [CTm.den_ssubst_lab, spin_den, spin_den]
    exact LeRet.bot_conv (quiet g y r hr U hu hp)
  have eq : (CTm.fix e u).den γ = Tree.dagger ((UniformDer.withExit e u).den γ) :=
    funext (UniformDer.round_loop γ)
  dsimp only
  rw [CTm.den_ssubst_lab, UniformDer.round_loop, eq]
  constructor
  · intro fin sq hd
    refine old.2.2.2 fin fun n => ?_
    have cmp := unroll_forward he hi hw hl ve vt vu vh sq stop a n γ x p had D env part
    rw [CTm.den_ssubst_lab, unfold_den, unfold_den, spin_den, spin_den] at cmp
    exact frozen he hi hw hl cmp (new.2.1 n) (old.2.1 n) ht hk hg (new.2.2.1 hd n)
  · intro fin sq hd
    refine new.2.2.2 fin fun n => ?_
    have cmp := unroll_backward he hi hw hl ve vt vu vh sq stop b n γ x p had D env part
    rw [CTm.den_ssubst_lab, unfold_den, unfold_den, spin_den, spin_den] at cmp
    exact frozen he hi hw hl cmp (old.2.1 n) (new.2.1 n) ht hk hg (old.2.2.1 hd n)

end SSA.LoopConversion.Divergence.Proofs
