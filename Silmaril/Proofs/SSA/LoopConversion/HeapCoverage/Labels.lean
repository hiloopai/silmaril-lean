module

public import Silmaril.SSA.LoopConversion.HeapCoverage.Words
public import Silmaril.SSA.LoopConversion.Ranked.Thms
public import Silmaril.SSA.LoopConversion.Backup.Thms

/-! The observer word argument for an effectful semantic square.
Independent proofs for Neel Krishnaswami's SC labels. -/

public section
namespace SSA.LoopConversion.HeapCoverage.Proofs

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
open scoped ProdAlg

section General

variable {A : Type} [DecidableEq A] [Infinite A]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B (Heap A)} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)
  (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)

include he hi hl ve vt in
theorem backward_of_eq
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt k J h)
    {h₀ : CTm T Γ ξ m' (.lab m)} {u₀ : CTm T Γ ξ (.prod k m') (.lab m')}
    (ch : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) J' h h₀ J)
    (cu : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) (.prod K J') u u₀ J')
    (lh : h₀.Local) (lu : u₀.Local) : Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  have vu := cu.left
  have vh := ch.left
  let E := PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl
  let idk : CTm T Γ ξ k (.lab k) := .stoup
  have vk : CValidLab K idk K := SafeRel.ValidLab.stoup (R := scPart T) scPart_ret K
  have src := CEqLab.refl (E := E) he Heap.w1 vt
  have dst := CEqLab.refl (E := E) he Heap.w1 vu
  have conv := CEqLab.refl (E := E) he Heap.w1 vh
  have ident := CEqLab.refl (E := E) he Heap.w1 vk
  have exit := CEqLab.refl (E := E) he Heap.w1 ve
  intro γ x p mem D hx hp
  have a := (ident.fix src γ x p mem D hx hp).2.2.1.valid
  have b := ((ident.fix cu).slet ch γ x p mem D hx hp).2.2
  change EquivRet _ _ _ (Tree.bind (h.den γ x) _) (Tree.bind (h₀.den γ x) _) _ at b
  let d := CTm.slet (CTm.fix idk u₀) h₀
  have ld : d.Local := ⟨⟨trivial, lu⟩, lh⟩
  have eq : d.den γ x = (base d γ x).thrF :=
    Refinement.UniformDer.lift_local (CTm.den_local hl Heap.w1 d ld γ x)
  have rep : EquivRet I.Mt T.sem D ((h.ssubst (.fix idk u)).den γ x) (base d γ x).thrF p.1 := by
    rw [← eq, CTm.den_ssubst_lab]
    exact b
  have finite := finite_backward he hi Heap.w1 hl vk vt vu vh sq γ x p mem D hx hp
  have pre : LeRet I.Mt T.sem D ((CTm.fix idk t).den γ x) ((h.ssubst (.fix idk u)).den γ x) p.1 := by
    apply (HeapCoverage.leR_iff (Model.mt_localAct hl Heap.w1) T.sem_smul rep).mpr
    refine ⟨a, finite.1, finite.2, ?_⟩
    intro V _ U q i W o inc st _ fit r
    exact Divergence.backward_divAt he hi Heap.w1 hl vk vt vu vh fin sq quiet mem (hx.trans inc) st fit
  have un {m} (w : CTm T Γ ξ (.prod k m) (.lab m)) :
      (CTm.fix idk w).den γ = Tree.dagger (w.den γ) := by
    funext y
    exact Tree.bind_ret _
  rw [CTm.den_ssubst_lab, un t, un u] at pre
  have v1 := (exit.fix src γ x p mem D hx hp).2.2.1.valid
  have v2 := ((exit.fix dst).slet conv γ x p mem D hx hp).2.2.1.valid
  have assoc : Tree.bind (h.den γ x) ((e.fix u).den γ) =
      Tree.bind (Tree.bind (h.den γ x) (Tree.dagger (u.den γ))) (e.den γ) :=
    (Tree.bind_assoc _ _ _).symm
  change ValidRuns _ _ _ _ _ (Tree.bind (h.den γ x) ((e.fix u).den γ)) _ at v2
  rw [CTm.den_ssubst_lab, assoc]
  rw [assoc] at v2
  exact pre.bind_left Heap.w1 (Model.mt_persAct hl Heap.w1) (Model.mt_equivariant he)
    (Model.mt_noInvent hi Heap.w1) T.sem_smul (e.funSupports_den γ)
    (Finset.subset_union_left.trans hx) v1 v2

include he hi hl ve vt vu vh in
theorem backward
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt k J h)
    (lh : h.Local) (lu : u.Local) : Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  exact backward_of_eq he hi hl ve vt fin sq quiet
    (CEqLab.refl he Heap.w1 vh) (CEqLab.refl he Heap.w1 vu) lh lu

include he hi hl ve vt in
theorem simulation_of_eq
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) K J J' t u h)
    (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) J J' h)
    {h₀ : CTm T Γ ξ m' (.lab m)} {u₀ : CTm T Γ ξ (.prod k m') (.lab m')}
    (ch : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) J' h h₀ J)
    (cu : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) (.prod K J') u u₀ J')
    (lh : h₀.Local) (lu : u₀.Local) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) L (.fix e t) (h.ssubst (.fix e u)) J := by
  have vu := cu.left
  have quiet := Ranked.silent he hi Heap.w1 hl K aux
  have f := aux.forward ve vt vu (fun γ x p mem D g r => (sq γ x p mem D g r).2.2.2)
  have b := backward_of_eq he hi hl ve vt fin
    (fun γ x p mem D g r => (sq γ x p mem D g r).2.2.1) quiet ch cu lh lu
  apply (feedback_iff_infinite he hi Heap.w1 hl ve vt vu ch.left sq (Ranked.silent he hi Heap.w1 hl L aux)).mpr
  exact ⟨fun γ x p mem D g r => (b γ x p mem D g r).shows.inf,
    fun γ x p mem D g r => (f γ x p mem D g r).shows.inf⟩

end General

section Standard

open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

theorem standard (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (aux : ForwardBackup (PoolOrders.SC.Std.poolEq A) J J' h) (lh : h.Local) (lu : u.Local) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := show ForwardBackup _ _ _ _ from aux
  exact simulation_of_eq equivariantD16 noInventD16 localActD16 ve vt (finiteBranching _) sq aux
    (CEqLab.refl equivariantD16 Heap.w1 eq.right) (CEqLab.refl equivariantD16 Heap.w1 vu) lh lu

open PrivateStore in
theorem overwrite (j : ℕ) {M : LTyR (thr A).parts [] loc} (own : HasCell M)
    {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
    {e : Label (A := A) l k} {t u : Label (A := A) (.prod k loc) loc}
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K (holds j)) u (holds j))
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M (holds j) t u (put j)) (lu : u.Local) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) ((put j).ssubst (.fix e u)) M := by
  have aux := ForwardBackup.of_equations
    (put_owned j own).forget (stash_snapshot j own) (restore_snapshot j)
    (snapshot_trip j own) (snapshot_project j own) drop_pure
  exact standard ve vt vu sq aux (put_private j).1 lu

end Standard

end SSA.LoopConversion.HeapCoverage.Proofs
