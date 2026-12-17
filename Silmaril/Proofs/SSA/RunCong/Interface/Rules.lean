module

public import Silmaril.SSA.RunCong.Interface.Defs
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRFork.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms

/-! Independent proofs for Neel Krishnaswami's §4.15 row 4.
The two comparisons of a bind share just one intermediate tree. -/

public section
namespace SSA.Designated.SC.RunCong.Proofs
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {X Y : Type} [Nominal A X] [Nominal A Y]

theorem anyPost {Q : Post T X} {Sp : Stop T} {D c p}
    (h : Pool.ValidRuns I.Mt T.sem Q Sp D c p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) Sp D c p :=
  h.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)

private theorem anyExit {Q : Post T Y} {J : Post T X} {D c p}
    (h : Pool.ValidRuns I.Mt T.sem (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D c p) :
    Pool.ValidRuns I.Mt T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D c p := by
  apply h.conseq _ (fun _ => subset_rfl)
  rintro d ⟨y | x, r⟩ hr
  · exact trivial
  · exact hr

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
  (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)

include hw hm he hi in
theorem bind (right : BindRight T) : BindRule T (PoolRelRuns T) := by
  intro X Y _ _ Q Q' Sp D sd c c' d d' p hQ _ hSp hd hd' hsd _ h k
  have v : Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
    h.1.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _)
  have v' : Pool.ValidRuns I.Mt T.sem Q Sp D c' p :=
    h.2.1.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _)
  have left := Pool.ValidRuns.bind hw hm he hi T.sem_smul hd hsd v
    (fun u x r hu hx hr => (k u x r hu hx hr).1)
  have last := Pool.ValidRuns.bind hw hm he hi T.sem_smul hd' hsd v'
    (fun u x r hu hx hr => (k u x r hu hx hr).2.1)
  have mid : Pool.EquivR I.Mt T.sem Sp D (Tree.bind c d) (Tree.bind c d') p :=
    ⟨right hQ hSp hd hd' hsd v (fun u x r hu hx hr => (k u x r hu hx hr).2.2.1),
      right hQ hSp hd' hd hsd v (fun u x r hu hx hr => (k u x r hu hx hr).2.2.2)⟩
  exact ⟨left, last, mid.trans (Pool.EquivRet.bind_left hw hm he hi T.sem_smul hd' hsd
    h.2.2 mid.1.valid' (anyPost last))⟩

include hw hm he hi in
theorem dagger (iter : Iter T) : DaggerRule T (PoolRelRuns T) := by
  intro X Y _ _ Q J sc c c' hQ hJ hc hc' body D x p hsc hx _ hp
  have v := fun u a r hu ha hr => (body u a r hu ha hr).1
  have v' := fun u a r hu ha hr => (body u a r hu ha hr).2.1
  have j := fun u a r hu ha hr => anyExit (v u a r hu ha hr)
  have j' := fun u a r hu ha hr => anyExit (v' u a r hu ha hr)
  refine ⟨Pool.ValidRuns.dagger hw hm he hi T.sem_smul (fun _ _ h => hQ h) hc v hsc hx hp,
    Pool.ValidRuns.dagger hw hm he hi T.sem_smul (fun _ _ h => hQ h) hc' v' hsc hx hp, ?_, ?_⟩
  · exact iter hJ hc hc' j j' (fun u a r hu ha hr => (body u a r hu ha hr).2.2.1) hsc hx hp
  · exact iter hJ hc' hc j' j (fun u a r hu ha hr => (body u a r hu ha hr).2.2.2) hsc hx hp

include hw hm he hi in
theorem fork : ForkRule T (PoolRelRuns T) := by
  intro X _ Q Sp D p P Qf k k' _ _ _ v v' child parent
  exact ⟨v, v', Pool.EquivR.fork hw hm he hi T.sem_smul (anyPost v) (anyPost v')
    (fun a ha c b hc hb => (child a ha c b hc hb).2.2)
    (fun a ha c b r hc hb hr => (parent a ha c b r hc hb hr).2.2)⟩

include hw he in
theorem forget : ForgetRule T (PoolRelRuns T) := by
  intro X _ Q D s c c' p hQ hc hc' _ h
  have v := Pool.ValidRuns.forget_const hw he T.sem_smul hc hQ (supports_emptyParts _) h.1
  have v' := Pool.ValidRuns.forget_const hw he T.sem_smul hc' hQ (supports_emptyParts _) h.2.1
  exact ⟨v.names hw, v'.names hw, Pool.EquivR.forget hw he T.sem_smul
    (anyPost v) (anyPost v') h.2.2⟩

end SSA.Designated.SC.RunCong.Proofs
