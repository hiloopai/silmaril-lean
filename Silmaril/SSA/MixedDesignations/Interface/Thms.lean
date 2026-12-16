module

public import Silmaril.SSA.MixedDesignations.Interface.Defs
import Silmaril.Proofs.SSA.MixedDesignations.Interface

@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B W} {T : ThrModel I N}

variable {R : Guarded.Ref.SafeRel (packThreads T)}

theorem index_op {k : S.EOp} (s : Spec I k) {fr : Prop} (h : R.OpAt (packSpec s) fr) :
    (indexed T R).OpAt s fr :=
  Proofs.SSA.MixedDesignations.index_op s h

theorem index_observe (h : R.Observe) : (indexed T R).Observe :=
  Proofs.SSA.MixedDesignations.index_observe h

theorem index_join (h : R.Join) : (indexed T R).Join :=
  Proofs.SSA.MixedDesignations.index_join h

theorem index_joinT (h : R.JoinT) : (indexed T R).JoinT :=
  Proofs.SSA.MixedDesignations.index_joinT h

theorem index_detach (h : R.Detach) : (indexed T R).Detach :=
  Proofs.SSA.MixedDesignations.index_detach h

theorem index_acquire {t : Prop} (h : R.Acquire t) : (indexed T R).Acquire t :=
  Proofs.SSA.MixedDesignations.index_acquire h

theorem index_release {t : Prop} (h : R.Release t) : (indexed T R).Release t :=
  Proofs.SSA.MixedDesignations.index_release h

theorem index_destroy (h : R.Destroy) : (indexed T R).Destroy :=
  Proofs.SSA.MixedDesignations.index_destroy h

theorem index_fork (h : R.Fork) : (indexed T R).Fork :=
  Proofs.SSA.MixedDesignations.index_fork h

theorem index_forkT (h : R.ForkT) : (indexed T R).ForkT :=
  Proofs.SSA.MixedDesignations.index_forkT h

theorem index_newlock {t : Prop} (h : R.Newlock t) : (indexed T R).Newlock t :=
  Proofs.SSA.MixedDesignations.index_newlock h

/-- Reindex the complete safety interface in either mode. The
earlier rule lemmas apply unchanged after evaluating the open
terms in contracts, observations and name assertions. -/
def indexSafety {G : Guarded.Ref.Specs (pack I)} {H : Specs I} {μ : Mode}
    (J : Guarded.Ref.Safety (packThreads T) G μ)
    (hs : ∀ k, G.sp k = packSpec (H.sp k)) (hf : G.fresh = H.fresh) : Safety T H μ where
  toSafeRel := indexed T J.toSafeRel
  knMono := J.knMono
  ret := J.ret
  cons := J.cons
  seq := J.seq
  frame := J.frame
  forget := J.forget
  loop := J.loop
  loopT := J.loopT
  op k := index_op (H.sp k) (by rw [← hs, ← hf]; exact J.op k)
  observe := index_observe J.observe
  fork h := index_fork (J.fork h)
  forkT h := index_forkT (J.forkT h)
  join h := index_join (J.join h)
  joinT h := index_joinT (J.joinT h)
  detach := index_detach J.detach
  newlock := index_newlock J.newlock
  acquire := index_acquire J.acquire
  release := index_release J.release
  destroy := index_destroy J.destroy

def indexModed {G : Guarded.Ref.Specs (pack I)} {H : Specs I}
    (J : Guarded.Ref.Safety.Moded (packThreads T) G)
    (hs : ∀ k, G.sp k = packSpec (H.sp k)) (hf : G.fresh = H.fresh) : Safety.Moded T H where
  rel μ := indexSafety (J.rel μ) hs hf
  forget := J.forget

end Silmaril.SSA.MixedDesignations
