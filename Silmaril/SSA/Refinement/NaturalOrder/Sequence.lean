module

public import Silmaril.SSA.Refinement.Outbox.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Sequence

/-! A sequencing argument for Neel Krishnaswami's *ssa-v2*, concurrent
invariant safety §1.4. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.NaturalOrder

open Nom SepAlg Pool Outbox
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s D K : Finset A} {q q' : E.Q} {t i : A} {T : Tbl A W F} {o : Option F}
  {p r g : Part A W F} {x : X} {σ τ : Pool.Cfg A S W F X}
  {c : Tree (thrSigF A F S).R X} {k : X → Tree (thrSigF A F S).R X}
  {P Q : Set (X × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] in
/-- A post on every reachable outbox also bounds each live return.
Executing that one unmarked step needs no scheduling hypothesis. -/
theorem live_return [MulAction (FinPerm A) E.Q] {Sp : Finset A → Set (Part A W F)}
    (hv : Returns M sem (fun _ => P) Sp s c p)
    (hd : s ⊆ D) (he : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q'))
    (fit : Fits sem σ (E.part q')) (ht : σ.pool.val i = some (Tree.ret x, r)) :
    i = t ∧ (x, r) ∈ P :=
  Proofs.live_return hv hd he ho hf hr fit ht

/-- Sequence a partially safe prefix with a continuation safe on the *reachable*
return post. No safety premise is needed for the composite. -/
theorem valid_bind (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) s c p)
    (hc : Tree.ChildStops c) (hv : Returns M sem (fun _ => P) (fun _ => ∅) s c p)
    (hk : ∀ K, s ⊆ K → ∀ x r, (x, r) ∈ P → M.SafeDRev sem (fun _ => Q) (fun _ => ∅) K (k x) r)
    (sup : Supports (↑s : Set A) (c.bind k)) :
    Valid M sem (fun _ => Q) (fun _ => ∅) s (c.bind k) p :=
  Proofs.valid_bind hs hc hv hk sup

end SSA.Refinement.NaturalOrder
