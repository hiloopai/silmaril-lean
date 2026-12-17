module

public import Silmaril.SSA.TotalRunRules.Progress.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms
import Silmaril.Proofs.SSA.TotalRunRules.Local

/-! Silmaril proof of the local-action sketch in Neel Krishnaswami's total-runs.md §3.1. -/

public section

namespace SSA.TotalRunRules

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A}
  {c : Tree (thrSigF A F S).R X} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (h0 : ∀ a w, M.step a w ≠ some ∅)

include hw h0

/-- In a sound named pool, absence of initial autonomous divergence certifies
each local thread for the universal return post. Only actions of this thread
need be local. The surrounding pool can contain arbitrary siblings. -/
theorem local_total_at {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
    {σ : Cfg A S W F X} {q : E.Q} {t : A} (hk : Known E D σ q)
    (hs : Sound M sem E (D, σ, q)) (ht : σ.pool.val t = some (c, p))
    (loc : Machine.Acts (M.LocalNode F) c) (nd : ¬ (sys M sem E).Div (D, σ, q))
    {lvl : F → ℕ} {m : WithTop ℕ} {O : Finset ℕ} :
    M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => ∅) D c p m O :=
  Proofs.local_total_at hw h0 hk hs ht loc nd

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  {Q : Finset A → Set (X × Part A W F)}

include he hs

/-- Recover the certificate needed by the scheduling laws at the original
reservation. A fitting start and support of the input part are essential to
this construction. No conclusion about the specified return post is needed. -/
theorem local_total (loc : Machine.Acts (M.LocalNode F) c) (hp : supp p ⊆ D)
    (st : HasStart S X sem D p) (v : ValidRuns M sem Q (fun _ => ∅) D c p)
    (nd : Quiet M sem D c p) :
    M.SafeDTotRev True sem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅) D c p ⊤ ∅ :=
  Proofs.local_total hw h0 he hs loc hp st v nd

/-- For valid local code, testing every named observer adds nothing to the
quiet test, even at parts with no start. -/
theorem local_noDivAt_iff (loc : Machine.Acts (M.LocalNode F) c) (hp : supp p ⊆ D)
    (v : ValidRuns M sem Q (fun _ => ∅) D c p) :
    NoDivAt M sem (fun _ => ∅) D c p ↔ Quiet M sem D c p :=
  Proofs.local_noDivAt_iff hw h0 he hs loc hp v

end SSA.TotalRunRules
