module

public import Silmaril.SSA.Refinement.Outbox.Runs
public import Silmaril.SSA.Refinement.Outbox.Transfer
import Silmaril.Proofs.SSA.Refinement.Outbox.Principal
import Silmaril.Proofs.SSA.Refinement.Outbox.Runs
import Silmaril.Proofs.SSA.Refinement.Outbox.Transfer

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

/-- Even after arbitrary interference the original live thread retains its own stop post. -/
theorem principal {σ : Pool.Cfg A S W F X} (hm : Monotone Sp) (hs : M.SafeDRev sem Post Sp s c p)
    (hd : s ⊆ D) (ht : t ∈ D) {K : Finset A}
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q'))
    (hc : σ.pool.val t = some (c', r)) : M.SafeDRev sem (fun _ => Set.univ) Sp K c' r :=
  Proofs.principal hm hs hd ht hr hc

/-- H2 for results. Only the return post must grow. -/
theorem returns_of_safe (hm : Monotone Post) (hs : M.SafeDRev sem Post Sp s c p) :
    Returns M sem Post Sp s c p :=
  Proofs.returns_of_safe hm hs

/-- Separate the safety and stop obligations from the outbox test. -/
theorem valid_of_returns (hm : Monotone Sp) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hv : Returns M sem Post Sp s c p) : Valid M sem Post Sp s c p :=
  Proofs.valid_of_returns hm hs hv

/-- H2 at posts that grow with knowledge. -/
theorem valid_of_safe (hm : Monotone Sp) (hp : Monotone Post) (hs : M.SafeDRev sem Post Sp s c p) :
    Valid M sem Post Sp s c p :=
  Proofs.valid_of_safe hm hp hs

omit [Nominal A F] [Nominal A X] in
/-- For a persistent action, freshness for the action and heap suffices. -/
theorem local_frame {K : Finset A} {σ : Pool.Cfg A S W F X} (hl : Local M K σ)
    (k : S.Kind) (v : S.Arg k) {κ} (hi : σ.pool.val i = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hp : M.PersAct ⟨k, v⟩) {f w w' : W} (hj : Join p.1 f w) {B b}
    (ha : M.ActStep ⟨k, v⟩ w B b w') (hd : Disjoint B (supp (𝔸 := A) (⟨k, v⟩ : S.Act))) :
    ∃ h', Join h' f w' :=
  Proofs.local_frame hl k v hi hp hj ha hd

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
/-- The deposit at a live stop satisfies the stop post at the end of every
suffix, including one starting with `Step.stop` or `Step.stopRest`. -/
theorem stop_after {K K' : Finset A} {σ τ : Pool.Cfg A S W F X}
    (h : StopBound Sp t K σ) (hf : Fits sem σ (E.part q))
    {κ} (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r))
    (hr : (sys M sem E).Reach (K, σ, q) (K', τ, q')) : r ∈ Sp K' :=
  h _ _ ht _ (Proofs.along hr hf).1

/-- H3. The lower safety premise supplies all obligations about faults and
stops. Coverage supplies the return post. -/
theorem valid_down (hw : NomSepAlg.W1 A W) (hle : LeSRev M sem Sp s c c' p)
    (hm : Monotone Sp) (hi : Independent s Post) (hv : Valid M sem Post Sp s c' p) :
    Valid M sem Post Sp s c p :=
  valid_of_returns hm hle.safe (down hw hle hi hv.returns)

/-- Fixed return posts require no W1 assumption. -/
theorem valid_constant (hle : LeSRev M sem Sp s c c' p) (hm : Monotone Sp)
    {P : Set (X × Part A W F)} (hv : Valid M sem (fun _ => P) Sp s c' p) :
    Valid M sem (fun _ => P) Sp s c p :=
  valid_of_returns hm hle.safe (constant hle.shows.finRev hv.returns)

theorem valid_iff (hw : NomSepAlg.W1 A W) (he : EquivSRev M sem Sp s c c' p)
    (hm : Monotone Sp) (hi : Independent s Post) :
    Valid M sem Post Sp s c p ↔ Valid M sem Post Sp s c' p :=
  ⟨valid_down hw he.2 hm hi, valid_down hw he.1 hm hi⟩

end SSA.Refinement.Outbox
