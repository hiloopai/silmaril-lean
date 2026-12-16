module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Defs
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Names
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Prefixes

/-! Reachable SC pools in Neel Krishnaswami’s *ssa-v2*.
These results require neither W1 nor a safety judgment.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

variable {E : Pool.Env 𝔸 W Fml X} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}

variable {t : 𝔸} {p : Part 𝔸 W Fml}

/-- A pool step learns enough names to support every successor tree, without W1. -/
theorem TreeNames.step {B N : Finset 𝔸} (hs : TreeNames D σ) (st : Step M sem σ g t B N σ') :
    TreeNames (D ∪ N) σ' :=
  Proofs.treeNames_step hs st

/-- On a singleton start it suffices to support the one tree. -/
theorem TreeNames.one {T : Tbl 𝔸 W Fml} {o : Option Fml} (hc : Supports (↑D : Set 𝔸) c) :
    TreeNames D (Cfg.one T t c p o) :=
  Proofs.treeNames_one hc

/-- Tree support persists along a run, even beside a moving environment. -/
theorem TreeNames.reach (hs : TreeNames u.1 u.2.1) (path : (sys M sem E).Reach u v) :
    TreeNames v.1 v.2.1 :=
  Proofs.treeNames_reach hs path

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Every reachable result belongs to the initial thread if no fork-child path can return. -/
theorem childStops_out {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hc : Tree.ChildStops c) (path : (sys M sem E).Reach (D, Cfg.one T t₀ c k o, q) v) :
    v.2.1.out.dom ⊆ {t₀} :=
  Proofs.childStops_out hc path

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A known identifier without a run token cannot acquire one, even across environment moves. -/
theorem noToken_reach (ht : t₀ ∈ u.1) (hn : t₀ ∉ u.2.1.tok.dom) (path : (sys M sem E).Reach u v) :
    t₀ ∈ v.1 ∧ t₀ ∉ v.2.1.tok.dom :=
  Proofs.noToken_reach ht hn path

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Without a principal run token, fault freedom rules out a principal stop.
Only the local fault and indexed return tests remain. -/
theorem okAt_iff {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (h : t₀ ∉ σ.tok.dom) :
    OkAt M sem Q Sp t₀ D σ ↔ ¬ LFault M sem D σ ∧
      ∀ t x p, σ.out.val t = some (x, p) → t = t₀ ∧ (x, p) ∈ Q D :=
  Proofs.okAt_iff h

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- The structural condition discharges the principal-only return post for all starts. -/
theorem childStops_returns {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hc : Tree.ChildStops c) :
    Outbox.Returns M sem (fun _ => Set.univ) Sp D c k :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ _ he =>
    ⟨Finset.mem_singleton.mp (childStops_out hc hr (FMap.mem_dom_of_eq_some he)), Set.mem_univ _⟩

end SSA.Refinement.SchedulerAdequacy
