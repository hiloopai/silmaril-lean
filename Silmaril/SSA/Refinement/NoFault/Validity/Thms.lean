module

public import Silmaril.SSA.Refinement.NoFault.Defs
import Silmaril.Proofs.SSA.Refinement.NoFault.Free

/-! Domain and observation laws for Neel Krishnaswami's SC order.
Independent Silmaril proofs for *ssa-v2*, `notes/concurrent/refinement.md` §§4.5, 4.11. -/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d e : Tree (thrSigF A F S).R X} {p : Part A W F}
  {L K : Set (Tree (thrSigF A F S).R X)}
variable {E : Pool.Env A W F X} {q : E.Q} {σ : Cfg A S W F X}
  {u v : Finset A × Cfg A S W F X × E.Q}

open Pool.LocalOutcomes

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem Free.now (h : Free M sem E u) : ¬ LocalFault M sem u.1 u.2.1 :=
  h _ (.refl _)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem Free.reach (h : Free M sem E u) (hr : (sys M sem E).Reach u v) : Free M sem E v :=
  fun _ tail => h _ (hr.trans tail)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Any transition-closed set excluding local faults is contained in Free. -/
theorem Free.coind {I : Finset A × Cfg A S W F X × E.Q → Prop} (hu : I u)
    (safe : ∀ v, I v → ¬ LocalFault M sem v.1 v.2.1)
    (stable : ∀ v w, I v → (sys M sem E).tr v w → I w) : Free M sem E u :=
  Proofs.coind hu safe stable

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Stopping the observer cannot introduce a local fault. -/
theorem Free.halt (h : Free M sem E (D, σ, q)) (H : E.Q → Prop) (b : Bool) :
    Free M sem (E.halt H) (D, σ, (q, b)) :=
  Proofs.halt h H b

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- More known names can only restrict fresh fault witnesses and runs. -/
theorem Free.more (h : Free M sem E (s, σ, q)) (hd : s ⊆ D) : Free M sem E (D, σ, q) :=
  Proofs.more h hd

/-- The revised invariant implies fixed-environment freedom from local faults. -/
theorem good_free (hg : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) : Free M sem E u :=
  Proofs.good_free hg

/-- The revised safety domain embeds without machine assumptions. -/
theorem Domain.of_safe (h : M.SafeDRev sem (fun _ => Set.univ) Sp s c p) :
    Domain M sem Sp s c p :=
  Proofs.of_safe h

/-- The original safety domain embeds too. -/
theorem Domain.of_original (h : M.SafeD sem (fun _ => Set.univ) Sp s c p) :
    Domain M sem Sp s c p :=
  Proofs.of_original h

/-- More names and a larger stop set reduce the collection of starts. -/
theorem Domain.weaken {Sp' : Finset A → Set (Part A W F)} (h : Domain M sem Sp s c p)
    (hs : s ⊆ D) (hSp : ∀ B, Sp B ⊆ Sp' B) : Domain M sem Sp' D c p :=
  ⟨h.supports.mono hs, fun E _ B q t T o sub k tok fit =>
    h.free E B q t T o (hs.trans sub) k (tok.mono hSp) fit⟩

theorem Order.weaken {Sp' : Finset A → Set (Part A W F)} {tests' : Set (Test A S W F X)}
    (h : Order M sem tests Sp s c d p) (ht : tests' ⊆ tests)
    (hs : s ⊆ D) (hSp : ∀ B, Sp B ⊆ Sp' B) : Order M sem tests' Sp' D c d p :=
  On.weaken h (fun _ ha => Domain.weaken ha hs hSp) ht hs hSp

/-- An old tested comparison remains true on the no-fault domain. -/
theorem of_observations (h : Observations.Order M sem tests Sp s c d p) :
    Order M sem tests Sp s c d p :=
  (on_safe_iff.mpr h).change (Domain.of_safe h.base.safe) (Domain.of_safe h.base.safe')

/-- On two revised-safe trees the orders with the same tests agree exactly. -/
theorem on_safe (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hd : M.SafeDRev sem (fun _ => Set.univ) Sp s d p) :
    Order M sem tests Sp s c d p ↔ Observations.Order M sem tests Sp s c d p :=
  ⟨fun h => on_safe_iff.mp (h.change hc hd), of_observations⟩

/-- Dropping all tests retains the four-clause comparison on a larger domain. -/
theorem of_four (h : LeSRev M sem Sp s c d p) : Order M sem ∅ Sp s c d p :=
  of_observations (Observations.empty_iff.mpr h)

theorem of_original_four (h : Pool.LeS M sem Sp s c d p) : Order M sem ∅ Sp s c d p :=
  on_empty_iff.mpr ⟨Domain.of_original h.safe, Domain.of_original h.safe', h.shows⟩

/-- With the original safety premises the old and new four-clause orders coincide. -/
theorem on_original (hc : M.SafeD sem (fun _ => Set.univ) Sp s c p)
    (hd : M.SafeD sem (fun _ => Set.univ) Sp s d p) :
    Order M sem ∅ Sp s c d p ↔ Pool.LeS M sem Sp s c d p :=
  ⟨fun h => ⟨hc, hd, h.shows⟩, of_original_four⟩

theorem equiv_refl_iff : EquivS M sem Sp s c c p ↔ Domain M sem Sp s c p :=
  ⟨fun h => h.1.left, fun hc => ⟨On.refl hc, On.refl hc⟩⟩

theorem EquivS.symm (h : EquivS M sem Sp s c d p) : EquivS M sem Sp s d c p :=
  ⟨h.2, h.1⟩

theorem EquivS.trans (h : EquivS M sem Sp s c d p) (k : EquivS M sem Sp s d e p) :
    EquivS M sem Sp s c e p :=
  ⟨On.trans h.1 k.1, On.trans k.2 h.2⟩

end SSA.Refinement.NoFault
