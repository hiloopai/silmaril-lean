module

public import Silmaril.SSA.Refinement.NoFault.Domain.Defs
import Silmaril.Proofs.SSA.Refinement.NoFault.Domain

/-! Domain and observation laws for Neel Krishnaswami's SC order.
Independent Silmaril proofs for *ssa-v2*, `notes/concurrent/refinement.md` §§4.5, 4.11. -/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d e : Tree (thrSigF A F S).R X} {p : Part A W F}
  {L K : Set (Tree (thrSigF A F S).R X)}

theorem On.refl (hc : c ∈ L) : On M sem tests L Sp s c c p :=
  ⟨hc, hc, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨PoolLe.refl _ _ _, fun _ _ _ hx => hx⟩⟩

theorem refl_iff : On M sem tests L Sp s c c p ↔ c ∈ L :=
  ⟨On.left, On.refl⟩

/-- Change the domain without changing a single observation. -/
theorem On.change (h : On M sem tests L Sp s c d p) (hc : c ∈ K) (hd : d ∈ K) :
    On M sem tests K Sp s c d p :=
  ⟨hc, hd, h.pool⟩

/-- At fixed observations, order inclusion is exactly domain inclusion. -/
theorem inclusion_iff :
    (∀ c d, On M sem tests L Sp s c d p → On M sem tests K Sp s c d p) ↔ L ⊆ K :=
  ⟨fun h c hc => (h c c (On.refl hc)).left,
    fun sub _ _ h => h.change (sub h.left) (sub h.right)⟩

/-- Forget the extra tests and domain membership. -/
theorem On.shows (h : On M sem tests L Sp s c d p) : ShowsLeS M sem Sp s c d p :=
  showsLeS_iff.mpr (fun E _ B q t T o hd hk ho hf => (h.pool E B q t T o hd hk ho hf).base)

theorem on_empty_iff :
    On M sem ∅ L Sp s c d p ↔ c ∈ L ∧ d ∈ L ∧ ShowsLeS M sem Sp s c d p :=
  ⟨fun h => ⟨h.left, h.right, h.shows⟩, fun ⟨hc, hd, h⟩ => ⟨hc, hd,
    fun E _ B q t T o sub k tok fit =>
      ⟨showsLeS_iff.mp h E B q t T o sub k tok fit, fun _ hp => False.elim hp⟩⟩⟩

/-- Transitivity requires no safety or machine laws. -/
theorem On.trans (h : On M sem tests L Sp s c d p) (k : On M sem tests L Sp s d e p) :
    On M sem tests L Sp s c e p :=
  Proofs.trans h k

/-- Being below some comparator in a fixed class is downward closed.
This applies to the read-only and deterministic comparator classes of §4.5(ii). -/
theorem On.below (h : On M sem tests L Sp s c d p)
    (hk : ∃ a ∈ K, On M sem tests L Sp s d a p) : ∃ a ∈ K, On M sem tests L Sp s c a p :=
  let ⟨a, ha, cmp⟩ := hk
  ⟨a, ha, h.trans cmp⟩

/-- Enlarge the domain, drop tests and restrict the quantified starts. -/
theorem On.weaken {tests' : Set (Test A S W F X)} {Sp' : Finset A → Set (Part A W F)}
    (h : On M sem tests L Sp s c d p) (hL : L ⊆ K) (hP : tests' ⊆ tests) (hs : s ⊆ D)
    (hSp : ∀ B, Sp B ⊆ Sp' B) : On M sem tests' K Sp' D c d p :=
  Proofs.weaken h hL hP hs hSp

/-- On the revised safety domain this is exactly the tested order. -/
theorem on_safe_iff [∀ k, Nominal A (S.Arg k)] :
    On M sem tests {a | M.SafeDRev sem (fun _ => Set.univ) Sp s a p} Sp s c d p ↔
      Observations.Order M sem tests Sp s c d p :=
  Proofs.on_safe_iff

/-- Run totality is a lower set whenever the family includes joint deadlock. -/
theorem On.runTotal {envs : Set (Pool.Env A W F X)} (h : On M sem tests L Sp s c d p)
    (ht : dead ∈ tests) (hd : RunTotal M sem envs Sp s d p) : RunTotal M sem envs Sp s c p :=
  Proofs.runTotal h ht hd

end SSA.Refinement.NoFault
