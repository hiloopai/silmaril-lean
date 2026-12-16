module

public import Silmaril.SSA.Refinement.NoFault.Domain.Defs

/-! Domain and observation laws for Neel Krishnaswami's SC order.
Independent Silmaril proofs for *ssa-v2*, `notes/concurrent/refinement.md` §§4.5, 4.11. -/

public section

namespace SSA.Refinement.NoFault.Proofs

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d e : Tree (thrSigF A F S).R X} {p : Part A W F}
  {L K : Set (Tree (thrSigF A F S).R X)}

theorem trans (h : On M sem tests L Sp s c d p) (k : On M sem tests L Sp s d e p) :
    On M sem tests L Sp s c e p := by
  refine ⟨h.left, k.right, ?_⟩
  intro E _ B q t T o sub start tok fit
  have a := h.pool E B q t T o sub start tok fit
  have b := k.pool E B q t T o sub start tok (fits_one_iff.mp fit)
  exact ⟨a.base.trans b.base, fun P hP q' hx => b.extra P hP q' (a.extra P hP q' hx)⟩

theorem weaken {tests' : Set (Test A S W F X)} {Sp' : Finset A → Set (Part A W F)}
    (h : On M sem tests L Sp s c d p) (hL : L ⊆ K) (hP : tests' ⊆ tests) (hs : s ⊆ D)
    (hSp : ∀ B, Sp B ⊆ Sp' B) : On M sem tests' K Sp' D c d p := by
  refine ⟨hL h.left, hL h.right, ?_⟩
  intro E _ B q t T o sub start tok fit
  have k := h.pool E B q t T o (hs.trans sub) start (tok.mono hSp) fit
  exact ⟨k.base, fun P hp => k.extra P (hP hp)⟩

theorem on_safe_iff [∀ k, Nominal A (S.Arg k)] :
    On M sem tests {a | M.SafeDRev sem (fun _ => Set.univ) Sp s a p} Sp s c d p ↔
      Observations.Order M sem tests Sp s c d p := by
  constructor
  · intro h
    exact ⟨⟨h.left, h.right, showsLeS_iff.mpr
      (fun E _ B q t T o hd hk ho hf => (h.pool E B q t T o hd hk ho hf).base)⟩,
      fun E _ B q t T o hd hk ho hf => (h.pool E B q t T o hd hk ho hf).extra⟩
  · intro h
    exact ⟨h.base.safe, h.base.safe', fun E _ B q t T o hd hk ho hf =>
      ⟨showsLeS_iff.mp h.base.shows E B q t T o hd hk ho hf, h.extra E B q t T o hd hk ho hf⟩⟩

theorem runTotal {envs : Set (Pool.Env A W F X)} (h : On M sem tests L Sp s c d p)
    (ht : dead ∈ tests) (hd : RunTotal M sem envs Sp s d p) : RunTotal M sem envs Sp s c p := by
  intro E _ B q t T o he sub start tok fit q'
  have cmp := h.pool E B q t T o sub start tok fit
  obtain ⟨nd, ns⟩ := hd E B q t T o he sub start tok (fits_one_iff.mp fit) q'
  exact ⟨fun dx => nd (cmp.base.divAt q' dx), fun sx => ns (cmp.extra dead ht q' sx)⟩

end SSA.Refinement.NoFault.Proofs
