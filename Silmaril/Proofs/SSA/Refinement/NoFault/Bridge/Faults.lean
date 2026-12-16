module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Defs

/-!
# Local faults, stuck observations and the result invariant

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.11–4.12
and `notes/concurrent/invariant-safety.md` §§1.6, 3.2, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`.
Independent results using Krishnaswami's public SC pool definitions.
-/

public section

namespace SSA.Refinement.NoFault.BridgeProofs

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)} {σ τ : Cfg A S W F X} {E : Pool.Env A W F X}
  {q q' : E.Q} {u v : Finset A × Cfg A S W F X × E.Q}

open Pool.LocalOutcomes

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem threadFault_iff :
    ThreadFault M sem D o c p ↔ ThrFault M sem D c p o := by
  constructor
  · rintro ⟨⟨k, a⟩, κ, node, bad⟩
    cases k with
    | inl k =>
      obtain ⟨g, w, hj, no | ⟨B, b, w', st, fresh, no⟩⟩ := Classical.byContradiction bad
      · exact .act node hj no
      · exact .frame node hj st fresh (fun h' he => no ⟨h', he⟩)
    | inr k =>
      cases k with
      | fork => exact .fork node bad
      | stop => exact .stop node (fun Q eq hp => bad ⟨Q, eq, hp⟩)
      | join => exact .join node bad
      | detach => exact .detach node bad
      | newlock => exact .newlock node bad
      | acquire => exact .acquire node bad
      | release => exact .release node bad
      | destroy => exact .destroy node bad
  · intro h
    cases h with
    | act node hj no => exact ⟨_, _, node, fun ok => ok ⟨_, _, hj, .inl no⟩⟩
    | frame node hj st fresh no =>
      exact ⟨_, _, node, fun ok => ok ⟨_, _, hj, .inr ⟨_, _, _, st, fresh, fun ⟨a, ha⟩ => no a ha⟩⟩⟩
    | stop node bad => exact ⟨_, _, node, fun ⟨Q, ho, hp⟩ => bad Q ho hp⟩
    | fork node bad | join node bad | detach node bad | newlock node bad
    | acquire node bad | release node bad | destroy node bad => exact ⟨_, _, node, bad⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem localFault_iff : LocalFault M sem D σ ↔ LFault M sem D σ := by
  simp only [LocalFault, LFault, threadFault_iff]

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem free_iff :
    Free M sem E u ↔ ∀ v, (sys M sem E).Reach u v → ¬ LFault M sem v.1 v.2.1 := by
  simp only [Free, localFault_iff]

omit [∀ k, Nominal A (S.Arg k)] in
theorem on_dead_iff {L : Set (Tree (thrSigF A F S).R X)} :
    On M sem {dead} L Sp s c d p ↔
      c ∈ L ∧ d ∈ L ∧ ShowsLeS M sem Sp s c d p ∧ ShowsStuckS M sem Sp s c d p := by
  constructor
  · intro h
    exact ⟨h.left, h.right, h.shows, fun E _ B q t T o hd hk ho hf =>
      (h.pool E B q t T o hd hk ho hf).extra dead rfl⟩
  · rintro ⟨l, r, four, fifth⟩
    refine ⟨l, r, fun E _ B q t T o hd hk ho hf => ⟨showsLeS_iff.mp four E B q t T o hd hk ho hf, ?_⟩⟩
    rintro _ rfl
    exact fifth E B q t T o hd hk ho hf

end SSA.Refinement.NoFault.BridgeProofs
