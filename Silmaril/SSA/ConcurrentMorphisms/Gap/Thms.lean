module

public import Silmaril.SSA.ConcurrentMorphisms.Gap.Defs
import Silmaril.Proofs.SSA.ConcurrentMorphisms.Gap

/-! Failure of concurrent refinement despite unconditional sequential agreement. -/

public section

namespace SSA.ConcurrentMorphisms.Gap

open Nom Machine Machine.DetCounter Ref.ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem natural : Natural (𝔸 := 𝔸) code := fun π _ => (smul_freeTake π).symm

theorem held (a : language.Act) : (spec 𝔸).step a .held = some {Res.mk ∅ ((), .held)} :=
  Proofs.held a

theorem absent (a : language.Act) : (spec 𝔸).step a .absent = none :=
  Proofs.absent a

/-- Even the atomic action satisfies the full local action laws. -/
theorem localAct (a : language.Act) : (spec 𝔸).LocalAct a :=
  Proofs.localAct a

/-- Equality of sequential outcomes on *every* world, including the fault. -/
theorem sequential (a : language.Act) (w : DetCounter.Tok) :
    (spec 𝔸).out (Tree.op a) w = (mach 𝔸).out (code a) w :=
  Proofs.sequential a w

/-- Every fixed frame of the precondition permits successful reacquisition. -/
theorem total :
    (mach 𝔸).TripleTotal freeTake {DetCounter.Tok.held} {((), DetCounter.Tok.held)} :=
  Proofs.total

/-- A named environment can take the token in the gap. This is a finite
observation in the model for every choice of known names. -/
theorem separates (D : Finset 𝔸) :
    (mach 𝔸).ACovers (env 𝔸) D (code refresh) .held .absent .held ∧
    ¬ (spec 𝔸).ACovers (env 𝔸) D (Tree.op refresh) .held .absent .held :=
  ⟨(runs_freeTake D).covers, Proofs.cannot_cover D⟩

/-- The same gap prevents refinement of a pure no-op in the common runtime. -/
theorem not_refNom (D : Finset 𝔸) :
    ¬ (mach 𝔸).RefNom D freeTake (Tree.ret ()) .held :=
  fun h => not_agreeNom_ret_freeTake D (agreeNom_iff.mpr ⟨refNom_ret_freeTake D, h⟩)

/-- Delaying the atomic action requires room at the initial part. -/
theorem no_room : ¬ Room DetCounter.Tok.absent DetCounter.Tok.held := by
  intro fits
  obtain ⟨_, j⟩ := fits .held ⟨.held, .inl ⟨rfl, rfl⟩⟩
  cases (join_held j).1

/-- Matching early would require uniform reacquisition. The environment
can hold the token, making this step block. -/
theorem not_uniform_take (t : DetCounter.Tok) : ¬ Updates (mach 𝔸) aTake .absent () t := by
  intro upd
  obtain ⟨_, _, eq⟩ := upd .held .held (.inl ⟨rfl, rfl⟩)
  exact Set.singleton_ne_empty _ (Option.some.inj eq).symm

theorem beside_named (D : Finset 𝔸) : (beside 𝔸).Named D :=
  threadEnv_named mach_equivariant mach_noInvent tok_w1 (by rw [supp_tok]; exact Finset.empty_subset _)

/-- A complete execution. The peer takes and gives back the token
between the two instructions. Both threads return. -/
theorem peer_exit (D : Finset 𝔸) :
    (mach 𝔸).AExits (beside 𝔸) D (code refresh) .held (peer, .absent, .absent)
      ∅ ∅ () .held (Tree.ret (), .absent, .absent) :=
  Proofs.peer_exit D

/-- With the atomic action there is no exit at that environment
state, even up to renaming and restriction. -/
theorem no_peer_exit (D N : Finset 𝔸) (o : Res 𝔸 (Unit × DetCounter.Tok)) :
    ¬ (spec 𝔸).AExitsTo (beside 𝔸) D (Tree.op refresh) .held (peer, .absent, .absent)
      N (Tree.ret (), .absent, .absent) o :=
  Proofs.no_peer_exit D N o

end SSA.ConcurrentMorphisms.Gap
