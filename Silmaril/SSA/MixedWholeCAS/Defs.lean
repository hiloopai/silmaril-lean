module

public import Silmaril.SSA.AtomicVisibility.Mixed.Thms
public import Silmaril.SSA.MixedSCBounds.Refinement.Thms

/-!
# Whole ownership at each compare-and-swap

Independent restriction of Neel Krishnaswami's atomic RA safety clauses.
Only CAS checks whole ownership. The memory and both schedulers are unchanged.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.MixedWholeCAS

open Nom SepAlg RAV RAV.Atomic Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {A F L : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  (sem : RSem A (CMem A F) L) (app : F → Val A → L)

/-- A framed whole token for this address, with no visibility test. -/
def Owns (a : A) (p : APart A F L) : Prop :=
  ∃ f t, Sub (acell L a (ACell.full f t)) p

theorem Owns.mono {a : A} {p p' : APart A F L} (h : Owns a p) (j : Sub p p') : Owns a p' :=
  let ⟨f, t, s⟩ := h
  ⟨f, t, s.trans j⟩

/-- Keep the original CAS obligations for both replies and the continuation. -/
def cas : XCl A (Atomic.asig A) (CMem A F) L (.inr .cas) where
  holds v D V p K := Owns v.1 p ∧ (casCl sem app).holds v D V p K
  mono h c := ⟨c.1, (casCl sem app).mono h c.2⟩
  grow c := ⟨c.1, (casCl sem app).grow c.2⟩
  weaken h c := ⟨c.1, (casCl sem app).weaken h c.2⟩
  frame j c := ⟨c.1.mono ⟨_, join_comm j⟩, (casCl sem app).frame j c.2⟩
  above h c := ⟨c.1, (casCl sem app).above h c.2⟩

/-- Fractional exchange and the other operations retain their original rules. -/
def clauses : XFam A (Atomic.asig A) (CMem A F) L
  | .inr .cas => some (cas sem app)
  | k => Protocols.atFam sem app k

/-- Local tree typing, including the original splitting and recombination
rules for threads and locks. Ghost reads still use the physical heap. -/
abbrev Safe {I X : Type} [Nominal A X] (El : I → Type) [∀ i, Nominal A (El i)] :
    RSafeRel A (signature A F El) (CMem A F) L X :=
  RSafeX (parts A F El) sem (ghostFamily El (State A F) (clauses sem app))

open Silmaril.SSA.MixedSCBounds

/-- Exact comparison after projecting histories to last values. Only
the auxiliary views and histories are hidden. Ghost actions remain. -/
structure Exact {I X : Type} [Nominal A X] {El : I → Type} [∀ i, Nominal A (El i)]
    (c : St A (signature A F El) X × Views A) (m : Mem A) : Prop where
  ra : ¬ RPoolFaults (pool A F El) c m
  scSafe : ¬ (sc A F El).PoolFaults c.1 (erase m)
  agrees : Matches c m
  projects : Projection (pool A F El) (sc A F El) erase (RPoolReaches (pool A F El) c m)
  outcomes : (outR (pool A F El) c m).map (fun O => Option.map (over A).eraseRun '' O) =
    (sc A F El).withSched.out (run c.1) (erase m)
  deadlocks : RPoolDeadlocks9BA (pool A F El) c m ↔ (sc A F El).PoolDeadlocks c.1 (erase m)

end SSA.MixedWholeCAS
