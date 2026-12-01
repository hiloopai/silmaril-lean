module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Defs

/-! # Ranked test phases: later keys over earlier slots

`Ragged` requires every key after a request to mention that request's
reply (`UsesTop`). Here a later key may test earlier slots only, under a
rank discipline shared by both programs compared.

- `rk : Φ → Nat` ranks operations. A segment at depth `d` sits after `d`
  requests.
- `RankOK rk d q`: a key `q` of a segment at depth `d` has rank at most `d`,
  and either rank exactly `d` or mentions the latest reply.
- `stepKit pe KO K`: as `reqKit`, but the keys of the next segment satisfy
  `KO` instead of `UsesTop`.
- `phaseKit pe rk d k`: a leaf at depth `d` with at most `k` further
  requests. It returns, or issues a request followed by a segment at depth
  `d + 1` whose keys satisfy `RankOK rk (d + 1)`.
- `liftPhase` reads a residual at bound `k` at bound `k + 1`, unchanged.

Every pin on a reflected path at depth `d` then has rank at most `d`, so a
key of rank `d + 1` avoids all of them, whichever program tested them.
With `rk = 0`, `RankOK rk (d + 1)` is `UsesTop`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Pure Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {C : Ty α}

/-- A key of a segment at depth `d`: rank at most `d`, and rank exactly `d`
or mentioning the latest reply. -/
def RankOK (rk : Φ → Nat) (d : Nat) {n : Nat} {Δ : BoundCtx (Ty α) (n + 1)} (q : Query Φ Δ) : Prop :=
  rk q.op ≤ d ∧ (rk q.op = d ∨ q.UsesTop)

/-- Request steps whose next-segment keys satisfy `KO`. -/
noncomputable def stepKit (pe : ε)
    (KO : {n : Nat} → {Δ : BoundCtx (Ty α) (n + 1)} → Query Φ Δ → Prop) (K : LeafKit Φ C) :
    LeafKit Φ C where
  Leaf Γ := ReqStep K Γ
  term L := .let₁ (.op L.g L.a.term) (L.next.term (.id _) (L.next.toFillL K L.fill))
  deriv L := .let₁ (.op (f := L.g) L.a.derivation) (L.next.derivation (.id _) (L.next.toFillL K L.fill))
  ok L := ¬ IsPure pe L.g ∧ L.next.TestsPure pe ∧ (∀ k ∈ L.next.keys, KO k) ∧ L.next.LOK K L.fill
  rename X L := ⟨L.g, L.a.rename X, L.next.mapKeys (X.up _), L.next.mapLF K (X.up _) (X.up _) L.fill⟩

/-- A leaf at depth `d` with at most `k` further requests. -/
noncomputable def phaseKit (pe : ε) (rk : Φ → Nat) : (d k : Nat) → LeafKit Φ C
  | _, 0 => retKit pe
  | d, k + 1 => orKit (retKit pe) (stepKit pe (RankOK rk (d + 1)) (phaseKit pe rk (d + 1) k))

/-- A residual at bound `k`, read at bound `k + 1`. -/
noncomputable def liftPhase (pe : ε) (rk : Φ → Nat) : (d k : Nat) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (phaseKit (Φ := Φ) (C := C) pe rk d k).Leaf Γ →
      (phaseKit (Φ := Φ) (C := C) pe rk d (k + 1)).Leaf Γ
  | _, 0, _, _, x => (Sum.inl x : LeafBody Φ _ C ⊕ _)
  | _, _ + 1, _, _, .inl x => .inl x
  | d, k + 1, _, _, .inr L =>
      .inr (⟨L.g, L.a, L.next, L.next.mapLeaves (liftPhase pe rk (d + 1) k) L.fill⟩ :
        ReqStep (phaseKit pe rk (d + 1) (k + 1)) _)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
