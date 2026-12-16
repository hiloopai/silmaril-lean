module

public import Silmaril.SSA.MixedSCBounds.Strong.Thms

/-! A one-sided comparison. Unlike Krishnaswami's `Over`, it
allows additional successful RA steps. -/

@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- At a nonfaulting RA input every strong step with fresh binders lifts.
The converse fault test also covers steps that have no results. -/
structure Below (M : Machine 𝔸 S (Heap 𝔸)) (N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)) : Prop where
  fault : ∀ (k : S.Kind) (a : S.Arg k) V m,
    M.step ⟨k, a⟩ (erase m) = none → N.step ⟨k, (a, V)⟩ m = none
  lift : ∀ (k : S.Kind) (a : S.Arg k) V m, N.step ⟨k, (a, V)⟩ m ≠ none →
    ∀ B b h', M.ActStep ⟨k, a⟩ (erase m) B b h' →
      Disjoint B (supp a) → Disjoint B (supp V) → Disjoint B (supp m) →
      ∃ U m', N.ActStep ⟨k, (a, V)⟩ m B (b, U) m' ∧ erase m' = h'

end Silmaril.SSA.MixedSCBounds
