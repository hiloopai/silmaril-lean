module

public import Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder

open Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder
open Silmaril.Logic.Isabelle.Logics.LK0 (Expr)

private theorem seq_injective {k} : Function.Injective (@seqNumber k) := by
  intro a b h
  obtain ⟨hl, hr⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (Expr.number_injective.list_map (Encodable.encode_injective hl))
    (Expr.number_injective.list_map (Encodable.encode_injective hr))

private theorem fact_injective {k} : Function.Injective (@Fact.number k) := by
  intro a b
  cases a <;> cases b <;>
    simp [Fact.number, Nat.pair_eq_pair, Expr.number_injective.eq_iff, seq_injective.eq_iff]

theorem number_injective : Function.Injective Judgment.number := by
  rintro ⟨k, γ, p⟩ ⟨k', γ', p'⟩ h
  simp only [Judgment.number, Nat.pair_eq_pair] at h
  obtain ⟨rfl, hγ, hp⟩ := h
  rw [fact_injective.list_map (Encodable.encode_injective hγ), fact_injective hp]

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder
