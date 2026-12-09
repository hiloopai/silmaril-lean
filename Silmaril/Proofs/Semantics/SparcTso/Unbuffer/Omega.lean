module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Lemma41

/-!
# Lemma 4.1's `ω`, in the words of v4

The v4 statement asks for an order isomorphism `ω : P↾A_b → P↾A_w` such that
`ω(x̄ := v) = (y := w)` implies `y = x` and `w = v`, and `b <_P ω(b)`. `IsOmegaV4`
states exactly that of a bijection between the buffer writes and the global
writes; such bijections are the underlying maps of `Balancing`s.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.Semantics.SparcTso.BufPairing

universe v w

variable {Loc : Type v} {Val : Type w}

theorem eq_write_of_isWrite {a : Act Loc Val} (h : a.IsWrite) : ∃ y u, a = .write y u := by
  cases a <;> first | exact absurd h id | exact ⟨_, _, rfl⟩

theorem eq_bufWrite_of_isBufWrite {a : Act Loc Val} (h : a.IsBufWrite) :
    ∃ x v, a = .bufWrite x v := by
  cases a <;> first | exact absurd h id | exact ⟨_, _, rfl⟩

/-- A `Balancing` from a bijection with the v4 properties. -/
def balancingOfV4 {P : TPomset Loc Val} (ω : Ev P Act.IsBufWrite ≃ Ev P Act.IsWrite)
    (hlab : ∀ b x v y u, P.label b.1 = .bufWrite x v → P.label (ω b).1 = .write y u →
      y = x ∧ u = v)
    (hlt : ∀ a b, P.lt (ω a).1 (ω b).1 ↔ P.lt a.1 b.1) (hc : ∀ b, P.lt b.1 (ω b).1) :
    Balancing P where
  toIso :=
    { toEquiv := ω
      lt_iff := hlt
      label_eq := fun b => by
        change P.label (ω b).1 = (P.label b.1).unbuffer
        obtain ⟨x, v, hb⟩ := eq_bufWrite_of_isBufWrite b.2
        obtain ⟨y, u, hw⟩ := eq_write_of_isWrite (ω b).2
        obtain ⟨rfl, rfl⟩ := hlab b x v y u hb hw
        rw [hw, hb]
        rfl }
  lt_apply := hc

theorem balancing_v4_label {P : TPomset Loc Val} (β : Balancing P) (b : Ev P Act.IsBufWrite)
    (x : Loc) (v : Val) (y : Loc) (u : Val) (hb : P.label b.1 = .bufWrite x v)
    (hw : P.label (β.toIso.toEquiv b).1 = .write y u) : y = x ∧ u = v := by
  have := β.toIso.label_eq b
  change P.label (β.toIso.toEquiv b).1 = (P.label b.1).unbuffer at this
  rw [hw, hb] at this
  cases this
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
