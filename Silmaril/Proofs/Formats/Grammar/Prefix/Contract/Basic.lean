module

public import Silmaril.Formats.Grammar.Prefix.Contract.Defs
import Silmaril.Formats.Grammar.Prefix.Thms

public section

namespace Silmaril.Proofs.Formats.Grammar.Prefix.Contract

open Silmaril.Formats.Grammar.Prefix Silmaril.Formats.Grammar.Prefix.Contract
open Silmaril.Formats.Tokenization (Bytes Family)

variable {α : Type*} {p : Parser α} {G : Family α}

theorem whole_iff (h : Models p (Spec.ofPrefix G)) (input : Bytes) (a : α) :
    whole p input = some a ↔ G a input := by
  have e : whole p input = some a ↔ p input = some (a, []) := by
    unfold whole
    cases p input with
    | none => simp
    | some pair => rcases pair with ⟨b, _ | ⟨c, rest⟩⟩ <;> simp
  rw [e, h]
  simp [Spec.ofPrefix, Silmaril.Formats.Tokenization.Postfix]

theorem observe_grammar (h : Models p (Spec.ofPrefix G)) (input : Bytes) (obs : Observation α) :
    observe p input = some obs ↔
      ∃ bs, G obs.value bs ∧ input = bs ++ obs.rest ∧ obs.stop = bs.length := by
  rw [observe_iff h]
  constructor
  · rintro ⟨⟨bs, hg, e⟩, cs, ec, stop⟩
    have eq : bs = cs := List.append_cancel_right (e.symm.trans ec)
    exact ⟨bs, hg, e, eq ▸ stop⟩
  · rintro ⟨bs, hg, e, stop⟩
    exact ⟨⟨bs, hg, e⟩, bs, e, stop⟩

end Silmaril.Proofs.Formats.Grammar.Prefix.Contract
