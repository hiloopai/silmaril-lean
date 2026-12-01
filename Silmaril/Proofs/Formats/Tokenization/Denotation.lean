module

public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Formats.Tokenization.Total

public section

namespace Silmaril.Proofs.Formats.Tokenization
universe u

open Silmaril.Formats.Tokenization

variable {Token : Type u} {R S T : Family Token}

theorem refines_refl : Refines R R := fun ⦃_ _⦄ h => h

theorem refines_trans (hRS : Refines R S) (hST : Refines S T) : Refines R T :=
  fun ⦃_ _⦄ h => hST (hRS h)

theorem refines_antisymm (hRS : Refines R S) (hSR : Refines S R) : R = S :=
  funext fun token => funext fun bytes => propext ⟨@hRS token bytes, @hSR token bytes⟩

theorem refines_meet_iff : Refines T (meet R S) ↔ Refines T R ∧ Refines T S :=
  ⟨fun h => ⟨fun ⦃_ _⦄ ht => (h ht).1, fun ⦃_ _⦄ ht => (h ht).2⟩,
    fun ⟨hr, hs⟩ ⦃_ _⦄ ht => ⟨hr ht, hs ht⟩⟩

theorem join_refines_iff : Refines (join R S) T ↔ Refines R T ∧ Refines S T :=
  ⟨fun h => ⟨fun ⦃_ _⦄ hr => h (Or.inl hr), fun ⦃_ _⦄ hs => h (Or.inr hs)⟩,
    fun ⟨hr, hs⟩ ⦃_ _⦄ h => h.elim (fun h => hr h) (fun h => hs h)⟩

theorem lift_nil {bytes : Bytes} : lift R [] bytes ↔ bytes = [] := Iff.rfl

theorem lift_singleton {token : Token} {bytes : Bytes} :
    lift R [token] bytes ↔ R token bytes := by
  simp [lift]

theorem lift_mono (hRS : Refines R S) : Refines (lift R) (lift S) := by
  intro tokens
  induction tokens with
  | nil => exact fun ⦃_⦄ h => h
  | cons token tokens ih =>
    rintro bytes ⟨head, tail, hHead, hTail, rfl⟩
    exact ⟨head, tail, hRS hHead, ih hTail, rfl⟩

theorem lift_append {left right : List Token} {bytes : Bytes} :
    lift R (left ++ right) bytes ↔
      ∃ l r, lift R left l ∧ lift R right r ∧ bytes = l ++ r := by
  induction left generalizing bytes with
  | nil => simp [lift]
  | cons token left ih =>
    constructor
    · rintro ⟨head, tail, hHead, hTail, rfl⟩
      obtain ⟨l, r, hL, hR, rfl⟩ := ih.mp hTail
      exact ⟨head ++ l, r, ⟨head, l, hHead, hL, rfl⟩, hR, (List.append_assoc ..).symm⟩
    · rintro ⟨_, r, ⟨head, l, hHead, hL, rfl⟩, hR, rfl⟩
      exact ⟨head, l ++ r, hHead, ih.mpr ⟨l, r, hL, hR, rfl⟩, List.append_assoc ..⟩

theorem lift_meet_refines : Refines (lift (meet R S)) (meet (lift R) (lift S)) :=
  refines_meet_iff.mpr ⟨lift_mono (fun ⦃_ _⦄ h => h.1), lift_mono (fun ⦃_ _⦄ h => h.2)⟩

theorem join_refines_lift : Refines (join (lift R) (lift S)) (lift (join R S)) :=
  join_refines_iff.mpr ⟨lift_mono (fun ⦃_ _⦄ h => Or.inl h), lift_mono (fun ⦃_ _⦄ h => Or.inr h)⟩

theorem lift_graph (encode : Token → Bytes) :
    lift (graph encode) = graph (encodeList encode) := by
  funext tokens bytes
  apply propext
  induction tokens generalizing bytes with
  | nil => rfl
  | cons token tokens ih =>
    simp [lift, ih, graph, encodeList]

theorem encodeList_sound {encode : Token → Bytes} (h : Refines (graph encode) R) :
    Refines (graph (encodeList encode)) (lift R) := by
  rw [← lift_graph]
  exact lift_mono h

theorem encodeList_complete {encode : Token → Bytes} (h : Refines R (graph encode)) :
    Refines (lift R) (graph (encodeList encode)) := by
  rw [← lift_graph]
  exact lift_mono h

theorem lift_hasSpelling (h : HasSpelling R) : HasSpelling (lift R) := by
  intro tokens
  induction tokens with
  | nil => exact ⟨[], rfl⟩
  | cons token tokens ih =>
    obtain ⟨head, hHead⟩ := h token
    obtain ⟨tail, hTail⟩ := ih
    exact ⟨head ++ tail, head, tail, hHead, hTail, rfl⟩

theorem hasSpelling_iff_lift : HasSpelling R ↔ HasSpelling (lift R) :=
  ⟨lift_hasSpelling, fun h token =>
    let ⟨bytes, hb⟩ := h [token]; ⟨bytes, lift_singleton.mp hb⟩⟩

theorem hasSpelling_of_encoder {encode : Token → Bytes} (h : Refines (graph encode) R) :
    HasSpelling R := fun token => ⟨encode token, h rfl⟩

theorem lift_ne_nil (h : Positive R) {tokens : List Token} {bytes : Bytes}
    (hne : tokens ≠ []) (hb : lift R tokens bytes) : bytes ≠ [] := by
  cases tokens with
  | nil => exact (hne rfl).elim
  | cons token tokens =>
    obtain ⟨head, tail, hHead, _, rfl⟩ := hb
    exact fun hempty => h hHead (List.append_eq_nil_iff.mp hempty).1

private def leftSpelling (token : Bool) : Bytes := if token then [1] else []
private def rightSpelling (token : Bool) : Bytes := if token then [] else [1]

theorem lift_meet_counterexample :
    ∃ (R S : Family Bool) (tokens : List Bool) (bytes : Bytes),
      meet (lift R) (lift S) tokens bytes ∧ ¬ lift (meet R S) tokens bytes := by
  refine ⟨graph leftSpelling, graph rightSpelling, [false, true], [1], ?_, ?_⟩
  · rw [meet, lift_graph, lift_graph]
    exact ⟨rfl, rfl⟩
  · rintro ⟨head, _, ⟨hl, hr⟩, _, _⟩
    have hn : ([] : Bytes) = [1] := hl.symm.trans hr
    contradiction

theorem lift_join_counterexample :
    ∃ (R S : Family Bool) (tokens : List Bool) (bytes : Bytes),
      lift (join R S) tokens bytes ∧ ¬ join (lift R) (lift S) tokens bytes := by
  refine ⟨graph leftSpelling, graph rightSpelling, [false, true], [], ?_, ?_⟩
  · exact ⟨[], [], Or.inl rfl, ⟨[], [], Or.inr rfl, rfl, rfl⟩, rfl⟩
  · rw [join, lift_graph, lift_graph]
    rintro (h | h) <;> contradiction

end Silmaril.Proofs.Formats.Tokenization
