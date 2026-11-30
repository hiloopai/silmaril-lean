module

public import Silmaril.Languages.Rust.Token.Group
public import Silmaril.Languages.Rust.Token.Group.Defs
import all Silmaril.Languages.Rust.Token.Group

namespace Silmaril.Languages.Rust

-- The delimiter stack is the projection of the pending physical frames.
-- The proof allows any tree accumulator, including doc attributes and split lifetimes.
private theorem collect_succeeds_iff (eofByte : Nat) (lexemes : List Lexeme)
    (reversed : List TokenTree) (pending : List OpenGroup) :
    (∃ trees, collect eofByte lexemes reversed pending = .ok trees) ↔
      scanPhysicalDelimiters (lexemes.map Lexeme.kind) (pending.map OpenGroup.delim) = some [] := by
  induction lexemes generalizing reversed pending with
  | nil => cases pending <;> simp [collect, scanPhysicalDelimiters]
  | cons lexeme rest ih =>
    obtain ⟨span, kind, text⟩ := lexeme
    cases kind <;> simp [collect, scanPhysicalDelimiters, ih]
    case closeDelim delim =>
      cases pending with
      | nil => simp [scanPhysicalDelimiters]
      | cons frame parents =>
        by_cases h : frame.delim = delim <;> simp [scanPhysicalDelimiters, h, ih]

public theorem Proofs.group_succeeds_iff_balanced (raw : RawStream) :
    (∃ stream, group raw = .ok stream) ↔
      scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) [] = some [] := by
  calc
    _ ↔ ∃ trees, collect raw.eofByte raw.lexemes [] [] = .ok trees := by
      cases h : collect raw.eofByte raw.lexemes [] [] <;> simp [group, h, Except.map]
    _ ↔ _ := collect_succeeds_iff raw.eofByte raw.lexemes [] []

public theorem Proofs.group_preserves_profile_eofByte {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) : stream.profile = raw.profile ∧ stream.eofByte = raw.eofByte := by
  cases hc : collect raw.eofByte raw.lexemes [] [] with
  | error d => simp [group, hc, Except.map] at h
  | ok trees =>
    simp only [group, hc, Except.map, Except.ok.injEq] at h
    subst stream
    exact ⟨rfl, rfl⟩

end Silmaril.Languages.Rust
