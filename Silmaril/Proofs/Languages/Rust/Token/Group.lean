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

private theorem literalLeaves_append (left right : List TokenTree) :
    TokenTree.literalLeavesIn (left ++ right) =
      TokenTree.literalLeavesIn left ++ TokenTree.literalLeavesIn right := by
  induction left with
  | nil => simp [TokenTree.literalLeavesIn]
  | cons tree rest ih => simp [TokenTree.literalLeavesIn, ih, List.append_assoc]

-- Walk the open frames from outermost to innermost, then read the current frame.
-- Reverse each accumulator at the tree level to preserve the order within closed groups.
private def collectedLiterals (reversed : List TokenTree) (pending : List OpenGroup) :
    List (Span × Leaf) :=
  (pending.reverse.flatMap fun frame => TokenTree.literalLeavesIn frame.parentReversed.reverse) ++
    TokenTree.literalLeavesIn reversed.reverse

private theorem collectedLiterals_doc (span : Span) (text : String)
    (reversed : List TokenTree) (pending : List OpenGroup) :
    ∃ spelling, collectedLiterals (pushDocAttribute span text reversed) pending =
      collectedLiterals reversed pending ++ [(span, .literal .string spelling)] := by
  simp only [pushDocAttribute]
  split <;>
    simp [collectedLiterals, literalLeaves_append, TokenTree.literalLeavesIn, TokenTree.literalLeaves,
      List.append_assoc]

private theorem collect_literalLeaves (eofByte : Nat) (lexemes : List Lexeme)
    (reversed : List TokenTree) (pending : List OpenGroup) (trees : List TokenTree)
    (h : collect eofByte lexemes reversed pending = .ok trees) :
    let literals := collectedLiterals reversed pending ++ lexemes.filterMap Lexeme.literalLeaf?
    literals.Sublist (TokenTree.literalLeavesIn trees) ∧
      (.docComment ∉ lexemes.map Lexeme.kind → TokenTree.literalLeavesIn trees = literals) := by
  induction lexemes generalizing reversed pending with
  | nil =>
    cases pending <;> simp_all [collect, collectedLiterals]
  | cons lexeme rest ih =>
    obtain ⟨span, kind, text⟩ := lexeme
    cases kind <;> simp only [collect] at h
    case closeDelim delim =>
      cases pending with
      | nil => simp at h
      | cons frame parents =>
        by_cases hDelim : frame.delim = delim
        · simp only [hDelim, ite_true] at h
          simpa [collectedLiterals, literalLeaves_append, TokenTree.literalLeavesIn,
            TokenTree.literalLeaves, List.filterMap_cons, Lexeme.literalLeaf?, List.append_assoc]
            using ih _ _ h
        · simp [hDelim] at h
    case docComment =>
      obtain ⟨spelling, added⟩ := collectedLiterals_doc span text reversed pending
      have included := (ih _ _ h).1
      rw [added] at included
      have skipDoc := (List.sublist_cons_self (span, Leaf.literal .string spelling)
        (rest.filterMap Lexeme.literalLeaf?)).append_left (collectedLiterals reversed pending)
      refine ⟨?_, by simp⟩
      exact skipDoc.trans (by simpa only [List.append_assoc, List.singleton_append] using included)
    all_goals
      simpa [collectedLiterals, literalLeaves_append, TokenTree.literalLeavesIn,
        TokenTree.literalLeaves, List.filterMap_cons, Lexeme.literalLeaf?, List.append_assoc]
        using ih _ _ h

public theorem Proofs.group_literalLeaves {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) :
    (raw.lexemes.filterMap Lexeme.literalLeaf?).Sublist (TokenTree.literalLeavesIn stream.trees) ∧
      (.docComment ∉ raw.lexemes.map Lexeme.kind →
        TokenTree.literalLeavesIn stream.trees = raw.lexemes.filterMap Lexeme.literalLeaf?) := by
  cases hc : collect raw.eofByte raw.lexemes [] [] with
  | error d => simp [group, hc, Except.map] at h
  | ok trees =>
    simp only [group, hc, Except.map, Except.ok.injEq] at h
    subst stream
    simpa [collectedLiterals, TokenTree.literalLeavesIn] using
      collect_literalLeaves raw.eofByte raw.lexemes [] [] trees hc

private theorem quoteDocBody_eq (body : List Char) (out : String) :
    quoteDocBody body out = out ++ Grouping.docQuotedTail body := by
  fun_induction quoteDocBody body out <;>
    simp_all [Grouping.docQuotedTail, String.push_eq_append, -String.append_singleton, String.append_assoc]

private theorem pushDocAttribute_reverse (span : Span) (text : String) (rev : List TokenTree) :
    (pushDocAttribute span text rev).reverse = rev.reverse ++ Grouping.docAttribute span text := by
  simp only [pushDocAttribute, Grouping.docAttribute, quoteDocBody_eq]
  split <;> simp_all [List.append_assoc]

private theorem punctSpacing_joint_iff (span : Span) (rest : List Lexeme) :
    punctSpacing span rest = .joint ↔ JointRawPunctuation span rest := by
  constructor
  · intro h
    unfold punctSpacing at h
    split at h
    · split at h
      · exact .adjacent (by assumption)
      · contradiction
    · contradiction
  · rintro ⟨touches⟩
    simp [punctSpacing, touches]

private theorem punctSpacing_alone_of_not_joint {span : Span} {rest : List Lexeme}
    (h : ¬ JointRawPunctuation span rest) : punctSpacing span rest = .alone := by
  cases he : punctSpacing span rest with
  | alone => rfl
  | joint => exact (h ((punctSpacing_joint_iff span rest).mp he)).elim

private def OpenGroup.forward (frame : OpenGroup) : Grouping.Frame :=
  ⟨frame.delim, frame.span, frame.parentReversed.reverse⟩

private def Grouping.Frame.backward (frame : Grouping.Frame) : OpenGroup :=
  ⟨frame.delim, frame.span, frame.siblings.reverse⟩

private theorem collect_derives (eof : Nat) (input : List Lexeme) (rev : List TokenTree)
    (stack : List OpenGroup) :
    Grouping.Run eof input rev.reverse (stack.map OpenGroup.forward) (collect eof input rev stack) := by
  induction input generalizing rev stack with
  | nil => cases stack <;> first | exact .done | exact .unclosed
  | cons token rest ih =>
    rcases token with ⟨span, kind, text⟩
    cases kind <;> simp only [collect]
    case openDelim delim => exact .opening (ih [] (⟨delim, span, rev⟩ :: stack))
    case closeDelim delim =>
      cases stack with
      | nil => exact .unexpected
      | cons frame parents =>
        rcases frame with ⟨opener, start, siblings⟩
        by_cases h : opener = delim
        · subst opener
          simp only [ite_true, List.map_cons, OpenGroup.forward]
          exact .closing (by simpa using ih (.group delim start span rev.reverse :: siblings) parents)
        · simpa [h, OpenGroup.forward] using
            (Grouping.Run.mismatch (eof := eof) (s := span) (t := text) (rest := rest)
              (children := rev.reverse) (openSpan := start) (siblings := siblings.reverse)
              (parents := parents.map OpenGroup.forward) h)
    case punct c =>
      by_cases h : JointRawPunctuation span rest
      · rw [(punctSpacing_joint_iff span rest).mpr h]
        exact .project (.joint h) (by simpa using ih (.leaf span (.punct c .joint) :: rev) stack)
      · rw [punctSpacing_alone_of_not_joint h]
        exact .project (.alone h) (by simpa using ih (.leaf span (.punct c .alone) :: rev) stack)
    case docComment =>
      exact .project .doc (by
        simpa only [pushDocAttribute_reverse] using (ih (pushDocAttribute span text rev) stack))
    case word =>
      exact .project .word (by simpa using ih (.leaf span (.word text) :: rev) stack)
    case decimal =>
      exact .project .decimal (by simpa using ih (.leaf span (.decimal text) :: rev) stack)
    case literal kind =>
      exact .project .literal (by simpa using ih (.leaf span (.literal kind text) :: rev) stack)
    case lifetime =>
      let mark := TokenTree.leaf ⟨span.startByte, span.startByte + 1⟩ (.punct '\'' .joint)
      let name := TokenTree.leaf ⟨span.startByte + 1, span.endByte⟩ (.word (text.drop 1).toString)
      exact .project .lifetime (by simpa [mark, name, List.append_assoc] using ih (name :: mark :: rev) stack)
    all_goals exact .project (by constructor) (by simpa using ih rev stack)

private theorem collect_of_run {eof : Nat} {input : List Lexeme} {siblings : List TokenTree}
    {stack : List Grouping.Frame} {result : Except Diagnostic (List TokenTree)}
    (h : Grouping.Run eof input siblings stack result) :
    collect eof input siblings.reverse (stack.map Grouping.Frame.backward) = result := by
  induction h with
  | done => simp [collect]
  | unclosed => rfl
  | opening _ ih => exact ih
  | closing _ ih => simpa [collect, Grouping.Frame.backward, List.reverse_append] using ih
  | unexpected => rfl
  | mismatch h => simp [collect, Grouping.Frame.backward, h]
  | project head _ ih =>
    cases head with
    | joint h => simpa [collect, List.reverse_append, (punctSpacing_joint_iff _ _).mpr h] using ih
    | alone h => simpa [collect, List.reverse_append, punctSpacing_alone_of_not_joint h] using ih
    | @doc span text rest =>
      rename_i siblings parents result trees
      have rev := congrArg List.reverse (pushDocAttribute_reverse span text siblings.reverse)
      simp only [List.reverse_reverse] at rev
      simpa only [collect, rev] using ih
    | _ => simpa [collect, List.reverse_append] using ih

public theorem Proofs.group_result_iff (raw : RawStream) (result : Except Diagnostic (List TokenTree)) :
    (group raw).map TokenStream.trees = result ↔ Grouping.Run raw.eofByte raw.lexemes [] [] result := by
  have projected : (group raw).map TokenStream.trees = collect raw.eofByte raw.lexemes [] [] := by
    cases h : collect raw.eofByte raw.lexemes [] [] <;> simp [group, h, Except.map]
  rw [projected]
  exact ⟨fun h => h ▸ collect_derives raw.eofByte raw.lexemes [] [], collect_of_run⟩

end Silmaril.Languages.Rust
