module

public import Silmaril.Formats.SExp.EncodingWatFullLexer

@[expose] public section

/-! # The checked WAT lexer's annotation frontend before nested payloads (frozen)

`annotationBodyFuelV0?`, `annotationTailV0?` and `lexGoFullV0` are the definitions of
`annotationBodyFuel?`, `annotationTail?` and `lexGoFull` as they were on main at
`b7d90792e9`, before annotation payloads with nested groups and nested annotations were
accepted. They are copied verbatim, renamed, and never used by a tool. `Thms` states that
the current lexer returns the same result on every input they accepted.
-/

namespace Silmaril.Formats.SExpEncoding.Wat

open Silmaril

def annotationBodyFuelV0? : Nat → (cs : Chars) → Option (AnnotationBody cs)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, c :: r =>
      if hc : c = ')' then
        some ⟨[], r, [], by simp [hc], .done .nil, .nil⟩
      else if hs : IsSpaceChar c then do
        let tail ← annotationBodyFuelV0? fuel r
        some ⟨c :: tail.body, tail.rest, tail.tokens,
          by simp [tail.split],
          by simpa using lex_space (SpaceItem.char hs) tail.lexical,
          tail.balanced⟩
      else if hq : c = '"' then do
        match hp : fullStrBody? r with
        | none => none
        | some (spelling, bytes, rest) =>
            if hl : bytes.length < 2 ^ 32 ∧ followAtomB .core3 true rest = true then do
              let tail ← annotationBodyFuelV0? fuel rest
              let literal := '"' :: (spelling ++ ['"'])
              let hstr : StringLit literal bytes :=
                ⟨spelling, rfl, (fullStrBody?_sound hp).2, hl.1⟩
              let tok : Tok1 .core3 false literal (.atom (.str bytes)) :=
                ⟨.str hstr, by simp [literal]⟩
              some ⟨literal ++ tail.body, tail.rest, .atom (.str bytes) :: tail.tokens,
                by
                  have he := (fullStrBody?_sound hp).1
                  simp [hq, literal, he, tail.split, List.append_assoc],
                lex_tok tok (by
                  have hf := follow_atom_of (p := .core3) (a := .str bytes) hl.2
                  rw [tail.split] at hf
                  exact follow_core_prefix hf) tail.lexical,
                .tok (by simp) (by simp) tail.balanced⟩
            else none
      else if hi : IsIdChar c then
        let spelling := c :: (idRun r).1
        let rest := (idRun r).2
        if hf : followAtomB .core3 false rest = true then do
          let tail ← annotationBodyFuelV0? fuel rest
          let hall : ∀ x ∈ spelling, IsIdChar x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hi
            · exact idRun_idChar r x hx
          let hrun := classify_sound (cs := spelling) (by simp [spelling]) hall
          let tok : Tok1 .core3 false spelling (.atom (classify spelling)) := by
            refine ⟨.idRun hrun, ?_⟩
            have hn := idChar_ne_semi hi
            cases hh : (idRun r).1 <;> simp [spelling, hh, hn]
          let follow : Follow .core3 (.atom (classify spelling)) rest := by
            have h := follow_atom_of (p := .core3) (a := .sym "") hf
            exact h
          some ⟨spelling ++ tail.body, tail.rest, .atom (classify spelling) :: tail.tokens,
            by
              calc
                c :: r = spelling ++ rest := by
                  simpa [spelling, rest] using congrArg (c :: ·) (idRun_append r).symm
                _ = (spelling ++ tail.body) ++ ')' :: tail.rest := by
                  simpa only [List.append_assoc] using congrArg (spelling ++ ·) tail.split,
            lex_tok tok (by
              rw [tail.split] at follow
              exact follow_core_prefix follow) tail.lexical,
            .tok (by simp) (by simp) tail.balanced⟩
        else none
      else none

def annotationTailV0? (cs : Chars) : Option (AnnotationTail cs) := do
  let '@' :: tail := cs | none
  let idc := (idRun tail).1
  let suffix := (idRun tail).2
  if hid : idc ≠ [] then do
    let body ← annotationBodyFuelV0? (suffix.length + 1) suffix
    if hf : followAtomB .core3 false body.body = true then
      if hs : cs = ('@' :: (idc ++ body.body ++ [')'])) ++ body.rest then
        some ⟨'@' :: (idc ++ body.body ++ [')']), body.rest, hs, by
          simpa [List.append_assoc] using SpaceItem.annot
            (.inl ⟨hid, idRun_idChar tail⟩) (follow_atom_of (p := .core3) (a := .sym "") hf) body.lexical body.balanced⟩
      else none
    else none
  else none

/-- The token lexer before the change, calling `annotationTailV0?`; otherwise verbatim
`lexGoFull`. -/
def lexGoFullV0 (p : Profile) : Nat → Chars → Option (List Tok)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, c :: r =>
      if IsSpaceChar c then lexGoFullV0 p n r
      else if c = ';' ∧ r.head? = some ';' then
        match (splitLine p r.tail).2 with
        | none => some []
        | some (_, rest) => lexGoFullV0 p n rest
      else if c = '(' ∧ r.head? = some ';' then
        match blockTail? (r.length + 1) r.tail with
        | none => none
        | some rest => lexGoFullV0 p n rest
      else if c = '(' then
        if p = .core3 ∧ r.head? = some '@' then
          match annotationTailV0? r with
          | none => none
          | some annotation => lexGoFullV0 p n annotation.rest
        else (Tok.lp :: ·) <$> lexGoFullV0 p n r
      else if c = ')' then (Tok.rp :: ·) <$> lexGoFullV0 p n r
      else if c = '"' then
        match fullStrBody? r with
        | none => none
        | some (_b, bytes, rest) =>
          if bytes.length < 2 ^ 32 ∧
              followAtomB p true rest = true then
            (Tok.atom (.str bytes) :: ·) <$> lexGoFullV0 p n rest
          else none
      else if p = .core3 ∧ c = '$' ∧ r.head? = some '"' then
        match quotedIdTail? r with
        | none => none
        | some quoted =>
            if followAtomB p false quoted.rest = true then
              (Tok.atom (.id quoted.name) :: ·) <$> lexGoFullV0 p n quoted.rest
            else none
      else if IsIdChar c then
        if followAtomB p false (idRun r).2 = true then
          (Tok.atom (classify (c :: (idRun r).1)) :: ·) <$> lexGoFullV0 p n (idRun r).2
        else none
      else none

/-- `sexpWatFullExec?` before the change. -/
def sexpWatFullExecV0? (p : Profile) (s : String) : Option SExp :=
  match sexpWatByteExec? p s with
  | some tree => some tree
  | none => (lexGoFullV0 p (s.toList.length + 1) s.toList).bind bracketExec?

end Silmaril.Formats.SExpEncoding.Wat
