module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Lex

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Parse.Fields

private def run {α : Type} (m : P α) (i : Nat) := m.run i

private theorem bind_run {α β : Type} (m : P α) (f : α → P β) (i : Nat) :
    run (m >>= f) i = match run m i with
      | .ok (a, j) => run (f a) j
      | .error e => .error e := by
  simp only [run, StateT.run, bind, StateT.bind, Except.bind]
  cases m i <;> rfl

private theorem pure_run {α : Type} (a : α) (i : Nat) : run (pure a) i = .ok (a, i) := rfl
private theorem get_run (i : Nat) : run get i = .ok (i, i) := rfl
private theorem inc_run (i : Nat) : run (modify (· + 1)) i = .ok ((), i+1) := rfl

variable {ts : Array LToken} {i : Nat} {xs : List LToken}

private theorem lookup (h : ts.toList.drop i = xs) (k : Nat) : ts[i+k]? = xs[k]? := by
  rw [← Array.getElem?_toList, ← List.getElem?_drop, h]

private def Reads (xs : List LToken) (r : RawField) : Prop :=
  (∃ t rest, xs = t :: rest ∧ startsField? t.tok = true) ∧
  ∀ (ts : Array LToken) (i n : Nat) (suffix : List LToken), 64 * xs.length ≤ n →
    ts.toList.drop i = xs ++ suffix → run (moduleField ts n) i = .ok (r, i + xs.length)

public theorem simple : Implements Simple := by
  intro xs f h
  cases h <;> refine ⟨⟨_, _, rfl, rfl⟩, ?_⟩ <;> intro ts i n rest bound h
  all_goals
    cases n with
    | zero => simp at bound
    | succ k =>
      have h0 := lookup h 0
      have h1 := lookup h 1
      have h2 := lookup h 2
      have h3 := lookup h 3
      have h4 := lookup h 4
      simp at h0 h1 h2 h3 h4
      change run _ _ = _
      simp only [moduleField, bind_run, pure_run, startPos, peek, peek2, peekAt, get_run,
        Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, advance, inc_run,
        ident, accept, expect, valType, spanFrom, lastStop, beq_iff_eq, reduceCtorEq, ↓reduceIte]
      rfl

private theorem map_run {α β : Type} (f : α → β) (m : P α) (i : Nat) :
    run (f <$> m) i = match run m i with
      | .ok (a, j) => .ok (f a, j)
      | .error e => .error e := by
  simp only [run, StateT.run, Functor.map, StateT.map]
  cases m i <;> rfl

private theorem stopBracket {z : Loc} (h : ts[i]? = some ⟨.rbracket,z⟩)
    (n s : Nat) (lhs : Instr Loc) :
    run (exprTail ts (n+1) 0 false s lhs .plain) i = .ok ((lhs,.plain),i) := by
  have size : ([:ts.size+1] : Std.Legacy.Range).size = ts.size+1 := by simp [Std.Legacy.Range.size]
  simp only [exprTail, Std.Legacy.Range.forIn_eq_forIn_range', size, List.range'_succ,
    List.forIn_cons, bind_run, peekAt, get_run, Nat.add_zero, h, pure_run]
  rfl

private theorem literal {t : Token} {v : InstrDesc Loc} {l z : Loc} (lit : Literal t v)
    (h : ts[i]? = some ⟨t,l⟩) (hz : ts[i+1]? = some ⟨.rbracket,z⟩) (n : Nat) :
    run (expr ts (n+2) 0 false) i = .ok ((Instr.ofDesc v l,.plain),i+1) := by
  cases lit <;>
    simp only [expr, operand, bind_run, startPos, peekAt, get_run, Nat.add_zero, h, pure_run,
      advance, inc_run, stopBracket hz] <;> rfl

public theorem withLiterals {G : Grammar} (law : Implements G) : Implements (WithLiterals G) := by
  intro xs f g
  cases g with
  | base h => exact law h
  | annotation lit =>
    refine ⟨⟨_, _, rfl, rfl⟩, ?_⟩
    intro ts i n rest bound h
    simp at bound
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    have h0 := lookup h 0
    have h1 := lookup h 1
    have h2 := lookup h 2
    have h3 := lookup h 3
    have h4 := lookup h 4
    have h5 := lookup h 5
    have h6 := lookup h 6
    simp at h0 h1 h2 h3 h4 h5 h6
    have hv := literal lit h5 h6 k
    change run _ _ = _
    simp only [moduleField, bind_run, map_run, pure_run, startPos, peek, peek2, peekAt, get_run,
      Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, hv, h6, advance, inc_run,
      accept, expect, spanFrom, lastStop, beq_iff_eq, ↓reduceIte]
    rfl

/-- A flat pass collecting the *raw* fields of this level only. -/
private inductive Scan : List LToken → List RawField → Prop where
  | nil : Scan [] []
  | semi {xs rs l} : Scan xs rs → Scan (⟨.semi,l⟩ :: xs) rs
  | cons {xs r ys rs} : Reads xs r → Scan ys rs → Scan (xs ++ ys) (r :: rs)

private theorem Scan.skip {rs : List RawField} (s : Scan xs rs) (ls : List Loc) :
    Scan ((ls.map fun l => ⟨.semi,l⟩) ++ xs) rs := by
  induction ls with
  | nil => exact s
  | cons _ _ ih => exact .semi ih

private def body (ts : Array LToken) (n : Nat) (_ : Nat) (acc : Array RawField) :
    P (ForInStep (Array RawField)) := do
  let t ← peek ts
  if t == .semi then let _ ← advance ts; pure (.yield acc)
  else if startsField? t then pure (.yield (acc.push (← moduleField ts n)))
  else pure (.done acc)

private theorem fieldList_eq (n : Nat) : fieldList ts (n+1) = (do
    let raw ← forIn [:ts.size + 1] #[] (body ts n)
    liftE (lowerFields raw.toList)) := by
  simp only [fieldList]; rfl

private theorem headAt {t : LToken} (h : ts.toList.drop i = t :: xs) :
    run (peekAt ts 0) i = .ok (t, i) := by
  simp only [peekAt, bind_run, get_run, lookup h 0, List.getElem?_cons_zero, pure_run]

private def Stops (t : LToken) : Prop := t.tok ≠ .semi ∧ startsField? t.tok = false

private theorem loop {rs : List RawField} (s : Scan xs rs) {stop : LToken} (hs : Stops stop)
    (rest : List LToken) (n : Nat) (acc : Array RawField) (ls : List Nat)
    (h : ts.toList.drop i = xs ++ stop :: rest) (bound : 64 * xs.length ≤ n)
    (enough : xs.length < ls.length) :
    ∃ out, run (forIn ls acc (body ts n)) i = .ok (out,i+xs.length) ∧
      out.toList = acc.toList ++ rs := by
  induction s generalizing i ls acc with
  | nil =>
    cases ls with
    | nil => simp at enough
    | cons a ls =>
      refine ⟨acc, ?_, by simp⟩
      rw [List.forIn_cons]
      simp [body, bind_run, peek, headAt (show ts.toList.drop i = stop :: rest from h),
        pure_run, hs.1, hs.2]
  | semi s ih =>
    cases ls with
    | nil => simp at enough
    | cons a ls =>
      simp only [List.cons_append, List.length_cons] at h bound enough
      obtain ⟨out,hr,ho⟩ := ih (i := i+1) acc ls
        (by rw [← List.drop_drop, h]; rfl) (by omega) (by omega)
      refine ⟨out, ?_, ho⟩
      rw [List.forIn_cons]
      simp [body, bind_run, peek, headAt h, advance, inc_run, hr]
      omega
  | @cons win r ys rs read s ih =>
    obtain ⟨⟨t,tail,rfl,ht⟩,cursor⟩ := read
    cases ls with
    | nil => simp at enough
    | cons a ls =>
      simp only [List.length_append, List.length_cons] at bound enough
      rw [List.append_assoc] at h
      have hr := cursor ts i n _ (by simp; omega) h
      have hn : t.tok ≠ .semi := by intro he; rw [he] at ht; contradiction
      obtain ⟨out,hrec,ho⟩ := ih (i := i+(t :: tail).length) (acc.push r) ls
        (by rw [← List.drop_drop, h, List.drop_left]) (by omega) (by omega)
      refine ⟨out, ?_, by simp [ho]⟩
      rw [List.forIn_cons]
      simp only [List.cons_append] at h
      simp only [List.length_cons] at hrec
      simp [body, bind_run, peek, headAt h, hn, ht, hr, hrec, Nat.add_assoc]
      omega

/-- The raw scan and lowering meet at the same list. Quantifying over the
reversed accumulator lets a complete derivation follow any earlier fields. -/
private def Parsed (xs : List LToken) (fs : Module Loc) : Prop :=
  ∃ rs, Scan xs rs ∧ (∀ acc, lowerFields.go rs acc = .ok (acc.reverse ++ fs))

private theorem fields {fs : Module Loc} (p : Parsed xs fs) {stop : LToken} (hs : Stops stop)
    (rest : List LToken) (n : Nat) (bound : 64 * xs.length < n)
    (h : ts.toList.drop i = xs ++ stop :: rest) :
    run (fieldList ts n) i = .ok (fs,i+xs.length) := by
  obtain ⟨rs,s,lower⟩ := p
  cases n with
  | zero => omega
  | succ n =>
    have len := congrArg List.length h
    simp at len
    obtain ⟨out,hr,ho⟩ := loop s hs rest n #[] (List.range' 0 (ts.size+1)) h
      (by omega) (by simp; omega)
    have size : ([:ts.size+1] : Std.Legacy.Range).size = ts.size+1 := by simp [Std.Legacy.Range.size]
    simp only [fieldList_eq, bind_run, Std.Legacy.Range.forIn_eq_forIn_range', size, hr, ho,
      List.nil_append, lowerFields, lower, List.reverse_nil, liftE, pure_run]

/-- The inner list stops before the brace. Return the closing token lookup
as well, since the enclosing group uses it again to compute its own span. -/
private theorem braces {a b : Loc} {fs : Module Loc} (p : Parsed xs fs) (rest : List LToken)
    (n : Nat) (bound : 64 * xs.length + 1 < n)
    (h : ts.toList.drop i = ⟨.lbrace,a⟩ :: (xs ++ ⟨.rbrace,b⟩ :: rest)) :
    run (bracedFields ts n) i = .ok (⟨fs,⟨a.start,b.stop⟩⟩,i+1+xs.length+1) ∧
    ts[i+1+xs.length]? = some ⟨.rbrace,b⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    have h1 : ts.toList.drop (i+1) = xs ++ ⟨.rbrace,b⟩ :: rest := by
      rw [← List.drop_drop, h]; rfl
    have h2 : ts.toList.drop (i+1+xs.length) = ⟨.rbrace,b⟩ :: rest := by
      rw [← List.drop_drop, h1, List.drop_left]
    have last : ts[i+1+xs.length]? = some ⟨.rbrace,b⟩ := lookup h2 0
    refine ⟨?_,last⟩
    have hf := fields p ⟨by simp, rfl⟩ rest n (by omega) h1
    simp only [bracedFields, bind_run, startPos, headAt h, pure_run, expect, peek,
      beq_self_eq_true, ↓reduceIte, advance, inc_run, hf, headAt h2, spanFrom, lastStop,
      get_run, last]
    rfl

private def ifRaw (g : IfGroup) (fs : Module Loc) : RawField :=
  .if_ g.span (.var g.name) ⟨fs,⟨g.brace.start,g.close.stop⟩⟩

private def elseRaw (g : ElseGroup) (fs : Module Loc) : RawField :=
  .else_ g.span ⟨fs,⟨g.brace.start,g.close.stop⟩⟩

private theorem ifRead (g : IfGroup) {fs : Module Loc} (p : Parsed xs fs) :
    Reads (g.tokens xs) (ifRaw g fs) := by
  refine ⟨⟨_,_,rfl,rfl⟩, ?_⟩
  intro ts i n rest bound h
  simp [IfGroup.tokens] at bound h
  obtain _ | _ | k := n
  · omega
  · omega
  have bh : ts.toList.drop (i+7) = ⟨.lbrace,g.brace⟩ :: (xs ++ ⟨.rbrace,g.close⟩ :: rest) := by
    rw [← List.drop_drop, h]; rfl
  obtain ⟨hb,last⟩ := braces p rest (k+1) (by omega) bh
  simp only [Nat.add_assoc, Nat.reduceAdd] at last
  have h0 := lookup h 0
  have h1 := lookup h 1
  have h2 := lookup h 2
  have h3 := lookup h 3
  have h4 := lookup h 4
  have h5 := lookup h 5
  have h6 := lookup h 6
  simp at h0 h1 h2 h3 h4 h5 h6
  simp only [moduleField, Parse.cond, identOrKeyword?, bind_run, pure_run, startPos, peek,
    peek2, peekAt, get_run, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4,
    h5, h6, advance, inc_run, expect, spanFrom, lastStop, beq_iff_eq, ↓reduceIte, hb]
  simp [IfGroup.tokens, ifRaw, IfGroup.span, last]
  omega

private theorem elseRead (g : ElseGroup) {fs : Module Loc} (p : Parsed xs fs) :
    Reads (g.tokens xs) (elseRaw g fs) := by
  refine ⟨⟨_,_,rfl,rfl⟩, ?_⟩
  intro ts i n rest bound h
  simp [ElseGroup.tokens] at bound h
  cases n with
  | zero => omega
  | succ k =>
    have bh : ts.toList.drop (i+4) = ⟨.lbrace,g.brace⟩ :: (xs ++ ⟨.rbrace,g.close⟩ :: rest) := by
      rw [← List.drop_drop, h]; rfl
    obtain ⟨hb,last⟩ := braces p rest k (by omega) bh
    simp only [Nat.add_assoc, Nat.reduceAdd] at last
    have h0 := lookup h 0
    have h1 := lookup h 1
    have h2 := lookup h 2
    have h3 := lookup h 3
    simp at h0 h1 h2 h3
    simp only [moduleField, bind_run, pure_run, startPos, peek, peek2, peekAt, get_run,
      Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, advance, inc_run, expect,
      spanFrom, lastStop, beq_iff_eq, ↓reduceIte, hb]
    simp [ElseGroup.tokens, elseRaw, ElseGroup.span, last]
    omega

private theorem parsed {G : Grammar} (law : Implements G) {fs : Module Loc}
    (g : Body G xs fs) : Parsed xs fs := by
  induction g with
  | nil => exact ⟨[], .nil, by simp [lowerFields.go]⟩
  | semi _ ih =>
    obtain ⟨rs,s,l⟩ := ih
    exact ⟨rs, .semi s, l⟩
  | plain h _ ih =>
    obtain ⟨rs,s,l⟩ := ih
    exact ⟨_, .cons (law h) s, by simp [lowerFields.go, l]⟩
  | @single g _ t _ _ _ _ p ih =>
    obtain ⟨rs,s,l⟩ := ih
    refine ⟨_, .cons (ifRead g p) s, ?_⟩
    intro acc
    have next := l (⟨.conditional (.var g.name) ⟨t,g.span⟩ none,g.span⟩ :: acc)
    -- A separately derived suffix cannot begin with a raw else.
    cases rs with
    | nil => simpa [ifRaw, lowerFields.go] using next
    | cons r rs =>
      cases r with
      | plain | if_ => simpa [ifRaw, lowerFields.go] using next
      | else_ => simp [lowerFields.go] at next
  | pair g seps e _ _ _ p q ih =>
    obtain ⟨rs,s,l⟩ := ih
    rw [List.append_assoc, List.append_assoc]
    refine ⟨_, .cons (ifRead g p) ((Scan.cons (elseRead e q) s).skip seps), ?_⟩
    simp [ifRaw, elseRaw, lowerFields.go, l, IfGroup.span, ElseGroup.span]

public theorem boundary {G : Grammar} (law : Implements G) {fs : Module Loc}
    (g : Body G xs fs) {t : LToken} {rest : List LToken}
    (h : ts.toList = xs ++ t :: rest) (hsemi : t.tok ≠ .semi) (hstart : startsField? t.tok = false) :
    parseTokens ts = if t.tok = .eof then .ok fs else
      .error ⟨t.loc, "Expecting a module field or the end of the file."⟩ := by
  have len := congrArg List.length h
  simp at len
  have hf := fields (ts := ts) (i := 0) (parsed law g) ⟨hsemi,hstart⟩ rest
    (64 * (ts.size+1)) (by omega) (by simpa using h)
  have he : ts.toList.drop (0+xs.length) = t :: rest := by simp [h]
  change (run (parseModule ts) 0).map Prod.fst = _
  simp only [parseModule, bind_run, hf, expect, peek, headAt he, pure_run, beq_iff_eq]
  by_cases ht : t.tok = .eof
  · simp only [ht, ↓reduceIte, advance, bind_run, headAt he, inc_run, pure_run]; rfl
  · simp only [ht, ↓reduceIte, failHere, bind_run, headAt he]; rfl

public theorem append {G : Grammar} {fs gs : Module Loc} {ys : List LToken}
    (h : Body G xs fs) (k : Body G ys gs) : Body G (xs ++ ys) (fs ++ gs) := by
  induction h with
  | nil => exact k
  | semi _ ih => exact .semi ih
  | plain atom _ ih => rw [List.append_assoc]; exact .plain atom ih
  | single g t _ _ ih => rw [List.append_assoc]; exact .single g t ih
  | pair g ls e t u _ _ _ ih => rw [List.append_assoc]; exact .pair g ls e t u ih

public theorem unexpected {G : Grammar} (law : Implements G) {fs : Module Loc}
    (g : Body G xs fs) {t : LToken} {rest : List LToken} {cs : List Char} {b : ByteArray}
    (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (tokens : Lexemes (source cs) 0 (xs ++ t :: rest))
    (hsemi : t.tok ≠ .semi) (hstart : startsField? t.tok = false) (hend : t.tok ≠ .eof) :
    parseBytes b = .error ⟨t.loc, "Expecting a module field or the end of the file."⟩ := by
  simp only [parseBytes, lex_eq h tokens]
  rw [boundary law g (t := t) (rest := rest ++ [LToken.mk .eof ⟨b.size,b.size⟩])
    (by simp) hsemi hstart, ite_eq_right hend]

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields
