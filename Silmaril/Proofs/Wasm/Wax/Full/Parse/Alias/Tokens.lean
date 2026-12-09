module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Parse.Alias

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

private theorem decl {a b c d e : Loc} {x : String} (k : Nat)
    (h : ts.toList.drop i = ⟨.type_, a⟩ :: ⟨.ident x, b⟩ :: ⟨.equal, c⟩ ::
      ⟨.ident "i32", d⟩ :: ⟨.semi, e⟩ :: xs) :
    run (moduleField ts (k+1)) i = .ok (.plain (field x b ⟨a.start,e.stop⟩), i+5) := by
  have h0 := lookup h 0
  have h1 := lookup h 1
  have h2 := lookup h 2
  have h3 := lookup h 3
  have h4 := lookup h 4
  simp at h0 h1 h2 h3 h4
  simp only [moduleField, bind_run, pure_run, startPos, peek, peek2, peekAt, get_run,
    Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, advance, inc_run,
    ident, accept, expect, valType, spanFrom, lastStop, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  rfl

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

/-- One iteration consumes one or five real tokens, or stops on the explicit EOF. -/
private theorem loop {fs : Module Loc} (g : Tokens xs fs) (k : Nat)
    (acc : Array RawField) (ls : List Nat) (h : ts.toList.drop i = xs)
    (enough : xs.length ≤ ls.length) :
    ∃ out j l, run (forIn ls acc (body ts (k+1))) i = .ok (out,j) ∧
      out.toList = acc.toList ++ fs.map RawField.plain ∧ ts.toList.drop j = [⟨.eof,l⟩] := by
  induction g generalizing i ls acc with
  | eof =>
    cases ls with
    | nil => simp at enough
    | cons a ls =>
      refine ⟨acc, i, _, ?_, by simp, h⟩
      rw [List.forIn_cons]
      simp [body, bind_run, peek, headAt h, pure_run, startsField?]
  | semi g ih =>
    cases ls with
    | nil => simp at enough
    | cons a ls =>
      obtain ⟨out,j,l,hrec,ho,he⟩ := ih (i := i+1) acc ls
        (by rw [← List.drop_drop, h]; rfl) (by simpa using enough)
      refine ⟨out,j,l,?_,ho,he⟩
      rw [List.forIn_cons]
      simp [body, bind_run, peek, headAt h, advance, inc_run, hrec]
  | @decl rest fs a b c d e x g ih =>
    cases ls with
    | nil => simp at enough
    | cons t ls =>
      obtain ⟨out,j,l,hrec,ho,he⟩ := ih (i := i+5) (acc.push (.plain (field x b ⟨a.start,e.stop⟩))) ls
        (by rw [← List.drop_drop, h]; rfl) (by simp only [List.length_cons] at enough; omega)
      refine ⟨out,j,l,?_,by rw [ho]; simp,he⟩
      rw [List.forIn_cons]
      simp [body, bind_run, peek, headAt h, startsField?, decl k h, hrec]

private theorem lower (fs acc : Module Loc) :
    lowerFields.go (fs.map RawField.plain) acc = .ok (acc.reverse ++ fs) := by
  induction fs generalizing acc with
  | nil => simp [lowerFields.go]
  | cons f fs ih => simp [lowerFields.go, ih]

public theorem parseTokens_eq {fs : Module Loc} (g : Tokens ts.toList fs) :
    parseTokens ts = .ok fs := by
  obtain ⟨out,j,l,hr,ho,he⟩ := loop (ts := ts) (i := 0) g (64 * ts.size + 62) #[]
    (List.range' 0 (ts.size+1)) (by simp) (by simp)
  have size : ([:ts.size+1] : Std.Legacy.Range).size = ts.size+1 := by simp [Std.Legacy.Range.size]
  have fuel : 64 * (ts.size+1) = (64 * ts.size + 62 + 1) + 1 := by omega
  have done : run (parseModule ts) 0 = .ok (fs,j+1) := by
    simp only [parseModule, bind_run, fuel, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range',
      size, hr, ho, List.nil_append, lowerFields, lower, List.reverse_nil, liftE, pure_run,
      expect, peek, headAt he, beq_self_eq_true, ↓reduceIte, advance, inc_run]
  change (run (parseModule ts) 0).map Prod.fst = _
  rw [done]; rfl

public theorem missing_semi (a b c d e : Loc) (x : String) :
    parseTokens #[⟨.type_, a⟩, ⟨.ident x, b⟩, ⟨.equal, c⟩, ⟨.ident "i32", d⟩, ⟨.eof, e⟩] =
      .error ⟨e, "Expecting ';'."⟩ := by
  let arr : Array LToken := #[⟨.type_, a⟩, ⟨.ident x, b⟩, ⟨.equal, c⟩, ⟨.ident "i32", d⟩, ⟨.eof, e⟩]
  have fail : run (moduleField arr (382+1)) 0 = .error ⟨e, "Expecting ';'."⟩ := by
    simp only [moduleField]
    rfl
  have first : run (peek arr) 0 = .ok (.type_, 0) := rfl
  have stop : run (forIn (List.range' 0 6) #[] (body arr 383)) 0 =
      .error ⟨e, "Expecting ';'."⟩ := by
    rw [List.range'_succ, List.forIn_cons]
    simp [body, bind_run, first, startsField?, fail]
  change (run (parseModule arr) 0).map Prod.fst = _
  simp only [parseModule, bind_run, show 64 * (arr.size+1) = 383+1 from rfl, fieldList_eq,
    Std.Legacy.Range.forIn_eq_forIn_range',
    show ([:arr.size+1] : Std.Legacy.Range).size = 6 by simp [Std.Legacy.Range.size, arr], stop]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias
