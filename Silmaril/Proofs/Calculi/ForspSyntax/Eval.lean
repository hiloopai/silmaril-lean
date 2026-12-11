module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.ForspSyntax.Eval
import Silmaril.Proofs.Calculi.ForspSyntax.Reader

/-! # From text to a core computation and its input -/

namespace Silmaril.Calculi.ForspSyntax.Proofs

open Forsp

public theorem parse_iff (r : Reader) (text : String) (xs : Forms) :
    parse r text = .ok xs ↔ lex r text = .ok xs.tokens := by
  constructor
  · unfold parse
    cases e : lex r text with
    | error err => intro h; cases h
    | ok ts => intro h; rw [tokens_of_parseTokens ts xs h]
  · intro h
    rw [parse, h]
    exact parseTokens_tokens xs

public theorem evalFile_iff {S D P R : Type} (r : Reader) (a : Alphabet S D)
    (eval : Obj S D P → List (Obj S D P) → R) (text : String) (out : R) :
    evalFile r a eval text = .ok out ↔ ∃ xs : Forms, ∃ body input,
      lex r text = .ok xs.tokens ∧ xs.read a = body :: input ∧ eval body input = out := by
  constructor
  · unfold evalFile readText
    cases hp : parse r text with
    | error err => intro h; cases h
    | ok xs =>
      simp only [Except.map]
      cases hs : xs.read (P := P) a with
      | nil => intro h; cases h
      | cons body input =>
        intro h
        exact ⟨xs, body, input, (parse_iff ..).mp hp, hs, Except.ok.inj h⟩
  · rintro ⟨xs, body, input, h, hs, he⟩
    simp [evalFile, readText, (parse_iff ..).mpr h, Except.map, hs, he]

public theorem quoteOnlyText?_spec (text target : String) (h : quoteOnlyText? text = some target) :
    ∃ xs, parse {} text = .ok xs ∧ (xs.expand .tick).Printable { macros := .quoteOnly } ∧
      (xs.expand .tick).render = target := by
  unfold quoteOnlyText? at h
  cases hp : parse {} text with
  | error e => simp [hp, Except.toOption] at h
  | ok xs =>
    simp [hp, Except.toOption] at h
    exact ⟨xs, rfl, h⟩

private theorem label_object (v : String ⊕ Int64) (i : Nat) :
    Reference.label (object v) i = (object v, i) := by
  cases v <;> rfl

private theorem objects_binding (b : Binding) (key : String) :
    (b.leaf key).objects (P := Reference.Prim) reference =
      [.sym "quote", object (reference.word key), .sym b.name] := by
  cases b <;> rfl

public theorem macro_resolves (b : Binding) (key : String) (xs : Forms) (i : Nat)
    (rel : PrimSpec String Int64 Reference.Prim Reference.World) (st : Reference.State)
    (k : List (Reference.Value × Env String Int64 Reference.Prim)) (v : Reference.Value)
    (hv : lookup b.name st.env = some v) :
    Runs Reference.rules rel 2
      ⟨.code (Reference.label (Obj.list ((Forms.leaf (b.leaf key) xs).read reference)) i).1, st, k⟩
      (.more ⟨.force v (Reference.label (Obj.list (xs.read reference)) (i + 3)).1,
        { st with stack := object (reference.word key) :: st.stack }, k⟩) := by
  have ne : b.name ≠ Reference.rules.quote := by cases b <;> decide
  simp only [Forms.read, objects_binding, List.cons_append, List.nil_append, Obj.list,
    List.foldr_cons, Reference.label, label_object]
  exact .step .quote (.step (.resolve ne hv) .zero)

end Silmaril.Calculi.ForspSyntax.Proofs
