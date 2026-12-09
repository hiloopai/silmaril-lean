module

public import Silmaril.Formats.Xml.Sax.Token.Defs
import all Silmaril.Formats.Xml.Sax.Defs

/-! # Agreement of token and tree namespace resolution -/

public section

namespace Silmaril.Proofs.Formats.Xml.Sax

open Silmaril.Formats.Xml Silmaril.Formats.Xml.Sax

theorem resolveElement_eq (fuel off : Nat) (scope : Scope) (n : String)
    (as : List (String × String)) (kids : List RawNode) :
    resolveElement (fuel + 1) scope (.element off n as kids) = (do
      let tag ← resolveTag scope off n as
      let xs ← resolveChildren fuel (tag.scope scope) kids
      return some (tag.element xs)) := by
  simp only [resolveTag, resolveElement, resolveChildren, bind_assoc]
  congr 1
  funext a
  cases qname? n with
  | none => rfl
  | some q =>
    simp only
    cases q.pfx with
    | none => simp only [bind_assoc, pure_bind, Tag.scope, Tag.element]
    | some p =>
      simp only
      cases lookupPrefix (a.1.map (fun d => (d.pfx, d.uri)) ++ scope) (some p) with
      | none => rfl
      | some u => simp only [bind_assoc, pure_bind, Tag.scope, Tag.element]

private theorem bind_ok {α β : Type} (a : α) (f : α → Except Error β) :
    (Except.ok a >>= f) = f a := rfl

private theorem bind_error {α β : Type} (x : Error) (f : α → Except Error β) :
    (Except.error x >>= f) = .error x := rfl

theorem consumeMany_append (stack : List Frame) (xs ys : List Token) :
    consumeMany stack (xs ++ ys) = (do
      let (mid, left) ← consumeMany stack xs
      let (last, right) ← consumeMany mid ys
      return (last, left ++ right)) := by
  induction xs generalizing stack with
  | nil => simp [consumeMany, bind_ok]
  | cons x xs ih => simp [consumeMany, ih, bind_assoc]

private theorem emit_tail (xs : List Node) (es more : List Event) :
    emitOnto xs (es ++ more) = emitOnto xs es ++ more := by
  induction xs, es using emitOnto.induct <;> simp_all [emitOnto]

private theorem emit_tag (t : Tag) (xs ys : List Node) :
    emitFragment (.element (t.element xs) :: ys) =
      .start t :: (emitFragment xs ++ .stop t.key :: emitFragment ys) := by
  rcases t with ⟨⟨q, n⟩, ns, as⟩
  simp only [emitFragment, Tag.element, emitOnto]
  rw [← emit_tail]
  rfl

theorem consume_raw {fuel : Nat} {stack : List Frame} {ns : List RawNode} {xs : List Node}
    (h : resolveChildren fuel (currentScope stack) ns = .ok xs) :
    consumeMany stack (rawTokens ns) = .ok (stack, emitFragment xs) := by
  induction fuel using Nat.strongRecOn generalizing stack ns xs with
  | ind fuel ih =>
    cases fuel with
    | zero => cases h
    | succ f =>
      cases ns with
      | nil => cases h; simp [rawTokens, consumeMany, emitFragment, emitOnto]
      | cons x ns =>
        cases ht : resolveChildren f (currentScope stack) ns with
        | error e =>
          simp only [resolveChildren, ht, bind_error] at h
          cases x <;> try {cases h}
          next off n as kids =>
            cases he : resolveElement f (currentScope stack) (.element off n as kids) with
            | error _ => simp only [he, bind_error] at h; cases h
            | ok o => cases o <;> simp only [he, bind_ok] at h <;> cases h
        | ok tail =>
          have hs := ih f (by omega) ht
          cases x with
          | text _ | cdata _ | comment _ | pi _ _ =>
            simp only [resolveChildren, pure_bind, ht, bind_ok] at h
            cases h
            simp only [rawTokens, consumeMany, consume, hs, bind_ok, emitFragment, emitOnto]; rfl
          | element off n as kids =>
            cases f with
            | zero => cases ht
            | succ g =>
              simp only [resolveChildren, resolveElement_eq, ht, bind_ok] at h
              cases hr : resolveTag (currentScope stack) off n as with
              | error e => simp [hr, bind_error] at h
              | ok tag =>
                simp only [hr, bind_ok] at h
                cases hk : resolveChildren g (tag.scope (currentScope stack)) kids with
                | error e => simp only [hk, bind_error] at h; cases h
                | ok children =>
                  simp only [hk, bind_ok, pure_bind] at h
                  cases h
                  let inner := Frame.mk n tag.key (tag.scope (currentScope stack)) :: stack
                  have hc := ih g (by omega) (stack := inner) hk
                  unfold inner at hc
                  simp only [rawTokens, List.cons_append, consumeMany_append, consumeMany, consume, hr,
                    bind_ok, pure_bind, hs, emit_tag, hc, ite_true]; rfl

theorem parseChars_tokens {cs : List Char} {lim : Limits} {d : Document}
    (h : parseChars cs lim = .ok d) :
    RawAgreement cs lim d := by
  unfold RawAgreement
  unfold parseChars at h
  cases hd : (document lim).run ⟨cs, cs.length⟩ with
  | error _ => simp only [hd, bind_error] at h; cases h
  | ok pair =>
    obtain ⟨raw, last⟩ := pair
    simp only [hd, bind_ok] at h
    cases hr : resolveElement (2 * cs.length + 2) initialScope raw.root with
    | error _ => simp only [hr, bind_error] at h; cases h
    | ok o =>
      simp only [hr, bind_ok] at h
      cases o with
      | none => cases h
      | some e =>
        cases h
        refine ⟨raw, last, rfl, rfl, rfl, rfl, rfl, consume_raw (fuel := 2 * cs.length + 3) ?_⟩
        cases hx : raw.root <;> rw [hx] at hr
        case element =>
          simp only [currentScope, resolveChildren, hr, bind_ok, pure_bind]
          rfl
        all_goals simp only [resolveElement] at hr; cases hr

end Silmaril.Proofs.Formats.Xml.Sax
