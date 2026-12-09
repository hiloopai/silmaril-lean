module

public import Silmaril.Wasm.Wax.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.Defs

/-! # Proofs: every module the fragment parser accepts is splice-free

The domain of the fragment-to-full inclusion is `spliceFree`: no struct type has a field
named `..`. The fragment parser never produces one:

* the lexer emits an identifier token only on the identifier rule, whose first character is
  a letter or `_` (`identLen ('.' :: _) = 0`), so no identifier token is `..`
  (`step_good`, `lex_identsOK`);
* struct type fields are named by `Parse.ident`, which returns the text of an identifier
  token (`post_ident`, …, `post_fields`), and only `typeDefOrAlias`/`typeDefs` build
  `Field.types`.

`Post ts p Q` is a postcondition for the parser monad over a fixed token array.
-/

public section

namespace Silmaril.Wasm.Wax.Proofs.ParseIdents

open Silmaril.Wasm.Wax.Parse Silmaril.Wasm.Wax.Full.Fragment


def Good (r : Except String (Option Tok × Nat)) : Prop :=
  ∀ x n, r = .ok (some (.ident x), n) → x ≠ ".."

theorem good_ite {p : Prop} [Decidable p] {a b : Except String (Option Tok × Nat)}
    (ha : p → Good a) (hb : ¬p → Good b) : Good (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using ha hp
  · simpa only [hp, ↓reduceIte] using hb hp

theorem good_err (e : String) : Good (.error e) := by intro _ _ h; cases h
theorem good_none (n : Nat) : Good (.ok (none, n)) := by intro _ _ h; cases h
theorem good_str (b n) : Good (.ok (some (.str b), n)) := by intro _ _ h; cases h
theorem good_char (b n) : Good (.ok (some (.char b), n)) := by intro _ _ h; cases h
theorem good_int (b n) : Good (.ok (some (.int b), n)) := by intro _ _ h; cases h
theorem good_float (b n) : Good (.ok (some (.float b), n)) := by intro _ _ h; cases h
theorem good_kw (b n) : Good (.ok (some (.kw b), n)) := by intro _ _ h; cases h
theorem good_sym (b n) : Good (.ok (some (.sym b), n)) := by intro _ _ h; cases h
theorem ident_leaf (c : Char) (rest : List Char) (W I F : Nat)
    (h0 : ¬ max W (max I (max F (Lex.identLen (c :: rest)))) = 0)
    (hW : ¬ W = max W (max I (max F (Lex.identLen (c :: rest)))))
    (hI : ¬ I = max W (max I (max F (Lex.identLen (c :: rest)))))
    (hF : ¬ F = max W (max I (max F (Lex.identLen (c :: rest))))) :
    Good (.ok (some (.ident (String.ofList ((c :: rest).take
      (max W (max I (max F (Lex.identLen (c :: rest)))))))),
      max W (max I (max F (Lex.identLen (c :: rest)))))) := by
  intro x n h hx
  cases h
  have hc : c = '.' := by
    have := congrArg (fun s : String => s.toList.head?) hx
    obtain ⟨k, hk⟩ : ∃ k, max W (max I (max F (Lex.identLen (c :: rest)))) = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
    simpa [hk] using this
  subst hc
  have hd : Lex.identLen ('.' :: rest) = 0 := by simp [Lex.identLen, Lex.isLetter]
  rw [hd] at h0 hW hI hF
  omega

theorem step_good (cs : List Char) : Good (Lex.step cs) := by
  unfold Lex.step
  split
  · exact good_err _
  · rename_i c rest
    simp only [bind, Except.bind, pure, Except.pure]
    repeat' (first
      | refine good_ite (fun _ => ?_) (fun _ => ?_)
      | split
      | exact good_err _ | exact good_none _ | exact good_str _ _ | exact good_char _ _
      | exact good_int _ _ | exact good_float _ _ | exact good_kw _ _ | exact good_sym _ _)
    all_goals exact ident_leaf _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›

def Post {α : Type} (ts : Array Token) (p : P α) (Q : α → Prop) : Prop :=
  ∀ n r n', p ts n = .ok (r, n') → Q r

theorem post_bind {α β : Type} {ts : Array Token} {p : P α} {f : α → P β} {Q₁ : α → Prop}
    {Q : β → Prop} (hp : Post ts p Q₁) (hf : ∀ a, Q₁ a → Post ts (f a) Q) :
    Post ts (p >>= f) Q := by
  intro n r n' h
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    exact hf v.1 (hp n v.1 v.2 hv) _ _ _ h

theorem post_pure {α : Type} {ts : Array Token} {a : α} {Q : α → Prop} (h : Q a) :
    Post ts (pure a) Q := by
  intro n r n' e
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure] at e
  cases e; exact h

theorem post_true {α : Type} {ts : Array Token} (p : P α) : Post ts p (fun _ => True) :=
  fun _ _ _ _ => trivial

theorem post_throw {α : Type} {ts : Array Token} {e : String} {Q : α → Prop} :
    Post ts (throw e) Q := fun _ _ _ h => nomatch h

theorem post_fail {α : Type} {ts : Array Token} {m : String} {Q : α → Prop} :
    Post ts (fail m) Q :=
  post_bind (post_true _) fun _ _ => post_throw

theorem post_peek (ts : Array Token) :
    Post ts peek (fun t => t = (ts[0]?.map Token.tok).getD .eof ∨ True) := fun _ _ _ _ => .inr trivial

theorem peekAt_run (k : Nat) (ts : Array Token) (n : Nat) :
    peekAt k ts n = .ok ((ts[n + k]?.map Token.tok).getD .eof, n) := rfl

def IdentsOK (ts : Array Token) : Prop :=
  ∀ (i : Nat) (x : String), (ts[i]?.map Token.tok).getD .eof = .ident x → x ≠ ".."

theorem post_peekAt {ts : Array Token} (h : IdentsOK ts) (k : Nat) :
    Post ts (peekAt k) (fun t => ∀ x, t = .ident x → x ≠ "..") := by
  intro n r n' e x hx
  rw [peekAt_run] at e
  cases e
  exact h _ _ hx

theorem post_ident {ts : Array Token} (h : IdentsOK ts) : Post ts Parse.ident (· ≠ "..") := by
  unfold Parse.ident
  refine post_bind (post_peekAt h 0) fun t ht => ?_
  split
  · exact post_bind (post_true _) fun _ _ => post_pure (ht _ rfl)
  · exact post_fail

theorem post_structField {ts : Array Token} (h : IdentsOK ts) :
    Post ts structField (fun r => r.1 ≠ "..") := by
  unfold structField
  refine post_bind (post_ident h) fun x hx => ?_
  repeat' (first | exact post_pure hx | refine post_bind (post_true _) fun _ _ => ?_)

theorem post_commaList {α : Type} {ts : Array Token} {close : String} {item : P α}
    {Q : α → Prop} (hi : Post ts item Q) :
    ∀ fuel, Post ts (commaList close item fuel) (fun xs => ∀ x ∈ xs, Q x)
  | 0 => post_fail
  | fuel + 1 => by
    unfold commaList
    refine post_bind (post_true _) fun b _ => ?_
    split
    · exact post_pure (by simp)
    · refine post_bind hi fun x hx => post_bind (post_true _) fun b _ => ?_
      split
      · exact post_bind (post_commaList hi fuel) fun xs hxs =>
          post_pure (by simpa [hx] using hxs)
      · exact post_bind (post_true _) fun _ _ => post_pure (by simpa using hx)

theorem post_compType {ts : Array Token} (h : IdentsOK ts) :
    Post ts compType (fun c => compSpliceFree c = true) := by
  unfold compType
  repeat' (first
    | exact post_fail
    | refine post_bind (post_commaList (post_structField h) _) fun fs hfs => ?_
    | exact post_pure (by simp only [compSpliceFree, List.all_eq_true, bne_iff_ne]; exact hfs)
    | exact post_pure rfl
    | refine post_bind (post_true _) fun _ _ => ?_
    | split)

def DefOK : TypeDef ⊕ (String × ValType) → Prop
  | .inl d => compSpliceFree d.comp = true
  | .inr _ => True

theorem post_typeDefOrAlias {ts : Array Token} (h : IdentsOK ts) :
    Post ts typeDefOrAlias DefOK := by
  unfold typeDefOrAlias
  repeat' (first
    | refine post_bind (post_compType h) fun c hc => ?_
    | refine post_bind (post_true _) fun _ _ => ?_
    | split)
  all_goals first | exact post_pure trivial | exact post_pure ‹_›

theorem defs_nil : ∀ d ∈ ([] : List TypeDef), compSpliceFree d.comp = true := by simp

theorem types_single {d : TypeDef} (hr : DefOK (.inl d)) :
    fieldSpliceFree (.types [d]) = true := by
  simp only [fieldSpliceFree, List.all_cons, List.all_nil, Bool.and_true]
  exact hr

theorem spliceFree_cons {f : Field} {fs : List Field} (hf : fieldSpliceFree f = true)
    (hfs : spliceFree fs = true) : spliceFree (f :: fs) = true := by
  simp_all [spliceFree]

theorem post_typeDefs {ts : Array Token} (h : IdentsOK ts) :
    ∀ n, Post ts (typeDefs n) (fun g => ∀ d ∈ g, compSpliceFree d.comp = true)
  | 0 => post_fail
  | n + 1 => by
    unfold typeDefs
    repeat' (first
      | exact post_fail
      | exact post_pure defs_nil
      | refine post_bind (post_typeDefOrAlias h) fun r hr => ?_
      | refine post_bind (post_typeDefs h n) fun g hg => ?_
      | exact post_pure (List.forall_mem_cons.2 ⟨hr, hg⟩)
      | refine post_bind (post_true _) fun _ _ => ?_
      | split)

theorem post_definition {ts : Array Token} (fuel : Nat) (attrs : List Attribute) :
    Post ts (field.definition fuel attrs) (fun f => fieldSpliceFree f = true) := by
  unfold field.definition
  repeat' (first
    | exact post_fail
    | exact post_pure rfl
    | refine post_bind (post_true _) fun _ _ => ?_
    | split)

theorem post_field {ts : Array Token} (h : IdentsOK ts) (fuel : Nat) :
    Post ts (field fuel) (fun f => fieldSpliceFree f = true) := by
  unfold field
  repeat' (first
    | exact post_fail
    | exact post_definition fuel _
    | exact post_pure rfl
    | refine post_bind (post_typeDefOrAlias h) fun r hr => ?_
    | refine post_bind (post_typeDefs h _) fun g hg => ?_
    | exact post_pure (List.all_eq_true.2 hg)
    | exact post_pure (types_single hr)
    | refine post_bind (post_true _) fun _ _ => ?_
    | split)

theorem post_fields {ts : Array Token} (h : IdentsOK ts) (fuel : Nat) :
    ∀ n, Post ts (fields fuel n) (fun fs => spliceFree fs = true)
  | 0 => post_fail
  | n + 1 => by
    unfold fields
    repeat' (first
      | exact post_pure rfl
      | exact post_fields h fuel n
      | refine post_bind (post_field h fuel) fun f hf => ?_
      | refine post_bind (post_fields h fuel n) fun fs hfs => ?_
      | exact post_pure (spliceFree_cons hf hfs)
      | refine post_bind (post_true _) fun _ _ => ?_
      | split)

theorem identsOK_push {acc : Array Token} (h : IdentsOK acc) {t : Tok} (p : Nat)
    (ht : ∀ x, t = .ident x → x ≠ "..") : IdentsOK (acc.push ⟨t, p⟩) := by
  intro i x hx
  rw [Array.getElem?_push] at hx
  split at hx
  · exact ht x (by simpa using hx)
  · exact h i x hx

theorem tokens_identsOK : ∀ (fuel : Nat) (cs : List Char) (pos : Nat) (acc ts : Array Token),
    IdentsOK acc → Lex.tokens fuel cs pos acc = .ok ts → IdentsOK ts
  | _, [], pos, acc, ts, h, e => by
    simp only [Lex.tokens, Except.ok.injEq] at e
    subst e
    exact identsOK_push h pos (fun _ e => nomatch e)
  | 0, _ :: _, _, _, _, _, e => by simp [Lex.tokens] at e
  | fuel + 1, c :: rest, pos, acc, ts, h, e => by
    simp only [Lex.tokens, bind, Except.bind, Except.mapError] at e
    cases hs : Lex.step (c :: rest) with
    | error err => simp [hs] at e
    | ok r =>
      rcases r with ⟨t, n⟩
      simp only [hs] at e
      split at e
      · cases e
      · refine tokens_identsOK fuel _ _ _ ts ?_ e
        rcases t with _ | t
        · exact h
        · exact identsOK_push h pos fun x hx => step_good _ x n (hx ▸ hs)

theorem lex_identsOK {s : String} {ts : Array Token} (h : lex s = .ok ts) : IdentsOK ts :=
  tokens_identsOK _ _ _ _ _ (fun _ _ e => by simp at e) h

theorem parseTokens_spliceFree' {ts : Array Token} {m : Wax.Module} (h : IdentsOK ts)
    (e : parseTokens ts = .ok m) : spliceFree m = true := by
  unfold parseTokens at e
  simp only [ReaderT.run, StateT.run', Functor.map, Except.map] at e
  split at e
  · cases e
  · rename_i v hv
    cases e
    exact post_fields h _ _ 0 v.1 v.2 hv

end Silmaril.Wasm.Wax.Proofs.ParseIdents

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs

open Silmaril.Wasm

theorem spliceFree_of_parseString {s : String} {m : Wax.Module}
    (h : Wax.parseString s = .ok m) : spliceFree m = true := by
  unfold Wax.parseString at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ts hts
    exact Silmaril.Wasm.Wax.Proofs.ParseIdents.parseTokens_spliceFree' (Silmaril.Wasm.Wax.Proofs.ParseIdents.lex_identsOK hts) h

theorem spliceFree_of_parseBytes {b : ByteArray} {m : Wax.Module}
    (h : Wax.parseBytes b = .ok m) : spliceFree m = true := by
  unfold Wax.parseBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · exact spliceFree_of_parseString h

end Silmaril.Wasm.Wax.Full.Fragment.Proofs
