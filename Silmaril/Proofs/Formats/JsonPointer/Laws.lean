module

public import Silmaril.Formats.JsonPointer.Defs
public import Silmaril.Formats.JsonPointer.Obs

/-!
# Proofs of RFC 6901 JSON Pointer syntax, evaluation, and observational extensionality laws

Proves:
1. Syntax round-trip (`unescapeToken_escapeToken`, `parse_render`, `render_injective`,
   `parse_eq_ok_root_iff`, and canonical decimal array-index parsing `parseArrayToken_natToArrayToken`).
2. Step-offset shifting (`resolveAux_shift`, `shiftResolveError_inj`).
3. Full biconditional observational extensionality for `OrderedJson`
   (`orderedJson_extEq_iff_pointerObsEq`), raw UTF-8 JSON byte documents
   (`orderedJsonBytes_pointerObsEq_iff` and plain/fragment/JSON-string byte variants),
   generic `ExtensionalJsonCarrier` extensionality (`carrier_extensional_of_pointerObsEq`),
   a concrete non-reflexive byte-document witness (`nonReflexiveByteDocs_obsEq`), and a
   duplicate-key unobservability counterexample (`duplicateKey_values_unobservable`).
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonPointer.Laws

open Silmaril.Formats.JsonPointer

universe u v

/-! ## §1 Syntax round-trip laws -/

private def escapeCharList : List Char → List Char
  | [] => []
  | c :: cs =>
    (if c == '~' then ['~', '0']
     else if c == '/' then ['~', '1']
     else [c]) ++ escapeCharList cs

private theorem escapeTokenChars_eq (tok : String) :
    escapeTokenChars tok = escapeCharList tok.toList := by
  unfold escapeTokenChars
  induction tok.toList with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, escapeCharList, ih]

private theorem unescapeChars_cons_ne (offset : Nat) (acc : List Char) (c : Char)
    (rest : List Char) (hc : c ≠ '~') :
    unescapeChars offset acc (c :: rest) = unescapeChars (offset + 1) (c :: acc) rest := by
  cases rest with
  | nil =>
    conv => lhs; unfold unescapeChars
    split
    · contradiction
    · rename_i h; cases h; exact absurd rfl hc
    · rename_i h; cases h
    · rename_i h; cases h
    · rename_i h; cases h
    · rename_i h; cases h; rfl
  | cons c2 rest2 =>
    conv => lhs; unfold unescapeChars
    split
    · contradiction
    · rename_i h; cases h
    · rename_i h; cases h; exact absurd rfl hc
    · rename_i h; cases h; exact absurd rfl hc
    · rename_i h; cases h; exact absurd rfl hc
    · rename_i h; cases h; rfl

private theorem unescapeChars_escapeCharList :
    ∀ (cs acc : List Char) (offset : Nat),
      unescapeChars offset acc (escapeCharList cs) = .ok (acc.reverse ++ cs)
  | [], acc, offset => by simp [escapeCharList, unescapeChars]
  | c :: cs, acc, offset => by
    unfold escapeCharList
    by_cases h1 : c = '~'
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append, unescapeChars]
      rw [unescapeChars_escapeCharList cs ('~' :: acc) (offset + 2)]
      simp
    · by_cases h2 : c = '/'
      · subst h2
        have hne : ('/' == '~') = false := rfl
        simp only [hne, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, List.cons_append,
          List.nil_append, unescapeChars]
        rw [unescapeChars_escapeCharList cs ('/' :: acc) (offset + 2)]
        simp
      · have hne1 : (c == '~') = false := beq_false_of_ne h1
        have hne2 : (c == '/') = false := beq_false_of_ne h2
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        rw [unescapeChars_cons_ne offset acc c (escapeCharList cs) h1]
        rw [unescapeChars_escapeCharList cs (c :: acc) (offset + 1)]
        simp

theorem unescapeToken_escapeToken (tok : String) :
    unescapeToken (escapeToken tok) = .ok tok := by
  unfold unescapeToken escapeToken
  rw [String.toList_ofList, escapeTokenChars_eq, unescapeChars_escapeCharList]
  simp [Functor.map, Except.map]

private theorem parseTokensAux_cons_ne (offset : Nat) (curTok : List Char)
    (accToks : List String) (c : Char) (rest : List Char) (h1 : c ≠ '~') (h2 : c ≠ '/') :
    parseTokensAux offset curTok accToks (c :: rest) =
      parseTokensAux (offset + 1) (c :: curTok) accToks rest := by
  cases rest with
  | nil =>
    conv => lhs; unfold parseTokensAux
    split
    · contradiction
    · rename_i h; cases h; exact absurd rfl h2
    · rename_i h; cases h; exact absurd rfl h1
    · rename_i h; cases h
    · rename_i h; cases h
    · rename_i h; cases h
    · rename_i h; cases h; rfl
  | cons c2 rest2 =>
    conv => lhs; unfold parseTokensAux
    split
    · contradiction
    · rename_i h; cases h; exact absurd rfl h2
    · rename_i h; cases h
    · rename_i h; cases h; exact absurd rfl h1
    · rename_i h; cases h; exact absurd rfl h1
    · rename_i h; cases h; exact absurd rfl h1
    · rename_i h; cases h; rfl

private theorem parseTokensAux_escapeCharList_append :
    ∀ (cs curTok : List Char) (rest : List Char) (accToks : List String) (offset : Nat),
      parseTokensAux offset curTok accToks (escapeCharList cs ++ rest) =
        parseTokensAux (offset + (escapeCharList cs).length) (cs.reverse ++ curTok) accToks rest
  | [], curTok, rest, accToks, offset => by
    simp [escapeCharList]
  | c :: cs, curTok, rest, accToks, offset => by
    unfold escapeCharList
    by_cases h1 : c = '~'
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        parseTokensAux, List.length_cons, List.reverse_cons, List.append_assoc]
      rw [parseTokensAux_escapeCharList_append cs ('~' :: curTok) rest accToks (offset + 2)]
      have hlen : offset + 2 + (escapeCharList cs).length =
          offset + ((escapeCharList cs).length + 1 + 1) := by omega
      rw [hlen]
    · by_cases h2 : c = '/'
      · subst h2
        have hne : ('/' == '~') = false := rfl
        simp only [hne, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, List.cons_append,
          List.nil_append, parseTokensAux, List.length_cons, List.reverse_cons, List.append_assoc]
        rw [parseTokensAux_escapeCharList_append cs ('/' :: curTok) rest accToks (offset + 2)]
        have hlen : offset + 2 + (escapeCharList cs).length =
            offset + ((escapeCharList cs).length + 1 + 1) := by omega
        rw [hlen]
      · have hne1 : (c == '~') = false := beq_false_of_ne h1
        have hne2 : (c == '/') = false := beq_false_of_ne h2
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.reverse_cons, List.append_assoc]
        rw [parseTokensAux_cons_ne offset curTok accToks c (escapeCharList cs ++ rest) h1 h2]
        rw [parseTokensAux_escapeCharList_append cs (c :: curTok) rest accToks (offset + 1)]
        have hlen : offset + 1 + (escapeCharList cs).length =
            offset + ((escapeCharList cs).length + 1) := by omega
        rw [hlen]

private theorem parseTokensAux_renderTokens :
    ∀ (tok : String) (rest : List String) (accToks : List String) (offset : Nat),
      parseTokensAux offset [] accToks
        (escapeCharList tok.toList ++ rest.flatMap (fun t => '/' :: escapeTokenChars t)) =
      .ok (accToks.reverse ++ tok :: rest)
  | tok, [], accToks, offset => by
    simp only [List.flatMap_nil, List.append_nil]
    have h := parseTokensAux_escapeCharList_append tok.toList [] [] accToks offset
    simp only [List.append_nil] at h
    rw [h]
    simp [parseTokensAux]
  | tok, next :: rest, accToks, offset => by
    simp only [List.flatMap_cons]
    rw [parseTokensAux_escapeCharList_append]
    simp only [List.append_nil, List.cons_append, parseTokensAux, List.reverse_reverse,
      String.ofList_toList]
    rw [escapeTokenChars_eq]
    rw [parseTokensAux_renderTokens next rest (tok :: accToks)
      (offset + (escapeCharList tok.toList).length + 1)]
    simp

theorem parse_render (ptr : JsonPointer) : parse (render ptr) = .ok ptr := by
  rcases ptr with ⟨tokens⟩
  cases tokens with
  | nil => rfl
  | cons tok rest =>
    unfold parse render
    simp only [List.flatMap_cons, List.cons_append, String.toList_ofList]
    rw [escapeTokenChars_eq]
    rw [parseTokensAux_renderTokens tok rest [] 1]
    rfl

theorem render_injective {p q : JsonPointer} (h : render p = render q) : p = q := by
  have hp := parse_render p
  have hq := parse_render q
  rw [h] at hp
  rw [hp] at hq
  exact Except.ok.inj hq

private theorem parseTokensAux_ne_nil :
    ∀ (cs cur : List Char) (acc : List String) (off : Nat) (out : List String),
      parseTokensAux off cur acc cs = .ok out → out ≠ []
  | [], cur, acc, _, out, h => by
    simp only [parseTokensAux, Except.ok.injEq] at h
    rw [← h]; simp
  | '/' :: xs, cur, acc, off, out, h =>
    parseTokensAux_ne_nil xs [] (String.ofList cur.reverse :: acc) (off + 1) out h
  | '~' :: [], _, _, _, _, h => by simp [parseTokensAux] at h
  | '~' :: '0' :: xs, cur, acc, off, out, h =>
    parseTokensAux_ne_nil xs ('~' :: cur) acc (off + 2) out h
  | '~' :: '1' :: xs, cur, acc, off, out, h =>
    parseTokensAux_ne_nil xs ('/' :: cur) acc (off + 2) out h
  | '~' :: c :: xs, cur, acc, off, out, h => by
    by_cases h0 : c = '0'
    · subst h0; exact parseTokensAux_ne_nil xs ('~' :: cur) acc (off + 2) out h
    · by_cases h1 : c = '1'
      · subst h1; exact parseTokensAux_ne_nil xs ('/' :: cur) acc (off + 2) out h
      · unfold parseTokensAux at h
        split at h
        · contradiction
        · rename_i h'; cases h'
        · rename_i h'; cases h'
        · rename_i h'; cases h'; exact absurd rfl h0
        · rename_i h'; cases h'; exact absurd rfl h1
        · cases h
        · rename_i hlast h'; cases h'; exact False.elim (hlast c xs rfl rfl)
  | x :: xs, cur, acc, off, out, h => by
    by_cases h1 : x = '~'
    · subst h1
      cases xs with
      | nil => simp [parseTokensAux] at h
      | cons y ys =>
        by_cases hy0 : y = '0'
        · subst hy0; exact parseTokensAux_ne_nil ys ('~' :: cur) acc (off + 2) out h
        · by_cases hy1 : y = '1'
          · subst hy1; exact parseTokensAux_ne_nil ys ('/' :: cur) acc (off + 2) out h
          · unfold parseTokensAux at h
            split at h
            · contradiction
            · rename_i h'; cases h'
            · rename_i h'; cases h'
            · rename_i h'; cases h'; exact absurd rfl hy0
            · rename_i h'; cases h'; exact absurd rfl hy1
            · cases h
            · rename_i hlast h'; cases h'; exact False.elim (hlast y ys rfl rfl)
    · by_cases h2 : x = '/'
      · subst h2
        exact parseTokensAux_ne_nil xs [] (String.ofList cur.reverse :: acc) (off + 1) out h
      · rw [parseTokensAux_cons_ne off cur acc x xs h1 h2] at h
        exact parseTokensAux_ne_nil xs (x :: cur) acc (off + 1) out h

theorem parse_eq_ok_root_iff (s : String) :
    parse s = .ok JsonPointer.root ↔ s = "" := by
  constructor
  · intro h
    unfold parse at h
    cases hs : s.toList with
    | nil =>
      have : s = String.ofList s.toList := (String.ofList_toList (s := s)).symm
      rw [hs] at this
      exact this
    | cons c rest =>
      rw [hs] at h
      by_cases hc : c = '/'
      · subst hc
        simp only [Functor.map, Except.map] at h
        cases htoks : parseTokensAux 1 [] [] rest with
        | error e => rw [htoks] at h; cases h
        | ok ts =>
          rw [htoks] at h
          have hne := parseTokensAux_ne_nil rest [] [] 1 ts htoks
          cases h
          exact absurd rfl hne
      · split at h
        · contradiction
        · rename_i h'; cases h'; exact absurd rfl hc
        · cases h
  · intro h
    subst h
    rfl

/-! ## §2 Canonical decimal array-index encoding and round-trip -/

/-- ASCII digit character for `d < 10`. -/
def digitChar (d : Nat) : Char :=
  Char.ofNat ('0'.toNat + d)

private theorem digitChar_spec {d : Nat} (hd : d < 10) :
    '0' ≤ digitChar d ∧ digitChar d ≤ '9' ∧ (digitChar d).toNat - '0'.toNat = d := by
  have hcases :
      d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem digitChar_pos_ge_one {d : Nat} (h1 : 1 ≤ d) (h2 : d < 10) :
    '1' ≤ digitChar d := by
  have hcases :
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Auxiliary decimal formatter for positive natural numbers. -/
def posDigitsAux : Nat → List Char → List Char
  | 0, acc => acc
  | n + 1, acc => posDigitsAux ((n + 1) / 10) (digitChar ((n + 1) % 10) :: acc)
termination_by n => n

/-- Canonical RFC 6901 §4 decimal representation of a `Nat` (no leading zeros). -/
def natToArrayToken (n : Nat) : String :=
  match n with
  | 0 => "0"
  | m + 1 => String.ofList (posDigitsAux (m + 1) [])

private theorem parseDigitsAux_append_digit (acc : Nat) (cs : List Char) (d : Nat) (hd : d < 10)
    (v : Nat) (h : parseDigitsAux acc cs = .ok v) :
    parseDigitsAux acc (cs ++ [digitChar d]) = .ok (v * 10 + d) := by
  induction cs generalizing acc with
  | nil =>
    simp only [parseDigitsAux, Except.ok.injEq] at h
    subst h
    obtain ⟨hg0, hl9, hval⟩ := digitChar_spec hd
    simp only [List.nil_append, parseDigitsAux]
    have h1 : decide ('0' ≤ digitChar d) = true := decide_eq_true hg0
    have h2 : decide (digitChar d ≤ '9') = true := decide_eq_true hl9
    simp only [h1, h2, Bool.and_self, ↓reduceIte, hval]
  | cons c rest ih =>
    simp only [List.cons_append, parseDigitsAux] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ih _ h
    · cases h

private theorem posDigitsAux_spec :
    ∀ (n : Nat) (acc : List Char),
      n > 0 →
      ∃ c rest, posDigitsAux n acc = c :: rest ∧
        (acc = [] → '1' ≤ c ∧ c ≤ '9' ∧
          parseDigitsAux (c.toNat - '0'.toNat) rest = .ok n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc hn
    cases n with
    | zero => omega
    | succ m =>
      unfold posDigitsAux
      by_cases hlt : m + 1 < 10
      · have hdiv : (m + 1) / 10 = 0 := Nat.div_eq_of_lt hlt
        have hmod : (m + 1) % 10 = m + 1 := Nat.mod_eq_of_lt hlt
        rw [hdiv, hmod]
        unfold posDigitsAux
        refine ⟨digitChar (m + 1), acc, rfl, ?_⟩
        intro hacc
        subst hacc
        obtain ⟨_, hl9, hval⟩ := digitChar_spec hlt
        refine ⟨digitChar_pos_ge_one (by omega) hlt, hl9, ?_⟩
        simpa [parseDigitsAux] using hval
      · have hq_pos : (m + 1) / 10 > 0 := by omega
        have hq_lt : (m + 1) / 10 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hrem : (m + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
        obtain ⟨c0, r0, h0, h0spec⟩ := ih ((m + 1) / 10) hq_lt [] hq_pos
        have hshift : ∀ (k : Nat) (a b : List Char),
            posDigitsAux k (a ++ b) = posDigitsAux k a ++ b := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro a b
            cases k with
            | zero => simp [posDigitsAux]
            | succ j =>
              unfold posDigitsAux
              have hlt' : (j + 1) / 10 < j + 1 := Nat.div_lt_self (by omega) (by omega)
              have := ihk ((j + 1) / 10) hlt' (digitChar ((j + 1) % 10) :: a) b
              simpa [List.cons_append] using this
        have heq : posDigitsAux ((m + 1) / 10) (digitChar ((m + 1) % 10) :: acc) =
            posDigitsAux ((m + 1) / 10) [] ++ (digitChar ((m + 1) % 10) :: acc) := by
          simpa using hshift ((m + 1) / 10) [] (digitChar ((m + 1) % 10) :: acc)
        rw [heq, h0]
        refine ⟨c0, r0 ++ (digitChar ((m + 1) % 10) :: acc), rfl, ?_⟩
        intro hacc
        subst hacc
        obtain ⟨hc1, hc9, hparse⟩ := h0spec rfl
        refine ⟨hc1, hc9, ?_⟩
        have hp := parseDigitsAux_append_digit (c0.toNat - '0'.toNat) r0 ((m + 1) % 10) hrem
          ((m + 1) / 10) hparse
        have hmul : (m + 1) / 10 * 10 + (m + 1) % 10 = m + 1 := by omega
        rw [hmul] at hp
        exact hp

theorem parseArrayToken_natToArrayToken (n : Nat) :
    parseArrayToken (natToArrayToken n) = .ok (.index n) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold natToArrayToken parseArrayToken
    rw [String.toList_ofList]
    obtain ⟨c, rest, hpos, hspec⟩ := posDigitsAux_spec (m + 1) [] (by omega)
    rw [hpos]
    obtain ⟨hc1, hc9, hparse⟩ := hspec rfl
    have hne_dash : c ≠ '-' := by
      intro h; subst h; exact absurd hc1 (by decide)
    have hne_zero : c ≠ '0' := by
      intro h; subst h; exact absurd hc1 (by decide)
    have hcond : (decide ('1' ≤ c) && decide (c ≤ '9')) = true := by
      simp [decide_eq_true hc1, decide_eq_true hc9]
    cases rest with
    | nil =>
      split
      · contradiction
      · rename_i h'; cases h'; exact absurd rfl hne_dash
      · rename_i h'; cases h'; exact absurd rfl hne_zero
      · rename_i h'; cases h'; exact absurd rfl hne_zero
      · rename_i h'; cases h'
        simp only [hcond, ↓reduceIte, Functor.map, Except.map, hparse]
    | cons r rs =>
      split
      · contradiction
      · rename_i h'; cases h'
      · rename_i h'; cases h'
      · rename_i h'; cases h'; exact absurd rfl hne_zero
      · rename_i h'; cases h'
        simp only [hcond, ↓reduceIte, Functor.map, Except.map, hparse]

/-! ## §3 Step-offset shifting for `resolveAux` -/

theorem shiftResolveError_inj (δ : Nat) {e₁ e₂ : ResolveError}
    (h : shiftResolveError δ e₁ = shiftResolveError δ e₂) : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp [shiftResolveError] at h
  · rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl
  · rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl
  · rcases h with ⟨h1, h2, h3⟩; subst h1; subst h2; subst h3; rfl
  · rcases h with ⟨h1, h2, h3⟩; subst h1; subst h2; subst h3; rfl
  · subst h; rfl
  · rcases h with ⟨h1, h2, h3⟩; subst h1; subst h2; subst h3; rfl

theorem resolveStep_shift {V : Type u} [JsonPointerView V]
    (step δ : Nat) (v : V) (tok : String) :
    resolveStep (step + δ) v tok =
      (resolveStep step v tok).mapError (shiftResolveError δ) := by
  unfold resolveStep
  cases hv : JsonPointerView.view v with
  | object ms =>
    simp only
    cases lookupMembers ms tok <;> rfl
  | array elems =>
    simp only
    cases parseArrayToken tok with
    | error e => rfl
    | ok t =>
      cases t with
      | afterLast => rfl
      | index idx =>
        by_cases h : idx < elems.size <;> simp [h, Except.mapError, shiftResolveError]
  | scalar => rfl

theorem resolveAux_shift {V : Type u} [JsonPointerView V] :
    ∀ (toks : List String) (step δ : Nat) (v : V),
      resolveAux (step + δ) v toks =
        (resolveAux step v toks).mapError (shiftResolveError δ)
  | [], _, _, _ => rfl
  | tok :: rest, step, δ, v => by
    simp only [resolveAux, Bind.bind, Except.bind, resolveStep_shift]
    cases h : resolveStep step v tok with
    | error e => rfl
    | ok next =>
      have hidx : step + δ + 1 = (step + 1) + δ := by omega
      rw [hidx]
      exact resolveAux_shift rest (step + 1) δ next

/-! ## §4 Observational extensionality for `OrderedJson` -/

theorem orderedJson_extEq_refl : ∀ d : OrderedJson, OrderedJson.ExtEq d d
  | .null => .null
  | .bool b => .bool b
  | .number s => .number s
  | .str s => .str s
  | .array xs =>
    .array rfl fun i hx _ =>
      have _ : sizeOf xs[i] < 1 + sizeOf xs := by
        have h1 : sizeOf xs[i] < sizeOf xs := List.sizeOf_lt_of_mem (List.getElem_mem hx)
        omega
      orderedJson_extEq_refl xs[i]
  | .object ms =>
    .object (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun k v₁ v₂ h1 h2 => by
      rw [h1] at h2
      cases h2
      have hmem : (k, v₁) ∈ ms := by
        unfold lookupMembers at h1
        cases hf : ms.filter (fun p => p.1 == k) with
        | nil => rw [hf] at h1; cases h1
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hf] at h1
            cases h1
            have : x ∈ ms.filter (fun p => p.1 == k) := by rw [hf]; exact List.mem_cons_self
            have hmem' := (List.mem_filter.mp this).1
            have hkey : x.1 = k := beq_iff_eq.mp (List.mem_filter.mp this).2
            rcases x with ⟨xk, xv⟩
            simp only at hkey
            subst hkey
            exact hmem'
          | cons _ _ => rw [hf] at h1; cases h1
      have _ : sizeOf v₁ < 1 + sizeOf ms := by
        have h1' := List.sizeOf_lt_of_mem hmem
        simp at h1'
        omega
      exact orderedJson_extEq_refl v₁
termination_by d => sizeOf d

private theorem extEq_kind_scalar {d₁ d₂ : OrderedJson} (h : OrderedJson.ExtEq d₁ d₂) :
    kind d₁ = kind d₂ ∧ d₁.scalarObs = d₂.scalarObs := by
  cases h <;> exact ⟨rfl, rfl⟩

private theorem orderedJson_extEq_resolveAux :
    ∀ (toks : List String) (step : Nat) {d₁ d₂ : OrderedJson},
      OrderedJson.ExtEq d₁ d₂ →
      ObsResultEq (resolveAux step d₁ toks) (resolveAux step d₂ toks)
  | [], _, _, _, h => extEq_kind_scalar h
  | tok :: rest, step, d₁, d₂, h => by
    simp only [resolveAux, Bind.bind, Except.bind]
    cases h with
    | null | bool _ | number _ | str _ =>
      simp [resolveStep, JsonPointerView.view, ObsResultEq]
    | array hlen helem =>
      rename_i xs ys
      simp only [resolveStep, JsonPointerView.view]
      cases htok : parseArrayToken tok with
      | error e => simp [ObsResultEq]
      | ok atok =>
        cases atok with
        | afterLast => simp [ObsResultEq]
        | index idx =>
          simp only [List.size_toArray]
          by_cases hi₁ : idx < xs.length
          · have hi₂ : idx < ys.length := hlen ▸ hi₁
            simp only [hi₁, hi₂, ↓reduceDIte, List.getElem_toArray]
            exact orderedJson_extEq_resolveAux rest (step + 1) (helem idx hi₁ hi₂)
          · have hi₂ : ¬(idx < ys.length) := hlen ▸ hi₁
            simp [hi₂, hlen, ObsResultEq]
    | object hmissing hdup huniq =>
      rename_i ms₁ ms₂
      simp only [resolveStep, JsonPointerView.view]
      cases hl₁ : lookupMembers ms₁ tok with
      | missing =>
        have hl₂ := (hmissing tok).mp hl₁
        rw [hl₂]; simp [ObsResultEq]
      | duplicate c =>
        have hl₂ := (hdup tok c).mp hl₁
        rw [hl₂]; simp [ObsResultEq]
      | unique v₁ =>
        cases hl₂ : lookupMembers ms₂ tok with
        | missing => exact absurd ((hmissing tok).mpr hl₂) (by rw [hl₁]; intro h'; cases h')
        | duplicate c => exact absurd ((hdup tok c).mpr hl₂) (by rw [hl₁]; intro h'; cases h')
        | unique v₂ =>
          exact orderedJson_extEq_resolveAux rest (step + 1) (huniq tok v₁ v₂ hl₁ hl₂)

theorem orderedJson_extEq_imp_pointerObsEq {d₁ d₂ : OrderedJson}
    (h : OrderedJson.ExtEq d₁ d₂) : PointerObsEq d₁ d₂ :=
  fun ptr => orderedJson_extEq_resolveAux ptr.tokens 0 h

private theorem obsResultEq_of_shift {v₁ v₂ : OrderedJson} {toks : List String} {δ : Nat}
    (h : ObsResultEq (resolveAux (0 + δ) v₁ toks) (resolveAux (0 + δ) v₂ toks)) :
    ObsResultEq (resolveAux 0 v₁ toks) (resolveAux 0 v₂ toks) := by
  rw [resolveAux_shift toks 0 δ v₁, resolveAux_shift toks 0 δ v₂] at h
  cases h₁ : resolveAux 0 v₁ toks <;> cases h₂ : resolveAux 0 v₂ toks <;>
    rw [h₁, h₂] at h <;> simp [Except.mapError, ObsResultEq] at h ⊢
  · exact shiftResolveError_inj δ h
  · exact h

theorem orderedJson_pointerObsEq_imp_extEq :
    ∀ {d₁ d₂ : OrderedJson}, PointerObsEq d₁ d₂ → OrderedJson.ExtEq d₁ d₂
  | d₁, d₂, hobs => by
    have hroot := hobs JsonPointer.root
    simp only [resolve, JsonPointer.root, resolveAux, ObsResultEq] at hroot
    rcases hroot with ⟨hkind, hscalar⟩
    cases d₁ with
    | null =>
      cases d₂ <;> simp [OrderedJson.scalarObs] at hscalar
      exact .null
    | bool b₁ =>
      cases d₂ <;> simp [OrderedJson.scalarObs] at hscalar
      subst hscalar; exact .bool b₁
    | number s₁ =>
      cases d₂ <;> simp [OrderedJson.scalarObs] at hscalar
      subst hscalar; exact .number s₁
    | str s₁ =>
      cases d₂ <;> simp [OrderedJson.scalarObs] at hscalar
      subst hscalar; exact .str s₁
    | array xs =>
      cases d₂ with
      | null | bool _ | number _ | str _ | object _ =>
        simp [kind, JsonPointerView.view, ValueView.kind] at hkind
      | array ys =>
        have hlen : xs.length = ys.length := by
          rcases Nat.lt_trichotomy xs.length ys.length with hlt | heq | hgt
          · have hprobe := hobs (JsonPointer.ofTokens [natToArrayToken xs.length])
            simp only [resolve, JsonPointer.ofTokens, resolveAux, resolveStep,
              JsonPointerView.view, parseArrayToken_natToArrayToken, List.size_toArray,
              Nat.lt_irrefl, ↓reduceDIte, hlt, Bind.bind, Except.bind, ObsResultEq] at hprobe
          · exact heq
          · have hprobe := hobs (JsonPointer.ofTokens [natToArrayToken ys.length])
            simp only [resolve, JsonPointer.ofTokens, resolveAux, resolveStep,
              JsonPointerView.view, parseArrayToken_natToArrayToken, List.size_toArray,
              Nat.lt_irrefl, ↓reduceDIte, hgt, Bind.bind, Except.bind, ObsResultEq] at hprobe
        refine .array hlen fun i hx hy => ?_
        have hchild : PointerObsEq xs[i] ys[i] := fun rest => by
          have hprobe := hobs ⟨natToArrayToken i :: rest.tokens⟩
          simp only [resolve, resolveAux, resolveStep, JsonPointerView.view,
            parseArrayToken_natToArrayToken, List.size_toArray, hx, hy, ↓reduceDIte,
            List.getElem_toArray, Bind.bind, Except.bind] at hprobe
          exact obsResultEq_of_shift (δ := 1) hprobe
        have _ : sizeOf xs[i] < sizeOf (OrderedJson.array xs) := by
          have h1 : sizeOf xs[i] < sizeOf xs := List.sizeOf_lt_of_mem (List.getElem_mem hx)
          simp [OrderedJson.array.sizeOf_spec]
          omega
        exact orderedJson_pointerObsEq_imp_extEq hchild
    | object ms₁ =>
      cases d₂ with
      | null | bool _ | number _ | str _ | array _ =>
        simp [kind, JsonPointerView.view, ValueView.kind] at hkind
      | object ms₂ =>
        refine .object ?_ ?_ ?_
        · intro k
          have hprobe := hobs (JsonPointer.ofTokens [k])
          simp only [resolve, JsonPointer.ofTokens, resolveAux, resolveStep,
            JsonPointerView.view, Bind.bind, Except.bind] at hprobe
          cases hl₁ : lookupMembers ms₁ k <;> cases hl₂ : lookupMembers ms₂ k <;>
            rw [hl₁, hl₂] at hprobe <;> simp [ObsResultEq] at hprobe ⊢
        · intro k c
          have hprobe := hobs (JsonPointer.ofTokens [k])
          simp only [resolve, JsonPointer.ofTokens, resolveAux, resolveStep,
            JsonPointerView.view, Bind.bind, Except.bind] at hprobe
          cases hl₁ : lookupMembers ms₁ k <;> cases hl₂ : lookupMembers ms₂ k <;>
            rw [hl₁, hl₂] at hprobe <;> simp [ObsResultEq] at hprobe ⊢
          · subst hprobe; exact Iff.rfl
        · intro k v₁ v₂ hl₁ hl₂
          have hchild : PointerObsEq v₁ v₂ := fun rest => by
            have hprobe := hobs ⟨k :: rest.tokens⟩
            simp only [resolve, resolveAux, resolveStep, JsonPointerView.view,
              hl₁, hl₂, Bind.bind, Except.bind] at hprobe
            exact obsResultEq_of_shift (δ := 1) hprobe
          have hmem : (k, v₁) ∈ ms₁ := by
            unfold lookupMembers at hl₁
            cases hf : ms₁.filter (fun p => p.1 == k) with
            | nil => rw [hf] at hl₁; cases hl₁
            | cons x xs =>
              cases xs with
              | nil =>
                rw [hf] at hl₁
                cases hl₁
                have : x ∈ ms₁.filter (fun p => p.1 == k) := by rw [hf]; exact List.mem_cons_self
                have hmem' := (List.mem_filter.mp this).1
                have hkey : x.1 = k := beq_iff_eq.mp (List.mem_filter.mp this).2
                rcases x with ⟨xk, xv⟩
                simp only at hkey
                subst hkey
                exact hmem'
              | cons _ _ => rw [hf] at hl₁; cases hl₁
          have _ : sizeOf v₁ < sizeOf (OrderedJson.object ms₁) := by
            have h1' := List.sizeOf_lt_of_mem hmem
            simp [OrderedJson.object.sizeOf_spec] at h1' ⊢
            omega
          exact orderedJson_pointerObsEq_imp_extEq hchild
termination_by d₁ _ => sizeOf d₁

theorem orderedJson_extEq_iff_pointerObsEq (d₁ d₂ : OrderedJson) :
    OrderedJson.ExtEq d₁ d₂ ↔ PointerObsEq d₁ d₂ :=
  ⟨orderedJson_extEq_imp_pointerObsEq, orderedJson_pointerObsEq_imp_extEq⟩

/-! ## §5 Raw UTF-8 JSON byte-document observational extensionality -/

private theorem documentObsEq_of_resolve {r₁ r₂ : Except ResolveError OrderedJson} :
    DocumentObsEq
      (match r₁ with | .ok v => .ok v | .error e => .error (.resolve e))
      (match r₂ with | .ok v => .ok v | .error e => .error (.resolve e)) ↔
    ObsResultEq r₁ r₂ := by
  cases r₁ <;> cases r₂ <;> simp [DocumentObsEq, ObsResultEq]

theorem orderedJsonBytes_pointerObsEq_iff {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂) :
    OrderedJson.ExtEq d₁ d₂ ↔
      ∀ ptr : JsonPointer,
        DocumentObsEq (resolveOrderedJsonBytes b₁ ptr) (resolveOrderedJsonBytes b₂ ptr) := by
  rw [orderedJson_extEq_iff_pointerObsEq]
  constructor
  · intro hobs ptr
    unfold resolveOrderedJsonBytes
    simp only [Bind.bind, Except.bind, h₁, h₂]
    exact documentObsEq_of_resolve.mpr (hobs ptr)
  · intro hdoc ptr
    have hp := hdoc ptr
    unfold resolveOrderedJsonBytes at hp
    simp only [Bind.bind, Except.bind, h₁, h₂] at hp
    exact documentObsEq_of_resolve.mp hp

theorem orderedJsonBytes_withPointerBytes_obsEq {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (hext : OrderedJson.ExtEq d₁ d₂) (ptrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithPointerBytes b₁ ptrBytes)
      (resolveOrderedJsonBytesWithPointerBytes b₂ ptrBytes) := by
  unfold resolveOrderedJsonBytesWithPointerBytes
  cases hp : parseBytes ptrBytes with
  | error e => simp [Bind.bind, Except.bind, DocumentObsEq]
  | ok ptr =>
    simp only [Bind.bind, Except.bind]
    exact (orderedJsonBytes_pointerObsEq_iff h₁ h₂).mp hext ptr

theorem orderedJsonBytes_withUriFragmentBytes_obsEq {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (hext : OrderedJson.ExtEq d₁ d₂) (fragBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithUriFragmentBytes b₁ fragBytes)
      (resolveOrderedJsonBytesWithUriFragmentBytes b₂ fragBytes) := by
  unfold resolveOrderedJsonBytesWithUriFragmentBytes
  cases hp : parseUriFragmentBytes fragBytes with
  | error e => simp [Bind.bind, Except.bind, DocumentObsEq]
  | ok ptr =>
    simp only [Bind.bind, Except.bind]
    exact (orderedJsonBytes_pointerObsEq_iff h₁ h₂).mp hext ptr

theorem orderedJsonBytes_withJsonStringBytes_obsEq {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (hext : OrderedJson.ExtEq d₁ d₂) (jsonStrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithJsonStringBytes b₁ jsonStrBytes)
      (resolveOrderedJsonBytesWithJsonStringBytes b₂ jsonStrBytes) := by
  unfold resolveOrderedJsonBytesWithJsonStringBytes
  cases hp : parseJsonStringBytes jsonStrBytes with
  | error e => simp [Bind.bind, Except.bind, DocumentObsEq]
  | ok ptr =>
    simp only [Bind.bind, Except.bind]
    exact (orderedJsonBytes_pointerObsEq_iff h₁ h₂).mp hext ptr

/-! ## §6 Generic carrier observational extensionality -/

private theorem carrierObsResultEq_of_shift {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) {v₁ v₂ : V} {toks : List String} {δ : Nat}
    (h : CarrierObsResultEq C (resolveAux (0 + δ) v₁ toks) (resolveAux (0 + δ) v₂ toks)) :
    CarrierObsResultEq C (resolveAux 0 v₁ toks) (resolveAux 0 v₂ toks) := by
  rw [resolveAux_shift toks 0 δ v₁, resolveAux_shift toks 0 δ v₂] at h
  cases h₁ : resolveAux 0 v₁ toks <;> cases h₂ : resolveAux 0 v₂ toks <;>
    rw [h₁, h₂] at h <;> simp [Except.mapError, CarrierObsResultEq] at h ⊢
  · exact shiftResolveError_inj δ h
  · exact h

theorem carrier_extensional_of_pointerObsEq {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) :
    ∀ {v₁ v₂ : V}, CarrierPointerObsEq C v₁ v₂ → v₁ = v₂
  | v₁, v₂, hobs => by
    have hroot := hobs JsonPointer.root
    simp only [resolve, JsonPointer.root, resolveAux, CarrierObsResultEq] at hroot
    rcases hroot with ⟨hkind, hscalar⟩
    cases hv₁ : JsonPointerView.view v₁ with
    | scalar =>
      cases hv₂ : JsonPointerView.view v₂ with
      | scalar => exact C.ext_scalar hv₁ hv₂ hscalar
      | array _ | object _ =>
        simp [kind, hv₁, hv₂, ValueView.kind] at hkind
    | array xs =>
      cases hv₂ : JsonPointerView.view v₂ with
      | scalar | object _ =>
        simp [kind, hv₁, hv₂, ValueView.kind] at hkind
      | array ys =>
        have hlen : xs.size = ys.size := by
          rcases Nat.lt_trichotomy xs.size ys.size with hlt | heq | hgt
          · have hprobe := hobs (JsonPointer.ofTokens [natToArrayToken xs.size])
            simp only [resolve, JsonPointer.ofTokens, resolveAux, resolveStep, hv₁, hv₂,
              parseArrayToken_natToArrayToken, Nat.lt_irrefl, ↓reduceDIte, hlt,
              Bind.bind, Except.bind, CarrierObsResultEq] at hprobe
          · exact heq
          · have hprobe := hobs (JsonPointer.ofTokens [natToArrayToken ys.size])
            simp only [resolve, JsonPointer.ofTokens, resolveAux, resolveStep, hv₁, hv₂,
              parseArrayToken_natToArrayToken, Nat.lt_irrefl, ↓reduceDIte, hgt,
              Bind.bind, Except.bind, CarrierObsResultEq] at hprobe
        refine C.ext_array hv₁ hv₂ hlen fun i hx hy => ?_
        have hchild : CarrierPointerObsEq C xs[i] ys[i] := fun rest => by
          have hprobe := hobs ⟨natToArrayToken i :: rest.tokens⟩
          simp only [resolve, resolveAux, resolveStep, hv₁, hv₂,
            parseArrayToken_natToArrayToken, hx, hy, ↓reduceDIte,
            Bind.bind, Except.bind] at hprobe
          exact carrierObsResultEq_of_shift C (δ := 1) hprobe
        have _ : C.depth xs[i] < C.depth v₁ := C.depth_array_elem hx hv₁
        exact carrier_extensional_of_pointerObsEq C hchild
    | object ms₁ =>
      cases hv₂ : JsonPointerView.view v₂ with
      | scalar | array _ =>
        simp [kind, hv₁, hv₂, ValueView.kind] at hkind
      | object ms₂ =>
        refine C.ext_object hv₁ hv₂ fun k => ?_
        have hprobe := hobs (JsonPointer.ofTokens [k])
        simp only [resolve, JsonPointer.ofTokens, resolveAux, resolveStep, hv₁, hv₂,
          Bind.bind, Except.bind] at hprobe
        cases hl₁ : lookupMembers ms₁ k <;> cases hl₂ : lookupMembers ms₂ k <;>
          rw [hl₁, hl₂] at hprobe <;> simp [CarrierObsResultEq] at hprobe
        · rename_i u₁ u₂
          have hchild : CarrierPointerObsEq C u₁ u₂ := fun rest => by
            have hprobe' := hobs ⟨k :: rest.tokens⟩
            simp only [resolve, resolveAux, resolveStep, hv₁, hv₂, hl₁, hl₂,
              Bind.bind, Except.bind] at hprobe'
            exact carrierObsResultEq_of_shift C (δ := 1) hprobe'
          have _ : C.depth u₁ < C.depth v₁ := C.depth_object_unique hv₁ hl₁
          have heq := carrier_extensional_of_pointerObsEq C hchild
          subst heq
          rfl
        · rename_i c₁ c₂
          subst hprobe; rfl
termination_by v₁ _ => C.depth v₁

/-! ## §7 Non-reflexive byte-document witness & duplicate-key counterexample -/

/-- Two distinct UTF-8 JSON documents with different whitespace, key order, and
string escapes (`"a/b"` vs `"a\u002fb"`). -/
def nonReflDocBytesA : ByteArray :=
  Utf8.encode "{\"a/b\": 1, \"x\": [true, null]}"

def nonReflDocBytesB : ByteArray :=
  Utf8.encode "{ \"x\" : [ true , null ] , \"a\\u002fb\" : 1 }"

theorem nonReflexiveByteDocs_distinct_bytes :
    nonReflDocBytesA ≠ nonReflDocBytesB := by
  intro h
  have := congrArg ByteArray.size h
  revert this
  decide

theorem nonReflexiveByteDocs_distinct_ast :
    parseOrderedJsonBytes nonReflDocBytesA ≠ parseOrderedJsonBytes nonReflDocBytesB := by
  intro h
  have hA : parseOrderedJsonBytes nonReflDocBytesA =
      .ok (.object [("a/b", .number "1"), ("x", .array [.bool true, .null])]) := rfl
  have hB : parseOrderedJsonBytes nonReflDocBytesB =
      .ok (.object [("x", .array [.bool true, .null]), ("a/b", .number "1")]) := rfl
  rw [hA, hB] at h
  simp at h

theorem nonReflexiveByteDocs_obsEq :
    ∀ ptr : JsonPointer,
      DocumentObsEq
        (resolveOrderedJsonBytes nonReflDocBytesA ptr)
        (resolveOrderedJsonBytes nonReflDocBytesB ptr) := by
  have hA : parseOrderedJsonBytes nonReflDocBytesA =
      .ok (.object [("a/b", .number "1"), ("x", .array [.bool true, .null])]) := rfl
  have hB : parseOrderedJsonBytes nonReflDocBytesB =
      .ok (.object [("x", .array [.bool true, .null]), ("a/b", .number "1")]) := rfl
  refine (orderedJsonBytes_pointerObsEq_iff hA hB).mp ?_
  refine .object ?_ ?_ ?_
  · intro k
    by_cases h1 : k = "a/b"
    · subst h1; simp [lookupMembers]
    · by_cases h2 : k = "x"
      · subst h2; simp [lookupMembers]
      · simp [lookupMembers, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
  · intro k c
    by_cases h1 : k = "a/b"
    · subst h1; simp [lookupMembers]
    · by_cases h2 : k = "x"
      · subst h2; simp [lookupMembers]
      · simp [lookupMembers, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
  · intro k v₁ v₂ hl₁ hl₂
    by_cases h1 : k = "a/b"
    · subst h1
      have hne : ("x" == "a/b") = false := rfl
      simp only [lookupMembers, List.filter, beq_self_eq_true, hne] at hl₁ hl₂
      cases hl₁; cases hl₂; exact .number "1"
    · by_cases h2 : k = "x"
      · subst h2
        have hne : ("a/b" == "x") = false := rfl
        simp only [lookupMembers, List.filter, beq_self_eq_true, hne] at hl₁ hl₂
        cases hl₁; cases hl₂; exact orderedJson_extEq_refl _
      · simp [lookupMembers, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)] at hl₁

/-- Counterexample showing why duplicate-free objects are necessary for literal equality:
two objects with distinct member values under the same duplicate key `"a"` are
indistinguishable by all RFC 6901 JSON Pointers. -/
theorem duplicateKey_values_unobservable :
    let dupA : OrderedJson := .object [("a", .number "1"), ("a", .number "2")]
    let dupB : OrderedJson := .object [("a", .number "3"), ("a", .number "4")]
    dupA ≠ dupB ∧ PointerObsEq dupA dupB := by
  refine ⟨(by intro h; simp at h), orderedJson_extEq_imp_pointerObsEq ?_⟩
  refine .object ?_ ?_ ?_
  · intro k
    by_cases h : k = "a"
    · subst h; simp [lookupMembers]
    · simp [lookupMembers, beq_false_of_ne (Ne.symm h)]
  · intro k c
    by_cases h : k = "a"
    · subst h; simp [lookupMembers]
    · simp [lookupMembers, beq_false_of_ne (Ne.symm h)]
  · intro k v₁ v₂ hl₁ _
    by_cases h : k = "a"
    · subst h; simp [lookupMembers] at hl₁
    · simp [lookupMembers, beq_false_of_ne (Ne.symm h)] at hl₁

end Silmaril.Proofs.Formats.JsonPointer.Laws
