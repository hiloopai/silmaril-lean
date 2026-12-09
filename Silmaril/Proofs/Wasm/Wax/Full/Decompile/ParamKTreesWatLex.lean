module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.QuoteLexFull.Thms
public import Silmaril.Formats.SExp.WatRender.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamQuoteLexFull
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the full lexer on Wax's multi-function `.plain` text -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Wax.Full.Escape
open Silmaril.Wasm.Wax.Full.Decompile.Param (lexFull_quote)

/-! ## Pieces for the full lexer -/

/-- A piece of rendered text: whitespace, a parenthesis, a `Tidchar` word, or a quoted byte
string spelled by `Escape.quoteBytes`. -/
inductive FPiece where
  | sp | nl | lp | rp
  | word (w : String)
  | qstr (b : ByteArray)

def FPiece.chars : FPiece → Chars
  | .sp => [' ']
  | .nl => ['\n']
  | .lp => ['(']
  | .rp => [')']
  | .word w => w.toList
  | .qstr b => (quoteBytes b).toList

def FPiece.toks : FPiece → List Tok
  | .sp | .nl => []
  | .lp => [.lp]
  | .rp => [.rp]
  | .word w => [.atom (classify w.toList)]
  | .qstr b => [.atom (.str b.data.toList)]

def fcharsOf (ps : List FPiece) : Chars := ps.flatMap FPiece.chars

def ftoksOf (ps : List FPiece) : List Tok := ps.flatMap FPiece.toks

def FPiece.follows : FPiece → Bool
  | .sp | .nl | .rp => true
  | _ => false

def FPiece.afterLp : FPiece → Bool
  | .word w => decide (w.toList ≠ [] ∧ w.toList.head? ≠ some ';' ∧ w.toList.head? ≠ some '@')
  | _ => true

def fwordOK (w : String) : Bool := decide (w.toList ≠ [] ∧ ∀ c ∈ w.toList, IsIdChar c)

def fpairOK : FPiece → FPiece → Bool
  | .word w, q => fwordOK w && q.follows
  | .qstr b, q => decide (b.size < 2 ^ 32) && q.follows
  | .lp, q => q.afterLp
  | _, _ => true

def fisWs : FPiece → Bool
  | .sp | .nl => true
  | _ => false

def FWF : List FPiece → Bool
  | [] => true
  | [p] => fisWs p
  | p :: q :: ps => fpairOK p q && FWF (q :: ps)

theorem followAtomB_safe {rest : Chars} (h : SafeNext rest) (b : Bool) :
    followAtomB .core3 b rest = true := by
  cases rest with
  | nil => rfl
  | cons c r =>
    have := h c rfl
    simp only [followAtomB, headOk, decide_eq_true_eq]
    rcases this with rfl | rfl | rfl <;> decide

theorem idRun_append {cs rest : Chars} (h : ∀ c ∈ cs, IsIdChar c)
    (hr : ∀ c, rest.head? = some c → ¬ IsIdChar c) : idRun (cs ++ rest) = (cs, rest) := by
  induction cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c r => simp [idRun, hr c rfl]
  | cons c cs ih =>
    simp only [List.cons_append, idRun, h c (by simp), ↓reduceIte,
      ih (fun d hd => h d (by simp [hd]))]

theorem safe_notId {rest : Chars} (h : SafeNext rest) :
    ∀ c, rest.head? = some c → ¬ IsIdChar c := by
  intro c hc
  rcases h c hc with rfl | rfl | rfl <;> decide

theorem lexFull_space (n : Nat) (rest : Chars) :
    lexGoFull .core3 (n + 1) (' ' :: rest) = lexGoFull .core3 n rest := by
  simp [lexGoFull, IsSpaceChar]

theorem lexFull_newline (n : Nat) (rest : Chars) :
    lexGoFull .core3 (n + 1) ('\n' :: rest) = lexGoFull .core3 n rest := by
  simp [lexGoFull, IsSpaceChar]

theorem lexFull_rp (n : Nat) (rest : Chars) :
    lexGoFull .core3 (n + 1) (')' :: rest) = (Tok.rp :: ·) <$> lexGoFull .core3 n rest := by
  simp [lexGoFull, IsSpaceChar]

theorem lexFull_lp (n : Nat) (rest : Chars) (h1 : rest.head? ≠ some ';')
    (h2 : rest.head? ≠ some '@') :
    lexGoFull .core3 (n + 1) ('(' :: rest) = (Tok.lp :: ·) <$> lexGoFull .core3 n rest := by
  simp [lexGoFull, IsSpaceChar, h1, h2]

theorem lexFull_run {c : Char} {cs rest : Chars} (n : Nat) (hc : IsIdChar c)
    (h : ∀ d ∈ cs, IsIdChar d) (hr : SafeNext rest) :
    lexGoFull .core3 (n + 1) (c :: cs ++ rest) =
      (Tok.atom (classify (c :: cs)) :: ·) <$> lexGoFull .core3 n rest := by
  have hs : ¬ IsSpaceChar c := by
    intro hs; rcases hs with rfl | rfl | rfl | rfl <;> simp [IsIdChar] at hc
  have hsemi : c ≠ ';' := by rintro rfl; simp [IsIdChar] at hc
  have hlp : c ≠ '(' := by rintro rfl; simp [IsIdChar] at hc
  have hrp : c ≠ ')' := by rintro rfl; simp [IsIdChar] at hc
  have hq : c ≠ '"' := by rintro rfl; simp [IsIdChar] at hc
  have hd : ¬ (c = '$' ∧ cs.head? = some '"') := by
    rintro ⟨-, hh⟩
    cases cs with
    | nil => simp at hh
    | cons d ds => simp at hh; subst hh; exact absurd (h '"' (by simp)) (by decide)
  rw [List.cons_append]
  have hd' : ¬ (c = '$' ∧ (cs ++ rest).head? = some '"') := by
    rintro ⟨h1, hh⟩
    cases cs with
    | nil =>
      simp at hh
      exact absurd hh (fun e => by
        rcases hr '"' e with h | h | h <;> exact absurd h (by decide))
    | cons d ds => exact hd ⟨h1, by simpa using hh⟩
  simp only [lexGoFull, hs, hsemi, hlp, hrp, hq, hc, false_and, ↓reduceIte, true_and, hd',
    idRun_append h (safe_notId hr), followAtomB_safe hr]

theorem fsafe_of_follows {q : FPiece} {qs : List FPiece} {R : Chars} (h : q.follows = true) :
    SafeNext (fcharsOf (q :: qs) ++ R) := by
  intro c hc
  cases q <;> simp [FPiece.follows, fcharsOf, FPiece.chars] at h hc ⊢ <;> subst hc <;> simp

theorem fhead_of_afterLp {q : FPiece} {qs : List FPiece} {R : Chars} (h : q.afterLp = true) :
    (fcharsOf (q :: qs) ++ R).head? ≠ some ';' ∧ (fcharsOf (q :: qs) ++ R).head? ≠ some '@' := by
  cases q with
  | word w =>
    simp only [FPiece.afterLp, decide_eq_true_eq] at h
    obtain ⟨hne, h1, h2⟩ := h
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
    rw [hc] at h1 h2
    simp_all [fcharsOf, FPiece.chars]
  | qstr b => simp [fcharsOf, FPiece.chars, QuoteLexFull.quoteBytes_toList]
  | _ => simp [fcharsOf, FPiece.chars]

theorem fchars_length_pos {p q : FPiece} (h : fpairOK p q = true) : 1 ≤ p.chars.length := by
  cases p with
  | word w =>
    simp only [fpairOK, fwordOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [FPiece.chars]
    exact List.length_pos_of_ne_nil h.1.1
  | qstr b => simp [FPiece.chars, QuoteLexFull.quoteBytes_toList]
  | _ => simp [FPiece.chars]

/-- **Lexing well-formed pieces with the full lexer.** -/
theorem lexFull_pieces : ∀ (ps : List FPiece), FWF ps = true →
    ∀ (R : Chars) (ts : List Tok) (M : Nat), (∀ m ≥ M, lexGoFull .core3 m R = some ts) →
    ∀ m ≥ M + (fcharsOf ps).length,
      lexGoFull .core3 m (fcharsOf ps ++ R) = some (ftoksOf ps ++ ts)
  | [], _, R, ts, M, hR, m, hm => by
    simpa [fcharsOf, ftoksOf] using hR m (by simpa [fcharsOf] using hm)
  | [p], hw, R, ts, M, hR, m, hm => by
    cases p <;> simp only [FWF, fisWs] at hw <;> cases hw
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
        ⟨m - 1, by simp [fcharsOf, FPiece.chars] at hm; omega⟩
      simp only [fcharsOf, FPiece.chars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, lexFull_space]
      simpa [ftoksOf, FPiece.toks] using hR m' (by simp [fcharsOf, FPiece.chars] at hm; omega)
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
        ⟨m - 1, by simp [fcharsOf, FPiece.chars] at hm; omega⟩
      simp only [fcharsOf, FPiece.chars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, lexFull_newline]
      simpa [ftoksOf, FPiece.toks] using hR m' (by simp [fcharsOf, FPiece.chars] at hm; omega)
  | p :: q :: ps, hw, R, ts, M, hR, m, hm => by
    simp only [FWF, Bool.and_eq_true] at hw
    obtain ⟨hpq, hrest⟩ := hw
    have ih := lexFull_pieces (q :: ps) hrest R ts M hR
    have hpos := fchars_length_pos hpq
    have hlen : (fcharsOf (p :: q :: ps)).length =
        p.chars.length + (fcharsOf (q :: ps)).length := by
      simp [fcharsOf]
    have hsplit : fcharsOf (p :: q :: ps) ++ R = p.chars ++ (fcharsOf (q :: ps) ++ R) := by
      simp [fcharsOf]
    have htoks : ftoksOf (p :: q :: ps) ++ ts = p.toks ++ (ftoksOf (q :: ps) ++ ts) := by
      simp [ftoksOf]
    rw [hsplit, htoks]
    cases p with
    | sp =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [FPiece.chars, List.cons_append, List.nil_append, lexFull_space, FPiece.toks]
      simpa using ih m' (by omega)
    | nl =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [FPiece.chars, List.cons_append, List.nil_append, lexFull_newline, FPiece.toks]
      simpa using ih m' (by omega)
    | lp =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨h1, h2⟩ := fhead_of_afterLp (qs := ps) (R := R) (by simpa [fpairOK] using hpq)
      simp only [FPiece.chars, List.cons_append, List.nil_append, lexFull_lp _ _ h1 h2,
        FPiece.toks, ih m' (by omega)]
      rfl
    | rp =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [FPiece.chars, List.cons_append, List.nil_append, lexFull_rp, FPiece.toks,
        ih m' (by omega)]
      rfl
    | word w =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [fpairOK, fwordOK, Bool.and_eq_true, decide_eq_true_eq] at hpq
      obtain ⟨⟨hne, hid⟩, hf⟩ := hpq
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
      simp only [FPiece.chars, FPiece.toks, hc]
      have hrun := lexFull_run (cs := cs) (rest := fcharsOf (q :: ps) ++ R) m'
        (hid c (by simp [hc])) (fun d hd => hid d (by simp [hc, hd])) (fsafe_of_follows hf)
      rw [List.cons_append] at hrun
      rw [List.cons_append, hrun, ih m' (by simp [FPiece.chars, hc] at hlen ⊢; omega)]
      rfl
    | qstr b =>
      simp only [fpairOK, Bool.and_eq_true, decide_eq_true_eq] at hpq
      obtain ⟨hb, hf⟩ := hpq
      simp only [FPiece.chars, FPiece.toks, List.singleton_append]
      exact lexFull_quote .core3 b hb _ _ (M + (fcharsOf (q :: ps)).length) ih
        (followAtomB_safe (fsafe_of_follows hf) true) m
        (by simp only [FPiece.chars] at hlen; omega)

/-! ## The pieces of `ktreesWatText fs` -/

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Words separated by single spaces. -/
def fwordPieces : List String → List FPiece
  | [] => []
  | [w] => [.word w]
  | w :: ws => .word w :: .sp :: fwordPieces ws

/-- A flat body line at depth `1`. -/
def flinePieces (ws : List String) : List FPiece := [.sp, .sp] ++ fwordPieces ws ++ [.nl]

/-- A type field's line. -/
def typePieces (t : Silmaril.Wasm.IntType) : List FPiece :=
  let T := FPiece.word (typeWord t)
  [.lp, .word "type", .sp, .word ("$" ++ Convert.typeName (tyNum t)), .sp, .lp, .word "func", .sp,
    .lp, .word "param", .sp, T, .sp, T, .rp, .sp, .lp, .word "result", .sp, T, .rp, .rp, .rp, .nl]

/-- A function's two head lines. -/
def headPieces (i : Nat) (f : KFn) (name : String) : List FPiece :=
  let T := FPiece.word (typeWord f.1)
  [.lp, .word "func", .sp, .word (Escape.idSpelling (Convert.funcName i)), .sp, .lp,
    .word "export", .sp, .qstr name.toUTF8, .rp, .sp, .lp, .word "type", .sp,
    .word ("$" ++ Convert.typeName (tyNum f.1)), .rp, .nl,
   .sp, .sp, .lp, .word "param", .sp, .word "$x_0", .sp, T, .rp, .sp, .lp, .word "param", .sp,
    .word "$x_1", .sp, T, .rp, .sp, .lp, .word "result", .sp, T, .rp, .nl]

/-- A function's lines. -/
def fnPieces (i : Nat) (f : KFn) (name : String) : List FPiece :=
  headPieces i f name ++ f.2.tcode.flatMap (fun ins => flinePieces (kWords ins)) ++ [.rp, .nl]

/-- All lines. -/
def allFPieces (fs : List (String × KFn)) : List FPiece :=
  typePieces .i32 ++ typePieces .i64 ++ fs.zipIdx.flatMap fun (p, i) => fnPieces i p.2 p.1

theorem toList_join_map {α : Type} (g : α → String) :
    ∀ xs : List α, (String.join (xs.map g)).toList = xs.flatMap fun x => (g x).toList
  | [] => by simp
  | x :: xs => by simp [String.join_cons, toList_join_map g xs]

theorem type_eq_i32 :
    kTypeLines .i32 = [⟨0, "(type $t_0 (func (param i32 i32) (result i32)))"⟩] := by
  decide

theorem type_eq_i64 :
    kTypeLines .i64 = [⟨0, "(type $t_1 (func (param i64 i64) (result i64)))"⟩] := by
  decide

theorem typeName_0 : Convert.typeName 0 = "t_0" := by decide
theorem typeName_1 : Convert.typeName 1 = "t_1" := by decide

theorem type_chars (t : Silmaril.Wasm.IntType) :
    ((kTypeLines t).flatMap fun l => (l.render ++ "\n").toList) = fcharsOf (typePieces t) := by
  cases t
  · rw [type_eq_i32]; simp only [typePieces, tyNum, typeName_0]; rfl
  · rw [type_eq_i64]; simp only [typePieces, tyNum, typeName_1]; rfl

theorem fwordPieces_chars : ∀ ws : List String,
    fcharsOf (fwordPieces ws) = (flatText ws).toList
  | [] => rfl
  | [w] => by simp [fwordPieces, fcharsOf, FPiece.chars, flatText]
  | w :: v :: ws => by
    show (FPiece.word w).chars ++ ((FPiece.sp).chars ++ fcharsOf (fwordPieces (v :: ws))) =
      (w ++ " " ++ flatText (v :: ws)).toList
    rw [fwordPieces_chars (v :: ws)]
    simp [FPiece.chars]

theorem line_chars (ws : List String) :
    ((⟨1, flatText ws⟩ : Wat.Line).render ++ "\n").toList = fcharsOf (flinePieces ws) := by
  simp only [flinePieces, fcharsOf, List.flatMap_append, Wat.Line.render]
  rw [show (fwordPieces ws).flatMap FPiece.chars = fcharsOf (fwordPieces ws) from rfl,
    fwordPieces_chars]
  simp [FPiece.chars]

/-! ## The function head lines -/

/-- The signature line's text. -/
def sigText : Silmaril.Wasm.IntType → String
  | .i32 => "(param $x_0 i32) (param $x_1 i32) (result i32)"
  | .i64 => "(param $x_0 i64) (param $x_1 i64) (result i64)"

theorem sig_eq (t : Silmaril.Wasm.IntType) :
    Wat.sigItems (kTypeUse t) = match t with
      | .i32 => ["(param $x_0 i32)", "(param $x_1 i32)", "(result i32)"]
      | .i64 => ["(param $x_0 i64)", "(param $x_1 i64)", "(result i64)"] := by
  cases t <;> decide

theorem fill_sig (t : Silmaril.Wasm.IntType) :
    Wat.fillLines 1 (Wat.sigItems (kTypeUse t)) = [⟨1, sigText t⟩] := by
  cases t <;> decide

theorem sig_join_len (t : Silmaril.Wasm.IntType) :
    (" ".intercalate (Wat.sigItems (kTypeUse t))).length = 46 := by
  cases t <;> decide

theorem quote_len (x : String) : 2 ≤ (Escape.quote x).length := by
  simp [Escape.quote, Escape.quoteBytes, ← String.length_toList]

theorem idSpelling_len (x : String) (h : x.toList ≠ []) : 2 ≤ (Escape.idSpelling x).length := by
  unfold Escape.idSpelling
  split
  · rw [← String.length_toList, String.toList_append, List.length_append]
    have := List.length_pos_iff.mpr h
    simp only [String.length_toList] at this ⊢
    have : "$".length = 1 := rfl
    omega
  · rw [← String.length_toList, String.toList_append, List.length_append]
    have := quote_len x
    simp only [String.length_toList]
    have : "$".length = 1 := rfl
    omega

theorem funcName_ne (i : Nat) : (Convert.funcName i).toList ≠ [] := by
  simp [Convert.funcName]

theorem inter2 (a b : String) : " ".intercalate [a, b] = a ++ " " ++ b := by
  simp [String.intercalate, String.intercalate.go]

theorem inter4 (a b c d : String) :
    " ".intercalate [a, b, c, d] = a ++ " " ++ b ++ " " ++ c ++ " " ++ d := by
  simp [String.intercalate, String.intercalate.go, String.append_assoc]

theorem typeIdx_len (t : Silmaril.Wasm.IntType) :
    (Wat.idx (.id (Convert.typeName (tyNum t)))).length = 4 := by
  cases t <;> decide

/-- The first head line's text. -/
def firstText (i : Nat) (f : KFn) (name : String) : String :=
  "(" ++ " ".intercalate ["func", Escape.idSpelling (Convert.funcName i),
    Wat.paren ["export", Escape.quote name],
    Wat.paren ["type", Wat.idx (.id (Convert.typeName (tyNum f.1)))]]

theorem head_eq (i : Nat) (f : KFn) (name : String) :
    Wat.funcHeadLines 0 ("func" :: Wat.optId (some (Convert.funcName i)) ++ Wat.exportToks [name] ++
        ((kTypeUse f.1).1.map fun x => [Wat.paren ["type", Wat.idx x]]).getD [])
      (Wat.sigItems (kTypeUse f.1)) ++ Wat.fillLines 1 [] =
    [⟨0, firstText i f name⟩, ⟨1, sigText f.1⟩] := by
  have hq := quote_len name
  have hi := idSpelling_len _ (funcName_ne i)
  have hs := sig_join_len f.1
  have hne : (Wat.sigItems (kTypeUse f.1)).isEmpty = false := by cases f.1 <;> decide
  have hfirst : "(" ++ " ".intercalate ("func" :: Wat.optId (some (Convert.funcName i)) ++
      Wat.exportToks [name] ++
      ((kTypeUse f.1).1.map fun x => [Wat.paren ["type", Wat.idx x]]).getD []) =
      firstText i f name := by
    simp [firstText, Wat.optId, Wat.exportToks, kTypeUse]
  have hcond : ¬ (2 * 0 + (firstText i f name ++ " " ++
      " ".intercalate (Wat.sigItems (kTypeUse f.1))).length ≤ Wat.margin) := by
    have ht := typeIdx_len f.1
    simp only [firstText, Wat.paren, inter2, inter4, String.length_append, Wat.margin, ht]
    have : (" " : String).length = 1 := rfl
    have : ("(" : String).length = 1 := rfl
    have : (")" : String).length = 1 := rfl
    have : ("func" : String).length = 4 := rfl
    have : ("export" : String).length = 6 := rfl
    have : ("type" : String).length = 4 := rfl
    omega
  simp only [Wat.funcHeadLines, hfirst, hne, Bool.false_eq_true, ↓reduceIte, hcond,
    Nat.zero_add, fill_sig]
  rfl

theorem typeIdx_eq (t : Silmaril.Wasm.IntType) :
    Wat.idx (.id (Convert.typeName (tyNum t))) = "$" ++ Convert.typeName (tyNum t) := by
  cases t <;> decide

theorem headLines_chars (i : Nat) (f : KFn) (name : String) :
    (([⟨0, firstText i f name⟩, ⟨1, sigText f.1⟩] : List Wat.Line).flatMap
      fun l => (l.render ++ "\n").toList) = fcharsOf (headPieces i f name) := by
  have hsig : ∀ t, ((⟨1, sigText t⟩ : Wat.Line).render ++ "\n").toList =
      fcharsOf [.sp, .sp, .lp, .word "param", .sp, .word "$x_0", .sp, .word (typeWord t), .rp,
        .sp, .lp, .word "param", .sp, .word "$x_1", .sp, .word (typeWord t), .rp, .sp, .lp,
        .word "result", .sp, .word (typeWord t), .rp, .nl] := by
    intro t; cases t <;> decide
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hsig]
  simp [headPieces, firstText, Wat.paren, typeIdx_eq, Wat.Line.render, fcharsOf,
    FPiece.chars, Escape.quote, String.toList_append]

theorem fcharsOf_append (a b : List FPiece) : fcharsOf (a ++ b) = fcharsOf a ++ fcharsOf b := by
  simp [fcharsOf]

theorem fcharsOf_flatMap {α : Type} (g : α → List FPiece) (xs : List α) :
    fcharsOf (xs.flatMap g) = xs.flatMap fun x => fcharsOf (g x) := by
  simp [fcharsOf, List.flatMap_assoc]

theorem fn_chars (i : Nat) (f : KFn) (name : String) :
    ((kFnLines i f name).flatMap fun l => (l.render ++ "\n").toList) =
      fcharsOf (fnPieces i f name) := by
  unfold kFnLines
  rw [head_eq, List.flatMap_append, List.flatMap_append, headLines_chars, List.flatMap_map]
  simp only [fnPieces, fcharsOf_append, fcharsOf_flatMap, line_chars]
  simp [fcharsOf, FPiece.chars, Wat.Line.render]

theorem fns_chars : ∀ L : List ((String × KFn) × Nat),
    ((L.flatMap fun x => kFnLines x.2 x.1.2 x.1.1).flatMap
      fun (l : Wat.Line) => (l.render ++ "\n").toList) =
    L.flatMap fun x => fcharsOf (fnPieces x.2 x.1.2 x.1.1)
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, List.flatMap_append, fn_chars, fns_chars L, List.flatMap_cons]

theorem text_chars (fs : List (String × KFn)) :
    (ktreesWatText fs).toList = fcharsOf (allFPieces fs) := by
  rw [ktreesWatText, toList_join_map, ktreesWatLines, List.flatMap_append, List.flatMap_append,
    type_chars, type_chars]
  have h := fns_chars fs.zipIdx
  simp only [allFPieces, fcharsOf_append, fcharsOf_flatMap]
  exact congrArg _ h

/-! ## Well-formedness -/

theorem FWF_last : ∀ (a : List FPiece), FWF a = true → a ≠ [] → ∃ b w, a = b ++ [w] ∧ fisWs w = true
  | [], _, h => absurd rfl h
  | [p], hw, _ => ⟨[], p, rfl, by simpa [FWF] using hw⟩
  | p :: q :: ps, hw, _ => by
    simp only [FWF, Bool.and_eq_true] at hw
    obtain ⟨b, w, he, hw'⟩ := FWF_last (q :: ps) hw.2 (by simp)
    exact ⟨p :: b, w, by simp [he], hw'⟩

theorem fpairOK_ws {p : FPiece} (h : fisWs p = true) (q : FPiece) : fpairOK p q = true := by
  cases p <;> simp [fisWs] at h <;> rfl

theorem FWF_append : ∀ (a b : List FPiece), FWF a = true → FWF b = true → a ≠ [] →
    FWF (a ++ b) = true
  | [], _, _, _, h => absurd rfl h
  | [p], b, ha, hb, _ => by
    cases b with
    | nil => simpa using ha
    | cons q bs =>
      simp only [List.cons_append, List.nil_append, FWF, Bool.and_eq_true]
      exact ⟨fpairOK_ws (by simpa [FWF] using ha) q, hb⟩
  | p :: q :: ps, b, ha, hb, _ => by
    simp only [FWF, Bool.and_eq_true] at ha
    simp only [List.cons_append, FWF, Bool.and_eq_true]
    exact ⟨ha.1, by simpa using FWF_append (q :: ps) b ha.2 hb (by simp)⟩

theorem FWF_flatMap {α : Type} (g : α → List FPiece) :
    ∀ xs : List α, (∀ x ∈ xs, FWF (g x) = true ∧ g x ≠ []) → FWF (xs.flatMap g) = true
  | [], _ => rfl
  | x :: xs, hg => by
    rw [List.flatMap_cons]
    exact FWF_append _ _ (hg x (by simp)).1
      (FWF_flatMap g xs (fun y hy => hg y (List.mem_cons_of_mem _ hy))) (hg x (by simp)).2

theorem typePieces_wf (t : Silmaril.Wasm.IntType) : FWF (typePieces t) = true := by
  cases t <;> decide

theorem fwordPieces_wf : ∀ (ws : List String), ws ≠ [] → (∀ w ∈ ws, fwordOK w = true) →
    ∀ (q : FPiece) (qs : List FPiece), FWF (q :: qs) = true → q.follows = true →
    FWF (fwordPieces ws ++ q :: qs) = true
  | [], h, _, _, _, _, _ => absurd rfl h
  | [w], _, hw, q, qs, hr, hf => by
    simp only [fwordPieces, List.cons_append, List.nil_append, FWF, fpairOK, Bool.and_eq_true]
    exact ⟨⟨hw w (by simp), hf⟩, hr⟩
  | w :: v :: ws, _, hw, q, qs, hr, hf => by
    have ih := fwordPieces_wf (v :: ws) (by simp) (fun x hx => hw x (by simp_all)) q qs hr hf
    have hv : ∃ r rs, fwordPieces (v :: ws) ++ q :: qs = .word v :: r :: rs := by
      cases ws with
      | nil => exact ⟨q, qs, rfl⟩
      | cons u us => exact ⟨.sp, fwordPieces (u :: us) ++ q :: qs, rfl⟩
    obtain ⟨r, rs, hv⟩ := hv
    rw [hv] at ih
    simp only [fwordPieces, List.cons_append]
    rw [hv]
    show (fpairOK (.word w) .sp && (fpairOK .sp (.word v) && FWF (.word v :: r :: rs))) = true
    simp only [fpairOK, Bool.and_eq_true]
    exact ⟨⟨hw w (by simp), rfl⟩, trivial, ih⟩

theorem flinePieces_wf (ws : List String) (hne : ws ≠ []) (hw : ∀ w ∈ ws, fwordOK w = true) :
    FWF (flinePieces ws) = true := by
  have h := fwordPieces_wf ws hne hw .nl [] rfl rfl
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hv : ∃ r rs, fwordPieces (c :: cs) ++ [FPiece.nl] = r :: rs := by
    cases cs with
    | nil => exact ⟨.word c, [.nl], rfl⟩
    | cons u us => exact ⟨.word c, _, rfl⟩
  obtain ⟨r, rs, hv⟩ := hv
  simp only [flinePieces, List.cons_append, List.nil_append]
  rw [hv] at h ⊢
  simp only [FWF, fpairOK, Bool.and_eq_true]
  exact ⟨trivial, trivial, h⟩

theorem fwordOK_of_plain {w : String} (h : PlainWord w) : fwordOK w = true := by
  simpa [fwordOK, PlainWord] using h

theorem headPieces_wf (i : Nat) (f : KFn) (name : String)
    (hi : PlainWord (Escape.idSpelling (Convert.funcName i))) (hn : name.toUTF8.size < 2 ^ 32) :
    FWF (headPieces i f name) = true := by
  have hw := fwordOK_of_plain hi
  have hn' : name.utf8ByteSize < 2 ^ 32 := by simpa using hn
  obtain ⟨t, c⟩ := f
  cases t <;> simp [headPieces, FWF, fpairOK, hw, FPiece.follows, FPiece.afterLp, fisWs] <;>
    exact ⟨by decide, by decide, hn', by decide⟩

theorem fnPieces_wf (i : Nat) (f : KFn) (name : String)
    (hi : PlainWord (Escape.idSpelling (Convert.funcName i))) (hn : name.toUTF8.size < 2 ^ 32)
    (hf : ∀ ins ∈ f.2.tcode, FlatAt 1 ins (kWords ins)) : FWF (fnPieces i f name) = true := by
  unfold fnPieces
  rw [List.append_assoc]
  refine FWF_append _ _ (headPieces_wf i f name hi hn) ?_ (by simp [headPieces])
  have hb : FWF (f.2.tcode.flatMap fun ins => flinePieces (kWords ins)) = true :=
    FWF_flatMap _ _ fun ins hins =>
      ⟨flinePieces_wf _ (hf ins hins).ne fun w hw => fwordOK_of_plain ((hf ins hins).words w hw),
        by simp [flinePieces]⟩
  have hne : (f.2.tcode.flatMap fun ins => flinePieces (kWords ins)) ≠ [] := by
    obtain ⟨ins, hins⟩ := List.exists_mem_of_ne_nil _ (KTreesWatLayout.tcode_ne f.2)
    intro h
    rw [List.flatMap_eq_nil_iff] at h
    simpa [flinePieces] using h ins hins
  exact FWF_append _ _ hb rfl hne

theorem allFPieces_wf (fs : List (String × KFn))
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.2.tcode, FlatAt 1 ins (kWords ins))
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) (hlen : fs.length < 2 ^ 32) :
    FWF (allFPieces fs) = true := by
  unfold allFPieces
  refine FWF_append _ _ (FWF_append _ _ (typePieces_wf _) (typePieces_wf _) (by simp [typePieces]))
    ?_ (by simp [typePieces])
  refine FWF_flatMap _ _ fun x hx => ⟨?_, by simp [fnPieces, headPieces]⟩
  obtain ⟨⟨p, i⟩, rfl⟩ : ∃ y, x = y := ⟨x, rfl⟩
  have hp : p ∈ fs := List.fst_mem_of_mem_zipIdx hx
  have hi : i < fs.length := by
    have := List.mem_zipIdx' hx
    omega
  have hw := KTreesWatLayout.call_word i (by have : (2 : Nat) ^ 32 ≤ 10 ^ 20 := by decide
                                             omega)
  exact fnPieces_wf i p.2 p.1 hw.1 (hn p hp) (hf p hp)

/-! ## Tokens -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (toks_listOf elemToks_append
  brackets brackets_elems)

theorem ftoksOf_append (a b : List FPiece) : ftoksOf (a ++ b) = ftoksOf a ++ ftoksOf b := by
  simp [ftoksOf]

theorem type_toks (t : Silmaril.Wasm.IntType) : ftoksOf (typePieces t) = toks (kTypeTree t) := by
  cases t <;> decide

theorem classify_dollar (s : String) (h : s.toList ≠ []) :
    classify ("$" ++ s).toList = .id s := by
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil h
  have : ("$" ++ s).toList = '$' :: c :: cs := by simp [String.toList_append, hc]
  rw [this]
  simp only [classify, ↓reduceIte]
  rw [← hc, String.ofList_toList]

theorem funcName_valid (i : Nat) : Escape.isValidIdentifier (Convert.funcName i) = true := by
  have hall : ∀ c ∈ (Convert.funcName i).toList, IsIdChar c := by
    rw [KTreesWatLayout.funcName_chars]; intro c hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact KTreesWatLayout.digits_id i c hc
  simp only [Escape.isValidIdentifier, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true]
  refine ⟨funcName_ne i, fun c hc => ?_⟩
  simp [Escape.isIdChar, hall c hc]

theorem idSpelling_funcName (i : Nat) :
    Escape.idSpelling (Convert.funcName i) = "$" ++ Convert.funcName i := by
  simp [Escape.idSpelling, funcName_valid i]

theorem classify_lit (w : String) (h : w.toList.head? ≠ some '$') :
    classify w.toList = .sym w := by
  unfold classify
  split
  · rename_i c d ds hc
    rw [hc] at h
    have hc' : c ≠ '$' := fun e => h (by rw [e]; rfl)
    simp only [hc', ↓reduceIte, String.ofList_toList]
  · simp

theorem head_toks (i : Nat) (f : KFn) (name : String) :
    ftoksOf (headPieces i f name) = .lp :: elemToks (kFnHead i f name) := by
  have h1 := classify_dollar (Convert.funcName i) (funcName_ne i)
  rw [← idSpelling_funcName] at h1
  have hT : ∀ t : Silmaril.Wasm.IntType,
      classify ("$" ++ Convert.typeName (tyNum t)).toList = .id (Convert.typeName (tyNum t)) :=
    fun t => classify_dollar _ (by cases t <;> decide)
  have hx0 : classify "$x_0".toList = .id (Convert.localName 0) := by
    rw [OpTreeWaxLex.localName_zero]; decide
  have hx1 : classify "$x_1".toList = .id (Convert.localName 1) := by
    rw [OpTreeWaxLex.localName_one]; decide
  have hw : ∀ w : String, w.toList.head? ≠ some '$' → classify w.toList = .sym w := classify_lit
  have hty : ∀ t, classify (typeWord t).toList = .sym (typeWord t) :=
    fun t => hw _ (by cases t <;> decide)
  simp only [headPieces, kFnHead, ftoksOf, List.flatMap_cons, List.flatMap_nil, FPiece.toks,
    elemToks, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, toks_listOf, h1,
    hT, hx0, hx1, hty, hw "func" (by decide), hw "export" (by decide), hw "type" (by decide),
    hw "param" (by decide), hw "result" (by decide)]
  simp [toks, String.toUTF8]

theorem fwordPieces_toks : ∀ ws : List String,
    ftoksOf (fwordPieces ws) = ws.map fun w => .atom (classify w.toList)
  | [] => rfl
  | [w] => rfl
  | w :: v :: ws => by
    show [Tok.atom (classify w.toList)] ++ ([] ++ ftoksOf (fwordPieces (v :: ws))) = _
    rw [fwordPieces_toks (v :: ws)]
    simp

theorem body_toks (is : List Target.TInstr) :
    ftoksOf (is.flatMap fun ins => flinePieces (kWords ins)) = elemToks (flatAtoms kWords is) := by
  simp only [ftoksOf, List.flatMap_assoc, flatAtoms, elemToks, List.map_flatMap]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.flatten_append] at ih ⊢
    rw [ih]
    have := fwordPieces_toks (kWords i)
    simp only [ftoksOf] at this
    simp [flinePieces, List.flatMap_append, FPiece.toks, this]
    clear this ih
    induction kWords i with
    | nil => rfl
    | cons w ws ih2 =>
      simp only [List.map_cons, List.flatten_cons]
      rw [← ih2]
      rfl

theorem fn_toks (i : Nat) (f : KFn) (name : String) :
    ftoksOf (fnPieces i f name) = toks (kFnTree i f name) := by
  rw [kFnTree, toks_listOf, elemToks_append, fnPieces, ftoksOf_append, ftoksOf_append, head_toks,
    body_toks]
  simp [ftoksOf, FPiece.toks]

theorem all_toks (fs : List (String × KFn)) :
    ftoksOf (allFPieces fs) = elemToks (kTypeTree .i32 :: kTypeTree .i64 ::
      fs.zipIdx.map fun (p, i) => kFnTree i p.2 p.1) := by
  simp only [allFPieces, ftoksOf_append, type_toks, elemToks, List.map_cons, List.flatten_cons,
    List.append_assoc, List.map_map]
  congr 2
  simp only [ftoksOf, List.flatMap_assoc]
  rw [List.flatten_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨p, i⟩ -
  have := fn_toks i p.2 p.1
  simpa [ftoksOf] using this

/-! ## The document -/

/-- The document's trees. -/
def kTrees (fs : List (String × KFn)) : List SExp :=
  kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => kFnTree i p.2 p.1

theorem lex_text (fs : List (String × KFn))
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.2.tcode, FlatAt 1 ins (kWords ins))
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) (hlen : fs.length < 2 ^ 32) :
    lexGoFull .core3 ((ktreesWatText fs).toList.length + 1) (ktreesWatText fs).toList =
      some (elemToks (kTrees fs)) := by
  have hnil : ∀ m ≥ 1, lexGoFull .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have h := lexFull_pieces (allFPieces fs) (allFPieces_wf fs hf hn hlen) [] [] 1 hnil
  rw [text_chars]
  have := h ((fcharsOf (allFPieces fs)).length + 1) (by omega)
  simpa [all_toks, kTrees] using this

theorem proper_type (t : Silmaril.Wasm.IntType) :
    Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper (kTypeTree t) := by
  refine .list ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  · refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl)
    · exact .atom _
    · refine .list ?_; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl) <;> exact .atom _
    · refine .list ?_; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> exact .atom _

theorem proper_fn (i : Nat) (f : KFn) (name : String) :
    Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper (kFnTree i f name) := by
  refine .list ?_
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [kFnHead, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .atom _
    · exact .atom _
    all_goals
      refine .list ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact .atom _
  · simp only [flatAtoms, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, w, _, rfl⟩ := hx
    exact .atom _

theorem bracket_trees (fs : List (String × KFn)) :
    bracketExec? (elemToks (kTrees fs)) = some (doc (kTrees fs)) := by
  have hp : ∀ x ∈ kTrees fs,
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper x := by
    intro x hx
    simp only [kTrees, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨⟨p, i⟩, -, rfl⟩
    · exact proper_type _
    · exact proper_type _
    · exact proper_fn i p.2 p.1
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks (kTrees fs)).length + 1) (by omega)
  simp only [List.append_nil] at this
  simp only [bracketExec?, treesExec?, this]
  rfl

/-- **The production reader on the multi-function text.** -/
theorem sexpWatFullExec_text (fs : List (String × KFn))
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.2.tcode, FlatAt 1 ins (kWords ins))
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) (hlen : fs.length < 2 ^ 32) :
    sexpWatFullExec? .core3 (ktreesWatText fs) = some (ktreesDoc fs) := by
  have hl := lex_text fs hf hn hlen
  have hb := bracket_trees fs
  have hfull : sexpWat .core3 (ktreesWatText fs) (doc (kTrees fs)) :=
    ⟨_, lexGoFull_sound .core3 _ _ _ hl, bracketExec?_sound hb⟩
  unfold sexpWatFullExec?
  cases hbyte : sexpWatByteExec? .core3 (ktreesWatText fs) with
  | some tree =>
    have h1 := sexpWat_of_byteExec hbyte
    have := sexpWat_functional .core3 h1 hfull
    simp only [this]
    rfl
  | none =>
    simp only [hl, Option.bind_some, hb]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex
