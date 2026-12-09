module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamStmtListParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamArgListParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: `stmtList` over statements and block instructions

* `blk_loop`: the `stmtList` loop over a `BlkSeq`, for any loop body with the production steps
  (statement, block instruction, a `;` item, `}`, done).
* `frun_stmtList_blk`: production `stmtList` reads a whole `BlkSeq` before `}`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.StmtBlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- The raw items of one run item: a statement or block, and the `;` after a block. -/
def item : Instr Loc × Bool → List RawStmt
  | (e, false) => [.plain e]
  | (e, true) => [.plain e, .semi]

theorem filter_items (p : RawStmt → Bool) (hp : ∀ e, p (.plain e) = true) (hs : p .semi = false) :
    ∀ (es : List (Instr Loc)) (bs : List Bool), bs.length = es.length →
      ((es.zip bs).flatMap item).filter p = es.map RawStmt.plain
  | [], [], _ => rfl
  | e :: es, b :: bs, h => by
    have ih := filter_items p hp hs es bs (by simpa using h)
    cases b <;> simp [item, hp, hs, ih]

theorem processStmts_items (es : List (Instr Loc)) (bs : List Bool) (h : bs.length = es.length) :
    processStmts ((es.zip bs).flatMap item) = .ok es := by
  unfold processStmts
  rw [filter_items _ (fun _ => rfl) rfl es bs h]
  simpa using go_plain es []

theorem split1 {L : List Nat} (h : 1 ≤ L.length) : ∃ a L', L = a :: L' := by
  match L, h with
  | a :: L', _ => exact ⟨a, L', rfl⟩

theorem split2 {L : List Nat} (h : 2 ≤ L.length) : ∃ a b L', L = a :: b :: L' := by
  match L, h with
  | a :: b :: L', _ => exact ⟨a, b, L', rfl⟩

theorem blk_le {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)} {bs : List Bool}
    (hs : BlkSeq ts n i es bs j) : i ≤ j := by
  induction hs <;> omega

/-- The `stmtList` loop over a `BlkSeq`, for any loop body with the production steps. -/
theorem blk_loop {ts : Array LToken} {n : Nat} (f : Nat → SState → P (ForInStep SState))
    (hdone : ∀ a (st : SState) i, st.2.2 = true → frun (f a st) i = .ok (.done st, i))
    (hstmt : ∀ a raw i e q t r r', (KL ts).drop i = t :: r → StmtHead t →
      frun (statement ts n) i = .ok (e, q) → (KL ts).drop q = .semi :: r' →
      frun (f a (raw, #[], false)) i = .ok (.yield (raw.push (.plain e), #[], false), q + 1))
    (hblock : ∀ a raw i e q t r u r', (KL ts).drop i = t :: r → startsBlockInstr t = true →
      frun (blockInstr ts n) i = .ok (e, q) → (KL ts).drop q = u :: r' →
      continuesOnly u = false →
      frun (f a (raw, #[], false)) i = .ok (.yield (raw.push (.plain e), #[], false), q))
    (hsemi : ∀ a raw i r, (KL ts).drop i = .semi :: r →
      frun (f a (raw, #[], false)) i = .ok (.yield (raw.push .semi, #[], false), i + 1))
    (hend : ∀ a raw i r, (KL ts).drop i = .rbrace :: r →
      frun (f a (raw, #[], false)) i = .ok (.yield (raw, #[], true), i))
    {i j : Nat} {es : List (Instr Loc)} {bs : List Bool} (hs : BlkSeq ts n i es bs j) :
    ∀ (raw : Array RawStmt) (L : List Nat) (r : List Token),
      (KL ts).drop j = .rbrace :: r → j + 2 ≤ i + L.length →
        frun (forIn L ((raw, #[], false) : SState) f) i =
          .ok ((raw ++ ((es.zip bs).flatMap item).toArray, #[], true), j) := by
  induction hs with
  | nil i =>
    intro raw L r hr hl
    obtain ⟨a, b, L, rfl⟩ := split2 (L := L) (by omega)
    · rw [frun_forIn_cons, hend a raw i r hr]
      simp only
      rw [frun_forIn_cons, hdone b _ i rfl]
      simp
  | @stmt i q j t r0 r' e es bs hd hh hiq hst hq hs ih =>
    intro raw L r hr hl
    have hle := blk_le hs
    obtain ⟨a, L, rfl⟩ := split1 (L := L) (by omega)
    · have hrec := ih (raw.push (.plain e)) L r hr (by simp at hl ⊢; omega)
      rw [frun_forIn_cons, hstmt a raw i e q t r0 r' hd hh hst hq]
      simp only
      rw [hrec]
      simp [item]
  | @block i q j t u r0 r' e es bs hd hb hiq hbk hq hc hns hs ih =>
    intro raw L r hr hl
    have hle := blk_le hs
    obtain ⟨a, L, rfl⟩ := split1 (L := L) (by omega)
    · have hrec := ih (raw.push (.plain e)) L r hr (by simp at hl ⊢; omega)
      rw [frun_forIn_cons, hblock a raw i e q t r0 u r' hd hb hbk hq hc]
      simp only
      rw [hrec]
      simp [item]
  | @blockSemi i q j t r0 r' e es bs hd hb hiq hbk hq hs ih =>
    intro raw L r hr hl
    have hle := blk_le hs
    obtain ⟨a, b, L, rfl⟩ := split2 (L := L) (by omega)
    · have hrec := ih ((raw.push (.plain e)).push .semi) L r hr
        (by simp at hl ⊢; omega)
      rw [frun_forIn_cons, hblock a raw i e q t r0 .semi r' hd hb hbk hq rfl]
      simp only
      rw [frun_forIn_cons, hsemi b _ q r' hq]
      simp only
      rw [hrec]
      simp [item]

/-- **Statement list with blocks**: production `stmtList` reads a whole `BlkSeq` before `}`. -/
theorem blk_bs_len {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)} {bs : List Bool}
    (hs : BlkSeq ts n i es bs j) : bs.length = es.length := by
  induction hs <;> simp_all

theorem frun_stmtList_blk {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)}
    {bs : List Bool} {r : List Token} (hs : BlkSeq ts n i es bs j)
    (hr : (KL ts).drop j = .rbrace :: r) :
    frun (stmtList ts (n + 1)) i = .ok (es, j) := by
  have hle := blk_le hs
  have hsz : j < ts.size := by
    have := congrArg List.length hr
    simp only [List.length_drop, KL, List.length_map, Array.length_toList,
      List.length_cons] at this
    omega
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  simp only [stmtList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [blk_loop _ ?hdone ?hstmt ?hblock ?hsemi ?hend hs #[] _ r hr (by simp; omega)]
  · simp [liftE, processStmts_items es bs (blk_bs_len hs), frun_pure]
  case hdone =>
    intro a ⟨r1, r2, r3⟩ i' hst
    simp only at hst
    subst hst
    simp only [↓reduceIte, frun_pure]
  case hstmt =>
    intro a raw i' e q t r0 r' hd hh he hq
    obtain ⟨hns, hnh, hnb, hse⟩ := hh
    have h1 : (t == Token.semi) = false := by simpa using hns
    have h2 : (t == Token.sharp) = false := by simpa using hnh
    simp only [Bool.false_eq_true, ↓reduceIte, frun_bind, frun_peek hd, h1, hnb, h2, hse, he,
      frun_accept_yes hq, Bool.not_true, Array.isEmpty_empty, frun_pure]
  case hblock =>
    intro a raw i' e q t r0 u r' hd hb he hq hc
    have h1 : (t == Token.semi) = false := by
      cases t <;> simp_all [startsBlockInstr]
    obtain ⟨s, hs0⟩ := frun_startPos ts i'
    simp only [Bool.false_eq_true, ↓reduceIte, frun_bind, frun_peek hd, h1, hb, hs0, he,
      frun_peek hq, hc, Array.isEmpty_empty, frun_pure]
  case hsemi =>
    intro a raw i' r0 hd
    obtain ⟨_, ha, _⟩ := frun_advance hd
    simp only [Bool.false_eq_true, ↓reduceIte, frun_bind, frun_peek hd, beq_self_eq_true, ha,
      Array.isEmpty_empty, frun_pure]
  case hend =>
    intro a raw i' r0 hd
    simp only [Bool.false_eq_true, ↓reduceIte, frun_bind, frun_peek hd]
    rfl

/-! ## The nested `do` fixture -/

/-- An identifier read as a whole `;`-terminated statement. -/
theorem frun_statement_get {ts : Array LToken} {k i : Nat} {x : String} {r : List Token}
    (h : (KL ts).drop i = .ident x :: .semi :: r) :
    ∃ l, frun (statement ts (k + 4)) i = .ok (mkI (.get ⟨x, l⟩) l, i + 1) := by
  obtain ⟨l, he⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_ident
    (m := k) (mp := 0) h ⟨by simp, by simp, by simp⟩ (Or.inl (by simp))
  exact ⟨l, Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.statement_ident (n := k + 2) h (by simp) rfl he (Or.inl rfl)⟩

/-- **The nested `do` fixture**: `do { do { a; }; b; }`, at any cursor, locations and suffix. -/
theorem frun_nested_do {ts : Array LToken} {k i : Nat} {a b : String} {r : List Token}
    (h : (KL ts).drop i = [.do_, .lbrace, .do_, .lbrace, .ident a, .semi, .rbrace, .semi,
      .ident b, .semi, .rbrace] ++ r) :
    ∃ la lb lb₁ l₁ lo lo', frun (blockInstr ts (k + 10)) i =
      .ok (mkI (.block none { params := [], results := [] }
        ⟨[mkI (.block none { params := [], results := [] }
            ⟨[mkI (.get ⟨a, la⟩) la], lb₁⟩) l₁,
          mkI (.get ⟨b, lb⟩) lb], lo⟩) lo', i + 11) := by
  have d : ∀ k', (KL ts).drop (i + k') = (([.do_, .lbrace, .do_, .lbrace, .ident a, .semi,
      .rbrace, .semi, .ident b, .semi, .rbrace] : List Token) ++ r).drop k' := fun k' => by
    rw [← List.drop_drop, h]
  have h2 : (KL ts).drop (i + 2) = .do_ :: .lbrace :: .ident a :: .semi :: .rbrace :: .semi ::
      .ident b :: .semi :: .rbrace :: r := by rw [d]; rfl
  have h4 : (KL ts).drop (i + 4) = .ident a :: .semi :: .rbrace :: .semi :: .ident b :: .semi ::
      .rbrace :: r := by rw [d]; rfl
  have h5 : (KL ts).drop (i + 4 + 1) = .semi :: .rbrace :: .semi :: .ident b :: .semi ::
      .rbrace :: r := by rw [show i + 4 + 1 = i + 5 by omega, d]; rfl
  have h6 : (KL ts).drop (i + 4 + 1 + 1) = .rbrace :: .semi :: .ident b :: .semi :: .rbrace :: r :=
    by rw [show i + 4 + 1 + 1 = i + 6 by omega, d]; rfl
  have h7 : (KL ts).drop (i + 4 + 1 + 1 + 1) = .semi :: .ident b :: .semi :: .rbrace :: r := by
    rw [show i + 4 + 1 + 1 + 1 = i + 7 by omega, d]; rfl
  have h8 : (KL ts).drop (i + 4 + 1 + 1 + 1 + 1) = .ident b :: .semi :: .rbrace :: r := by
    rw [show i + 4 + 1 + 1 + 1 + 1 = i + 8 by omega, d]; rfl
  have h9 : (KL ts).drop (i + 4 + 1 + 1 + 1 + 1 + 1) = .semi :: .rbrace :: r := by
    rw [show i + 4 + 1 + 1 + 1 + 1 + 1 = i + 9 by omega, d]; rfl
  have h10 : (KL ts).drop (i + 4 + 1 + 1 + 1 + 1 + 1 + 1) = .rbrace :: r := by
    rw [show i + 4 + 1 + 1 + 1 + 1 + 1 + 1 = i + 10 by omega, d]; rfl
  -- the inner body `a;`
  obtain ⟨la, hsa⟩ := frun_statement_get (k := k) h4
  have hin : StmtSeq ts (k + 4) (i + 4) [mkI (.get ⟨a, la⟩) la] (i + 4 + 1 + 1) :=
    Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtSeq_cons h4 (Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_ident a) (by omega) hsa h5
      Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtSeq_nil
  obtain ⟨lb₁, l₁, hinner⟩ :=
    Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.blockInstr_do_seq (n := k + 4) h2 hin h6
  -- the outer body: the inner block with its `;`, then `b;`
  obtain ⟨lb, hsb⟩ := frun_statement_get (k := k + 3) h8
  have hout : BlkSeq ts (k + 7) (i + 2)
      [mkI (.block none { params := [], results := [] } ⟨[mkI (.get ⟨a, la⟩) la], lb₁⟩) l₁,
        mkI (.get ⟨b, lb⟩) lb] [true, false] (i + 4 + 1 + 1 + 1 + 1 + 1 + 1) :=
    .blockSemi h2 rfl (by omega) hinner h7
      (.stmt h8 (Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_ident b) (by omega) hsb h9 (.nil _))
  have hsl := frun_stmtList_blk hout h10
  obtain ⟨lo, lo', hdo⟩ :=
    Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.blockInstr_do (n := k + 8) h hsl h10
  exact ⟨la, lb, lb₁, l₁, lo, lo', hdo⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.StmtBlockParse
