module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprLoopBase
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockOperandParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

/-- Relabel the kind carried by a `done` step. -/
def adj (k : Kind) : ForInStep St → ForInStep St
  | .done (y, _) => .done (y, k)
  | .yield z => .yield z

theorem etBody_kind (ts : Array LToken) (n p s j : Nat) (x : Instr Loc) (k : Kind) :
    etBody ts n p s j (x, k) = adj k <$> etBody ts n p s j (x, .plain) := by
  simp only [etBody, map_bind]
  congr 1; funext t
  split
  · split
    · simp [adj]
    · simp only [map_bind]
      congr 1; funext _; congr 1; funext _; congr 1; funext _
      split
      · simp only [map_bind]; congr 1; funext _
        split <;> simp [Functor.map_map, adj]
      · simp [adj]
  · split <;> (try simp only [map_bind]) <;>
      (repeat' (first | (refine bind_congr fun _ => ?_) | split | (simp only [map_bind]))) <;>
      simp_all [adj, map_pure]

/-- The loop from `(x, k)`: either it stops at once and returns its input kind, or its result does
not depend on `k`. -/
theorem forIn_kind (ts : Array LToken) (n p s : Nat) : ∀ (L : List Nat) (x : Instr Loc) (i : Nat),
    (∃ y j, ∀ k, frun (forIn L (x, k) (etBody ts n p s)) i = .ok ((y, k), j)) ∨
    (∃ res, ∀ k, frun (forIn L (x, k) (etBody ts n p s)) i = res)
  | [], x, i => .inl ⟨x, i, fun k => rfl⟩
  | a :: L, x, i => by
    have hk : ∀ k, frun (etBody ts n p s a (x, k)) i =
        (match frun (etBody ts n p s a (x, .plain)) i with
          | .ok (r, j) => .ok (adj k r, j)
          | .error e => .error e) := fun k => by
      rw [etBody_kind, frun_map]; cases frun (etBody ts n p s a (x, .plain)) i <;> rfl
    cases h : frun (etBody ts n p s a (x, .plain)) i with
    | error e =>
      exact .inr ⟨.error e, fun k => by rw [frun_forIn_cons, hk, h]⟩
    | ok v =>
      obtain ⟨r, j⟩ := v
      cases r with
      | done st =>
        exact .inl ⟨st.1, j, fun k => by rw [frun_forIn_cons, hk, h]; rfl⟩
      | yield z =>
        exact .inr ⟨frun (forIn L z (etBody ts n p s)) j, fun k => by
          rw [frun_forIn_cons, hk, h]; rfl⟩

/-- **`exprTail` does not depend on the left operand's kind**, except that a tail with no step
returns the input kind. -/
theorem exprTail_kind {ts : Array LToken} {n p s i j : Nat} {lhs y : Instr Loc} {k₀ k' : Kind}
    (h : frun (exprTail ts (n + 1) p false s lhs k₀) i = .ok ((y, k'), j)) (k : Kind) :
    ∃ k'', frun (exprTail ts (n + 1) p false s lhs k) i = .ok ((y, k''), j) := by
  rw [exprTail_eq, frun_bind] at h ⊢
  rcases forIn_kind ts n p s (List.range' 0 (ts.size + 1)) lhs i with ⟨y', j', hy⟩ | ⟨res, hr⟩
  · rw [hy k₀] at h; rw [hy k]
    have h' : (y', k₀) = (y, k') ∧ j' = j := by simpa [frun_pure] using h
    obtain ⟨he, rfl⟩ := h'
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    exact ⟨k, rfl⟩
  · rw [hr k₀] at h; rw [hr k]
    exact ⟨k', h⟩

/-- **A block in operand position**: production `operand` falls through to `blockInstr` and tags
the result `.block`. -/
theorem frun_operand_block {ts : Array LToken} {i n j : Nat} {u : Token} {r : List Token}
    {b : Instr Loc} (h : (KL ts).drop i = u :: r) (hu : startsBlockInstr u = true)
    (hb : frun (blockInstr ts n) i = .ok (b, j)) :
    frun (operand ts (n + 1)) i = .ok ((b, .block), j) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  cases u <;> simp [startsBlockInstr] at hu <;>
  · simp only [operand, frun_bind, hs, hpk, htok, startsBlockInstr, ↓reduceIte, hb, frun_pure]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse in
/-- `exprTail` stops at `else`, at any minimum level and kind. -/
theorem frun_exprTail_else {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc}
    {k : Kind} {r : List Token} (h : (KL ts).drop i = .else_ :: r) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) := by
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = .else_ :: r →
      frun (etBody ts n mp s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    simp only [etBody, frun_bind, hpk, htok]
    rfl
  rw [exprTail_eq]
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n mp s)) i =
      .ok ((lhs, k), i) := by
    rw [range_cons, frun_forIn_cons, hstop 0 (lhs, k) i (by simpa using h)]
  simp only [frun_bind, hfor, frun_pure]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockOperandParse
