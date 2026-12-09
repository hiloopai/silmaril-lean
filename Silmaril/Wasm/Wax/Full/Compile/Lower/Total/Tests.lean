module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

@[expose] public section

/-! # Totality of the lowering dispatcher: tests

`nestSeq n` is a `nop` inside `n` one-element sequences, so its `lowerDepth` is `n + 1`.

* **Kernel-checked, every depth:** `lowerWith_nestSeq` says the production lowering gives
  `[nop]` for every `n`, with the registered lanes of any gc environment, any typing and any
  state. `legacy_nestSeq_fails` says the previous, capped function (`lowerFuel` at
  `dispatchFuel`) failed on every `nestSeq n` with `n ≥ dispatchFuel`. `nestSeq dispatchFuel`
  is therefore a valid input that used to hit the cap and now lowers.
* **Executed:** the `#guard`s run the production `lowerWith` on `nestSeq (dispatchFuel + 5)`
  and the capped function on the same input. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Total.Tests

open Target Elab

def an : Annot := ⟨#[], Loc.dummy⟩

/-- A `nop` inside `n` one-element sequences. -/
def nestSeq : Nat → TypedInstr
  | 0 => .mk .nop an {}
  | n + 1 => .mk (.sequence [nestSeq n]) an {}

theorem lowerDepth_nestSeq (n : Nat) : lowerDepth (nestSeq n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nestSeq, lowerDepth, descDepth, listDepth, ih]

private theorem attach_empty (T : Typing) (s : LState) (code : List TInstr) :
    ((liftE (attachHintsLast T.info.remap {} code) : LowerM (List TInstr)).run T).run s =
      .ok (code, s) := rfl

/-- Production lowering of `nestSeq n`, at every depth `n`. -/
theorem lowerWith_nestSeq (L : GC.LEnv) (T : Typing) (s : LState) (n : Nat) :
    ((lowerWith (lanesWith L) (nestSeq n)).run T).run s = .ok ([.nop], s) := by
  induction n generalizing s with
  | zero => rw [lowerWith_lanesWith_unfold]; rfl
  | succ n ih =>
    rw [lowerWith_lanesWith_unfold]
    simp only [nestSeq, lowerDescWith, Instr.desc, Instr.hints, List.mapM_cons, List.mapM_nil,
      bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run] at ih ⊢
    simp [ih, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, pure,
      ReaderT.pure, StateT.pure, Except.pure, attachHintsLast, Hints.isEmpty, liftE]

/-- The previous, capped lowering (`lowerFuel` at `dispatchFuel`) failed on these inputs. -/
theorem legacy_nestSeq_fails (lanes : List LowerLane) (T : Typing) (s : LState) :
    ∀ k n, k ≤ n → ((lowerFuel lanes k (nestSeq n)).run T).run s =
      .error "lowering: instructions nested too deeply" := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := ih m (by omega)
    simp only [ReaderT.run, StateT.run] at h
    simp only [lowerFuel, nestSeq, lowerDescWith, Instr.desc, List.mapM_cons, List.mapM_nil,
      bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run,
      read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure,
      StateT.pure, Except.pure]
    rw [h]

theorem legacy_capped (lanes : List LowerLane) (T : Typing) (s : LState) :
    ((lowerFuel lanes dispatchFuel (nestSeq dispatchFuel)).run T).run s =
      .error "lowering: instructions nested too deeply" :=
  legacy_nestSeq_fails lanes T s _ _ (Nat.le_refl _)

def T0 : Typing := ⟨{}, {}⟩

/-- `"nop"` when `f` lowers `i` to exactly `[nop]`, the error message when it fails. -/
def runLower (f : TypedInstr → LowerM (List TInstr)) (i : TypedInstr) : String :=
  match ((f i).run T0).run {} with
  | .ok ([.nop], _) => "nop"
  | .ok _ => "other code"
  | .error e => e

def deep : TypedInstr := nestSeq (dispatchFuel + 5)

#guard runLower (lowerWith lanes) deep == "nop"
#guard runLower (lowerFuel lanes dispatchFuel) deep == "lowering: instructions nested too deeply"
#guard runLower (lowerWith lanes) (nestSeq 3) == "nop"

end Silmaril.Wasm.Wax.Full.Lower.Total.Tests
