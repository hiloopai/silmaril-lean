module

public import Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped.Loop
public import Silmaril.Wasm.Wax.Full.Elab.Total.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Elab.Scoped

private theorem depth {i : Instr Loc} {is : List (Instr Loc)} (h : i ∈ is) :
    nestDepth i ≤ listDepth is := by
  induction is with
  | nil => cases h
  | cons j js ih =>
    rw [listDepth]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

def Synth (i : Instr Loc) (m : ElabM TypedInstr) := Reads i m ∧ Runs i m

def Against (i : Instr Loc) (t : IValType) (m : ElabM TypedInstr) :=
  t = i32 → Reads i m

theorem step (fr : List (String × String × Bool)) (cd : Bool)
    (i : Instr Loc) (ei : Recur) (ec : Check)
    (ih : ∀ j, nestDepth j < nestDepth i → Synth j (ei j))
    (chk : ∀ j, nestDepth j < nestDepth i → Reads j (ec i32 j)) :
    Runs i (elabDescWith (configWith fr cd) ei ec i) := by
  intro Γ Δ src env s ctx
  cases src with
  | @nop _ a h =>
    exact ⟨.mk .nop (annot #[] a) h, s.store, s.locals, rfl, .nop, rfl, rfl, reflExt _, ctx⟩
  | @declare _ x a =>
    exact ⟨_, _, _, declareRun _ _ _ x a env s, .declare, rfl, rfl, growExt _, pushCtx ctx x⟩
  | @bind _ x v a h init =>
    obtain ⟨j, run, val, erase, cells⟩ := chk v (Nat.lt_succ_self _) init env s ctx
    refine ⟨_, _, _, bindRun _ _ _ x a h env s run cells, .bind val, ?_, rfl,
      transExt (growExt _) (growExt _), pushCtx (keep ctx (growExt _)) x⟩
    simp only [Instr.mapInfo, InstrDesc.mapInfo, Instr.mapInfoOpt, erase, annot]
  | @set _ v a h x hx rhs =>
    obtain ⟨l, hl, ht⟩ := lookup ctx hx
    obtain ⟨j, run, val, erase, cells⟩ := chk v (Nat.lt_succ_self _) rhs env s ctx
    refine ⟨_, _, _, setRun _ _ _ x a h env s hl ht run cells, .set hx val, ?_, rfl,
      growExt _, keep ctx (growExt _)⟩
    simp only [Instr.mapInfo, InstrDesc.mapInfo, erase, annot]
  | @loop _ _ l c b bl a h test body =>
    simp only [nestDepth, descDepth, optDepth, blockDepth] at ih
    obtain ⟨c', run, val, erase, cells⟩ := (ih c (by omega)).1 test env s ctx
    have entry : Context Γ (enter s l) := keep (s := s) ctx (growExt s.store)
    obtain ⟨ts, st, ls, tr, typed, back, -, ex, -⟩ := traceOf body
      (fun k hk => (ih k (by have := depth hk; omega)).2) env _ entry
    have ext := transExt (growExt s.store) ex
    refine ⟨_, _, _, loopRun fr cd ec bl a h run cells (.plain (l := l) (sequence tr)),
      .loop val typed, ?_, rfl, ext, keep ctx ext⟩
    simp only [Instr.mapInfo, InstrDesc.mapInfo, Instr.mapInfoOpt, Instr.mapInfoBlock,
      erase, back, annot]
  | @step _ _ _ c b bl j a h l test body next =>
    simp only [nestDepth, descDepth, optDepth, blockDepth] at ih
    obtain ⟨c', run, val, erase, cells⟩ := (ih c (by omega)).1 test env s ctx
    have entry : Context Γ (enter s l) := keep (s := s) ctx (growExt s.store)
    obtain ⟨ts, st, ls, tr, typed, back, len, ex, ctx'⟩ := traceOf body
      (fun k hk => (ih k (by have := depth hk; omega)).2) env _ entry
    have ext := transExt (growExt s.store) ex
    have stepIH : Runs j (ei j) := (ih j (by omega)).2
    cases l with
    | none =>
      obtain ⟨j', st', ls', hj, tj, ej, cj, ex', -⟩ := stepIH next env _ ctx'
      have both := tr.snoc (u := frame (enter s none) st' ls') next hj cj
      have final := transExt ext ex'
      refine ⟨_, _, _, loopRun fr cd ec bl a h run cells (.shared (sequence both) len),
        .step val typed tj, ?_, rfl, final, keep ctx final⟩
      simp only [Instr.mapInfo, InstrDesc.mapInfo, Instr.mapInfoOpt, Instr.mapInfoBlock,
        erase, back, ej, annot]
    | some l =>
      obtain ⟨j', st', ls', hj, tj, ej, _, ex', -⟩ := stepIH next env _ (keep ctx ext)
      have final := transExt ext ex'
      refine ⟨_, _, _, loopRun fr cd ec bl a h run cells
        (.separate (l := l) (ls := ls') (sequence tr) hj),
        .step val typed tj, ?_, rfl, final, keep ctx final⟩
      simp only [Instr.mapInfo, InstrDesc.mapInfo, Instr.mapInfoOpt, Instr.mapInfoBlock,
        erase, back, ej, annot]

/-- Synthesis recurs strictly below the parent. Checking a leaf may synthesize
that same leaf. The induction includes the dispatcher's syntax-derived fallback. -/
theorem production (fr : List (String × String × Bool)) (cd : Bool) (i : Instr Loc) :
    Runs i (elabWith (configWith fr cd) i) := by
  refine (elabWith_induction (S := fun _ => True) (μ := nestDepth) (R := Synth) (RC := Against)
    (cfg := configWith fr cd) (i := i) (fun _ _ => by omega) ?_ ?_ trivial).1.2
  · intro j _ ei ec ih chk
    exact ⟨reads _ _ _ _, step fr cd j ei ec (fun k => ih k trivial)
      (fun k hk => chk k trivial hk i32 rfl)⟩
  · intro j _ ei ec ih _ t ht
    subst t
    exact checked fr cd (ih j trivial (Nat.le_refl _)).1 ec

end Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped
