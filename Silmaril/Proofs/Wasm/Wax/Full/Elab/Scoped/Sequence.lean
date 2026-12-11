module

public import Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped.Basic

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Elab.Scoped

/-- The sequencer visits a stepped unlabelled loop's body and step in one pass.
Keep the intermediate contexts until we know where the pass ends. -/
inductive Trace (ei : Recur) (env : ModuleEnv) :
    List (Instr Loc) → State → List TypedInstr → State → Prop where
  | nil {s} : Trace ei env [] s [] s
  | cons {Γ Δ i j is js s t u} (src : Stmt Γ i Δ)
      (run : ei i env (start s) = .ok (j, start t)) (empty : j.info.cells = #[])
      (tail : Trace ei env is t js u) : Trace ei env (i :: is) s (j :: js) u

variable {Γ Δ : List String} {ei : Recur} {env : ModuleEnv} {s t : State}
  {is : List (Instr Loc)} {ts : List TypedInstr}

theorem Trace.snoc (tr : Trace ei env is s ts t)
    {i : Instr Loc} {j : TypedInstr} {u : State} (src : Stmt Γ i Δ)
    (run : ei i env (start t) = .ok (j, start u)) (empty : j.info.cells = #[]) :
    Trace ei env (is ++ [i]) s (ts ++ [j]) u := by
  induction tr with
  | nil => exact .cons src run empty .nil
  | cons h a b _ ih => exact .cons h a b (ih run)

theorem traceOf (src : Body Γ is Δ) (ih : ∀ i ∈ is, Runs i (ei i))
    (env : ModuleEnv) (s : State) (ctx : Context Γ s) :
    ∃ ts st ls, Trace ei env is (start s) ts (frame s st ls) ∧ Body Γ ts Δ ∧
      Instr.mapInfoList Annot.loc ts = is ∧ ts.length = is.length ∧
      Extends s.store st ∧ Context Δ (frame s st ls) := by
  induction is generalizing Γ s with
  | nil =>
    cases src
    exact ⟨[], s.store, s.locals, .nil, .nil, rfl, rfl, reflExt _, ctx⟩
  | cons i is tail =>
    cases src with
    | cons head rest =>
      obtain ⟨j, st, ls, hj, tj, ej, cj, ex, ctx'⟩ := ih i (by simp) head env s ctx
      obtain ⟨js, st', ls', tr, tj', ej', len, ex', ctx''⟩ :=
        tail rest (fun k hk => ih k (List.mem_cons_of_mem _ hk)) _ ctx'
      refine ⟨j :: js, st', ls', .cons (t := frame s st ls) head hj cj tr, .cons tj tj', ?_, by simp [len],
        transExt ex ex', ctx''⟩
      rw [Instr.mapInfoList, ej, ej']

private theorem simple {i : Instr Loc} (h : Stmt Γ i Δ) :
    countHoles i = 0 ∧ statementArgs 0 i.desc = 0 ∧
    stackPolymorphic i.desc = false ∧ inlineStatement i.desc = false := by
  cases h <;> refine ⟨?_, rfl, rfl, rfl⟩
  all_goals
    try cases ‹Value _ _›
  all_goals simp [countHoles, holeEvents_eq, Instr.desc, Instr.info, holeEvents.children, holeEvents.prefix]

private abbrev Acc := Array TypedInstr × Array Cell × Bool

private theorem iterate {f : Instr Loc × Nat → Acc → ElabM (ForInStep Acc)}
    (tr : Trace ei env is s ts t)
    (step : ∀ {Γ Δ i j s t}, Stmt Γ i Δ → ei i env (start s) = .ok (j, start t) →
      j.info.cells = #[] → ∀ k (out : Array TypedInstr),
        f (i, k) (out, #[], false) env (start s) = .ok (.yield (out.push j, #[], false), start t))
    (m : Nat) (out : Array TypedInstr) :
    forIn (is.zipIdx m) (out, #[], false) f env (start s) =
      .ok ((out ++ ts.toArray, #[], false), start t) := by
  induction tr generalizing m out with
  | nil => simp; rfl
  | cons src run empty _ ih =>
    simp only [List.zipIdx_cons, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [step src run empty]
    simp only
    rw [ih]
    simp

theorem sequence {st : Store} {ls : List (String × LocalInfo)}
    (tr : Trace ei env is (start s) ts (frame s st ls)) :
    seqWith ei is none {} env (start s) =
      .ok ((ts, #[], true), frame s st s.locals) := by
  unfold seqWith
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  erw [iterate tr ?_ 0 #[]]
  · simp [start, frame]
  · intro Γ Δ i j s t src run empty k out
    obtain ⟨holes, args, poly, inline⟩ := simple src
    simp only [start, frame] at run
    simp [holes, args, inline, stackAfter, poly, empty, start, frame,
      bind, ReaderT.bind, StateT.bind, Except.bind, StateT.get,
      StateT.modifyGet, pure, ReaderT.pure,
      StateT.pure, Except.pure, run]

end Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped
