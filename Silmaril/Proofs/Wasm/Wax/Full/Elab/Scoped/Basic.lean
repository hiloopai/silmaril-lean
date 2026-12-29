module

public import Silmaril.Wasm.Wax.Full.Elab.Scoped.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Elab.Scoped

variable {Γ Δ : List String} {s : State} {S T U : Store}

def grow (S : Store) := (S.make (.valtype i32)).2

theorem reflExt (S : Store) : Extends S S := by
  refine ⟨Nat.le_refl _, fun k => ?_⟩
  split
  · rfl
  · exact Array.getElem?_eq_none (by omega)

theorem growExt (S : Store) : Extends S (grow S) := by
  simp only [Extends, grow, Store.make, Array.size_push, Array.getElem?_push]
  refine ⟨by omega, fun k => ?_⟩
  repeat' split
  all_goals first | rfl | omega | exact Array.getElem?_eq_none (by omega)

theorem transExt (a : Extends S T) (b : Extends T U) : Extends S U := by
  refine ⟨Nat.le_trans a.1 b.1, fun k => ?_⟩
  rw [b.2, a.2]
  have := a.1
  have := b.1
  repeat' split
  all_goals first | rfl | omega

theorem rootGet {k : Cell} (h : S.nodes[k]? = some (.root (.valtype i32))) :
    S.get k = .valtype i32 := by
  unfold Store.get Store.find
  cases S.nodes.size with
  | zero => simp [Store.find.go, h]
  | succ n => simp [Store.find.go, h]

theorem newGet (S : Store) : (grow S).get S.nodes.size = .valtype i32 := by
  apply rootGet
  simp [grow, Store.make]

theorem lookup (ctx : Context Γ s) {x : String} (hx : x ∈ Γ) :
    ∃ l : LocalInfo, s.locals.lookup x = some l ∧ s.store.get l.cell = .valtype i32 := by
  rw [← ctx.1] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have h : (s.locals.lookup p.1).isSome := List.lookup_isSome_iff.mpr ⟨p, hp, by simp⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  refine ⟨l, hl, rootGet (ctx.2 (p.1, l) ?_)⟩
  obtain ⟨a, b, he, -⟩ := List.lookup_eq_some_iff.mp hl
  rw [he]
  simp

/-- Only the store and in-scope locals vary during a statement run. -/
def frame (s : State) (st : Store) (ls : List (String × LocalInfo)) : State :=
  { s with store := st, locals := ls, reachable := true, holes := [], blockArgs := #[],
           uninit := [], seqUninit := [] }

def start (s : State) := frame s s.store s.locals

theorem keep (ctx : Context Γ s) (e : Extends s.store T) :
    Context Γ (frame s T s.locals) := by
  refine ⟨ctx.1, fun p hp => ?_⟩
  have h := ctx.2 p hp
  have hi : p.2.cell < s.store.nodes.size := by
    apply Nat.lt_of_not_ge
    intro hn
    rw [Array.getElem?_eq_none hn] at h
    contradiction
  change T.nodes[p.2.cell]? = _
  simp only [e.2, hi, ↓reduceIte, h]

def push (s : State) (x : Ident) :=
  frame s (grow s.store) ((x.desc, ⟨s.store.nodes.size, x.loc⟩) :: s.locals)

theorem pushCtx (ctx : Context Γ s) (x : Ident) : Context (x.desc :: Γ) (push s x) := by
  refine ⟨congrArg (x.desc :: ·) ctx.1, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | h
  · simp [push, frame, grow, Store.make]
  · exact (keep ctx (growExt s.store)).2 p h

abbrev Recur := Instr Loc → ElabM TypedInstr
abbrev Check := IValType → Recur

def Reads (i : Instr Loc) (m : ElabM TypedInstr) : Prop :=
  ∀ {Γ}, Value Γ i → ∀ (env : ModuleEnv) (s : State), Context Γ s →
    ∃ v, m env (start s) = .ok (v, frame s (grow s.store) s.locals) ∧
      Value Γ v ∧ v.mapInfo Annot.loc = i ∧ v.info.cells = #[s.store.nodes.size]

def Runs (i : Instr Loc) (m : ElabM TypedInstr) : Prop :=
  ∀ {Γ Δ}, Stmt Γ i Δ → ∀ (env : ModuleEnv) (s : State), Context Γ s →
    ∃ j st ls, m env (start s) = .ok (j, frame s st ls) ∧
      Stmt Γ j Δ ∧ j.mapInfo Annot.loc = i ∧ j.info.cells = #[] ∧
      Extends s.store st ∧ Context Δ (frame s st ls)

end Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped
