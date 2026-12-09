module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqB.Defs

@[expose] public section

/-! # Proofs: declared-local code in Wax's declarative validator

See `Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqB.Thms` for the statements. Everything is a
direct structural induction on `SeqB` or on the list of writes. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem seqB_append {C : Ctx} : ∀ {ι ι₁ ι₂ : Init} {l₁ l₂ : List Target.BInstr}
    {a b c : List Opd}, SeqB C ι l₁ a b ι₁ → SeqB C ι₁ l₂ b c ι₂ →
      SeqB C ι (l₁ ++ l₂) a c ι₂
  | _, _, _, _, _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, _, _, _, _, .cons hi hr, h₂ => .cons hi (seqB_append hr h₂)

theorem oMatchesL_vals {C : Ctx} : ∀ a : List Target.BValType, C.OMatchesL (a.map .val) a
  | [] => trivial
  | _ :: a => ⟨Or.inl rfl, oMatchesL_vals a⟩

theorem seqB_instr {C : Ctx} {ι ι' : Init} {i : Target.BInstr} {a b : List Target.BValType}
    (h : InstrT C ι i a b ι') (hs : structured i = false) (pre : List Opd) :
    SeqB C ι [i] (pre ++ a.map .val) (pre ++ b.map .val) ι' :=
  .cons (.lift h (oMatchesL_vals a) hs) .nil

theorem seqB_localGet_init {C : Ctx} {ι : Init} {k : Nat} {v : Target.BValType}
    (h : C.locals[k]? = some v) (hi : ι[k]? = some true) (pre : List Opd) :
    SeqB C ι [.localGet k] pre (pre ++ [.val v]) ι := by
  simpa using seqB_instr (InstrT.localGet (ι := ι) h (Or.inr hi)) rfl pre

theorem pushes_localGet {C : Ctx} {k : Nat} {v : Target.BValType}
    (h : C.locals[k]? = some v) (hd : defaultable v = true) : Pushes C v [.localGet k] :=
  fun ι pre => by simpa using seqB_instr (InstrT.localGet (ι := ι) h (Or.inl hd)) rfl pre

theorem pushes_instr {C : Ctx} {i : Target.BInstr} {v : Target.BValType}
    (h : ∀ ι, InstrT C ι i [] [v] ι) (hs : structured i = false) : Pushes C v [i] :=
  fun ι pre => by simpa using seqB_instr (h ι) hs pre

theorem pushes_op2 {C : Ctx} {a b : List Target.BInstr} {i : Target.BInstr}
    {v : Target.BValType} (ha : Pushes C v a) (hb : Pushes C v b)
    (h : ∀ ι, InstrT C ι i [v, v] [v] ι) (hs : structured i = false) :
    Pushes C v (a ++ b ++ [i]) := fun ι pre => by
  have h3 := seqB_instr (h ι) hs pre
  simp only [List.map_cons, List.map_nil] at h3
  refine seqB_append (seqB_append (ha ι pre) (hb ι (pre ++ [.val v]))) ?_
  simpa using h3

theorem seqB_localSet {C : Ctx} {k : Nat} {v : Target.BValType}
    (h : C.locals[k]? = some v) (ι : Init) (pre : List Opd) :
    SeqB C ι [.localSet k] (pre ++ [.val v]) pre (ι.setIfInBounds k true) := by
  simpa using seqB_instr (InstrT.localSet (ι := ι) h) rfl pre

theorem seqB_writes {C : Ctx} : ∀ {ws : List (Nat × List Target.BInstr)},
    (∀ w ∈ ws, ∃ v, C.locals[w.1]? = some v ∧ Pushes C v w.2) →
    ∀ (ι : Init) (pre : List Opd), SeqB C ι (writesCode ws) pre pre (writesInit ι ws)
  | [], _, ι, pre => by simpa [writesCode, writesInit] using (SeqB.nil : SeqB C ι [] pre pre ι)
  | w :: ws, hw, ι, pre => by
    obtain ⟨v, hl, hp⟩ := hw w (by simp)
    have h1 := seqB_append (hp ι pre) (seqB_localSet hl ι pre)
    have h2 := seqB_writes (ws := ws) (fun x hx => hw x (by simp [hx]))
      (ι.setIfInBounds w.1 true) pre
    have := seqB_append h1 h2
    simpa [writesCode, writesInit, List.flatMap_cons, List.append_assoc] using this

theorem seqB_writes_then {C : Ctx} {ws : List (Nat × List Target.BInstr)}
    {e : List Target.BInstr} {v : Target.BValType}
    (hw : ∀ w ∈ ws, ∃ u, C.locals[w.1]? = some u ∧ Pushes C u w.2) (he : Pushes C v e)
    (ι : Init) (pre : List Opd) :
    SeqB C ι (writesCode ws ++ e) pre (pre ++ [.val v]) (writesInit ι ws) :=
  seqB_append (seqB_writes hw ι pre) (he _ pre)

theorem bodyB_writes_then {C : Ctx} {ws : List (Nat × List Target.BInstr)}
    {e : List Target.BInstr} {v : Target.BValType} (hr : C.returns = [v])
    (hw : ∀ w ∈ ws, ∃ u, C.locals[w.1]? = some u ∧
      Pushes { C with labels := [C.returns] } u w.2)
    (he : Pushes { C with labels := [C.returns] } v e) (n : Nat) :
    BodyB C n (writesCode ws ++ e) := by
  have h := seqB_writes_then hw he (Array.ofFn (n := C.locals.size) (·.1 < n)) []
  refine ⟨_, .intro (by simpa using h) ?_⟩
  show Ctx.OMatchesL _ [.val v] C.returns
  rw [hr]
  exact ⟨Or.inl rfl, trivial⟩

theorem writesInit_size : ∀ (ι : Init) (ws : List (Nat × List Target.BInstr)),
    (writesInit ι ws).size = ι.size
  | ι, [] => rfl
  | ι, w :: ws => by
    simp only [writesInit, List.foldl_cons] at *
    rw [show List.foldl _ _ ws = writesInit (ι.setIfInBounds w.1 true) ws from rfl,
      writesInit_size]
    simp

theorem writesInit_mono {k : Nat} : ∀ (ι : Init) (ws : List (Nat × List Target.BInstr)),
    ι[k]? = some true → (writesInit ι ws)[k]? = some true
  | ι, [], h => h
  | ι, w :: ws, h => by
    show (writesInit (ι.setIfInBounds w.1 true) ws)[k]? = some true
    refine writesInit_mono _ ws ?_
    obtain ⟨hk, -⟩ := Array.getElem?_eq_some_iff.1 h
    rw [Array.getElem?_setIfInBounds]
    split <;> simp_all

theorem writesInit_written {k : Nat} : ∀ (ι : Init) (ws : List (Nat × List Target.BInstr)),
    k ∈ ws.map Prod.fst → k < ι.size → (writesInit ι ws)[k]? = some true
  | ι, [], h, _ => by simp at h
  | ι, w :: ws, h, hk => by
    show (writesInit (ι.setIfInBounds w.1 true) ws)[k]? = some true
    by_cases hw : w.1 = k
    · subst hw
      exact writesInit_mono _ ws (by simp [hk])
    · have h' : k ∈ ws.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left (Ne.symm hw)
      exact writesInit_written _ ws h' (by simpa using hk)

theorem localsAt_replicate {C : Ctx} {v : Target.BValType} {n : Nat}
    (h : C.locals = (List.replicate n v).toArray) : LocalsAt C v n := fun k hk => by
  rw [h, List.getElem?_toArray]
  simp [hk]

theorem localsAt_params_locals {C : Ctx} {v : Target.BValType} {m nl : Nat}
    (h : C.locals = (List.replicate m v ++ List.replicate nl v).toArray) :
    LocalsAt C v (m + nl) :=
  localsAt_replicate (by rw [h, List.replicate_append_replicate])

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LocalSeqBP
