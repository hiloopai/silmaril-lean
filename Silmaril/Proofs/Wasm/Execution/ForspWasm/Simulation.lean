module

public import Silmaril.Wasm.Execution.ForspWasm.Defs
public import Silmaril.Wasm.Execution.Core.Step
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Wasm.SingleThreaded.Exec.StatusComplete

/-! Integer and memory redexes, context lifting, and compilation. -/

public section
namespace Silmaril.Wasm.Execution.ForspWasm.Proofs

open Silmaril.Calculi

variable {H : Type} {w : World H} {P : Numerics.Profile} {host : Core.HostSemantics H}

theorem binary_step (t : IntType) (op : IntBinOp) (x y : BitVec t.width) :
    Core.NumericStep P [.plain (.intConst t x), .plain (.intConst t y), .plain (.intBinOp t op)]
      (redexResult t (binary t op x y)) := by
  unfold binary
  cases h : Numerics.intBinOp t op x y with
  | ok z => exact .intBinOp h
  | error e => exact .intBinOpTrap h

theorem load_step {mem : MemIdx} {ma : Nat} {mi : Core.MemInst}
    (hm : w.store.mem? w.frame mem = some (ma, mi))
    (t : IntType) (arg : MemArg) (i : BitVec mi.type.address.intType.width) :
    Core.MemoryStep P
      ⟨w.store, w.frame, [Core.aconst mi.type.address i, .plain (.intLoad t none mem arg)]⟩
      ⟨w.store, w.frame, redexResult t (load t mi.bytes i.toNat arg)⟩ := by
  unfold load
  cases h : Memory.load mi.bytes (Core.effAddr i.toNat arg) (t.width / 8) with
  | some c => exact .loadIntVal hm h
  | none =>
    apply Core.MemoryStep.loadIntOob hm
    simpa [Memory.load, Memory.readBytes] using h

theorem handler_bin (env : Env) (tail : List Obj) (t : IntType) (op : IntBinOp)
    (x y : BitVec t.width) :
    let st : State H := ⟨env, .data ⟨t, y⟩ :: .data ⟨t, x⟩ :: tail, w⟩
    handler (.bin t op) st = reply st tail t (binary t op x y) := by
  simp [handler, Word.at?]

theorem handler_load {mem : MemIdx} {ma : Nat} {mi : Core.MemInst}
    (hm : w.store.mem? w.frame mem = some (ma, mi))
    (env : Env) (tail : List Obj) (t : IntType) (arg : MemArg)
    (i : BitVec mi.type.address.intType.width) :
    let st : State H := ⟨env, .data ⟨mi.type.address.intType, i⟩ :: tail, w⟩
    handler (.load t mem arg) st = reply st tail t (load t mi.bytes i.toNat arg) := by
  simp [handler, hm]

private theorem values_cons (x : Word) (xs : List Word) :
    values (x :: xs) = values xs ++ [x.val] := by simp [values]

private theorem values_append (xs ys : List Word) :
    values (xs ++ ys) = values ys ++ values xs := by simp [values]

/-- Core can bubble a trap out of any nonempty operand/instruction context. -/
private theorem collapse (vs : List Core.Val) (rest : List Core.Admin) :
    Core.Steps P host ⟨w.store, w.frame, Core.vals vs ++ [.trap] ++ rest⟩
      ⟨w.store, w.frame, [.trap]⟩ := by
  by_cases h : vs ≠ [] ∨ rest ≠ []
  · exact (Core.Step.trapInstrs h).steps
  · simp only [ne_eq, not_or, not_not] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl

private def Covers (env : Env) (code : List Obj) : Prop :=
  ∀ p, .sym (some p) ∈ code → Forsp.lookup (some p) env = some (.prim p)

private theorem covers_install (code : List Obj) (base : Env) : Covers (install code base) code := by
  intro p h
  induction code with
  | nil => simp at h
  | cons o os ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · simp [install, Forsp.lookup]
    · cases o with
      | sym name =>
        cases name with
        | none => exact ih hmem
        | some q =>
          by_cases e : p = q
          · simp [install, Forsp.lookup, e]
          · simpa [install, Forsp.lookup, e] using ih hmem
      | _ => exact ih hmem

private def Sim (w : World H) (env : Env) (xs : List Word)
    (is : Expr) (os : List Obj) (ts : List IntType) : Prop :=
  ∃ (r : Outcome) (n : Nat), n ≤ 2 * is.length + 1 ∧
    (∀ zs, r = .ok zs → zs.map Word.type = ts) ∧
    (∀ P host, Core.Steps P host (source w xs is) (sourceResult w r)) ∧
    Forsp.Runs rules (Forsp.graph handler) n (target w env xs os) (targetResult w env r)

/-- Lift a primitive across the untouched operands and the entire continuation.
On success the context is preserved, on failure both machines discard it. -/
private theorem sim_prim {env : Env} {xs args : List Word} {i : Instr} {is : Expr}
    {p : Prim} {os : List Obj} {t : IntType} {ts : List IntType} (r : WordResult t)
    (hs : ∀ P host, Core.Step P host (source w args [i])
      ⟨w.store, w.frame, redexResult t r⟩)
    (ht : let st : State H := ⟨env, stack (args ++ xs), w⟩
      handler p st = reply st (stack xs) t r)
    (hl : Forsp.lookup (some p) env = some (.prim p))
    (hk : ∀ z, Sim w env (⟨t, z⟩ :: xs) is os ts) :
    Sim w env (args ++ xs) (i :: is) (.sym (some p) :: os) ts := by
  have hctx (P : Numerics.Profile) (host : Core.HostSemantics H) :
      Core.Steps P host (source w (args ++ xs) (i :: is))
        ⟨w.store, w.frame, Core.vals (values xs) ++ redexResult t r ++ Core.expression is⟩ := by
    simpa [source, values_append, Core.expression, List.append_assoc] using
      (Core.Steps.ctxtInstrs (vs := values xs) (rest := Core.expression is) (hs P host).steps)
  have resolve : Forsp.Step rules (Forsp.graph handler)
      (target w env (args ++ xs) (.sym (some p) :: os))
      (.more ⟨.force (.prim p) (.list os), ⟨env, stack (args ++ xs), w⟩, []⟩) :=
    .resolve (by simp [rules]) hl
  cases r with
  | ok z =>
    obtain ⟨r, n, hn, hz, hw, hf⟩ := hk z
    refine ⟨r, n + 2, by simp only [List.length_cons]; omega, hz, ?_, ?_⟩
    · intro P host
      apply Relation.ReflTransGen.trans _ (hw P host)
      simpa [source, values_cons, redexResult, Core.vals, Word.val, Core.Val.toAdmin] using
        hctx P host
    · exact .step resolve (.step (.next ht) hf)
  | error e =>
    refine ⟨.error e, 2, by simp only [List.length_cons]; omega, by simp, ?_, ?_⟩
    · intro P host
      exact (hctx P host).trans (collapse (values xs) (Core.expression is))
    · exact .step resolve (.error (.fail ht))

private theorem sim_emit {env : Env} {xs : List Word} {i : Instr} {is : Expr}
    {o : Obj} {os : List Obj} {us ts : List IntType}
    (he : emit? w.address? i (xs.map Word.type) = some (o, us))
    (hc : Covers env (o :: os))
    (hk : ∀ ys : List Word, ys.map Word.type = us → Sim w env ys is os ts) :
    Sim w env xs (i :: is) (o :: os) ts := by
  unfold emit? at he
  split at he
  · rename_i t x
    cases he
    obtain ⟨r, n, hn, hz, hw, hf⟩ := hk (⟨t, x⟩ :: xs) rfl
    refine ⟨r, n + 1, by simp only [List.length_cons]; omega, hz, ?_, ?_⟩
    · intro P host
      simpa [source, values_cons, Core.expression, Core.vals, Word.val, Core.Val.toAdmin,
        List.append_assoc] using hw P host
    · exact .step (.literal rfl) hf
  · rename_i t op u v vs hx
    simp at he
    obtain ⟨⟨hu, hv⟩, rfl, rfl⟩ := he
    subst u v
    rcases xs with _ | ⟨⟨u, y⟩, _ | ⟨⟨v, x⟩, xs⟩⟩ <;> simp at hx
    obtain ⟨hu, hv, rfl⟩ := hx
    subst u v
    apply sim_prim (args := [⟨t, y⟩, ⟨t, x⟩]) (xs := xs) (binary t op x y)
    · exact fun _ _ => .numeric (binary_step t op x y)
    · exact handler_bin env (stack xs) t op x y
    · exact hc _ (.head _)
    · exact fun z => hk _ rfl
  · rename_i t mem arg u vs hx
    simp at he
    obtain ⟨⟨a, hm, ha⟩, rfl, rfl⟩ := he
    simp [World.address?] at hm
    obtain ⟨ma, mi, hm, rfl⟩ := hm
    subst u
    rcases xs with _ | ⟨⟨u, addr⟩, xs⟩ <;> simp at hx
    obtain ⟨hu, rfl⟩ := hx
    subst u
    apply sim_prim (args := [⟨mi.type.address.intType, addr⟩]) (xs := xs)
      (load t mi.bytes addr.toNat arg)
    · exact fun _ _ => .memory (load_step hm t arg addr)
    · exact handler_load hm env (stack xs) t arg addr
    · exact hc _ (.head _)
    · exact fun z => hk _ rfl
  · cases he

private theorem sim_compile (is : Expr) {env : Env} {xs : List Word}
    {os : List Obj} {ts : List IntType}
    (h : compile? w.address? is (xs.map Word.type) = some (os, ts))
    (hc : Covers env os) : Sim w env xs is os ts := by
  induction is generalizing xs os with
  | nil =>
    cases h
    refine ⟨.ok xs, 1, by simp, by simp, ?_, .done .done⟩
    intro P host
    simp [source, sourceResult, Core.expression]
    exact .refl
  | cons i is ih =>
    simp [compile?, Option.bind_eq_some_iff] at h
    obtain ⟨o, us, he, rest, hr, rfl⟩ := h
    apply sim_emit he hc
    intro ys hy
    rw [← hy] at hr
    exact ih hr (fun p hp => hc p (.tail _ hp))

theorem compile_correct (base : Env) {is : Expr} {xs : List Word}
    {os : List Obj} {ts : List IntType}
    (h : compile? w.address? is (xs.map Word.type) = some (os, ts)) :
    let env := install os base
    ∃ (r : Outcome) (n : Nat), n ≤ 2 * is.length + 1 ∧
      (∀ zs, r = .ok zs → zs.map Word.type = ts) ∧
      (∀ P host, Core.Steps P host (source w xs is) (sourceResult w r)) ∧
      Forsp.Runs rules (Forsp.graph handler) n (target w env xs os) (targetResult w env r) ∧
      ∀ fuel ≥ n, Forsp.run rules handler fuel (target w env xs os) = targetResult w env r := by
  obtain ⟨r, n, hn, hz, hs, hf⟩ := sim_compile is h (covers_install os base)
  refine ⟨r, n, hn, hz, hs, hf, fun fuel hle => ?_⟩
  exact (Forsp.run_terminal_iff (by cases r <;> trivial)).mp ⟨n, hle, hf⟩

theorem compile_pure (address? : MemIdx → Option AddrType) {is : Expr} {ts us : List IntType}
    {os : List Obj} (h : compile? (fun _ => none) is ts = some (os, us)) :
    compile? address? is ts = some (os, us) := by
  induction is generalizing ts os with
  | nil => exact h
  | cons i is ih =>
    simp [compile?, Option.bind_eq_some_iff] at h
    obtain ⟨o, vs, he, rest, hr, rfl⟩ := h
    have he' : emit? address? i ts = some (o, vs) := by
      unfold emit? at he
      split at he
      · exact he
      · exact he
      · cases he
      · cases he
    simp [compile?, he', ih hr]

theorem compile_roundtrip {address? : MemIdx → Option AddrType} {is : Expr}
    {ts us : List IntType} {os : List Obj} (h : compile? address? is ts = some (os, us)) :
    os.mapM instruction? = some is := by
  induction is generalizing ts os with
  | nil => cases h; rfl
  | cons i is ih =>
    simp [compile?, Option.bind_eq_some_iff] at h
    obtain ⟨o, vs, he, rest, hr, rfl⟩ := h
    have ho : instruction? o = some i := by
      unfold emit? at he
      split at he
      · cases he; rfl
      · simp at he; rw [← he.2.1]; rfl
      · simp at he; rw [← he.2.1]; rfl
      · cases he
    simp [List.mapM_cons, ho, ih hr]

private theorem result_eq {env : Env} {r s : Outcome}
    (h : targetResult w env r = targetResult w env s) :
    sourceResult w r = sourceResult w s := by
  cases r <;> cases s <;> simp [targetResult] at h
  · rfl
  · have hinj : Function.Injective stack := List.map_injective_iff.mpr (fun _ _ => Forsp.Obj.data.inj)
    rw [hinj h]

theorem normal_form_iff (base : Env) {is : Expr} {xs : List Word}
    {os : List Obj} {ts : List IntType}
    (h : compile? w.address? is (xs.map Word.type) = some (os, ts))
    (oracle : Numerics.GrowKind → Nat → Nat → Nat → Bool) (c : Core.Config H) :
    let P := Numerics.Profile.deterministic oracle
    let host : Core.HostSemantics H := fun _ _ _ _ => False
    (Core.Steps P host (source w xs is) c ∧ ∀ d, ¬ Core.Step P host c d) ↔
      ∃ r, execute? w xs is base = some (targetResult w (install os base) r) ∧
        c = sourceResult w r := by
  dsimp only
  obtain ⟨r, n, hn, _, hw, _, hf⟩ := compile_correct base h
  have he : execute? w xs is base = some (targetResult w (install os base) r) := by
    simp [execute?, h, hf _ hn]
  have hs := hw (.deterministic oracle) SingleThreaded.Det.noHost
  have hnf : ∀ d, ¬ Core.Step (.deterministic oracle) SingleThreaded.Det.noHost
      (sourceResult w r) d := by
    cases r with
    | ok _ => exact fun _ => SingleThreaded.Det.not_step_vals
    | error _ => exact fun _ => SingleThreaded.Det.not_step_trap
  constructor
  · rintro ⟨hc, hnc⟩
    exact ⟨r, he, SingleThreaded.nf_unique_of_join SingleThreaded.Det.DStep.join' hc hs hnc hnf⟩
  · rintro ⟨r', he', rfl⟩
    rw [result_eq (Option.some.inj (he'.symm.trans he))]
    exact ⟨hs, hnf⟩

end Silmaril.Wasm.Execution.ForspWasm.Proofs
