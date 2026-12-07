module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeResolve
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesResolve

@[expose] public section

/-! # Proofs: production `Resolve.spaces` and the body traversals on `ktreesLowered fs`

* `spaces_ktrees`: `forIn_funcs` folds the function fields, and `names_zipIdx` identifies the
  names with `fnSpace`.
* The body traversals extend `OpTreeResolve`'s and `CTreeResolve`'s append lemmas and
  constant lemmas, used read-only, with a call case. The call case is `KTreesResolve.instr_tcall`
  and `toCoreInstr_call`.
* `expandChecked_ktrees`: the sugar check and expansion, field by field.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve

variable {t : Silmaril.Wasm.IntType}

/-! ## The function space -/

theorem forIn_funcs
    {f : Target.Text.ModuleField → Resolve.Env → Except String (ForInStep Resolve.Env)}
    (hf : ∀ i (q : String × KFn) env, f (kfnLowered i q.2 q.1) env =
      .ok (.yield { env with funcs := env.funcs.push (some (Convert.funcName i)) })) :
    ∀ (L : List ((String × KFn) × Nat)) (env : Resolve.Env),
      forIn (L.map fun (p, i) => kfnLowered i p.2 p.1) env f =
        .ok { env with
          funcs := env.funcs ++ (L.map fun (_, i) => some (Convert.funcName i)).toArray }
  | [], env => by simp; rfl
  | (q, i) :: L, env => by
    simp only [List.map_cons, List.forIn_cons, hf]
    simp only [bind, Except.bind]
    rw [forIn_funcs hf L]
    simp [Array.push]

theorem zipIdx_snd {α : Type} :
    ∀ (l : List α) (k : Nat), (l.zipIdx k).map (·.2) = List.range' k l.length
  | [], _ => rfl
  | a :: l, k => by simp [List.zipIdx_cons, zipIdx_snd l (k + 1), List.range'_succ]

theorem names_zipIdx (fs : List (String × KFn)) :
    (fs.zipIdx.map fun x => some (Convert.funcName x.2)) =
      (List.range fs.length).map fun i => some (Convert.funcName i) := by
  rw [show (fun x : (String × KFn) × Nat => some (Convert.funcName x.2)) =
    (fun i => some (Convert.funcName i)) ∘ (·.2) from rfl, ← List.map_map, zipIdx_snd,
    List.range_eq_range']

/-- **The index spaces**: production `Resolve.spaces` on `ktreesLowered fs` is `kenv fs.length`. -/
theorem spaces_ktrees (fs : List (String × KFn)) :
    Resolve.spaces (ktreesLowered fs).fields = .ok (kenv fs.length) := by
  unfold Resolve.spaces
  simp only [ktreesLowered, List.forIn_cons, ktypeField, Resolve.fieldImports, List.forIn_nil,
    pure_bind]
  rw [forIn_funcs (fun i q env => rfl)]
  simp only [bind, Except.bind, pure, Except.pure]
  congr 1
  simp only [kenv, fnSpace, tyNum]
  simp [names_zipIdx]

/-! ## The body traversals -/

/-- The resolved (binary-spelling) body. -/
def kbcode : KTree t → List Target.BInstr
  | .param k => [.localGet k.val]
  | .lit b => [.const (bconst t b)]
  | .bin o a b => kbcode a ++ kbcode b ++ [.binOp (tnum t o)]
  | .call j a b => kbcode a ++ kbcode b ++ [.call j]

theorem callsBelow_of_callsOk {ws : List Silmaril.Wasm.IntType} :
    ∀ c : KTree t, c.callsOk ws = true → c.callsBelow ws.length = true
  | .param _, _ => rfl
  | .lit _, _ => rfl
  | .bin _ a b, h => by
    simp only [KTree.callsOk, Bool.and_eq_true] at h
    simp [KTree.callsBelow, callsBelow_of_callsOk a h.1, callsBelow_of_callsOk b h.2]
  | .call j a b, h => by
    obtain ⟨-, hj, ha, hb⟩ := KTreesResolve.callsOk_call h
    simp [KTree.callsBelow, hj, callsBelow_of_callsOk a ha, callsBelow_of_callsOk b hb]

theorem sugar_ktcode : ∀ c : KTree t, SugarExpand.instrs c.tcode = c.tcode
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [KTree.tcode, sugar_instrs_append, sugar_ktcode a, sugar_ktcode b]
    rfl
  | .call j a b => by
    simp only [KTree.tcode, sugar_instrs_append, sugar_ktcode a, sugar_ktcode b]
    rfl

theorem check_ktcode : ∀ c : KTree t, SugarExpand.checkInstrs c.tcode = .ok ()
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [KTree.tcode, check_append, check_ktcode a, check_ktcode b]
    rfl
  | .call j a b => by
    simp only [KTree.tcode, check_append, check_ktcode a, check_ktcode b]
    rfl

theorem preorder_ktcode : ∀ c : KTree t, Target.preorderList c.tcode = c.tcode
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [KTree.tcode, preorder_append, preorder_ktcode a, preorder_ktcode b]
    rfl
  | .call j a b => by
    simp only [KTree.tcode, preorder_append, preorder_ktcode a, preorder_ktcode b]
    rfl

theorem mem_ktcode : ∀ (c : KTree t), ∀ i ∈ c.tcode,
    (∃ x, i = .localGet x) ∨ (∃ k, i = .const k) ∨ (∃ op, i = .binOp op) ∨ (∃ j, i = tcall j)
  | .param k, i, h => by simp [KTree.tcode] at h; exact Or.inl ⟨_, h⟩
  | .lit b, i, h => by simp [KTree.tcode] at h; exact Or.inr (Or.inl ⟨_, h⟩)
  | .bin o a b, i, h => by
    simp only [KTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_ktcode a i h
    · exact mem_ktcode b i h
    · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
  | .call j a b, i, h => by
    simp only [KTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_ktcode a i h
    · exact mem_ktcode b i h
    · exact Or.inr (Or.inr (Or.inr ⟨_, h⟩))

theorem filterMap_ktcode (c : KTree t) {β : Type} (f : Target.TInstr → Option β)
    (h1 : ∀ x, f (.localGet x) = none) (h2 : ∀ k, f (.const k) = none)
    (h3 : ∀ op, f (.binOp op) = none) (h4 : ∀ j, f (tcall j) = none) :
    c.tcode.filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_ktcode c i hi with ⟨x, rfl⟩ | ⟨k, rfl⟩ | ⟨op, rfl⟩ | ⟨j, rfl⟩
  · exact h1 x
  · exact h2 k
  · exact h3 op
  · exact h4 j

theorem labelNames_ktcode (c : KTree t) : Resolve.labelNames c.tcode = [] := by
  unfold Resolve.labelNames
  rw [preorder_ktcode,
    filterMap_ktcode c _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  rfl

theorem refFuncs_ktcode (c : KTree t) : Resolve.refFuncs c.tcode = [] := by
  unfold Resolve.refFuncs
  rw [preorder_ktcode,
    filterMap_ktcode c _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

theorem resolve_ktcode (env : Resolve.Env) (hl : env.locals = #[some "x_0", some "x_1"]) {n : Nat}
    (hf : env.funcs = fnSpace n) :
    ∀ (c : KTree t), c.callsBelow n = true → ∀ st : Resolve.TypeUses,
      (Resolve.instrs env [] c.tcode).run st = .ok (kbcode c, st)
  | .param k, _, st => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ =>
      simp only [KTree.tcode, kbcode, localName_zero, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
    | 1, _ =>
      simp only [KTree.tcode, kbcode, localName_one, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
  | .lit b, _, st => by
    simp only [KTree.tcode, kbcode, Resolve.instrs, Resolve.instr, Resolve.plain, const_tconst]
    rfl
  | .bin o a b, hc, st => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    have hb : Resolve.instrs env [] b.tcode st = .ok (kbcode b, st) :=
      resolve_ktcode env hl hf b hc.2 st
    have hop : Resolve.instrs env [] [Target.Instr.binOp (tnum t o)] st =
        .ok ([.binOp (tnum t o)], st) := rfl
    simp only [KTree.tcode, resolve_append, StateT.run_bind, resolve_ktcode env hl hf a hc.1 st]
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, hb, hop, kbcode,
      List.append_assoc]
  | .call j a b, hc, st => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hb : Resolve.instrs env [] b.tcode st = .ok (kbcode b, st) :=
      resolve_ktcode env hl hf b hc.2 st
    have hcall : Resolve.instrs env [] [tcall j] st = .ok ([.call j], st) := by
      have := KTreesResolve.instr_tcall [] st hf hc.1.1
      simp only [Resolve.instrs]
      simp only [StateT.run] at this
      simp only [bind, StateT.bind, this, pure, StateT.pure]
      rfl
    simp only [KTree.tcode, resolve_append, StateT.run_bind,
      resolve_ktcode env hl hf a hc.1.2 st]
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, hb, hcall, kbcode,
      List.append_assoc]

theorem detach_kbcode : ∀ (c : KTree t) (n : Nat),
    Target.detachList (kbcode c) n = (kbcode c, n + (kbcode c).length, [])
  | .param k, n => rfl
  | .lit b, n => rfl
  | .bin o a b, n => by
    simp only [kbcode, detach_append, detach_kbcode a, detach_kbcode b]
    simp [Target.detachList, Target.detachInstr]
    omega
  | .call j a b, n => by
    simp only [kbcode, detach_append, detach_kbcode a, detach_kbcode b]
    simp [Target.detachList, Target.detachInstr]
    omega

theorem detachHints_kbcode (c : KTree t) : Target.detachHints (kbcode c) = (kbcode c, []) := by
  simp [Target.detachHints, detach_kbcode]

theorem toCore_kbcode {n : Nat} (hn : n ≤ 2 ^ 32) :
    ∀ c : KTree t, c.callsBelow n = true → Bridge.toCoreInstrs (kbcode c) = .ok c.code
  | .param k, _ => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  | .lit b, _ => by
    cases t
    · exact toCore_const_i32 b
    · exact toCore_const_i64 b
  | .bin o a b, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    simp only [kbcode, toCore_append, toCore_kbcode hn a hc.1, toCore_kbcode hn b hc.2,
      KTree.code]
    cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl
  | .call j a b, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hcall : Bridge.toCoreInstrs [.call j] = .ok [.call ⟨Convert.idx j⟩] := by
      simp only [Bridge.toCoreInstrs, KTreesResolve.toCoreInstr_call (by omega : j < 2 ^ 32)]
      rfl
    simp only [kbcode, toCore_append, toCore_kbcode hn a hc.1.2, toCore_kbcode hn b hc.2, hcall,
      KTree.code]
    rfl

/-! ## Sugar expansion of the module -/

theorem checkFields_kfns : ∀ L : List ((String × KFn) × Nat),
    SugarExpand.check.checkFields (L.map fun (p, i) => kfnLowered i p.2 p.1) = .ok ()
  | [] => rfl
  | ((name, ⟨t, c⟩), i) :: L => by
    have h := checkFields_kfns L
    have h1 : SugarExpand.check.checkField (kfnLowered i ⟨t, c⟩ name) = .ok () := by
      simp only [SugarExpand.check.checkField, kfnLowered, check_ktcode]
    simp only [List.map_cons, SugarExpand.check.checkFields]
    rw [show kfnLowered i (name, (⟨t, c⟩ : KFn)).2 (name, (⟨t, c⟩ : KFn)).1 =
      kfnLowered i ⟨t, c⟩ name from rfl, h1, h]
    rfl

theorem field_kfn (i : Nat) (q : String × KFn) :
    SugarExpand.field (kfnLowered i q.2 q.1) = kfnLowered i q.2 q.1 := by
  obtain ⟨name, ⟨t, c⟩⟩ := q
  simp only [kfnLowered, SugarExpand.field, sugar_ktcode]

/-- **Sugar expansion** leaves `ktreesLowered fs` unchanged, and its shape check passes. -/
theorem expandChecked_ktrees (fs : List (String × KFn)) :
    SugarExpand.expandChecked (ktreesLowered fs) = .ok (ktreesLowered fs) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, ktreesLowered,
    SugarExpand.check.checkFields, ktypeField, SugarExpand.check.checkField, checkFields_kfns]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_map]
  have hm : List.map (SugarExpand.field ∘ fun x : (String × KFn) × Nat =>
      kfnLowered x.2 x.1.2 x.1.1) fs.zipIdx = List.map (fun x => kfnLowered x.2 x.1.2 x.1.1)
      fs.zipIdx :=
    List.map_congr_left fun x _ => field_kfn x.2 x.1
  rw [hm]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces
