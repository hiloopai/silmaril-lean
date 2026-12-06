module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

/-! # Proofs: production `resolveToCore` on every lowered operator-tree module

The production resolver and the Bridge read the function body in five traversals:

* sugar expansion and its shape check;
* `Resolve.instrs` under the function's locals space, with `declareRefs` (`ref.func` targets) and
  `labelNames` scanning the body as well;
* `detachHints`;
* `Bridge.toCoreInstrs`.

For each traversal, an append lemma and an induction over the tree give the result on
`OpTree.tcode t e`. The module-level steps do not depend on the body:

* `module_tree`: the resolver's payload is `treePayload t e`, a base payload computed from a
  concrete module with an empty body, whose body is then replaced by `bcode t e`;
* `bridge_tree`: Bridge maps that payload to `treeMod t (e.code t)`.

Both close by kernel evaluation after the body traversals are rewritten.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The resolved (binary-spelling) body. -/
def bcode (t : Silmaril.Wasm.IntType) : OpTree → List Target.BInstr
  | .param k => [.localGet k.val]
  | .bin o a b => bcode t a ++ bcode t b ++ [.binOp (tnum t o)]

theorem sugar_instrs_append : ∀ a b : List Target.TInstr,
    SugarExpand.instrs (a ++ b) = SugarExpand.instrs a ++ SugarExpand.instrs b
  | [], b => rfl
  | i :: a, b => by
    simp only [List.cons_append, SugarExpand.instrs, sugar_instrs_append a b, List.append_assoc]

theorem sugar_tcode (t : Silmaril.Wasm.IntType) : ∀ e : OpTree, SugarExpand.instrs (e.tcode t) = e.tcode t
  | .param k => rfl
  | .bin o a b => by
    simp only [OpTree.tcode, sugar_instrs_append, sugar_tcode t a, sugar_tcode t b]
    rfl

theorem check_append : ∀ a b : List Target.TInstr,
    SugarExpand.checkInstrs (a ++ b) = (do SugarExpand.checkInstrs a; SugarExpand.checkInstrs b)
  | [], b => by simp [SugarExpand.checkInstrs]
  | i :: a, b => by
    simp only [List.cons_append, SugarExpand.checkInstrs, check_append a b, bind_assoc]

theorem check_tcode (t : Silmaril.Wasm.IntType) : ∀ e : OpTree,
    SugarExpand.checkInstrs (e.tcode t) = .ok ()
  | .param k => rfl
  | .bin o a b => by
    simp only [OpTree.tcode, check_append, check_tcode t a, check_tcode t b]
    rfl

theorem resolve_append (env : Resolve.Env) (ls : Resolve.Labels) : ∀ a b : List Target.TInstr,
    Resolve.instrs env ls (a ++ b) =
      (do let x ← Resolve.instrs env ls a; let y ← Resolve.instrs env ls b; pure (x ++ y))
  | [], b => by simp [Resolve.instrs]
  | i :: a, b => by
    simp only [List.cons_append, Resolve.instrs, resolve_append env ls a b, bind_assoc, pure_bind,
      List.cons_append]


theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem resolve_tcode (t : Silmaril.Wasm.IntType) (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) :
    ∀ (e : OpTree) (st : Resolve.TypeUses),
      (Resolve.instrs env [] (e.tcode t)).run st = .ok (bcode t e, st)
  | .param k, st => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ =>
      simp only [OpTree.tcode, bcode, localName_zero, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
    | 1, _ =>
      simp only [OpTree.tcode, bcode, localName_one, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
  | .bin o a b, st => by
    have hb : Resolve.instrs env [] (OpTree.tcode t b) st = .ok (bcode t b, st) :=
      resolve_tcode t env hl b st
    have hop : Resolve.instrs env [] [Target.Instr.binOp (tnum t o)] st =
        .ok ([.binOp (tnum t o)], st) := rfl
    simp only [OpTree.tcode, resolve_append, StateT.run_bind, resolve_tcode t env hl a st]
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, hb, hop, bcode,
      List.append_assoc]


theorem detach_append : ∀ (a b : List Target.BInstr) (n : Nat),
    Target.detachList (a ++ b) n =
      ((Target.detachList a n).1 ++ (Target.detachList b (Target.detachList a n).2.1).1,
        (Target.detachList b (Target.detachList a n).2.1).2.1,
        (Target.detachList a n).2.2 ++ (Target.detachList b (Target.detachList a n).2.1).2.2)
  | [], b, n => by simp [Target.detachList]
  | i :: a, b, n => by
    simp only [List.cons_append, Target.detachList, detach_append a b, List.append_assoc]

theorem detach_bcode (t : Silmaril.Wasm.IntType) : ∀ (e : OpTree) (n : Nat),
    Target.detachList (bcode t e) n = (bcode t e, n + (bcode t e).length, [])
  | .param k, n => rfl
  | .bin o a b, n => by
    simp only [bcode, detach_append, detach_bcode t a, detach_bcode t b]
    simp [Target.detachList, Target.detachInstr]
    omega

theorem preorder_append {R : Target.Spelling} : ∀ a b : List (Target.Instr R),
    Target.preorderList (a ++ b) = Target.preorderList a ++ Target.preorderList b
  | [], b => rfl
  | i :: a, b => by simp [Target.preorderList, preorder_append a b]

theorem preorder_tcode (t : Silmaril.Wasm.IntType) : ∀ e : OpTree,
    Target.preorderList (e.tcode t) = e.tcode t
  | .param k => rfl
  | .bin o a b => by
    simp only [OpTree.tcode, preorder_append, preorder_tcode t a, preorder_tcode t b]
    rfl

theorem mem_tcode (t : Silmaril.Wasm.IntType) : ∀ (e : OpTree), ∀ i ∈ e.tcode t,
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op)
  | .param k, i, h => by simp [OpTree.tcode] at h; exact Or.inl ⟨_, h⟩
  | .bin o a b, i, h => by
    simp only [OpTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_tcode t a i h
    · exact mem_tcode t b i h
    · exact Or.inr ⟨_, h⟩

theorem filterMap_tcode (t : Silmaril.Wasm.IntType) (e : OpTree) {β : Type}
    (f : Target.TInstr → Option β) (h1 : ∀ x, f (.localGet x) = none)
    (h2 : ∀ op, f (.binOp op) = none) : (e.tcode t).filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_tcode t e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩
  · exact h1 x
  · exact h2 op

theorem labelNames_tcode (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Resolve.labelNames (e.tcode t) = [] := by
  unfold Resolve.labelNames
  rw [preorder_tcode, filterMap_tcode t e _ (fun _ => rfl) (fun _ => rfl)]; rfl

theorem refFuncs_tcode (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Resolve.refFuncs (e.tcode t) = [] := by
  unfold Resolve.refFuncs
  rw [preorder_tcode, filterMap_tcode t e _ (fun _ => rfl) (fun _ => rfl)]

theorem toCore_append : ∀ a b : List Target.BInstr,
    Bridge.toCoreInstrs (a ++ b) =
      (do let x ← Bridge.toCoreInstrs a; let y ← Bridge.toCoreInstrs b; pure (x ++ y))
  | [], b => by
    simp only [List.nil_append, Bridge.toCoreInstrs]
    cases Bridge.toCoreInstrs b <;> rfl
  | i :: a, b => by
    simp only [List.cons_append, Bridge.toCoreInstrs, toCore_append a b]
    cases Bridge.toCoreInstr i <;> cases Bridge.toCoreInstrs a <;> cases Bridge.toCoreInstrs b <;> rfl

theorem toCore_bcode (t : Silmaril.Wasm.IntType) : ∀ e : OpTree,
    Bridge.toCoreInstrs (bcode t e) = .ok (e.code t)
  | .param k => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  | .bin o a b => by
    simp only [bcode, toCore_append, toCore_bcode t a, toCore_bcode t b, OpTree.code]
    cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl


theorem expandChecked_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    SugarExpand.expandChecked (treeLowered t e) = .ok (treeLowered t e) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, treeLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, check_tcode]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, sugar_tcode]

theorem detachHints_bcode (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Target.detachHints (bcode t e) = (bcode t e, []) := by
  simp [Target.detachHints, detach_bcode]

theorem resolve_pure (t : Silmaril.Wasm.IntType) (e : OpTree) (env : Resolve.Env)
    (h : env.locals = #[some "x_0", some "x_1"]) :
    Resolve.instrs env [] (e.tcode t) = pure (bcode t e) := by
  funext st
  exact resolve_tcode t env h e st

theorem stateT_bind_pure {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (x : α)
    (f : α → StateT σ m β) : StateT.bind (pure x) f = f x := by
  funext s; simp [StateT.bind, pure, StateT.pure]

/-- The function's signature, with named parameters `x_0` and `x_1`. -/
def namedSig (t : Silmaril.Wasm.IntType) : Target.TFuncType :=
  { params := #[(some "x_0", tval t), (some "x_1", tval t)], results := #[tval t] }

/-- `treeLowered t e` with an empty body and literal names: everything the body does not affect. -/
def baseLowered (t : Silmaril.Wasm.IntType) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some (namedSig t))
          [] [] ["run"] none ] }

/-- The resolver payload of the empty-body module `baseLowered t`, whose code is replaced below. -/
def basePayload (t : Silmaril.Wasm.IntType) : Target.Module :=
  match Resolve.module_ {} (baseLowered t) with
  | .ok o => o.payload
  | .error _ => {}

/-- The resolver payload of `treeLowered t e`. -/
def treePayload (t : Silmaril.Wasm.IntType) (e : OpTree) : Target.Module :=
  { basePayload t with code := [{ locals := [], body := bcode t e }] }

theorem module_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (Resolve.module_ {} (treeLowered t e)).map (·.payload) = .ok (treePayload t e) := by
  have hprep : Resolve.prepared {} (treeLowered t e) = treeLowered t e := by
    simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, treeLowered]
    simp [refFuncs_tcode, Resolve.fieldImports]
  unfold Resolve.module_
  simp only [expandChecked_tree, hprep, bind, Except.bind]
  simp only [treeLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    localName_zero, localName_one, labelNames_tcode, List.replicate_zero, List.map_cons,
    List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_pure t e]
  simp only [stateT_bind_pure, detachHints_bcode]
  cases t <;> with_unfolding_all rfl


theorem bridge_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ l, Bridge.toCoreModule (treePayload t e) = .ok (treeMod t (e.code t), l) := by
  have hf : (treePayload t e).functions = [0] := by cases t <;> with_unfolding_all rfl
  have hc : (treePayload t e).code = [{ locals := [], body := bcode t e }] := rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, toCore_bcode]
  cases t <;> exact ⟨_, by with_unfolding_all rfl⟩

theorem resolveToCore_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    resolveToCore (treeLowered t e) = .ok (treeMod t (e.code t)) := by
  have hm := module_tree t e
  obtain ⟨l, hb⟩ := bridge_tree t e
  unfold resolveToCore
  cases h : Resolve.module_ {} (treeLowered t e) with
  | error err => rw [h] at hm; cases hm
  | ok o =>
    rw [h] at hm
    have hp : o.payload = treePayload t e := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
