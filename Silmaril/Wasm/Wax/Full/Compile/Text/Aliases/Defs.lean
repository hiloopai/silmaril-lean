module

public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs

@[expose] public section

/-! # Wax full lowering: expanding value-type aliases in a text module

`Ast_utils.expand_type_aliases` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): every `(@type $a)` use becomes the value
type `$a` stands for, and the `(@type $a t)` definitions are dropped. The result uses no
alias, so it can be printed as plain WAT. An alias may name another alias; expansion is
bounded by the number of definitions, so a cycle or an unknown alias is an error.
-/

namespace Silmaril.Wasm.Wax.Full.Aliases

open Target Target.Text

abbrev Defs := List (String × TValType)

def valTypeFuel (ds : Defs) : Nat → TValType → Except String TValType
  | 0, .alias a => throw s!"type alias ${a} is cyclic"
  | n + 1, .alias a =>
    match ds.find? (·.1 == a) with
    | some (_, t) => valTypeFuel ds n t
    | none => throw s!"unknown type alias ${a}"
  | _, t => pure t

def valType (ds : Defs) (t : TValType) : Except String TValType :=
  valTypeFuel ds (ds.length + 1) t

def funcType (ds : Defs) (f : TFuncType) : Except String TFuncType := do
  pure ⟨← f.params.mapM fun (n, t) => do pure (n, ← valType ds t),
        ← f.results.mapM (valType ds)⟩

def storageType (ds : Defs) : StorageType TIdx String → Except String (StorageType TIdx String)
  | .value t => .value <$> valType ds t
  | .packed p => pure (.packed p)

def fieldType (ds : Defs) (f : FieldType TIdx String) : Except String (FieldType TIdx String) := do
  pure ⟨f.mutable, ← storageType ds f.typ⟩

def subType (ds : Defs) (s : SubType TIdx String) : Except String (SubType TIdx String) := do
  let typ ← match s.typ with
    | .func f => .func <$> funcType ds f
    | .struct fs => .struct <$> fs.mapM fun (n, f) => do pure (n, ← fieldType ds f)
    | .array f => .array <$> fieldType ds f
    | .cont i => pure (.cont i)
  pure { s with typ }

def typeUse (ds : Defs) : TTypeUse → Except String TTypeUse
  | (i, s) => do pure (i, ← s.mapM (funcType ds))

def blockType (ds : Defs) : BlockType Spelling.text → Except String (BlockType Spelling.text)
  | .typeUse t => .typeUse <$> typeUse ds t
  | .valType t => .valType <$> valType ds t

mutual

def instr (ds : Defs) : TInstr → Except String TInstr
  | .block l bt b => do pure (.block l (← bt.mapM (blockType ds)) (← instrs ds b))
  | .loop l bt b => do pure (.loop l (← bt.mapM (blockType ds)) (← instrs ds b))
  | .if l bt t e => do pure (.if l (← bt.mapM (blockType ds)) (← instrs ds t) (← instrs ds e))
  | .tryTable l bt cs b => do pure (.tryTable l (← bt.mapM (blockType ds)) cs (← instrs ds b))
  | .try l bt b cs ca => do
    let ca ← match ca with
      | none => pure none
      | some c => some <$> instrs ds c
    pure (.try l (← bt.mapM (blockType ds)) (← instrs ds b) (← catches ds cs) ca)
  | .hinted h i => .hinted h <$> instr ds i
  | .select (some ts) => do pure (.select (some (← ts.mapM (valType ds))))
  | .callIndirect t tu => .callIndirect t <$> typeUse ds tu
  | .returnCallIndirect t tu => .returnCallIndirect t <$> typeUse ds tu
  | i => pure i

def instrs (ds : Defs) : List TInstr → Except String (List TInstr)
  | [] => pure []
  | i :: is => do pure ((← instr ds i) :: (← instrs ds is))

def catches (ds : Defs) : List (TIdx × List TInstr) → Except String (List (TIdx × List TInstr))
  | [] => pure []
  | (t, b) :: cs => do pure ((t, ← instrs ds b) :: (← catches ds cs))

end

def importDesc (ds : Defs) : Text.ImportDesc → Except String Text.ImportDesc
  | .func e tu => .func e <$> typeUse ds tu
  | .global g => do pure (.global ⟨g.mutable, ← valType ds g.typ⟩)
  | .tag tu => .tag <$> typeUse ds tu
  | d => pure d

def field (ds : Defs) : ModuleField → Except String (List ModuleField)
  | .types r => do pure [.types (← r.mapM fun (n, s) => do pure (n, ← subType ds s))]
  | .import_ m n id d ex => do pure [.import_ m n id (← importDesc ds d) ex]
  | .importGroup1 m items => do
    pure [.importGroup1 m (← items.mapM fun (n, id, d) => do pure (n, id, ← importDesc ds d))]
  | .importGroup2 m d items => do pure [.importGroup2 m (← importDesc ds d) items]
  | .func id tu locals body ex p => do
    pure [.func id (← typeUse ds tu) (← locals.mapM fun (n, t) => do pure (n, ← valType ds t))
      (← instrs ds body) ex p]
  | .table id t init ex => do
    let init ← match init with
      | .expr e => .expr <$> instrs ds e
      | .segment es => .segment <$> es.mapM (instrs ds)
      | .default => pure .default
    pure [.table id t init ex]
  | .tag id tu ex => do pure [.tag id (← typeUse ds tu) ex]
  | .global id g init ex => do
    pure [.global id ⟨g.mutable, ← valType ds g.typ⟩ (← instrs ds init) ex]
  | .typeAlias .. => pure []
  | f => pure [f]

/-- The module with every alias use expanded and the alias definitions removed. -/
def expand (m : Text.Module) : Except String Text.Module := do
  let ds := m.fields.filterMap fun | .typeAlias a t => some (a, t) | _ => none
  pure { m with fields := (← m.fields.mapM (field ds)).flatten }

end Silmaril.Wasm.Wax.Full.Aliases
