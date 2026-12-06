module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Defs

@[expose] public section

/-! # Proofs: the `.func` step of `lowerField` with a single elaboration

Each equation unfolds production `lowerField`, removes the owner-replay branch by the
hypotheses (`items.isEmpty`), and normalises `pure` bind, list association, the empty
`runRemaps` lookup, `length` and `drop`. The `matches .moduleIf ..` lambdas of `lowerField`
and `funcStep` compile to different matchers, which agree definitionally, so the final
step is `rfl`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.FuncOwner

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.FuncOwner

theorem lowerField_func_owner (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Label)
    (body : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false)
    (hi : body.flatMap Conditions.instrItems = []) :
    lowerField f l (.func n typ sign (label, body) attrs) st C =
      funcStep f n typ sign label body attrs st C
        (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun := by
  rw [lowerField]
  simp only [hown, hg, hi, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, funcStep]
  have hs : (fun k b => (os.ownerRun k b).bind fun r => List.lookup r
      ([] : List (Nat × (String → String)))) = fun _ _ => none := by
    funext k b; cases os.ownerRun k b <;> rfl
  simp only [pure_bind, hs, List.append_assoc, List.length_append, Nat.add_sub_cancel_left,
    List.drop_left, List.length_cons, List.length_nil]
  simp
  rfl

theorem lowerField_func_noOwner (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Label)
    (body : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    lowerField f l (.func n typ sign (label, body) attrs) st C =
      funcStep f n typ sign label body attrs st C
        (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
        (fun _ _ => none) := by
  rw [lowerField]
  simp only [hown, hg, Bool.false_eq_true, ↓reduceIte, funcStep]
  simp only [pure_bind, List.append_assoc, List.length_append, Nat.add_sub_cancel_left,
    List.drop_left, List.length_cons, List.length_nil]
  simp
  rfl

/-- Clearing the provenance, `funcStep` does not depend on `ownerRun`. -/
theorem funcStep_dropProv (f : Located (ModuleField Loc)) (n : Ident) (typ : Option Ident)
    (sign : Option FuncType) (label : Option Label) (body : List (Instr Loc))
    (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (globals : List (String × Bool × ValType)) (r r' : Loc → Bool → Option Nat) :
    (funcStep f n typ sign label body attrs st C globals r).map ({ · with prov := [] }) =
      (funcStep f n typ sign label body attrs st C globals r').map ({ · with prov := [] }) := by
  unfold funcStep
  simp only [bind, Except.bind]
  repeat' split
  all_goals rfl

theorem lowerField_func_owner_dropProv (f : Located (ModuleField Loc)) (l : Loc) (n : Ident)
    (typ : Option Ident) (sign : Option FuncType) (label : Option Label)
    (body : List (Instr Loc)) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false)
    (hi : body.flatMap Conditions.instrItems = [])
    (hglob : rollingGlobals C.scopeImports C.selection C.allDefined =
      st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g))) :
    (lowerField f l (.func n typ sign (label, body) attrs) st C).map ({ · with prov := [] }) =
      (lowerField f l (.func n typ sign (label, body) attrs) st
        { C with opts := { C.opts with owners := none } }).map ({ · with prov := [] }) := by
  rw [lowerField_func_owner f l n typ sign label body attrs st C os hown hg hi,
    lowerField_func_noOwner f l n typ sign label body attrs st
      { C with opts := { C.opts with owners := none } } rfl hg, hglob]
  exact funcStep_dropProv f n typ sign label body attrs st C _ _ _

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.FuncOwner
