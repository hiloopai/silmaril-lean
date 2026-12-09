module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

/-! # Declaratively typed function bodies of a module

`CodeTyped m cd p` is the declarative condition on the function body `p.1` at code
index `p.2`, in the module context `moduleCtx m cd`:
* the function's declared type index names a function type `ps → rs`;
* its declared locals are valid types;
* its body has the declarative type `BodyT` (`Decl`): from no operands to `rs`, with
  locals `ps ++ locals`, the parameters initialized, and `rs` as the outermost label.

`Complete.Thms` relates it to `checkModule`. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The declarative typing condition of one function body of `m`. -/
def CodeTyped (m : Module) (cd : Bool) (p : Code × Nat) : Prop :=
  ∃ ps rs, (moduleCtx m cd).funcType? m.functions[p.2]! = some (ps, rs) ∧
    p.1.locals.all (moduleCtx m cd).valOk = true ∧
    BodyT { moduleCtx m cd with locals := (ps ++ p.1.locals).toArray, returns := rs }
      ps.length p.1.body

end Silmaril.Wasm.Wax.Full.Validate
