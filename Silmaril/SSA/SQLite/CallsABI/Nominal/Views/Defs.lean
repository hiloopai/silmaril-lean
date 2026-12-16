module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Thms

/-! # Typed and void-pointer views of a function body

Only data-pointer pointees are erased. Function pointers keep their
prototypes. The authoritative layout and source table remain available.
-/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

def Ty.voidPtr : Ty → Ty
  | .ptr _ => .ptr "void"
  | t => t

def Sig.voidPtr (s : Sig) : Sig := ⟨s.params.map Ty.voidPtr, s.result.map Ty.voidPtr⟩

def Decl.voidPtr (d : Decl) : Decl := { d with sig := d.sig.voidPtr }

/-- Several nominal pointer sorts become one allowed sort. Parameters
and call operands themselves are never deduplicated. -/
def TypeEnv.voidPtr : TypeEnv → TypeEnv
  | [] => []
  | t :: ts =>
    let rest := TypeEnv.voidPtr ts
    if t.voidPtr ∈ rest then rest else t.voidPtr :: rest

def Body.voidPtr (b : Body) : Body :=
  ⟨TypeEnv.voidPtr b.types, b.self.voidPtr, b.calls.map Decl.voidPtr⟩

inductive View where
  | typed | voidPtr
  deriving DecidableEq, Repr

def View.body : View → Body → Body
  | .typed, b => b
  | .voidPtr, b => b.voidPtr

def View.ty : View → Ty → Ty
  | .typed, t => t
  | .voidPtr, t => t.voidPtr

/-- Each record used by value needs a layout. A pointer to a forward
declaration needs only its sort. LLVM i1 is a local predicate. -/
inductive LocalTy where
  | i1
  | atom (t : Ty)
  | record (tag : String)
  deriving DecidableEq, Repr

def LocalTy.voidPtr : LocalTy → LocalTy
  | .atom t => .atom t.voidPtr
  | t => t

structure Dialect where
  body : Body
  layouts : LayoutEnv
  allowI1 : Bool := false
  deriving DecidableEq, Repr

def Dialect.WF (d : Dialect) : Prop :=
  d.body.WF ∧ layoutsOK d.body.types d.layouts = true
  deriving Decidable

def Dialect.allows (d : Dialect) (v : View) : LocalTy → Bool
  | .i1 => d.allowI1
  | .atom t => decide (t ∈ (v.body d.body).types)
  | .record tag => d.layouts.any fun r => r.name == tag

abbrev Dialect.Sort (d : Dialect) (v : View) := { t : LocalTy // d.allows v t }

/-- View of a field's sort. Its offset and extent come from the original
checked layout in both views. Code pointers and embedded objects retain identity. -/
def Storage.sort (v : View) : Storage → LocalTy
  | .scalar t => .atom (v.ty t)
  | .embedded tag => .record tag

end Silmaril.SSA.SQLite.CallsABI.Nominal
