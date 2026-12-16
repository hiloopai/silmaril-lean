module

public import Silmaril.Compiler.C.CLifting.Views.Defs

/-! Compare the nominal record fragments with the same Cerberus size,
alignment and member-offset calculation that populates the C2 tables. -/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting.Views

open Cerberus Cerberus.Ail Compile.C
open SSA.SQLite.CallsABI.Nominal (Storage Record Extent)

/-- Named tags may be used without a typedef, as in the public file
header. An anonymous union needs the typed typedef annotation. -/
def typeName? (t : Ctype) : Option String :=
  match t with
  | .mk _ (.struct ⟨_, _, .id name⟩) | .mk _ (.union ⟨_, _, .id name⟩) => some name
  | _ => Signatures.pointee? t

def storage? (t : Ctype) : Option Storage :=
  match ofCtype t with
  | .ptr p => (typeName? p).map (fun name => .scalar (.ptr name))
  | .agg p => (typeName? p).map Storage.embedded
  | .int 4 _ => some (.scalar .i32)
  | .int 8 _ => some (.scalar .i64)
  | _ => none

def extent? (a : TypedProgram) (t : Ctype) : Option Extent :=
  (sizeAlign (tagsOf a.2) t).toOption.map fun (n, k) => ⟨n, k⟩

def structTag? (a : TypedProgram) (name : String) : Option Sym := do
  let [(s, _, _, .struct _ none)] := a.2.tagDefinitions.filter
    (fun p => match p.1.description with | .id tag => tag == name | _ => false) | none
  return s

def member? (a : TypedProgram) (s : Sym) (name : String) : Option (Nat × Ctype) := do
  let fields ← (Mem.Concrete.memberOffsets 64 (tagsOf a.2) s).toOption
  let [(_, t, off)] := fields.filter (fun m => m.1.name == name) | none
  return (off.toNat, t)

/-- Check the full extent and each selected field. Unselected storage
in the C declaration need not be represented by an SSA operation. -/
def layoutOK (a : TypedProgram) (r : Record) : Bool :=
  (structTag? a r.name).any fun s =>
    extent? a (.mk [] (.struct s)) == some r.extent &&
      r.fields.all (fun f => (member? a s f.name).any fun (off, t) =>
        off == f.offset && storage? t == some f.storage)

open SSA.SimpleProfiles
open SSA.SQLite.CallsABI.Nominal.Examples (sqliteMutexLayout mutexLayout)

theorem length_layout : layoutOK lengthAil Nominal.strLayout := by decide +kernel

theorem size_layout :
    layoutOK sizeAil fileLayout ∧ layoutOK sizeAil (Nominal.fileSize.records[0]'(by decide)) ∧
      layoutOK sizeAil Nominal.filePoint := by decide +kernel

/-- The embedded pthread mutex is an anonymous union. Check its own
extent through the type of the selected field. -/
theorem enter_layout :
    layoutOK mutexAil sqliteMutexLayout ∧
      (do let s ← structTag? mutexAil sqliteMutexLayout.name
          let (_, t) ← member? mutexAil s "mutex"
          extent? mutexAil t) = some mutexLayout.extent := by decide +kernel

end Silmaril.Compiler.C.CLifting.Views
