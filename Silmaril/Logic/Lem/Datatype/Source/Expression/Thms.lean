module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Lowering
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Source.Expression.Lowering
import Silmaril.Proofs.Logic.Lem.Datatype.Source.Expression.Meaning
import Silmaril.Proofs.Logic.Lem.Datatype.Source.Expression.Observation

/-! # Open source equations and installation of the datatype profile -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression
open Core Elaboration Adapter Reconstruction.Expression

variable {P : Prepared} {w : World} (C : Runtime P w) {ps : List String} {ns : Namespace}

/-- Use a checked type declaration at the original path and member names.
Uniqueness identifies the allocated family in the final world. -/
theorem Layout.exposes {n ds x} (b : Layout P.families n)
    (src : Declared P w b.header.modulePath ds)
    (names : (Source.inductives ds).map (·.name.val) = b.header.names)
    (same : UniqueAt P b.family.val.schema)
    (name : (b.group.body b.index).constructorName b.tag = some x) :
    Exposes w.frame (b.branch (carriers C)).law b.index b.tag x := by
  obtain ⟨_, all⟩ := src.regular names same
  have h := all b.index b.tag x name
  erw [Exports, ite_eq_left b.unsized] at h; exact h

theorem licensed : Licensed w ns (X := Form P.families ns ps) (code C) (published C) :=
  Proofs.licensed C

/-- The type carriers and model of the emitted fragment may be chosen
independently. Only the encountered operations need alignment. -/
theorem realizes {D : TypeModel} (L : Carriers P.families D) (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Realizes (X := Form P.families ns ps) M δ (code C) (aligned C L M) (meaning L δ) :=
  Proofs.realizes C L M δ

/-- A published operation supplies the primitive alignment at the lexical runtime. -/
theorem aligned_runtime {q : Site ps} {n} {qs : Fin n → Site ps} (tag : Form P.families ns ps q qs)
    (cs : ∀ i, (qs i).Code w.frag) (h : published C tag cs) : aligned C (carriers C) w.runtime tag cs :=
  Proofs.runtime C tag cs h

theorem realizes_runtime (δ : TyEnv ps.length) :
    letI := w.types
    Realizes (X := Form P.families ns ps) w.runtime δ (code C) (published C) (meaning (carriers C) δ) :=
  fun tag cs h => realizes C (carriers C) w.runtime δ tag cs (aligned_runtime C tag cs h)

variable {gs : List Adapter.Family} {D : TypeModel} {n : Nat} {ls : List String}
    {Γ : Ctx ps.length ls.length} {fs : Fields} {qs : Fin n → Site ps}
    {r : Row gs ps.length} {base : Option (Operand qs ls Γ r.layout.self)}
    (xs : Assignments r ns fs base) (L : Carriers gs D)

theorem Assignments.written (k : Fin fs.length) :
    ∃ (j : r.layout.Slot) (rhs : Operand qs ls Γ (r.layout.arg j)),
      fieldKey ns (fs.get k).1 = some (r.key j) ∧ rhs.source = (fs.get k).2 ∧
      rhs.index.val = base.toList.length + k.val ∧
      ∀ δ cs ρ, (r.layout.branch L).project δ (xs.value L δ cs ρ) j =
        rhs.read (A := Site.Value δ) cs ρ :=
  Proofs.written xs L k

theorem Assignments.retained (j : r.layout.Slot)
    (absent : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (r.key j)) :
    ∃ old, base = some old ∧ old.index.val = 0 ∧
      ∀ δ cs ρ, (r.layout.branch L).project δ (xs.value L δ cs ρ) j =
        (r.layout.branch L).project δ (old.read (A := Site.Value δ) cs ρ) j :=
  Proofs.retained xs L j absent

/-- All slot observations determine the record, also on a partial update. -/
theorem Assignments.value_iff (δ : TyEnv ps.length) (cs : ∀ i, (qs i).Value δ) (ρ : Core.Env δ Γ)
    (y : Val δ r.layout.self) :
    y = xs.value L δ cs ρ ↔ ∀ j, (r.layout.branch L).project δ y j = (xs.slots j).value L δ cs ρ :=
  ⟨fun e j => e.symm ▸ (r.layout.branch L).project_build δ (fun i => (xs.slots i).value L δ cs ρ) j, fun h =>
    (r.layout.branch L).extensional δ r.single _ _ fun j =>
      (h j).trans ((r.layout.branch L).project_build δ (fun i => (xs.slots i).value L δ cs ρ) j).symm⟩

theorem Layout.injection (b : Layout gs n) (δ : TyEnv n) (args : Curried.Args δ b.arg) :
    Curried.uncurry δ b.arg b.self
      (Ty.subst_arrows (b.group.args anchor b.index b.tag) (b.header.self anchor b.index) b.args ▸
        b.constructor L δ) args = (b.branch L).build δ args :=
  Proofs.injection L b δ args

end Silmaril.Logic.Lem.Datatype.Source.Expression
