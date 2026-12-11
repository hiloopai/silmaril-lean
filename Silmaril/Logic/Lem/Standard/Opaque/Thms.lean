module

public import Silmaril.Logic.Lem.Standard.Opaque.Defs

/-! # Client carriers and the ordinary declaration check -/

public section
namespace Silmaril.Logic.Lem.Standard.Opaque
open Core Elaboration
open Elaboration.Opaque (Client key)

variable {t : Surface.Target} {D : TypeModel} {prior : List TypeCtor} {cs : List Client}

/-- An empty supply gives the regular plan, including the same errors. -/
theorem prepare_nil (t : Surface.Target) (fs : List Surface.File) (profile : Profile t) :
    (prepare t fs [] profile).map Subtype.val = Standard.prepare t fs (profile := profile) := by
  unfold prepare Standard.prepare
  cases backend? t <;> simp only [Except.map, bind, Except.bind, reserve, reject, pure, Except.pure]
  grind only

theorem Reserved.meanings (h : Reserved t D prior cs) : ∀ c ∈ cs, D.interpret c.head = c.meaning := by
  induction h with
  | nil => simp
  | cons _ _ _ e _ ih => exact List.forall_mem_cons.mpr ⟨e, ih⟩

variable {p : Prepared t} {fs more : List Surface.File} {r : Rules} {c : Client}

/-- The *linked* operator agrees with the parameter at all its arguments.
Adding later files or further rules does not require a new interpretation. -/
theorem Protected.meaning (h : Protected p fs cs) (b : DevelopmentWith r p.types more) (mem : c ∈ cs) :
    b.world.types.interpret c.head = c.meaning := by
  rw [b.files.extension.types_eq]
  exact Reserved.meanings h c mem

theorem published_iff (xs : List Client) (reg : Registry) :
    published xs reg = true ↔ ∀ x ∈ xs, (publicNames reg).typeAt (key x.head) = some x.head := by
  simp [published]

variable {s : Scope} {ds : List Surface.TypeDef} {x : Surface.TypeDef}

theorem allows_other (miss : cs.find? (fun z => s.key x.name.val == key z.head) = none) :
    allows p cs s ds x = p.allowsType s ds x := by rw [allows, miss]

theorem allows_client (found : cs.find? (fun z => s.key x.name.val == key z.head) = some c) :
    allows p cs s ds x = true ↔ (x.body matches .opaque) ∧ x.nameSection.isNone ∧
      (Datatype.Source.profile x.params).head s.path x.name.val = c.head := by
  have eq := List.find?_some found
  change (s.key x.name.val == key c.head) = true at eq
  simp [allows, found, Elaboration.Opaque.allows, eq, and_assoc]; intros; rfl

/-- Groups with no registered name retain the supplied planner. -/
theorem plan_other (h : Protected p fs cs) (host : Hooks (some r) p.types)
    (other : ds.any (fun y => registered cs (s.key y.name.val)) = false) (dst loc) :
    (hooks p cs h host).plan dst s ⟨loc, .types ds⟩ = host.plan dst s ⟨loc, .types ds⟩ := by
  simp only [hooks, other, Bool.false_eq_true, ↓reduceIte]

/-- The original installation hook is unchanged. -/
theorem install_eq (h : Protected p fs cs) (host : Hooks (some r) p.types) :
    (hooks p cs h host).install = host.install := rfl

end Silmaril.Logic.Lem.Standard.Opaque
