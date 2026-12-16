module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Pointers
import Silmaril.Proofs.SSA.SQLite.CallsABI.Nominal.Views

/-! Preservation properties of the data-pointee projection. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

variable {Id : Type}

/-- Deduplication preserves exactly the image of the original set of sorts. -/
theorem void_types (ts : TypeEnv) :
    (TypeEnv.voidPtr ts).Nodup ∧
      ∀ t, t ∈ TypeEnv.voidPtr ts ↔ t ∈ ts.map Ty.voidPtr :=
  Proofs.SSA.SQLite.CallsABI.Nominal.void_types ts

/-- Projection preserves both storage and eligibility for ABI lowering. -/
theorem void_erase (t : Ty) : t.voidPtr.erase = t.erase ∧ t.voidPtr.toABI? = t.toABI? :=
  Proofs.SSA.SQLite.CallsABI.Nominal.void_erase t

/-- The target, ABI and ordered machine prototype are unchanged. -/
theorem void_decl (d : Decl) : d.voidPtr.erase = d.erase :=
  Proofs.SSA.SQLite.CallsABI.Nominal.void_decl d

/-- No change to the per-function machine allowlist. -/
theorem void_env (b : Body) : b.voidPtr.eraseEnv = b.eraseEnv :=
  Proofs.SSA.SQLite.CallsABI.Nominal.void_env b

/-- Projection preserves well-formedness even when pointer sorts coincide. -/
theorem void_wf {b : Body} (wf : b.WF) : b.voidPtr.WF :=
  Proofs.SSA.SQLite.CallsABI.Nominal.void_wf wf

/-- Local predicates, floats and named records remain available. -/
theorem void_local {d : Dialect} {t : LocalTy} (ok : d.allows .typed t) :
    d.allows .voidPtr t.voidPtr :=
  Proofs.SSA.SQLite.CallsABI.Nominal.void_local ok

/-- The precise null and live-object cases accepted by the snapshot check. -/
theorem pointer_spec (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id spec.tag) :
    p.valid d ctx spec ↔ spec.WF d ∧ p.metadata = spec ∧
      ((p.origin = none ∧ p.bits = 0#64 ∧ spec.nullable = true) ∨
        ∃ x block, p.origin = some x ∧ ctx.fits spec p.bits x block) :=
  Proofs.SSA.SQLite.CallsABI.Nominal.pointer_spec d ctx spec p

/-- Reconstruction succeeds exactly for the erasure of a valid typed pointer. -/
theorem reconstruct_spec (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id "void") (q : { r : DataPtr Id spec.tag // r.valid d ctx spec }) :
    reconstruct? d ctx spec p = some q ↔ q.val.voidPtr = p :=
  Proofs.SSA.SQLite.CallsABI.Nominal.reconstruct_spec d ctx spec p q

/-- A typed site may be projected without running a new check. -/
def Site.voidPtr {b : Body} (s : Site b) : Site b.voidPtr :=
  ⟨s.decl.voidPtr, void_wf s.allowed.1, List.mem_map.mpr ⟨s.decl, s.allowed.2, rfl⟩⟩

theorem check_void {b : Body} {d : Decl} {site : Site b} (ok : check? b d = some site) :
    check? b.voidPtr d.voidPtr = some site.voidPtr :=
  (check_spec ..).2 (congrArg Decl.voidPtr ((check_spec ..).1 ok))

theorem pointer_roundtrip (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id spec.tag) (ok : p.valid d ctx spec) :
    reconstruct? d ctx spec p.voidPtr = some ⟨p, ok⟩ :=
  (reconstruct_spec ..).2 rfl

/-- Eliminate the cast at a valid pointer, preserving the continuation
including its trace, state and access to allocation identity. -/
theorem use_void {W E R : Type} (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id spec.tag) (ok : p.valid d ctx spec)
    (k : { q : DataPtr Id spec.tag // q.valid d ctx spec } → Rel W E R) :
    useVoid d ctx spec p.voidPtr k = k ⟨p, ok⟩ := by
  rw [useVoid, pointer_roundtrip d ctx spec p ok]

private theorem site_eq {e f : CallsABI.Env} (s : CallsABI.Site e) (t : CallsABI.Site f)
    (env : e = f) (decl : s.decl = t.decl) :
    (⟨e, s⟩ : Sigma CallsABI.Site) = ⟨f, t⟩ := by
  cases env
  cases s; cases t; cases decl
  rfl

/-- The dependent pair retains both the per-body environment and the
specific operation. Any machine observer of that pair can be transported. -/
theorem void_site {b : Body} (s : Site b) :
    (⟨b.voidPtr.eraseEnv, s.voidPtr.erase⟩ : Sigma CallsABI.Site) = ⟨b.eraseEnv, s.erase⟩ :=
  site_eq _ _ (void_env b) (void_decl s.decl)

/-- Both views use exactly the same handler and finite-return relation.
The dependent types coincide by the machine declaration equality. -/
theorem void_call {b : Body} (s : Site b) {W E : Type} (m : CallsABI.Model W E) :
    HEq (s.voidPtr.erase.call m) (s.erase.call m) := by
  change HEq (m s.decl.voidPtr.erase).run (m s.decl.erase).run
  rw [void_decl]

end Silmaril.SSA.SQLite.CallsABI.Nominal
