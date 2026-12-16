module

public import Silmaril.SSA.SQLite.LLVMLifting.Views.Access
import Silmaril.Proofs.SSA.SQLite.LLVMLifting.Views.Access

public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Views

open SQLite.CallsABI.Nominal (View Dialect DataPtr PtrContext reconstruct?)

variable {f : Fixture} {text : String} {d : Dialect}

theorem check_iff :
    (check? f text d).isSome = true ↔
      f.body.render f.name = text ∧ Tagged.Matches f d.body ∧ Covers f d := by
  unfold check?
  split <;> simp_all [Tagged.check_iff]

/-- The local sort projects as in the common λ_iter term transformation. -/
theorem Binding.register_projection (r : Binding f text d) (v : View) {n t}
    (h : (n, t) ∈ registers f) :
    d.projectType v (.base (r.register .typed h)) = .base (r.register v h) := by
  cases v <;> rfl

theorem Binding.permitted (r : Binding f text d) (v : View) :
    f.body.Permitted (v.body d.body).eraseEnv := by
  rw [(interface d v).2]
  exact r.source.permitted

variable {Id W E : Type} {ctx : PtrContext Id}

theorem space_zero (name : String) (b : Body) (args : b.sig.Args) :
    let need := accesses name b args
    ∀ a ∈ need.1.toList ++ need.2.toList,
      a.spec.space = 0 ∧ ∀ m ∈ a.members, m.2.space = 0 := by
  cases b <;> simp [accesses, getter, object, cell]
  all_goals grind

theorem fits_nonzero {spec bits x block} (h : ctx.fits spec bits x block) : bits ≠ 0#64 := by
  intro eq
  have pos := h.1.2.1
  have addr := h.2.1; simp [eq, CallsABI.Nominal.Location.address] at addr; omega

theorem accepted_packet {a : Access} {p : Option (DataPtr Id "void")}
    (ok : accepts d ctx (some a) p = true) :
    ∃ q, p = some q ∧ a.Valid d ctx q := by
  cases p <;> simp_all [accepts]

theorem Access.original {a : Access} {p : DataPtr Id "void"} (ok : a.Valid d ctx p) :
    ∃ q, reconstruct? d ctx a.spec p = some q ∧ q.val.voidPtr = p ∧ q.val.bits = a.bits := by
  obtain ⟨q, h⟩ := Option.isSome_iff_exists.mp ok.2.1
  have same := (CallsABI.Nominal.reconstruct_spec ..).mp h
  exact ⟨q, h, same, (congrArg DataPtr.bits same).trans ok.1.symm⟩

theorem Access.root_fits {a : Access} {p : DataPtr Id "void"}
    (ok : a.Valid d ctx p) (used : a.bits ≠ 0#64 ∨ a.spec.nullable = false) :
    ∃ x block, p.origin = some x ∧ ctx.fits a.spec a.bits x block :=
  Proofs.SSA.SQLite.LLVMLifting.Views.root_fits ok used

theorem Access.nonNull {a : Access} {p : DataPtr Id "void"}
    (ok : a.Valid d ctx p) (nonNull : a.spec.nullable = false) : a.bits ≠ 0#64 := by
  obtain ⟨_, _, _, fits⟩ := Access.root_fits ok (.inr nonNull)
  exact fits_nonzero fits

/-- The subobject and root are live in the same allocation. Both meet
their own alignment, effective-type and permission obligations. -/
theorem Access.member_fits {a : Access} {p : DataPtr Id "void"}
    (ok : a.Valid d ctx p) (nz : a.bits ≠ 0#64)
    {off spec} (h : (off, spec) ∈ a.members) (space : spec.space = a.spec.space) :
    ∃ x block, p.origin = some x ∧ ctx.fits a.spec a.bits x block ∧
      ctx.fits spec (a.bits + BitVec.ofNat 64 off) (x.member off) block :=
  Proofs.SSA.SQLite.LLVMLifting.Views.member_fits ok nz h space

theorem Binding.args_project (r : Binding f text d) (a : d.body.self.sig.Args) :
    r.args .voidPtr (projectArgs _ a) = r.args .typed a :=
  Proofs.SSA.SQLite.LLVMLifting.Views.args_project r a

/-- The metadata and LLVM conditions are both necessary for a certificate. -/
theorem Binding.validate_iff (r : Binding f text d) (v : View)
    (a : (v.body d.body).self.sig.Args) (ctx : PtrContext Id) (ps : Pointers Id) :
    (r.validate? v a ctx ps).isSome = true ↔ ps.Valid d ctx f (r.args v a) ∧
      f.body.Safe (span ctx ps.src) (span ctx ps.dst) (r.args v a) := by
  unfold Binding.validate?
  split <;> simp_all [Fixture.validate_iff, f.checked.trans r.source.original, r.permitted]

theorem Binding.validate_project (r : Binding f text d) (a : d.body.self.sig.Args)
    (ctx : PtrContext Id) (ps : Pointers Id) :
    (r.validate? .voidPtr (projectArgs _ a) ctx ps).isSome =
      (r.validate? .typed a ctx ps).isSome := by
  apply Bool.eq_iff_iff.mpr
  erw [Binding.validate_iff, Binding.validate_iff, Binding.args_project]

variable {r : Binding f text d} {ps : Pointers Id}

/-- Compare the checked SSA rewrites for arbitrary grants, bytes and handler.
This includes denied memory accesses and the entire finite call relation. -/
theorem Invocation.same {a : d.body.self.sig.Args}
    (typed : Invocation r .typed a ctx ps) (opaqueView : Invocation r .voidPtr (projectArgs _ a) ctx ps)
    (g : SimpleProfiles.Grants) (h : SimpleProfiles.Heap) (m : CallsABI.Model W E) :
    f.body.kind.observe g h m typed.rewrite.tree = f.body.kind.observe g h m opaqueView.rewrite.tree := by
  rw [← typed.rewrite.correct, ← opaqueView.rewrite.correct, Binding.args_project]

/-- A checked invocation also justifies running the compiled λ_iter term. -/
theorem Invocation.correct {v : View} {a : (v.body d.body).self.sig.Args}
    (i : Invocation r v a ctx ps) (p : Program f.body (v.body d.body).eraseEnv)
    (g : SimpleProfiles.Grants) (h : SimpleProfiles.Heap) (m : CallsABI.Model W E) :
    f.body.eval (span ctx ps.src) (span ctx ps.dst) g h m (r.args v a) =
      f.body.kind.observe g h m (p.target.tree (r.args v a)) :=
  p.correct _ _ _ i.rewrite.safe g h m

theorem catalog_checked :
    Examples.catalog.all (fun f => (check? f f.emitted (required f)).isSome) = true := by
  decide +kernel

theorem catalog_compilation (v : View) :
    (Examples.catalog.filter fun f =>
      ((check? f f.emitted (required f)).bind (·.compile? v)).isNone).map Fixture.name =
        ["sqlite3MemRoundup"] := by cases v <;> decide +kernel

end Silmaril.SSA.SQLite.LLVMLifting.Views
