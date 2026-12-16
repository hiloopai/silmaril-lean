module

public import Silmaril.SSA.SQLite.LLVMLifting.Views.Access

public section
namespace Silmaril.Proofs.SSA.SQLite.LLVMLifting.Views

open Silmaril.SSA.SQLite
open Silmaril.SSA.SQLite.LLVMLifting (Fixture)
open Silmaril.SSA.SQLite.LLVMLifting.Views
open CallsABI.Nominal (Vals eraseArgs Dialect PtrContext DataPtr)

private theorem pairEq {A B C D : Type} {a : A} {b : B} {c : C} {d : D}
    (x : HEq a c) (y : HEq b d) : HEq (a, b) (c, d) := by
  cases x; cases y; rfl

private theorem erase_project (ts : List CallsABI.Nominal.Ty) (a : Vals ts) :
    HEq (eraseArgs (ts.map CallsABI.Nominal.Ty.voidPtr) (projectArgs ts a)) (eraseArgs ts a) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact pairEq (cast_heq _ _) (ih a.2)

theorem args_project {f : Fixture} {text : String} {d : Dialect}
    (r : Binding f text d) (a : d.body.self.sig.Args) :
    r.args .voidPtr (projectArgs _ a) = r.args .typed a := by
  unfold Binding.args
  exact eq_of_heq ((cast_heq _ _).trans ((erase_project _ a).trans (cast_heq _ _).symm))

variable {Id : Type} {d : Dialect} {ctx : PtrContext Id} {a : Access} {p : DataPtr Id "void"}

theorem root_fits (ok : a.Valid d ctx p) (used : a.bits ≠ 0#64 ∨ a.spec.nullable = false) :
    ∃ x block, p.origin = some x ∧ ctx.fits a.spec a.bits x block := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ok.2.1
  have same := (CallsABI.Nominal.reconstruct_spec ..).mp hq
  have bits : q.val.bits = a.bits := (congrArg DataPtr.bits same).trans ok.1.symm
  rcases ((CallsABI.Nominal.pointer_spec ..).mp q.property).2.2 with null | ⟨x, root, hx, hr⟩
  · rcases used with nz | nonNull
    · exact (nz (bits.symm.trans null.2.1)).elim
    · simp [nonNull] at null
  · exact ⟨x, root, same ▸ hx, bits ▸ hr⟩

theorem member_fits (ok : a.Valid d ctx p) (nz : a.bits ≠ 0#64)
    {off spec} (h : (off, spec) ∈ a.members) (space : spec.space = a.spec.space) :
    ∃ x block, p.origin = some x ∧ ctx.fits a.spec a.bits x block ∧
      ctx.fits spec (a.bits + BitVec.ofNat 64 off) (x.member off) block := by
  obtain ⟨x, root, origin, hr⟩ := root_fits ok (.inl nz)
  have fits := ((CallsABI.Nominal.pointer_spec ..).mp (ok.2.2 nz _ h)).2.2
  simp [member, origin] at fits
  obtain ⟨block, hb⟩ := fits
  have live : ctx.live spec.space x.allocation = some block := hb.1.1
  rw [space, hr.1.1] at live
  cases Option.some.inj live
  rw [← ok.1] at hb
  exact ⟨x, root, origin, hr, hb⟩

end Silmaril.Proofs.SSA.SQLite.LLVMLifting.Views
