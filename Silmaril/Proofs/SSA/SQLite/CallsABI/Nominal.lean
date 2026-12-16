module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Syntax
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Layout

public section
namespace Silmaril.Proofs.SSA.SQLite.CallsABI.Nominal

open Silmaril.SSA.SQLite.CallsABI.Nominal
open Silmaril.SSA.SQLite.CallsABI (Rel)
variable {b : Body} {W E R Id : Type}

private theorem args_erased (ts : List Ty) (h : ∀ t ∈ ts, t ∈ b.types) :
    eraseType (argTy b ts h) = Silmaril.SSA.SQLite.CallsABI.argTy (ts.map Ty.erase) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (_root_.SSA.Ty.prod (.base t.erase)) (ih _)

theorem erase_src (s : Sig) (wf : s.WF b.types) :
    eraseType (s.src wf) = Silmaril.SSA.SQLite.CallsABI.argTy s.erase.params :=
  args_erased _ _

theorem erase_trg (s : Sig) (wf : s.WF b.types) :
    eraseType (s.trg wf) = Silmaril.SSA.SQLite.CallsABI.retTy s.erase.result := by
  obtain ⟨params, result⟩ := s
  cases result <;> rfl

theorem wrap_erase (o : Option Ty) (r : Result o) : wrapRet o (eraseRet o r) = r := by
  cases o with
  | none => cases r; rfl
  | some t => cases r; rfl

theorem erase_wrap (o : Option Ty) (r : Silmaril.SSA.SQLite.CallsABI.Result (o.map Ty.erase)) :
    eraseRet o (wrapRet o r) = r := by
  cases o with
  | none => cases r; rfl
  | some _ => rfl

theorem erase_bind (site : Site b) (m : Silmaril.SSA.SQLite.CallsABI.Model W E)
    (a : site.decl.sig.Args) (k : site.decl.sig.Ret → Rel W E R) :
    (site.call m a).bind k =
      (site.erase.call m (eraseArgs site.decl.sig.params a)).bind
        (fun r => k (wrapRet site.decl.sig.result r)) := by
  funext w tr y w'
  apply propext
  constructor
  · rintro ⟨first, mid, x, last, run, tail, trace⟩
    refine ⟨first, mid, eraseRet _ x, last, run, ?_, trace⟩
    dsimp only
    erw [wrap_erase]
    exact tail
  · rintro ⟨first, mid, x, last, run, tail, trace⟩
    refine ⟨first, mid, wrapRet _ x, last, ?_, tail, trace⟩
    unfold Site.call
    erw [erase_wrap]
    exact run

theorem member_within (tag : String) {x : Location Id} {live : Id → Option Block} {block : Block}
    {parent child : Extent} {offset : Nat} (root : x.within live block parent)
    (fits : parent.contains child offset) :
    (x.member offset).within live block child ∧
      (x.member offset).allocation = x.allocation ∧
      ((x.member offset).pointer block tag).bits.toNat = x.address block + offset := by
  obtain ⟨alive, pos, bound, size, aligned⟩ := root
  obtain ⟨valid, divisor, multiple, range⟩ := fits
  have addr : (x.member offset).address block = x.address block + offset :=
    (Nat.add_assoc ..).symm
  refine ⟨⟨alive, pos, bound, ?_, ?_⟩, rfl, ?_⟩
  · change x.offset + offset + child.size ≤ block.size
    omega
  · rw [addr]
    exact Nat.dvd_add (Nat.dvd_trans divisor aligned) multiple
  · have positive := valid.1
    have small : x.address block + offset < 2^64 := by unfold Location.address; omega
    change (BitVec.ofNat 64 ((x.member offset).address block)).toNat = _
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem layout_member {types : TypeEnv} {r : Record} {rest : LayoutEnv} {f : Field}
    (ok : layoutsOK types (r :: rest)) (member : f ∈ r.fields) :
    ∃ child, f.storage.extent? types rest = some child ∧ r.extent.contains child f.offset := by
  have checked := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have fits := List.all_eq_true.mp checked.2.2.2.2.1 f member
  cases eq : f.storage.extent? types rest with
  | none => simp [Field.fits, eq] at fits
  | some size =>
    simp [Field.fits, eq] at fits
    exact ⟨size, rfl, fits.2⟩

end Silmaril.Proofs.SSA.SQLite.CallsABI.Nominal
