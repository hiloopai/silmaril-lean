module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Syntax
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Layout
import Silmaril.Proofs.SSA.SQLite.CallsABI.Nominal

/-! Checked projections from nominal source types to machine bits. -/

public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

variable {b : Body} {W E R Id : Type}

theorem check_spec (d : Decl) (site : Site b) :
    check? b d = some site ↔ d = site.decl := by
  cases site with | mk e h =>
    by_cases eq : d = e <;> simp [check?, eq, h]

/-- Forward implication only. Different nominal declarations can erase identically. -/
theorem check_erased (d : Decl) (site : Site b) (ok : check? b d = some site) :
    CallsABI.check? b.eraseEnv d.erase = some site.erase :=
  (CallsABI.check_spec ..).2 (congrArg Decl.erase ((check_spec ..).1 ok))

/-- All ABI parameters and results have an admissible scalar representation. -/
theorem site_sorts (site : Site b) (t : Ty)
    (used : t ∈ site.decl.sig.params ++ site.decl.sig.result.toList) :
    t ∈ b.types ∧ t.toABI? = some t.erase := site.wf t used

/-- The argument type of the erased operation is the erased product. -/
theorem erase_src (s : Sig) (wf : s.WF b.types) :
    eraseType (s.src wf) = CallsABI.argTy s.erase.params :=
  Proofs.SSA.SQLite.CallsABI.Nominal.erase_src s wf

/-- The result type of the erased operation is the erased result sort. -/
theorem erase_trg (s : Sig) (wf : s.WF b.types) :
    eraseType (s.trg wf) = CallsABI.retTy s.erase.result :=
  Proofs.SSA.SQLite.CallsABI.Nominal.erase_trg s wf

/-- Nominal results round trip at a fixed sort. -/
theorem wrap_erase (o : Option Ty) (r : Result o) : wrapRet o (eraseRet o r) = r :=
  Proofs.SSA.SQLite.CallsABI.Nominal.wrap_erase o r

/-- Wrapping bits at the stipulated sort does not change them. -/
theorem erase_wrap (o : Option Ty) (r : CallsABI.Result (o.map Ty.erase)) :
    eraseRet o (wrapRet o r) = r :=
  Proofs.SSA.SQLite.CallsABI.Nominal.erase_wrap o r

/-- Erase a permitted call under a continuation without changing state or event order. -/
theorem erase_bind (site : Site b) (m : CallsABI.Model W E)
    (a : site.decl.sig.Args) (k : site.decl.sig.Ret → Rel W E R) :
    (site.call m a).bind k =
      (site.erase.call m (eraseArgs site.decl.sig.params a)).bind
        (fun r => k (wrapRet site.decl.sig.result r)) :=
  Proofs.SSA.SQLite.CallsABI.Nominal.erase_bind site m a k

/-- Field projection preserves alignment, liveness and allocation identity without wrap. -/
theorem member_within (tag : String) {x : Location Id} {live : Id → Option Block} {block : Block}
    {parent child : Extent} {offset : Nat} (root : x.within live block parent)
    (fits : parent.contains child offset) :
    (x.member offset).within live block child ∧
      (x.member offset).allocation = x.allocation ∧
      ((x.member offset).pointer block tag).bits.toNat = x.address block + offset :=
  Proofs.SSA.SQLite.CallsABI.Nominal.member_within tag root fits

/-- Every declared field in a checked layout has a known, fitting extent. -/
theorem layout_member {types : TypeEnv} {r : Record} {rest : LayoutEnv} {f : Field}
    (ok : layoutsOK types (r :: rest)) (member : f ∈ r.fields) :
    ∃ child, f.storage.extent? types rest = some child ∧ r.extent.contains child f.offset :=
  Proofs.SSA.SQLite.CallsABI.Nominal.layout_member ok member

end Silmaril.SSA.SQLite.CallsABI.Nominal
