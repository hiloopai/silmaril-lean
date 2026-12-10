module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Cells

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem coverage :
    families.flatten.map Prod.fst = slots ∧ slots.length = 300 ∧ slots.Pairwise (· < ·) := by
  decide +kernel

theorem attached : attachedOrder allRows = true := by
  apply decide_eq_true
  exact ⟨Complete.certified.2.2.1,by resolve_refl⟩

theorem restrict {rs : Rows} {fs : Table} {c : Extension}
    (sat : Satisfied fs c rs) : Satisfied fs c (select rs) := by
  intro r hr
  apply sat
  simp only [select,List.mem_append] at hr
  rcases hr with ((((h|h)|h)|h)|h)|h <;>
    exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem extract {s : Bodies} {rs : Rows} {fs : Table} {c : Extension} {u : View}
    (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u) :
    Equations u.fixed u.choices u.layers := by
  rw [(of_decide_eq_true link).2] at sat
  exact laws ⟨a,sat⟩ p

/-- Read just the needed bodies. The lookup proof below checks each
full binding (including arity), as well as all RF names. -/
private def body (n : String) (t : Ty) := (model.lookup n).bind fun f => expect t f.body

private def load : Option Bodies := do
  return ⟨← body "guard!162" .bool,
    ← body "etype!161" .kind,
    ← body "rf_inv!155" .event,
    ← body "mo!176" .bool,
    ← body "fr!175" .bool,
    ← body "eco!174" .bool,
    ← body "sb!183" .bool,
    ← body "sw!178" .bool,
    ← body "hb!177" .bool,
    ← body "same_loc!154" .bool,
    ← body "po!152" .bool,
    ← body "co_clk!153" .int,
    ← body "tid!163" .int,
    ← body "addr!159" .addr,
    ← body "rval!157" .payload,
    ← body "wval!156" .payload,
    ← body "_501_518!79" .ptr,
    ← body "_506_570!131" .ptr,
    ← body "|ivmin(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!8|" .int,
    ← body "|ivmax(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!24|" .int⟩

private theorem found : load.isSome = true := by decide +kernel

theorem admitted : ∃ s, Admits s model := by
  refine ⟨load.get found,Complete.display.2.2.1,?_,?_⟩ <;> resolve_refl

theorem recorded {u : View} (p : project model chosen = some u) :
    Equations u.fixed u.choices u.layers := by
  obtain ⟨_,a⟩ := admitted
  exact extract a attached (restrict Complete.certified.2.2.2.1) p

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
