module

public import Silmaril.SSA.PrimitiveExchange.Thms
public import Silmaril.SSA.FiniteExchange.Thms

/-! The label-effect projection in the pinned port of Neel Krishnaswami's λ_lab. -/

@[expose] public section
namespace SSA.FiniteExchange.Balance

open Ref PrimitiveExchange

noncomputable section

/-- Own exactly one unit of the additive resource. -/
def token {Γ : Ctx sig} : Assn model Γ := ⟨fun _ => {⟨1⟩}, fun _ _ _ h => h⟩

/-- Jump into a block that gives up one unit. -/
def debit : Prefix := .app (.lam (.exhale .unit token (.exit .unit))) .unit

/-- A tick, ignoring its returned bit. -/
def once : Prefix := .op (Op.cmd .tick) .unit (.exit .unit)

/-- The two nested stoup bindings use the same final region. -/
def forward (p q : Prefix) : Prefix := .slet (.lam (.slet (.lam done) q.wk)) p
def reverse (p q : Prefix) : Prefix := .slet (.lam (.slet (.lam (done.ren Ren.swap)) p.wk)) q

end
end SSA.FiniteExchange.Balance
