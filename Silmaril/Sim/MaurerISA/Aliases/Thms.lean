module

public import Silmaril.Sim.MaurerISA.Aliases.Defs
public import Silmaril.Sim.MaurerISA.RV64.Thms
import Silmaril.Proofs.Sim.MaurerISA.Aliases.Singleton

/-! Exact domains of singleton least tables and a decoded RV64 alias. -/

public section

namespace Silmaril.Sim.MaurerISA

namespace Bridge

variable {α σ ω : Type} (D : Bridge α σ ω) (a b : α) (v x t : Memory σ ω)

/-- Agreement at just the requested input does not establish an alias. -/
theorem decoded_op_eq_iff :
    D.decoded.op a = D.decoded.op b ↔
      ∀ s : Memory σ ω, D.decoded.step a s = D.decoded.step b s :=
  ⟨fun h s => congrArg (fun o => D.decoded.computer.step o s) h,
    fun h => D.decoded.computer.op_ext h⟩

theorem indexedLeast_step_iff :
    (D.indexedLeast a v).step b x = some t ↔ a = b ∧ v = x ∧ D.decoded.step a v = t :=
  Proofs.Aliases.indexed_step D a b v x t

/-- Only the operation identity is shared. The whole input, including its bit, must match. -/
theorem decodedLeast_step_iff :
    (D.decodedLeast a v).step b x = some t ↔
      D.decoded.op a = D.decoded.op b ∧ v = x ∧ D.decoded.step a v = t :=
  Proofs.Aliases.decoded_step D a b v x t

theorem indexedLeast_ub (h : a ≠ b) : (D.indexedLeast a v).step b v = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun u e => h ((D.indexedLeast_step_iff a b v v u).mp e).1

theorem indexedLeast_exact :
    ObservesOne (D.indexedLeast a v) a v (D.decoded.step a v) (D.decoded.reply a v) :=
  Proofs.Aliases.observes
    ((D.indexedLeast_step_iff a a v v _).mpr ⟨rfl, rfl, rfl⟩) (D.decoded.reply_spec a v)

/-- Includes the requested instruction itself by reflexivity. -/
theorem decodedLeast_exact (h : D.decoded.op a = D.decoded.op b) :
    ObservesOne (D.decodedLeast a v) b v (D.decoded.step a v) (D.decoded.reply a v) :=
  Proofs.Aliases.observes
    ((D.decodedLeast_step_iff a b v v _).mpr ⟨h, rfl, rfl⟩) (D.decoded.reply_spec a v)

/-- Both operation tables satisfy the same strict singleton specification. -/
theorem least_satisfy :
    Semantics.MaurerWP.Satisfies (D.indexedLeast a v).step (D.singleRequest a v) ∧
    Semantics.MaurerWP.Satisfies (D.decodedLeast a v).step (D.singleRequest a v) :=
  ⟨fun _ => ⟨_, (D.indexedLeast_exact a v).1, rfl⟩,
    fun _ => ⟨_, (D.decodedLeast_exact a a v rfl).1, rfl⟩⟩

end Bridge

namespace RV64.Aliases

open Silmaril.RiscV.Ext

theorem distinct : addi ≠ addiw := by decide

/-- Both instructions discard their write to x0 and advance PC by four.
Terminal configurations stay terminal, for either incoming reply bit. -/
theorem same_op : isa.decoded.op addi = isa.decoded.op addiw :=
  (isa.decoded_op_eq_iff addi addiw).mpr fun v => by
    change store (isa.step addi (read v)) = store (isa.step addiw (read v))
    cases read v <;> rfl

/-- Request only ADDI at v. Both least machines reproduce the exact result and reply.
Only the extensional embedding also defines ADDIW there. -/
theorem regression (v : Memory MState Outcome) :
    (isa.indexedLeast addi v).step addiw v = none ∧
    ObservesOne (isa.decodedLeast addi v) addiw v (isa.decoded.step addi v) (isa.decoded.reply addi v) ∧
    ObservesOne (isa.indexedLeast addi v) addi v (isa.decoded.step addi v) (isa.decoded.reply addi v) ∧
    ObservesOne (isa.decodedLeast addi v) addi v (isa.decoded.step addi v) (isa.decoded.reply addi v) :=
  ⟨isa.indexedLeast_ub addi addiw v distinct, isa.decodedLeast_exact addi addiw v same_op,
    isa.indexedLeast_exact addi v, isa.decodedLeast_exact addi addi v rfl⟩

end RV64.Aliases
end Silmaril.Sim.MaurerISA
