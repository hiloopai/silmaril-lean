module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Correspondence

/-! # Correspondence between ordinary byte-memory effects and the list machine -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

open Core Numerics
open ForthEngine.Memory (pagesFor)

variable {b : Bounds} {P : Profile} {ma : Nat} {mi out : MemInst} {im im' : Image}
  {q q' : Machine.State} {env : Machine.Env} {a : Machine.Action} {permit : Nat → Bool}
  {p : Plan} {st : Status} {cmd : Cmd} {args : List Cell} {op : Basic}

theorem Resident.initial (h : Memory.Rep mi Image.zero) : Resident b mi Image.zero Machine.reset :=
  ⟨h, Machine.Rep.initial, Machine.reset_fits, h.positive⟩

theorem Resident.live (h : Resident b mi im q) : Live im mi.pages :=
  (h.state.live_iff h.fits _).mpr h.space

theorem Resident.valid {W : Type} (h : Resident b mi im q) (world : W) :
    Machine.Config.Valid b ⟨q, mi.pages, world⟩ :=
  ⟨h.fits, h.space, h.memory.limit⟩

/-- Recover the logical destination and exact page count from a matching ordinary effect. -/
theorem effect_sound (h : Resident b mi im q) (hn : env.need = Machine.space mi.pages permit)
    (ag : Machine.Agrees b env im q p a) (eff : Effect P ma mi im p out im' st)
    (matched : Matches mi.pages permit p st) :
    ∃ t, a = .done (t, st) ∧ Machine.Rep im' t ∧ out.pages = max mi.pages (pagesFor t.size) :=
  Proofs.effect_sound h hn ag eff matched

/-- Given a locally completed action, construct its byte writes or refusal. -/
theorem effect_complete (h : Resident b mi im q) (hn : env.need = Machine.space mi.pages permit)
    (alloc : Allocator P ma mi permit) (safe : cmd.safe im args mi.pages)
    (ordinary : ∀ id, cmd.plan im args ≠ .external id)
    (ag : Machine.Agrees b env im q (cmd.plan im args) (.done (q', st))) :
    ∃ out im', Effect P ma mi im (cmd.plan im args) out im' st ∧
      Machine.Rep im' q' ∧ out.pages = max mi.pages (pagesFor q'.size) :=
  Proofs.effect_complete h hn alloc safe ordinary ag

/-- Inspections have identical Core values, including the sentinel returned by peek. -/
theorem basic_query (rep : Machine.Rep im q) (hf : Machine.Fits b q) (v : Val) :
    op.action b im = .inr v ↔ op.source b env q = .inr v :=
  Proofs.basic_query rep hf v

theorem basic_agrees (rep : Machine.Rep im q) (hf : Machine.Fits b q)
    (pick : op.action b im = .inl p) :
    ∃ a, op.source b env q = .inl a ∧ Machine.Agrees b env im q p a :=
  Proofs.basic_agrees rep hf pick

theorem basic_fits (hf : Machine.Fits b q) (done : op.source b env q = .inl (.done (q', st))) :
    Machine.Fits b q' :=
  Proofs.basic_fits hf done

theorem basic_safe (live : Live im mi.pages) (hb : b.valid) (pick : op.action b im = .inl p) :
    ∃ c : Cmd, c.plan im op.args = p ∧ c.safe im op.args mi.pages :=
  Proofs.basic_safe live hb pick

/-- The adapter can be reached only after a successful fetch of this exact word index. -/
theorem stepPlan_external (b : Bounds) (im : Image) (id : Cell) :
    stepPlan b im = .external id ↔
      (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat ∧
      im (.slot .op (im (.hdr .pc))) = Op.builtin.tag ∧
      im (.slot .imm (im (.hdr .pc))) = id :=
  Proofs.stepPlan_external b im id

theorem basic_external_iff (rep : Machine.Rep im q) (hf : Machine.Fits b q) (id : Cell) :
    op.action b im = .inl (.external id) ↔
      op = .step ∧ q.fetch = some (Op.builtin.tag, id) :=
  Proofs.basic_external_iff rep hf id

theorem basic_external (rep : Machine.Rep im q) (hf : Machine.Fits b q)
    {id : Cell} (pick : op.action b im = .inl (.external id)) :
    op = .step ∧ op.source b env q = .inl (Machine.dispatch b env q .builtin id) :=
  Proofs.basic_external rep hf pick

/-- The physical outcome supplies a resident state that can start the next operation. -/
theorem basic_sound (h : Resident b mi im q) (hn : env.need = Machine.space mi.pages permit)
    (pick : op.action b im = .inl p) (eff : Effect P ma mi im p out im' st)
    (matched : Matches mi.pages permit p st) :
    ∃ t, op.source b env q = .inl (.done (t, st)) ∧ Resident b out im' t ∧
      out.pages = max mi.pages (pagesFor t.size) :=
  Proofs.basic_sound h hn pick eff matched

theorem basic_complete (h : Resident b mi im q) (hb : b.valid)
    (hn : env.need = Machine.space mi.pages permit) (alloc : Allocator P ma mi permit)
    (pick : op.action b im = .inl p) (ordinary : ∀ id, p ≠ .external id)
    (src : op.source b env q = .inl (.done (q', st))) :
    ∃ out im', Effect P ma mi im p out im' st ∧ Resident b out im' q' ∧
      out.pages = max mi.pages (pagesFor q'.size) :=
  Proofs.basic_complete h hb hn alloc pick ordinary src

theorem basic_allocator (h : Resident b mi im q) (hb : b.valid)
    (pick : op.action b im = .inl p) (eff : Effect P ma mi im p out im' st) :
    ∃ permit, Allocator P ma mi permit ∧ Matches mi.pages permit p st :=
  Proofs.basic_allocator h hb pick eff

theorem basic_matches {o : GrowKind → Nat → Nat → Nat → Bool}
    (h : Resident b mi im q) (hb : b.valid) (alloc : Allocator (.deterministic o) ma mi permit)
    (pick : op.action b im = .inl p) (eff : Effect (.deterministic o) ma mi im p out im' st) :
    Matches mi.pages permit p st :=
  Proofs.basic_matches h hb alloc pick eff

/-- The permit may differ across steps or outcomes at a nondeterministic growth point. -/
theorem basic_effect_iff (h : Resident b mi im q) (hb : b.valid)
    (pick : op.action b im = .inl p) (ordinary : ∀ id, p ≠ .external id) :
    (∃ permit, Allocator P ma mi permit ∧
        op.source b { env with need := Machine.space mi.pages permit } q = .inl (.done (q', st))) ↔
    ∃ out im', Effect P ma mi im p out im' st ∧ Resident b out im' q' ∧
      out.pages = max mi.pages (pagesFor q'.size) :=
  Proofs.basic_effect_iff h hb pick ordinary

/-- A deterministic oracle and the declared maximum fix the source allocation policy. -/
theorem basic_deterministic_iff {o : GrowKind → Nat → Nat → Nat → Bool}
    (h : Resident b mi im q) (hb : b.valid)
    (hn : env.need = Machine.space mi.pages (oraclePermit o ma mi))
    (pick : op.action b im = .inl p) (ordinary : ∀ id, p ≠ .external id) :
    op.source b env q = .inl (.done (q', st)) ↔
    ∃ out im', Effect (.deterministic o) ma mi im p out im' st ∧ Resident b out im' q' ∧
      out.pages = max mi.pages (pagesFor q'.size) :=
  Proofs.basic_deterministic_iff h hb hn pick ordinary

end Silmaril.Wasm.Execution.ForthEngine.Step
