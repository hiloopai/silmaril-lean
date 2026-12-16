module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Allocation
public import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Inspect
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Memory
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Allocation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Command

/-! # Realization of resident commands in Core -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

section MemoryEffects

open Core Numerics

variable {P : Profile} {ma : Nat} {mi mid out : MemInst} {im im' : Image}
  {plan : Plan} {st : Status} {need : Option Cell} {ws : List (Loc × Cell)}

/-- Allocating pages leaves the represented image unchanged. -/
theorem reserve_rep (hr : Memory.Rep mi im) (gr : Reserve P ma mi need (some mid)) :
    Memory.Rep mid im :=
  Proofs.reserve_rep hr gr

/-- A grant uses exactly enough pages to cover the requested slot
without shrinking the old allocation. -/
theorem reserve_pages (gr : Reserve P ma mi need (some mid)) :
    mid.pages = max mi.pages ((need.map Room.required).getD 0) :=
  Proofs.reserve_pages gr

/-- An ordered sequence of physical writes realizes the image updates in
order. Writes alone change neither the memory type nor its size. -/
theorem writeMem_rep (hr : Memory.Rep mi im) (he : writeMem mi ws = some out) :
    Memory.Rep out (applyWrites im ws) ∧ out.pages = mi.pages ∧ out.type = mi.type :=
  Proofs.writeMem_rep hr he

theorem writeMem_exists (hr : Memory.Rep mi im) (fit : ∀ w ∈ ws, w.1.fits mi.pages) :
    ∃ out, writeMem mi ws = some out :=
  Proofs.writeMem_exists hr fit

/-- The cell representation is preserved by every permitted ordinary
engine effect, including refusal. -/
theorem effect_rep (hr : Memory.Rep mi im) (h : Effect P ma mi im plan out im' st) :
    Memory.Rep out im' :=
  Proofs.effect_rep hr h

theorem effect_pages (hr : Memory.Rep mi im) (h : Effect P ma mi im plan out im' st) :
    mi.pages ≤ out.pages :=
  Proofs.effect_pages hr h

/-- Core growth can update the type minimum but preserves the declared maximum. -/
theorem effect_max (hr : Memory.Rep mi im) (h : Effect P ma mi im plan out im' st) :
    out.type.limits.max = mi.type.limits.max :=
  Proofs.effect_max hr h

/-- Every safe ordinary command has a memory outcome. If space cannot
be granted, the outcome is a refusal. -/
theorem effect_total (P : Profile) (ma : Nat) {cmd : Cmd} {args : List Cell}
    (hr : Memory.Rep mi im) (safe : cmd.safe im args mi.pages)
    (ordinary : ∀ id, cmd.plan im args ≠ .external id) :
    ∃ out next st, Effect P ma mi im (cmd.plan im args) out next st :=
  Proofs.effect_total P ma hr safe ordinary

/-- A fixed deterministic allocation policy determines the complete
ordinary effect, including any returned refusal. -/
theorem effect_unique {o : GrowKind → Nat → Nat → Nat → Bool} {mem : MemInst}
    {next : Image} {status : Status} (h : Effect (.deterministic o) ma mi im plan out im' st)
    (k : Effect (.deterministic o) ma mi im plan mem next status) :
    out = mem ∧ im' = next ∧ st = status :=
  Proofs.effect_unique h k

end MemoryEffects

section Allocation

open Core Numerics

variable {P : Profile} {ma : Nat} {mi out : MemInst} {im next : Image} {permit : Nat → Bool}
  {cmd : Cmd} {args : List Cell} {need : Option Cell} {ws : List (Loc × Cell)} {st : Status}

/-- The declared maximum and the oracle together determine a valid allocation policy. -/
theorem allocator_oracle (o : GrowKind → Nat → Nat → Nat → Bool) (ma : Nat)
    (h32 : mi.type.address = .i32) :
    Allocator (.deterministic o) ma mi (oraclePermit o ma mi) :=
  Proofs.allocator_oracle o ma h32

/-- Each allowed outcome extends to a policy for all slot requests at this memory. -/
theorem allocator_of_grant {i : Cell} {granted : Option MemInst}
    (h32 : mi.type.address = .i32) (hi : i < maxSlots) (g : Room.Grant P ma mi i granted) :
    ∃ permit, Allocator P ma mi permit ∧
      granted.isSome = Machine.space mi.pages permit (i.toNat + 1) :=
  Proofs.allocator_of_grant h32 hi g

theorem allocator_exists (P : Profile) (ma : Nat) (h32 : mi.type.address = .i32) :
    ∃ permit, Allocator P ma mi permit :=
  Proofs.allocator_exists P ma h32

theorem safe_commit (hp : 1 ≤ mi.pages)
    (safe : cmd.safe im args mi.pages) (e : cmd.plan im args = .commit need ws) :
    (∀ i, need = some i → i < maxSlots) ∧
    ∀ w ∈ ws, w.1.fits (max mi.pages ((need.map Room.required).getD 0)) :=
  Proofs.safe_commit hp safe e

/-- Safe commits have a physical outcome matching the chosen allocation decision. -/
theorem commit_effect (hr : Memory.Rep mi im) (alloc : Allocator P ma mi permit)
    (safe : cmd.safe im args mi.pages) (e : cmd.plan im args = .commit need ws) :
    ∃ out next st, Effect P ma mi im (.commit need ws) out next st ∧
      (st = .ok ↔ accepted mi.pages permit need = true) :=
  Proofs.commit_effect hr alloc safe e

theorem effect_exists (hr : Memory.Rep mi im) (alloc : Allocator P ma mi permit)
    (safe : cmd.safe im args mi.pages) (ordinary : ∀ id, cmd.plan im args ≠ .external id) :
    ∃ out next st, Effect P ma mi im (cmd.plan im args) out next st ∧
      Matches mi.pages permit (cmd.plan im args) st :=
  Proofs.effect_exists hr alloc safe ordinary

/-- Conversely, any ordinary effect can be matched, including under nondeterministic growth. -/
theorem effect_allocator (hr : Memory.Rep mi im) (safe : cmd.safe im args mi.pages)
    (h : Effect P ma mi im (cmd.plan im args) out next st) :
    ∃ permit, Allocator P ma mi permit ∧ Matches mi.pages permit (cmd.plan im args) st :=
  Proofs.effect_allocator hr safe h

/-- Under deterministic growth, every admissible policy matches every ordinary effect. -/
theorem effect_matches {o : GrowKind → Nat → Nat → Nat → Bool}
    (hr : Memory.Rep mi im) (alloc : Allocator (.deterministic o) ma mi permit)
    (safe : cmd.safe im args mi.pages)
    (h : Effect (.deterministic o) ma mi im (cmd.plan im args) out next st) :
    Matches mi.pages permit (cmd.plan im args) st :=
  Proofs.effect_matches hr alloc safe h

end Allocation

/-! ## Read-only inspection -/

section Inspect

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {i : Cell}

theorem depth_eval (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im) :
    EvalExpr P host s f depthBody s f [.i32 (im (.hdr .sp))] :=
  Proofs.depth_eval hm hr

theorem pc_eval (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im) :
    EvalExpr P host s f pcBody s f [.i32 (im (.hdr .pc))] :=
  Proofs.pc_eval hm hr

/-- Index zero selects the top of the stack. Successful cells are zero-extended. -/
theorem peek_eval (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (ha : f.locals.take 1 = [some (.i32 i)]) :
    EvalExpr P host s f peekBody s f [.i64 (peekValue im i)] :=
  Proofs.peek_eval hm hr live ha

/-- No successful i32 cell shares the signed i64 refusal value. -/
theorem peek_refused_iff (im : Image) (i : Cell) :
    peekValue im i = -1 ↔ (im (.hdr .sp)).toNat ≤ i.toNat :=
  Proofs.peek_refused_iff im i

end Inspect

section Bodies

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {f g : Frame} {r : Result} {ext : Expr} {im : Image} {ma : Nat}
  {mi : MemInst} {args : List Cell}

/-- Realize any permitted effect of the selected leaf. Only the external
leaf requires a separate reduction of the supplied adapter. -/
theorem cmd_steps {cmd : Cmd}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : cmd.safe im args mi.pages)
    (h : Denotes P host s f ma mi im ext (cmd.plan im args) t g r) :
    Steps P host ⟨s, f, expression (cmd.emit ext)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.cmd_steps hm hr ha safe h

/-- Reduction of the entire instruction interpreter, including fetch,
opcode lookup, stack and target checks, allocation and writes. -/
theorem step_steps {b : Bounds}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (hb : b.valid)
    (h : Denotes P host s f ma mi im ext (stepPlan b im) t g r) :
    Steps P host ⟨s, f, expression (stepBody b ext)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.step_steps hm hr live hb h

theorem basic_steps {cmd : Basic} {b : Bounds}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (hb : b.valid)
    (ha : f.locals.take cmd.args.length = cmd.args.map (fun x => some (Val.i32 x)))
    (h : cmd.denotes b P host s f ma mi im ext t g r) :
    Steps P host ⟨s, f, expression (cmd.body b ext)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.basic_steps hm hr live hb ha h

end Bodies

end Silmaril.Wasm.Execution.ForthEngine.Step
