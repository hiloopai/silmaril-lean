module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Thms

/-! Lift agreement of selected plans to the exact allocated pages and live cells. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics
open ForthEngine.Memory (pagesFor)

variable {b : Bounds} {P : Profile} {ma : Nat} {mi out : MemInst} {im im' : Image}
  {q q' : Machine.State} {env : Machine.Env} {a : Machine.Action} {permit : Nat → Bool}
  {p : Plan} {st : Status} {cmd : Cmd} {args : List Cell} {op : Basic}

private theorem granted_eq (hn : env.need = Machine.space mi.pages permit) (need : Option Cell) :
    Machine.granted env need = accepted mi.pages permit need := by
  cases need <;> simp [Machine.granted, accepted, hn]

private theorem granted_pages {need : Option Cell} {mid : MemInst} (hp : 1 ≤ mi.pages)
    (g : Reserve P ma mi need (some mid)) : mid.pages = max mi.pages (pagesFor (Machine.demand need)) := by
  cases need with
  | none => cases g; exact (Nat.max_eq_left hp).symm
  | some i => exact Room.Grant.pages g

theorem effect_sound (h : Resident b mi im q) (hn : env.need = Machine.space mi.pages permit)
    (ag : Machine.Agrees b env im q p a) (eff : Effect P ma mi im p out im' st)
    (matched : Matches mi.pages permit p st) :
    ∃ t, a = .done (t, st) ∧ Machine.Rep im' t ∧ out.pages = max mi.pages (pagesFor t.size) := by
  cases eff with
  | done st => exact ⟨q, ag, h.state, (Nat.max_eq_left h.space).symm⟩
  | @fail need ws g =>
    have no : accepted mi.pages permit need = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      cases matched.mpr yes
    exact ⟨q, ag.refused ((granted_eq hn need).trans no), h.state, (Nat.max_eq_left h.space).symm⟩
  | @commit need ws mid out g writes =>
    obtain ⟨t, done, rep, size⟩ := ag.accepted ((granted_eq hn need).trans (matched.mp rfl))
    refine ⟨t, done, rep, ?_⟩
    rw [(writeMem_rep (reserve_rep h.memory g) writes).2.1, granted_pages h.memory.positive g]
    exact (Machine.pagesAfter_commit h.space size).symm

theorem effect_complete (h : Resident b mi im q) (hn : env.need = Machine.space mi.pages permit)
    (alloc : Allocator P ma mi permit) (safe : cmd.safe im args mi.pages)
    (ordinary : ∀ id, cmd.plan im args ≠ .external id)
    (ag : Machine.Agrees b env im q (cmd.plan im args) (.done (q', st))) :
    ∃ out im', Effect P ma mi im (cmd.plan im args) out im' st ∧
      Machine.Rep im' q' ∧ out.pages = max mi.pages (pagesFor q'.size) := by
  obtain ⟨out, im', status, eff, matched⟩ := effect_exists h.memory alloc safe ordinary
  obtain ⟨t, done, rep, pages⟩ := effect_sound h hn ag eff matched
  cases done
  exact ⟨out, im', eff, rep, pages⟩

theorem basic_query (rep : Machine.Rep im q) (hf : Machine.Fits b q) (v : Val) :
    op.action b im = .inr v ↔ op.source b env q = .inr v := by
  cases op <;> simp only [Basic.action, Basic.source, reduceCtorEq, Sum.inr.injEq]
  case pc => rw [rep.pc]
  case depth => rw [rep.sp]
  case peek i =>
    have eq : peekValue im i = Machine.peek q i := Machine.peek_agrees rep hf i
    rw [eq]

theorem basic_agrees (rep : Machine.Rep im q) (hf : Machine.Fits b q)
    (pick : op.action b im = .inl p) :
    ∃ a, op.source b env q = .inl a ∧ Machine.Agrees b env im q p a := by
  cases op <;> cases pick
  case reset => exact ⟨_, rfl, Machine.reset_agrees⟩
  case append w => exact ⟨_, rfl, Machine.append_agrees rep hf w⟩
  case push x => exact ⟨_, rfl, Machine.push_agrees rep hf x⟩
  case enter x => exact ⟨_, rfl, Machine.enter_agrees rep hf x⟩
  case step => exact ⟨_, rfl, Machine.stepPlan_agrees rep hf⟩

theorem basic_fits (hf : Machine.Fits b q) (done : op.source b env q = .inl (.done (q', st))) :
    Machine.Fits b q' := by
  cases op <;> simp only [Basic.source, Sum.inl.injEq, reduceCtorEq, Machine.Action.done.injEq] at done
  case reset => cases done; exact Machine.reset_fits
  case append w => simpa only [done] using Machine.append_fits (env := env) hf w
  case push x => simpa only [done] using Machine.push_fits (env := env) hf x
  case enter x => simpa only [done] using Machine.enter_fits hf x
  case step =>
    have ok := Machine.openStep_valid (env := env) hf
    rw [done] at ok
    exact ok.1

theorem basic_safe (live : Live im mi.pages) (hb : b.valid) (pick : op.action b im = .inl p) :
    ∃ c : Cmd, c.plan im op.args = p ∧ c.safe im op.args mi.pages := by
  cases op <;> cases pick
  case reset => exact ⟨_, rfl, reset_safe im mi.pages⟩
  case append w => exact ⟨_, rfl, append_safe hb w.1 w.2⟩
  case push x => exact ⟨_, rfl, push_safe hb x⟩
  case enter x => exact ⟨_, rfl, enter_safe im mi.pages x⟩
  case step => exact ⟨_, stepCmd_plan b im, step_safe live hb⟩

private theorem instruction_external {o : Op} {id : Cell}
    (h : (instruction b o).plan im [] = .external id) :
    o = .builtin ∧ im (.slot .imm (im (.hdr .pc))) = id := by
  cases o <;>
    simp [instruction, pushCell, require, target, binary, flag, quotient, reduce, replaceTop,
      duplicatePair, Cmd.plan, ite_eq_iff] at h
  exact ⟨rfl, h⟩

theorem stepPlan_external (b : Bounds) (im : Image) (id : Cell) :
    stepPlan b im = .external id ↔
      (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat ∧
      im (.slot .op (im (.hdr .pc))) = Op.builtin.tag ∧
      im (.slot .imm (im (.hdr .pc))) = id := by
  unfold stepPlan
  constructor
  · intro h
    split at h
    next within =>
      cases dec : Op.decode (im (.slot .op (im (.hdr .pc)))) <;> rw [dec] at h
      · cases h
      · obtain ⟨rfl, arg⟩ := instruction_external h
        exact ⟨within, ((Op.decode_eq_some_iff ..).mp dec).symm, arg⟩
    next => cases h
  · rintro ⟨within, tag, arg⟩
    rw [ite_eq_left within, tag, Op.decode_tag]
    exact congrArg Plan.external arg

theorem basic_external_iff (rep : Machine.Rep im q) (hf : Machine.Fits b q) (id : Cell) :
    op.action b im = .inl (.external id) ↔
      op = .step ∧ q.fetch = some (Op.builtin.tag, id) := by
  cases op <;>
    simp [Basic.action, resetCmd, pushCmd, pushCell, appendCmd, enterCmd, target, Cmd.plan,
      ite_eq_iff]
  rw [stepPlan_external, rep.lenNat hf, rep.pc]
  by_cases within : q.pc.toNat < q.code.length
  · have code := rep.code q.pc.toNat within
    simp only [Machine.index, BitVec.ofNat_toNat] at code
    simp [within, Machine.State.fetch, ← code]
  · simp [within, Machine.State.fetch]

theorem basic_external (rep : Machine.Rep im q) (hf : Machine.Fits b q)
    {id : Cell} (pick : op.action b im = .inl (.external id)) :
    op = .step ∧ op.source b env q = .inl (Machine.dispatch b env q .builtin id) := by
  obtain ⟨rfl, fetch⟩ := (basic_external_iff rep hf id).mp pick
  exact ⟨rfl, congrArg Sum.inl (Machine.openStep_fetch fetch)⟩

theorem basic_sound (h : Resident b mi im q) (hn : env.need = Machine.space mi.pages permit)
    (pick : op.action b im = .inl p) (eff : Effect P ma mi im p out im' st)
    (matched : Matches mi.pages permit p st) :
    ∃ t, op.source b env q = .inl (.done (t, st)) ∧ Resident b out im' t ∧
      out.pages = max mi.pages (pagesFor t.size) := by
  obtain ⟨a, src, ag⟩ := basic_agrees (env := env) h.state h.fits pick
  obtain ⟨t, done, rep, pages⟩ := effect_sound h hn ag eff matched
  rw [done] at src
  exact ⟨t, src, ⟨effect_rep h.memory eff, rep, basic_fits h.fits src,
    pages.symm ▸ Nat.le_max_right ..⟩, pages⟩

theorem basic_complete (h : Resident b mi im q) (hb : b.valid)
    (hn : env.need = Machine.space mi.pages permit) (alloc : Allocator P ma mi permit)
    (pick : op.action b im = .inl p) (ordinary : ∀ id, p ≠ .external id)
    (src : op.source b env q = .inl (.done (q', st))) :
    ∃ out im', Effect P ma mi im p out im' st ∧ Resident b out im' q' ∧
      out.pages = max mi.pages (pagesFor q'.size) := by
  obtain ⟨c, rfl, safe⟩ := basic_safe ((h.state.live_iff h.fits _).mpr h.space) hb pick
  obtain ⟨out, im', status, eff, matched⟩ := effect_exists h.memory alloc safe ordinary
  obtain ⟨t, done, rep, pages⟩ := basic_sound h hn pick eff matched
  cases done.symm.trans src
  exact ⟨out, im', eff, rep, pages⟩

theorem basic_allocator (h : Resident b mi im q) (hb : b.valid)
    (pick : op.action b im = .inl p) (eff : Effect P ma mi im p out im' st) :
    ∃ permit, Allocator P ma mi permit ∧ Matches mi.pages permit p st := by
  obtain ⟨c, rfl, safe⟩ := basic_safe ((h.state.live_iff h.fits _).mpr h.space) hb pick
  exact effect_allocator h.memory safe eff

theorem basic_matches {o : GrowKind → Nat → Nat → Nat → Bool}
    (h : Resident b mi im q) (hb : b.valid) (alloc : Allocator (.deterministic o) ma mi permit)
    (pick : op.action b im = .inl p) (eff : Effect (.deterministic o) ma mi im p out im' st) :
    Matches mi.pages permit p st := by
  obtain ⟨c, rfl, safe⟩ := basic_safe ((h.state.live_iff h.fits _).mpr h.space) hb pick
  exact effect_matches h.memory alloc safe eff

theorem basic_effect_iff (h : Resident b mi im q) (hb : b.valid)
    (pick : op.action b im = .inl p) (ordinary : ∀ id, p ≠ .external id) :
    (∃ permit, Allocator P ma mi permit ∧
        op.source b { env with need := Machine.space mi.pages permit } q = .inl (.done (q', st))) ↔
    ∃ out im', Effect P ma mi im p out im' st ∧ Resident b out im' q' ∧
      out.pages = max mi.pages (pagesFor q'.size) := by
  constructor
  · rintro ⟨permit, alloc, src⟩
    exact basic_complete h hb rfl alloc pick ordinary src
  · rintro ⟨out, im', eff, post, _⟩
    obtain ⟨permit, alloc, matched⟩ := basic_allocator h hb pick eff
    obtain ⟨t, src, rep, _⟩ := basic_sound (env := { env with need := Machine.space mi.pages permit })
      h rfl pick eff matched
    exact ⟨permit, alloc, (rep.state.unique post.state rep.fits post.fits) ▸ src⟩

theorem basic_deterministic_iff {o : GrowKind → Nat → Nat → Nat → Bool}
    (h : Resident b mi im q) (hb : b.valid)
    (hn : env.need = Machine.space mi.pages (oraclePermit o ma mi))
    (pick : op.action b im = .inl p) (ordinary : ∀ id, p ≠ .external id) :
    op.source b env q = .inl (.done (q', st)) ↔
    ∃ out im', Effect (.deterministic o) ma mi im p out im' st ∧ Resident b out im' q' ∧
      out.pages = max mi.pages (pagesFor q'.size) := by
  have alloc := allocator_oracle o ma h.memory.mem32
  refine ⟨basic_complete h hb hn alloc pick ordinary, ?_⟩
  rintro ⟨out, im', eff, post, _⟩
  obtain ⟨t, src, rep, _⟩ := basic_sound h hn pick eff (basic_matches h hb alloc pick eff)
  exact (rep.state.unique post.state rep.fits post.fits) ▸ src

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
