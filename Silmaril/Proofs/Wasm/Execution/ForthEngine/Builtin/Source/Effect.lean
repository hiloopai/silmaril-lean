module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Source.Slice

/-! Finite outcomes from the list machine and the resident image. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table} {ready : Bool}
  {q q' : Machine.State} {pages : Nat} {r : Result}

private theorem planId {id : Cell} (cmd : Step.Cmd) (h : cmd.plan im [] = .external id) :
    selector im = id := by
  induction cmd with
  | done _ | commit _ _ => cases h
  | external => exact Step.Plan.external.inj h
  | test op x y yes no l r =>
    simp only [Step.Cmd.plan] at h
    split at h
    · exact l h
    · exact r h

theorem external {id : Cell} (ext : Step.stepPlan b im = .external id) :
    selector im = id ∧ (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat := by
  unfold Step.stepPlan at ext
  split at ext
  · rename_i valid
    split at ext
    · exact ⟨planId _ ext, valid⟩
    · cases ext
  · cases ext

theorem effect (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (run : Executes P host s f ma mi b ws ready q (selector im) t g q' pages r) :
    Effect P host s f ma mi im b ws ready t g r := by
  obtain ⟨out, signal, reserve, hs, rfl⟩ := run
  obtain ⟨decision, hd, rfl⟩ := backward reserve
  rw [(forward hb hd).2] at hs
  have hc : check P ma mi im b ws ready decision := by simpa [check, h.spNat hf] using hd
  cases decision with
  | stop st =>
    cases hs
    exact .stop hc
  | call d next =>
    have hp := (granted hd).1
    cases hs with
    | values ret ar =>
      cases ret with
      | @values _ u _ _ _ ys mem run write =>
        have len : ys.length = d.sig.outputs := by simpa [request] using ar
        rw [written_eq h hp len] at write
        obtain ⟨a, addr, provider, frame⟩ := run
        rw [← args h hp] at provider
        exact .call hc addr (.values provider frame len write)
    | trap ret =>
      cases ret with
      | trap run =>
        obtain ⟨a, addr, provider, frame⟩ := run
        rw [← args h hp] at provider
        exact .call hc addr (.trap provider frame)
    | thrown ret =>
      cases ret with
      | thrown run =>
        obtain ⟨a, addr, provider, frame⟩ := run
        rw [← args h hp] at provider
        exact .call hc addr (.thrown provider frame)

theorem executes (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (he : Effect P host s f ma mi im b ws ready t g r) :
    ∃ q' pages, Executes P host s f ma mi b ws ready q (selector im) t g q' pages r := by
  have toDecision {decision} (hc : check P ma mi im b ws ready decision) :
      Preflight P ma mi b.data.toNat q.data.length (lookup ws ready (selector im)) decision := by
    simpa [check, h.spNat hf] using hc
  cases he with
  | @stop st hc =>
    obtain ⟨reserve, eq⟩ := forward hb (toDecision hc)
    refine ⟨q, (Machine.Action.done (q, st)).pagesAfter mi.pages, _, .status st, reserve, ?_, rfl⟩
    rw [eq]
    exact .local (q, st)
  | @call d next a _ _ _ hc addr invoke =>
    have hd := toDecision hc
    have hp := (granted hd).1
    obtain ⟨reserve, eq⟩ := forward hb hd
    let req := request q (selector im) d.sig
    let size := (Machine.Action.external req).pagesAfter mi.pages
    have returned {u raw} (run : Invoke.Returns P host (s.setMem ma next) im a d.sig u raw)
        (frame : Words.Preserves f.module (s.setMem ma next) u) :
        returns P host (s.setMem ma next) f req.id req.args u raw := by
      refine ⟨a, addr, ?_, frame⟩
      rw [show req.args.map Val.i32 = Invoke.args im d.sig from (args h hp).symm]
      exact run
    cases invoke with
    | @values u ys mm run frame len write =>
      refine ⟨Machine.commit q req ys.reverse, size, _, .status .ok, reserve, ?_, rfl⟩
      rw [eq]
      have written' := (written_eq (id := selector im) h hp len next).trans write
      exact .values (.values (returned run frame) written') (List.length_reverse.trans len)
    | trap run frame =>
      refine ⟨q, size, _, .trap, reserve, ?_, rfl⟩
      rw [eq]
      exact .trap (.trap (returned run frame))
    | @thrown u e run frame =>
      refine ⟨q, size, _, .thrown e, reserve, ?_, rfl⟩
      rw [eq]
      exact .thrown (.thrown (returned run frame))

theorem failed {id : Cell} (run : Executes P host s f ma mi b ws ready q id t g q' pages r)
    (h : r ≠ .values [.i32 0]) : q' = q ∧ g = f ∧ (∀ vs, r = .values vs → t = s) := by
  obtain ⟨out, sig, _, hs, rfl⟩ := run
  unfold Machine.dispatch at hs
  cases pre : Machine.preflight b (env ws ready mi out) q id <;> simp only [pre] at hs
  · cases hs
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · cases hs with
    | values _ _ => exact (h rfl).elim
    | trap p => cases p; simp [result]
    | thrown p => cases p; simp [result]

theorem transition_iff {id : Cell} (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (ext : Step.stepPlan b im = .external id) :
    Executes P host s f ma mi b ws ready q id t g q' pages r ↔
      ∃ out sig, Step.Reserve P ma mi (requested b ws ready q id) out ∧
        Machine.Transition b (fun _ => arity ws ready) (Provider P host ma (out.getD mi) q)
          (fun _ => out.isSome) ⟨q, mi.pages, (s, f)⟩ ⟨q', pages, (t, g)⟩ sig ∧
        result sig = r := by
  have agrees (out : Option MemInst) : Machine.openStep b (env ws ready mi out) q =
      Machine.dispatch b (env ws ready mi out) q .builtin id := by
    have ha := Machine.stepPlan_agrees (env := env ws ready mi out) h hf
    rw [ext] at ha
    exact ha
  unfold Executes
  simp only [← agrees]
  rfl

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs
