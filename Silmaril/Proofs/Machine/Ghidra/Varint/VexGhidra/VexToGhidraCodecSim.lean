module

public import Silmaril.Machine.Ghidra.Varint.Short.Thms
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraCodecExpr
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexCodec
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.CodecGvgCheck

/-! # Statement, block, and whole-program VEX → Ghidra codec preservation & concrete round-trips

Proves:
- `lowerStmtsC_sim` (statement-list preservation in `.withMemory` mode)
- `vexBlockToGhidraCodecPacket_sim` (INTERNAL single-block lemma; whole-program invariants
  such as entry/branch disjointness from internal split-RET PCs are enforced only by
  `vexToGhidraCodecPackets`)
- `vexToGhidraCodecPackets_execute_sim` & `vexToGhidraCodecPackets_preserves_ok`
  (source-success preservation for whole-program `vexToGhidraCodecPackets`)
- Concrete exact-IR checked bidirectional & round-trip theorems for the pinned SQLite codec
  fixtures (`Fixture.vexCodecShortBlocks`, `Codec.code`):
  `V → G`, `V → G → V`, `G → V` (preservation + reflection across all 194 instructions),
  and `G → V → G` (exact single-instruction `IMark` preservation + semantic preservation
  across all 194 instructions, specialized to short `put`/`get`).
-/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.VexToGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture

/-! ## Helper invariants for `lowerStmtsC_sim` -/

private theorem vexEmitCRel_to_guestRel {e : EmitC} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Codec.Scratch}
    (h : VexEmitCRel e g env sc) (hpemp : e.pending.isEmpty = true) :
    CodecGuestRel sc.regs g := by
  have hevFl : Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 =
      .ok ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ := by
    have hp := h.pendingRel
    unfold PendingCC.isEmpty at hpemp
    cases ho : e.pending.op <;> cases hd1 : e.pending.dep1 <;> cases hd2 : e.pending.dep2 <;> simp_all
  exact ⟨h.rdi_eq.symm, h.rsi_eq.symm, h.rsp_eq.symm, h.rax_eq.symm, h.rcx_eq.symm, h.rdx_eq.symm,
    h.r8_eq.symm, h.r9_eq.symm,
    h.rdi_eq ▸ h.rdi_lt, h.rsi_eq ▸ h.rsi_lt, h.rsp_eq ▸ h.rsp_lt, h.rax_eq ▸ h.rax_lt,
    h.rcx_eq ▸ h.rcx_lt, h.rdx_eq ▸ h.rdx_lt, h.r8_eq ▸ h.r8_lt, h.r9_eq ▸ h.r9_lt,
    h.cf_lt, h.of_lt, h.sf_lt, h.pf_lt, h.zf_lt, h.ccBounds, hevFl⟩

private theorem tmps_find_none_of_relC {e : EmitC} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Codec.Scratch}
    (h : VexEmitCRel e g env sc) (id : Nat) (hf : (e.tmps.find? (·.1 == id)).isSome = false) :
    (env.find? (·.1 == id)).isSome = false := by
  have ht := h.tmpsRel id
  cases hfind : e.tmps.find? (·.1 == id) with
  | none => rw [hfind] at ht; exact ht
  | some _ => simp [hfind] at hf

private theorem codecRegOfPut64_sim {offset v : Nat} {reg : Codec.Varnode}
    {e : EmitC} {g g' : Vex.Guest} {env : Vex.TempEnv} {sc : Codec.Scratch}
    (hrel : VexEmitCRel e g env sc)
    (hv : v < Vex.bitMod 64)
    (hreg : codecRegOfPut64 offset = .ok reg)
    (hwr : g.write offset 64 v = .ok g') :
    ∃ sc', reg.size = 8 ∧ sc.write reg v = .ok sc' ∧
      VexEmitCRel e g' env sc' := by
  unfold codecRegOfPut64 at hreg
  unfold Vex.Guest.write at hwr
  have hneqRsp : (offset == Vex.offRSP) = false := by
    by_cases h1 : offset == Vex.offRAX
    · have : offset = Vex.offRAX := by simpa using h1
      subst this; rfl
    by_cases h2 : offset == Vex.offRCX
    · have : offset = Vex.offRCX := by simpa using h2
      subst this; rfl
    by_cases h3 : offset == Vex.offRDX
    · have : offset = Vex.offRDX := by simpa using h3
      subst this; rfl
    by_cases h4 : offset == Vex.offRSI
    · have : offset = Vex.offRSI := by simpa using h4
      subst this; rfl
    by_cases h5 : offset == Vex.offRDI
    · have : offset = Vex.offRDI := by simpa using h5
      subst this; rfl
    by_cases h6 : offset == Vex.offR8
    · have : offset = Vex.offR8 := by simpa using h6
      subst this; rfl
    by_cases h7 : offset == Vex.offR9
    · have : offset = Vex.offR9 := by simpa using h7
      subst this; rfl
    simp [h1, h2, h3, h4, h5, h6, h7] at hreg
  simp only [hneqRsp, Bool.false_eq_true, ↓reduceIte, show (64 != 64) = false from rfl] at hwr
  have hReadU : ∀ (r' : Codec.Regs) (off sz : Nat),
      (Codec.Scratch.mk r' sc.temps).read (.u off sz) = sc.read (.u off sz) := fun _ _ _ => rfl
  by_cases h1 : offset == Vex.offRAX
  · simp only [h1, ↓reduceIte, Except.ok.injEq] at hreg hwr; subst hreg; subst hwr
    exact ⟨{ sc with regs.rax := v }, rfl, rfl,
      ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, rfl, hrel.rcx_eq,
       hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq, hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hv, hrel.rcx_lt,
       hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hreg hwr
  by_cases h2 : offset == Vex.offRCX
  · simp only [h2, ↓reduceIte, Except.ok.injEq] at hreg hwr; subst hreg; subst hwr
    exact ⟨{ sc with regs.rcx := v }, rfl, rfl,
      ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, rfl,
       hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq, hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hv,
       hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hreg hwr
  by_cases h3 : offset == Vex.offRDX
  · simp only [h3, ↓reduceIte, Except.ok.injEq] at hreg hwr; subst hreg; subst hwr
    exact ⟨{ sc with regs.rdx := v }, rfl, rfl,
      ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq,
       rfl, hrel.r8_eq, hrel.r9_eq, hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt,
       hv, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩⟩
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hreg hwr
  by_cases h4 : offset == Vex.offRSI
  · simp only [h4, ↓reduceIte, Except.ok.injEq] at hreg hwr; subst hreg; subst hwr
    exact ⟨{ sc with regs.rsi := v }, rfl, rfl,
      ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, rfl, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq,
       hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq, hrel.rdi_lt, hv, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt,
       hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩⟩
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hreg hwr
  by_cases h5 : offset == Vex.offRDI
  · simp only [h5, ↓reduceIte, Except.ok.injEq] at hreg hwr; subst hreg; subst hwr
    exact ⟨{ sc with regs.rdi := v }, rfl, rfl,
      ⟨hrel.nextU_mod, hrel.tempsBound, rfl, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq,
       hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq, hv, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt,
       hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩⟩
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hreg hwr
  by_cases h6 : offset == Vex.offR8
  · simp only [h6, ↓reduceIte, Except.ok.injEq] at hreg hwr; subst hreg; subst hwr
    exact ⟨{ sc with regs.r8 := v }, rfl, rfl,
      ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq,
       hrel.rdx_eq, rfl, hrel.r9_eq, hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt,
       hrel.rdx_lt, hv, hrel.r9_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩⟩
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hreg hwr
  by_cases h7 : offset == Vex.offR9
  · simp only [h7, ↓reduceIte, Except.ok.injEq] at hreg hwr; subst hreg; subst hwr
    exact ⟨{ sc with regs.r9 := v }, rfl, rfl,
      ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq, hrel.rcx_eq,
       hrel.rdx_eq, hrel.r8_eq, rfl, hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt,
       hrel.rdx_lt, hrel.r8_lt, hv, hrel.cf_lt, hrel.of_lt, hrel.sf_lt, hrel.pf_lt, hrel.zf_lt,
       hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩⟩
  simp [h7] at hreg

/-! ## Statement-list simulation `lowerStmtsC_sim` -/

@[expose] def StmtSimPostC (l : Layout) (e e' : EmitC) (blockEnd nextTarget : Nat)
    (sc : Codec.Scratch) (s0 : State)
    (res : (Vex.Guest × Vex.TempEnv × State) ⊕ Vex.Flow) : Prop :=
  ∃ ops pc' r' s',
    e'.ops = e.ops ++ ops ∧
    (∀ op ∈ ops, match op with | .RETURN _ => False | _ => True) ∧
    Codec.executeOps l blockEnd ops sc s0 = .ok (.next pc' r' s') ∧
    match res with
    | .inl (gf, envf, sf) =>
      sf = s' ∧ pc' = nextTarget ∧ CodecGuestRel r' gf ∧
      (∀ id, (e'.tmps.find? (·.1 == id)).isSome = false → (envf.find? (·.1 == id)).isSome = false)
    | .inr (.next vpc gf sf) =>
      sf = s' ∧ pc' = vpc ∧ CodecGuestRel r' gf
    | .inr (.done _ _) => False

private theorem noRet_append {xs ys : List Codec.Op}
    (hx : ∀ op ∈ xs, match op with | .RETURN _ => False | _ => True)
    (hy : ∀ op ∈ ys, match op with | .RETURN _ => False | _ => True) :
    ∀ op ∈ xs ++ ys, match op with | .RETURN _ => False | _ => True := by
  intro op hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact hx op h1
  · exact hy op h2

theorem lowerStmtsC_sim {l : Layout} {types : List Nat} {blockEnd nextTarget : Nat}
    {stmts : List Vex.Raw.Stmt} {e e' : EmitC}
    {g : Vex.Guest} {env : Vex.TempEnv} {sc : Codec.Scratch} {s0 : State}
    {res : (Vex.Guest × Vex.TempEnv × State) ⊕ Vex.Flow}
    (hrel : VexEmitCRel e g env sc)
    (hlo : lowerStmtsC types blockEnd nextTarget stmts e = .ok e')
    (hex : Vex.execStmts .withMemory l types stmts g env s0 = .ok res) :
    StmtSimPostC l e e' blockEnd nextTarget sc s0 res := by
  induction stmts generalizing e g env sc s0 with
  | nil =>
    simp only [lowerStmtsC, Except.bind, bind] at hlo
    by_cases hpemp : e.pending.isEmpty = true
    · simp only [hpemp, ↓reduceIte] at hlo
      cases hex
      by_cases hnt : (nextTarget == blockEnd) = true
      · have hnt' : nextTarget = blockEnd := by simpa using hnt
        subst nextTarget
        simp only [hnt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hlo
        subst hlo
        exact ⟨[], blockEnd, sc.regs, s0, by simp, (fun _ hm => by cases hm), rfl,
          rfl, rfl, vexEmitCRel_to_guestRel hrel hpemp, fun id h => tmps_find_none_of_relC hrel id h⟩
      · simp only [hnt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hlo
        subst hlo
        exact ⟨[.BRANCH nextTarget], nextTarget, sc.regs, s0, rfl,
          (fun op hm => by simp at hm; subst hm; trivial), rfl,
          rfl, rfl, vexEmitCRel_to_guestRel hrel hpemp, fun id h => tmps_find_none_of_relC hrel id h⟩
    · simp [hpemp, throw, throwThe, MonadExceptOf.throw] at hlo
  | cons st rest ih =>
    cases st with
    | mark addr len delta =>
      simp only [lowerStmtsC] at hlo
      simp only [Vex.execStmts, Except.bind, bind] at hex
      by_cases hbad : (delta != 0 || len == 0 || len > 15 || addr + len ≥ Vex.bitMod 64) = true
      · simp [hbad, throw, throwThe, MonadExceptOf.throw] at hex
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hex
        exact ih hrel hlo hex
    | wrTmp id expr =>
      simp only [lowerStmtsC, Except.bind, bind] at hlo
      simp only [Vex.execStmts, Except.bind, bind] at hex
      cases ht : types[id]? with
      | none => simp [ht, throw, throwThe, MonadExceptOf.throw] at hlo
      | some declW =>
        simp only [ht] at hlo hex
        by_cases hwv : Vex.validWidth declW = true
        · simp only [hwv, ↓reduceIte] at hlo hex
          by_cases hredef : (e.tmps.find? (·.1 == id)).isSome = true
          · simp [hredef, throw, throwThe, MonadExceptOf.throw] at hlo
          simp only [hredef, Bool.false_eq_true, ↓reduceIte] at hlo
          have hredefEnv : (env.find? (·.1 == id)).isSome = false :=
            tmps_find_none_of_relC hrel id (Bool.eq_false_iff.mpr hredef)
          simp only [hredefEnv, Bool.false_eq_true, ↓reduceIte] at hex
          have hStd :
              (do
                let bound := provedUpperBound e.tmps expr
                let (w, v, e1) ← lowerExprC e expr
                unless w == declW do throw (BridgeError.typeMismatch declW w)
                let bytes ← bitsToBytes w
                let (u, e2) := e1.freshU bytes
                let offU := match u with | .u o _ => o | _ => 0
                lowerStmtsC types blockEnd nextTarget rest
                  { (e2.addOp (.unary .COPY u v)) with tmps := (id, .val w offU bound) :: e2.tmps }) = .ok e' →
              StmtSimPostC l e e' blockEnd nextTarget sc s0 res := by
            intro hdo
            cases hev : Vex.evalExpr .withMemory l g env s0 expr with
            | error _ => simp [hev] at hex
            | ok pE =>
              rcases pE with ⟨ew, ev, s1⟩; simp only [hev] at hex
              by_cases hew : (ew == declW) = true
              · have hew' : ew = declW := by simpa using hew
                subst hew'; simp only [beq_self_eq_true, ↓reduceIte] at hex
                cases hle : lowerExprC e expr with
                | error _ => simp [hle, Except.bind, bind] at hdo
                | ok rE =>
                  rcases rE with ⟨w1, v1, e1⟩; simp only [hle, Except.bind, bind] at hdo
                  obtain ⟨sc1, ops1, b1, ho1, ht1, hp1, hbb1, hrun1, hext1, hweq, hsz1, _, hrd1, hlt1⟩ :=
                    lowerExprC_sim expr hrel hle hev
                  subst hweq; simp only [beq_self_eq_true, ↓reduceIte, hbb1] at hdo
                  obtain ⟨sc2, ops2, ho2, ht2, hp2, hrun2, hext2, _, _, hrd2⟩ :=
                    emitUnOpC_sim (e := e1) (uop := .COPY) (bytesOut := b1) (vRes := ev)
                      hext1.mod8 hext1.tempsBound (bitsToBytes_valid hbb1).1 hrd1
                      (by rw [hsz1]; simp [Codec.Unary.widths]) rfl
                  let eStep : EmitC := { (e1.freshU b1).2.addOp (.unary .COPY (e1.freshU b1).1 v1) with
                    tmps := (id, .val w1 e1.nextU (provedUpperBound e.tmps expr)) :: (e1.freshU b1).2.tmps }
                  have hrel1 : VexEmitCRel e1 g env sc1 := hrel.extend hext1 ht1 hp1
                  have hrel2 : VexEmitCRel eStep g ((id, w1, ev) :: env) sc2 := by
                    have hbase := hrel1.extend hext2 ht2 hp2
                    refine ⟨hbase.nextU_mod, hbase.tempsBound, hbase.rdi_eq, hbase.rsi_eq, hbase.rsp_eq,
                      hbase.rax_eq, hbase.rcx_eq, hbase.rdx_eq, hbase.r8_eq, hbase.r9_eq,
                      hbase.rdi_lt, hbase.rsi_lt, hbase.rsp_lt, hbase.rax_lt, hbase.rcx_lt,
                      hbase.rdx_lt, hbase.r8_lt, hbase.r9_lt, hbase.cf_lt, hbase.of_lt, hbase.sf_lt,
                      hbase.pf_lt, hbase.zf_lt, hbase.ccBounds, hbase.pendingRel, ?_⟩
                    intro k
                    by_cases hkid : (id == k) = true
                    · have hEq : id = k := by simpa using hkid
                      subst hEq
                      simp only [eStep, List.find?_cons, beq_self_eq_true]
                      refine ⟨ev, b1, hbb1, by simp [Vex.lookupTemp], hlt1, ?_,
                        by dsimp [EmitC.freshU, EmitC.addOp]; omega, hrd2⟩
                      intro kb hkb
                      exact provedUpperBound_sound_c expr hrel hkb hev
                    · have hne : id ≠ k := fun h => hkid (by simp [h])
                      have hbf : (id == k) = false := beq_false_of_ne hne
                      simp only [eStep, List.find?_cons, hbf]
                      have htk := hbase.tmpsRel k
                      have hluNe : Vex.lookupTemp ((id, w1, ev) :: env) k = Vex.lookupTemp env k := by
                        simp [Vex.lookupTemp, hbf]
                      have hfindNe : (((id, w1, ev) :: env).find? (·.1 == k)).isSome = (env.find? (·.1 == k)).isSome := by
                        simp [hbf]
                      dsimp only [EmitC.freshU]
                      cases hf : e1.tmps.find? (·.1 == k) with
                      | none =>
                        simp only [ht2, hf] at htk; exact htk
                      | some p =>
                        rcases p with ⟨kp, tb⟩
                        simp only [ht2, hf] at htk
                        cases tb with
                        | val tw toff tbd =>
                          obtain ⟨tv, tb', h1, h2, h3, h4, h5, h6⟩ := htk
                          exact ⟨tv, tb', h1, by rw [hluNe]; exact h2, h3, h4, h5, h6⟩
                        | ccOpReg | ccDep1Reg | ccDep2Reg =>
                          exact ⟨htk.1, by rw [hluNe]; exact htk.2⟩
                        | ccNdepReg =>
                          obtain ⟨tv, h2⟩ := htk; exact ⟨tv, by rw [hluNe]; exact h2⟩
                        | staleCCReg =>
                          obtain ⟨tw, tv, h2⟩ := htk; exact ⟨tw, tv, by rw [hluNe]; exact h2⟩
                  obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel2 hdo hex
                  have hrun12 : runMemOpsC l (ops1 ++ ops2) sc s0 = .ok (sc2, s1) := by
                    rw [runMemOpsC_append hrun1]; exact runMemOpsC_of_pure hrun2
                  refine ⟨(ops1 ++ ops2) ++ opsR, pc', r', s', ?_,
                    noRet_append (runMemOpsC_noReturn hrun12) hnrR,
                    by rw [executeOpsC_mem_append hrun12]; exact hexR, hpostR⟩
                  dsimp only [EmitC.freshU, eStep] at hoR ho2 ⊢
                  rw [hoR, ho2, ho1]; simp [List.append_assoc]
              · simp [hew, throw, throwThe, MonadExceptOf.throw] at hex
          -- Dispatch `expr` for `wrTmp`: check the 4 CC marker `.get off 64` cases vs `hStd`
          cases expr with
          | get off gw =>
            by_cases h64 : gw = 64
            · subst h64
              have hCC : ∀ (mk : TmpBinding) (offC : Nat) (val : Nat),
                  off = offC →
                  ((offC = Vex.offCCOp ∧ mk = .ccOpReg ∧ val = g.ccOp ∧ e.pending.isEmpty = true) ∨
                   (offC = Vex.offCCDep1 ∧ mk = .ccDep1Reg ∧ val = g.ccDep1 ∧ e.pending.isEmpty = true) ∨
                   (offC = Vex.offCCDep2 ∧ mk = .ccDep2Reg ∧ val = g.ccDep2 ∧ e.pending.isEmpty = true) ∨
                   (offC = Vex.offCCNdep ∧ mk = .ccNdepReg ∧ val = g.ccNdep)) →
                  declW = 64 →
                  lowerStmtsC types blockEnd nextTarget rest { e with tmps := (id, mk) :: e.tmps } = .ok e' →
                  StmtSimPostC l e e' blockEnd nextTarget sc s0 res := by
                intro mk offC val hoff hcase hdw hrest
                subst hoff; subst hdw
                have hread : g.read off 64 = .ok val := by
                  rcases hcase with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl⟩ <;>
                    rfl
                simp only [Vex.evalExpr, hread, Except.bind, bind, pure, Except.pure, beq_self_eq_true, ↓reduceIte] at hex
                have hrel' : VexEmitCRel { e with tmps := (id, mk) :: e.tmps } g ((id, 64, val) :: env) sc := by
                  refine ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq,
                    hrel.rax_eq, hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq,
                    hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt, hrel.rax_lt, hrel.rcx_lt,
                    hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt, hrel.sf_lt,
                    hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.pendingRel, ?_⟩
                  intro k
                  by_cases hkid : (id == k) = true
                  · have hEq : id = k := by simpa using hkid
                    subst hEq; simp only [List.find?_cons, beq_self_eq_true]
                    rcases hcase with ⟨_, rfl, rfl, hp⟩ | ⟨_, rfl, rfl, hp⟩ | ⟨_, rfl, rfl, hp⟩ | ⟨_, rfl, rfl⟩
                    · exact ⟨hp, by simp [Vex.lookupTemp]⟩
                    · exact ⟨hp, by simp [Vex.lookupTemp]⟩
                    · exact ⟨hp, by simp [Vex.lookupTemp]⟩
                    · exact ⟨g.ccNdep, by simp [Vex.lookupTemp]⟩
                  · have hne : id ≠ k := fun h => hkid (by simp [h])
                    have hbf : (id == k) = false := beq_false_of_ne hne
                    simp only [List.find?_cons, hbf]
                    have htk := hrel.tmpsRel k
                    have hluNe : Vex.lookupTemp ((id, 64, val) :: env) k = Vex.lookupTemp env k := by
                      simp [Vex.lookupTemp, hbf]
                    cases hf : e.tmps.find? (·.1 == k) with
                    | none => rw [hf] at htk; simp [htk]
                    | some p =>
                      rcases p with ⟨kp, tb⟩; rw [hf] at htk
                      cases tb with
                      | val tw toff tbd =>
                        obtain ⟨tv, tb', h1, h2, h3, h4, h5, h6⟩ := htk
                        exact ⟨tv, tb', h1, by rw [hluNe]; exact h2, h3, h4, h5, h6⟩
                      | ccOpReg | ccDep1Reg | ccDep2Reg => exact ⟨htk.1, by rw [hluNe]; exact htk.2⟩
                      | ccNdepReg => obtain ⟨tv, h2⟩ := htk; exact ⟨tv, by rw [hluNe]; exact h2⟩
                      | staleCCReg => obtain ⟨tw, tv, h2⟩ := htk; exact ⟨tw, tv, by rw [hluNe]; exact h2⟩
                obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel' hrest hex
                exact ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩
              by_cases hc1 : (off == Vex.offCCOp) = true
              · have hc1' : off = Vex.offCCOp := by simpa using hc1
                simp only [hc1, ↓reduceIte] at hlo
                by_cases hdw : (declW == 64) = true
                · by_cases hp : e.pending.isEmpty = true
                  · simp only [hdw, hp, ↓reduceIte] at hlo
                    exact hCC .ccOpReg Vex.offCCOp g.ccOp hc1' (Or.inl ⟨rfl, rfl, rfl, hp⟩) (by simpa using hdw) hlo
                  · simp [hdw, hp, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hdw, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hlo
              by_cases hc2 : (off == Vex.offCCDep1) = true
              · have hc2' : off = Vex.offCCDep1 := by simpa using hc2
                simp only [hc2, ↓reduceIte] at hlo
                by_cases hdw : (declW == 64) = true
                · by_cases hp : e.pending.isEmpty = true
                  · simp only [hdw, hp, ↓reduceIte] at hlo
                    exact hCC .ccDep1Reg Vex.offCCDep1 g.ccDep1 hc2' (Or.inr (Or.inl ⟨rfl, rfl, rfl, hp⟩)) (by simpa using hdw) hlo
                  · simp [hdw, hp, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hdw, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hlo
              by_cases hc3 : (off == Vex.offCCDep2) = true
              · have hc3' : off = Vex.offCCDep2 := by simpa using hc3
                simp only [hc3, ↓reduceIte] at hlo
                by_cases hdw : (declW == 64) = true
                · by_cases hp : e.pending.isEmpty = true
                  · simp only [hdw, hp, ↓reduceIte] at hlo
                    exact hCC .ccDep2Reg Vex.offCCDep2 g.ccDep2 hc3' (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hp⟩))) (by simpa using hdw) hlo
                  · simp [hdw, hp, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hdw, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hlo
              by_cases hc4 : (off == Vex.offCCNdep) = true
              · have hc4' : off = Vex.offCCNdep := by simpa using hc4
                simp only [hc4, ↓reduceIte] at hlo
                by_cases hdw : (declW == 64) = true
                · simp only [hdw, ↓reduceIte] at hlo
                  exact hCC .ccNdepReg Vex.offCCNdep g.ccNdep hc4' (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (by simpa using hdw) hlo
                · simp [hdw, throw, throwThe, MonadExceptOf.throw] at hlo
              simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hlo
              exact hStd hlo
            · split at hlo
              · rename_i heq; cases heq; exact absurd rfl h64
              · exact hStd hlo
          | const _ _ | tmp _ | op _ _ | load _ _ _ | ite _ _ _ | ccall _ _ _ | «opaque» _ _ =>
            exact hStd hlo
        · simp [hwv, throw, throwThe, MonadExceptOf.throw] at hlo
    | put offset expr =>
      simp only [lowerStmtsC, Except.bind, bind] at hlo
      simp only [Vex.execStmts, Except.bind, bind] at hex
      by_cases hrip : (offset == Vex.offRIP) = true
      · have hrip' : offset = Vex.offRIP := by simpa using hrip
        subst hrip'; simp only [beq_self_eq_true, ↓reduceIte] at hlo hex
        cases hic : isConstVal expr 64 with
        | none => simp [hic, throw, throwThe, MonadExceptOf.throw] at hlo
        | some cval =>
          simp only [hic] at hlo
          obtain ⟨rfl, hclt⟩ := isConstVal_some hic
          simp only [hclt, ↓reduceIte] at hex
          have hrel1 : VexEmitCRel e { g with rip := cval } env sc :=
            ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq,
             hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq, hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt,
             hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt,
             hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, hrel.ccBounds, hrel.pendingRel, hrel.tmpsRel⟩
          exact ih hrel1 hlo hex
      simp only [hrip, Bool.false_eq_true, ↓reduceIte] at hlo hex
      cases hev : Vex.evalExpr .withMemory l g env s0 expr with
      | error _ => simp [hev] at hex
      | ok pE =>
        rcases pE with ⟨ew, ev, s1⟩; simp only [hev] at hex
        cases hwr : g.write offset ew ev with
        | error _ => simp [hwr] at hex
        | ok g1 =>
          simp only [hwr] at hex
          by_cases hrsp : (offset == Vex.offRSP) = true
          · simp [hrsp, throw, throwThe, MonadExceptOf.throw] at hlo
          simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at hlo
          by_cases hcco : (offset == Vex.offCCOp) = true
          · have hcco' : offset = Vex.offCCOp := by simpa using hcco
            subst hcco'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
            by_cases hpemp : e.pending.isEmpty = true
            · simp only [hpemp, ↓reduceIte] at hlo
              cases hic : isConstVal expr 64 with
              | none => simp [hic, throw, throwThe, MonadExceptOf.throw] at hlo
              | some opCode =>
                simp only [hic] at hlo
                by_cases hsup : supportedCodecCCOp opCode = true
                · simp only [hsup, ↓reduceIte] at hlo
                  obtain ⟨rfl, hopLt⟩ := isConstVal_some hic
                  have hvw64 : Vex.validWidth 64 = true := rfl
                  simp only [Vex.evalExpr, hvw64, hopLt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have hg1 : g1 = { g with ccOp := opCode } := by
                    simp [Vex.Guest.write, Vex.offCCOp, Vex.offRSP, Vex.offRAX, Vex.offRCX, Vex.offRDX,
                      Vex.offRSI, Vex.offRDI, Vex.offR8, Vex.offR9] at hwr; exact hwr.symm
                  subst hg1
                  have hrel1 : VexEmitCRel { e with tmps := invalidateCCMarkers e.tmps, pending := { op := some opCode } }
                      { g with ccOp := opCode } env sc := by
                    refine ⟨hrel.nextU_mod, hrel.tempsBound, hrel.rdi_eq, hrel.rsi_eq, hrel.rsp_eq, hrel.rax_eq,
                      hrel.rcx_eq, hrel.rdx_eq, hrel.r8_eq, hrel.r9_eq, hrel.rdi_lt, hrel.rsi_lt, hrel.rsp_lt,
                      hrel.rax_lt, hrel.rcx_lt, hrel.rdx_lt, hrel.r8_lt, hrel.r9_lt, hrel.cf_lt, hrel.of_lt,
                      hrel.sf_lt, hrel.pf_lt, hrel.zf_lt, ⟨hopLt, hrel.ccBounds.2.1, hrel.ccBounds.2.2⟩,
                      ⟨rfl, hsup⟩, ?_⟩
                    intro k; rw [invalidateCCMarkers_find?]; have htk := hrel.tmpsRel k
                    cases hf : e.tmps.find? (·.1 == k) with
                    | none => rw [hf] at htk; exact htk
                    | some p =>
                      rcases p with ⟨kp, tb⟩; rw [hf] at htk; simp only [Option.map_some]
                      cases tb with
                      | val _ _ _ | ccNdepReg | staleCCReg => exact htk
                      | ccOpReg => exact ⟨64, g.ccOp, htk.2⟩
                      | ccDep1Reg => exact ⟨64, g.ccDep1, htk.2⟩
                      | ccDep2Reg => exact ⟨64, g.ccDep2, htk.2⟩
                  obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel1 hlo hex
                  exact ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩
                · simp [hsup, throw, throwThe, MonadExceptOf.throw] at hlo
            · simp [hpemp, throw, throwThe, MonadExceptOf.throw] at hlo
          simp only [hcco, Bool.false_eq_true, ↓reduceIte] at hlo
          by_cases hccd1 : (offset == Vex.offCCDep1) = true
          · have hccd1' : offset = Vex.offCCDep1 := by simpa using hccd1
            subst hccd1'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
            cases hop : e.pending.op with
            | none => simp [hop, throw, throwThe, MonadExceptOf.throw] at hlo
            | some opCode =>
              simp only [hop] at hlo
              by_cases hd1n : e.pending.dep1.isNone = true
              · have hd1None : e.pending.dep1 = none := Option.isNone_iff_eq_none.mp hd1n
                simp only [hd1n, ↓reduceIte] at hlo
                cases hle : lowerExprC e expr with
                | error _ => simp [hle] at hlo
                | ok rE =>
                  rcases rE with ⟨w1, v1, e1⟩; simp only [hle] at hlo
                  obtain ⟨sc1, ops1, b1, ho1, ht1, hp1, hbb1, hrun1, hext1, hweq, hsz1, _, hrd1, hlt1⟩ :=
                    lowerExprC_sim expr hrel hle hev
                  by_cases hw64 : (w1 == 64) = true
                  · have hw64' : w1 = 64 := by simpa using hw64
                    subst hw64'; subst hweq; cases hbb1
                    simp only [beq_self_eq_true, ↓reduceIte] at hlo
                    have hg1 : g1 = { g with ccDep1 := ev } := by
                      simp [Vex.Guest.write, Vex.offCCDep1, Vex.offRSP, Vex.offRAX, Vex.offRCX, Vex.offRDX,
                        Vex.offRSI, Vex.offRDI, Vex.offR8, Vex.offR9, Vex.offCCOp] at hwr; exact hwr.symm
                    subst hg1
                    have hpend := hrel.pendingRel
                    have hd2None : e.pending.dep2 = none := by
                      cases hd2 : e.pending.dep2 with | none => rfl | some _ => simp [hop, hd1None, hd2] at hpend
                    simp only [hop, hd1None, hd2None] at hpend
                    rcases hpend with ⟨hgcOp, hsup⟩
                    obtain ⟨sc2, ops2, ho2, ht2, hp2, hrun2, hext2, hsz2, hbd2, hrd2⟩ :=
                      emitUnOpC_sim (e := e1) (uop := .COPY) (bytesOut := 8) (vRes := ev)
                        hext1.mod8 hext1.tempsBound (Or.inr (Or.inr rfl)) hrd1 (by rw [hsz1]; rfl) rfl
                    let e2 : EmitC := ({ nextU := e1.nextU + 8, ops := e1.ops, tmps := e1.tmps, pending := e1.pending } : EmitC).addOp (.unary .COPY (.u e1.nextU 8) v1)
                    dsimp only [EmitC.freshU] at hlo
                    have hrun12 : runMemOpsC l (ops1 ++ ops2) sc s0 = .ok (sc2, s1) := by
                      rw [runMemOpsC_append hrun1]; exact runMemOpsC_of_pure hrun2
                    have hext12 := hext1.trans hext2
                    by_cases hcopy : (opCode == Vex.ccOpCopy) = true
                    · have hcopy' : opCode = Vex.ccOpCopy := by simpa using hcopy
                      subst hcopy'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
                      cases hcom : e2.commitFlags Vex.ccOpCopy (.u e1.nextU 8) none with
                      | error _ => simp [e2, hcom] at hlo
                      | ok e3 =>
                        simp only [e2, hcom] at hlo
                        have hflCopy : Vex.evalFlags Vex.ccOpCopy ev g.ccDep2 =
                            .ok ⟨(ev &&& 1) != 0, ((ev / 4) &&& 1) != 0, ((ev / 64) &&& 1) != 0,
                                 ((ev / 128) &&& 1) != 0, ((ev / 2048) &&& 1) != 0⟩ := by
                          simp [Vex.evalFlags]
                        obtain ⟨sc3, ops3, ho3, ht3, hp3, hmod3, hle3, hrun3, hregs3, htb3, hold3⟩ :=
                          commitFlagsC_sim hext2.mod8 hext2.tempsBound hsz2 hbd2 hrd2 hlt1 hrel.ccBounds.2.2.1
                            (fun h => absurd rfl h) hflCopy hcom
                        have hrel3 : VexEmitCRel e3 { g with ccDep1 := ev } env sc3 := by
                          have h12 := hrel.extend hext12 (ht2.trans ht1) (hp2.trans hp1)
                          refine ⟨hmod3, htb3, hregs3 ▸ h12.rdi_eq, hregs3 ▸ h12.rsi_eq, hregs3 ▸ h12.rsp_eq,
                            hregs3 ▸ h12.rax_eq, hregs3 ▸ h12.rcx_eq, hregs3 ▸ h12.rdx_eq, hregs3 ▸ h12.r8_eq,
                            hregs3 ▸ h12.r9_eq, h12.rdi_lt, h12.rsi_lt, h12.rsp_lt, h12.rax_lt, h12.rcx_lt,
                            h12.rdx_lt, h12.r8_lt, h12.r9_lt, by rw [hregs3]; dsimp only; split <;> decide,
                            by rw [hregs3]; dsimp only; split <;> decide, by rw [hregs3]; dsimp only; split <;> decide,
                            by rw [hregs3]; dsimp only; split <;> decide, by rw [hregs3]; dsimp only; split <;> decide,
                            ⟨hrel.ccBounds.1, hlt1, hrel.ccBounds.2.2⟩, ?_, ?_⟩
                          · rw [hp3]; dsimp only
                            rw [hgcOp, hregs3, hflCopy]; congr 1
                            cases ((ev &&& 1) != 0) <;> cases (((ev / 4) &&& 1) != 0) <;>
                              cases (((ev / 64) &&& 1) != 0) <;> cases (((ev / 128) &&& 1) != 0) <;>
                              cases (((ev / 2048) &&& 1) != 0) <;> rfl
                          · intro k; rw [ht3]; have htk := h12.tmpsRel k
                            cases hf : e2.tmps.find? (·.1 == k) with
                            | none => rw [hf] at htk; exact htk
                            | some p =>
                              rcases p with ⟨kp, tb⟩; rw [hf] at htk
                              cases tb with
                              | val tw toff tbd =>
                                obtain ⟨tv, tb', a1, a2, a3, a4, a5, a6⟩ := htk
                                exact ⟨tv, tb', a1, a2, a3, a4, Nat.lt_of_lt_of_le a5 hle3, (hold3 toff tb' a5).trans a6⟩
                              | ccOpReg | ccDep1Reg | ccDep2Reg =>
                                have : e2.pending.isEmpty = false := by
                                  dsimp only [e2, EmitC.addOp]; rw [hp1]; unfold PendingCC.isEmpty; simp [hop]
                                rw [this] at htk; cases htk.1
                              | ccNdepReg | staleCCReg => exact htk
                        obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel3 hlo hex
                        have hrun123 : runMemOpsC l ((ops1 ++ ops2) ++ ops3) sc s0 = .ok (sc3, s1) := by
                          rw [runMemOpsC_append hrun12]; exact runMemOpsC_of_pure hrun3
                        refine ⟨((ops1 ++ ops2) ++ ops3) ++ opsR, pc', r', s', ?_,
                          noRet_append (runMemOpsC_noReturn hrun123) hnrR,
                          by rw [executeOpsC_mem_append hrun123]; exact hexR, hpostR⟩
                        rw [hoR, ho3, ho2, ho1]; simp [List.append_assoc]
                    · simp only [hcopy, Bool.false_eq_true, ↓reduceIte] at hlo
                      have hneCopy : opCode ≠ Vex.ccOpCopy := fun h => hcopy (by simp [h])
                      have hrel2 : VexEmitCRel { e2 with pending := { e2.pending with dep1 := some e1.nextU } }
                          { g with ccDep1 := ev } env sc2 := by
                        have h12 := hrel.extend hext12 (ht2.trans ht1) (hp2.trans hp1)
                        refine ⟨h12.nextU_mod, h12.tempsBound, h12.rdi_eq, h12.rsi_eq, h12.rsp_eq,
                          h12.rax_eq, h12.rcx_eq, h12.rdx_eq, h12.r8_eq, h12.r9_eq, h12.rdi_lt, h12.rsi_lt,
                          h12.rsp_lt, h12.rax_lt, h12.rcx_lt, h12.rdx_lt, h12.r8_lt, h12.r9_lt, h12.cf_lt,
                          h12.of_lt, h12.sf_lt, h12.pf_lt, h12.zf_lt, ⟨hrel.ccBounds.1, hlt1, hrel.ccBounds.2.2⟩,
                          ?_, ?_⟩
                        · dsimp only [e2, EmitC.addOp]; rw [hp1, hop, hd2None]
                          exact ⟨hgcOp, hsup, hneCopy, by omega, hrd2, hlt1⟩
                        · intro k; have htk := h12.tmpsRel k
                          cases hf : e2.tmps.find? (·.1 == k) with
                          | none => rw [hf] at htk; exact htk
                          | some p =>
                            rcases p with ⟨kp, tb⟩; rw [hf] at htk
                            cases tb with
                            | val _ _ _ | ccNdepReg | staleCCReg => exact htk
                            | ccOpReg | ccDep1Reg | ccDep2Reg =>
                              have : e2.pending.isEmpty = false := by
                                dsimp only [e2, EmitC.addOp]; rw [hp1]; unfold PendingCC.isEmpty; simp [hop]
                              rw [this] at htk; cases htk.1
                      obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel2 hlo hex
                      refine ⟨(ops1 ++ ops2) ++ opsR, pc', r', s', ?_,
                        noRet_append (runMemOpsC_noReturn hrun12) hnrR,
                        by rw [executeOpsC_mem_append hrun12]; exact hexR, hpostR⟩
                      rw [hoR]; dsimp only [e2]; rw [ho2, ho1]; simp [List.append_assoc]
                  · simp [hw64, throw, throwThe, MonadExceptOf.throw] at hlo
              · simp [hd1n, throw, throwThe, MonadExceptOf.throw] at hlo
          simp only [hccd1, Bool.false_eq_true, ↓reduceIte] at hlo
          by_cases hccd2 : (offset == Vex.offCCDep2) = true
          · have hccd2' : offset = Vex.offCCDep2 := by simpa using hccd2
            subst hccd2'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
            cases hop : e.pending.op with
            | none => simp [hop, throw, throwThe, MonadExceptOf.throw] at hlo
            | some opCode =>
              simp only [hop] at hlo
              cases hd1 : e.pending.dep1 with
              | none => simp [hd1, throw, throwThe, MonadExceptOf.throw] at hlo
              | some off1 =>
                simp only [hd1] at hlo
                by_cases hd2n : e.pending.dep2.isNone = true
                · have hd2None : e.pending.dep2 = none := Option.isNone_iff_eq_none.mp hd2n
                  simp only [hd2n, ↓reduceIte] at hlo
                  cases hle : lowerExprC e expr with
                  | error _ => simp [hle] at hlo
                  | ok rE =>
                    rcases rE with ⟨w1, v1, e1⟩; simp only [hle] at hlo
                    obtain ⟨sc1, ops1, b1, ho1, ht1, hp1, hbb1, hrun1, hext1, hweq, hsz1, _, hrd1, hlt1⟩ :=
                      lowerExprC_sim expr hrel hle hev
                    by_cases hw64 : (w1 == 64) = true
                    · have hw64' : w1 = 64 := by simpa using hw64
                      subst hw64'; subst hweq; cases hbb1
                      simp only [beq_self_eq_true, ↓reduceIte] at hlo
                      have hg1 : g1 = { g with ccDep2 := ev } := by
                        simp [Vex.Guest.write, Vex.offCCDep2, Vex.offRSP, Vex.offRAX, Vex.offRCX, Vex.offRDX,
                          Vex.offRSI, Vex.offRDI, Vex.offR8, Vex.offR9, Vex.offCCOp, Vex.offCCDep1] at hwr
                        exact hwr.symm
                      subst hg1
                      have hpend := hrel.pendingRel
                      simp only [hop, hd1, hd2None] at hpend
                      rcases hpend with ⟨hgcOp, hsup, hneCopy, hoff1, hrdOff1, hd1Lt⟩
                      obtain ⟨sc2, ops2, ho2, ht2, hp2, hrun2, hext2, hsz2, hbd2, hrd2⟩ :=
                        emitUnOpC_sim (e := e1) (uop := .COPY) (bytesOut := 8) (vRes := ev)
                          hext1.mod8 hext1.tempsBound (Or.inr (Or.inr rfl)) hrd1 (by rw [hsz1]; rfl) rfl
                      let e2 : EmitC := ({ nextU := e1.nextU + 8, ops := e1.ops, tmps := e1.tmps, pending := e1.pending } : EmitC).addOp (.unary .COPY (.u e1.nextU 8) v1)
                      dsimp only [EmitC.freshU] at hlo
                      have hext12 := hext1.trans hext2
                      have hrun12 : runMemOpsC l (ops1 ++ ops2) sc s0 = .ok (sc2, s1) := by
                        rw [runMemOpsC_append hrun1]; exact runMemOpsC_of_pure hrun2
                      cases hcom : e2.commitFlags opCode (.u off1 8) (some (.u e1.nextU 8)) with
                      | error _ => simp [e2, hcom] at hlo
                      | ok e3 =>
                        simp only [e2, hcom] at hlo
                        have hflEx : ∃ fl, Vex.evalFlags opCode g.ccDep1 ev = .ok fl := by
                          unfold supportedCodecCCOp at hsup
                          unfold Vex.evalFlags
                          simp only [Bool.or_eq_true, beq_iff_eq] at hsup
                          rcases hsup with (((rfl | rfl) | rfl) | rfl) | rfl <;>
                            (simp only [Vex.ccOpCopy, Vex.ccOpSubQ, Vex.ccOpLogicB, Vex.ccOpLogicL, Vex.ccOpShrQ]; exact ⟨_, rfl⟩)
                        obtain ⟨fl, hfl⟩ := hflEx
                        have hrdOff1' : sc2.read (.u off1 8) = .ok g.ccDep1 :=
                          (hext12.readOld (.u off1 8) (fun _ _ h => by cases h; exact hoff1)).trans hrdOff1
                        obtain ⟨sc3, ops3, ho3, ht3, hp3, hmod3, hle3, hrun3, hregs3, htb3, hold3⟩ :=
                          commitFlagsC_sim hext2.mod8 hext2.tempsBound rfl
                            (fun _ _ h => by cases h; exact Nat.lt_of_lt_of_le hoff1 hext12.le)
                            hrdOff1' hd1Lt hlt1 (fun _ => ⟨.u e1.nextU 8, rfl, hsz2, hbd2, hrd2⟩) hfl hcom
                        have hrel3 : VexEmitCRel e3 { g with ccDep2 := ev } env sc3 := by
                          have h12 := hrel.extend hext12 (ht2.trans ht1) (hp2.trans hp1)
                          refine ⟨hmod3, htb3, hregs3 ▸ h12.rdi_eq, hregs3 ▸ h12.rsi_eq, hregs3 ▸ h12.rsp_eq,
                            hregs3 ▸ h12.rax_eq, hregs3 ▸ h12.rcx_eq, hregs3 ▸ h12.rdx_eq, hregs3 ▸ h12.r8_eq,
                            hregs3 ▸ h12.r9_eq, h12.rdi_lt, h12.rsi_lt, h12.rsp_lt, h12.rax_lt, h12.rcx_lt,
                            h12.rdx_lt, h12.r8_lt, h12.r9_lt, by rw [hregs3]; dsimp only; split <;> decide,
                            by rw [hregs3]; dsimp only; split <;> decide, by rw [hregs3]; dsimp only; split <;> decide,
                            by rw [hregs3]; dsimp only; split <;> decide, by rw [hregs3]; dsimp only; split <;> decide,
                            ⟨hrel.ccBounds.1, hrel.ccBounds.2.1, hlt1, hrel.ccBounds.2.2.2⟩, ?_, ?_⟩
                          · rw [hp3]; dsimp only
                            rw [hgcOp, hregs3, hfl]; congr 1
                            cases fl with | mk c p z s o => cases c <;> cases p <;> cases z <;> cases s <;> cases o <;> rfl
                          · intro k; rw [ht3]; have htk := h12.tmpsRel k
                            cases hf : e2.tmps.find? (·.1 == k) with
                            | none => rw [hf] at htk; exact htk
                            | some p =>
                              rcases p with ⟨kp, tb⟩; rw [hf] at htk
                              cases tb with
                              | val tw toff tbd =>
                                obtain ⟨tv, tb', a1, a2, a3, a4, a5, a6⟩ := htk
                                exact ⟨tv, tb', a1, a2, a3, a4, Nat.lt_of_lt_of_le a5 hle3, (hold3 toff tb' a5).trans a6⟩
                              | ccOpReg | ccDep1Reg | ccDep2Reg =>
                                have : e2.pending.isEmpty = false := by
                                  dsimp only [e2, EmitC.addOp]; rw [hp1]; unfold PendingCC.isEmpty; simp [hop]
                                rw [this] at htk; cases htk.1
                              | ccNdepReg | staleCCReg => exact htk
                        obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel3 hlo hex
                        have hrun123 : runMemOpsC l ((ops1 ++ ops2) ++ ops3) sc s0 = .ok (sc3, s1) := by
                          rw [runMemOpsC_append hrun12]; exact runMemOpsC_of_pure hrun3
                        refine ⟨((ops1 ++ ops2) ++ ops3) ++ opsR, pc', r', s', ?_,
                          noRet_append (runMemOpsC_noReturn hrun123) hnrR,
                          by rw [executeOpsC_mem_append hrun123]; exact hexR, hpostR⟩
                        rw [hoR, ho3, ho2, ho1]; simp [List.append_assoc]
                    · simp [hw64, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hd2n, throw, throwThe, MonadExceptOf.throw] at hlo
          simp only [hccd2, Bool.false_eq_true, ↓reduceIte] at hlo
          -- Standard 64-bit GP register write
          cases hreg : codecRegOfPut64 offset with
          | error _ => simp [hreg] at hlo
          | ok reg =>
            simp only [hreg] at hlo
            cases hle : lowerExprC e expr with
            | error _ => simp [hle] at hlo
            | ok rE =>
              rcases rE with ⟨w1, v1, e1⟩; simp only [hle] at hlo
              obtain ⟨sc1, ops1, b1, ho1, ht1, hp1, hbb1, hrun1, hext1, hweq, hsz1, _, hrd1, hlt1⟩ :=
                lowerExprC_sim expr hrel hle hev
              by_cases hw64 : (w1 == 64) = true
              · have hw64' : w1 = 64 := by simpa using hw64
                subst hw64'; subst hweq; cases hbb1
                simp only [beq_self_eq_true, ↓reduceIte] at hlo
                have hrel1 := hrel.extend hext1 ht1 hp1
                obtain ⟨sc2, hregSz, hscWr, hrel2⟩ := codecRegOfPut64_sim hrel1 hlt1 hreg hwr
                have hrunCopy : runPureOpsC [.unary .COPY reg v1] sc1 = .ok sc2 := by
                  rw [runPureOpsC_unary .COPY ev hrd1 hscWr (by rw [hregSz, hsz1]; rfl) rfl]
                  exact runPureOpsC_nil sc2
                have hrun12 : runMemOpsC l (ops1 ++ [.unary .COPY reg v1]) sc s0 = .ok (sc2, s1) := by
                  rw [runMemOpsC_append hrun1]; exact runMemOpsC_of_pure hrunCopy
                have hrel2' : VexEmitCRel (e1.addOp (.unary .COPY reg v1)) g1 env sc2 :=
                  ⟨hrel2.nextU_mod, hrel2.tempsBound, hrel2.rdi_eq, hrel2.rsi_eq, hrel2.rsp_eq, hrel2.rax_eq,
                   hrel2.rcx_eq, hrel2.rdx_eq, hrel2.r8_eq, hrel2.r9_eq, hrel2.rdi_lt, hrel2.rsi_lt, hrel2.rsp_lt,
                   hrel2.rax_lt, hrel2.rcx_lt, hrel2.rdx_lt, hrel2.r8_lt, hrel2.r9_lt, hrel2.cf_lt, hrel2.of_lt,
                   hrel2.sf_lt, hrel2.pf_lt, hrel2.zf_lt, hrel2.ccBounds, hrel2.pendingRel, hrel2.tmpsRel⟩
                obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel2' hlo hex
                refine ⟨(ops1 ++ [.unary .COPY reg v1]) ++ opsR, pc', r', s', ?_,
                  noRet_append (runMemOpsC_noReturn hrun12) hnrR,
                  by rw [executeOpsC_mem_append hrun12]; exact hexR, hpostR⟩
                rw [hoR]; simp [EmitC.addOp, ho1, List.append_assoc]
              · simp [hw64, throw, throwThe, MonadExceptOf.throw] at hlo
    | store endian addrExpr valExpr =>
      simp only [lowerStmtsC, Except.bind, bind] at hlo
      simp only [Vex.execStmts, Except.bind, bind] at hex
      by_cases hend : (endian == .le) = true
      · have hend' : endian = .le := by simpa using hend
        subst hend'; simp only [beq_self_eq_true, ↓reduceIte] at hlo hex
        cases hevA : Vex.evalExpr .withMemory l g env s0 addrExpr with
        | error _ => simp [hevA] at hex
        | ok pA =>
          rcases pA with ⟨awa, addrV, s1⟩; simp only [hevA] at hex
          cases hevV : Vex.evalExpr .withMemory l g env s1 valExpr with
          | error _ =>
            by_cases h64 : awa = 64
            · simp [h64, hevV] at hex
            · simp [h64, throw, throwThe, MonadExceptOf.throw] at hex
          | ok pV =>
            rcases pV with ⟨vwa, valV, s2⟩; simp only [hevV] at hex
            cases hleA : lowerExprC e addrExpr with
            | error _ => simp [hleA] at hlo
            | ok rA =>
              rcases rA with ⟨aw, aV, e1⟩; simp only [hleA] at hlo
              obtain ⟨sc1, ops1, bA, ho1, ht1, hp1, hbbA, hrun1, hext1, hwa, hszA, hbdA, hrdA, _⟩ :=
                lowerExprC_sim addrExpr hrel hleA hevA
              by_cases haw : (aw == 64) = true
              · have haw' : aw = 64 := by simpa using haw
                subst haw'; subst hwa; cases hbbA
                simp only [beq_self_eq_true, ↓reduceIte] at hlo hex
                have hrel1 := hrel.extend hext1 ht1 hp1
                cases hleV : lowerExprC e1 valExpr with
                | error _ => simp [hleV] at hlo
                | ok rV =>
                  rcases rV with ⟨vw, sV, e2⟩; simp only [hleV] at hlo
                  obtain ⟨sc2, ops2, bV, ho2, ht2, hp2, hbbV, hrun2, hext2, hwv, hszV, _, hrdV, _⟩ :=
                    lowerExprC_sim valExpr hrel1 hleV hevV
                  subst hwv
                  by_cases hvw : (vw == 8 || vw == 64) = true
                  · simp only [hvw, ↓reduceIte] at hlo hex
                    have hvw864 : vw = 8 ∨ vw = 64 := by simpa [Bool.or_eq_true] using hvw
                    have hbV_eq : bV = vw / 8 := by
                      rcases hvw864 with rfl | rfl <;> (cases hbbV; rfl)
                    cases hst : Codec.store l s2 addrV (vw / 8) valV with
                    | error _ => simp [hst] at hex
                    | ok s3 =>
                      simp only [hst] at hex
                      have hrunSt : runMemOpsC l [.STORE_RAM aV sV] sc2 s2 = .ok (sc2, s3) := by
                        rw [runMemOpsC_store_ram hszA ((hext2.readOld aV hbdA).trans hrdA) hrdV
                          (by rw [hszV, hbV_eq]; exact hst)]
                        exact runMemOpsC_nil l sc2 s3
                      have hrun123 : runMemOpsC l (ops1 ++ ops2 ++ [.STORE_RAM aV sV]) sc s0 = .ok (sc2, s3) := by
                        rw [List.append_assoc, runMemOpsC_append hrun1, runMemOpsC_append hrun2]; exact hrunSt
                      have hrel2 : VexEmitCRel (e2.addOp (.STORE_RAM aV sV)) g env sc2 :=
                        hrel1.extend hext2 ht2 hp2
                      obtain ⟨opsR, pc', r', s', hoR, hnrR, hexR, hpostR⟩ := ih hrel2 hlo hex
                      refine ⟨(ops1 ++ ops2 ++ [.STORE_RAM aV sV]) ++ opsR, pc', r', s', ?_,
                        noRet_append (runMemOpsC_noReturn hrun123) hnrR,
                        by rw [executeOpsC_mem_append hrun123]; exact hexR, hpostR⟩
                      rw [hoR]; simp [EmitC.addOp, ho2, ho1, List.append_assoc]
                  · simp [hvw, throw, throwThe, MonadExceptOf.throw] at hlo
              · simp [haw, throw, throwThe, MonadExceptOf.throw] at hlo
      · simp [hend, throw, throwThe, MonadExceptOf.throw] at hlo
    | exit guardExpr taken jk ipOff =>
      cases rest with
      | cons _ _ => simp [lowerStmtsC] at hlo
      | nil =>
        simp only [lowerStmtsC, Except.bind, bind] at hlo
        simp only [Vex.execStmts, Except.bind, bind] at hex
        by_cases hjk : (jk == "Ijk_Boring" && ipOff == Vex.offRIP) = true
        · simp only [hjk, ↓reduceIte] at hlo hex
          by_cases htk : taken < Vex.bitMod 64
          · simp only [htk, ↓reduceIte] at hlo hex
            by_cases hpemp : e.pending.isEmpty = true
            · simp only [hpemp, ↓reduceIte] at hlo
              cases hevG : Vex.evalExpr .withMemory l g env s0 guardExpr with
              | error _ => simp [hevG] at hex
              | ok pG =>
                rcases pG with ⟨gw, gv, s1⟩; simp only [hevG] at hex
                cases hleG : lowerExprC e guardExpr with
                | error _ => simp [hleG] at hlo
                | ok rG =>
                  rcases rG with ⟨gw1, gV, e1⟩; simp only [hleG] at hlo
                  obtain ⟨sc1, ops1, bG, ho1, ht1, hp1, hbbG, hrun1, hext1, hwg, hszG, _, hrdG, hltG⟩ :=
                    lowerExprC_sim guardExpr hrel hleG hevG
                  by_cases hgw1 : (gw1 == 1) = true
                  · have hgw1' : gw1 = 1 := by simpa using hgw1
                    subst hgw1'; subst hwg; cases hbbG
                    simp only [beq_self_eq_true, ↓reduceIte] at hlo hex
                    have hrel1 := hrel.extend hext1 ht1 hp1
                    have hgRel : CodecGuestRel sc1.regs g := vexEmitCRel_to_guestRel hrel1 (by rw [hp1]; exact hpemp)
                    have hnr1 := runMemOpsC_noReturn hrun1
                    have hgvLt2 : gv < 2 := hltG
                    by_cases hnt : (nextTarget == blockEnd) = true
                    · have hnt' : nextTarget = blockEnd := by simpa using hnt
                      subst nextTarget
                      simp only [hnt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hlo
                      subst hlo
                      have hexOps : Codec.executeOps l blockEnd (ops1 ++ [.CBRANCH taken gV]) sc s0 =
                          .ok (.next (if gv = 0 then blockEnd else taken) sc1.regs s1) := by
                        rw [executeOpsC_mem_append hrun1]
                        simp [Codec.executeOps, hszG, hrdG, Except.bind, bind, pure, Except.pure]
                      by_cases hgv1 : (gv == 1) = true
                      · have hgvEq : gv = 1 := by simpa using hgv1
                        subst hgvEq; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hex; subst hex
                        exact ⟨ops1 ++ [.CBRANCH taken gV], taken, sc1.regs, s1,
                          by simp [EmitC.addOp, ho1, List.append_assoc],
                          noRet_append hnr1 (fun op hm => by simp at hm; subst hm; trivial),
                          by simpa using hexOps, rfl, rfl, hgRel.withRip taken⟩
                      · have hgv0 : gv = 0 := by have : gv ≠ 1 := fun h => hgv1 (by simp [h]); omega
                        subst hgv0; simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hex
                        cases hex
                        exact ⟨ops1 ++ [.CBRANCH taken gV], blockEnd, sc1.regs, s1,
                          by simp [EmitC.addOp, ho1, List.append_assoc],
                          noRet_append hnr1 (fun op hm => by simp at hm; subst hm; trivial),
                          by simpa using hexOps, rfl, rfl, hgRel,
                          fun id h => tmps_find_none_of_relC hrel1 id (by simpa [EmitC.addOp] using h)⟩
                    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hlo
                    by_cases htkEnd : (taken == blockEnd) = true
                    · have htkEnd' : taken = blockEnd := by simpa using htkEnd
                      subst taken
                      simp only [htkEnd, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hlo
                      subst hlo
                      have hnegVal : (if gv = 0 then 1 else 0) = if gv == 1 then 0 else 1 := by
                        have : gv = 0 ∨ gv = 1 := by omega
                        rcases this with rfl | rfl <;> rfl
                      let sc2 : Codec.Scratch := { sc1 with temps := (e1.nextU, 1, if gv == 1 then 0 else 1) :: sc1.temps }
                      have hrunNeg : runPureOpsC [.unary .BOOL_NEGATE (.u e1.nextU 1) gV] sc1 = .ok sc2 := by
                        rw [runPureOpsC_unary .BOOL_NEGATE (if gv == 1 then 0 else 1) hrdG
                          (scratchC_write_u hext1.mod8 (Or.inl rfl)) (by rw [hszG]; rfl) hnegVal]
                        exact runPureOpsC_nil sc2
                      have hrun12 : runMemOpsC l (ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV]) sc s0 = .ok (sc2, s1) := by
                        rw [runMemOpsC_append hrun1]; exact runMemOpsC_of_pure hrunNeg
                      have hexOps : Codec.executeOps l blockEnd
                          ((ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV]) ++ [.CBRANCH nextTarget (.u e1.nextU 1)]) sc s0 =
                          .ok (.next (if (if gv == 1 then 0 else 1) = 0 then blockEnd else nextTarget) sc1.regs s1) := by
                        rw [executeOpsC_mem_append hrun12]
                        have hsc2Rd : sc2.read (.u e1.nextU 1) = .ok (if gv == 1 then 0 else 1) := scratchC_read_u_eq
                        simp only [Codec.executeOps, Codec.Varnode.size, beq_self_eq_true, ↓reduceIte,
                          hsc2Rd, Except.bind, bind, pure, Except.pure]; rfl
                      by_cases hgv1 : (gv == 1) = true
                      · have hgvEq : gv = 1 := by simpa using hgv1
                        subst hgvEq; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hex; subst hex
                        exact ⟨(ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV]) ++ [.CBRANCH nextTarget (.u e1.nextU 1)],
                          blockEnd, sc1.regs, s1,
                          by simp [EmitC.freshU, EmitC.addOps, ho1, List.append_assoc],
                          noRet_append (runMemOpsC_noReturn hrun12) (fun op hm => by simp at hm; subst hm; trivial),
                          by simpa using hexOps, rfl, rfl, hgRel.withRip blockEnd⟩
                      · have hgv0 : gv = 0 := by have : gv ≠ 1 := fun h => hgv1 (by simp [h]); omega
                        subst hgv0; simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hex
                        cases hex
                        exact ⟨(ops1 ++ [.unary .BOOL_NEGATE (.u e1.nextU 1) gV]) ++ [.CBRANCH nextTarget (.u e1.nextU 1)],
                          nextTarget, sc1.regs, s1,
                          by simp [EmitC.freshU, EmitC.addOps, ho1, List.append_assoc],
                          noRet_append (runMemOpsC_noReturn hrun12) (fun op hm => by simp at hm; subst hm; trivial),
                          by simpa using hexOps, rfl, rfl, hgRel,
                          fun id h => tmps_find_none_of_relC hrel1 id (by simpa [EmitC.freshU, EmitC.addOps] using h)⟩
                    · simp [htkEnd, throw, throwThe, MonadExceptOf.throw] at hlo
                  · simp [hgw1, throw, throwThe, MonadExceptOf.throw] at hlo
            · simp [hpemp, throw, throwThe, MonadExceptOf.throw] at hlo
          · simp [htk, throw, throwThe, MonadExceptOf.throw] at hlo
        · simp [hjk, throw, throwThe, MonadExceptOf.throw] at hlo
    | abiHint _ _ _ | «opaque» _ _ => simp [lowerStmtsC] at hlo

/-! ## Internal single-block simulation & whole-program preservation -/

private theorem vexEmitCRel_init {r : Codec.Regs} {g : Vex.Guest} (h : CodecGuestRel r g) :
    VexEmitCRel {} g [] ⟨r, []⟩ :=
  ⟨by decide, (fun _ _ _ hm => by cases hm), h.rdi_eq.symm, h.rsi_eq.symm, h.rsp_eq.symm, h.rax_eq.symm,
   h.rcx_eq.symm, h.rdx_eq.symm, h.r8_eq.symm, h.r9_eq.symm,
   h.rdi_eq.symm ▸ h.rdi_lt, h.rsi_eq.symm ▸ h.rsi_lt, h.rsp_eq.symm ▸ h.rsp_lt, h.rax_eq.symm ▸ h.rax_lt,
   h.rcx_eq.symm ▸ h.rcx_lt, h.rdx_eq.symm ▸ h.rdx_lt, h.r8_eq.symm ▸ h.r8_lt, h.r9_eq.symm ▸ h.r9_lt,
   h.cf_lt, h.of_lt, h.sf_lt, h.pf_lt, h.zf_lt,
   h.ccBounds, h.flags_ok, fun _ => rfl⟩

/-- Postcondition of translating a single VEX block into a `CodecBlockPacket` (internal helper). -/
private def BlockSimPostC (l : Layout) (b : Vex.Raw.Block) (instrs : List Codec.Instr)
    (r : Codec.Regs) (s0 : State) (flow : Vex.Flow) : Prop :=
  match flow with
  | .next pc' g' s' =>
    ∃ i ∈ instrs, i.pc = b.address ∧ ∃ r', i.step l r s0 = .ok (.next pc' r' s') ∧ CodecGuestRel r' g'
  | .done g' s' =>
    (∃ i ∈ instrs, i.pc = b.address ∧ ∃ r', i.step l r s0 = .ok (.done r' s') ∧ CodecGuestRel r' g') ∨
    (∃ i1 ∈ instrs, ∃ i2 ∈ instrs, ∃ pcMid rMid r',
       i1.pc = b.address ∧ i2.pc = pcMid ∧
       i1.step l r s0 = .ok (.next pcMid rMid s') ∧ i2.step l rMid s' = .ok (.done r' s') ∧
       CodecGuestRel r' g')

/-- **INTERNAL / UNCHECKED** single-block simulation lemma.
Does NOT enforce whole-program entry/branch target disjointness from internal split-RET PCs;
external callers should use whole-program `vexToGhidraCodecPackets` theorems only. -/
private theorem vexBlockToGhidraCodecPacket_sim {l : Layout} {b : Vex.Raw.Block} {pkt : CodecBlockPacket}
    {r : Codec.Regs} {g : Vex.Guest} {s0 : State} {flow : Vex.Flow}
    (hrel : CodecGuestRel r g)
    (htr : vexBlockToGhidraCodecPacket b = .ok pkt)
    (hex : Vex.execBlock .withMemory l b g s0 = .ok flow) :
    BlockSimPostC l b pkt.instrs r s0 flow := by
  unfold vexBlockToGhidraCodecPacket at htr
  unfold Vex.execBlock at hex
  simp only [Except.bind, bind] at htr hex
  by_cases hip : (b.ipOffset == Vex.offRIP) = true
  · simp only [hip, ↓reduceIte] at htr hex
    cases hcm : checkFlatVexBlock b with
    | error _ => simp [hcm] at htr
    | ok mkPair =>
      rcases mkPair with ⟨allMarks, totalLen⟩
      simp only [hcm] at htr
      by_cases hret : (b.jumpKind == "Ijk_Ret") = true
      · simp only [hret, ↓reduceIte] at htr hex
        cases hsp : Vex.splitRetSuffix b.statements with
        | mk body mrs =>
          cases mrs with
          | none => simp [hsp, throw, throwThe, MonadExceptOf.throw] at htr
          | some rs =>
            simp only [hsp] at htr hex
            cases hnxt : b.next with
            | const _ _ | get _ _ | op _ _ | load _ _ _ | ite _ _ _ | ccall _ _ _ | «opaque» _ _ =>
              simp [hnxt, throw, throwThe, MonadExceptOf.throw] at htr
            | tmp nextId =>
              simp only [hnxt] at htr hex
              by_cases hnid : (nextId == rs.tRet) = true
              · simp only [hnid, ↓reduceIte] at htr hex
                split at htr
                · cases htr
                · cases hbody : body with
                  | nil =>
                    rw [hbody] at htr hex
                    simp only [List.isEmpty_nil, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at htr
                    subst htr
                    simp only [Vex.execStmts] at hex
                    cases hct : Vex.checkRetTemps b.types [] rs with
                    | error _ => simp [hct] at hex
                    | ok _ =>
                      simp only [hct, pure, Except.pure, Except.ok.injEq] at hex
                      subst hex
                      exact Or.inl ⟨⟨b.address, rs.retLen, ghidraCodecRetOps⟩, by simp, rfl, r, rfl, hrel⟩
                  | cons st rest =>
                    rw [hbody] at htr hex
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at htr
                    cases hbm : checkMarksStrict b.address (st :: rest) with
                    | error _ => simp [hbm] at htr
                    | ok bmPair =>
                      rcases bmPair with ⟨bodyMarks, bodyLen⟩
                      simp only [hbm] at htr
                      by_cases hcont : (b.address + bodyLen == rs.retPc) = true
                      · have hcont' : b.address + bodyLen = rs.retPc := by simpa using hcont
                        simp only [hcont, ↓reduceIte] at htr
                        cases hlo : lowerStmtsC b.types rs.retPc rs.retPc (st :: rest) {} with
                        | error _ => simp [hlo] at htr
                        | ok e' =>
                          simp only [hlo] at htr
                          split at htr
                          · cases htr
                          · simp only [pure, Except.pure, Except.ok.injEq] at htr
                            subst htr
                            cases hexB : Vex.execStmts .withMemory l b.types (st :: rest) g [] s0 with
                            | error _ => simp [hexB] at hex
                            | ok rB =>
                              simp only [hexB] at hex
                              obtain ⟨ops, pc', r', s', ho, hnr, hexOps, hpost⟩ :=
                                lowerStmtsC_sim (vexEmitCRel_init hrel) hlo hexB
                              have ho' : e'.ops = ops := by simpa using ho
                              have hstep1 : Codec.Instr.step ⟨b.address, bodyLen, e'.ops⟩ l r s0 = .ok (.next pc' r' s') := by
                                rw [stepC_of_noReturn (by rw [ho']; exact hnr), hcont', ho']; exact hexOps
                              cases rB with
                              | inr fl =>
                                simp only [Except.ok.injEq] at hex; subst hex
                                cases fl with
                                | done _ _ => exact False.elim hpost
                                | next vpc gf sf =>
                                  obtain ⟨rfl, rfl, hrel'⟩ := hpost
                                  exact ⟨⟨b.address, bodyLen, e'.ops⟩, by simp, rfl, r', hstep1, hrel'⟩
                              | inl stB =>
                                rcases stB with ⟨gf, envf, sf⟩
                                cases hct : Vex.checkRetTemps b.types envf rs with
                                | error _ => simp [hct] at hex
                                | ok _ =>
                                  simp only [hct, pure, Except.pure, Except.ok.injEq] at hex
                                  subst hex
                                  obtain ⟨rfl, rfl, hrel', _⟩ := hpost
                                  exact Or.inr ⟨⟨b.address, bodyLen, e'.ops⟩, by simp,
                                    ⟨rs.retPc, rs.retLen, ghidraCodecRetOps⟩, by simp,
                                    rs.retPc, r', r', rfl, rfl, hstep1, rfl, hrel'⟩
                      · simp [hcont, throw, throwThe, MonadExceptOf.throw] at htr
              · simp [hnid, throw, throwThe, MonadExceptOf.throw] at htr
      simp only [hret, Bool.false_eq_true, ↓reduceIte] at htr hex
      by_cases hbor : (b.jumpKind == "Ijk_Boring") = true
      · simp only [hbor, ↓reduceIte] at htr hex
        cases hic : isConstVal b.next 64 with
        | none => simp [hic, throw, throwThe, MonadExceptOf.throw] at htr
        | some nextTarget =>
          simp only [hic] at htr
          obtain ⟨hnxtEq, hntLt⟩ := isConstVal_some hic
          simp only [hnxtEq, hntLt, ↓reduceIte] at hex
          cases hlo : lowerStmtsC b.types (b.address + totalLen) nextTarget b.statements {} with
          | error _ => simp [hlo] at htr
          | ok e' =>
            simp only [hlo, pure, Except.pure, Except.ok.injEq] at htr
            subst htr
            cases hexB : Vex.execStmts .withMemory l b.types b.statements g [] s0 with
            | error _ => simp [hexB] at hex
            | ok rB =>
              simp only [hexB] at hex
              obtain ⟨ops, pc', r', s', ho, hnr, hexOps, hpost⟩ :=
                lowerStmtsC_sim (vexEmitCRel_init hrel) hlo hexB
              have ho' : e'.ops = ops := by simpa using ho
              have hstep1 : Codec.Instr.step ⟨b.address, totalLen, e'.ops⟩ l r s0 = .ok (.next pc' r' s') := by
                rw [stepC_of_noReturn (by rw [ho']; exact hnr), ho']; exact hexOps
              cases rB with
              | inr fl =>
                simp only [Except.ok.injEq] at hex; subst hex
                cases fl with
                | done _ _ => exact False.elim hpost
                | next vpc gf sf =>
                  obtain ⟨rfl, rfl, hrel'⟩ := hpost
                  exact ⟨⟨b.address, totalLen, e'.ops⟩, by simp, rfl, r', hstep1, hrel'⟩
              | inl stB =>
                rcases stB with ⟨gf, envf, sf⟩
                simp only [Except.ok.injEq] at hex; subst hex
                obtain ⟨rfl, hpcEq, hrel', _⟩ := hpost
                rw [hpcEq] at hstep1
                exact ⟨⟨b.address, totalLen, e'.ops⟩, by simp, rfl, r', hstep1, hrel'.withRip nextTarget⟩
      · simp [hbor, throw, throwThe, MonadExceptOf.throw] at htr
  · simp [hip, throw, throwThe, MonadExceptOf.throw] at htr

private theorem mapM_ok_mem_c {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (hm : xs.mapM f = .ok ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.mapM_cons, Except.bind, bind, pure, Except.pure] at hm
    cases hfa : f a with
    | error _ => simp [hfa] at hm
    | ok b =>
      simp only [hfa] at hm
      cases hfr : rest.mapM f with
      | error _ => simp [hfr] at hm
      | ok bs =>
        simp only [hfr, Except.ok.injEq] at hm; subst hm
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨b, List.mem_cons.mpr (Or.inl rfl), hfa⟩
        · obtain ⟨y, hy, hfy⟩ := ih hfr htl
          exact ⟨y, List.mem_cons.mpr (Or.inr hy), hfy⟩

private theorem mem_codecPacketsToInstrs {pkts : List CodecBlockPacket} {p : CodecBlockPacket} {i : Codec.Instr}
    (hp : p ∈ pkts) (hi : i ∈ p.instrs) : i ∈ codecPacketsToInstrs pkts := by
  unfold codecPacketsToInstrs; rw [List.mem_flatten]; exact ⟨p.instrs, List.mem_map_of_mem hp, hi⟩

/-- Whole-program source-success preservation for `vexToGhidraCodecPackets`:
any terminating execution of an accepted `.withMemory` VEX program in `fuel` blocks is
simulated by `codecPacketsToInstrs packets` in at most `fuel + 1` steps, producing
identical final `State` (memory + event trace) and related registers.
(Establishes source-success preservation; does not claim arbitrary-fault reflection.) -/
theorem vexToGhidraCodecPackets_execute_sim {blocks : List Vex.Raw.Block}
    {packets : List CodecBlockPacket} {l : Layout}
    (htr : vexToGhidraCodecPackets blocks = .ok packets) :
    ∀ (fuel fuelG : Nat) (pc : Nat) (r : Codec.Regs) (g : Vex.Guest) (s0 : State)
      (g' : Vex.Guest) (s' : State),
      fuel + 1 ≤ fuelG →
      CodecGuestRel r g →
      Vex.execute .withMemory blocks l fuel pc g s0 = .ok (g', s') →
      ∃ r', Codec.execute (codecPacketsToInstrs packets) l fuelG pc r s0 = .ok (r', s') ∧
        CodecGuestRel r' g' := by
  unfold vexToGhidraCodecPackets at htr
  simp only [Except.bind, bind, pure, Except.pure] at htr
  by_cases hemp : blocks.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw] at htr
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at htr
  cases hdistB : checkDistinctNat (blocks.map (·.address)) with
  | error _ => simp [hdistB] at htr
  | ok _ =>
    simp only [hdistB] at htr
    cases hmap : blocks.mapM vexBlockToGhidraCodecPacket with
    | error _ => simp [hmap] at htr
    | ok pkts =>
      simp only [hmap] at htr
      cases hdistF : checkDistinctNat ((codecPacketsToInstrs pkts).map (·.pc)) with
      | error _ => simp [hdistF] at htr
      | ok _ =>
        simp only [hdistF] at htr
        cases hdisjE : checkTargetsDisjoint (pkts.filterMap fun p => p.retMark?.map (·.pc))
            [Codec.Entry.put.pc, Codec.Entry.helper.pc, Codec.Entry.get.pc] with
        | error _ => simp [hdisjE] at htr
        | ok _ =>
          simp only [hdisjE] at htr
          cases hdisjB : checkBlocksTargetsDisjoint (pkts.filterMap fun p => p.retMark?.map (·.pc)) blocks with
          | error _ => simp [hdisjB] at htr
          | ok _ =>
            simp only [hdisjB, Except.ok.injEq] at htr
            subst htr
            intro fuel
            induction fuel with
            | zero => intro _ _ _ _ _ _ _ _ _ hex; cases hex
            | succ n ih =>
              intro fuelG pc r g s0 g' s' hfg hrel hex
              simp only [Vex.execute, Except.bind, bind] at hex
              cases hfb : blocks.find? (·.address == pc) with
              | none => simp [hfb, throw, throwThe, MonadExceptOf.throw] at hex
              | some b =>
                simp only [hfb] at hex
                have hbMem : b ∈ blocks := List.mem_of_find?_eq_some hfb
                have hbAddr : b.address = pc := by simpa using List.find?_some hfb
                obtain ⟨pkt, hpktMem, hpktEq⟩ := mapM_ok_mem_c hmap hbMem
                cases hstep : Vex.execBlock .withMemory l b g s0 with
                | error _ => simp [hstep] at hex
                | ok fl =>
                  simp only [hstep] at hex
                  have hsim := vexBlockToGhidraCodecPacket_sim hrel hpktEq hstep
                  cases fl with
                  | done gf sf =>
                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
                    rcases hex with ⟨rfl, rfl⟩
                    rcases hsim with ⟨i, hiP, hiPc, r', hiStep, hrel'⟩ |
                                     ⟨i1, hi1P, i2, hi2P, pcMid, rMid, r', hi1Pc, hi2Pc, hi1Step, hi2Step, hrel'⟩
                    · have hiFlat : i ∈ codecPacketsToInstrs pkts := mem_codecPacketsToInstrs hpktMem hiP
                      have hfind : (codecPacketsToInstrs pkts).find? (·.pc == pc) = some i := by
                        rw [← hbAddr, ← hiPc]; exact checkDistinctNat_find? hdistF hiFlat
                      obtain ⟨f1, rfl⟩ : ∃ f1, fuelG = f1 + 1 := ⟨fuelG - 1, by omega⟩
                      exact ⟨r', by simp [Codec.execute, hfind, hiStep, Except.bind, bind, pure, Except.pure], hrel'⟩
                    · have hi1Flat : i1 ∈ codecPacketsToInstrs pkts := mem_codecPacketsToInstrs hpktMem hi1P
                      have hi2Flat : i2 ∈ codecPacketsToInstrs pkts := mem_codecPacketsToInstrs hpktMem hi2P
                      have hfind1 : (codecPacketsToInstrs pkts).find? (·.pc == pc) = some i1 := by
                        rw [← hbAddr, ← hi1Pc]; exact checkDistinctNat_find? hdistF hi1Flat
                      have hfind2 : (codecPacketsToInstrs pkts).find? (·.pc == pcMid) = some i2 := by
                        rw [← hi2Pc]; exact checkDistinctNat_find? hdistF hi2Flat
                      obtain ⟨f2, rfl⟩ : ∃ f2, fuelG = f2 + 2 := ⟨fuelG - 2, by omega⟩
                      exact ⟨r', by simp [Codec.execute, hfind1, hi1Step, hfind2, hi2Step, Except.bind, bind, pure, Except.pure], hrel'⟩
                  | next pc1 g1 s1 =>
                    obtain ⟨i, hiP, hiPc, r1, hiStep, hrel1⟩ := hsim
                    have hiFlat : i ∈ codecPacketsToInstrs pkts := mem_codecPacketsToInstrs hpktMem hiP
                    have hfind : (codecPacketsToInstrs pkts).find? (·.pc == pc) = some i := by
                      rw [← hbAddr, ← hiPc]; exact checkDistinctNat_find? hdistF hiFlat
                    obtain ⟨f1, rfl⟩ : ∃ f1, fuelG = f1 + 1 := ⟨fuelG - 1, by omega⟩
                    obtain ⟨r', hrec, hrel'⟩ := ih f1 pc1 r1 g1 s1 g' s' (by omega) hrel1 hex
                    exact ⟨r', by simp [Codec.execute, hfind, hiStep, hrec, Except.bind, bind], hrel'⟩

/-- Whole-program source-success preservation for `vexToGhidraCodecPackets` at any named `Codec.Entry`. -/
theorem vexToGhidraCodecPackets_preserves_ok {blocks : List Vex.Raw.Block}
    {packets : List CodecBlockPacket}
    (htr : vexToGhidraCodecPackets blocks = .ok packets)
    (entry : Codec.Entry) (l : Layout) (x : UInt64) (s0 s' : State)
    (fuel fuelG : Nat) (hfg : fuel + 1 ≤ fuelG) (ret : UInt64)
    (hv : Vex.invokeCodec blocks entry l x s0 fuel = .ok (ret, s')) :
    Codec.invoke (codecPacketsToInstrs packets) entry l x s0 fuelG = .ok (ret, s') := by
  unfold Vex.invokeCodec at hv
  unfold Codec.invoke
  cases hl : l.valid with
  | false => simp [hl, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hv
  | true =>
    simp only [hl, ↓reduceIte, Except.bind, bind] at hv ⊢
    cases hex : Vex.execute .withMemory blocks l fuel entry.pc (Vex.initialCodec entry l x) s0 with
    | error _ => simp [hex] at hv
    | ok p =>
      rcases p with ⟨g', sf⟩
      simp only [hex, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      obtain ⟨r', hgh, hrel'⟩ :=
        vexToGhidraCodecPackets_execute_sim htr fuel fuelG entry.pc
          (Codec.initial entry l x) (Vex.initialCodec entry l x) s0 g' sf hfg
          (codecGuestRel_init entry l hl x) hex
      simp only [hgh, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, and_true]
      cases entry <;> simp [Codec.returned, Vex.returnedCodec, hrel'.rax_eq, Codec.modulus, Vex.bitMod]

theorem codec_execute_fuel_mono {instrs : List Codec.Instr} {l : Layout} :
    ∀ {f1 f2 pc : Nat} {r r' : Codec.Regs} {s0 s' : State},
      f1 ≤ f2 →
      Codec.execute instrs l f1 pc r s0 = .ok (r', s') →
      Codec.execute instrs l f2 pc r s0 = .ok (r', s')
  | 0, _, _, _, _, _, _, _, h => by cases h
  | f1 + 1, f2 + 1, pc, r, r', s0, s', hle, h => by
    simp only [Codec.execute, Except.bind, bind] at h ⊢
    cases hf : instrs.find? (·.pc == pc) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
    | some i =>
      simp only [hf] at h ⊢
      cases hs : i.step l r s0 with
      | error _ => simp [hs] at h
      | ok fl =>
        simp only [hs] at h ⊢
        cases fl with
        | done _ _ => exact h
        | next pc1 r1 s1 => exact codec_execute_fuel_mono (Nat.le_of_succ_le_succ hle) h
  | _ + 1, 0, _, _, _, _, _, hle, _ => by omega

/-! ## Concrete exact-IR checked codec bidirectional & round-trip theorems -/

/-- Exact kernel-checked `V → G` admission of the 9 real short codec LibVEX blocks. -/
theorem vexCodecShort_to_packets_ok :
    ∃ pkts, vexToGhidraCodecPackets vexCodecShortBlocks = .ok pkts := by
  cases h : vexToGhidraCodecPackets vexCodecShortBlocks with
  | error e =>
    have hok : (vexToGhidraCodecPackets vexCodecShortBlocks).isOk = true := by decide +kernel
    rw [h] at hok; cases hok
  | ok pkts => exact ⟨pkts, rfl⟩

/-- Exact-IR checked `V → G` short `put` agreement: for all `x < 16384`, valid layouts, and
caller states where `Short.putSpec x s l` succeeds, the translated short codec packets
produce the exact same byte count, memory bytes, and ordered event trace. -/
theorem vexCodecShort_to_ghidra_put_ok {pkts : List CodecBlockPacket}
    (htr : vexToGhidraCodecPackets vexCodecShortBlocks = .ok pkts)
    (x : UInt64) (s s' : State) (l : Layout) (hx : x.toNat < 16384) (n : UInt64)
    (hspec : Short.putSpec x s l = .ok (n, s'))
    (fuel : Nat) (enough : vexCodecShortBudget + 1 ≤ fuel) :
    Codec.invoke (codecPacketsToInstrs pkts) .put l x s fuel = .ok (n, s') := by
  have hv := vexPut_eq x s l hx vexCodecShortBudget (Nat.le_refl _)
  rw [hspec] at hv
  cases hres : Vex.invokeCodec vexCodecShortBlocks .put l x s vexCodecShortBudget with
  | error e => simp [mapVexCodecResult, hres] at hv
  | ok p =>
    rcases p with ⟨n', s''⟩
    simp only [mapVexCodecResult, hres, Except.ok.injEq, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact vexToGhidraCodecPackets_preserves_ok htr .put l x s s'' vexCodecShortBudget fuel enough n' hres

/-- Exact-IR checked `V → G` short `get` agreement: for all `Short.shortInput s l` caller states
and valid layouts where `Short.getSpec s l` succeeds, the translated short codec packets
produce the exact same byte count, memory bytes, and ordered event trace. -/
theorem vexCodecShort_to_ghidra_get_ok {pkts : List CodecBlockPacket}
    (htr : vexToGhidraCodecPackets vexCodecShortBlocks = .ok pkts)
    (s s' : State) (l : Layout) (hs : Short.shortInput s l) (n : UInt64)
    (hspec : Short.getSpec s l = .ok (n, s'))
    (fuel : Nat) (enough : vexCodecShortBudget + 1 ≤ fuel) :
    Codec.invoke (codecPacketsToInstrs pkts) .get l 0 s fuel = .ok (n, s') := by
  have hv := vexGet_eq s l hs vexCodecShortBudget (Nat.le_refl _)
  rw [hspec] at hv
  cases hres : Vex.invokeCodec vexCodecShortBlocks .get l 0 s vexCodecShortBudget with
  | error e => simp [mapVexCodecResult, hres] at hv
  | ok p =>
    rcases p with ⟨n', s''⟩
    simp only [mapVexCodecResult, hres, Except.ok.injEq, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact vexToGhidraCodecPackets_preserves_ok htr .get l 0 s s'' vexCodecShortBudget fuel enough n' hres

/-- Exact kernel-checked `V → G → V` admission + exact `IMark` preservation on the 9 real
short codec LibVEX blocks. -/
theorem codecRoundTrip_VGV_ok :
    ∃ pkts blocks',
      vexToGhidraCodecPackets vexCodecShortBlocks = .ok pkts ∧
      ghidraCodecPacketsToVex pkts = .ok blocks' ∧
      blocks'.map extractBlockMarks = vexCodecShortBlocks.map extractBlockMarks := by
  have hok : (((vexToGhidraCodecPackets vexCodecShortBlocks).bind ghidraCodecPacketsToVex).map
      (fun bs => bs.map extractBlockMarks == vexCodecShortBlocks.map extractBlockMarks)).toOption == some true := by
    decide +kernel
  cases h1 : vexToGhidraCodecPackets vexCodecShortBlocks with
  | error _ => simp [h1, Except.bind, Except.map, Except.toOption] at hok
  | ok pkts =>
    simp only [h1, Except.bind] at hok
    cases h2 : ghidraCodecPacketsToVex pkts with
    | error _ => simp [h2, Except.map, Except.toOption] at hok
    | ok bs =>
      simp only [h2, Except.map, Except.toOption, beq_iff_eq, Option.some.injEq] at hok
      exact ⟨pkts, bs, rfl, h2, by simpa using hok⟩

/-- Exact-IR checked `V → G → V` short `put` round-trip agreement. -/
theorem codecRoundTrip_VGV_put_ok {pkts : List CodecBlockPacket} {blocks' : List Vex.Raw.Block}
    (h1 : vexToGhidraCodecPackets vexCodecShortBlocks = .ok pkts)
    (h2 : ghidraCodecPacketsToVex pkts = .ok blocks')
    (x : UInt64) (s s' : State) (l : Layout) (hx : x.toNat < 16384) (n : UInt64)
    (hspec : Short.putSpec x s l = .ok (n, s'))
    (fuel : Nat) (enough : vexCodecShortBudget + 1 ≤ fuel) :
    Vex.invokeCodec blocks' .put l x s fuel = .ok (n, s') :=
  ghidraCodecPacketsToVex_preserves_ok h2
    (vexCodecShort_to_ghidra_put_ok h1 x s s' l hx n hspec fuel enough)

/-- Exact-IR checked `V → G → V` short `get` round-trip agreement. -/
theorem codecRoundTrip_VGV_get_ok {pkts : List CodecBlockPacket} {blocks' : List Vex.Raw.Block}
    (h1 : vexToGhidraCodecPackets vexCodecShortBlocks = .ok pkts)
    (h2 : ghidraCodecPacketsToVex pkts = .ok blocks')
    (s s' : State) (l : Layout) (hs : Short.shortInput s l) (n : UInt64)
    (hspec : Short.getSpec s l = .ok (n, s'))
    (fuel : Nat) (enough : vexCodecShortBudget + 1 ≤ fuel) :
    Vex.invokeCodec blocks' .get l 0 s fuel = .ok (n, s') :=
  ghidraCodecPacketsToVex_preserves_ok h2
    (vexCodecShort_to_ghidra_get_ok h1 s s' l hs n hspec fuel enough)

/-- Exact kernel-checked `G → V` admission of all 194 instructions of `Codec.code`. -/
theorem ghidraCodecFixture_to_vex_ok :
    ∃ bs, ghidraCodecToVex Codec.code = .ok bs := by
  obtain ⟨bs, _, hgv, _, _⟩ := codecRoundTrip_GVG_checked
  exact ⟨bs, hgv⟩

/-- Exact-IR checked `G → V` bidirectional equivalence (both preservation AND reflection)
on all 194 instructions of `Codec.code`, for all named entries (`put`, `helper`, `get`),
all `UInt64`, all layouts, all caller states, and all fuel. -/
theorem ghidraCodecFixture_to_vex_iff {bs : List Vex.Raw.Block}
    (htr : ghidraCodecToVex Codec.code = .ok bs)
    (entry : Codec.Entry) (l : Layout) (x : UInt64) (s0 s' : State) (fuel : Nat) (ret : UInt64) :
    Vex.invokeCodec bs entry l x s0 fuel = .ok (ret, s') ↔
    Codec.invoke Codec.code entry l x s0 fuel = .ok (ret, s') :=
  ⟨ghidraCodecToVex_reflects_ok htr, ghidraCodecToVex_preserves_ok htr⟩

/-- Exact-IR checked `G → V → G` preservation on all 194 instructions of `Codec.code`,
for all entries (`put`, `helper`, `get`), all `UInt64`, all layouts, and all caller states. -/
theorem codecRoundTrip_GVG_preserves_ok {bs : List Vex.Raw.Block} {pkts : List CodecBlockPacket}
    (h1 : ghidraCodecToVex Codec.code = .ok bs)
    (h2 : vexToGhidraCodecPackets bs = .ok pkts)
    (entry : Codec.Entry) (l : Layout) (x : UInt64) (s0 s' : State)
    (fuel fuelG : Nat) (hfg : fuel + 1 ≤ fuelG) (ret : UInt64)
    (hg : Codec.invoke Codec.code entry l x s0 fuel = .ok (ret, s')) :
    Codec.invoke (codecPacketsToInstrs pkts) entry l x s0 fuelG = .ok (ret, s') :=
  vexToGhidraCodecPackets_preserves_ok h2 entry l x s0 s' fuel fuelG hfg ret
    (ghidraCodecToVex_preserves_ok h1 hg)

/-- Exact-IR checked `G → V → G` short `put` round-trip agreement against `Short.putSpec`. -/
theorem codecRoundTrip_GVG_put_ok {bs : List Vex.Raw.Block} {pkts : List CodecBlockPacket}
    (h1 : ghidraCodecToVex Codec.code = .ok bs)
    (h2 : vexToGhidraCodecPackets bs = .ok pkts)
    (x : UInt64) (s s' : State) (l : Layout) (hx : x.toNat < 16384) (n : UInt64)
    (hspec : Short.putSpec x s l = .ok (n, s'))
    (fuel : Nat) (enough : Codec.budget + 1 ≤ fuel) :
    Codec.invoke (codecPacketsToInstrs pkts) .put l x s fuel = .ok (n, s') := by
  have hg : Codec.invoke Codec.code .put l x s Codec.budget = .ok (n, s') := by
    change Codec.runPut x s l = .ok (n, s')
    rw [Short.put_eq x s l hx]; exact hspec
  exact codecRoundTrip_GVG_preserves_ok h1 h2 .put l x s s' Codec.budget fuel enough n hg

/-- Exact-IR checked `G → V → G` short `get` round-trip agreement against `Short.getSpec`. -/
theorem codecRoundTrip_GVG_get_ok {bs : List Vex.Raw.Block} {pkts : List CodecBlockPacket}
    (h1 : ghidraCodecToVex Codec.code = .ok bs)
    (h2 : vexToGhidraCodecPackets bs = .ok pkts)
    (s s' : State) (l : Layout) (hs : Short.shortInput s l) (n : UInt64)
    (hspec : Short.getSpec s l = .ok (n, s'))
    (fuel : Nat) (enough : Codec.budget + 1 ≤ fuel) :
    Codec.invoke (codecPacketsToInstrs pkts) .get l 0 s fuel = .ok (n, s') := by
  have hg : Codec.invoke Codec.code .get l 0 s Codec.budget = .ok (n, s') := by
    change Codec.runGet s l = .ok (n, s')
    rw [Short.get_eq s l hs]; exact hspec
  exact codecRoundTrip_GVG_preserves_ok h1 h2 .get l 0 s s' Codec.budget fuel enough n hg

/-- All 6 concrete codec bridge artifacts (source Ghidra `Codec.code`, source real LibVEX
short blocks, `G → V`, `V → G`, `V → G → V`, and `G → V → G`) agree on every successful
short `put` (`x < 16384`) and every successful short `get` (`Short.shortInput s l`). -/
theorem codec_short_all_six_agree :
    ∃ gVex vGhidra vgv gvg,
      ghidraCodecToVex Codec.code = .ok gVex ∧
      vexToGhidraCodecPackets vexCodecShortBlocks = .ok vGhidra ∧
      ghidraCodecPacketsToVex vGhidra = .ok vgv ∧
      vexToGhidraCodecPackets gVex = .ok gvg ∧
      vgv.map extractBlockMarks = vexCodecShortBlocks.map extractBlockMarks ∧
      gvg.map (fun p => (p.entry, p.bodyMarks, p.retMark?)) =
        Codec.code.map (fun i => (i.pc, [⟨i.pc, i.size⟩], none)) ∧
      (∀ (x : UInt64) (s s' : State) (l : Layout) (n : UInt64),
        x.toNat < 16384 → Short.putSpec x s l = .ok (n, s') →
        Codec.runPut x s l = .ok (n, s') ∧
        Vex.invokeCodec vexCodecShortBlocks .put l x s vexCodecShortBudget = .ok (n, s') ∧
        Vex.invokeCodec gVex .put l x s Codec.budget = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs vGhidra) .put l x s (vexCodecShortBudget + 1) = .ok (n, s') ∧
        Vex.invokeCodec vgv .put l x s (vexCodecShortBudget + 1) = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs gvg) .put l x s (Codec.budget + 1) = .ok (n, s')) ∧
      (∀ (s s' : State) (l : Layout) (n : UInt64),
        Short.shortInput s l → Short.getSpec s l = .ok (n, s') →
        Codec.runGet s l = .ok (n, s') ∧
        Vex.invokeCodec vexCodecShortBlocks .get l 0 s vexCodecShortBudget = .ok (n, s') ∧
        Vex.invokeCodec gVex .get l 0 s Codec.budget = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs vGhidra) .get l 0 s (vexCodecShortBudget + 1) = .ok (n, s') ∧
        Vex.invokeCodec vgv .get l 0 s (vexCodecShortBudget + 1) = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs gvg) .get l 0 s (Codec.budget + 1) = .ok (n, s')) := by
  obtain ⟨gVex, gvg, hgv, hgvg, hgvgMarks⟩ := codecRoundTrip_GVG_checked
  obtain ⟨vGhidra, vgv, hvg, hvgv, hvgvMarks⟩ := codecRoundTrip_VGV_ok
  refine ⟨gVex, vGhidra, vgv, gvg, hgv, hvg, hvgv, hgvg, hvgvMarks, hgvgMarks, ?_, ?_⟩
  · intro x s s' l n hx hspec
    have hPutG : Codec.runPut x s l = .ok (n, s') := (Short.put_eq x s l hx).trans hspec
    have hPutV : Vex.invokeCodec vexCodecShortBlocks .put l x s vexCodecShortBudget = .ok (n, s') := by
      have hv := vexPut_eq x s l hx vexCodecShortBudget (Nat.le_refl _)
      rw [hspec] at hv
      cases hr : Vex.invokeCodec vexCodecShortBlocks .put l x s vexCodecShortBudget with
      | error _ => simp [mapVexCodecResult, hr] at hv
      | ok p => simpa [mapVexCodecResult, hr] using hv
    exact ⟨hPutG, hPutV,
      ghidraCodecToVex_preserves_ok hgv hPutG,
      vexCodecShort_to_ghidra_put_ok hvg x s s' l hx n hspec (vexCodecShortBudget + 1) (Nat.le_refl _),
      codecRoundTrip_VGV_put_ok hvg hvgv x s s' l hx n hspec (vexCodecShortBudget + 1) (Nat.le_refl _),
      codecRoundTrip_GVG_put_ok hgv hgvg x s s' l hx n hspec (Codec.budget + 1) (Nat.le_refl _)⟩
  · intro s s' l n hs hspec
    have hGetG : Codec.runGet s l = .ok (n, s') := (Short.get_eq s l hs).trans hspec
    have hGetV : Vex.invokeCodec vexCodecShortBlocks .get l 0 s vexCodecShortBudget = .ok (n, s') := by
      have hv := vexGet_eq s l hs vexCodecShortBudget (Nat.le_refl _)
      rw [hspec] at hv
      cases hr : Vex.invokeCodec vexCodecShortBlocks .get l 0 s vexCodecShortBudget with
      | error _ => simp [mapVexCodecResult, hr] at hv
      | ok p => simpa [mapVexCodecResult, hr] using hv
    exact ⟨hGetG, hGetV,
      ghidraCodecToVex_preserves_ok hgv hGetG,
      vexCodecShort_to_ghidra_get_ok hvg s s' l hs n hspec (vexCodecShortBudget + 1) (Nat.le_refl _),
      codecRoundTrip_VGV_get_ok hvg hvgv s s' l hs n hspec (vexCodecShortBudget + 1) (Nat.le_refl _),
      codecRoundTrip_GVG_get_ok hgv hgvg s s' l hs n hspec (Codec.budget + 1) (Nat.le_refl _)⟩

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
