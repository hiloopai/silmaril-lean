module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraCodec
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraLengthSim

/-! # Expression simulation & static shift-bound soundness for VEX → Ghidra codec translation -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.VexToGhidra

/-! ## Marker evaluation & `provedUpperBound` soundness in `.withMemory` mode -/

theorem isCCRegMarkerC_eval {e : EmitC} {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv}
    {sc : Codec.Scratch} {s0 : State} {off : Nat} {mk : TmpBinding} {expr : Vex.Raw.Expr}
    (hrel : VexEmitCRel e g env sc)
    (hm : isCCRegMarkerC e off mk expr = true)
    (hmk : (off = Vex.offCCOp ∧ mk = .ccOpReg) ∨
           (off = Vex.offCCDep1 ∧ mk = .ccDep1Reg) ∨
           (off = Vex.offCCDep2 ∧ mk = .ccDep2Reg) ∨
           (off = Vex.offCCNdep ∧ mk = .ccNdepReg)) :
    ∀ {w' v : Nat} {s' : State},
      Vex.evalExpr .withMemory l g env s0 expr = .ok (w', v, s') →
      w' = 64 ∧ s' = s0 ∧
      (off = Vex.offCCOp → v = g.ccOp) ∧
      (off = Vex.offCCDep1 → v = g.ccDep1) ∧
      (off = Vex.offCCDep2 → v = g.ccDep2) := by
  intro w' v s' hev
  unfold isCCRegMarkerC at hm
  cases expr with
  | get goff gw =>
    by_cases h64 : gw = 64
    · subst h64
      have hoff : goff = off := by simpa using hm
      subst hoff
      simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
      cases hrd : g.read goff 64 with
      | error _ => simp [hrd] at hev
      | ok rv =>
        simp only [hrd, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
          (intro h; subst h; simp [Vex.Guest.read, Vex.offCCOp, Vex.offCCDep1, Vex.offCCDep2,
            Vex.offRIP, Vex.offRAX, Vex.offRCX, Vex.offRDX, Vex.offRSP, Vex.offRSI, Vex.offRDI,
            Vex.offR8, Vex.offR9] at hrd; exact hrd.symm)
    · exfalso
      split at hm
      · rename_i heq; cases heq; exact h64 rfl
      · rename_i heq; cases heq
      · cases hm
  | tmp id =>
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp [hf] at hm
    | some p =>
      rcases p with ⟨k, tb⟩
      simp only [hf, beq_iff_eq] at hm
      subst hm
      have ht := hrel.tmpsRel id
      rw [hf] at ht
      simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
      cases hlu : Vex.lookupTemp env id with
      | error _ => simp [hlu] at hev
      | ok p2 =>
        rcases p2 with ⟨tw, tv⟩
        simp only [hlu, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ht.2] at hlu; cases hlu
          exact ⟨rfl, rfl, fun _ => rfl, fun h => by simp [Vex.offCCOp, Vex.offCCDep1] at h,
            fun h => by simp [Vex.offCCOp, Vex.offCCDep2] at h⟩
        · rw [ht.2] at hlu; cases hlu
          exact ⟨rfl, rfl, fun h => by simp [Vex.offCCDep1, Vex.offCCOp] at h, fun _ => rfl,
            fun h => by simp [Vex.offCCDep1, Vex.offCCDep2] at h⟩
        · rw [ht.2] at hlu; cases hlu
          exact ⟨rfl, rfl, fun h => by simp [Vex.offCCDep2, Vex.offCCOp] at h,
            fun h => by simp [Vex.offCCDep2, Vex.offCCDep1] at h, fun _ => rfl⟩
        · obtain ⟨_, hlu'⟩ := ht; rw [hlu'] at hlu; cases hlu
          exact ⟨rfl, rfl, fun h => by simp [Vex.offCCNdep, Vex.offCCOp] at h,
            fun h => by simp [Vex.offCCNdep, Vex.offCCDep1] at h,
            fun h => by simp [Vex.offCCNdep, Vex.offCCDep2] at h⟩
  | _ => cases hm

private def exprDepthC : Vex.Raw.Expr → Nat
  | .const _ _ | .get _ _ | .tmp _ | .«opaque» _ _ => 1
  | .load _ _ a => exprDepthC a + 1
  | .ite c t f => exprDepthC c + exprDepthC t + exprDepthC f + 1
  | .op _ args | .ccall _ _ args => exprListDepth args + 1
where
  exprListDepth : List Vex.Raw.Expr → Nat
  | [] => 0
  | x :: xs => exprDepthC x + exprListDepth xs

/-- Soundness of `provedUpperBound` in `.withMemory` mode for `VexEmitCRel`. -/
theorem provedUpperBound_sound_c (expr : Vex.Raw.Expr)
    {l : Layout} {e : EmitC} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Codec.Scratch} {s0 s' : State}
    {k w v : Nat}
    (hrel : VexEmitCRel e g env sc)
    (hbd : provedUpperBound e.tmps expr = some k)
    (hev : Vex.evalExpr .withMemory l g env s0 expr = .ok (w, v, s')) :
    v < k := by
  have hAnd : ∀ (w0 : Nat) (a b : Vex.Raw.Expr),
      (w0 = 8 ∨ w0 = 32 ∨ w0 = 64) →
      (if let some m := isConstVal b w0 then some (m + 1)
       else if let some m := isConstVal a w0 then some (m + 1) else none) = some k →
      ∀ {va vb : Nat} {s1 s2 : State},
        Vex.evalExpr .withMemory l g env s0 a = .ok (w0, va, s1) →
        Vex.evalExpr .withMemory l g env s1 b = .ok (w0, vb, s2) →
        va &&& vb < k := by
    intro w0 a b hw0 hif va vb s1 s2 ha hb
    have hvw : Vex.validWidth w0 = true := by rcases hw0 with rfl | rfl | rfl <;> rfl
    cases hicB : isConstVal b w0 with
    | some m =>
      simp only [hicB, Option.some.injEq] at hif; subst hif
      obtain ⟨rfl, hm⟩ := isConstVal_some hicB
      simp only [Vex.evalExpr, hvw, hm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hb
      rcases hb with ⟨_, rfl, _⟩
      have := Nat.and_le_right (n := va) (m := m); omega
    | none =>
      simp only [hicB] at hif
      cases hicA : isConstVal a w0 with
      | none => simp [hicA] at hif
      | some m =>
        simp only [hicA, Option.some.injEq] at hif; subst hif
        obtain ⟨rfl, hm⟩ := isConstVal_some hicA
        simp only [Vex.evalExpr, hvw, hm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ha
        rcases ha with ⟨_, rfl, _⟩
        have := Nat.and_le_left (n := m) (m := vb); omega
  unfold provedUpperBound at hbd
  split at hbd
  · rename_i cw cv
    by_cases hc : (Vex.validWidth cw && decide (cv < Vex.bitMod cw)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hbd; subst hbd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Vex.evalExpr, hc.1, hc.2, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨_, rfl, _⟩; omega
    · simp [hc] at hbd
  · rename_i id
    have ht := hrel.tmpsRel id
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp [hf] at hbd
    | some p =>
      rcases p with ⟨_, tb⟩; simp only [hf] at hbd ht
      cases tb with
      | val tw toff bnd =>
        cases bnd with
        | none => cases hbd
        | some k0 =>
          simp only [Option.some.injEq] at hbd; subst hbd
          obtain ⟨tv, _, _, hlu, _, htb, _, _⟩ := ht
          simp only [Vex.evalExpr, hlu, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          exact htb k0 rfl
      | _ => cases hbd
  · rename_i a b
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .withMemory l g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hb : Vex.evalExpr .withMemory l g env s1 b with
      | error _ => simp [hb] at hev
      | ok p2 =>
        rcases p2 with ⟨wb, vb, s2⟩; simp only [hb] at hev
        cases hop : Vex.evalOp "Iop_And8" [(wa, va), (wb, vb)] with
        | error _ => simp [hop] at hev
        | ok pr =>
          rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          unfold Vex.evalOp at hop; split at hop
          all_goals try (rename_i heq; simp at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
          all_goals first | cases hop | (split at hop <;> cases hop)
          exact hAnd 8 a b (Or.inl rfl) hbd ha hb
  · rename_i a b
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .withMemory l g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hb : Vex.evalExpr .withMemory l g env s1 b with
      | error _ => simp [hb] at hev
      | ok p2 =>
        rcases p2 with ⟨wb, vb, s2⟩; simp only [hb] at hev
        cases hop : Vex.evalOp "Iop_And32" [(wa, va), (wb, vb)] with
        | error _ => simp [hop] at hev
        | ok pr =>
          rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          unfold Vex.evalOp at hop; split at hop
          all_goals try (rename_i heq; simp at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
          all_goals first | cases hop | (split at hop <;> cases hop)
          exact hAnd 32 a b (Or.inr (Or.inl rfl)) hbd ha hb
  · rename_i a b
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .withMemory l g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hb : Vex.evalExpr .withMemory l g env s1 b with
      | error _ => simp [hb] at hev
      | ok p2 =>
        rcases p2 with ⟨wb, vb, s2⟩; simp only [hb] at hev
        cases hop : Vex.evalOp "Iop_And64" [(wa, va), (wb, vb)] with
        | error _ => simp [hop] at hev
        | ok pr =>
          rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          unfold Vex.evalOp at hop; split at hop
          all_goals try (rename_i heq; simp at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
          all_goals first | cases hop | (split at hop <;> cases hop)
          exact hAnd 64 a b (Or.inr (Or.inr rfl)) hbd ha hb
  · rename_i a
    cases hbd
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .withMemory l g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hop : Vex.evalOp "Iop_1Uto8" [(wa, va)] with
      | error _ => simp [hop] at hev
      | ok pr =>
        rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨_, rfl, _⟩
        unfold Vex.evalOp at hop; split at hop
        all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
        all_goals first | cases hop | (split at hop <;> cases hop)
        exact Nat.mod_lt _ (by decide)
  · rename_i a
    cases hbd
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .withMemory l g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hop : Vex.evalOp "Iop_1Uto32" [(wa, va)] with
      | error _ => simp [hop] at hev
      | ok pr =>
        rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨_, rfl, _⟩
        unfold Vex.evalOp at hop; split at hop
        all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
        all_goals first | cases hop | (split at hop <;> cases hop)
        exact Nat.mod_lt _ (by decide)
  · rename_i a
    cases hbd
    simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
    cases ha : Vex.evalExpr .withMemory l g env s0 a with
    | error _ => simp [ha] at hev
    | ok p1 =>
      rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
      cases hop : Vex.evalOp "Iop_1Uto64" [(wa, va)] with
      | error _ => simp [hop] at hev
      | ok pr =>
        rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨_, rfl, _⟩
        unfold Vex.evalOp at hop; split at hop
        all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
        all_goals first | cases hop | (split at hop <;> cases hop)
        exact Nat.mod_lt _ (by decide)
  · rename_i x
    cases hx : provedUpperBound e.tmps x with
    | none => simp [hx] at hbd
    | some kx =>
      simp only [hx] at hbd
      by_cases hle : kx ≤ 256
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hbd; subst hbd
        simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
        cases ha : Vex.evalExpr .withMemory l g env s0 x with
        | error _ => simp [ha] at hev
        | ok p1 =>
          rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
          have hva := provedUpperBound_sound_c x hrel hx ha
          cases hop : Vex.evalOp "Iop_64to8" [(wa, va)] with
          | error _ => simp [hop] at hev
          | ok pr =>
            rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨_, rfl, _⟩
            unfold Vex.evalOp at hop; split at hop
            all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
            all_goals first | cases hop | (split at hop <;> cases hop)
            rw [Nat.mod_eq_of_lt (by omega)]; exact hva
      · simp [hle] at hbd
  · rename_i x
    cases hx : provedUpperBound e.tmps x with
    | none => simp [hx] at hbd
    | some kx =>
      simp only [hx] at hbd
      by_cases hle : kx ≤ 256
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hbd; subst hbd
        simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
        cases ha : Vex.evalExpr .withMemory l g env s0 x with
        | error _ => simp [ha] at hev
        | ok p1 =>
          rcases p1 with ⟨wa, va, s1⟩; simp only [ha] at hev
          have hva := provedUpperBound_sound_c x hrel hx ha
          cases hop : Vex.evalOp "Iop_32to8" [(wa, va)] with
          | error _ => simp [hop] at hev
          | ok pr =>
            rcases pr with ⟨wr, vr⟩; simp only [hop, Except.ok.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨_, rfl, _⟩
            unfold Vex.evalOp at hop; split at hop
            all_goals try (rename_i heq; simp at heq; rcases heq with ⟨rfl, rfl⟩)
            all_goals first | cases hop | (split at hop <;> cases hop)
            rw [Nat.mod_eq_of_lt (by omega)]; exact hva
      · simp [hle] at hbd
  · rename_i cE tE fE
    cases ht : provedUpperBound e.tmps tE with
    | none => simp [ht] at hbd
    | some kt =>
      cases hf : provedUpperBound e.tmps fE with
      | none => simp [ht, hf] at hbd
      | some kf =>
        simp only [ht, hf, Option.some.injEq] at hbd; subst hbd
        simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
        cases h1 : Vex.evalExpr .withMemory l g env s0 cE with
        | error _ => simp [h1] at hev
        | ok p1 =>
          rcases p1 with ⟨cw, vc, s1⟩; simp only [h1] at hev
          by_cases hcw : (cw == 1) = true
          · simp only [hcw, ↓reduceIte] at hev
            cases h2 : Vex.evalExpr .withMemory l g env s1 tE with
            | error _ => simp [h2] at hev
            | ok p2 =>
              rcases p2 with ⟨tw, vt, s2⟩; simp only [h2] at hev
              cases h3 : Vex.evalExpr .withMemory l g env s2 fE with
              | error _ => simp [h3] at hev
              | ok p3 =>
                rcases p3 with ⟨fw, vf, s3⟩; simp only [h3] at hev
                by_cases htw : (tw == fw) = true
                · simp only [htw, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨_, rfl, _⟩
                  have hltT := provedUpperBound_sound_c tE hrel ht h2
                  have hltF := provedUpperBound_sound_c fE hrel hf h3
                  split <;> omega
                · simp [htw, throw, throwThe, MonadExceptOf.throw] at hev
          · simp [hcw, throw, throwThe, MonadExceptOf.throw] at hev
  · cases hbd
termination_by exprDepthC expr
decreasing_by
  all_goals (try subst_vars); simp [exprDepthC, exprDepthC.exprListDepth]; try omega

/-! ## Compact unary/binary single-op emission helpers -/

theorem emitUnOpC_sim {e : EmitC} {uop : Codec.Unary} {bytesOut : Nat} {a : Codec.Varnode}
    {sc : Codec.Scratch} {va vRes : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hby : bytesOut = 1 ∨ bytesOut = 4 ∨ bytesOut = 8)
    (hra : sc.read a = .ok va)
    (hw : uop.widths bytesOut a.size = true)
    (hv : uop.eval bytesOut a.size va = vRes) :
    let (u, e1) := e.freshU bytesOut
    let e2 := e1.addOp (.unary uop u a)
    ∃ sc' ops,
      e2.ops = e.ops ++ ops ∧ e2.tmps = e.tmps ∧ e2.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e2.nextU sc sc' ∧
      u.size = bytesOut ∧ VnBoundC e2.nextU u ∧ sc'.read u = .ok vRes := by
  let sc' : Codec.Scratch := { sc with temps := (e.nextU, bytesOut, vRes) :: sc.temps }
  refine ⟨sc', [.unary uop (.u e.nextU bytesOut) a], rfl, rfl, rfl, ?_,
    scratchExtC_alloc hmod htb bytesOut vRes, rfl,
    fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOp]; omega,
    scratchC_read_u_eq⟩
  rw [runPureOpsC_unary uop vRes hra (scratchC_write_u hmod hby) hw hv]
  exact runPureOpsC_nil sc'

private theorem emitBinOpC_sim {e : EmitC} {bop : Codec.Binary} {bytesOut : Nat}
    {a b : Codec.Varnode} {sc : Codec.Scratch} {va vb vRes : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hby : bytesOut = 1 ∨ bytesOut = 4 ∨ bytesOut = 8)
    (hra : sc.read a = .ok va) (hrb : sc.read b = .ok vb)
    (hw : bop.widths bytesOut a.size b.size = true)
    (hv : bop.eval a.size va vb = vRes) :
    let (u, e1) := e.freshU bytesOut
    let e2 := e1.addOp (.binary bop u a b)
    ∃ sc' ops,
      e2.ops = e.ops ++ ops ∧ e2.tmps = e.tmps ∧ e2.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e2.nextU sc sc' ∧
      u.size = bytesOut ∧ VnBoundC e2.nextU u ∧ sc'.read u = .ok vRes := by
  let sc' : Codec.Scratch := { sc with temps := (e.nextU, bytesOut, vRes) :: sc.temps }
  refine ⟨sc', [.binary bop (.u e.nextU bytesOut) a b], rfl, rfl, rfl, ?_,
    scratchExtC_alloc hmod htb bytesOut vRes, rfl,
    fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOp]; omega,
    scratchC_read_u_eq⟩
  rw [runPureOpsC_binary bop vRes hra hrb (scratchC_write_u hmod hby) hw hv]
  exact runPureOpsC_nil sc'

private theorem evalExprC_1arg {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s0 s' : State}
    {name : String} {a : Vex.Raw.Expr} {w v : Nat}
    (hev : Vex.evalExpr .withMemory l g env s0 (.op name [a]) = .ok (w, v, s')) :
    ∃ wa va, Vex.evalExpr .withMemory l g env s0 a = .ok (wa, va, s') ∧
      Vex.evalOp name [(wa, va)] = .ok (w, v) := by
  simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
  generalize ha : Vex.evalExpr .withMemory l g env s0 a = rA at hev
  cases rA with
  | error _ => cases hev
  | ok p =>
    rcases p with ⟨wa, va, s1⟩
    dsimp only at hev
    generalize hop : Vex.evalOp name [(wa, va)] = rOp at hev
    cases rOp with
    | error _ => cases hev
    | ok pr =>
      rcases pr with ⟨wr, vr⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      exact ⟨wa, va, rfl, hop⟩

private theorem evalExprC_2arg {l : Layout} {g : Vex.Guest} {env : Vex.TempEnv} {s0 s' : State}
    {name : String} {a b : Vex.Raw.Expr} {w v : Nat}
    (hev : Vex.evalExpr .withMemory l g env s0 (.op name [a, b]) = .ok (w, v, s')) :
    ∃ wa va wb vb s1,
      Vex.evalExpr .withMemory l g env s0 a = .ok (wa, va, s1) ∧
      Vex.evalExpr .withMemory l g env s1 b = .ok (wb, vb, s') ∧
      Vex.evalOp name [(wa, va), (wb, vb)] = .ok (w, v) := by
  simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
  generalize ha : Vex.evalExpr .withMemory l g env s0 a = rA at hev
  cases rA with
  | error _ => cases hev
  | ok p1 =>
    rcases p1 with ⟨wa, va, s1⟩
    dsimp only at hev
    generalize hb : Vex.evalExpr .withMemory l g env s1 b = rB at hev
    cases rB with
    | error _ => cases hev
    | ok p2 =>
      rcases p2 with ⟨wb, vb, s2⟩
      dsimp only at hev
      generalize hop : Vex.evalOp name [(wa, va), (wb, vb)] = rOp at hev
      cases rOp with
      | error _ => cases hev
      | ok pr =>
        rcases pr with ⟨wr, vr⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        exact ⟨wa, va, wb, vb, s1, rfl, hb, hop⟩

private theorem codecRegOfGet_sim {offset width : Nat} {reg : Codec.Varnode}
    {e : EmitC} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Codec.Scratch} {v : Nat}
    (hrel : VexEmitCRel e g env sc)
    (hreg : codecRegOfGet offset width = .ok reg)
    (hrd : g.read offset width = .ok v) :
    ∃ bytes, bitsToBytes width = .ok bytes ∧ reg.size = bytes ∧ sc.read reg = .ok v ∧ v < Vex.bitMod width := by
  unfold codecRegOfGet at hreg
  unfold Vex.Guest.read at hrd
  by_cases hrip : offset == Vex.offRIP
  · simp [hrip] at hreg
  simp only [hrip, Bool.false_eq_true, ↓reduceIte] at hreg hrd
  by_cases hw64 : width == 64
  · have hwEq : width = 64 := by simpa using hw64
    subst hwEq
    simp only [beq_self_eq_true, ↓reduceIte] at hreg hrd
    by_cases h1 : offset == Vex.offRAX
    · simp only [h1, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.rax_eq], hrel.rax_lt⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h2 : offset == Vex.offRCX
    · simp only [h2, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.rcx_eq], hrel.rcx_lt⟩
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h3 : offset == Vex.offRDX
    · simp only [h3, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.rdx_eq], hrel.rdx_lt⟩
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h4 : offset == Vex.offRSP
    · simp only [h4, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.rsp_eq], hrel.rsp_lt⟩
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h5 : offset == Vex.offRSI
    · simp only [h5, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.rsi_eq], hrel.rsi_lt⟩
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h6 : offset == Vex.offRDI
    · simp only [h6, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.rdi_eq], hrel.rdi_lt⟩
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h7 : offset == Vex.offR8
    · simp only [h7, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.r8_eq], hrel.r8_lt⟩
    simp only [h7, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h8 : offset == Vex.offR9
    · simp only [h8, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨8, rfl, rfl, by simp [Codec.Scratch.read, hrel.r9_eq], hrel.r9_lt⟩
    simp [h8] at hreg
  simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hreg hrd
  by_cases hw32 : width == 32
  · have hwEq : width = 32 := by simpa using hw32
    subst hwEq
    simp only [beq_self_eq_true, ↓reduceIte] at hreg hrd
    have hlt32 : ∀ x, x % Vex.bitMod 32 < Vex.bitMod 32 := fun x => Nat.mod_lt x (by decide)
    by_cases h1 : offset == Vex.offRAX
    · simp only [h1, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨4, rfl, rfl, by simp [Codec.Scratch.read, hrel.rax_eq, Codec.modulus, Vex.bitMod], hlt32 _⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h2 : offset == Vex.offRCX
    · simp only [h2, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨4, rfl, rfl, by simp [Codec.Scratch.read, hrel.rcx_eq, Codec.modulus, Vex.bitMod], hlt32 _⟩
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h3 : offset == Vex.offRDX
    · simp only [h3, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨4, rfl, rfl, by simp [Codec.Scratch.read, hrel.rdx_eq, Codec.modulus, Vex.bitMod], hlt32 _⟩
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h4 : offset == Vex.offRSI
    · simp only [h4, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨4, rfl, rfl, by simp [Codec.Scratch.read, hrel.rsi_eq, Codec.modulus, Vex.bitMod], hlt32 _⟩
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h5 : offset == Vex.offR8
    · simp only [h5, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨4, rfl, rfl, by simp [Codec.Scratch.read, hrel.r8_eq, Codec.modulus, Vex.bitMod], hlt32 _⟩
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h6 : offset == Vex.offR9
    · simp only [h6, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨4, rfl, rfl, by simp [Codec.Scratch.read, hrel.r9_eq, Codec.modulus, Vex.bitMod], hlt32 _⟩
    simp [h6] at hreg
  simp only [hw32, Bool.false_eq_true, ↓reduceIte] at hreg hrd
  by_cases hw8 : width == 8
  · have hwEq : width = 8 := by simpa using hw8
    subst hwEq
    simp only [beq_self_eq_true, ↓reduceIte] at hreg hrd
    have hlt8 : ∀ x, x % 256 < Vex.bitMod 8 := fun x => Nat.mod_lt x (by decide)
    by_cases h1 : offset == Vex.offRAX
    · simp only [h1, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨1, rfl, rfl, by simp [Codec.Scratch.read, hrel.rax_eq], hlt8 _⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h2 : offset == Vex.offRCX
    · simp only [h2, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨1, rfl, rfl, by simp [Codec.Scratch.read, hrel.rcx_eq], hlt8 _⟩
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h3 : offset == Vex.offRDX
    · simp only [h3, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨1, rfl, rfl, by simp [Codec.Scratch.read, hrel.rdx_eq], hlt8 _⟩
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h4 : offset == Vex.offRSI
    · simp only [h4, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨1, rfl, rfl, by simp [Codec.Scratch.read, hrel.rsi_eq], hlt8 _⟩
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hreg hrd
    by_cases h5 : offset == Vex.offR8
    · simp only [h5, ↓reduceIte, Except.ok.injEq] at hreg hrd; subst hreg; subst hrd
      exact ⟨1, rfl, rfl, by simp [Codec.Scratch.read, hrel.r8_eq], hlt8 _⟩
    simp [h5] at hreg
  · simp [hw8] at hreg

/-! ## Unary & binary operator simulation (`lowerOpC_1arg_sim`, `lowerOpC_2arg_sim`) -/

private theorem evalOp_1Uto8_c (a : Nat) : Vex.evalOp "Iop_1Uto8" [(1, a)] = .ok (8, a % 2) := rfl
private theorem evalOp_1Uto32_c (a : Nat) : Vex.evalOp "Iop_1Uto32" [(1, a)] = .ok (32, a % 2) := rfl
private theorem evalOp_1Uto64_c (a : Nat) : Vex.evalOp "Iop_1Uto64" [(1, a)] = .ok (64, a % 2) := rfl
private theorem evalOp_8Uto32_c (a : Nat) : Vex.evalOp "Iop_8Uto32" [(8, a)] = .ok (32, a % 256) := rfl
private theorem evalOp_8Uto64_c (a : Nat) : Vex.evalOp "Iop_8Uto64" [(8, a)] = .ok (64, a % 256) := rfl
private theorem evalOp_8Sto32_c (a : Nat) : Vex.evalOp "Iop_8Sto32" [(8, a)] = .ok (32, if a < 128 then a else Vex.bitMod 32 - 256 + a) := rfl
private theorem evalOp_8Sto64_c (a : Nat) : Vex.evalOp "Iop_8Sto64" [(8, a)] = .ok (64, if a < 128 then a else Vex.bitMod 64 - 256 + a) := rfl
private theorem evalOp_32Uto64_c (a : Nat) : Vex.evalOp "Iop_32Uto64" [(32, a)] = .ok (64, a % Vex.bitMod 32) := rfl
private theorem evalOp_32Sto64_c (a : Nat) : Vex.evalOp "Iop_32Sto64" [(32, a)] = .ok (64, if a < Vex.bitMod 31 then a else Vex.bitMod 64 - Vex.bitMod 32 + a) := rfl
private theorem evalOp_64to32_c (a : Nat) : Vex.evalOp "Iop_64to32" [(64, a)] = .ok (32, a % Vex.bitMod 32) := rfl
private theorem evalOp_64to8_c (a : Nat) : Vex.evalOp "Iop_64to8" [(64, a)] = .ok (8, a % 256) := rfl
private theorem evalOp_32to8_c (a : Nat) : Vex.evalOp "Iop_32to8" [(32, a)] = .ok (8, a % 256) := rfl
private theorem evalOp_64to1_c (a : Nat) : Vex.evalOp "Iop_64to1" [(64, a)] = .ok (1, a % 2) := rfl
private theorem evalOp_32to1_c (a : Nat) : Vex.evalOp "Iop_32to1" [(32, a)] = .ok (1, a % 2) := rfl
private theorem evalOp_not1_c (a : Nat) : Vex.evalOp "Iop_Not1" [(1, a)] = .ok (1, if a % 2 == 0 then 1 else 0) := rfl


private theorem evalOp_1arg_mem_c {name : String} {wa va wr vr : Nat}
    (hop : Vex.evalOp name [(wa, va)] = .ok (wr, vr)) :
    name = "Iop_Not64" ∨
    name = "Iop_1Uto8" ∨ name = "Iop_1Uto32" ∨ name = "Iop_1Uto64" ∨ name = "Iop_Not1" ∨
    name = "Iop_8Uto32" ∨ name = "Iop_8Uto64" ∨ name = "Iop_8Sto32" ∨ name = "Iop_8Sto64" ∨
    name = "Iop_32Uto64" ∨ name = "Iop_32Sto64" ∨ name = "Iop_32to8" ∨ name = "Iop_32to1" ∨
    name = "Iop_64to32" ∨ name = "Iop_64to8" ∨ name = "Iop_64to1" := by
  unfold Vex.evalOp at hop
  split at hop
  · split at hop <;> (try cases hop) <;> decide
  · split at hop <;> (try cases hop) <;> decide
  · split at hop <;> (try cases hop) <;> decide
  · split at hop <;> (try cases hop) <;> decide
  all_goals first | cases hop | (rename_i heq; cases heq)

private theorem lowerOpC_1arg_sim {l : Layout} {e e' : EmitC}
    {sc : Codec.Scratch} {s0 s' : State} {name : String} {a : Vex.Raw.Expr}
    {w wr vr wa va : Nat} {vn : Codec.Varnode}
    (hlo : lowerOpC e name [a] = .ok (w, vn, e'))
    (hop : Vex.evalOp name [(wa, va)] = .ok (wr, vr))
    (ihA : ∀ {eA : EmitC} {wA : Nat} {vA : Codec.Varnode},
      lowerExprC e a = .ok (wA, vA, eA) →
      ∃ scA opsA bytesA,
        eA.ops = e.ops ++ opsA ∧ eA.tmps = e.tmps ∧ eA.pending = e.pending ∧
        bitsToBytes wA = .ok bytesA ∧
        runMemOpsC l opsA sc s0 = .ok (scA, s') ∧
        ScratchExtC e.nextU eA.nextU sc scA ∧
        wA = wa ∧ vA.size = bytesA ∧ VnBoundC eA.nextU vA ∧
        scA.read vA = .ok va ∧ va < Vex.bitMod wa) :
    ∃ sc' ops bytes,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      bitsToBytes w = .ok bytes ∧
      runMemOpsC l ops sc s0 = .ok (sc', s') ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      w = wr ∧ vn.size = bytes ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok vr ∧ vr < Vex.bitMod wr := by
  have hMod : ∀ (x m : Nat), x < m → x % m = x := fun _ _ h => Nat.mod_eq_of_lt h
  have h1a : ∀ {wIn : Nat} {vA : Codec.Varnode} {eA : EmitC} {wA : Nat},
      lowerExprC e a = .ok (wA, vA, eA) → wA = wIn →
      ∃ scA opsA bytesA,
        eA.ops = e.ops ++ opsA ∧ eA.tmps = e.tmps ∧ eA.pending = e.pending ∧
        bitsToBytes wIn = .ok bytesA ∧
        runMemOpsC l opsA sc s0 = .ok (scA, s') ∧
        ScratchExtC e.nextU eA.nextU sc scA ∧
        wa = wIn ∧ vA.size = bytesA ∧ VnBoundC eA.nextU vA ∧
        scA.read vA = .ok va ∧ va < Vex.bitMod wIn := by
    intro wIn vA eA wA hle heq; subst heq
    obtain ⟨scA, opsA, bytesA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ihA hle
    subst h7; exact ⟨scA, opsA, bytesA, h1, h2, h3, h4, h5, h6, rfl, h8, h9, h10, h11⟩
  have hStdUn : ∀ (wIn wOut bOut : Nat) (uop : Codec.Unary),
      (bOut = 1 ∨ bOut = 4 ∨ bOut = 8) →
      bitsToBytes wOut = .ok bOut →
      (∀ bIn, bitsToBytes wIn = .ok bIn → uop.widths bOut bIn = true) →
      (do
        let (wA, vA, eA) ← lowerExprC e a
        unless wA == wIn do throw (BridgeError.typeMismatch wIn wA)
        let (u, eB) := eA.freshU bOut
        return (wOut, u, eB.addOp (.unary uop u vA)) : Except BridgeError _) = .ok (w, vn, e') →
      (∀ bIn, bitsToBytes wIn = .ok bIn → wa = wIn → va < Vex.bitMod wIn →
        wr = wOut ∧ uop.eval bOut bIn va = vr ∧ vr < Vex.bitMod wOut) →
      ∃ sc' ops bytes,
        e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
        bitsToBytes w = .ok bytes ∧ runMemOpsC l ops sc s0 = .ok (sc', s') ∧
        ScratchExtC e.nextU e'.nextU sc sc' ∧ w = wr ∧ vn.size = bytes ∧
        VnBoundC e'.nextU vn ∧ sc'.read vn = .ok vr ∧ vr < Vex.bitMod wr := by
    intro wIn wOut bOut uop hbOut hbbOut hwd hdo hEval
    cases hle : lowerExprC e a with
    | error _ => simp [hle, Except.bind, bind] at hdo
    | ok rA =>
      rcases rA with ⟨wA, vA, eA⟩; simp only [hle, Except.bind, bind] at hdo
      by_cases hw : (wA == wIn) = true
      · have hw' : wA = wIn := by simpa using hw
        simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
        rcases hdo with ⟨rfl, rfl, rfl⟩
        obtain ⟨scA, opsA, bIn, h1, h2, h3, h4, h5, h6, hwa, h8, _, h10, h11⟩ := h1a hle hw'
        obtain ⟨hwr, hval, hlt⟩ := hEval bIn h4 hwa h11
        obtain ⟨scB, opsB, hb1, hb2, hb3, hbRun, hbExt, hbSz, hbBd, hbRd⟩ :=
          emitUnOpC_sim (e := eA) (uop := uop) (bytesOut := bOut) (vRes := vr) h6.mod8 h6.tempsBound hbOut h10
            (by rw [h8]; exact hwd bIn h4) (by rw [h8]; exact hval)
        dsimp only [EmitC.freshU] at hb1 hb2 hb3 hbExt hbSz hbBd hbRd ⊢
        refine ⟨scB, opsA ++ opsB, bOut, by rw [hb1, h1, List.append_assoc], hb2.trans h2, hb3.trans h3,
          hbbOut, by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hbRun, h6.trans hbExt,
          hwr.symm, hbSz, hbBd, hbRd, by rw [hwr]; exact hlt⟩
      · simp [hw, throw, throwThe, MonadExceptOf.throw] at hdo
  rcases evalOp_1arg_mem_c hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hno : lowerOpC e "Iop_Not64" [a] = .error (.unsupportedOp "Iop_Not64" 1) := rfl
    rw [hno] at hlo; cases hlo
  · -- Iop_1Uto8
    change (do
      let (wA, vA, eA) ← lowerExprC e a
      unless wA == 1 do throw (.typeMismatch 1 wA)
      return (8, vA, eA) : Except BridgeError _) = _ at hlo
    cases hle : lowerExprC e a with | error _ => simp [hle, Except.bind, bind] at hlo | ok rA =>
    rcases rA with ⟨wA, vA, eA⟩; simp only [hle, Except.bind, bind] at hlo
    by_cases hw : (wA == 1) = true
    · have hw' : wA = 1 := by simpa using hw
      simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      obtain ⟨scA, opsA, bIn, h1, h2, h3, h4, h5, h6, rfl, h8, h9, h10, h11⟩ := h1a hle hw'
      cases h4; rw [evalOp_1Uto8_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      exact ⟨scA, opsA, 1, h1, h2, h3, rfl, h5, h6, rfl, h8, h9, by rw [hMod va 2 h11]; exact h10,
        Nat.lt_trans (Nat.mod_lt va (by decide)) (by decide)⟩
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hlo
  · -- Iop_1Uto32
    exact hStdUn 1 32 4 .INT_ZEXT (Or.inr (Or.inl rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_1Uto32_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, (hMod va 2 h11).symm, Nat.lt_trans (Nat.mod_lt va (by decide)) (by decide)⟩)
  · -- Iop_1Uto64
    exact hStdUn 1 64 8 .INT_ZEXT (Or.inr (Or.inr rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_1Uto64_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, (hMod va 2 h11).symm, Nat.lt_trans (Nat.mod_lt va (by decide)) (by decide)⟩)
  · -- Iop_Not1
    exact hStdUn 1 1 1 .BOOL_NEGATE (Or.inl rfl) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_not1_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_, by split <;> decide⟩
        change (if va = 0 then 1 else 0) = if va % 2 == 0 then 1 else 0
        rw [hMod va 2 h11]; by_cases h0 : va = 0 <;> simp [h0])
  · -- Iop_8Uto32
    exact hStdUn 8 32 4 .INT_ZEXT (Or.inr (Or.inl rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_8Uto32_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, (hMod va 256 h11).symm, Nat.lt_trans (Nat.mod_lt va (by decide)) (by decide)⟩)
  · -- Iop_8Uto64
    exact hStdUn 8 64 8 .INT_ZEXT (Or.inr (Or.inr rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_8Uto64_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, (hMod va 256 h11).symm, Nat.lt_trans (Nat.mod_lt va (by decide)) (by decide)⟩)
  · -- Iop_8Sto32
    exact hStdUn 8 32 4 .INT_SEXT (Or.inr (Or.inl rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_8Sto32_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by split <;> (unfold Vex.bitMod at *; omega)⟩)
  · -- Iop_8Sto64
    exact hStdUn 8 64 8 .INT_SEXT (Or.inr (Or.inr rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_8Sto64_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by split <;> (unfold Vex.bitMod at *; omega)⟩)
  · -- Iop_32Uto64
    exact hStdUn 32 64 8 .INT_ZEXT (Or.inr (Or.inr rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_32Uto64_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, (hMod va (Vex.bitMod 32) h11).symm, Nat.lt_trans (Nat.mod_lt va (by decide)) (by decide)⟩)
  · -- Iop_32Sto64
    exact hStdUn 32 64 8 .INT_SEXT (Or.inr (Or.inr rfl)) rfl (fun _ h => by cases h; rfl) hlo
      (fun bIn h hwa h11 => by
        subst hwa; cases h; rw [evalOp_32Sto64_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by split <;> (unfold Vex.bitMod at *; omega)⟩)
  · -- Iop_32to8
    change (do
      let (wA, vA, eA) ← lowerExprC e a
      unless wA == 32 do throw (.typeMismatch 32 wA)
      let (u8, eB) := eA.freshU 8
      let eC := eB.addOp (.unary .INT_ZEXT u8 vA)
      let (u1, eD) := eC.emitTrunc64to8 u8
      return (8, u1, eD) : Except BridgeError _) = _ at hlo
    cases hle : lowerExprC e a with | error _ => simp [hle, Except.bind, bind] at hlo | ok rA =>
    rcases rA with ⟨wA, vA, eA⟩; simp only [hle, Except.bind, bind] at hlo
    by_cases hw : (wA == 32) = true
    · have hw' : wA = 32 := by simpa using hw
      simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      obtain ⟨scA, opsA, bIn, h1, h2, h3, h4, h5, h6, rfl, h8, _, h10, _⟩ := h1a hle hw'
      cases h4; rw [evalOp_32to8_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      obtain ⟨scB, opsB, hb1, hb2, hb3, hbRun, hbExt, hbSz, hbBd, hbRd⟩ :=
        emitUnOpC_sim (e := eA) (uop := .INT_ZEXT) (bytesOut := 8) (vRes := va) h6.mod8 h6.tempsBound (Or.inr (Or.inr rfl)) h10 (by rw [h8]; rfl) rfl
      let eB := (eA.freshU 8).2.addOp (.unary .INT_ZEXT (eA.freshU 8).1 vA)
      obtain ⟨scC, opsC, hc1, hc2, hc3, hcRun, hcExt, hcSz, hcBd, hcRd⟩ :=
        emitTrunc64to8C_sim (e := eB) hbExt.mod8 hbExt.tempsBound hbSz hbBd hbRd
      dsimp only [EmitC.freshU, eB] at hb1 hb2 hb3 hbExt hc1 hc2 hc3 hcExt hcSz hcBd hcRd ⊢
      refine ⟨scC, opsA ++ opsB ++ opsC, 1, by rw [hc1, hb1, h1]; simp [List.append_assoc],
        hc2.trans (hb2.trans h2), hc3.trans (hb3.trans h3), rfl,
        by rw [runMemOpsC_append (runMemOpsC_append h5 |>.trans (runMemOpsC_of_pure hbRun))]; exact runMemOpsC_of_pure hcRun,
        h6.trans (hbExt.trans hcExt), rfl, hcSz, hcBd, hcRd, Nat.mod_lt va (by decide)⟩
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hlo
  · -- Iop_32to1
    change (do
      let (wA, vA, eA) ← lowerExprC e a
      unless wA == 32 do throw (.typeMismatch 32 wA)
      let (uBit, eB) := eA.freshU 4
      let (uRes, eC) := eB.freshU 1
      return (1, uRes, eC.addOps [.binary .INT_AND uBit vA (.k 4 1), .binary .INT_NOTEQUAL uRes uBit (.k 4 0)]) : Except BridgeError _) = _ at hlo
    cases hle : lowerExprC e a with | error _ => simp [hle, Except.bind, bind] at hlo | ok rA =>
    rcases rA with ⟨wA, vA, eA⟩; simp only [hle, Except.bind, bind] at hlo
    by_cases hw : (wA == 32) = true
    · have hw' : wA = 32 := by simpa using hw
      simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      obtain ⟨scA, opsA, bIn, h1, h2, h3, h4, h5, h6, rfl, h8, _, h10, _⟩ := h1a hle hw'
      cases h4; rw [evalOp_32to1_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      let sc1 : Codec.Scratch := { scA with temps := (eA.nextU, 4, va &&& 1) :: scA.temps }
      let sc2 : Codec.Scratch := { sc1 with temps := (eA.nextU + 8, 1, if (va &&& 1) = 0 then 0 else 1) :: sc1.temps }
      have hmodA := h6.mod8
      have he1 := scratchExtC_alloc hmodA h6.tempsBound 4 (va &&& 1)
      have he2 := scratchExtC_alloc (b := eA.nextU + 8) (by omega) he1.tempsBound 1 (if (va &&& 1) = 0 then 0 else 1)
      have hrun : runPureOpsC [.binary .INT_AND (.u eA.nextU 4) vA (.k 4 1),
          .binary .INT_NOTEQUAL (.u (eA.nextU + 8) 1) (.u eA.nextU 4) (.k 4 0)] scA = .ok sc2 := by
        rw [runPureOpsC_binary .INT_AND (va &&& 1) h10 (scratchC_read_k (Or.inr (Or.inl rfl)) (by decide))
          (scratchC_write_u hmodA (Or.inr (Or.inl rfl))) (by rw [h8]; rfl) rfl]
        rw [runPureOpsC_binary .INT_NOTEQUAL (if (va &&& 1) = 0 then 0 else 1)
          (scratchC_read_u_eq (v := va &&& 1)) (scratchC_read_k (Or.inr (Or.inl rfl)) (by decide))
          (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]; exact runPureOpsC_nil sc2
      have hbit : (if (va &&& 1) = 0 then 0 else 1) = va % 2 := by
        rw [Nat.and_one_is_mod]; have := Nat.mod_lt va (by decide : 0 < 2); split <;> omega
      refine ⟨sc2, opsA ++ [.binary .INT_AND (.u eA.nextU 4) vA (.k 4 1),
          .binary .INT_NOTEQUAL (.u (eA.nextU + 8) 1) (.u eA.nextU 4) (.k 4 0)], 1,
        by simp [EmitC.freshU, EmitC.addOps, h1, List.append_assoc], h2, h3, rfl,
        by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hrun, h6.trans (he1.trans he2), rfl, rfl,
        fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega,
        by rw [← hbit]; exact scratchC_read_u_eq, Nat.mod_lt va (by decide)⟩
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hlo
  · -- Iop_64to32
    change (do
      let (wA, vA, eA) ← lowerExprC e a
      unless wA == 64 do throw (.typeMismatch 64 wA)
      let (u, eB) := eA.emitTrunc64to32 vA
      return (32, u, eB) : Except BridgeError _) = _ at hlo
    cases hle : lowerExprC e a with | error _ => simp [hle, Except.bind, bind] at hlo | ok rA =>
    rcases rA with ⟨wA, vA, eA⟩; simp only [hle, Except.bind, bind] at hlo
    by_cases hw : (wA == 64) = true
    · have hw' : wA = 64 := by simpa using hw
      simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      obtain ⟨scA, opsA, bIn, h1, h2, h3, h4, h5, h6, rfl, h8, h9, h10, _⟩ := h1a hle hw'
      cases h4; rw [evalOp_64to32_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      obtain ⟨scB, opsB, hb1, hb2, hb3, hbRun, hbExt, hbSz, hbBd, hbRd⟩ :=
        emitTrunc64to32C_sim h6.mod8 h6.tempsBound h8 h9 h10
      refine ⟨scB, opsA ++ opsB, 4, by rw [hb1, h1, List.append_assoc], hb2.trans h2, hb3.trans h3, rfl,
        by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hbRun, h6.trans hbExt, rfl, hbSz, hbBd, hbRd,
        Nat.mod_lt va (by decide)⟩
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hlo
  · -- Iop_64to8
    change (do
      let (wA, vA, eA) ← lowerExprC e a
      unless wA == 64 do throw (.typeMismatch 64 wA)
      let (u, eB) := eA.emitTrunc64to8 vA
      return (8, u, eB) : Except BridgeError _) = _ at hlo
    cases hle : lowerExprC e a with | error _ => simp [hle, Except.bind, bind] at hlo | ok rA =>
    rcases rA with ⟨wA, vA, eA⟩; simp only [hle, Except.bind, bind] at hlo
    by_cases hw : (wA == 64) = true
    · have hw' : wA = 64 := by simpa using hw
      simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      obtain ⟨scA, opsA, bIn, h1, h2, h3, h4, h5, h6, rfl, h8, h9, h10, _⟩ := h1a hle hw'
      cases h4; rw [evalOp_64to8_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      obtain ⟨scB, opsB, hb1, hb2, hb3, hbRun, hbExt, hbSz, hbBd, hbRd⟩ :=
        emitTrunc64to8C_sim h6.mod8 h6.tempsBound h8 h9 h10
      refine ⟨scB, opsA ++ opsB, 1, by rw [hb1, h1, List.append_assoc], hb2.trans h2, hb3.trans h3, rfl,
        by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hbRun, h6.trans hbExt, rfl, hbSz, hbBd, hbRd,
        Nat.mod_lt va (by decide)⟩
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hlo
  · -- Iop_64to1
    change (do
      let (wA, vA, eA) ← lowerExprC e a
      unless wA == 64 do throw (.typeMismatch 64 wA)
      let (uBit, eB) := eA.freshU 8
      let (uRes, eC) := eB.freshU 1
      return (1, uRes, eC.addOps [.binary .INT_AND uBit vA (.k 8 1), .binary .INT_NOTEQUAL uRes uBit (.k 8 0)]) : Except BridgeError _) = _ at hlo
    cases hle : lowerExprC e a with | error _ => simp [hle, Except.bind, bind] at hlo | ok rA =>
    rcases rA with ⟨wA, vA, eA⟩; simp only [hle, Except.bind, bind] at hlo
    by_cases hw : (wA == 64) = true
    · have hw' : wA = 64 := by simpa using hw
      simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      obtain ⟨scA, opsA, bIn, h1, h2, h3, h4, h5, h6, rfl, h8, _, h10, _⟩ := h1a hle hw'
      cases h4; rw [evalOp_64to1_c] at hop; simp only [Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      let sc1 : Codec.Scratch := { scA with temps := (eA.nextU, 8, va &&& 1) :: scA.temps }
      let sc2 : Codec.Scratch := { sc1 with temps := (eA.nextU + 8, 1, if (va &&& 1) = 0 then 0 else 1) :: sc1.temps }
      have hmodA := h6.mod8
      have he1 := scratchExtC_alloc hmodA h6.tempsBound 8 (va &&& 1)
      have he2 := scratchExtC_alloc (b := eA.nextU + 8) (by omega) he1.tempsBound 1 (if (va &&& 1) = 0 then 0 else 1)
      have hrun : runPureOpsC [.binary .INT_AND (.u eA.nextU 8) vA (.k 8 1),
          .binary .INT_NOTEQUAL (.u (eA.nextU + 8) 1) (.u eA.nextU 8) (.k 8 0)] scA = .ok sc2 := by
        rw [runPureOpsC_binary .INT_AND (va &&& 1) h10 (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
          (scratchC_write_u hmodA (Or.inr (Or.inr rfl))) (by rw [h8]; rfl) rfl]
        rw [runPureOpsC_binary .INT_NOTEQUAL (if (va &&& 1) = 0 then 0 else 1)
          (scratchC_read_u_eq (v := va &&& 1)) (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
          (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]; exact runPureOpsC_nil sc2
      have hbit : (if (va &&& 1) = 0 then 0 else 1) = va % 2 := by
        rw [Nat.and_one_is_mod]; have := Nat.mod_lt va (by decide : 0 < 2); split <;> omega
      refine ⟨sc2, opsA ++ [.binary .INT_AND (.u eA.nextU 8) vA (.k 8 1),
          .binary .INT_NOTEQUAL (.u (eA.nextU + 8) 1) (.u eA.nextU 8) (.k 8 0)], 1,
        by simp [EmitC.freshU, EmitC.addOps, h1, List.append_assoc], h2, h3, rfl,
        by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hrun, h6.trans (he1.trans he2), rfl, rfl,
        fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega,
        by rw [← hbit]; exact scratchC_read_u_eq, Nat.mod_lt va (by decide)⟩
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hlo

private theorem evalOp_2arg_mem_c {name : String} {wa va wb vb wr vr : Nat}
    (hop : Vex.evalOp name [(wa, va), (wb, vb)] = .ok (wr, vr)) :
    name = "Iop_Add8" ∨ name = "Iop_Sub8" ∨ name = "Iop_Mul8" ∨
    name = "Iop_And8" ∨ name = "Iop_Or8" ∨ name = "Iop_Xor8" ∨
    name = "Iop_Shr8" ∨ name = "Iop_Shl8" ∨ name = "Iop_CmpEQ8" ∨ name = "Iop_CmpNE8" ∨
    name = "Iop_Add32" ∨ name = "Iop_Sub32" ∨ name = "Iop_Mul32" ∨
    name = "Iop_And32" ∨ name = "Iop_Or32" ∨ name = "Iop_Xor32" ∨
    name = "Iop_CmpEQ32" ∨ name = "Iop_CmpNE32" ∨ name = "Iop_CmpLT32U" ∨ name = "Iop_CmpLT32S" ∨
    name = "Iop_Shr32" ∨ name = "Iop_Shl32" ∨
    name = "Iop_Add64" ∨ name = "Iop_Sub64" ∨ name = "Iop_Mul64" ∨
    name = "Iop_And64" ∨ name = "Iop_Or64" ∨ name = "Iop_Xor64" ∨
    name = "Iop_CmpEQ64" ∨ name = "Iop_CmpNE64" ∨ name = "Iop_CmpLT64U" ∨ name = "Iop_CmpLE64U" ∨
    name = "Iop_CmpLT64S" ∨ name = "Iop_Shr64" ∨ name = "Iop_Shl64" := by
  unfold Vex.evalOp at hop
  split at hop
  all_goals try (rename_i heq; cases heq)
  all_goals try cases hop
  all_goals (split at hop <;> (try cases hop) <;> first | decide | (split at hop <;> (try cases hop) <;> decide))

private theorem and_lt_bitMod {w a b : Nat} (ha : a < Vex.bitMod w) : a &&& b < Vex.bitMod w :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

private theorem or_lt_bitMod {w a b : Nat} (ha : a < Vex.bitMod w) (hb : b < Vex.bitMod w) :
    a ||| b < Vex.bitMod w := by
  unfold Vex.bitMod at *; exact Nat.or_lt_two_pow ha hb

private theorem xor_lt_bitMod {w a b : Nat} (ha : a < Vex.bitMod w) (hb : b < Vex.bitMod w) :
    a ^^^ b < Vex.bitMod w := by
  unfold Vex.bitMod at *; exact Nat.xor_lt_two_pow ha hb

private theorem shr_lt_bitMod {w a b : Nat} (ha : a < Vex.bitMod w) :
    a / 2 ^ b < Vex.bitMod w :=
  Nat.lt_of_le_of_lt (Nat.div_le_self a (2 ^ b)) ha

private theorem lowerOpC_2arg_sim {l : Layout} {e e' : EmitC} {g : Vex.Guest} {env : Vex.TempEnv}
    {sc : Codec.Scratch} {s0 s1 s' : State} {name : String} {a b : Vex.Raw.Expr}
    {w wr vr wa va wb vb : Nat} {vn : Codec.Varnode}
    (hrel : VexEmitCRel e g env sc)
    (hlo : lowerOpC e name [a, b] = .ok (w, vn, e'))
    (hbEv : Vex.evalExpr .withMemory l g env s1 b = .ok (wb, vb, s'))
    (hop : Vex.evalOp name [(wa, va), (wb, vb)] = .ok (wr, vr))
    (ihA : ∀ {eA : EmitC} {wA : Nat} {vA : Codec.Varnode},
      lowerExprC e a = .ok (wA, vA, eA) →
      ∃ scA opsA bytesA,
        eA.ops = e.ops ++ opsA ∧ eA.tmps = e.tmps ∧ eA.pending = e.pending ∧
        bitsToBytes wA = .ok bytesA ∧
        runMemOpsC l opsA sc s0 = .ok (scA, s1) ∧
        ScratchExtC e.nextU eA.nextU sc scA ∧
        wA = wa ∧ vA.size = bytesA ∧ VnBoundC eA.nextU vA ∧
        scA.read vA = .ok va ∧ va < Vex.bitMod wa)
    (ihB : ∀ {eA eB : EmitC} {scA : Codec.Scratch} {wB : Nat} {vB : Codec.Varnode},
      VexEmitCRel eA g env scA →
      lowerExprC eA b = .ok (wB, vB, eB) →
      ∃ scB opsB bytesB,
        eB.ops = eA.ops ++ opsB ∧ eB.tmps = eA.tmps ∧ eB.pending = eA.pending ∧
        bitsToBytes wB = .ok bytesB ∧
        runMemOpsC l opsB scA s1 = .ok (scB, s') ∧
        ScratchExtC eA.nextU eB.nextU scA scB ∧
        wB = wb ∧ vB.size = bytesB ∧ VnBoundC eB.nextU vB ∧
        scB.read vB = .ok vb ∧ vb < Vex.bitMod wb) :
    ∃ sc' ops bytes,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      bitsToBytes w = .ok bytes ∧
      runMemOpsC l ops sc s0 = .ok (sc', s') ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      w = wr ∧ vn.size = bytes ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok vr ∧ vr < Vex.bitMod wr := by
  have h2ab : ∀ (wA0 wB0 : Nat) {vA vB : Codec.Varnode} {eA eB : EmitC} {wA wB : Nat},
      lowerExprC e a = .ok (wA, vA, eA) →
      lowerExprC eA b = .ok (wB, vB, eB) →
      wA = wA0 → wB = wB0 →
      ∃ scB opsAB bA bB,
        eB.ops = e.ops ++ opsAB ∧ eB.tmps = e.tmps ∧ eB.pending = e.pending ∧
        bitsToBytes wA0 = .ok bA ∧ bitsToBytes wB0 = .ok bB ∧
        runMemOpsC l opsAB sc s0 = .ok (scB, s') ∧
        ScratchExtC e.nextU eB.nextU sc scB ∧
        wa = wA0 ∧ wb = wB0 ∧ vA.size = bA ∧ vB.size = bB ∧
        VnBoundC eB.nextU vA ∧ VnBoundC eB.nextU vB ∧
        scB.read vA = .ok va ∧ scB.read vB = .ok vb ∧
        va < Vex.bitMod wA0 ∧ vb < Vex.bitMod wB0 ∧ VexEmitCRel eB g env scB := by
    intro wA0 wB0 vA vB eA eB wA wB hleA hleB hwA hwB; subst hwA; subst hwB
    obtain ⟨scA, opsA, bA, h1, h2, h3, h4, h5, h6, hwa, h8, h9, h10, h11⟩ := ihA hleA
    subst hwa
    have hrelA : VexEmitCRel eA g env scA := hrel.extend h6 h2 h3
    obtain ⟨scB, opsB, bB, k1, k2, k3, k4, k5, k6, hwb, k8, k9, k10, k11⟩ := ihB hrelA hleB
    subst hwb
    refine ⟨scB, opsA ++ opsB, bA, bB, by rw [k1, h1, List.append_assoc], k2.trans h2, k3.trans h3,
      h4, k4, by rw [runMemOpsC_append h5]; exact k5, h6.trans k6, rfl, rfl, h8, k8,
      vnBoundC_mono k6.le h9, k9, (k6.readOld vA h9).trans h10, k10, h11, k11, hrelA.extend k6 k2 k3⟩
  have hStdArith : ∀ (wA0 bOut : Nat) (bop : Codec.Binary),
      (bOut = 1 ∨ bOut = 4 ∨ bOut = 8) →
      bitsToBytes wA0 = .ok bOut →
      (bop.widths bOut bOut bOut = true) →
      (do
        let bytes ← bitsToBytes wA0
        let (wA, vA, eA) ← lowerExprC e a
        let (wB, vB, eB) ← lowerExprC eA b
        unless wA == wA0 && wB == wA0 do throw (BridgeError.typeMismatch wA0 wA)
        let (u, eC) := eB.freshU bytes
        return (wA0, u, eC.addOp (.binary bop u vA vB)) : Except BridgeError _) = .ok (w, vn, e') →
      (wa = wA0 → wb = wA0 → va < Vex.bitMod wA0 → vb < Vex.bitMod wA0 →
        wr = wA0 ∧ bop.eval bOut va vb = vr ∧ vr < Vex.bitMod wA0) →
      ∃ sc' ops bytes,
        e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
        bitsToBytes w = .ok bytes ∧ runMemOpsC l ops sc s0 = .ok (sc', s') ∧
        ScratchExtC e.nextU e'.nextU sc sc' ∧ w = wr ∧ vn.size = bytes ∧
        VnBoundC e'.nextU vn ∧ sc'.read vn = .ok vr ∧ vr < Vex.bitMod wr := by
    intro wA0 bOut bop hbOut hbbOut hwd hdo hEval
    rw [hbbOut] at hdo
    simp only [Except.bind, bind] at hdo
    cases hleA : lowerExprC e a with
    | error _ => simp [hleA] at hdo
    | ok rA =>
      rcases rA with ⟨wA, vA, eA⟩; simp only [hleA] at hdo
      cases hleB : lowerExprC eA b with
      | error _ => simp [hleB] at hdo
      | ok rB =>
        rcases rB with ⟨wB, vB, eB⟩; simp only [hleB] at hdo
        by_cases hw : (wA == wA0 && wB == wA0) = true
        · have hw' : wA = wA0 ∧ wB = wA0 := by simpa [Bool.and_eq_true] using hw
          simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl⟩
          obtain ⟨scB, opsAB, bA, bB, h1, h2, h3, h4A, h4B, h5, h6, hwa, hwb, hszA, hszB, _, _, hrdA, hrdB, hltA, hltB, _⟩ :=
            h2ab wA0 wA0 hleA hleB hw'.1 hw'.2
          rw [hbbOut] at h4A h4B; cases h4A; cases h4B
          obtain ⟨hwr, hval, hlt⟩ := hEval hwa hwb hltA hltB
          obtain ⟨scC, opsC, hc1, hc2, hc3, hcRun, hcExt, hcSz, hcBd, hcRd⟩ :=
            emitBinOpC_sim (e := eB) (bop := bop) (bytesOut := bOut) (vRes := vr)
              h6.mod8 h6.tempsBound hbOut hrdA hrdB (by rw [hszA, hszB]; exact hwd) (by rw [hszA]; exact hval)
          dsimp only [EmitC.freshU] at hc1 hc2 hc3 hcExt hcSz hcBd hcRd ⊢
          refine ⟨scC, opsAB ++ opsC, bOut, by rw [hc1, h1, List.append_assoc], hc2.trans h2, hc3.trans h3,
            hbbOut, by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hcRun, h6.trans hcExt,
            hwr.symm, hcSz, hcBd, hcRd, by rw [hwr]; exact hlt⟩
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at hdo
  have hStdCmp : ∀ (wA0 : Nat) (bop : Codec.Binary),
      (∀ bA, bitsToBytes wA0 = .ok bA → bop.widths 1 bA bA = true) →
      (do
        let (wA, vA, eA) ← lowerExprC e a
        let (wB, vB, eB) ← lowerExprC eA b
        unless wA == wA0 && wB == wA0 do throw (BridgeError.typeMismatch wA0 wA)
        let (u, eC) := eB.freshU 1
        return (1, u, eC.addOp (.binary bop u vA vB)) : Except BridgeError _) = .ok (w, vn, e') →
      (∀ bA, bitsToBytes wA0 = .ok bA → wa = wA0 → wb = wA0 →
        wr = 1 ∧ bop.eval bA va vb = vr ∧ vr < Vex.bitMod 1) →
      ∃ sc' ops bytes,
        e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
        bitsToBytes w = .ok bytes ∧ runMemOpsC l ops sc s0 = .ok (sc', s') ∧
        ScratchExtC e.nextU e'.nextU sc sc' ∧ w = wr ∧ vn.size = bytes ∧
        VnBoundC e'.nextU vn ∧ sc'.read vn = .ok vr ∧ vr < Vex.bitMod wr := by
    intro wA0 bop hwd hdo hEval
    cases hleA : lowerExprC e a with
    | error _ => simp [hleA, Except.bind, bind] at hdo
    | ok rA =>
      rcases rA with ⟨wA, vA, eA⟩; simp only [hleA, Except.bind, bind] at hdo
      cases hleB : lowerExprC eA b with
      | error _ => simp [hleB] at hdo
      | ok rB =>
        rcases rB with ⟨wB, vB, eB⟩; simp only [hleB] at hdo
        by_cases hw : (wA == wA0 && wB == wA0) = true
        · have hw' : wA = wA0 ∧ wB = wA0 := by simpa [Bool.and_eq_true] using hw
          simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl⟩
          obtain ⟨scB, opsAB, bA, bB, h1, h2, h3, h4A, h4B, h5, h6, hwa, hwb, hszA, hszB, _, _, hrdA, hrdB, _, _, _⟩ :=
            h2ab wA0 wA0 hleA hleB hw'.1 hw'.2
          rw [h4A] at h4B; cases h4B
          obtain ⟨hwr, hval, hlt⟩ := hEval bA h4A hwa hwb
          obtain ⟨scC, opsC, hc1, hc2, hc3, hcRun, hcExt, hcSz, hcBd, hcRd⟩ :=
            emitBinOpC_sim (e := eB) (bop := bop) (bytesOut := 1) (vRes := vr)
              h6.mod8 h6.tempsBound (Or.inl rfl) hrdA hrdB
              (by rw [hszA, hszB]; exact hwd bA h4A) (by rw [hszA]; exact hval)
          dsimp only [EmitC.freshU] at hc1 hc2 hc3 hcExt hcSz hcBd hcRd ⊢
          refine ⟨scC, opsAB ++ opsC, 1, by rw [hc1, h1, List.append_assoc], hc2.trans h2, hc3.trans h3,
            rfl, by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hcRun, h6.trans hcExt,
            hwr.symm, hcSz, hcBd, hcRd, by rw [hwr]; exact hlt⟩
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at hdo
  have hStdShift : ∀ (wA0 bOut : Nat) (bop : Codec.Binary),
      (bOut = 1 ∨ bOut = 4 ∨ bOut = 8) →
      bitsToBytes wA0 = .ok bOut →
      (bop = .INT_RIGHT ∨ bop = .INT_LEFT) →
      (do
        let bytes ← bitsToBytes wA0
        let (wA, vA, eA) ← lowerExprC e a
        let (wB, vB, eB) ← lowerExprC eA b
        unless wA == wA0 && wB == 8 do throw (BridgeError.typeMismatch wA0 wA)
        let some ub := provedUpperBound eB.tmps b | throw (.unboundedShift wA0)
        unless ub ≤ wA0 do throw (.unboundedShift wA0)
        let (u, eC) := eB.freshU bytes
        return (wA0, u, eC.addOp (.binary bop u vA vB)) : Except BridgeError _) = .ok (w, vn, e') →
      (wa = wA0 → wb = 8 → va < Vex.bitMod wA0 → vb < wA0 →
        wr = wA0 ∧ bop.eval bOut va vb = vr ∧ vr < Vex.bitMod wA0) →
      ∃ sc' ops bytes,
        e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
        bitsToBytes w = .ok bytes ∧ runMemOpsC l ops sc s0 = .ok (sc', s') ∧
        ScratchExtC e.nextU e'.nextU sc sc' ∧ w = wr ∧ vn.size = bytes ∧
        VnBoundC e'.nextU vn ∧ sc'.read vn = .ok vr ∧ vr < Vex.bitMod wr := by
    intro wA0 bOut bop hbOut hbbOut hbop hdo hEval
    rw [hbbOut] at hdo; simp only [Except.bind, bind] at hdo
    cases hleA : lowerExprC e a with
    | error _ => simp [hleA] at hdo
    | ok rA =>
      rcases rA with ⟨wA, vA, eA⟩; simp only [hleA] at hdo
      cases hleB : lowerExprC eA b with
      | error _ => simp [hleB] at hdo
      | ok rB =>
        rcases rB with ⟨wB, vB, eB⟩; simp only [hleB] at hdo
        by_cases hw : (wA == wA0 && wB == 8) = true
        · have hw' : wA = wA0 ∧ wB = 8 := by simpa [Bool.and_eq_true] using hw
          simp only [hw, ↓reduceIte] at hdo
          cases hbd : provedUpperBound eB.tmps b with
          | none => simp [hbd, throw, throwThe, MonadExceptOf.throw] at hdo
          | some ub =>
            simp only [hbd] at hdo
            by_cases hub : (ub ≤ wA0)
            · simp only [hub, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
              rcases hdo with ⟨rfl, rfl, rfl⟩
              obtain ⟨scB, opsAB, bA, bB, h1, h2, h3, h4A, _, h5, h6, hwa, hwb, hszA, _, _, _, hrdA, hrdB, hltA, _, hrelB⟩ :=
                h2ab wA0 8 hleA hleB hw'.1 hw'.2
              rw [hbbOut] at h4A; cases h4A
              have hvbUb : vb < ub := provedUpperBound_sound_c b hrelB hbd hbEv
              obtain ⟨hwr, hval, hlt⟩ := hEval hwa hwb hltA (Nat.lt_of_lt_of_le hvbUb hub)
              have hwd : bop.widths bOut vA.size vB.size = true := by
                rcases hbop with rfl | rfl <;> simp [Codec.Binary.widths, hszA]
              obtain ⟨scC, opsC, hc1, hc2, hc3, hcRun, hcExt, hcSz, hcBd, hcRd⟩ :=
                emitBinOpC_sim (e := eB) (bop := bop) (bytesOut := bOut) (vRes := vr)
                  h6.mod8 h6.tempsBound hbOut hrdA hrdB hwd (by rw [hszA]; exact hval)
              dsimp only [EmitC.freshU] at hc1 hc2 hc3 hcExt hcSz hcBd hcRd ⊢
              refine ⟨scC, opsAB ++ opsC, bOut, by rw [hc1, h1, List.append_assoc], hc2.trans h2, hc3.trans h3,
                hbbOut, by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hcRun, h6.trans hcExt,
                hwr.symm, hcSz, hcBd, hcRd, by rw [hwr]; exact hlt⟩
            · simp [hub, throw, throwThe, MonadExceptOf.throw] at hdo
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at hdo
  -- Dispatch all 35 binary ops from `evalOp_2arg_mem_c`
  rcases evalOp_2arg_mem_c hop with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact hStdArith 8 1 .INT_ADD (Or.inl rfl) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 8 1 .INT_SUB (Or.inl rfl) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 8 1 .INT_MULT (Or.inl rfl) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 8 1 .INT_AND (Or.inl rfl) rfl rfl hlo (fun hwa hwb ha _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, and_lt_bitMod ha⟩)
  · exact hStdArith 8 1 .INT_OR (Or.inl rfl) rfl rfl hlo (fun hwa hwb ha hb => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, or_lt_bitMod ha hb⟩)
  · exact hStdArith 8 1 .INT_XOR (Or.inl rfl) rfl rfl hlo (fun hwa hwb ha hb => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, xor_lt_bitMod ha hb⟩)
  · exact hStdShift 8 1 .INT_RIGHT (Or.inl rfl) rfl (Or.inl rfl) hlo (fun hwa hwb ha hb => by
      subst hwa; subst hwb; simp only [Vex.evalOp, hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩; exact ⟨rfl, by simp [Codec.Binary.eval, hb], shr_lt_bitMod ha⟩)
  · exact hStdShift 8 1 .INT_LEFT (Or.inl rfl) rfl (Or.inr rfl) hlo (fun hwa hwb _ hb => by
      subst hwa; subst hwb; simp only [Vex.evalOp, hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩; exact ⟨rfl, by simp [Codec.Binary.eval, hb, Codec.modulus], Nat.mod_lt _ (by decide)⟩)
  · exact hStdCmp 8 .INT_EQUAL (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, by simp [Codec.Binary.eval], by split <;> decide⟩)
  · exact hStdCmp 8 .INT_NOTEQUAL (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, by simp [Codec.Binary.eval], by split <;> decide⟩)
  · exact hStdArith 32 4 .INT_ADD (Or.inr (Or.inl rfl)) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 32 4 .INT_SUB (Or.inr (Or.inl rfl)) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 32 4 .INT_MULT (Or.inr (Or.inl rfl)) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 32 4 .INT_AND (Or.inr (Or.inl rfl)) rfl rfl hlo (fun hwa hwb ha _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, and_lt_bitMod ha⟩)
  · exact hStdArith 32 4 .INT_OR (Or.inr (Or.inl rfl)) rfl rfl hlo (fun hwa hwb ha hb => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, or_lt_bitMod ha hb⟩)
  · exact hStdArith 32 4 .INT_XOR (Or.inr (Or.inl rfl)) rfl rfl hlo (fun hwa hwb ha hb => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, xor_lt_bitMod ha hb⟩)
  · exact hStdCmp 32 .INT_EQUAL (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, by simp [Codec.Binary.eval], by split <;> decide⟩)
  · exact hStdCmp 32 .INT_NOTEQUAL (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, by simp [Codec.Binary.eval], by split <;> decide⟩)
  · exact hStdCmp 32 .INT_LESS (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, rfl, by split <;> decide⟩)
  · exact hStdCmp 32 .INT_SLESS (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, rfl, by split <;> decide⟩)
  · exact hStdShift 32 4 .INT_RIGHT (Or.inr (Or.inl rfl)) rfl (Or.inl rfl) hlo (fun hwa hwb ha hb => by
      subst hwa; subst hwb; simp only [Vex.evalOp, hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩; exact ⟨rfl, by simp [Codec.Binary.eval, hb], shr_lt_bitMod ha⟩)
  · exact hStdShift 32 4 .INT_LEFT (Or.inr (Or.inl rfl)) rfl (Or.inr rfl) hlo (fun hwa hwb _ hb => by
      subst hwa; subst hwb; simp only [Vex.evalOp, hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩; exact ⟨rfl, by simp [Codec.Binary.eval, hb, Codec.modulus, Vex.bitMod], Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 64 8 .INT_ADD (Or.inr (Or.inr rfl)) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 64 8 .INT_SUB (Or.inr (Or.inr rfl)) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 64 8 .INT_MULT (Or.inr (Or.inr rfl)) rfl rfl hlo (fun hwa hwb _ _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, Nat.mod_lt _ (by decide)⟩)
  · exact hStdArith 64 8 .INT_AND (Or.inr (Or.inr rfl)) rfl rfl hlo (fun hwa hwb ha _ => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, and_lt_bitMod ha⟩)
  · exact hStdArith 64 8 .INT_OR (Or.inr (Or.inr rfl)) rfl rfl hlo (fun hwa hwb ha hb => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, or_lt_bitMod ha hb⟩)
  · exact hStdArith 64 8 .INT_XOR (Or.inr (Or.inr rfl)) rfl rfl hlo (fun hwa hwb ha hb => by subst hwa; subst hwb; cases hop; exact ⟨rfl, rfl, xor_lt_bitMod ha hb⟩)
  · exact hStdCmp 64 .INT_EQUAL (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, by simp [Codec.Binary.eval], by split <;> decide⟩)
  · exact hStdCmp 64 .INT_NOTEQUAL (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, by simp [Codec.Binary.eval], by split <;> decide⟩)
  · exact hStdCmp 64 .INT_LESS (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, rfl, by split <;> decide⟩)
  · -- CmpLE64U
    change (do
      let (wA, vA, eA) ← lowerExprC e a
      let (wB, vB, eB) ← lowerExprC eA b
      unless wA == 64 && wB == 64 do throw (.typeMismatch 64 wA)
      let (uGt, eC) := eB.freshU 1
      let (uLe, eD) := eC.freshU 1
      return (1, uLe, eD.addOps [.binary .INT_LESS uGt vB vA, .unary .BOOL_NEGATE uLe uGt]) : Except BridgeError _) = _ at hlo
    cases hleA : lowerExprC e a with | error _ => simp [hleA, Except.bind, bind] at hlo | ok rA =>
    rcases rA with ⟨wA, vA, eA⟩; simp only [hleA, Except.bind, bind] at hlo
    cases hleB : lowerExprC eA b with | error _ => simp [hleB] at hlo | ok rB =>
    rcases rB with ⟨wB, vB, eB⟩; simp only [hleB] at hlo
    by_cases hw : (wA == 64 && wB == 64) = true
    · have hw' : wA = 64 ∧ wB = 64 := by simpa [Bool.and_eq_true] using hw
      simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
      rcases hlo with ⟨rfl, rfl, rfl⟩
      obtain ⟨scB, opsAB, bA, bB, h1, h2, h3, h4A, h4B, h5, h6, hwa, hwb, hszA, hszB, _, _, hrdA, hrdB, _, _, _⟩ :=
        h2ab 64 64 hleA hleB hw'.1 hw'.2
      subst hwa; subst hwb; cases h4A; cases h4B; cases hop
      have hmodB := h6.mod8
      let vGt := if vb < va then 1 else 0
      let vLe := if va ≤ vb then 1 else 0
      let sc1 : Codec.Scratch := { scB with temps := (eB.nextU, 1, vGt) :: scB.temps }
      let sc2 : Codec.Scratch := { sc1 with temps := (eB.nextU + 8, 1, vLe) :: sc1.temps }
      have he1 := scratchExtC_alloc hmodB h6.tempsBound 1 vGt
      have he2 := scratchExtC_alloc (b := eB.nextU + 8) (by omega) he1.tempsBound 1 vLe
      have hneg : (if vGt = 0 then 1 else 0) = vLe := by
        by_cases h : vb < va
        · have h' : ¬ va ≤ vb := by omega
          simp [vGt, vLe, h, h']
        · have h' : va ≤ vb := by omega
          simp [vGt, vLe, h, h']
      have hrun : runPureOpsC [.binary .INT_LESS (.u eB.nextU 1) vB vA,
          .unary .BOOL_NEGATE (.u (eB.nextU + 8) 1) (.u eB.nextU 1)] scB = .ok sc2 := by
        rw [runPureOpsC_binary .INT_LESS vGt hrdB hrdA (scratchC_write_u hmodB (Or.inl rfl))
          (by rw [hszA, hszB]; rfl) rfl]
        rw [runPureOpsC_unary .BOOL_NEGATE vLe (scratchC_read_u_eq (v := vGt))
          (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) hneg]
        exact runPureOpsC_nil sc2
      refine ⟨sc2, opsAB ++ [.binary .INT_LESS (.u eB.nextU 1) vB vA,
          .unary .BOOL_NEGATE (.u (eB.nextU + 8) 1) (.u eB.nextU 1)], 1,
        by simp [EmitC.freshU, EmitC.addOps, h1, List.append_assoc], h2, h3, rfl,
        by rw [runMemOpsC_append h5]; exact runMemOpsC_of_pure hrun, h6.trans (he1.trans he2), rfl, rfl,
        fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega,
        scratchC_read_u_eq, by by_cases h : va ≤ vb <;> simp [h, Vex.bitMod]⟩
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hlo
  · exact hStdCmp 64 .INT_SLESS (fun _ h => by cases h; rfl) hlo (fun _ h hwa hwb => by
      subst hwa; subst hwb; cases h; cases hop; exact ⟨rfl, rfl, by split <;> decide⟩)
  · exact hStdShift 64 8 .INT_RIGHT (Or.inr (Or.inr rfl)) rfl (Or.inl rfl) hlo (fun hwa hwb ha hb => by
      subst hwa; subst hwb; simp only [Vex.evalOp, hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩; exact ⟨rfl, by simp [Codec.Binary.eval, hb], shr_lt_bitMod ha⟩)
  · exact hStdShift 64 8 .INT_LEFT (Or.inr (Or.inr rfl)) rfl (Or.inr rfl) hlo (fun hwa hwb _ hb => by
      subst hwa; subst hwb; simp only [Vex.evalOp, hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩; exact ⟨rfl, by simp [Codec.Binary.eval, hb, Codec.modulus, Vex.bitMod], Nat.mod_lt _ (by decide)⟩)

/-! ## Full expression simulation `lowerExprC_sim` -/

set_option maxRecDepth 2000 in
theorem lowerExprC_sim (expr : Vex.Raw.Expr)
    {l : Layout} {e e' : EmitC} {g : Vex.Guest} {env : Vex.TempEnv} {sc : Codec.Scratch}
    {s0 s' : State} {w wr vr : Nat} {vn : Codec.Varnode}
    (hrel : VexEmitCRel e g env sc)
    (hlo : lowerExprC e expr = .ok (w, vn, e'))
    (hev : Vex.evalExpr .withMemory l g env s0 expr = .ok (wr, vr, s')) :
    ∃ sc' ops bytes,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      bitsToBytes w = .ok bytes ∧
      runMemOpsC l ops sc s0 = .ok (sc', s') ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      w = wr ∧ vn.size = bytes ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok vr ∧ vr < Vex.bitMod wr := by
  cases expr with
  | const cw cv =>
    change (do
      unless Vex.validWidth cw do throw (.badWidth cw)
      unless cv < Vex.bitMod cw do throw (.badConst cw cv)
      let bytes ← bitsToBytes cw
      return (cw, Codec.Varnode.k bytes cv, e) : Except BridgeError (Nat × Codec.Varnode × EmitC)) = _ at hlo
    simp only [Vex.evalExpr] at hev
    by_cases hvw : Vex.validWidth cw = true
    · by_cases hlt : cv < Vex.bitMod cw
      · simp only [hvw, hlt, ↓reduceIte, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        cases hbb : bitsToBytes cw with
        | error _ => simp [hbb] at hlo
        | ok bytes =>
          simp only [hbb, Except.ok.injEq, Prod.mk.injEq] at hlo
          rcases hlo with ⟨rfl, rfl, rfl⟩
          have hby := (bitsToBytes_valid hbb).1
          have hmodLt : cv < Codec.modulus bytes := by
            rcases bitsToBytes_ok hbb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Nat.lt_trans hlt (by decide)
            · exact hlt
            · exact hlt
            · exact hlt
          exact ⟨sc, [], bytes, by simp, rfl, rfl, hbb, runMemOpsC_nil l sc s0,
            ScratchExtC.refl hrel.nextU_mod hrel.tempsBound, rfl, rfl, (fun _ _ h => by cases h),
            scratchC_read_k hby hmodLt, hlt⟩
      · simp [hvw, hlt] at hev
    · simp [hvw] at hev
  | get offset gw =>
    change (do
      let reg ← codecRegOfGet offset gw
      let bytes ← bitsToBytes gw
      let (u, e1) := e.freshU bytes
      return (gw, u, e1.addOp (.unary .COPY u reg)) : Except BridgeError (Nat × Codec.Varnode × EmitC)) = _ at hlo
    simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
    cases hrd : g.read offset gw with
    | error _ => simp [hrd] at hev
    | ok v =>
      simp only [hrd, Except.ok.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      cases hreg : codecRegOfGet offset gw with
      | error _ => simp [hreg, Except.bind, bind] at hlo
      | ok reg =>
        obtain ⟨bytes, hbb, hsz, hscRd, hlt⟩ := codecRegOfGet_sim hrel hreg hrd
        simp only [hreg, hbb, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        obtain ⟨scB, opsB, hb1, hb2, hb3, hbRun, hbExt, hbSz, hbBd, hbRd⟩ :=
          emitUnOpC_sim (e := e) (uop := .COPY) (bytesOut := bytes) (vRes := v)
            hrel.nextU_mod hrel.tempsBound (bitsToBytes_valid hbb).1 hscRd (by rw [hsz]; simp [Codec.Unary.widths]) rfl
        dsimp only [EmitC.freshU] at hb1 hb2 hb3 hbExt hbSz hbBd hbRd ⊢
        exact ⟨scB, opsB, bytes, hb1, hb2, hb3, hbb, runMemOpsC_of_pure hbRun, hbExt, rfl, hbSz, hbBd, hbRd, hlt⟩
  | tmp id =>
    change (do
      let some (_, b) := e.tmps.find? (·.1 == id) | throw (.undefinedTemp id)
      match b with
      | .val tw off _ => let bytes ← bitsToBytes tw; return (tw, Codec.Varnode.u off bytes, e)
      | .ccNdepReg => throw .misusedCCNdep
      | .ccOpReg | .ccDep1Reg | .ccDep2Reg | .staleCCReg => throw .danglingLazyFlags : Except BridgeError (Nat × Codec.Varnode × EmitC)) = _ at hlo
    have ht := hrel.tmpsRel id
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hlo
    | some p =>
      rcases p with ⟨k, tb⟩; simp only [hf] at hlo ht
      cases tb with
      | val tw off bnd =>
        obtain ⟨tv, bytes, hbb, hlu, hlt, _, hoff, hscRd⟩ := ht
        simp only [hbb, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        simp only [Vex.evalExpr, hlu, Except.bind, bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        exact ⟨sc, [], bytes, by simp, rfl, rfl, hbb, runMemOpsC_nil l sc s0,
          ScratchExtC.refl hrel.nextU_mod hrel.tempsBound, rfl, rfl,
          fun _ _ h => by cases h; exact hoff, hscRd, hlt⟩
      | ccOpReg | ccDep1Reg | ccDep2Reg | ccNdepReg | staleCCReg =>
        simp [throw, throwThe, MonadExceptOf.throw] at hlo
  | load endian lw addrExpr =>
    change (do
      unless endian == .le do throw .unsupportedEndian
      unless lw == 8 do throw (.badWidth lw)
      let (aw, aV, e1) ← lowerExprC e addrExpr
      unless aw == 64 do throw (.typeMismatch 64 aw)
      let (u, e2) := e1.freshU 1
      return (8, u, e2.addOp (.LOAD_RAM u aV)) : Except BridgeError _) = _ at hlo
    by_cases hend : (endian == .le) = true
    · have hend' : endian = .le := by simpa using hend
      subst hend'
      by_cases hlw : (lw == 8) = true
      · have hlw' : lw = 8 := by simpa using hlw
        subst hlw'
        simp only [beq_self_eq_true, ↓reduceIte, Except.bind, bind] at hlo
        cases hleA : lowerExprC e addrExpr with
        | error _ => simp [hleA] at hlo
        | ok rA =>
          rcases rA with ⟨aw, aV, eA⟩; simp only [hleA] at hlo
          by_cases haw : (aw == 64) = true
          · have haw' : aw = 64 := by simpa using haw
            subst haw'
            simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
            rcases hlo with ⟨rfl, rfl, rfl⟩
            simp only [Vex.evalExpr, Except.bind, bind] at hev
            cases hevA : Vex.evalExpr .withMemory l g env s0 addrExpr with
            | error _ => simp [hevA] at hev
            | ok pA =>
              rcases pA with ⟨awa, addrV, s1⟩; simp only [hevA] at hev
              obtain ⟨scA, opsA, bA, h1, h2, h3, h4, h5, h6, hwa, hszA, _, hrdA, _⟩ :=
                lowerExprC_sim addrExpr hrel hleA hevA
              subst hwa; cases h4
              simp only [beq_self_eq_true, ↓reduceIte] at hev
              cases hld : Codec.load l s1 addrV with
              | error _ => simp [hld] at hev
              | ok pL =>
                rcases pL with ⟨valB, s2⟩
                simp only [hld, Except.ok.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have hvalLt : valB < 256 := by
                  unfold Codec.load at hld
                  cases hr : Codec.region l s1 .load addrV 1 with
                  | error _ => simp [hr, Except.bind, bind] at hld
                  | ok tag =>
                    simp only [hr, Except.bind, bind] at hld
                    cases hb : (s1.bytes[addrV - s1.base]?).join with
                    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hld
                    | some b =>
                      simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hld
                      rcases hld with ⟨rfl, _⟩; exact b.toBitVec.isLt
                let sc2 : Codec.Scratch := { scA with temps := (eA.nextU, 1, valB) :: scA.temps }
                have he2 := scratchExtC_alloc h6.mod8 h6.tempsBound 1 valB
                have hrunLd : runMemOpsC l [.LOAD_RAM (.u eA.nextU 1) aV] scA s1 = .ok (sc2, s2) := by
                  rw [runMemOpsC_load_ram rfl hszA hrdA hld (scratchC_write_u h6.mod8 (Or.inl rfl))]
                  exact runMemOpsC_nil l sc2 s2
                refine ⟨sc2, opsA ++ [.LOAD_RAM (.u eA.nextU 1) aV], 1,
                  by simp [EmitC.freshU, EmitC.addOp, h1, List.append_assoc], h2, h3, rfl,
                  by rw [runMemOpsC_append h5]; exact hrunLd, h6.trans he2, rfl, rfl,
                  fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOp]; omega,
                  scratchC_read_u_eq, hvalLt⟩
          · simp [haw, throw, throwThe, MonadExceptOf.throw] at hlo
      · simp [hlw, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hlo
    · simp [hend, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hlo
  | ite condExpr tExpr fExpr =>
    change (do
      let (cw, cV, e1) ← lowerExprC e condExpr
      unless cw == 1 do throw (.typeMismatch 1 cw)
      let (tw, tV, e2) ← lowerExprC e1 tExpr
      let (fw, fV, e3) ← lowerExprC e2 fExpr
      unless tw == fw do throw (.typeMismatch tw fw)
      let bytes ← bitsToBytes tw
      let (res, e4) := e3.emitIte bytes cV tV fV
      return (tw, res, e4) : Except BridgeError _) = _ at hlo
    simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
    cases hleC : lowerExprC e condExpr with | error _ => simp [hleC, Except.bind, bind] at hlo | ok rC =>
    rcases rC with ⟨cw, cV, e1⟩; simp only [hleC, Except.bind, bind] at hlo
    by_cases hcw : (cw == 1) = true
    · have hcw' : cw = 1 := by simpa using hcw
      subst hcw'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
      cases hleT : lowerExprC e1 tExpr with | error _ => simp [hleT] at hlo | ok rT =>
      rcases rT with ⟨tw, tV, e2⟩; simp only [hleT] at hlo
      cases hleF : lowerExprC e2 fExpr with | error _ => simp [hleF] at hlo | ok rF =>
      rcases rF with ⟨fw, fV, e3⟩; simp only [hleF] at hlo
      by_cases htf : (tw == fw) = true
      · have htf' : tw = fw := by simpa using htf
        subst htf'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
        cases hbb : bitsToBytes tw with | error _ => simp [hbb] at hlo | ok bytes =>
        simp only [hbb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
        rcases hlo with ⟨rfl, rfl, rfl⟩
        cases hevC : Vex.evalExpr .withMemory l g env s0 condExpr with | error _ => simp [hevC] at hev | ok pC =>
        rcases pC with ⟨cwa, vc, s1⟩; simp only [hevC] at hev
        obtain ⟨sc1, ops1, bC, h1, h2, h3, h4C, h5, h6, hwc, hszC, hbdC, hrdC, hltC⟩ :=
          lowerExprC_sim condExpr hrel hleC hevC
        subst hwc; cases h4C; simp only [beq_self_eq_true, ↓reduceIte] at hev
        cases hevT : Vex.evalExpr .withMemory l g env s1 tExpr with | error _ => simp [hevT] at hev | ok pT =>
        rcases pT with ⟨twa, vt, s2⟩; simp only [hevT] at hev
        have hrel1 := hrel.extend h6 h2 h3
        obtain ⟨sc2, ops2, bT, k1, k2, k3, h4T, k5, k6, hwt, hszT, hbdT, hrdT, hltT⟩ :=
          lowerExprC_sim tExpr hrel1 hleT hevT
        subst hwt; rw [hbb] at h4T; cases h4T
        cases hevF : Vex.evalExpr .withMemory l g env s2 fExpr with | error _ => simp [hevF] at hev | ok pF =>
        rcases pF with ⟨fwa, vf, s3⟩; simp only [hevF] at hev
        have hrel2 := hrel1.extend k6 k2 k3
        obtain ⟨sc3, ops3, bF, m1, m2, m3, h4F, m5, m6, hwf, hszF, hbdF, hrdF, hltF⟩ :=
          lowerExprC_sim fExpr hrel2 hleF hevF
        subst hwf; rw [hbb] at h4F; cases h4F
        simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        have hltMod : ∀ x, x < Vex.bitMod tw → x < Codec.modulus bytes := by
          intro x hx; rcases bitsToBytes_ok hbb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Nat.lt_trans hx (by decide)
          · exact hx
          · exact hx
          · exact hx
        have hbdC3 := vnBoundC_mono (k6.trans m6).le hbdC
        have hbdT3 := vnBoundC_mono m6.le hbdT
        have hrdC3 := ((k6.trans m6).readOld cV hbdC).trans hrdC
        have hrdT3 := (m6.readOld tV hbdT).trans hrdT
        obtain ⟨sc4, ops4, n1, n2, n3, nRun, nExt, nSz, nBd, nRd⟩ :=
          emitIteC_sim (e := e3) m6.mod8 m6.tempsBound (bitsToBytes_valid hbb).1
            hszC hszT hszF hbdC3 hbdT3 hbdF hrdC3 hrdT3 hrdF hltC (hltMod vt hltT) (hltMod vf hltF)
        refine ⟨sc4, ops1 ++ ops2 ++ ops3 ++ ops4, bytes,
          by rw [n1, m1, k1, h1]; simp [List.append_assoc],
          n2.trans (m2.trans (k2.trans h2)), n3.trans (m3.trans (k3.trans h3)), hbb,
          by rw [List.append_assoc, List.append_assoc, runMemOpsC_append h5, runMemOpsC_append k5, runMemOpsC_append m5]; exact runMemOpsC_of_pure nRun,
          h6.trans (k6.trans (m6.trans nExt)), rfl, nSz, nBd, nRd, by split <;> assumption⟩
      · simp [htf, throw, throwThe, MonadExceptOf.throw] at hlo
    · simp [hcw, throw, throwThe, MonadExceptOf.throw] at hlo
  | op name args =>
    cases args with
    | nil =>
      simp only [Vex.evalExpr, Vex.evalExprList, Vex.evalOp, Except.bind, bind] at hev
      cases hev
    | cons a rest =>
      cases rest with
      | nil =>
        obtain ⟨wa, va, haEv, hop⟩ := evalExprC_1arg hev
        exact lowerOpC_1arg_sim hlo hop (fun hle => lowerExprC_sim a hrel hle haEv)
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          obtain ⟨wa, va, wb, vb, s1, haEv, hbEv, hop⟩ := evalExprC_2arg hev
          exact lowerOpC_2arg_sim hrel hlo hbEv hop
            (fun hle => lowerExprC_sim a hrel hle haEv)
            (fun hrelA hle => lowerExprC_sim b hrelA hle hbEv)
        | cons c rest3 =>
          simp only [Vex.evalExpr, Vex.evalExprList, Except.bind, bind, pure, Except.pure] at hev
          cases h1 : Vex.evalExpr .withMemory l g env s0 a with | error _ => simp [h1] at hev | ok p1 =>
          rcases p1 with ⟨w1, v1, s1⟩; simp only [h1] at hev
          cases h2 : Vex.evalExpr .withMemory l g env s1 b with | error _ => simp [h2] at hev | ok p2 =>
          rcases p2 with ⟨w2, v2, s2⟩; simp only [h2] at hev
          cases h3 : Vex.evalExpr .withMemory l g env s2 c with | error _ => simp [h3] at hev | ok p3 =>
          rcases p3 with ⟨w3, v3, s3⟩; simp only [h3] at hev
          cases h4 : Vex.evalExprList .withMemory l g env s3 rest3 with | error _ => simp [h4] at hev | ok p4 =>
          rcases p4 with ⟨vs, s4⟩; simp only [h4, Vex.evalOp] at hev; cases hev
  | ccall callee retW args =>
    by_cases hcal : (callee == "amd64g_calculate_condition" && retW == 64) = true
    · have hcal' : callee = "amd64g_calculate_condition" ∧ retW = 64 := by simpa [Bool.and_eq_true] using hcal
      rcases hcal' with ⟨rfl, rfl⟩
      match hargsEq : args with
      | [condE, opE, d1E, d2E, ndE] =>
        subst hargsEq
        change (do
          let some cond := isConstVal condE 64 | throw (.unsupportedCCall "amd64g_calculate_condition" 64 5)
          if isCCRegMarkerC e Vex.offCCOp .ccOpReg opE &&
             isCCRegMarkerC e Vex.offCCDep1 .ccDep1Reg d1E &&
             isCCRegMarkerC e Vex.offCCDep2 .ccDep2Reg d2E &&
             isCCRegMarkerC e Vex.offCCNdep .ccNdepReg ndE then
            unless e.pending.isEmpty do throw .danglingLazyFlags
            let (u8, e1) ← e.emitArchCond cond
            return (64, u8, e1)
          else if let some opCode := isConstVal opE 64 then
            unless isCCRegMarkerC e Vex.offCCNdep .ccNdepReg ndE do throw .misusedCCNdep
            let (w1, u1, e1) ← lowerExprC e d1E
            unless w1 == 64 do throw (.typeMismatch 64 w1)
            let (w2, u2, e2) ← lowerExprC e1 d2E
            unless w2 == 64 do throw (.typeMismatch 64 w2)
            let (u8, e3) ← e2.emitLazyCond cond opCode u1 u2
            return (64, u8, e3)
          else throw (.unsupportedCCall "amd64g_calculate_condition" 64 5) : Except BridgeError (Nat × Codec.Varnode × EmitC)) = _ at hlo
        cases hcond : isConstVal condE 64 with
        | none => simp [hcond, throw, throwThe, MonadExceptOf.throw] at hlo
        | some cond =>
          simp only [hcond] at hlo
          obtain ⟨rfl, hcondLt⟩ := isConstVal_some hcond
          have hvw64 : Vex.validWidth 64 = true := rfl
          simp only [Vex.evalExpr, Vex.evalExprList, hvw64, hcondLt, ↓reduceIte,
            Except.bind, bind, pure, Except.pure] at hev
          cases hevOp : Vex.evalExpr .withMemory l g env s0 opE with | error _ => simp [hevOp] at hev | ok pOp =>
          rcases pOp with ⟨wOp, vOp, s1⟩; simp only [hevOp] at hev
          cases hevD1 : Vex.evalExpr .withMemory l g env s1 d1E with | error _ => simp [hevD1] at hev | ok pD1 =>
          rcases pD1 with ⟨wD1, vD1, s2⟩; simp only [hevD1] at hev
          cases hevD2 : Vex.evalExpr .withMemory l g env s2 d2E with | error _ => simp [hevD2] at hev | ok pD2 =>
          rcases pD2 with ⟨wD2, vD2, s3⟩; simp only [hevD2] at hev
          cases hevNd : Vex.evalExpr .withMemory l g env s3 ndE with | error _ => simp [hevNd] at hev | ok pNd =>
          rcases pNd with ⟨wNd, vNd, s4⟩; simp only [hevNd] at hev
          cases hcc : Vex.evalCCall "amd64g_calculate_condition" 64
              [(64, cond), (wOp, vOp), (wD1, vD1), (wD2, vD2), (wNd, vNd)] with
          | error _ => simp [hcc] at hev
          | ok pr =>
            rcases pr with ⟨wRes, vRes⟩
            simp only [hcc, Except.ok.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            by_cases harch : (isCCRegMarkerC e Vex.offCCOp .ccOpReg opE &&
                isCCRegMarkerC e Vex.offCCDep1 .ccDep1Reg d1E &&
                isCCRegMarkerC e Vex.offCCDep2 .ccDep2Reg d2E &&
                isCCRegMarkerC e Vex.offCCNdep .ccNdepReg ndE) = true
            · simp only [harch, ↓reduceIte] at hlo
              simp only [Bool.and_eq_true] at harch
              rcases harch with ⟨⟨⟨hmOp, hmD1⟩, hmD2⟩, hmNd⟩
              by_cases hpemp : e.pending.isEmpty = true
              · simp only [hpemp, ↓reduceIte, Except.bind, bind] at hlo
                obtain ⟨rfl, rfl, hvOp, _, _⟩ := isCCRegMarkerC_eval hrel hmOp (Or.inl ⟨rfl, rfl⟩) hevOp
                obtain ⟨rfl, rfl, _, hvD1, _⟩ := isCCRegMarkerC_eval hrel hmD1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hevD1
                obtain ⟨rfl, rfl, _, _, hvD2⟩ := isCCRegMarkerC_eval hrel hmD2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hevD2
                obtain ⟨rfl, rfl, _, _, _⟩ := isCCRegMarkerC_eval hrel hmNd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hevNd
                have hOpEq := hvOp rfl; have hD1Eq := hvD1 rfl; have hD2Eq := hvD2 rfl
                subst hOpEq; subst hD1Eq; subst hD2Eq
                have hevFl : Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 =
                    .ok ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ := by
                  have hp := hrel.pendingRel
                  unfold PendingCC.isEmpty at hpemp
                  cases ho : e.pending.op <;> cases hd1 : e.pending.dep1 <;> cases hd2 : e.pending.dep2 <;>
                    simp_all
                simp only [Vex.evalCCall, hevFl, Except.bind, bind, pure, Except.pure] at hcc
                cases hcd : Vex.evalCondCode cond ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ with
                | error _ => simp [hcd] at hcc
                | ok bRes =>
                  simp only [hcd, Except.ok.injEq, Prod.mk.injEq] at hcc
                  rcases hcc with ⟨rfl, rfl⟩
                  cases hem : e.emitArchCond cond with
                  | error _ => simp [hem] at hlo
                  | ok rEm =>
                    rcases rEm with ⟨u8, e1⟩
                    simp only [hem, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
                    rcases hlo with ⟨rfl, rfl, rfl⟩
                    obtain ⟨sc', ops', h1, h2, h3, hRun, hExt, hSz, hBd, hRd⟩ :=
                      emitArchCondC_sim hrel.nextU_mod hrel.tempsBound
                        ⟨hrel.cf_lt, hrel.pf_lt, hrel.zf_lt, hrel.sf_lt, hrel.of_lt⟩ hcd hem
                    exact ⟨sc', ops', 8, h1, h2, h3, rfl, runMemOpsC_of_pure hRun, hExt, rfl, hSz, hBd, hRd,
                      by split <;> decide⟩
              · simp [hpemp, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hlo
            · simp only [harch, Bool.false_eq_true, ↓reduceIte] at hlo
              cases hopC : isConstVal opE 64 with
              | none => simp [hopC, throw, throwThe, MonadExceptOf.throw] at hlo
              | some opCode =>
                simp only [hopC] at hlo
                obtain ⟨rfl, hopLt⟩ := isConstVal_some hopC
                simp only [Vex.evalExpr, hvw64, hopLt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hevOp
                rcases hevOp with ⟨rfl, rfl, rfl⟩
                by_cases hmNd : isCCRegMarkerC e Vex.offCCNdep .ccNdepReg ndE = true
                · simp only [hmNd, ↓reduceIte, Except.bind, bind] at hlo
                  cases hle1 : lowerExprC e d1E with | error _ => simp [hle1] at hlo | ok r1 =>
                  rcases r1 with ⟨w1, u1, e1⟩; simp only [hle1] at hlo
                  by_cases hw1 : (w1 == 64) = true
                  · have hw1' : w1 = 64 := by simpa using hw1
                    subst hw1'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
                    cases hle2 : lowerExprC e1 d2E with | error _ => simp [hle2] at hlo | ok r2 =>
                    rcases r2 with ⟨w2, u2, e2⟩; simp only [hle2] at hlo
                    by_cases hw2 : (w2 == 64) = true
                    · have hw2' : w2 = 64 := by simpa using hw2
                      subst hw2'; simp only [beq_self_eq_true, ↓reduceIte] at hlo
                      cases hem : e2.emitLazyCond cond opCode u1 u2 with | error _ => simp [hem] at hlo | ok r3 =>
                      rcases r3 with ⟨u8, e3⟩
                      simp only [hem, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlo
                      rcases hlo with ⟨rfl, rfl, rfl⟩
                      obtain ⟨sc1, ops1, b1, h1, h2, h3, h4_1, h5, h6, hwd1, hsz1, hbd1, hrd1, hlt1⟩ :=
                        lowerExprC_sim d1E hrel hle1 hevD1
                      subst hwd1; cases h4_1
                      have hrel1 := hrel.extend h6 h2 h3
                      obtain ⟨sc2, ops2, b2, k1, k2, k3, h4_2, k5, k6, hwd2, hsz2, hbd2, hrd2, hlt2⟩ :=
                        lowerExprC_sim d2E hrel1 hle2 hevD2
                      subst hwd2; cases h4_2
                      have hrel2 := hrel1.extend k6 k2 k3
                      have hmNd2 : isCCRegMarkerC e2 Vex.offCCNdep .ccNdepReg ndE = true := by
                        cases ndE <;> (simp only [isCCRegMarkerC, k2, h2] at hmNd ⊢; exact hmNd)
                      obtain ⟨rfl, rfl, _, _, _⟩ :=
                        isCCRegMarkerC_eval hrel2 hmNd2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hevNd
                      simp only [Vex.evalCCall, Except.bind, bind, pure, Except.pure] at hcc
                      cases hfl : Vex.evalFlags opCode vD1 vD2 with | error _ => simp [hfl] at hcc | ok fl =>
                      simp only [hfl] at hcc
                      cases hcd : Vex.evalCondCode cond fl with | error _ => simp [hcd] at hcc | ok bRes =>
                      simp only [hcd, Except.ok.injEq, Prod.mk.injEq] at hcc
                      rcases hcc with ⟨rfl, rfl⟩
                      obtain ⟨sc3, ops3, m1, m2, m3, mRun, mExt, mSz, mBd, mRd⟩ :=
                        emitLazyCondC_sim k6.mod8 k6.tempsBound hsz1 hsz2
                          (vnBoundC_mono k6.le hbd1) hbd2 ((k6.readOld u1 hbd1).trans hrd1) hrd2
                          hlt1 hlt2 hfl hcd hem
                      refine ⟨sc3, ops1 ++ ops2 ++ ops3, 8,
                        by rw [m1, k1, h1]; simp [List.append_assoc],
                        m2.trans (k2.trans h2), m3.trans (k3.trans h3), rfl,
                        by rw [List.append_assoc, runMemOpsC_append h5, runMemOpsC_append k5]; exact runMemOpsC_of_pure mRun,
                        h6.trans (k6.trans mExt), rfl, mSz, mBd, mRd, by split <;> decide⟩
                    · simp [hw2, throw, throwThe, MonadExceptOf.throw] at hlo
                  · simp [hw1, throw, throwThe, MonadExceptOf.throw] at hlo
                · simp [hmNd, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hlo
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        subst hargsEq
        change (Except.error (BridgeError.unsupportedCCall _ _ _) : Except BridgeError _) = _ at hlo
        cases hlo
    · exfalso
      simp only [Vex.evalExpr, Except.bind, bind, pure, Except.pure] at hev
      cases hargs : Vex.evalExprList .withMemory l g env s0 args with
      | error _ => simp [hargs] at hev
      | ok p =>
        rcases p with ⟨vs, s1⟩; simp only [hargs] at hev
        cases hcc : Vex.evalCCall callee retW vs with
        | error _ => simp [hcc] at hev
        | ok pr =>
          unfold Vex.evalCCall at hcc; split at hcc
          · simp at hcal
          · cases hcc
  | «opaque» tag _ => cases hlo
termination_by exprDepthC expr
decreasing_by
  all_goals (try subst_vars); simp [exprDepthC, exprDepthC.exprListDepth]; try omega

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
