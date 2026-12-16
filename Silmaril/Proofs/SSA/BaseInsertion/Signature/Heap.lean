module

public import Silmaril.SSA.BaseInsertion.Signature.Rules
import Silmaril.SSA.RuleCorrespondence.Heap
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Instances
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Denotation

/-!
# Interpreting each heap equation on the original machine

Use Silmaril's proof of Neel Krishnaswami's heap laws. Even an opaque
instruction below a binder implements an ordinary allocation, and lowering
preserves the actual outcomes of each typed side on every frame.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref ImplementationMaps

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ k} {r s : RTm (model N) Γ k .reg}

private theorem wkA {A : sig.Ty} (P : Assn (model N) Γ) :
    lowerA (P.wk (A := A)) = (lowerA P).wk := rfl

private theorem pt_lower (l : Tm sig .pure Γ loc) (v : Tm sig .pure Γ value) :
    lowerA (pt (N := N) l v) = Std.pt (lowerV l) (lowerV v) := by
  refine Assn.ext fun γ => ?_
  simp only [pt, Std.pt, val_lower]

private theorem any_lower (l : Tm sig .pure Γ loc) :
    lowerA (ptAny (N := N) l) = Std.ptAny (lowerV l) := by
  refine Assn.ext fun γ => ?_
  simp only [ptAny, Std.ptAny, val_lower]

private theorem havoc_lower (P : Assn (model N) Γ) (r : RTm (model N) Γ k .reg) :
    lower (RTm.havoc P r) = RTm.havoc (lowerA P) (lower r) := by
  simp only [RTm.havoc, lower, wkA, wkT]

private theorem pre_lower (f : Op) (v : Tm sig .pure Γ (sig.esrc f))
    (e : Tm sig .pure Γ ((specs N).sp f).G) :
    ∃ e', lowerA (((specs N).sp f).preAt v e) = ((Std.specs N).sp f.impl).preAt (lowerV v) e' := by
  cases f <;> refine ⟨lowerV e, Assn.ext fun γ => ?_⟩ <;>
    exact congrArg₂ ((specs N).sp _).pre (val_lower v γ).symm (val_lower e γ).symm

private theorem heap_lower (h : HeapRule P r s) : RuleCorrespondence.HeapRule (lowerA P) (lower r) (lower s) := by
  cases h with
  | commute f g v u e e' t hp =>
    obtain ⟨a, ha⟩ := pre_lower f v e
    obtain ⟨b, hb⟩ := pre_lower g u e'
    simp only [lower, wkV, swapT]
    refine .commute f.impl g.impl _ _ a b _ ?_
    rw [← ha, ← hb]
    exact hp
  | read l v t hp =>
    simp only [lower, oneT]
    refine .read _ _ _ ?_
    rw [← pt_lower]
    exact hp
  | writeSame l v t hp =>
    simp only [lower, lowerV, wkT]
    refine .writeSame _ _ _ ?_
    rw [← pt_lower]
    exact hp
  | _ =>
    simp only [lower, lowerV, lowerVar, wkT, wkV, wkA, havoc_lower, any_lower, pt_lower]
    rule_by_tag SSA.RuleCorrespondence.HeapRule

private theorem lower_typ (h : TypReg L r P) : TypReg (lowerL L) (lower r) (lowerA P) := by
  intro γ
  rw [lower_post]
  intro u hu g w hj
  obtain ⟨hf, hx⟩ := h γ u hu g w hj
  obtain ⟨hn, he, _⟩ := (out_iff hf).mp (lower_out r γ w hf)
  refine ⟨hn, fun B x v h => ?_⟩
  obtain ⟨C, y, t, h', heq⟩ := (he _).mpr ⟨B, x, v, h, rfl⟩
  obtain ⟨A, z, p, q, e, rest⟩ := hx C y t h'
  exact ⟨A, z, p, q, heq.trans e, rest⟩

theorem heap_valid (h : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) : EqReg L r s P := by
  refine ⟨validReg_none_iff.mpr hr, validReg_none_iff.mpr hs, ?_⟩
  intro γ u hu g w hj
  have he := RuleCorrespondence.heap_valid (heap_lower h) (lower_typ hr) (lower_typ hs)
  exact (lower_out r γ w (hr γ u hu g w hj).1).trans
    ((he.2.2 γ u hu g w hj).trans (lower_out s γ w (hs γ u hu g w hj).1).symm)

end SSA.BaseInsertion.Signature.Proofs
