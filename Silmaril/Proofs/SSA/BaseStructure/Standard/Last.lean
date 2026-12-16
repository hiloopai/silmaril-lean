module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Replace
import Silmaril.Proofs.SSA.BaseStructure.Standard.Erase
import Silmaril.Proofs.SSA.BaseStructure.Standard.Nonblocking

/-!
# Reapplying replacement for heap code

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable {Δ : Ctx Std.sig} {l : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l} {A : Std.sig.Ty}
  {P F : Assn (Std.model 𝔸) Γ} {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
  {r : RTm (Std.model 𝔸) (A :: Γ) l .reg} {c : RTm (Std.model 𝔸) Γ (.arr A) .reg}
  {ε ε' : Fx}

/-- Arbitrary nested replacements are harmless when the conclusion requires
only a typing of a region, with its original mode and stoup but no effect guarantee. -/
theorem loose_reg {m : Mode} {s : RTm (Std.model 𝔸) Γ l .reg}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L s P ε)) :
    On Sg (HeapTypicality.effects 𝔸) NoReplace (.reg m L s P Fx.none) :=
  regular_insert (.narrowReg (by unfold Regular; decide) (erase_reg h) (SubD.seq L .none)) trivial

/-- Preserve replacement itself under simultaneous substitution. The endpoint
typings can use arbitrary replacement producers as long as they omit `roInv`. -/
theorem last_subst (σ : Subst Γ Δ) (hc : Producer Q c P) (hp : HeapTypicality.Exact P) (hq : NoChoice Q)
    (hl : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv (.reg .part L (.slet (.lam r) c) (P.star F) ε))
    (hr : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv (.reg .part L (statement P Q r) (P.star F) ε')) :
    Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)) .replace
      (subst (heapSubst 𝔸) (.eqReg L (.slet (.lam r) c) (statement P Q r) (P.star F)) σ) := by
  obtain ⟨_, hn, h⟩ := producer_exit σ hp hc
  have el := producer_subst (of_noReplace (loose_reg hl)) σ
  have er := producer_subst (of_noReplace (loose_reg hr)) σ
  simp only [subst, ctx, statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift] at el er ⊢
  exact .replace (r.subst σ.lift) h hn (fun _ => hp _) (subst_noChoice hq σ) (fun x => ⟨x, rfl⟩) el er

/-- For a heap-code producer, only `roInv` is excluded in the three typings.
The weakened equation can end in the original replacement rule. -/
theorem heap_last_replace (B : Std.sig.Ty) (hc : HeapCode c) (hp : HeapTypicality.Exact P)
    (hq : NoChoice Q) {ε₀ : Fx}
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv (.reg .tot (.arr A (freshExit Q) .one) c P ε₀))
    (hl : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv (.reg .part L (.slet (.lam r) c) (P.star F) ε))
    (hr : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv (.reg .part L (statement P Q r) (P.star F) ε')) :
    Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)) .replace
      (wk B (.eqReg L (.slet (.lam r) c) (statement P Q r) (P.star F))) := by
  have he := last_subst (Subst.ofRen (Ren.wk (A := B))) (code_producer hc h) hp hq hl hr
  simpa only [wk, subst, ctx, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    Assn.substS_ofRen, ← Assn.wk_eq_ren, ← wk_eq_subst] using he

end SSA.BaseStructure.Standard.Proofs
