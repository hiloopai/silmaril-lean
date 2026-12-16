module

public import Silmaril.SSA.HavocDerivations.Defs
import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms

/-! # Forward the read on both sides of the reset -/

public section

namespace SSA.HavocDerivations.Proofs

open ContextsComparison
open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .val :: Γ) k .reg} {ε : Fx}

private theorem subst_reset :
    (CTm.havoc Q.wk r).subst₁ w = CTm.havoc Q (r.subst₁ w) := by
  rw [CTm.subst₁, CTm.subst_havoc, Assn.substS_wk_cons, Assn.substS_id]

private theorem substitute
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.read).postAt l w) F.wk) ε)) :
    D (.reg .part L (r.subst₁ w) (input Q (pt l w) F) ε) := by
  let σ := (Subst.id Γ).cons w
  have s := h.subst (CLaw.substClosed ax_substClosed) σ
  change D (.reg .part (L.wk.substS σ) (r.subst₁ w)
    ((input Q.wk ((spec SEOp.read).postAt l w) F.wk).substS σ) ε) at s
  rw [show L.wk.substS σ = L by rw [LTyR.substS_wk_cons, LTyR.substS_id]] at s
  apply CDer.conseq .part s
  rintro γ p ⟨q, u, hq, ⟨a, f, ⟨ha, ht, ho⟩, hf, j⟩, j'⟩
  change p ∈ (input Q.wk ((spec SEOp.read).postAt l w) F.wk).sat ((thr 𝔸).parts.substEnv ((Subst.id Γ).cons w) γ)
  rw [Model.substEnv_cons, Model.substEnv_id]
  exact ⟨q, u, hq, ⟨a, f, ⟨⟨(thr 𝔸).val_eq w γ, ha⟩, ht, ho⟩, hf, j⟩, j'⟩

private theorem forward
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.read).postAt l w) F.wk) ε)) :
    D (.eqReg b L (.op SEOp.read l r) (r.subst₁ w) (input Q (pt l w) F)) := by
  have t := substitute h
  rw [input_swap] at h t ⊢
  have o := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F)
    (ε := ε) .part (f := SEOp.read) l w h
  rw [read_preAt] at o
  exact .law' (.ax (.read l w r fun _ _ ⟨a, u, ha, _, j⟩ => ⟨a, u, ha, trivial, j⟩)) o t

/-- The witness of the declared read precondition supplies the read
result. The continuation may use this result and contain thread nodes. -/
theorem read_commute (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.read).postAt l w) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.read l r)) (.op SEOp.read l (CTm.havoc Q.wk r))
      (input Q (pt l w) F)) := by
  have cl : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) := CLaw.substClosed ax_substClosed
  have e := UpTo.congruence cl hd (forward (b := b) h)
  have u := UpTo.typing cl (Q := Q.wk (A := .base SBase.val)) (fun γ => hd γ.1) h
  have f := forward (L := L) (b := b) (Q := Q) (F := F) (l := l) (w := w) u
  rw [subst_reset] at f
  exact e.transReg f.symmReg

/-- Absorption at the same split, with only the suffix typing. -/
theorem read_past (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.read).postAt l w) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.read l (CTm.havoc Q.wk r)))
      (.op SEOp.read l (CTm.havoc Q.wk r)) (input Q (pt l w) F)) := by
  have cl : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) := CLaw.substClosed ax_substClosed
  have u := UpTo.typing cl (Q := Q.wk (A := .base SBase.val)) (fun γ => hd γ.1) h
  have f := forward (L := L) (b := b) (Q := Q) (F := F) (l := l) (w := w) u
  rw [subst_reset] at f
  exact .transReg (UpTo.congruence cl hd f) (.transReg (UpTo.idem cl hd (substitute h)) f.symmReg)

end SSA.HavocDerivations.Proofs
