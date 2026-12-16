module

public import Silmaril.SSA.RefinedConcurrent.Defs
import Silmaril.Proofs.SSA.RefinedConcurrent.Read
import Silmaril.Proofs.SSA.RefinedConcurrent.Stoup
import Silmaril.Proofs.SSA.RefinedConcurrent.Positive

/-!
# Stoup substitution in the concurrent calculus

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

/-! ## S4. Failure of unrestricted syntactic stoup substitution -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem weakRead_valid (f : Std.SEOp) : ((weakRead 𝔸).sp f).Valid ((weakRead 𝔸).fresh f) :=
  Proofs.weakRead_valid f

variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}

variable {𝓔 : CEffAlg (Std.thr 𝔸)} {Ax : CAx (Std.thr 𝔸)}

/-- A typing at a state requires enough cells for each consecutive read. -/
theorem read_bound {r : CTm (Std.thr 𝔸) Γ l .reg} {μ : Mode} {Q : CAssn (Std.thr 𝔸) Γ}
    {L : LTyR (Std.thr 𝔸).parts Γ l} {ε : 𝓔.E Γ}
    (h : CDer (weakRead 𝔸) 𝓔 Ax (.reg μ L r Q ε))
    {γ : (Std.model 𝔸).env Γ} {z : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} (hz : z ∈ Q.sat γ) :
    reads r ≤ z.1.1.dom.card :=
  Proofs.read_bound h hz

/-- With valid triples and no custom equations, unrestricted (S4) fails
    even from two total typings. The result cannot be typed at any effect. -/
theorem stoup_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := weakRead 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    ∃ M ε, CDer Sg 𝓔 Ax (.reg .tot M r Q ε) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ δ, ¬ CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t) Q δ)) ∧
      (∀ b s, ¬ CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) s Q)) :=
  Proofs.stoup_fails 𝔸

/-- Abstracting the first read refutes the label version as well. -/
theorem label_stoup_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := weakRead 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    let u := CTm.lam (A := .unit) r.wk
    ∃ M φ, CDer Sg 𝓔 Ax (.lab .tot M u (.arr .unit Q.wk φ)) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ ψ, ¬ CDer Sg 𝓔 Ax (.lab μ L (u.ssubst t) (.arr .unit Q.wk ψ))) ∧
      (∀ b s ψ, ¬ CDer Sg 𝓔 Ax (.eqLab b L (u.ssubst t) s (.arr .unit Q.wk ψ))) :=
  Proofs.label_stoup_fails 𝔸

end

/-! ## S4. Checked read-only invariants -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} {μ ν : Mode} {Q : CAssn T Γ} {ε : 𝓔.E Γ}

theorem eliminate_ro {j : CJudg T 𝓔} (h : Checked Sg 𝓔 Ax j) :
    CDerOn Sg 𝓔 Ax (· ≠ .roInv) j :=
  Proofs.eliminate_ro h

theorem check_no_ro {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax (· ≠ .roInv) j) :
    Checked Sg 𝓔 Ax j :=
  Proofs.check_no_ro h

theorem subst_region (hA : CLaw.SubstClosed 𝓔 Ax) (hm : Mode.Below ν μ)
    {r : CTm T Γ k .reg} (ht : CDer Sg 𝓔 Ax (.lab ν L t M)) (hr : Checked Sg 𝓔 Ax (.reg μ M r Q ε)) :
    CDer Sg 𝓔 Ax (.reg ν L (r.ssubst t) Q ε) :=
  Proofs.subst_region hA hm ht hr

theorem subst_label (hA : CLaw.SubstClosed 𝓔 Ax) (hm : Mode.Below ν μ)
    {m : S.LTy} {K : LTyR T.parts Γ m} {s : CTm T Γ k (.lab m)}
    (ht : CDer Sg 𝓔 Ax (.lab ν L t M)) (hs : Checked Sg 𝓔 Ax (.lab μ M s K)) :
    CDer Sg 𝓔 Ax (.lab ν L (s.ssubst t) K) :=
  Proofs.subst_label hA hm ht hs

theorem subst_eq_region (hA : CLaw.SubstClosed 𝓔 Ax) {b : Bool} {t' : CTm T Γ l (.lab k)}
    {r r' : CTm T Γ k .reg} {δ : 𝓔.E Γ}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hr : Checked Sg 𝓔 Ax (.reg .part M r Q ε)) (hr' : Checked Sg 𝓔 Ax (.reg .part M r' Q δ))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (er : CDer Sg 𝓔 Ax (.eqReg b M r r' Q)) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') Q) :=
  Proofs.subst_eq_region hA ht ht' hr hr' et er

theorem subst_eq_label (hA : CLaw.SubstClosed 𝓔 Ax) {b : Bool} {t' : CTm T Γ l (.lab k)}
    {m : S.LTy} {K : LTyR T.parts Γ m} {s s' : CTm T Γ k (.lab m)}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hs : Checked Sg 𝓔 Ax (.lab .part M s K)) (hs' : Checked Sg 𝓔 Ax (.lab .part M s' K))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (es : CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  Proofs.subst_eq_label hA ht ht' hs hs' et es

end

/-! ## S4. Semantic substitution -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {𝓔 : CEffAlg T} {Es : EffSem I} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {μ : Mode} {t : CTm T Γ l (.lab k)} {Q : CAssn T Γ} {ε : 𝓔.E Γ}

/-- Semantic substitution keeps safety in the given mode and all the
    predicates of the given effect, including across read-only invariants. -/
theorem valid_region (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {r : CTm T Γ k .reg} (ht : (CJudg.lab (𝓔 := 𝓔) μ L t M).Valid Es)
    (hr : (CJudg.reg μ M r Q ε).Valid Es) :
    (CJudg.reg μ L (r.ssubst t) Q ε).Valid Es :=
  Proofs.valid_region hE hW ht hr

theorem valid_label (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {m : S.LTy} {K : LTyR T.parts Γ m} {s : CTm T Γ k (.lab m)}
    (ht : (CJudg.lab (𝓔 := 𝓔) μ L t M).Valid Es)
    (hs : (CJudg.lab (𝓔 := 𝓔) μ M s K).Valid Es) :
    (CJudg.lab (𝓔 := 𝓔) μ L (s.ssubst t) K).Valid Es :=
  Proofs.valid_label hE hW ht hs

end

end SSA.RefinedConcurrent
