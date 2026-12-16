module

public import Silmaril.SSA.StoupRead.Defs
import Silmaril.Proofs.SSA.StoupRead.Domain
import Silmaril.Proofs.SSA.StoupRead.Obstruction

/-! # Stoup substitution with Neel Krishnaswami's unchanged standard specifications -/

public section

namespace Silmaril.SSA.StoupRead

open _root_.SSA Nom Ref SepAlg RefinedConcurrent
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ Δ : Ctx Std.sig} {l : Std.sig.LTy} {P : Std.sig.CTy}
variable {𝓔 : CEffAlg (Std.thr 𝔸)} {Ax : CAx (Std.thr 𝔸)}

theorem admits_ren (t : CTm (Std.thr 𝔸) Γ l P) (ρ : Ren Γ Δ)
    (δ : (Std.model 𝔸).env Δ) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.ren ρ) δ x D ↔ Admits t ((Std.model 𝔸).renEnv ρ δ) x D :=
  Proofs.admits_ren t ρ δ x D

theorem admits_wk (t : CTm (Std.thr 𝔸) Γ l P) {B : Std.sig.Ty}
    (γ : (Std.model 𝔸).env Γ) (b : (Std.model 𝔸).ty B) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.wk (A := B)) (γ,b) x D ↔ Admits t γ x D :=
  Proofs.admits_wk t γ b x D

theorem necessary {j : CJudg (Std.thr 𝔸) 𝓔} (d : CDer (Std.specs 𝔸) 𝓔 Ax j) : Bound j :=
  Proofs.necessary d

theorem standard_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := Std.specs 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readObserve (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    ∃ M ε, CDer Sg 𝓔 Ax (.reg .tot M r Q ε) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ δ, ¬ CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t) Q δ)) ∧
      (∀ b s, ¬ CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) s Q)) :=
  Proofs.standard_fails 𝔸

theorem label_standard_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := Std.specs 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readObserve (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    let u := CTm.lam (A := .unit) r.wk
    ∃ M φ, CDer Sg 𝓔 Ax (.lab .tot M u (.arr .unit Q.wk φ)) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ ψ, ¬ CDer Sg 𝓔 Ax (.lab μ L (u.ssubst t) (.arr .unit Q.wk ψ))) ∧
      (∀ b s ψ, ¬ CDer Sg 𝓔 Ax (.eqLab b L (u.ssubst t) s (.arr .unit Q.wk ψ))) :=
  Proofs.label_standard_fails 𝔸

end Silmaril.SSA.StoupRead
