module

public import Silmaril.SSA.HavocDerivations.Local.Thms
public import Silmaril.SSA.HavocDerivations.Removal.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Entry

/-! # Moving a precise exhale under an input bound -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q P : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

/-- At the input, the part to be removed has at most one cell.
No address term is required. Removal can use a weaker precise predicate
whose other instances own arbitrarily many cells. -/
theorem small_exhale
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input P ((spec f).preAt v e) F)) :=
  Proofs.small_exhale hd sub size h

/-- With thread laws, the incoming part can have any uniform finite
size bound. Neither Q nor the concurrent remainder is bounded. -/
theorem bounded_exhale (n : ℕ)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ n)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg true L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input P ((spec f).preAt v e) F)) :=
  Proofs.bounded_exhale n hd sub size h

end SSA.HavocDerivations
