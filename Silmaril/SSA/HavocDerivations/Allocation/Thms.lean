module

public import Silmaril.SSA.HavocDerivations.Response.Thms
public import Silmaril.SSA.HavocDerivations.Entry.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Allocation

/-! # Exchange allocation with inhale, then with a reset at a bounded entry -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg} {ε : Fx}

local notation "Loc" => Ty.base SBase.loc

/-- A unit inhale commutes with allocation. The inhaled assertion
need not be precise or available. The allocated name remains bound. -/
theorem inhale_alloc
    (h : D (.reg .part L.wk r (input Q.wk (pt (.var .z) w.wk) F.wk) ε)) :
    D (.eqReg b L (.inhale .unit Q.wk (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.inhale .unit Q.wk.wk r.wk)) F) :=
  Proofs.inhale_alloc h

/-- Removing a named cell commutes with allocating a fresh location.
The assertion may restrict the old contents. -/
theorem exhale_alloc (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.exhale .unit Q.wk.wk r.wk)) ((liftA T Q).star F)) :=
  Proofs.exhale_alloc cell h

/-- Both allocation laws for a precise reset when the *incoming*
part has at most one cell. The assertion used to refill can also
allow larger heaps. The suffix is typed for all restored parts. -/
theorem alloc_small (p : Placement) {P : Assn (model 𝔸) Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.alloc w r)
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T P).star F)) :=
  Proofs.alloc_small p hd sub size h

/-- Both allocation laws with a uniform finite bound on the incoming
part, when the outer equation flag allows thread laws. Sizes after
refill and the concurrent remainder are unrestricted. -/
theorem alloc_bounded (p : Placement) (n : ℕ) {P : Assn (model 𝔸) Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ n)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg true L (p.region Q SEOp.alloc w r)
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T P).star F)) :=
  Proofs.alloc_bounded p n hd sub size h

/-- Commute-havoc for allocation when Q restricts a named cell.
The suffix can use the fresh address, its contents and the restored
cell. The concurrent frame may contain tokens or obligations. -/
theorem alloc_commute (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w r))
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T Q).star F)) :=
  Proofs.alloc_commute cell h

/-- Havoc-past for allocation, with the same hypotheses as exchange. -/
theorem alloc_past (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w (CTm.havoc Q.wk r)))
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T Q).star F)) :=
  Proofs.alloc_past cell h

end SSA.HavocDerivations
