module

public import Silmaril.SSA.BasePreservation.DiscardName.Defs
import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Reflection
import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Exchange
import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Distinct

/-!
# Deleting and introducing a discarded location

New results for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-discard-name.md`.
-/

public section

namespace SSA.BasePreservation.DiscardName
open Ref SSA.Std BaseStructure Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε δ : Fx} {m : Mode}
  {r s t : RTm (model N) Γ l .reg}

/-! ## Arbitrary action contracts and standard effects -/

section
variable {S : Specs (model N)}
local notation "D" => Der S (HeapTypicality.effects N)

/-- If the inhale ignores the generated address, fresh availability implies ordinary availability. -/
theorem avail {Q : Assn (model N) (A :: Γ)} (h : (Q.ren (Ren.wk (A := Addr)).lift).AvailNu) :
    Q.Avail :=
  Proofs.avail h

/-- Delete an unused generator. No restrictions on the derivation or loss of effects. -/
theorem contract (d : D (.reg m L (.new r.wk) P ε)) :
    D (.reg m L r P ε) ∧ D (.eqReg L (.new r.wk) r P) :=
  Proofs.contract d

/-- Introduce one at the original grade when the body is typable at fresh inputs, at any grade. -/
theorem expand (d : D (.reg m L r P ε))
    (h : D (.reg m (L.wk (A := Addr)) r.wk (P.wk.and Assn.fresh) δ)) :
    D (.reg m L (.new r.wk) P ε) ∧ D (.eqReg L (.new r.wk) r P) :=
  Proofs.expand d h

/-- Ordinary weakening of the typing, even after dropping all promises, suffices. -/
theorem of_wk (d : D (.reg m L r P ε)) (h : D (wk Addr (.reg m L r P δ))) :
    D (.reg m L (.new r.wk) P ε) ∧ D (.eqReg L (.new r.wk) r P) :=
  Proofs.of_wk d h

/-- Insert the name if the original proof allows effect transfer but omits read-only invariance. -/
theorem noInv (d : On S (HeapTypicality.effects N) Standard.NoInv (.reg m L r P ε)) :
    D (.reg m L (.new r.wk) P ε) ∧ D (.eqReg L (.new r.wk) r P) :=
  Proofs.noInv d

/-- With an empty equation table, unused generators compare exactly when the regions
compare in the original context and both prefixed regions admit a partial typing. -/
theorem equation_iff (ha : ∀ {Δ k} X (x y : RTm (model N) Δ k .reg) Q, ¬ S.ax X x y Q) :
    D (.eqReg L (.new r.wk) (.new t.wk) P) ↔
      D (.eqReg L r t P) ∧ D (.reg .part L (.new r.wk) P Fx.none) ∧ D (.reg .part L (.new t.wk) P Fx.none) :=
  Proofs.equation_iff ha

/-- Lift a region equation using just the two weakened partial typings. -/
theorem close_eq (ha : ∀ {Δ k} X (x y : RTm (model N) Δ k .reg) Q, ¬ S.ax X x y Q)
    (e : D (.eqReg L r t P)) (a : D (wk Addr (.reg .part L r P Fx.none)))
    (b : D (wk Addr (.reg .part L t P Fx.none))) :
    D (.eqReg L (.new r.wk) (.new t.wk) P) :=
  Proofs.close_eq ha e a b

end

/-! ## The converse of fresh-name congruence and S2 -/

open Weakening (code result forward)

/-- For the five original contracts, opening these equations suffices for all of weakening. -/
theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
    (∀ {Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg},
      Proven (.eqReg L (.new r.wk) (.new t.wk) P) →
      Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh))) :=
  Proofs.weakening_iff (N := N)

/-- With imprecise allocation even restricting the open equation to fresh inputs fails. -/
theorem Imprecise.counterexample (N : Type) [DecidableEq N] [Infinite N] :
    let r := forward (code N)
    let t := RTm.specTm .emp (result N)
    let L := LTyR.arr (I := model N) (Γ := []) (.base SBase.val) .top Fx.one
    Der (Weakening.specs N) (HeapTypicality.effects N) (.eqReg L (.new r.wk) (.new t.wk) .emp) ∧
      ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
        (.eqReg (L.wk (A := Addr)) r.wk t.wk (Assn.emp.and Assn.fresh)) :=
  Proofs.counterexample N

/-- The unused generator can promise determinism even when its open body cannot. -/
theorem Imprecise.scheduler (N : Type) [DecidableEq N] [Infinite N] :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr (.base SBase.val) .top .one) (.new (Weakening.program N).wk) .emp Fx.detNb) ∧
      ∀ (m : Mode) (φ : Fx), φ.det →
        ¬ Der (Weakening.specs N) (HeapTypicality.effects N) (wk Addr (Weakening.regionTyping N m φ)) :=
  Proofs.imprecise N

/-! ## Parallel composition in the base calculus -/

/-- The thread side condition is unchanged. -/
theorem thread (r : RTm (model N) Γ l .reg) : (RTm.new r.wk).Thr ↔ r.Thr :=
  Proofs.thread r

/-- Remove a finite prefix of discarded generators at the root. -/
theorem Peel.contract {S : Specs (model N)} (p : Peel r s) (d : Der S (HeapTypicality.effects N) (.reg m L r P ε)) :
    Der S (HeapTypicality.effects N) (.reg m L s P ε) ∧ Der S (HeapTypicality.effects N) (.eqReg L r s P) :=
  Proofs.peel p d

/-- Remove independent prefixes on the left, on the right and after the join. -/
theorem parallel {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
    {t t' : RTm (model N) (B :: A :: Γ) l .reg}
    (u : Peel x x') (v : Peel y y') (w : Peel t t') (d : Proven (.reg m L (.par x y t) P ε)) :
    Proven (.reg m L (.par x' y' t') P ε) :=
  Proofs.parallel u v w d

section
open Parallel (beside exit)
variable (N)

/-- The two threads compare, and both complete parallel terms are typable. -/
theorem comparable (left : Bool) :
    Proven (.eqReg (exit N) (.new (wrapped N).wk) (wrapped N) .emp) ∧
      Proven (.reg .part (exit N) (beside left (.new (wrapped N).wk)) .emp Fx.none) ∧
      Proven (.reg .part (exit N) (beside left (wrapped N)) .emp Fx.none) :=
  Proofs.comparable N left

/-- No base equation compares the parallel terms, whichever thread is chosen. -/
theorem no_parallel_eq (left : Bool) :
    ¬ Proven (.eqReg (exit N) (beside left (.new (wrapped N).wk)) (beside left (wrapped N)) .emp) :=
  Proofs.no_parallel_eq N left

end

/-! ## Commuting two names can cost totality -/

/-- The inner ignored location becomes the outer one. -/
theorem swap_inner (r : RTm (model N) (Addr :: Γ) l .reg) :
    (r.wk (A := Addr)).ren Ren.swap = r.ren Ren.wk.lift :=
  Proofs.swap_inner r

/-- The reverse swap puts the ignored location beside the body. -/
theorem swap_outer (r : RTm (model N) (Addr :: Γ) l .reg) :
    (r.ren (Ren.wk (A := Addr)).lift).ren Ren.swap = r.wk :=
  Proofs.swap_outer r

section
variable {S : Specs (model N)} {E : EffAlg (model N)}

/-- The outer address must work for every ambient heap. The inner one may depend on it. -/
theorem two_names {A : sig.Ty} {Q : Assn (model N) (A :: Addr :: Addr :: Γ)}
    {t : RTm (model N) (A :: Addr :: Addr :: Γ) l .reg} {ε : E.E Γ}
    (d : Der S E (.reg .tot L (.new (.new (.inhale A Q t))) P ε))
    (γ : (model N).env Γ) (hp : (P.sat γ).Nonempty) :
    ∃ a : N, ∀ w : Heap N, ∃ (b : N) (v : (model N).ty A) (p z : Heap N),
      p ∈ Q.sat (((γ, a), b), v) ∧ Join w p z :=
  Proofs.two_names d γ hp

/-- An intervening discarded location precludes every total typing at an inhabited input. -/
theorem no_total {L : LTyR (model N) [] Limits.out} {P : Assn (model N) []} {ε : E.E []}
    (hp : ∃ γ w, w ∈ P.sat γ) : ¬ Der S E (.reg .tot L (inside N) P ε) :=
  Proofs.no_total hp

end

variable (N)
local notation "G" => Fx.detNb.both (Fx.none.both Fx.one)

/-- The outer placement admits a total typing at the original grade. -/
theorem total : Proven (.reg .tot (Limits.finish N) (outside N) .emp G) :=
  Proofs.total N

/-- The inner placement retains the partial grade and the comparison to a single generator. -/
theorem acquire : Proven (.reg .part (Limits.finish N) (inside N) .emp G) ∧
    Proven (.eqReg (Limits.finish N) (inside N) (Limits.adjacent N) .emp) :=
  Proofs.acquire N

/-- The two placements are related by the pinned fresh-name exchange rule. -/
theorem exchange : Proven (.eqReg (Limits.finish N) (inside N) (outside N) .emp) :=
  Proofs.exchange N

end SSA.BasePreservation.DiscardName
