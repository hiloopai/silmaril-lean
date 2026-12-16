module

import Silmaril.SSA.BaseS7.Thms

/-! Clients of the base judgment of Neel Krishnaswami's *ssa-v2*.
No concurrent equation or second endpoint typing is used. -/

open SSA SSA.Nom SSA.Std SSA.Ref SSA.BaseStructure SSA.BaseStructure.Standard
open SSA.RuleCorrespondence SSA.BaseS7

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {i j k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ i} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N

example (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) Γ i .reg) (h : On G E NoInv (.reg .tot L (.op SEOp.write (.pair a v) r.wk) P ε)) :
    Der G E (.reg .tot L (.exhale .unit (ptAny a).wk (.inhale .unit (pt a v).wk.wk r.wk.wk)) P ε) :=
  (move (.writeRefill a v r) h).1

/-- Apply the new theorem *after* introducing read-only invariance at the active stoup. -/
example (a : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) (.base .val :: Γ) i .reg)
    (h : Der G E (.reg m L (.op SEOp.read a r) P ε)) (hr : ε.ro) (U F : Assn (model N) Γ) (δ : Fx) :
    Der G E (.reg m (((L.and U).star F).seq δ)
      (.observe (.base .val) (pt a.wk (.var .z)) r) ((P.and U).star F) (ε.both δ)) :=
  (BaseS7.action (.readObserve a r) (Der.roInv h hr U F δ)).1

/-- The same free program admits an exact partial bound but no total bound. -/
example :
    let a : Tm sig .pure [.base .loc] (.base .loc) := .var .z
    let v := numT 7
    let L : LTyR (model ℕ) [.base .loc] (.arr .unit) := .arr .unit .top .one
    let r : RTm (model ℕ) [.unit, .base .loc] (.arr .unit) .reg :=
      .inhale .unit (pt a v).wk.wk (.app .stoup .unit)
    Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.reg .part L (.op SEOp.free a r) (ptAny a) (Fx.detNb.both (Fx.none.both Fx.one))) ∧
    ∀ δ, ¬ Der (baseSpecs ℕ) (HeapTypicality.effects ℕ) (.reg .tot L (.op SEOp.free a r) (ptAny a) δ) := by
  intro a v L r
  let γ : (model ℕ).env [.base .loc] := (PUnit.unit, 4)
  obtain ⟨⟨w, hw⟩, h⟩ := adjacent_refill a v γ
  refine ⟨(move (.exhaleFree a r (by intro e; cases e)) ?_).1, fun _ => no_free_refill a v _ ⟨γ, w, hw⟩⟩
  exact .forgetReg (by unfold NoInv; decide) (mono h (fun _ x => x.1))

example (x : RTm (model N) Γ i (.lab j)) (t : RTm (model N) Γ (.prod (.prod j k) k) (.lab k))
    (M : LTyR (model N) Γ k) (h : On (specs N) E NoInv (.lab .part L (.fix x (.fix .stoup t)) M)) :
    Der (specs N) E (.lab .part L (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  (diagonal x t h).1

example {t : RTm (model N) Γ i (.lab j)} (s : RTm (model N) Γ i (.lab k)) {M : LTyR (model N) Γ j}
    (h : Der G E (.lab m L t M)) : Der G E (.lab m L (.fst (.pair t s)) M) := by
  obtain ⟨_, d⟩ := unused (T := G) (m := m) (L := L) s
  exact .fst (.pair h (toDer d))

#check SSA.BaseS7.let_reverse
#check SSA.BaseS7.expand_naturality
#check SSA.BaseS7.cancel
