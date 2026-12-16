module

public import Silmaril.SSA.ImplementationMaps.Computations.Defs

/-! Pure implementations, infinite silent expansion and failure of unconditional reflection. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} {f : S.EOp} (keep : F.body I.sched.ch.kind = none)

/-- Substitution compatibility determines the image of each pure instruction
from its one-variable template. -/
theorem value_pop {Γ : Ctx S} (F : Syntax I) (p : S.POp) (v : Tm S .pure Γ (S.psrc p)) :
    F.value (.pop p v) = (F.value (.pop p (.var .z))).subst (argument (F.value v)) := by
  have h : F.sub (argument v) = argument (F.value v) := by
    funext _ x
    cases x with
    | z => rfl
    | s y => cases y
  rw [← h]
  have k := F.value_subst (.pop p (.var .z)) (argument v)
  have e : (Tm.pop p (.var .z)).subst (argument v) = .pop p v := by
    simp only [Tm.subst, argument, Subst.cons, Tm.up_pure]
  exact (congrArg F.value e.symm).trans k

theorem computed_step (p : Tm S .pure [S.esrc f] (S.etrg f)) (hb : F.body f = some (returning p))
    (a : I.ty (S.esrc f)) (w : W) :
    (reduct F keep).mach.step ⟨f, a⟩ w = some {Res.mk ∅ (I.val p ((), a), w)} := by
  change collapse I.M (F.code ⟨f, a⟩) w = _
  simp only [Syntax.code, hb, returning, RTm.den]
  exact collapse_return _ _

theorem computed_attributes (p : Tm S .pure [S.esrc f] (S.etrg f)) (hb : F.body f = some (returning p)) :
    (reduct F keep).ReadOnly f ∧ (reduct F keep).Deterministic f := by
  constructor
  · intro a w O hs
    exact ⟨_, Option.some.inj (hs.symm.trans (computed_step keep p hb a w))⟩
  · intro a w O hs x hx y hy
    have eq := Option.some.inj (hs.symm.trans (computed_step keep p hb a w))
    rw [eq] at hx hy
    exact hx.trans hy.symm

variable {B T : ActSig} {X : Type} (C : Code B T) (a : B.Act)

theorem silent_forever {x : B.R a} (h : C a = Tree.ret x) :
    expand C (repeatAction (X := X) a) = ⊥ := by
  unfold repeatAction
  rw [expand_dagger]
  simp only [expand_node, h, Tree.ret_bind, expand_ret]
  exact le_antisymm (Tree.dagger_le _ (φ := fun _ => ⊥) (by
    intro y; simp only [Tree.dagF, Tree.ret_bind, Sum.elim_inr, le_refl]) _) bot_le

variable [∀ k, Nominal 𝔸 (B.Arg k)] [∀ k, Nominal 𝔸 (B.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)] (M : Machine 𝔸 T W)

/-- At a divergent implementation the source faults and the target does not. -/
theorem divergent_fault (h : C a = ⊥) (w : W) :
    (pull M C).out (Tree.op a) w = none ∧ M.out (expand C (Tree.op a)) w = some {none} := by
  have hs : (pull M C).step a w = none := by
    change collapse M (C a) w = none
    rw [h, collapse_none]
    exact .inr (.inl M.diverges_bot)
  exact ⟨by simp only [Machine.out, Machine.faults_op_iff, hs, ↓reduceIte],
    by rw [expand_op, h, M.out_bot]⟩

end SSA.Ref.ImplementationMaps.Proofs
