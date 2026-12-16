module

public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Locks

/-! # Both laws that cancel a fork enlarge the theory of exchanges -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open Witness
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
variable {A : Law → Prop}

private theorem child (R : FmlIn T Γ) :
    D (.reg .tot (.arr .unit ((Ref.obsA T _ R.lv ∅).star R.wk.assn) .none)
        jump ((Ref.obsA T _ R.lv ∅).star R.assn) Fx.none) :=
  .conseq _ (.app _ (.stoup _) _ (Fx.le_none _)) (fun _ _ h => h)

private theorem spawn {R : FmlIn T Γ} {r : CTm T (.base .tid :: Γ) (.arr .unit) .reg}
    (d : D (.reg .part target r ((handle (.var .z) R.wk).star .emp) Fx.none)) :
    D (.reg .part target (.fork R R jump r) (R.assn.star .emp) Fx.none) := by
  refine .subEffectReg .part (.fork (𝓔 := eff 𝔸) (φ := Fx.none) (ε := Fx.none) (εc := Fx.none)
    (fun γ => thr_precise (R.at γ)) ?_ d) (Fx.le_none _)
  refine .conseq _ (.app _ (.stoup _) _ (Fx.le_none _)) ?_
  rintro γ _ ⟨p, q, ⟨hp, ep⟩, hq, j⟩
  exact ⟨p, q, ⟨hp, by rw [ep]; intro e; cases e⟩, hq, j⟩

private theorem joined (R : FmlIn T Γ) (v : Tm sig .pure Γ (.base .tid)) :
    D (.reg .part target (.join v jump) ((handle v R).star .emp) Fx.none) :=
  .subEffectReg _ (.join (jump_type _)) (Fx.le_none _)

private theorem prelude {P : CAssn T Γ} {r : CTm T (.unit :: Γ) (.arr .unit) .reg}
    (d : D (.reg .part target r P.wk Fx.none)) :
    D (.reg .part target (.slet (.lam r) jump) P Fx.none) :=
  .sletReg _ (.lam _ d) (.conseq _ (.app _ (.stoup _) _ (Fx.le_none _)) (fun _ _ h => h))

theorem fork_allowed (h : A .forkJoin) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (fork.judg true) := by
  let R : FmlIn T [] := empty
  exact .law (.forkJoin h R R jump jump) (spawn (joined R.wk (.var .z))) (prelude (jump_type _))

theorem first_allowed (h : A .forkFirst) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (first.judg true) := by
  let R : FmlIn T [] := empty
  refine .law (.forkFirst h R R jump jump trivial (child R)) (spawn (prelude ?_))
    (prelude (prelude (jump_type _)))
  rw [SSA.Std.wk_star, handle_wk, SSA.Std.wk_emp]
  exact joined R.wk.wk (.var (.s .z))

theorem fork_excluded :
    ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (fork.judg true) := by
  intro d
  obtain ⟨z, s, k⟩ := start (inhabited (𝔸 := 𝔸))
  have e := congrArg HeapTest.Ans.mark (sound d rfl () z s k).2
  simp [jump, HeapTest.test, HeapTest.seq, HeapTest.Ans.bind, HeapTest.signal, HeapTest.pureC, HeapTest.run] at e

theorem first_excluded :
    ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (first.judg true) := by
  intro d
  obtain ⟨z, s, k⟩ := start (inhabited (𝔸 := 𝔸))
  have e := congrArg HeapTest.Ans.mark (sound d rfl () z s k).2
  simp [jump, HeapTest.test, HeapTest.seq, HeapTest.Ans.bind, HeapTest.signal, HeapTest.pureC, HeapTest.run] at e

end Silmaril.SSA.RestrictiveExits.Outer.Arguments
