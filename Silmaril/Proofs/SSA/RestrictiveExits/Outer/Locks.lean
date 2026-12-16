module

public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Separate
public import Silmaril.SSA.RestrictiveExits.Outer.Witnesses

/-! # Both cancellation laws for locks enlarge the theory of exchanges -/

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

theorem jump_type (P : CAssn T Γ) : D (.reg .part target jump P Fx.none) :=
  .conseq _ (.app _ (.stoup _) _ (Fx.le_none _)) (fun _ _ _ => trivial)

theorem lock_allowed (h : A .newlockDestroy) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (lock.judg true) := by
  let R : FmlIn T [] := empty
  have d := jump_type (R.assn.star .emp)
  have w := d.wk' ax_substClosed (.base .lck)
  have v := CDer.destroy .part (R := R.wk) (F := Assn.emp.wk) (v := .var .z) w
  have u := CDer.newlock (𝓔 := eff 𝔸) .part (R := R) (F := .emp) (L := target) (ε := Fx.nbOnly.both Fx.none)
    (fun γ => thr_precise (R.at γ)) (by intro e; cases e) v
  exact .law (.newlockDestroy h R jump) u d

theorem whole_allowed (h : A .acquireRelease) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (whole.judg true) := by
  let R : FmlIn T [.base .lck] := empty
  let v : Tm sig .pure [.base .lck] (.base .lck) := .var .z
  have t := CDer.release .part (m := ⊤) (O := insert R.lv ∅) (R := R) (v := v)
    (hx := one_pos) (hx' := le_refl 1) (F := Assn.emp) (by intro e; cases e)
    (jump_type (𝔸 := 𝔸) _)
  have u := CDer.acquire1 .part (O := ∅) (by intro e; cases e) t
  exact .law (.acquireRelease h R v jump) u (jump_type _)

theorem inhabited : ((empty (𝔸 := 𝔸) (Γ := [])).assn.star .emp).sat () |>.Nonempty := by
  rw [SSA.Std.star_emp, show (empty (𝔸 := 𝔸)).assn = Assn.emp from fml_emp_assn 0]
  exact ⟨_, rfl⟩

private theorem whole_input (a : 𝔸) : ((wholeInput (𝔸 := 𝔸)).sat ((), a)).Nonempty := by
  rw [wholeInput, SSA.Std.star_emp]
  let c := cellAt 1 one_pos (le_refl 1) false (.var .z) (empty (𝔸 := 𝔸) (Γ := [.base .lck])) ((), a)
  exact ⟨(c, .obs ⊤ ∅), (emp, .obs ⊤ ∅), (c, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    join_comm (join_emp c), join_emp _⟩

theorem lock_excluded :
    ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (lock.judg true) := by
  intro d
  obtain ⟨z, s, k⟩ := start (inhabited (𝔸 := 𝔸))
  have e := congrArg HeapTest.Ans.mark (sound d rfl () z s k).2
  exact (show True = False from e) ▸ trivial

theorem whole_excluded :
    ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (whole.judg true) := by
  intro d
  obtain ⟨a⟩ := Infinite.nonempty 𝔸
  obtain ⟨z, s, k⟩ := start (whole_input a)
  have e := congrArg HeapTest.Ans.mark (sound d rfl ((), a) z s k).2
  exact (show True = False from e) ▸ trivial

end Silmaril.SSA.RestrictiveExits.Outer.Arguments
