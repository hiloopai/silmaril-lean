module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Control
public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Initialize
public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Pad

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
open TypedCompleteness.Proofs (realize_ren)

variable {P : Assn (model N) Γ} {r : R N Γ A} {d n k : ℕ}

-- Pull one reservation to the front. If a branch has no allocation
-- left, insert a temporary cell and free it before returning.
theorem pull (hr : Block A d n r) (hp : Exact P) (ok : Safe P r) (hn : n = k + 1) :
    ∃ e t, Block A e k t ∧ Eql P r (.op .alloc zero t) := by
  induction hr with
  | jump v =>
    refine ⟨1, _, ?_, pad v⟩
    rw [← Nat.zero_add k]
    exact .op .free _ free_ok (.jump (d := 0) (n := k) _)
  | abort v =>
    exact ⟨0, _, .abort v.wk, .conseqEq (.botEq _ _) (fun γ _ _ => ((model N).val v γ).elim)⟩
  | @op Γ d n f r v hf hr ih =>
    by_cases ha : f = .alloc
    · subst f
      change 1 + n = k + 1 at hn
      have e : n = k := by omega
      subst n
      refine ⟨d + 1, _, ?_, delay v hr hp ok⟩
      rw [← Nat.zero_add k]
      exact .op .write _ write_ok (Direct.rename hr Ren.wk)
    have hc : cost f = 0 := by cases f <;> trivial
    rw [hc, Nat.zero_add] at hn
    obtain ⟨e, t, ht, h⟩ := ih (exact_next hf hp) (safe_next ok) hn
    have eq := cong_op hr (.op .alloc _ alloc_ok ht) hf hp ok h
    have z := commute v ht hf hp (safe_l eq.symmReg)
    exact ⟨_, _, by simpa only [hc, Nat.zero_add] using Block.op f v.wk hf (Direct.rename ht Ren.swap),
      eq.transReg z⟩
  | @let_ Γ d n B r v _ ih =>
    let Q := P.wk.and (Assn.eqTop v)
    have hq : Exact Q := fun δ _ hw _ hw' => hp δ.1 hw.1 hw'.1
    have hs : Safe Q r := by
      rintro ⟨γ, b⟩ w ⟨hw, e⟩
      change b = (model N).val v γ at e
      subst b
      exact ok γ w hw
    obtain ⟨e, t, ht, he⟩ := ih hq hs hn
    obtain ⟨u, _, rfl⟩ := ht.real
    have eq : Eql P (.let_ v r) (.let_ v (.op .alloc zero (realize (model N) u))) :=
      .congLet (fun _ => rfl) he
    have ty := typed (.let_ v (.op .alloc zero alloc_ok ht)) (safe_l eq.symmReg)
    refine ⟨_, _, .let_ v.wk (Direct.rename ht Ren.swap), ?_⟩
    rw [realize_ren]
    exact eq.transReg (Direct.rewrite (let_move v u) ty).2
  | @letpair Γ d n B C r v _ ih =>
    let Q := P.wk.wk.and (Assn.pairTop v)
    have hq : Exact Q := fun δ _ hw _ hw' => hp δ.1.1 hw.1 hw'.1
    have hs : Safe Q r := by
      rintro ⟨⟨γ, b⟩, c⟩ w ⟨hw, e⟩
      change (model N).val v γ = (b, c) at e
      simpa only [RTm.den, e] using ok γ w hw
    obtain ⟨e, t, ht, he⟩ := ih hq hs hn
    obtain ⟨u, _, rfl⟩ := ht.real
    have eq : Eql P (.letpair v r) (.letpair v (.op .alloc zero (realize (model N) u))) :=
      .congLetpair (fun _ => rfl) he
    have ty := typed (.letpair v (.op .alloc zero alloc_ok ht)) (safe_l eq.symmReg)
    refine ⟨_, _, .letpair v.wk (Direct.rename ht turn), ?_⟩
    rw [realize_ren]
    exact eq.transReg (Direct.rewrite (pair_move v u) ty).2
  | @case Γ d n B C r s v _ _ ih jh =>
    let H := P.wk.and (Assn.inlTop v)
    let K := P.wk.and (Assn.inrTop v)
    have hl : Safe H r := by
      rintro ⟨γ, b⟩ w ⟨hw, e⟩
      change (model N).val v γ = Sum.inl b at e
      simpa only [RTm.den, e] using ok γ w hw
    have hr : Safe K s := by
      rintro ⟨γ, b⟩ w ⟨hw, e⟩
      change (model N).val v γ = Sum.inr b at e
      simpa only [RTm.den, e] using ok γ w hw
    obtain ⟨i, t, ht, he⟩ := ih (P := H) (fun δ _ hw _ hw' => hp δ.1 hw.1 hw'.1) hl hn
    obtain ⟨j, z, hz, hf⟩ := jh (P := K) (fun δ _ hw _ hw' => hp δ.1 hw.1 hw'.1) hr hn
    obtain ⟨u, _, rfl⟩ := ht.real
    obtain ⟨w, _, rfl⟩ := hz.real
    have ht' := Direct.grow ht (le_max_left i j) le_rfl
    have hz' := Direct.grow hz (le_max_right i j) le_rfl
    have eq : Eql P (.case v r s)
        (.case v (.op .alloc zero (realize (model N) u)) (.op .alloc zero (realize (model N) w))) :=
      .congCase (fun _ => rfl) he hf
    have ty := typed (.case v (.op .alloc zero alloc_ok ht') (.op .alloc zero alloc_ok hz')) (safe_l eq.symmReg)
    refine ⟨_, _, .case v.wk (Direct.rename ht' Ren.swap) (Direct.rename hz' Ren.swap), ?_⟩
    rw [realize_ren, realize_ren]
    exact eq.transReg (Direct.rewrite (case_move v u w) ty).2

end SSA.TypedCompleteness.Reserve.Proofs
