module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Move
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.State

/-! An independent variant of Neel Krishnaswami’s private-token objection at
aadc952f. The node is a join on a stopped thread. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Vf0941925.SC.Pool.AfterNode

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open OldMake (S M sem Jr Rs own d P C D)

noncomputable section

attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep envAction

namespace Proofs

private theorem noBind {u v : LzSt ℕ S Unit Unit Unit obs.Q} {l : MvLbl ℕ Unit Unit Unit}
    (hb : LzBd u l v) : u.wait ≠ ∅ := by
  induction hb with
  | one hw _ _ _ => exact fun e => Finset.notMem_empty _ (e ▸ hw)
  | more _ _ _ _ ih => exact ih

private theorem besideMarked {E' : SSA.Pool.Env ℕ Unit Unit Unit}
    {q q' : C × P × E'.Q} {B N : Finset ℕ} {l : MvLbl ℕ Unit Unit Unit}
    (hE : ∀ l v, E'.move q.2.2 B N l true v → l = label)
    (hm : BsEnv sem E' q B N l true q') : l = label := by
  cases hm with
  | env hd _ _ _ => exact hE _ _ hd
  | take hd _ _ _ _ => cases hE _ _ hd

private theorem obsMarked {B N : Finset ℕ} {l : MvLbl ℕ Unit Unit Unit} {o o' : obs.Q}
    (he : o.env = handle) (hm : obs.move o B N l true o') : l = label := by
  rcases hm with ⟨_, hm⟩ | ⟨hm, _, _⟩
  · exact (beforeUnmarked (he ▸ hm rfl)).elim
  · exact besideMarked (E' := E) (fun _ _ h => h.2.2.2.1) hm

private theorem lazyMarked {B N : Finset ℕ} {l : MvLbl ℕ Unit Unit Unit} {v : lazyEnv.Q}
    (hm : lazyEnv.move (.inl x) B N l true v) : l = label := by
  cases v with
  | inr y =>
    obtain ⟨_, hb, _⟩ := hm
    exact (noBind hb rfl).elim
  | inl y =>
    rcases hm.1 with ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨l', he, hb, _⟩
    · exact (beforeUnmarked (h rfl)).elim
    · cases h
    · have heq := besideMarked (E' := obs) (fun _ _ h => obsMarked rfl h) hb
      subst l'
      cases he
      rfl

theorem noMarkedMove (v : Finset ℕ × C × lazyEnv.Q) :
    ¬ (sys M sem lazyEnv).move left true v := by
  intro hm
  cases hm with
  | mk _ hE hM _ _ =>
    rw [lazyMarked hE] at hM
    cases hM with
    | node hact _ =>
      cases hact with
      | node _ ht =>
        cases ht with
        | join _ _ _ _ h _ => contradiction

private theorem noTarget (D' : Finset ℕ) :
    ¬ SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own D Rs F id d 1 D true (D', zero, q emp) left := by
  rintro ⟨_, _, _, _, _, _, hm, _⟩
  exact noMarkedMove _ hm

theorem afterNode_false : ¬ FeeAfterNodeOk M sem E id own D Rs F id d Jr := by
  intro h
  apply noTarget (D ∪ ∅ ∪ supp (𝔸 := ℕ) handle.1)
  refine h hyp 1 [] ⟨∅⟩ x D real zero (q handle) (q emp) ∅ ∅ lab handle left true
    related oldFit outer rfl inner rfl rfl realMove ⟨emp, emptyFit⟩ (Finset.disjoint_empty_left _)
    ?_ (Finset.disjoint_empty_right _) (fun _ _ _ _ => trivial) rfl (fun _ => rfl) nonempty
  constructor
  · intro _ hm
    exact (Finset.notMem_empty _ (Finset.mem_sdiff.1 hm).1).elim
  · intro _ hm
    exact ((Finset.mem_sdiff.1 hm).2 (Finset.mem_sdiff.1 hm).1).elim

theorem excluded : ¬ Disjoint (tkn (obs.part x.env)) x.priv := by
  change ¬ Disjoint (tkn (obs.part (lib handle))) {1}
  rw [bare, show tkn handle = {1} from tkn_hdl 1 ()]
  simp

end Proofs

end
end SSA.Vf0941925.SC.Pool.AfterNode
