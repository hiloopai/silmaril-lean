module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts

/-!
# Validity of the full budget loop at every fitting start

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open _root_.SSA.Designated.Ref
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 Body precise)

private theorem supp_flip {X : Type} [Nominal ℕ X] {l r : (thr ℕ).Tr X} {D : Finset ℕ}
    (a : Supports (↑D : Set ℕ) l) (b : Supports (↑D : Set ℕ) r) : Supports (↑D : Set ℕ) (flip l r) := by
  intro π fix
  erw [flip, Tree.smul_node_mk]
  refine congrArg _ (funext ?_)
  rintro (_ | _)
  · exact a π fix
  · exact b π fix

private theorem supp_send {X : Type} [Nominal ℕ X] {c : (thr ℕ).Tr X}
    (a : Supports (↑names : Set ℕ) c) : Supports (↑names : Set ℕ) (releaseN 0 c) ∧
    Supports (↑names : Set ℕ) (setOne (releaseN 0 c)) ∧ Supports (↑names : Set ℕ) (send c) := by
  have r : Supports (↑names : Set ℕ) (releaseN 0 c) := by
    intro π fix
    erw [releaseN, Tree.smul_node_mk, show π • (0 : ℕ) = 0 from fix 0 (by simp [names])]
    exact congrArg _ (funext fun _ => a π fix)
  have u : Supports (↑names : Set ℕ) (setOne (releaseN 0 c)) := by
    intro π fix
    erw [setOne, Tree.smul_node_mk, show π • ((1, Val.num 1) : ℕ × Val ℕ) = (1, .num 1) from
      Prod.ext (fix 1 (by simp [names])) rfl]
    exact congrArg _ (funext fun _ => r π fix)
  refine ⟨r, u, fun π fix => ?_⟩
  erw [send, acquireN, Tree.smul_node_mk, show π • (0 : ℕ) = 0 from fix 0 (by simp [names])]
  exact congrArg _ (funext fun _ => u π fix)

private abbrev next (s : Stage) : (thr ℕ).Tr (Unit ⊕ Stage) := Tree.ret (.inr s)
private def inv (_ : Finset ℕ) : Set (Stage × Owned) := {z | z.2 = share false}
private abbrev valid (c : (thr ℕ).Tr (Unit ⊕ Stage)) (p : Owned) :=
  ValidRuns (model ℕ).Mt (thr ℕ).sem (fun V => sumPost ∅ (inv V)) (fun _ => ∅) names c p

private theorem ret (s : Stage) : valid (next s) (share false) :=
  ValidRuns.ret (fun π _ => by rw [Tree.smul_ret]; rfl) (fun _ _ => rfl)

theorem valid_flip {X : Type} [Nominal ℕ X] {P : Finset ℕ → Set (X × Owned)}
    {V : Finset ℕ} {u v : (thr ℕ).Tr X} {q : Owned} (post : Monotone P)
    (l : ValidRuns (model ℕ).Mt (thr ℕ).sem P (fun _ => ∅) V u q)
    (r : ValidRuns (model ℕ).Mt (thr ℕ).sem P (fun _ => ∅) V v q) :
    ValidRuns (model ℕ).Mt (thr ℕ).sem P (fun _ => ∅) V (flip u v) q := by
  have w := Heap.w1 (𝔸 := ℕ)
  apply ValidRuns.base w (Model.mt_persAct localActD16 w) (Model.mt_equivariant equivariantD16)
    (Model.mt_noInvent noInventD16 w) (thr ℕ).sem_smul (fun _ _ h => post h)
    (fun _ _ _ => subset_rfl) (supp_flip l.sup r.sup)
  intro _ z j
  refine ⟨Option.ne_none_iff_exists'.mpr ⟨_, (model ℕ).flipS.step_eq _⟩, ?_⟩
  rintro _ b _ ⟨o, a, e, sub, dis⟩ _
  have same := ((model ℕ).flipS.of_step_op (Machine.step_op_iff.mpr
    ⟨o, b, a, e, sub, by rw [(model ℕ).flipS.supp_ch]; simp, dis, rfl⟩)).2.1
  rw [same]
  refine ⟨_, j, ?_⟩
  cases b
  · exact l.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact r.mono (Finset.subset_union_left.trans Finset.subset_union_left)

private theorem choose (s t : Stage) : valid (flip (next s) (next t)) (share false) :=
  valid_flip (fun _ _ _ => subset_rfl) (ret s) (ret t)

private theorem post (s : Stage) : valid (send (next s)) (share false) := by
  have w := Heap.w1 (𝔸 := ℕ)
  have pers := Model.mt_persAct (I := model ℕ) localActD16 w
  have eqv := Model.mt_equivariant (I := model ℕ) equivariantD16
  have ni := Model.mt_noInvent (I := model ℕ) noInventD16 w
  obtain ⟨r, u, a⟩ := supp_send (ret s).sup
  have rel : valid (releaseN 0 (next s)) (holding (.num 1)) := by
    apply ValidRuns.release w pers eqv ni (thr ℕ).sem_smul (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl) r (cl := halfCell true predicate) rfl (precise predicate)
      (join_comm (assemble _)) (payload _) (join_emp _)
    intro p j
    have e : p = share false := join_func j (join_comm (join_emp _))
    exact e.symm ▸ ret s
  have store : ∀ v, valid (setOne (releaseN 0 (next s))) (holding v) := by
    intro v
    apply ValidRuns.base w pers eqv ni (thr ℕ).sem_smul (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl) u
    intro _ z j
    obtain ⟨mem, frame⟩ := store_frame j
    obtain ⟨_, defined, _⟩ := write_step mem
    refine ⟨Option.ne_none_iff_exists'.mpr ⟨_, defined⟩, ?_⟩
    rintro B b _ ⟨o, step, out, sub, dis⟩ new
    have apart : Disjoint B (supp (_root_.SSA.Std.writeAD16 (1 : ℕ) (.num 1))) := by
      apply new.mono_right
      rw [_root_.SSA.Std.supp_writeAD16]
      exact Finset.union_subset (by simp [names]) (supp_subset fun _ _ => rfl)
    have e := (_root_.SSA.Std.step_write_iffD16.mp (Machine.step_op_iff.mpr
      ⟨o, b, step, out, sub, apart, dis, rfl⟩)).2.2
    rw [e]
    exact ⟨_, frame, rel.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  apply ValidRuns.acquire w pers eqv ni (thr ℕ).sem_smul (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl) a (cl := halfCell false predicate) rfl (join_comm (join_emp _))
  intro p mem x y h j
  obtain ⟨v, rfl⟩ := Body.mem_sem_ptAny.mp mem
  have ex : x = share true := join_func h (join_comm (join_emp _))
  rw [ex] at j
  rw [join_func j (assemble v)]
  exact (store v).mono Finset.subset_union_left

private theorem round (s : Stage) : valid (body s) (share false) := by
  rcases s with n | n | (_ | n) | _ | _ <;> first | exact choose _ _ | exact post _

theorem validity (s : Stage) : ValidRuns (model ℕ).Mt (thr ℕ).sem
    (fun _ => ∅) (fun _ => ∅) names (run s) (share false) := by
  have w := Heap.w1 (𝔸 := ℕ)
  apply ValidRuns.dagger (J := inv) w (Model.mt_persAct localActD16 w)
    (Model.mt_equivariant equivariantD16) (Model.mt_noInvent noInventD16 w) (thr ℕ).sem_smul
    (fun _ _ _ => subset_rfl) _ _ subset_rfl _ rfl
  · exact fun π fix t => (round t).sup π fix
  · intro D t p sub _ e
    rw [show p = share false from e]
    exact (round t).mono sub
  · exact fun π _ => by rw [Tree.smul_ret]; rfl

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
