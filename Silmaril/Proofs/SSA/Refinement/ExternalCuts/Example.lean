module

public import Silmaril.SSA.Refinement.ExternalCuts.Example.Defs
public import Silmaril.SSA.Refinement.ExternalCuts.Fork.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.Le.Thms

/-!
# The typed run equation at a half share

Independent application of Neel Krishnaswami's ssa-v2 typing and choice laws.
-/

public section

namespace SSA.ExternalCuts.HalfLock.Proofs

open Designated.Ref Designated.SC Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open RunOrder.Ref (CDerOn)
open Nom SepAlg
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem spin_typed {Γ : Ctx sigD16} {ξ : Comp Γ}
    (L K : LTyR (thr 𝔸).parts Γ (.arr .unit)) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => SSA.Ref.CRuleD16.NoEqEffect)
      (.lab .part L (spin (ξ := ξ)) K) := by
  exact .fix (by decide) (.stoup (by decide) .part)
    (.snd (by decide) .part (.stoup (by decide) .part))

/-- The parent takes the handle. The child gets exactly the lock assertion
and the level-one obligation, as required by the fork rule. -/
theorem spawn_typed {c : Code 𝔸} {ε : Fx} (h : Typed c ε) :
    Typed (spawn c) (Fx.both Fx.nbOnly (Fx.both ε Fx.one)) := by
  unfold Typed spawn
  refine CDerOn.conseq (by decide) .part
    (CDerOn.forkObs (𝓔 := eff 𝔸) (φ := Fx.one) (fun _ h => h.1) .part (P := halfF) (Q := halfF)
      (F := Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅) (Φ := Assn.top)
      Assn.isPure_top (fun _ _ _ => trivial) (fun _ _ => thr_precise _)
      (fun _ _ => thr_noHeld _) (εc := ε) (ε := Fx.one) ?_ ?_)
    (entails_of_eq (star_comm _ _))
  · exact .conseq (by decide) .part
      (.sletReg (by decide) .part (spin_typed n1Ty n1Ty) h) (fun _ _ hb => hb.1)
  · exact .conseq (by decide) .part
      (.app (by decide) .part (spin_typed _ (.arr .unit Assn.top Fx.one))
        .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

/-- The omission branch has a derivation with the standard nonblocking predicate. -/
theorem quiet_typed : ∃ ε, Typed (quiet (𝔸 := 𝔸)) ε ∧ ε.has .nb := by
  exact ⟨_, spawn_typed (RunOrder.SC.Std.n1R_der .part), trivial, trivial, trivial⟩

/-- The lock branch is partially typed at precisely the same interface. -/
theorem waiting_typed : ∃ ε, Typed (waiting (𝔸 := 𝔸)) ε := by
  exact ⟨_, spawn_typed (RunOrder.SC.Std.n1L_der .part)⟩

/-- The choice itself is typed without `eq-effect`. -/
theorem mixed_typed : ∃ ε, Typed (mixed (𝔸 := 𝔸)) ε := by
  obtain ⟨_, hw⟩ := waiting_typed (𝔸 := 𝔸)
  obtain ⟨_, hq, _⟩ := quiet_typed (𝔸 := 𝔸)
  have H : RunOrder.Ref.ChoiceRules (specs 𝔸).lift (eff 𝔸) (ax 𝔸)
      (fun _ => SSA.Ref.CRuleD16.NoEqEffect) false := by
    apply RunOrder.SC.Std.choiceRules <;> decide
  exact ⟨_, CDerOn.choice H hw hq⟩

/-- Soundness for the actual safety and effect clauses of this typing. -/
theorem typed_sound {c : Code 𝔸} {ε : Fx} (h : Typed c ε) :
    CValidReg n1Ty c n1Pre ∧ CEffReg (effSem 𝔸) n1Ty c n1Pre ε := by
  exact CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (eff_actValid 𝔸) (by decide) (by decide) h

private theorem spin_den {Γ : Ctx sigD16} {ξ : Comp Γ} (γ : (model 𝔸).env Γ) :
    (spin (𝔸 := 𝔸) (ξ := ξ)).den γ = fun _ => ⊥ := by
  funext e
  change Tree.bind (Tree.dagger (fun x => Tree.ret (Sum.inr x)) e) Tree.ret = _
  rw [Tree.bind_ret]
  by_contra hn
  obtain ⟨x, _, hx, _⟩ := Tree.dagger_ne_bot hn
  exact hx x rfl

theorem quiet_den (γ : (model 𝔸).env context) :
    (quiet (𝔸 := 𝔸)).den γ = Pool.forkN (halfF.at γ) (halfF.at γ) ⊥ (fun _ => ⊥) := by
  unfold quiet spawn
  rw [CTm.den_fork]
  simp only [CTm.den, spin_den, n1R, Tree.ret_bind, Tree.bot_bind]

theorem waiting_den (γ : (model 𝔸).env context) :
    (waiting (𝔸 := 𝔸)).den γ = Pool.forkN (halfF.at γ) (halfF.at γ)
      (Pool.acquireN (lockName γ) (Pool.releaseN (lockName γ) ⊥)) (fun _ => ⊥) := by
  unfold waiting spawn
  rw [CTm.den_fork]
  have e : (n1L (𝔸 := 𝔸)).den γ =
      Pool.acquireN (lockName γ) (Pool.releaseN (lockName γ) (Tree.ret PUnit.unit)) := by
    unfold n1L
    rw [CTm.den_acquire, CTm.den_release]
    change Pool.acquireN (lockName γ) (Pool.releaseN (lockName γ) (n1R.den γ)) = _
    simp only [n1R, CTm.den, Interpretation.val_lg, Interpretation.val]
  simp only [CTm.den, spin_den, e, Pool.acquireN, Pool.releaseN, Tree.bind_node, Tree.ret_bind,
    Tree.bot_bind]

/-- Pointwise refinement with all five observations and the original input quantifiers. -/
theorem waiting_le_quiet : PoolLeAtR (waiting (𝔸 := 𝔸)) quiet n1Pre := by
  obtain ⟨_, hw⟩ := waiting_typed (𝔸 := 𝔸)
  obtain ⟨_, hq, _⟩ := quiet_typed (𝔸 := 𝔸)
  intro γ q hp D hγ hD
  have hs := safeD_univ ((typed_sound hw).1 γ q hp D hγ hD)
  have hs' := safeD_univ ((typed_sound hq).1 γ q hp D hγ hD)
  rw [waiting_den] at hs ⊢
  rw [quiet_den] at hs' ⊢
  have h := leR_fork_acquire_release Heap.w1 (Model.mt_persAct localActD16 Heap.w1)
    (Model.mt_equivariant equivariantD16) (Model.mt_noInvent noInventD16 Heap.w1)
    (thr 𝔸).sem_smul (fun _ _ _ => subset_rfl) hs hs'
  exact ⟨h.shows, h.stuck⟩

/-- Semantic equality in the **revised** standard equation model. -/
theorem mixed_eq_quiet : CEqReg (RunOrder.SC.Std.poolEq 𝔸) n1Ty mixed quiet n1Pre := by
  obtain ⟨_, hw⟩ := waiting_typed (𝔸 := 𝔸)
  obtain ⟨_, hq, _⟩ := quiet_typed (𝔸 := 𝔸)
  exact RunOrder.SC.Std.ceqReg_poolEq_le_iff.2 ⟨(typed_sound hw).1, (typed_sound hq).1, waiting_le_quiet⟩

/-- The comparison side passes the generator requirement at every predicate. -/
theorem quiet_effect (π : Pred) : RegionCuts π (quiet (𝔸 := 𝔸)) n1Pre := by
  intro γ q _ s _ _
  rw [quiet_den]
  exact allCuts_fork_bot_bot _

end

end SSA.ExternalCuts.HalfLock.Proofs
