module

public import Silmaril.Proofs.SSA.FiniteExchange.Balance
import Silmaril.Proofs.SSA.FiniteExchange.Bounds

/-! Two total typings with the same independent real grade can conceal a ghost. -/

@[expose] public section
namespace SSA.FiniteExchange.Balance.Proofs
open Nom Ref SepAlg PrimitiveExchange Machine
noncomputable section

theorem tick_finite (w : State) : (outcomes .tick w).Finite := by
  let r := fun x n => Res.mk (𝔸 := ℕ) ∅ ((x : Bit), State.mk n)
  refine (Set.toFinite {r stop w.balance, r again w.balance, r again (w.balance - 1)}).subset ?_
  rintro _ ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, n, h, rfl⟩
  · exact .inl (congrArg (r stop) h)
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact .inr (.inl (congrArg (r again) h))
    · exact .inr (.inr (congrArg (r again) h))

private theorem one_step {X : Type} [Nominal ℕ X] (a : model.sig.Act) (f : model.sig.R a → X)
    (w : State) (h : ∀ O, model.M.step a w = some O → O.Finite) :
    FiniteAt model.M (Tree.node a (fun x => Tree.ret (f x))) w := by
  intro b g v O j k
  generalize l : Tree.node a (fun x => Tree.ret (f x)) = c at j
  cases j with
  | refl => obtain rfl := Tree.node_act_inj l; exact h O k
  | step s r =>
    rw [← l] at s
    obtain ⟨x, _, rfl⟩ := invert s (Finset.disjoint_empty_right _)
    exact finite_ret (f x) _ _ _ _ r k

theorem finite (γ : model.env []) :
    FiniteOn model.M (debit.den γ) Set.univ ∧ FiniteOn model.M (once.den γ) Set.univ := by
  cases γ
  constructor
  · intro _ _ _ w _
    rw [debit_den]
    apply one_step take id w
    intro O j
    rw [take_step] at j
    exact Option.some.inj j ▸ Set.finite_singleton _
  · intro _ _ _ w _
    rw [once_den, ← Tree.node_eq_bind]
    apply one_step tick (fun _ => arg) w
    intro O j
    change some (outcomes .tick w) = some O at j
    exact Option.some.inj j ▸ tick_finite w

private theorem tick_one : model.M.step tick ⟨1⟩ = some {Res.mk ∅ (stop, State.mk 1)} := by
  change some (outcomes .tick ⟨1⟩) = _
  congr 1
  ext o
  constructor
  · rintro ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, n, h, rfl⟩
    · change n = 1 at h; subst n; rfl
    · dsimp [edge] at h; omega
  · rintro rfl; exact ⟨stop, 1, rfl, rfl⟩

private theorem one_only :
    model.M.out ((forward debit once).den arg) ⟨2⟩ = model.M.out (Tree.ret arg) ⟨1⟩ := by
  rw [forward_den, debit_den]
  have h := out_op_bind_uniq equiv invent (d := fun _ => once.den arg)
    (fun π i _ => once.supports_den arg π i) (take_step ⟨2⟩)
  refine h.trans ?_
  rw [once_den]
  exact out_op_bind_uniq equiv invent (sd := ∅) (fun π _ _ => Tree.smul_ret π arg) tick_one

private theorem zero_possible :
    model.M.ExitsTo ((reverse debit once).den arg) ⟨2⟩ (Res.mk ∅ (arg, State.mk 0)) := by
  have h : model.M.ExitsTo (Tree.op tick) ⟨2⟩ (Res.mk ∅ (again, State.mk 1)) :=
    model.M.exitsTo_op_iff.mpr ⟨outcomes .tick _, rfl, again, 1, .inr ⟨by decide, rfl⟩, rfl⟩
  have j : model.M.ExitsTo (debit.den arg) ⟨1⟩ (Res.mk ∅ (arg, State.mk 0)) := by
    rw [debit_den]
    exact model.M.exitsTo_op_iff.mpr ⟨_, take_step _, rfl⟩
  rw [rev, forward_den, once_den, Tree.bind_assoc, Tree.ret_bind]
  simpa only [Res.nu_empty] using h.bind equiv invent (d := fun _ => debit.den arg)
    (fun π i _ => debit.supports_den arg π i) (Finset.disjoint_empty_left _) j

theorem not_exchange : ¬ EqReg exits (forward debit once) (reverse debit once) inputs := by
  intro h
  have q := h.2.2 arg _ (inputs_sat ⟨2⟩) _ _ (join_emp _)
  have r := out_eq_iff'.mp (one_only.symm.trans q)
  have j := ((r.2 model.M.not_faults_ret).1 _).mpr zero_possible
  have k := ((outIs_ret arg (State.mk 1)).2.2 _).mp j
  have l := (Res.eq_of_mk_eq_mk_empty k).1
  cases l

end
end SSA.FiniteExchange.Balance.Proofs
