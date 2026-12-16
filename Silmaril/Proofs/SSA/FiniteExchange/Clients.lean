module

public import Silmaril.Proofs.SSA.FiniteExchange.Projection
import Silmaril.Proofs.SSA.FiniteExchange.Bounds

/-! Discharge the residual obligations in the nonlocal balance model.
The loop unfolding uses the same dagger calculation as PrimitiveExchange.Loop. -/

@[expose] public section
namespace SSA.FiniteExchange.Balance.Proofs
open Nom Ref SepAlg PrimitiveExchange
noncomputable section

private abbrev act (c : Cmd) : model.sig.Act := ⟨.inl (.cmd c), arg⟩

private theorem unfold_loop :
    loop.den arg = Tree.node tick (Sum.elim Tree.ret fun _ => loop.den arg) := by
  refine Eq.trans ?_ (Tree.node_eq_bind tick _).symm
  have body (a : PUnit) : round.den arg a = Tree.op tick := by
    change Tree.bind (model.act (Op.cmd .tick) arg) _ = _
    conv_rhs => rw [← Tree.bind_ret (Tree.op tick)]
    congr 1
    funext x
    rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp only [RTm.den, Model.val, Model.var] <;> rfl
  have dl : loop.den arg = Tree.dagger (round.den arg) arg := by
    change Tree.bind (Tree.dagger (round.den arg) arg) Tree.ret = _
    rw [Tree.bind_ret]
  rw [dl]
  conv_lhs => rw [Tree.dagger_fix, body]
  congr 2

private inductive Residual : Cmd → model.T PUnit → Prop
  | stop (c) : Residual c (Tree.ret arg)
  | once : Residual .tick (once.den arg)
  | loop : Residual .tick (loop.den arg)
  | seal : Residual .seal (commit.den arg)

private theorem residual_head {c : Cmd} {t : model.T PUnit} (h : Residual c t) :
    t = Tree.ret arg ∨ ∃ k, t = Tree.node (act c) k ∧ ∀ x, Residual c (k x) := by
  cases h with
  | stop => exact .inl rfl
  | once => exact .inr ⟨_, once_den.trans (Tree.node_eq_bind ..).symm, fun _ => .stop _⟩
  | «seal» => exact .inr ⟨fun _ => Tree.ret arg, (Tree.node_eq_bind ..).symm, fun _ => .stop _⟩
  | loop =>
    refine .inr ⟨_, unfold_loop, ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact .stop _
    · exact .loop

private theorem kind {c : Cmd} {a : model.sig.Act} {f : model.sig.R a → model.T PUnit}
    (h : Residual c (Tree.node a f)) : a = act c := by
  rcases residual_head h with i | ⟨_, i, _⟩
  · exact (Tree.ret_ne_node _ _ _ i.symm).elim
  · exact Tree.node_act_inj i

private theorem next {c : Cmd} {t u : model.T PUnit} {w v B} (h : Residual c t)
    (j : model.M.Step t w B u v) : Residual c u := by
  rcases residual_head h with rfl | ⟨k, rfl, m⟩
  · obtain ⟨_, _, _, _, i, _⟩ := j
    exact (Tree.ret_ne_node _ _ _ i).elim
  obtain ⟨x, _, rfl⟩ := invert j (Finset.disjoint_empty_right _)
  exact m x

private theorem cover (c : Cmd) :
    Cover model.M (fun a _ => a = act c) (fun t _ => Residual c t) := by
  refine ⟨fun _ _ _ h => kind h, ?_, ?_⟩
  · intro a _ _ _ w h _
    rw [kind h]
    exact ⟨_, rfl, nonempty (.cmd c) w⟩
  · intro t _ g _ h _
    have s : Supports (↑(supp (𝔸 := ℕ) arg) : Set ℕ) t := by
      cases h with
      | stop => exact fun π _ => Tree.smul_ret π arg
      | once => exact once.supports_den arg
      | loop => exact loop.supports_den arg
      | «seal» => exact commit.supports_den arg
    refine ⟨_, s, fun _ _ v j _ => ⟨⟨v.balance - g.balance⟩, ?_, next h j⟩⟩
    change v.balance - g.balance + g.balance = v.balance
    omega

private theorem sep {p q : Prefix} {c d : Cmd} (l : Residual c (p.den arg)) (r : Residual d (q.den arg))
    (γ : model.env []) : Separated model.M (p.den γ) (q.den γ) Set.univ Set.univ := by
  cases γ
  refine ⟨_, _, _, _, cover c, cover d, fun _ _ => l, fun _ _ => r, ?_⟩
  rintro _ _ _ _ _ _ w rfl rfl _ _
  exact i3 (k := .cmd c) (l := .cmd d) arg arg (D := ∅) Tree.ret (fun π _ x => Tree.smul_ret π x) w

theorem loop_finiteOn (γ : model.env []) : FiniteOn model.M (loop.den γ) Set.univ := by
  cases γ
  intro _ _ _ w _ a f v O j m
  have all {t u : model.T PUnit} {w v} (j : model.M.Reaches t w u v) :
      Residual .tick t → Residual .tick u := by
    induction j with
    | refl => exact id
    | step h _ ih => exact fun p => ih (next p h)
  obtain rfl := kind (all j .loop)
  change some (outcomes .tick v) = some O at m
  exact Option.some.inj m ▸ tick_finite v

theorem loop_once : EqReg exits (forward loop once) (reverse loop once) inputs :=
  m8 equivariant noInvent w1 w2 specs_valid rules_valid loop_typed once_typed done_typed
    (sep .loop .once) (.inr fun γ => ⟨loop_finiteOn γ, (finite γ).2⟩)

theorem once_seal : EqReg exits (forward once commit) (reverse once commit) inputs :=
  m8 equivariant noInvent w1 w2 specs_valid rules_valid once_typed seal_typed done_typed
    (sep .once .seal) (.inl ⟨rfl, rfl⟩)

theorem loop_seal (γ : model.env []) : Separated model.M (loop.den γ) (commit.den γ) Set.univ Set.univ :=
  sep .loop .seal γ

theorem seal_unbounded : ¬ FiniteOn model.M (commit.den arg) Set.univ := by
  intro h
  apply PrimitiveExchange.not_exchange
  apply m8 equivariant noInvent w1 w2 specs_valid rules_valid loop_typed seal_typed done_typed loop_seal
  exact .inr fun γ => ⟨loop_finiteOn γ, h⟩

end
end SSA.FiniteExchange.Balance.Proofs
