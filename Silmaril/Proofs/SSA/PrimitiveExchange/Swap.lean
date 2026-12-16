module

public import Silmaril.SSA.PrimitiveExchange.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Model
import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg
open scoped Pointwise

private def moves : (k : Op) → model.ty (sig.etrg k) → State → State → Prop
  | .cmd c, x, w, u => edge c x w.balance u.balance
  | _, _, w, u => u = w

private theorem moves_swap {k l : Op} {x : model.ty (sig.etrg k)} {y : model.ty (sig.etrg l)}
    {w u v : State} (h : moves k x w u) (j : moves l y u v) :
    ∃ t, moves l y w t ∧ moves k x t v := by
  cases k with
  | cmd a =>
    cases l with
    | cmd b =>
      obtain ⟨t, h, j⟩ := edge_swap h j
      exact ⟨⟨t⟩, h, j⟩
    | ch | read | write | free | alloc => change v = u at j; subst v; exact ⟨w, rfl, h⟩
  | ch | read | write | free | alloc => change u = w at h; subst u; exact ⟨v, j, rfl⟩

theorem command_rep {c : Cmd} {B : Finset ℕ} {x : Bit} {w v : State}
    (ho : Res.mk B (x, v) ∈ outcomes c w) : edge c x w.balance v.balance := by
  obtain ⟨y, n, hy, he⟩ := ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty he).1
  exact hy

private theorem decode {k : Op} {x : model.ty (sig.etrg k)} {w v : State}
    {B : Finset ℕ} (ho : Res.mk B (x, v) ∈ steps k w) (hs : B ⊆ supp (x,v)) :
    moves k x w v ∧ B = supp (𝔸 := ℕ) x := by
  by_cases hk : k = .alloc
  · subst k
    obtain ⟨he, hb, _⟩ := newSet_mk ho hs (by simp [supp_state])
    exact ⟨he, hb.trans (supp_name x).symm⟩
  obtain ⟨y, u, he, hy, _⟩ := ordinary hk ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty he).1
  rw [supp_prod, supp_state, Finset.union_empty, hy] at hs
  refine ⟨?_, (Finset.subset_empty.mp hs).trans hy.symm⟩
  cases k with
  | cmd => exact command_rep ho
  | alloc => contradiction
  | ch => rcases ho with h | h <;> exact congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty h).1
  | read | free | write => exact congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty ho).1

private theorem encode {k : Op} {x : model.ty (sig.etrg k)} {w v : State}
    (hm : moves k x w v) : Res.mk (supp (𝔸 := ℕ) x) (x,v) ∈ steps k w := by
  cases k with
  | cmd c =>
    change Bit at x
    rw [supp_bit]
    exact ⟨x, v.balance, hm, rfl⟩
  | alloc =>
    change ℕ at x
    rw [supp_name]
    exact ⟨x, by simp [supp_state], by rw [show v = w from hm]⟩
  | ch =>
    change Bit at x
    rw [supp_bit, show v = w from hm]
    cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  | read | free | write =>
    change PUnit at x
    rw [supp_unit, show v = w from hm]
    exact Set.mem_singleton _

variable {X : Type} [Nominal ℕ X] {k l : Op}
    (a : model.ty (sig.esrc k)) (b : model.ty (sig.esrc l))

private theorem exits_swap {f : model.ty (sig.etrg k) → model.ty (sig.etrg l) → X}
    (hf : ∀ (π : FinPerm ℕ) x y, π • f x y = f (π • x) (π • y)) (w : State) (o : Res ℕ (X × State)) :
    model.M.ExitsTo (Machine.two (inst k a) (inst l b) f) w o →
    model.M.ExitsTo (Machine.two (inst l b) (inst k a) (fun y x => f x y)) w o := by
  apply Machine.exitsTo_two_comm (M := model.M) (a := inst k a) (b := inst l b) (f := f)
    (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent w1) hf (supp (inst k a))
  intro B x u C y v O O' e hx hs _ e' hy ht dis
  change some (steps k w) = some O at e
  change some (steps l u) = some O' at e'
  cases Option.some.inj e
  cases Option.some.inj e'
  obtain ⟨p, hp⟩ := decode hx hs
  obtain ⟨q, hq⟩ := decode hy ht
  obtain ⟨t, q', p'⟩ := moves_swap p q
  have hc : Disjoint C (supp (inst k a) ∪ B) := by
    simp only [Finset.disjoint_union_right] at dis ⊢
    exact dis.1.1.1.1
  obtain ⟨hd₁, hd₂⟩ := Finset.disjoint_union_right.mp hc
  exact ⟨t, steps l w, steps k t, rfl, hq.symm ▸ encode q', rfl, hp.symm ▸ encode p',
    hd₁, hq ▸ hd₂.symm⟩

private theorem safe_two (f : model.ty (sig.etrg k) → model.ty (sig.etrg l) → X) (w : State) :
    ¬ model.M.Faults (Machine.two (inst k a) (inst l b) f) w := by
  have hE : model.M.Equivariant := Machine.withGhost_equivariant equivariant
  have first (i : Op) (arg : model.ty (sig.esrc i)) (v : State) :
      ¬ model.M.Faults (Tree.op (inst i arg)) v :=
    (Machine.outIs_op (O := steps i v) rfl).1
  intro h
  rcases Machine.Halts.of_bind hE hE.fault (Tree.supports_op (supp_supports _)) h ∅ with
    h | ⟨_, _, v, _, _, h⟩
  · exact first k a w h
  rcases Machine.Halts.of_bind hE hE.fault (Tree.supports_op (supp_supports _)) h ∅ with
    h | ⟨_, _, _, _, _, h⟩
  · exact first l b v h
  exact (Machine.outIs_ret _ _).1 h

theorem i3 {D : Finset ℕ} (d : model.ty (sig.etrg k) × model.ty (sig.etrg l) → model.T X)
    (hd : FunSupports (↑D : Set ℕ) d) (w : State) :
    model.M.out (Tree.bind (model.act k a) fun x => Tree.bind (model.act l b) fun y => d (x, y)) w =
    model.M.out (Tree.bind (model.act l b) fun y => Tree.bind (model.act k a) fun x => d (x, y)) w := by
  let A := inst k a
  let B := inst l b
  let f : model.sig.R A → model.sig.R B → _ := Prod.mk
  let g := fun y x => f x y
  have hf : ∀ (π : FinPerm ℕ) x y, π • f x y = f (π • x) (π • y) := fun _ _ _ => rfl
  have hg : ∀ (π : FinPerm ℕ) y x, π • g y x = g (π • y) (π • x) := fun _ _ _ => rfl
  have hE : model.M.Equivariant := Machine.withGhost_equivariant equivariant
  have eq : model.M.out (Machine.two A B f) w = model.M.out (Machine.two B A g) w :=
    Machine.out_eq_of_exits (safe_two a b f w) (safe_two b a g w)
      (Machine.not_diverges_two hE w) (Machine.not_diverges_two hE w)
      (fun o => ⟨exits_swap a b hf w o, exits_swap b a hg w o⟩)
  have hh := Machine.out_bind_congr hE (Machine.withGhost_noInvent noInvent w1)
    (Machine.supports_two hf) (Machine.supports_two hg) hd eq
  rw [Machine.two_bind (a := A) (b := B) (f := f) d, Machine.two_bind (a := B) (b := A) (f := g) d] at hh
  exact hh

theorem commute {Γ : Ctx sig} {z : sig.LTy} {L : LTyR model Γ z} {P : Assn model Γ}
    (v : Tm sig .pure Γ (sig.esrc k)) (u : Tm sig .pure Γ (sig.esrc l))
    (r : RTm model (sig.etrg l :: sig.etrg k :: Γ) z .reg)
    (ht : TypReg L (.op k v (.op l (u.ren Ren.wk) r)) P) :
    EqReg L (.op k v (.op l (u.ren Ren.wk) r))
      (.op l u (.op k (v.ren Ren.wk) (r.ren Ren.swap))) P := by
  have ha : AgreeReg (.op k v (.op l (u.ren Ren.wk) r))
      (.op l u (.op k (v.ren Ren.wk) (r.ren Ren.swap))) P := by
    intro γ _ _ _ w _
    simp only [RTm.den, Model.val_ren, model.renEnv_wk (A := sig.etrg k) γ,
      model.renEnv_wk (A := sig.etrg l) γ, r.den_swap γ]
    exact i3 (model.val v γ) (model.val u γ) _
      (funSupports_cont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl)) w
  exact ⟨validReg_none_iff.mpr ht, validReg_none_iff.mpr (fun γ => (ht γ).of_agree (ha γ)), ha⟩

end SSA.PrimitiveExchange.Proofs
