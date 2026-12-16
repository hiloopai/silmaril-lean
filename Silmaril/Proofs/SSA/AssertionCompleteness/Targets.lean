module

public import Silmaril.SSA.AssertionCompleteness.Defs
public import Silmaril.SSA.AssertionCompleteness.Targets.Defs
import Silmaril.Proofs.SSA.AssertionCompleteness.Observation
import Silmaril.Proofs.SSA.AssertionCompleteness.Structural

public section

namespace Silmaril.SSA.AssertionCompleteness.Proofs

open _root_.SSA

open Pointers in
theorem pointers_not_typical : ¬ Pointers.language.Typical false := by
  let v : Tm Std.sig .pure [Loc, Loc] Loc := .var .z
  let w : Tm Std.sig .pure [Loc, Loc] Loc := .var (.s .z)
  let test (I : Ref.Model ℕ Std.sig (Heap ℕ)) : Prop :=
    Ref.EqReg (I := I) (.arr Loc .top .none) (.app .stoup v) (.app .stoup w)
      (.eq (Tm.pop (S := Std.sig) .ptr v) (Tm.pop (S := Std.sig) .ptr w))
  have good : test (Std.model ℕ) := by
    apply jumps_iff.mpr
    refine ⟨fun _ _ _ => trivial, fun γ ⟨_, h⟩ => ?_⟩
    change (Std.model ℕ).val (Tm.pop (S := Std.sig) .ptr v) γ =
      (Std.model ℕ).val (Tm.pop (S := Std.sig) .ptr w) γ at h
    rw [Ref.Model.val.eq_2, Ref.Model.val.eq_2] at h
    exact Val.name.inj h
  intro h
  have bad : test collapsed := h () (.app .stoup v) (.app .stoup w) (v, w) good true
  have eq := (jumps_iff.mp bad).2 ((.unit, 0), 1) ⟨SepAlg.emp, by
    change collapsed.val (Tm.pop (S := Std.sig) .ptr v) _ =
      collapsed.val (Tm.pop (S := Std.sig) .ptr w) _
    rw [Ref.Model.val.eq_2, Ref.Model.val.eq_2]⟩
  simp only [v, w, Ref.Model.val, Ref.Model.var] at eq
  exact Nat.one_ne_zero eq

variable {S : Sig} {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Ref.Model N S W} {Γ : Ctx S} {sg : Ref.Specs I} {e : Ref.EffAlg I}

theorem exit_den (γ : I.env Γ) : (realize I Flow.exit.term).den γ = Tree.ret .unit := by
  let c : PUnit → I.T (PUnit ⊕ PUnit) := fun u => Tree.ret (.inl u)
  change Tree.bind (Tree.dagger c .unit) Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_fix]
  simp [c, Tree.ret_bind]

private theorem immediate {l : S.LTy} (L : Ref.LTyR I Γ l) :
    ∃ d : Ref.Der sg e (.eqLab L (.fix .stoup (.fst .stoup)) .stoup L), ControlEq d := by
  have hx : Ref.Der sg e (.lab .part L (.fix .stoup (.fst .stoup)) L) :=
    .fix .stoup (.fst .stoup)
  have hy : Ref.Der sg e (.lab .part L (.fst (.pair .stoup (.fix .stoup (.fst .stoup)))) L) :=
    .fst (.pair .stoup hx)
  have ha : ControlEq (hx.fixBeta hy) := .fixBeta (d1 := hx) (d2 := hy)
  have hb : ControlEq (Ref.Der.andBeta1 hy .stoup) := .andBeta1 (d1 := hy) (d2 := .stoup)
  exact ⟨_, ha.transLab hb⟩

theorem flow_complete (a b : Flow) (P : Ref.Assn I Γ)
    (h : Equivalent (realize I a.term) (realize I b.term) P) :
    ∃ d : Ref.Der sg e (.eqReg (.arr .unit .top .none) (realize I a.term) (realize I b.term) P),
      ControlEq d := by
  let L : Ref.LTyR I Γ (.arr .unit) := .arr .unit .top .one
  let D (a b : Flow) := ∃ d : Ref.Der sg e (.eqReg L (realize I a.term) (realize I b.term) P),
    ControlEq d
  obtain ⟨_, hret⟩ := immediate (sg := sg) (e := e) L
  have ret : D .exit .jump := by
    have eq := hret.congApp (v := .unit) (v' := .unit) (h2 := fun _ => rfl)
    exact ⟨_, eq.conseqEq (P' := P) (h2 := fun _ _ _ => trivial)⟩
  obtain ⟨_, ret⟩ := ret
  have loop : D .repeat .repeat := by
    have ht : Ref.Der sg e (.lab .part L (.fix .stoup (.snd .stoup)) L) :=
      .fix .stoup (.snd .stoup)
    have hr := (ht.app .unit (Fx.one_le (e.fx e.one))).conseq (P' := P) (fun _ _ _ => trivial)
    exact ⟨_, ControlEq.reflReg (d1 := hr)⟩
  have shape (x : Flow) (γ : I.env Γ) :
      (realize I x.term).den γ = Tree.ret .unit ∨ (realize I x.term).den γ = ⊥ := by
    cases x
    · exact .inl rfl
    · exact .inl (exit_den γ)
    · exact .inr (spin_den γ)
  suffices d : D a b by
    obtain ⟨hd, h⟩ := d
    exact ⟨_, h.effEq (d1 := hd) (L' := .arr .unit .top .none) (h2 := rfl)⟩
  by_cases hp : ∃ γ, (P.sat γ).Nonempty
  · obtain ⟨γ, hw⟩ := hp
    have eq := (equivalent_iff P (shape a) (shape b)).mp h γ hw
    have hj : (realize I Flow.jump.term).den γ = Tree.ret .unit := rfl
    have hr : (realize I Flow.repeat.term).den γ = ⊥ := spin_den γ
    cases a <;> cases b
    · exact ⟨_, ret.symmReg.transReg ret⟩
    · exact ⟨_, ret.symmReg⟩
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.symm.trans hj))).elim
    · exact ⟨_, ret⟩
    · exact ⟨_, ret.transReg ret.symmReg⟩
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.symm.trans (exit_den γ)))).elim
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.trans hj))).elim
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.trans (exit_den γ)))).elim
    · exact loop
  · have bot : ControlEq (Ref.Der.botEq (Sg := sg) (𝓔 := e) (L := L)
        (realize I a.term) (realize I b.term)) := .botEq
    exact ⟨_, bot.conseqEq (P' := P) (h2 := fun γ w hw => (hp ⟨γ, w, hw⟩).elim)⟩

theorem unguarded_nonunique (I : Ref.Model N S W) :
    let t : Ref.RTm I [] (.prod (.arr .unit) (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
    (∀ u : Ref.RTm I [] (.arr .unit) (.lab (.arr .unit)),
      (t.ssubst (.pair .stoup u)).den .unit = u.den .unit) ∧
    ¬ Equivalent (stop (I := I) (Γ := [])) spin := by
  constructor
  · intro u
    rfl
  · intro h
    have eq := (equivalent_iff _ (fun _ => .inl rfl) (fun γ => .inr (spin_den γ))).mp h
      .unit ⟨SepAlg.emp, trivial⟩
    exact Tree.bot_ne_ret _ ((spin_den _).symm.trans eq.symm)

end Silmaril.SSA.AssertionCompleteness.Proofs
