module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Strict
public import Silmaril.SSA.SSAClosurePaths.Graph.Defs

/-! Unfold the interpreter of actual blocks on the derivation's scope stack. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Process Graph

variable {M : Schema} (I : Runtime M) {Z : Type} {Γ L K E J Δ : Ctx M.sig}

theorem term_up_val {A : M.sig.Ty} (v : Val M.sig Γ A) (γ : I.ctx Γ) (k : I.val A → Process I Z) :
    term I (v.tm.up (ε := .imp)) γ k = k (I.model.interpP v.tm γ) := by
  induction v with
  | unit => rw [Val.tm, Tm.up, term, Interp.interpP]; rfl
  | var _ => rw [Val.tm, Tm.up, term, Interp.interpP]
  | inl _ i | inr _ i => rw [Val.tm, Tm.up, term, i, Interp.interpP]; rfl
  | pair _ _ i j => rw [Val.tm, Tm.up, term, i, j, Interp.interpP]; rfl

theorem tmr_run (t : Tmr M.sig Γ J) (γ : I.ctx Γ) (k : Target I J → Process I Z) :
    region I false t.rgn γ k = k (target I t γ) := by
  induction t with
  | br => rw [Tmr.rgn, region, term_val, target]
  | abort a => exact (I.model.interpP a.tm γ).elim
  | case a _ _ i j =>
    rw [Tmr.rgn, region, term_val, target]
    cases I.model.interpP a.tm γ
    · exact i _ k
    · exact j _ k

theorem blk_run (b : Blk M.sig Γ E J) (r : Rgn M.sig (ext Γ E) L)
    (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I false (b.lets.plug r) γ k = (locals I b γ).run (fun δ => region I false r δ k) := by
  induction b with
  | end_ => rfl
  | let_ _ _ i | letpair _ _ i =>
    erw [Blk.lets, Lets.plug, region, term_val, locals]
    exact i _ _
  | pop _ _ _ i =>
    erw [Blk.lets, Lets.plug, region, term, term_val, locals]
    exact i _ _
  | eop _ _ _ i =>
    erw [Blk.lets, Lets.plug, region, term, term_up_val, locals, Plan.run]
    exact congrArg (ask _) (funext (fun y => i r (γ, y.val)))

theorem locals_labels (b : Blk M.sig Γ E J) (ρ : Ren Γ Δ) (κ : Ren J K) (δ : I.ctx Δ) :
    locals I (b.ren κ ρ) δ = locals I (b.ren (Ren.id J) ρ) δ := by
  induction b generalizing Δ K with
  | end_ => rfl
  | let_ _ _ i | letpair _ _ i | pop _ _ _ i => exact i _ _ _
  | eop _ _ _ i => exact congrArg (Plan.ask _) (funext (fun _ => i _ _ _))

theorem target_ren (t : Tmr M.sig Γ J) (ρ : Ren Γ Δ) (κ : Ren J K) (δ : I.ctx Δ) :
    target I (t.ren κ ρ) δ = (target I t (I.model.ren ρ δ)).map κ := by
  induction t generalizing Δ K with
  | br => rw [Tmr.ren, target, target, Val.tm_ren, I.model.interpP_ren]; rfl
  | abort a => exact (I.model.interpP a.tm (I.model.ren ρ δ)).elim
  | case a _ _ i j =>
    rw [Tmr.ren, target, target, Val.tm_ren, I.model.interpP_ren]
    simp only [i, j, I.model.ren_lift]
    change Sum.elim _ _ (I.model.interpP a.tm (I.model.ren ρ δ)) = _
    cases I.model.interpP a.tm (I.model.ren ρ δ) <;> rfl

theorem target_labels (b : Blk M.sig Γ E J) (ρ : Ren Γ Δ) (κ : Ren J K) (δ : I.ctx (ext Δ E)) :
    target I (b.ren κ ρ).tmr δ = (target I (b.ren (Ren.id J) ρ).tmr δ).map κ := by
  rw [Blk.tmr_ren, Blk.tmr_ren, target_ren, target_ren]
  cases target I b.tmr (I.model.ren (extLift E ρ) δ)
  rfl

variable {Q : Iface M.sig Γ L} {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}
  (G : Prog Q)

private noncomputable def resumeAt {ν} (s : Bank I Q keep D K ν) :=
  Sum.elim Process.ret (loop (machine I G).openRun) ∘ s.lookup

private theorem run_enter {μ ν n} (d : Q.Der keep D Δ μ K ν n) (δ : I.ctx (ent (n.map Subtype.val) ++ Δ))
    (s : Bank I Q keep D K ν) :
    (machine I G).run (.enter d δ s) = region I false (d.reg G) δ (resumeAt I G s) := by
  induction d with
  | dom n C ch hk hp hi hs ρ hρ κ hκ sub ih =>
    rw [Machine.run, Machine.openRun, machine, Plan.run_bind, Iface.Der.reg, blk_run, locals_labels I _ _ κ]
    apply congrArg
    funext γ
    let s' := s.save C ch hk sub γ
    let W := fun ⦃A⦄ (x : Var C A) => (sub x).reg G
    let f : Target I C → Process I (Target I L) := fun
      | .mk i v => loop (machine I G).openRun (.enter (sub i) (γ, v) s')
    have split : resumeAt I G s' = cat f (resumeAt I G s) := by
      apply funext
      apply target_cases
      · intro A i v; simp only [resumeAt, Function.comp_apply, s', Bank.lookup, cat_l]; rfl
      · intro A i v; simp only [resumeAt, Function.comp_apply, s', Bank.lookup, cat_r]
    have eq : f = group I false W γ (resumeAt I G s) := by
      apply group_unique
      intro A i v
      change loop (machine I G).openRun (.enter (sub i) (γ, v) s') = _
      erw [Machine.loop_eq, ih, split]
      rfl
    erw [region_wh, tmr_run, target_labels I _ _ κ, ← eq, ← split]
    rfl

theorem start_run (d : Q.Der keep D Γ Q.inpName L Q.exitName none) (γ : I.ctx Γ) :
    (machine I G).run (start I d γ) = region I false (d.reg G) γ Process.ret :=
  run_enter I G d γ .exits

end SSA.Closure.Paths.Proofs
