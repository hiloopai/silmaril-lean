module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Strict

/-! Explicit joins, arm transfers and loop entries of the shared ANF compiler. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Process

variable {M : Schema} (I : Runtime M) {Γ Δ L : Ctx M.sig} {Z : Type}
  {A B : M.sig.Ty} {ε : Eff}

theorem join (r : ARgn M.sig (A :: Γ) L) (b : ARgn M.sig Γ [A])
    (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I true (Sharing.join r b).rgn γ k =
      region I true b.rgn γ (fun t => match t with
        | .mk .z x => tick (region I true r.rgn (γ, x) k)) := by
  rw [Sharing.join, ARgn.rgn, ARgn.rgn_lren, region_wh, region_lren, cat_left]
  apply congrArg (region I true b.rgn γ)
  funext t
  cases t with
  | mk i v =>
    cases i with
    | s j => exact nomatch j
    | z => erw [group_eq, ARgn.rgn_lren, region_lren, cat_right]; rfl

theorem iter_causal (b : Tm M.sig .imp (A :: Γ) (.sum B A))
    (γ : I.ctx Γ) (k : I.val B → Process I Z) :
    Causal (fun go x => term I b (γ, x) fun y => tick (Sum.elim k go y)) := by
  intro n f g h x
  apply term_near
  rintro (a | a)
  · exact fun _ _ => rfl
  · exact (h a).tick.weaken

private theorem singleton_loop (W : Blocks M.sig Δ L [A]) (δ : I.ctx Δ) (k : Target I L → Process I Z)
    {f : (I.val A → Process I Z) → I.val A → Process I Z} (x : I.val A) (hf : Causal f)
    (eq : ∀ go y, region I true (W .z) (δ, y) (cat go k) = f (fun v => go (.mk .z v)) y) :
    group I true W δ k (.mk .z x) = loop f x := by
  refine congrFun (loop_unique hf (fun v => group I true W δ k (.mk .z v)) ?_) x
  intro y
  rw [group_eq]
  exact congrArg tick (eq _ y)

theorem binding (a : Tm M.sig ε Γ A) (ρ : Ren Γ Δ) (r : ARgn M.sig (A :: Δ) L)
    (δ : I.ctx Δ) (k : Target I L → Process I Z) :
    region I true (Sharing.bind a ρ r).rgn δ k =
      term I a (I.model.ren ρ δ) (fun x => region I true r.rgn (δ, x) k) := by
  induction a generalizing Δ L with
  | var x =>
    rw [Sharing.bind, ARgn.rgn, region, Val.tm, term, term, ← I.model.ren_var]
    rfl
  | unit => rfl
  | pop _ _ i | inl _ i | inr _ i =>
    simp only [Sharing.bind, i, ARgn.rgn, region, Val.tm, term, Interp.var_z,
      ARgn.rgn_ren, region_ren, I.model.ren_lift, I.model.ren_wk]
    rfl
  | eop _ _ i =>
    simp only [Sharing.bind, i, ARgn.rgn, region, Val.tm, Tm.up, term, Interp.var_z,
      ARgn.rgn_ren, region_ren, I.model.ren_lift, I.model.ren_wk]
    rfl
  | let_ _ _ i j =>
    simp only [Sharing.bind, i, j, term, ARgn.rgn_ren, region_ren, I.model.ren_lift, I.model.ren_wk]
    rfl
  | pair _ _ i j | letpair _ _ i j =>
    simp only [Sharing.bind, i, j, ARgn.rgn, region, Val.tm, term, ARgn.rgn_ren, region_ren,
      I.model.ren_lift, I.model.ren_comp, I.model.ren_wk, Interp.var_z, Interp.var_s]
    rfl
  | abort _ i =>
    rw [Sharing.bind, i, term]
    apply congrArg
    funext x
    exact x.elim
  | case _ _ _ i j t =>
    simp only [Sharing.bind, join, i, j, t, Sharing.jump, ARgn.rgn, region, Val.tm, term,
      I.model.ren_lift, I.model.ren_comp, I.model.ren_wk, Interp.var_z, ↓reduceIte]
    rfl
  | iter a b i j =>
    rw [Sharing.bind, i, term]
    apply congrArg
    funext x
    rw [ARgn.rgn, region_wh, ARgn.rgn, region, Val.tm, term, Interp.var_z]
    simp only [cat, Var.appCases]
    apply singleton_loop I _ _ _ x (iter_causal I b _ _)
    intro go y
    simp only [j, ARgn.rgn, region, Val.tm, term, Interp.var_z, ↓reduceIte,
      ARgn.rgn_lren, region_lren, cat_right, ARgn.rgn_ren, region_ren,
      I.model.ren_lift, I.model.ren_comp, I.model.ren_wk]
    rfl

theorem normalized (r : Rgn M.sig Γ L) (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I true (Sharing.normalize r).rgn γ k = region I true r γ k := by
  induction r with
  | br =>
    simp only [Sharing.normalize, Sharing.bindId, binding, ARgn.rgn, region,
      Val.tm, term, I.model.ren_id, Interp.var_z]
    rfl
  | let_ _ _ i =>
    simp only [Sharing.normalize, Sharing.bindId, binding, region, i, I.model.ren_id]
    rfl
  | letpair _ _ i =>
    simp only [Sharing.normalize, Sharing.bindId, binding, ARgn.rgn, region, Val.tm, term,
      Interp.var_z, ARgn.rgn_ren, region_ren, i, I.model.ren_lift, I.model.ren_wk, I.model.ren_id]
    rfl
  | case _ _ _ i j =>
    simp only [Sharing.normalize, Sharing.bindId, binding, ARgn.rgn, region, Val.tm, term,
      Interp.var_z, ARgn.rgn_ren, region_ren, i, j, I.model.ren_lift, I.model.ren_wk, I.model.ren_id]
    rfl
  | wh _ _ _ i j => simp only [Sharing.normalize, ARgn.rgn, region, i, j]

end SSA.Closure.Paths.Proofs
