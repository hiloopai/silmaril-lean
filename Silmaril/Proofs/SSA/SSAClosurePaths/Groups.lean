module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Terms

/-! Solving and renaming a group of lexical labels. -/

public section

namespace SSA.Closure.Paths.Proofs

open Process

variable {M : Schema} {I : Runtime M} {Z X : Type} {Γ Δ L K N : Ctx M.sig}

theorem cat_l (f : Target I N → X) (g : Target I L → X) {A : M.T} (i : Var N A) (v : I.val A) :
    cat f g (.mk i.appL v) = f (.mk i v) := by
  rw [cat, Var.appCases_appL]

theorem cat_r (f : Target I N → X) (g : Target I L → X) {A : M.T} (i : Var L A) (v : I.val A) :
    cat f g (.mk (i.appR N) v) = g (.mk i v) := by
  rw [cat, Var.appCases_appR]

theorem target_cases {P : Target I (N ++ L) → Prop}
    (hl : ∀ ⦃A⦄ (i : Var N A) v, P (.mk i.appL v))
    (hr : ∀ ⦃A⦄ (i : Var L A) v, P (.mk (i.appR N) v)) : ∀ t, P t
  | .mk i v => Var.appCases N (motive := fun j => P (.mk j v))
      (fun j => hl j v) (fun j => hr j v) i

theorem cat_left (f : Target I N → X) (g : Target I L → X) :
    cat f g ∘ Target.map Ren.appL = f := by
  funext t
  cases t
  exact cat_l _ _ _ _

theorem cat_right (f : Target I N → X) (g : Target I L → X) :
    cat f g ∘ Target.map (Ren.appR N) = g := by
  funext t
  cases t
  exact cat_r _ _ _ _

theorem cat_lift (f : Target I N → X) (g : Target I L → X) (κ : Ren K L) :
    cat f g ∘ Target.map (Ren.appLift N κ) = cat f (g ∘ Target.map κ) := by
  apply funext
  apply target_cases
  · intro A i v; simp only [Function.comp_apply, Target.map, Ren.appLift_appL, cat_l]
  · intro A i v; simp only [Function.comp_apply, Target.map, Ren.appLift_appR, cat_r]

theorem cat_near {n : Nat} {f f' : Target I N → Process I Z} {g g' : Target I L → Process I Z}
    (hf : Near n f f') (hg : Near n g g') : Near n (cat f g) (cat f' g') := by
  apply target_cases
  · intro A i v; rw [cat_l, cat_l]; exact hf _
  · intro A i v; rw [cat_r, cat_r]; exact hg _

variable (I) (s : Bool)

theorem region_near (r : Rgn M.sig Γ L) (γ : I.ctx Γ) {k l : Target I L → Process I Z}
    {n : Nat} (h : Near n k l) : Agree n (region I s r γ k) (region I s r γ l) := by
  induction r with
  | br => exact term_near I _ _ (fun _ => h _)
  | let_ _ _ ih | letpair _ _ ih => exact term_near I _ _ (fun _ => ih _ h)
  | case _ _ _ i j =>
    apply term_near
    cases s <;> rintro (x | y)
    · exact i _ h
    · exact j _ h
    · exact (i _ h).tick.weaken
    · exact (j _ h).tick.weaken
  | wh _ _ _ i j =>
    apply i
    refine cat_near (loop_near ?_) h
    rintro f g eq ⟨x, v⟩
    exact j _ _ (cat_near eq h)

variable (W : Blocks M.sig Γ L N) (γ : I.ctx Γ) (k : Target I L → Process I Z)

theorem group_eq {A} (i : Var N A) (v : I.val A) :
    group I s W γ k (.mk i v) =
      tick (region I s (W i) (γ, v) (cat (group I s W γ k) k)) := by
  unfold group
  apply loop_eq
  rintro n f g h ⟨j, y⟩
  exact region_near I s _ _ (cat_near h (fun _ _ _ => rfl))

theorem group_unique (f : Target I N → Process I Z)
    (h : ∀ ⦃A⦄ (i : Var N A) v, f (.mk i v) = tick (region I s (W i) (γ, v) (cat f k))) :
    f = group I s W γ k := by
  unfold group
  apply loop_unique
  · rintro n x y eq ⟨j, z⟩
    exact region_near I s _ _ (cat_near eq (fun _ _ _ => rfl))
  · rintro ⟨i, v⟩; exact h i v

theorem region_wh (r : Rgn M.sig Γ (N ++ L)) :
    region I s (.wh N r W) γ k = region I s r γ (cat (group I s W γ k) k) := rfl

theorem region_ren (r : Rgn M.sig Γ L) (ρ : Ren Γ Δ) (δ : I.ctx Δ) :
    region I s (r.ren ρ) δ k = region I s r (I.model.ren ρ δ) k := by
  induction r generalizing Δ with
  | br => simp only [Rgn.ren, region, term_ren]
  | let_ _ _ ih | letpair _ _ ih =>
    simp only [Rgn.ren, region, term_ren, ih, I.model.ren_lift]; rfl
  | case _ _ _ i j =>
    simp only [Rgn.ren, region, term_ren, i, j, I.model.ren_lift]; rfl
  | wh _ _ _ i j =>
    simp only [Rgn.ren, region, i, j, I.model.ren_lift]; rfl

theorem region_lren (r : Rgn M.sig Γ K) (κ : Ren K L) :
    region I s (r.lren κ) γ k = region I s r γ (k ∘ Target.map κ) := by
  induction r generalizing L with
  | br => rfl
  | let_ _ _ ih | letpair _ _ ih => simp only [Rgn.lren, region, ih]
  | case _ _ _ i j => simp only [Rgn.lren, region, i, j]
  | wh _ _ _ i j => simp only [Rgn.lren, region, i, j, cat_lift]

end SSA.Closure.Paths.Proofs
