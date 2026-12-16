module

public import Silmaril.SSA.FootprintCompleteness.Dispatch.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness

variable {A B C : sig.Ty} {Δ : Ctx sig} {d n : ℕ} {r : RTm (model N) Γ (.arr A) .reg}

private theorem grow (hr : Block A d n r) {i j : ℕ} (hi : d ≤ i) (hj : n ≤ j) :
    Block A i j r := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hi hj
  induction hr with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ v _ ih => rw [Nat.add_right_comm]; exact .let_ v ih
  | letpair v _ ih => rw [Nat.add_right_comm]; exact .letpair v ih
  | case v _ _ ih jh => rw [Nat.add_right_comm]; exact .case v ih jh
  | op f v h _ ih => rw [Nat.add_right_comm, Nat.add_assoc (cost f)]; exact .op f v h ih

private theorem rename (hr : Block A d n r) (ρ : Ren Γ Δ) : Block A d n (r.ren ρ) := by
  induction hr generalizing Δ with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih jh => exact .case _ (ih _) (jh _)
  | op f _ h _ ih => exact .op f _ h (ih _)

private abbrev Family (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A : sig.Ty) :=
  (model N).env Γ → (model N).T ((model N).ty A)

/-- A single syntactic witness works simultaneously at every environment. -/
private def Rep (f : Family N Γ A) : Prop :=
  ∃ d n r, Block A d n r ∧ ∀ γ, r.den γ = f γ


private theorem rep_shift {f : Family N (A :: Γ) C} (h : Rep f) (B : sig.Ty) :
    Rep (Γ := A :: B :: Γ) (A := C) (fun δ => f (δ.1.1, δ.2)) := by
  obtain ⟨d, n, t, ht, he⟩ := h
  refine ⟨d, n, _, rename ht Ren.wk.lift, ?_⟩
  rintro ⟨⟨γ, b⟩, a⟩
  rw [RTm.den_ren, Model.renEnv_lift, Model.renEnv_wk, he]

private theorem rep_let (v : Tm sig .pure Γ B) {f : Family N (B :: Γ) A} (h : Rep f) :
    Rep (Γ := Γ) (A := A) (fun γ => f (γ, (model N).val v γ)) := by
  obtain ⟨_, _, _, ht, he⟩ := h
  exact ⟨_, _, _, .let_ v ht, fun _ => he _⟩

private theorem rep_pair (v : Tm sig .pure Γ (.prod B C)) {f : Family N (C :: B :: Γ) A} (h : Rep f) :
    Rep (Γ := Γ) (A := A) (fun γ => f ((γ, ((model N).val v γ).1), ((model N).val v γ).2)) := by
  obtain ⟨_, _, _, ht, he⟩ := h
  exact ⟨_, _, _, .letpair v ht, fun _ => he _⟩

private theorem rep_op (a : SEOp) (v : Tm sig .pure Γ (sig.esrc a)) (ha : a ≠ .ch)
    {f : Family N (sig.etrg a :: Γ) A} (h : Rep f) :
    Rep (Γ := Γ) (A := A) (fun γ => Tree.bind ((model N).act a ((model N).val v γ)) fun x => f (γ, x)) := by
  obtain ⟨_, _, _, ht, he⟩ := h
  exact ⟨_, _, _, .op a v ha ht, fun _ => congrArg (Tree.bind _) (funext fun _ => he _)⟩

private theorem rep_case (v : Tm sig .pure Γ (.sum B C)) {f : Family N (B :: Γ) A}
    {g : Family N (C :: Γ) A} (h : Rep f) (h' : Rep g) :
    Rep (Γ := Γ) (A := A) (fun γ => match (model N).val v γ with
      | .inl a => f (γ, a) | .inr b => g (γ, b)) := by
  obtain ⟨d, n, r, ht, he⟩ := h
  obtain ⟨e, m, s, hu, hf⟩ := h'
  refine ⟨max d e + 1, max n m, .case v r s,
    .case v (grow ht (le_max_left ..) (le_max_left ..)) (grow hu (le_max_right ..) (le_max_right ..)), ?_⟩
  intro γ
  simp only [RTm.den]
  cases (model N).val v γ with
  | inl a => exact he _
  | inr b => exact hf _

private theorem rep_congr {f g : Family N Γ A} (h : Rep f) (eq : ∀ γ, f γ = g γ) : Rep g :=
  funext eq ▸ h

/-- Splice the continuation into the leaves. As the context grows,
shift underneath the return-value binder. -/
private theorem splice (h : Block A d n r) {g : Family N (A :: Γ) B} (hg : Rep g) :
    Rep (Γ := Γ) (A := B) (fun γ => Tree.bind (r.den γ) fun x => g (γ, x)) := by
  induction h with
  | jump v =>
    refine rep_congr (rep_let v hg) fun γ => ?_
    simp only [RTm.den, Tree.ret_bind]
  | abort v => exact ⟨0, 0, _, .abort v, fun γ => ((model N).val v γ).elim⟩
  | let_ v _ ih => exact rep_let v (ih (rep_shift hg _))
  | letpair v _ ih => exact rep_pair v (ih (rep_shift (rep_shift hg _) _))
  | case v _ _ ih jh =>
    refine rep_congr (rep_case v (ih (rep_shift hg _)) (jh (rep_shift hg _))) fun γ => ?_
    simp only [RTm.den]
    cases (model N).val v γ <;> rfl
  | op f v ha _ ih =>
    refine rep_congr (rep_op f v ha (ih (rep_shift hg _))) fun γ => ?_
    simp only [RTm.den, Tree.bind_assoc]

private theorem rep_bind {f : Family N Γ A} (hf : Rep f) {g : Family N (A :: Γ) B} (hg : Rep g) :
    Rep (Γ := Γ) (A := B) (fun γ => Tree.bind (f γ) fun a => g (γ, a)) := by
  obtain ⟨_, _, _, h, he⟩ := hf
  exact rep_congr (splice h hg) fun γ => by rw [he]

private def HasBlock {l : sig.LTy} : {T : sig.CTy} → LTm sig Γ l T → Prop
  | .reg, t => Rep (A := l.erase) ((realize (model N) t).den)
  | .lab k, t => Rep (Γ := k.erase :: Γ) (A := l.erase) (fun δ => (realize (model N) t).den δ.1 δ.2)

private theorem hasBlock {l : sig.LTy} {T : sig.CTy} (t : LTm sig Γ l T)
    (h : fragment False (fun f => f ≠ SEOp.ch) t) : HasBlock (N := N) t := by
  induction t with
  | stoup =>
    refine ⟨0, 0, _, .jump (.var .z), fun δ => ?_⟩
    simp only [realize, RTm.den, Model.val, Model.var]
  | fst t ih =>
    refine rep_congr (rep_let (.inl (.var .z)) (rep_shift (ih h) _)) fun δ => ?_
    simp only [realize, RTm.den, Model.val, Model.var]
  | snd t ih =>
    refine rep_congr (rep_let (.inr (.var .z)) (rep_shift (ih h) _)) fun δ => ?_
    simp only [realize, RTm.den, Model.val, Model.var]
  | pair t s ih jh =>
    refine rep_congr (rep_case (.var .z) (rep_shift (ih h.1) _) (rep_shift (jh h.2) _)) fun δ => ?_
    simp only [realize, RTm.den, Model.val, Model.var]
    obtain ⟨γ, a | b⟩ := δ <;> rfl
  | top => exact ⟨0, 0, _, .abort (.var .z), fun δ => δ.2.elim⟩
  | lam r ih => exact ih h
  | fix => exact h.1.elim
  | app t v ih => exact rep_let v (ih h)
  | let_ v r ih => exact rep_let v (ih h)
  | letpair v r ih => exact rep_pair v (ih h)
  | op f v r ih => exact rep_op f v h.1 (ih h.2)
  | case v r s ih jh =>
    refine rep_congr (rep_case v (ih h.1) (jh h.2)) fun γ => ?_
    simp only [realize, RTm.den]
    cases (model N).val v γ <;> rfl
  | abort v => exact ⟨0, 0, _, .abort v, fun _ => rfl⟩
  | @slet _ _ _ T t u ih jh =>
    cases T with
    | reg => exact rep_bind (jh h.2) (ih h.1)
    | lab k => exact rep_bind (jh h.2) (rep_shift (ih h.1) k.erase)

/-- Every real heap-straight region admits one real tagged block whose
execution tree agrees at all environments. No precondition is needed.
This is a semantic representation theorem. -/
theorem Proofs.flatten {l : sig.LTy} {t : Reg sig Γ l} (h : heapStraight t) :
    ∃ (u : Reg sig Γ (.arr l.erase)) (d n : ℕ), heapStraight u ∧
      Block l.erase d n (realize (model N) u) ∧
      ∀ γ, (realize (model N) u).den γ = (realize (model N) t).den γ := by
  obtain ⟨d, n, r, hr, he⟩ := hasBlock (N := N) t h
  obtain ⟨u, hu, rfl⟩ := hr.real
  exact ⟨u, d, n, hu, hr, he⟩

end SSA.FootprintCompleteness
