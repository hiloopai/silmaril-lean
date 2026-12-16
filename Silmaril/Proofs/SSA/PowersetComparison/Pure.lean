module

public import Silmaril.SSA.PowersetComparison.Pure.Defs

/-! New proofs connecting Neel Krishnaswami's two models on the pure
fragment. Both feedback operators use least solutions. -/

public section

namespace Silmaril.SSA.PowersetComparison.Pure.Proofs

open _root_.SSA AssertionPowerset AssertionCompleteness

variable {H X Y Z V A : Type} {R : A → Type} {k : X → Y} {l : Z → V}

private theorem bind {c : Beh H X} {d : Tree R Y} {s : X → Beh H Z} {t : Y → Tree R V}
    (hc : Match k c d) (hs : ∀ x, Match l (s x) (t (k x))) :
    Match l (seq c s) (d.bind t) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact .inl ⟨bot_seq _, Tree.bot_bind _⟩
  · rw [ret_seq, Tree.ret_bind]
    exact hs x

variable {c : X → Beh H (Z ⊕ X)} {d : Y → Tree R (V ⊕ Y)}

/-- Comparison of the least loops for a possibly non-injective data map. -/
theorem iteration (h : ∀ x, Match (Sum.map l k) (c x) (d (k x))) (x : X) :
    Match l (dagger c x) (Tree.dagger d (k x)) := by
  classical
  by_cases b : Tree.dagger d (k x) = ⊥
  · let upper : X → Beh H Z := fun a => if Tree.dagger d (k a) = ⊥ then ⊥ else ⊤
    have bound : dagger c ≤ upper := by
      apply dagger_le
      intro a
      by_cases e : Tree.dagger d (k a) = ⊥
      · rcases h a with ⟨p, _⟩ | ⟨v, p, q⟩
        · rw [p, bot_seq]; exact bot_le
        · rw [Tree.dagger_fix, q, Tree.ret_bind] at e
          cases v with
          | inl z => exact (Tree.bot_ne_ret _ e.symm).elim
          | inr a' =>
            change Tree.dagger d (k a') = ⊥ at e
            rw [p, ret_seq]
            change upper a' ≤ upper a
            simpa only [upper, ite_eq_left e] using (bot_le : ⊥ ≤ upper a)
      · rw [show upper a = ⊤ from ite_eq_right e]
        exact le_top
    exact .inl ⟨le_bot_iff.mp ((bound x).trans_eq (ite_eq_left b)), b⟩
  · obtain ⟨y, steps, stop, e⟩ := Tree.dagger_ne_bot b
    have walk : ∀ {u v}, Tree.Silent d u v → ∀ a, k a = u →
        ∃ a', k a' = v ∧ dagger c a = dagger c a' := by
      intro u v s
      induction s with
      | refl => exact fun a ea => ⟨a, ea, rfl⟩
      | step p _ i =>
        intro a ea
        rw [← ea] at p
        rcases h a with ⟨_, q⟩ | ⟨v, q, r⟩
        · exact (Tree.bot_ne_ret _ (q.symm.trans p)).elim
        · have f := Tree.ret_inj (r.symm.trans p)
          cases v with
          | inl _ => cases f
          | inr a' =>
            obtain ⟨z, ez, ez'⟩ := i a' (Sum.inr.inj f)
            refine ⟨z, ez, ?_⟩
            rw [dagger_fix, q, ret_seq]
            exact ez'
    obtain ⟨z, rfl, ez⟩ := walk steps x rfl
    rw [ez, e, dagger_fix, Tree.dagger_fix]
    rcases h z with ⟨p, q⟩ | ⟨v, p, q⟩
    · rw [p, q, bot_seq, Tree.bot_bind]
      exact .inl ⟨rfl, rfl⟩
    · cases v with
      | inr a => exact (stop (k a) q).elim
      | inl v =>
        rw [p, q, ret_seq, Tree.ret_bind]
        exact .inr ⟨v, rfl, rfl⟩

variable {N W : Type} [SepAlg H] [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {C : Spec H S} {I : Ref.Model N S W} {f : DataMap C I} {Γ : Ctx S}

private theorem var {B : S.Ty} (v : Var Γ B) (γ : C.Env Γ) :
    val f B (C.interp.var v γ) = I.var v (env f Γ γ) := by
  induction v with
  | z => rfl
  | s _ i => exact i γ.1

theorem value (h : Preserves f) {Γ : Ctx S} {B : S.Ty} (v : Tm S .pure Γ B) (γ : C.Env Γ) :
    val f B (C.interp.interpP v γ) = I.val v (env f Γ γ) := by
  match v with
  | .var x => simp only [Interp.interpP, Ref.Model.val]; exact var x γ
  | .unit => rfl
  | .pop p v =>
    simp only [Interp.interpP, Ref.Model.val]
    exact (h p _).trans (congrArg (I.pop p) (value h v γ))
  | .pair a b =>
    simp only [Interp.interpP, Ref.Model.val]
    exact Prod.ext (value h a γ) (value h b γ)
  | .inl a =>
    simp only [Interp.interpP, Ref.Model.val]
    exact congrArg Sum.inl (value h a γ)
  | .inr a =>
    simp only [Interp.interpP, Ref.Model.val]
    exact congrArg Sum.inr (value h a γ)
  | .let_ a t =>
    simp only [Interp.interpP, Ref.Model.val]
    rw [← value h a γ]
    exact value h t (γ, C.interp.interpP a γ)
  | .letpair a t =>
    simp only [Interp.interpP, Ref.Model.val]
    rw [← value h a γ]
    exact value h t ((γ, (C.interp.interpP a γ).1), (C.interp.interpP a γ).2)
  | .case a l r =>
    simp only [Interp.interpP, Ref.Model.val]
    rw [← value h a γ]
    change val f _ (Sum.elim (fun x => C.interp.interpP l (γ, x))
      (fun x => C.interp.interpP r (γ, x)) (C.interp.interpP a γ)) = _
    cases C.interp.interpP a γ with
    | inl x => exact value h l (γ, x)
    | inr x => exact value h r (γ, x)
  | .abort a => exact (C.interp.interpP a γ).elim
termination_by sizeOf v

/-- A relation on actual λ_lab terms, including nested loops and records of exits. -/
theorem compare (h : Preserves f) {L : S.LTy} {P : S.CTy}
    (t : LTm S Γ L P) (ht : fragment True (fun _ => False) t) (γ : C.Env Γ) (x : C.Arg P) :
    Match (exit f L) (C.run t γ x) (applyTree f P ((realize I t).den (env f Γ γ)) x) := by
  induction t with
  | stoup => exact .inr ⟨x, rfl, rfl⟩
  | fst t i => exact i ht γ (.inl x)
  | snd t i => exact i ht γ (.inr x)
  | pair _ _ i j =>
    cases x with
    | inl a => exact i ht.1 γ a
    | inr b => exact j ht.2 γ b
  | top => exact x.elim
  | lam _ i => exact i ht (γ, x) .unit
  | app t v i =>
    simp only [realize, Ref.RTm.den, ← value h v γ]
    exact i ht γ (C.interp.interpP v γ)
  | let_ v r i =>
    simp only [realize, Ref.RTm.den, ← value h v γ]
    exact i ht (γ, C.interp.interpP v γ) .unit
  | letpair v r i =>
    simp only [realize, Ref.RTm.den, ← value h v γ]
    exact i ht ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) .unit
  | abort v => exact (C.interp.interpP v γ).elim
  | case v l r i j =>
    cases x
    simp only [realize, Ref.RTm.den, ← value h v γ, Spec.run, Spec.eval_case]
    cases C.interp.interpP v γ with
    | inl a => exact i ht.1 (γ, a) .unit
    | inr b => exact j ht.2 (γ, b) .unit
  | op => exact ht.1.elim
  | @fix Γ L M K s t i j =>
    simp only [Spec.run, Spec.eval_fix]
    exact bind (iteration (l := exit f M) (k := exit f K)
      (d := (realize I t).den (env f Γ γ)) (j ht.2.2 γ) x) (i ht.2.1 γ)
  | @slet Γ L M P s t i j =>
    simp only [Spec.run, Spec.eval_slet]
    have e := bind (t := (realize I s).den (env f Γ γ)) (j ht.2 γ x) (i ht.1 γ)
    cases P <;> exact e

end Silmaril.SSA.PowersetComparison.Pure.Proofs
