module

public import Silmaril.SSA.SpawnLaws.Image.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

private def allowed (a : I.sig.Act) : Prop :=
  match a.kind with
  | .inr (.inhale _) => False
  | _ => True

@[reducible] private def cleanTree (I : Model 𝔸 S W) (l : S.LTy) :
    (T : S.CTy) → Sem I l T → Prop
  | .lab _, t => ∀ e, Machine.Acts (allowed (I := I)) (t e)
  | .reg, r => Machine.Acts (allowed (I := I)) r

-- Adapted from Neel Krishnaswami's RTm.acts_den, lean/SSA/Ref/Par.lean.
private theorem clean : {Γ : Ctx S} → {l : S.LTy} → {T : S.CTy} →
    (t : RTm I Γ l T) → NoInhale t → (γ : I.env Γ) → cleanTree I l T (t.den γ)
  | _, _, _, .stoup, _, _ => fun e => Machine.Acts.ret _ e
  | _, _, _, .fst t, h, γ => fun e => clean t h γ (.inl e)
  | _, _, _, .snd t, h, γ => fun e => clean t h γ (.inr e)
  | _, _, _, .pair t s, h, γ => fun e =>
      match e with
      | .inl e => clean t h.1 γ e
      | .inr e => clean s h.2 γ e
  | _, _, _, .top, _, _ => fun e => e.elim
  | _, _, _, .lam r, h, γ => fun a => clean r h (γ, a)
  | _, _, _, .fix s t, h, γ => fun e =>
      (Machine.Acts.dagger (fun x => clean t h.2 γ x) e).bind fun x =>
        clean s h.1 γ x
  | _, _, _, .app t v, h, γ => clean t h γ (I.val v γ)
  | _, _, _, .let_ v r, h, γ => clean r h (γ, I.val v γ)
  | _, _, _, .op f v r, h, γ =>
      (Machine.Acts.op (𝒜 := allowed (I := I)) (by trivial)).bind fun a =>
        clean r h (γ, a)
  | _, _, _, .letpair v r, h, γ => clean r h ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, h, γ => by
      simp only [RTm.den]
      cases I.val v γ with
      | inl a => exact clean r₁ h.1 (γ, a)
      | inr b => exact clean r₂ h.2 (γ, b)
  | _, _, _, .abort v, _, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, h, γ => fun e =>
      (clean u h.2 γ e).bind fun x => clean t h.1 γ x
  | _, _, .reg, .slet t u, h, γ =>
      (clean u h.2 γ).bind fun x => clean t h.1 γ x
  | _, _, _, .inhale .., h, _ => h.elim
  | _, _, _, .exhale A P r, h, γ =>
      (Machine.Acts.op (𝒜 := allowed (I := I)) (by trivial)).bind fun a =>
        clean r h (γ, a)
  | _, _, _, .observe A P r, h, γ =>
      (Machine.Acts.op (𝒜 := allowed (I := I)) (by trivial)).bind fun a =>
        clean r h (γ, a)
  | _, _, _, .new r, h, γ =>
      (Machine.Acts.op (𝒜 := allowed (I := I)) (by trivial)).bind fun a => clean r h (γ, I.ofName a)
  | _, _, _, .par r₁ r₂ r, h, γ =>
      (Machine.Acts.inter I.sch trivial (clean r₁ h.1 γ)
        (clean r₂ h.2.1 γ)).bind fun p => clean r h.2.2 ((γ, p.1), p.2)

theorem local_of_noInhale {r : RTm I Γ l .reg} (hn : NoInhale r) (ht : r.Thr) (γ : I.env Γ) :
    Machine.Acts (fun a => Machine.GLocal (TyDen I.base) I.mach a ∨ a = I.sch.ch) (r.den γ) := by
  obtain ⟨A, ha, sa⟩ := clean r hn γ
  obtain ⟨B, hb, sb⟩ := ht γ
  refine ⟨fun c => A c ∧ B c, ⟨ha, hb⟩, ?_⟩
  rintro c a κ ⟨h1, h2⟩ eq
  obtain ⟨ok, ha⟩ := sa c a κ h1 eq
  obtain ⟨op, hb⟩ := sb c a κ h2 eq
  refine ⟨?_, fun b => ⟨ha b, hb b⟩⟩
  rcases op with op | ch
  · cases op with
    | loc h => exact Or.inl h
    | inhale _ => exact ok.elim
  · exact Or.inr ch

-- An exhale or observe with no witness faults. Only an inhale can
-- return an empty ghost step. No precision premise is needed here.
private theorem not_empty {Z : Type} (O : Set Z) : orFault O ≠ some ∅ := by
  intro h
  have m := orFault_ne_none (O := O) (fun h' => Option.some_ne_none _ (h.symm.trans h'))
  rw [orFault_eq_some h] at m
  exact Set.not_nonempty_empty m

private theorem clean_progress (p : Progress I) (a : I.sig.Act) (h : allowed a) (w : W) :
    I.M.step a w ≠ some ∅ := by
  obtain ⟨k, arg⟩ := a
  cases k with
  | inl f => exact fun e => Set.not_nonempty_empty (p ⟨f, arg⟩ w ∅ e)
  | inr k =>
    cases k with
    | inhale _ => exact h.elim
    | exhale _ => exact not_empty _
    | observe _ => exact not_empty _
    | new =>
      intro eq
      have eq' : newSet (𝔸 := 𝔸) w = ∅ := Option.some.inj eq
      exact (newSet_nonempty (𝔸 := 𝔸) w).ne_empty eq'

private theorem clean_unblocked (p : Progress I) {c : I.T (I.lab l)}
    (hc : Machine.Acts (allowed (I := I)) c) (w : W) : ¬ I.M.Blocked c w := by
  rintro ⟨_, _, a, κ, run, eq, bad⟩
  induction run with
  | refl => exact clean_progress p a (eq ▸ hc).node.1 _ bad
  | step st _ ih =>
    obtain ⟨_, _, _, b, rfl, _, _, _, _, _, rfl⟩ := st
    exact ih (hc.node.2 b) eq bad

theorem unblocked_local (p : Progress I) {c : I.T (I.lab l)}
    (h : Machine.Acts (fun a => Machine.GLocal (TyDen I.base) I.mach a ∨ a = I.sch.ch) c)
    (w : W) : ¬ I.M.Blocked c w := by
  refine clean_unblocked p (h.mono ?_) w
  rintro a (loc | rfl)
  · cases loc <;> trivial
  · trivial

theorem unblocked_reg (p : Progress I) {r : RTm I Γ l .reg}
    (n : NoInhale r) (γ : I.env Γ) (w : W) : ¬ I.M.Blocked (r.den γ) w :=
  clean_unblocked p (clean r n γ) w

theorem unblocked_lab (p : Progress I) {k : S.LTy} {t : RTm I Γ l (.lab k)}
    (n : NoInhale t) (γ : I.env Γ) (x : I.lab k) (w : W) : ¬ I.M.Blocked (t.den γ x) w :=
  clean_unblocked p (clean t n γ x) w

end Silmaril.SSA.SpawnLaws.Proofs
