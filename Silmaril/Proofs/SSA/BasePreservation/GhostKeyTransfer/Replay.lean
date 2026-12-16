module

public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Operations

/-! Induct over the typing premises in both modes. At effect transfer
the original equation is used whole, with new endpoint typings. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {G : Assn (model N) Δ}
  {l k : sig.LTy} {m : Mode} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {P : Assn (model N) Γ}
  {r : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)} {ε : Fx} {j : Site.J N} {b : Rule}
local notation "E" => HeapTypicality.effects N

private def Replay (G : Assn (model N) Δ) : Site.J N → Prop
  | .reg m L r P ε => ∀ H, Lift G H → Proven (.reg m (L.and H) r (P.and H) ε)
  | .lab m L t M => ∀ H, Lift G H → Proven (.lab m (L.and H) t (M.and H))
  | .eqReg .. | .eqLab .. => True

private theorem and_assoc (H F : Assn (model N) Γ) (L : LTyR (model N) Γ l) :
    (L.and F).and H = L.and (F.and H) := by
  induction L with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr A Q φ => exact congrArg (fun X => LTyR.arr A X φ) (Assn.ext fun _ => Set.ext fun _ => _root_.and_assoc)

private theorem prod (H : Assn (model N) Γ) (L : LTyR (model N) Γ l) (M : LTyR (model N) Γ k) :
    (L.prod M).and H = .prod (L.and H) (M.and H) := rfl

private theorem play (g : Reservation G) (ok : Keeps G b j)
    (hs : Step (specs N) E (fun i => Proven i ∧ Replay G i) b j) : Replay G j := by
  cases hs with
  | eqEffectReg a e c => exact fun H h => regionTransfer (a.2 H h) e.1 (c.2 H h)
  | eqEffectLab a s e c => exact fun H h => labelTransfer (a.2 H h) s e.1 (c.2 H h)
  | thenReg a δ => intro H h; rw [seq]; exact .thenReg (a.2 H h) δ
  | thenLab a δ => intro H h; rw [seq, seq]; exact .thenLab (a.2 H h) δ
  | roInv a ro X F δ =>
    intro H h
    have u := lift g h
    rw [seq, frame _ _ u, and_assoc, separate _ _ u]
    refine .conseq (.roInv a.1 ro (X.and H) (F.and H) δ) ?_
    exact fun _ _ ⟨p, f, ⟨⟨v, x⟩, z⟩, k, w⟩ => ⟨p, f, ⟨v, x, z⟩, k, w⟩
  | subEffectReg a he => exact fun H h => .subEffectReg (a.2 H h) he
  | subLab a e => exact fun H h => .subLab (a.2 H h) (mono H e)
  | narrowLab a e => exact fun H h => .narrowLab (a.2 H h) (mono H e)
  | narrowReg a e => exact fun H h => .narrowReg (a.2 H h) (mono H e)
  | conseq a e => exact fun H h => .conseq (a.2 H h) (fun _ _ k => ⟨e _ k.1, k.2⟩)
  | meet a c => intro H h; rw [meet]; exact .meet (a.2 H h) (c.2 H h)
  | or a c => intro H h; rw [either]; exact .or (a.2 H h) (c.2 H h)
  | frameReg a F =>
    intro H h
    rw [frame _ _ (lift g h), separate _ _ (lift g h)]
    exact .frameReg (a.2 H h) (F.and H)
  | frameLab a F =>
    intro H h
    rw [frame _ _ (lift g h), frame _ _ (lift g h)]
    exact .frameLab (a.2 H h) (F.and H)
  | forgetLab a => exact fun H h => .forgetLab (a.2 H h)
  | forgetReg a => exact fun H h => .forgetReg (a.2 H h)
  | stoup => exact fun _ _ => .stoup
  | top => exact fun _ _ => .top
  | fst a => exact fun H h => .fst (a.2 H h)
  | snd a => exact fun H h => .snd (a.2 H h)
  | pair a c => exact fun H h => .pair (a.2 H h) (c.2 H h)
  | fix a c => exact fun H h => .fix (a.2 H h) (c.2 H h)
  | sletReg a c => exact fun H h => .sletReg (a.2 H h) (c.2 H h)
  | sletLab a c => exact fun H h => .sletLab (a.2 H h) (c.2 H h)
  | exLab a =>
    intro H h
    have u := a.2 H.wk (.next h)
    rw [under] at u
    exact .subLab (.exLab u) (ex H _)
  | exReg a =>
    intro H h
    have u := a.2 H.wk (.next h)
    rw [under] at u
    exact .conseq (.exReg u) (fun _ _ ⟨⟨v, hv⟩, k⟩ => ⟨v, hv, k⟩)
  | fixTotal ρ he wf a c =>
    intro H h
    have u := c.2 H.wk (.next h)
    rw [prod, under] at u
    refine .subLab (.fixTotal ρ he wf (a.2 H h) ?_) (ex H _)
    exact .narrowLab u (.prod (.refl _) (lower H _ ρ he))
  | lam a =>
    intro H h
    have u := a.2 H.wk (.next h)
    rw [under] at u
    exact .lam u
  | app a v he => exact fun H h => .app (a.2 H h) v he
  | bot => exact fun _ _ => .conseq .bot (fun _ _ h => h.1)
  | abort v => exact fun _ _ => .abort v
  | let_ a | new a =>
    intro H h
    have u := a.2 H.wk (.next h)
    rw [under] at u
    rule_by_tag SSA.Ref.Der
    exact .conseq u (fun _ _ z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩)
  | letpair a =>
    intro H h
    have u := a.2 H.wk.wk (.next (.next h))
    rw [under, under] at u
    exact .letpair (.conseq u (fun _ _ z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩))
  | case a c =>
    intro H h
    have x := a.2 H.wk (.next h)
    have y := c.2 H.wk (.next h)
    rw [under] at x y
    refine .case (.conseq x ?_) (.conseq y ?_)
    all_goals exact fun _ _ z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  | op v e a => exact fun H h => action v e (lift g h) (a.2 H.wk (.next h))
  | opFresh v e hf a => exact fun H h => freshAction v e (lift g h) hf (a.2 H.wk (.next h))
  | observe e hf a => exact fun H h => observe e h hf ok (a.2 H.wk (.next h))
  | @exhale _ _ _ _ _ _ F _ _ e hd a =>
    intro H h
    have u := a.2 H.wk (.next h)
    rw [under] at u
    rw [separate _ _ (lift g h)]
    refine .conseq (.exhale (F := F.and H) e hd (.conseq u ?_)) ?_
    · exact fun _ _ z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
    · exact fun _ _ ⟨p, f, hp, hf, j⟩ => ⟨p, f, hp.1, hf, j⟩
  | inhale a =>
    intro H h
    have u := a.2 H.wk (.next h)
    rw [under] at u
    exact .inhale (.conseq u (inhale (.inl rfl) h ok))
  | inhaleTotal v a =>
    intro H h
    have u := a.2 H.wk (.next h)
    rw [under] at u
    exact .inhaleTotal v (.conseq u (inhale (.inr rfl) h ok))
  | refillTotal e hd v a => exact fun H h => refill e h hd v ok (a.2 H.wk.wk (.next (.next h)))
  | newInhaleTotal v a =>
    intro H h
    have u := a.2 H.wk.wk (.next (.next h))
    rw [under, under] at u
    exact .newInhaleTotal v (.conseq u (freshInhale h ok))
  | par a c x y k =>
    intro H h
    have u := k.2 H.wk.wk (.next (.next h))
    rw [under, under] at u
    rw [separate _ _ (lift g h), separate _ _ (lift g h)]
    refine .par (a.2 H h) (c.2 H h) x y (.conseq u ?_)
    rintro ⟨⟨γ, v⟩, z⟩ w ⟨p, f, ⟨q, t, ⟨hq, b⟩, ⟨ht, d⟩, i⟩, ⟨hf, k⟩, j⟩
    rw [Model.renEnv_lift, Model.renEnv_wk] at d
    exact ⟨⟨p, f, ⟨q, t, hq, ht, i⟩, hf, j⟩, (split (lift g h) j).mpr ⟨(split (lift g h) i).mpr ⟨b, d⟩, k⟩⟩
  | _ => exact trivial

theorem derive (d : Checked G j) : Proven j := by
  induction d with
  | infer _ hs _ ih => exact toDer (stepOn (R := fun _ => True) trivial (step_mono (fun i a => toOn (ih i a)) hs))
  | _ => assumption

private theorem replay (g : Reservation G) (d : Checked G j) : Replay G j := by
  induction d with
  | infer ok hs prev ih => exact play g ok (step_mono (fun i a => ⟨derive (prev i a), ih i a⟩) hs)
  | eqReg | eqLab => exact trivial
  | readOnly a ro => exact fun _ _ => readOnly a ro
  | region a s => exact fun H h => .conseq (.narrowReg a (s H h)) (fun _ _ k => k.1)
  | label a s => exact fun H h => .subLab (.narrowLab a (s H h)) (restrict H _)

theorem region {H : Assn (model N) Γ} (g : Reservation G) (h : Lift G H) (d : Checked G (.reg m L r P ε)) :
    Proven (.reg m (L.and H) r (P.and H) ε) :=
  replay g d H h

theorem label {H : Assn (model N) Γ} (g : Reservation G) (h : Lift G H) (d : Checked G (.lab m L t M)) :
    Proven (.lab m (L.and H) t (M.and H)) :=
  replay g d H h

end SSA.BasePreservation.GhostKeyTransfer.Proofs
