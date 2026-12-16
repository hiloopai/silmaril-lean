module

public import Silmaril.Proofs.SSA.RecordDerivations.Images

/-!
A total simulation mediator with any admitted entry must reach its
stoup. Following one exit gives an occurrence of the substituted
loop under inhabited binders, enough to recover its original syntax.
-/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref Nom BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k j : sig.LTy}
    {ρ : Ren Γ Δ} {p : sig.CTy}

def Active (M : LTyR (model N) Δ k) : Prop :=
  ∃ γ x w, w ∈ M.at γ x

private def Reaches {X : Type} [Nominal N X] (t : (model N).T X) : Prop :=
  ∃ w B x w', (model N).M.Exits t w B x w'

private theorem tail {X Y : Type} [Nominal N X] [Nominal N Y] {t : (model N).T X}
    {u : X → (model N).T Y} {s : Finset N} (h : Supports (↑s : Set N) t)
    (e : Reaches (Tree.bind t u)) : ∃ x, Reaches (u x) := by
  obtain ⟨_, _, _, _, run⟩ := e
  obtain ⟨_, x, _, _, _, _, _, last, _⟩ := run.of_bind (Machine.withGhost_equivariant equivariant) h ∅
  exact ⟨x, _, _, _, _, last⟩

private def Path (l : sig.LTy) : (p : sig.CTy) → Sem (model N) l p → Prop
  | .lab _, t => ∃ x, Reaches (t x)
  | .reg, t => Reaches t

local macro "invertPlug " h:ident : tactic => `(tactic|
  (obtain ⟨g, e⟩ := $h
   cases g <;> simp only [RTm.ren, RTm.ssubst] at e <;> injection e <;> subst_vars
   try simp only [heq_eq_eq] at *
   try subst_vars))

private theorem recover (r : RTm (model N) Δ l p) (h : RTm (model N) Δ k (.lab l))
    (γ : (model N).env Δ) (run : Path l p (r.den γ)) (e : Image ρ (r.ssubst h)) :
    Image ρ h := by
  induction r generalizing Γ k with
  | stoup => exact e
  | top => exact run.choose.elim
  | fst _ ih =>
    obtain ⟨a, q⟩ := run
    invertPlug e
    exact ih h γ ⟨.inl a, q⟩ ⟨_, by assumption⟩
  | snd _ ih =>
    obtain ⟨a, q⟩ := run
    invertPlug e
    exact ih h γ ⟨.inr a, q⟩ ⟨_, by assumption⟩
  | pair _ _ ih ig =>
    invertPlug e
    obtain ⟨a | b, q⟩ := run
    · exact ih h γ ⟨a, q⟩ ⟨_, by assumption⟩
    · exact ig h γ ⟨b, q⟩ ⟨_, by assumption⟩
  | lam _ ih =>
    obtain ⟨a, q⟩ := run
    invertPlug e
    exact unlift a (ih h.wk (γ, a) q ⟨_, by assumption⟩)
  | fix _ t ih _ =>
    obtain ⟨a, q⟩ := run
    have f := tail ((t.funSupports_den γ).dagger.apply a) q
    invertPlug e
    exact ih h γ f ⟨_, by assumption⟩
  | app _ v ih =>
    let a := (model N).val v γ
    invertPlug e
    exact ih h γ ⟨a, run⟩ ⟨_, by assumption⟩
  | let_ v _ ih =>
    let x := (model N).val v γ
    invertPlug e
    exact unlift x (ih h.wk (γ, x) run ⟨_, by assumption⟩)
  | letpair v _ ih =>
    let x := (model N).val v γ
    invertPlug e
    exact unlift x.1 (unlift x.2 (ih h.wk.wk ((γ, x.1), x.2) run ⟨_, by assumption⟩))
  | case v _ _ ih ig =>
    cases a : (model N).val v γ <;> rw [RTm.den, a] at run
    · rename_i x
      invertPlug e
      exact unlift x (ih h.wk (γ, x) run ⟨_, by assumption⟩)
    · rename_i x
      invertPlug e
      exact unlift x (ig h.wk (γ, x) run ⟨_, by assumption⟩)
  | abort v => exact ((model N).val v γ).elim
  | @slet _ _ _ p t r ih _ =>
    have f : ∃ x, Reaches (t.den γ x) := by
      cases p with
      | lab =>
        obtain ⟨a, q⟩ := run
        exact tail ((r.funSupports_den γ).apply a) q
      | reg => exact tail (r.supports_den γ) run
    invertPlug e
    exact ih h γ f ⟨_, by assumption⟩
  | op f v _ ih =>
    obtain ⟨a, q⟩ := tail (supports_act (f := f) v γ) run
    invertPlug e
    exact unlift a (ih h.wk (γ, a) q ⟨_, by assumption⟩)
  | inhale _ P _ ih =>
    obtain ⟨a, q⟩ := tail (supports_inhale P γ) run
    invertPlug e
    exact unlift a (ih h.wk (γ, a) q ⟨_, by assumption⟩)
  | exhale _ P _ ih =>
    obtain ⟨a, q⟩ := tail (supports_exhale P γ) run
    invertPlug e
    exact unlift a (ih h.wk (γ, a) q ⟨_, by assumption⟩)
  | observe _ P _ ih =>
    obtain ⟨a, q⟩ := tail (supports_observe P γ) run
    invertPlug e
    exact unlift a (ih h.wk (γ, a) q ⟨_, by assumption⟩)
  | new _ ih =>
    obtain ⟨a, q⟩ := tail (s := ∅) (fun π _ => (model N).smul_new π) run
    invertPlug e
    exact unlift ((model N).ofName a) (ih h.wk (γ, (model N).ofName a) q ⟨_, by assumption⟩)
  | par r s _ _ _ ih =>
    have b : Supports (↑(supp (𝔸 := N) γ) : Set N) ((model N).sch.inter (r.den γ) (s.den γ)) := by
      intro π hp
      rw [Machine.Sched.smul_inter, r.supports_den γ π hp, s.supports_den γ π hp]
    obtain ⟨⟨x, y⟩, q⟩ := tail b run
    invertPlug e
    exact unlift x (unlift y (ih h.wk.wk ((γ, x), y) q ⟨_, by assumption⟩))

theorem recover_total {L : LTyR (model N) Δ l} {M : LTyR (model N) Δ k}
    {t : RTm (model N) Δ l (.lab k)} {h : RTm (model N) Δ j (.lab l)} {φ : Fx}
    (d : Proven (.lab .tot (L.set .one) t (M.set φ))) (a : Active M)
    (e : Image ρ (t.ssubst h)) : Image ρ h := by
  obtain ⟨γ, x, w, hw⟩ := a
  have v := Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim) d
  have b := ((validLab_one_iff.mp v) γ x).1
  obtain ⟨nd, nb⟩ := b.2 w hw _ _ (SepAlg.join_emp w)
  obtain ⟨B, y, w', run⟩ := Machine.exists_exit (Machine.withGhost_noInvent noInvent Heap.w1)
    ((t.funSupports_den γ).apply x) (b.1 w hw _ _ (SepAlg.join_emp w)).1 nb nd
  exact recover t h γ ⟨x, w, B, y, w', run⟩ e

/-- The empty case needs neither simulation nor a preimage of the auxiliary loop. -/
theorem empty_equation {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}
    (ht : Typed L t M) (hu : Typed L u M) (h : ¬ Active M) : Holds L t u M := by
  induction M with
  | top => exact (Der.topEta ht .top).transLab (Der.topEta hu .top).symmLab
  | prod B C a b =>
    apply BaseRecordEquality.record_ext ht hu
    · exact a ht.fst hu.fst (fun ⟨γ, x, w, hw⟩ => h ⟨γ, .inl x, w, hw⟩)
    · exact b ht.snd hu.snd (fun ⟨γ, x, w, hw⟩ => h ⟨γ, .inr x, w, hw⟩)
  | arr A P φ =>
    have f : P.Entails .bot := fun ⟨γ, x⟩ w hw => h ⟨γ, x, w, hw⟩
    have e : Holds L (.lam (.app t.wk (.var .z))) (.lam (.app u.wk (.var .z))) (.arr A P .none) :=
      .congLam ((Der.botEq _ _).conseqEq f)
    obtain ⟨a, b⟩ := presuppose e
    exact ((Der.arrEta a ht).symmLab.transLab (e.transLab (.arrEta b hu))).effEqLab rfl rfl

theorem inactive_hidden {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k} (h : ¬ Active B) :
    ¬ Active B.ex := by
  rintro ⟨γ, x, w, hw⟩
  rw [LTyR.at_ex] at hw
  obtain ⟨y, z⟩ := hw
  exact h ⟨(γ, y), x, w, z⟩

end SSA.RecordDerivations.Proofs
