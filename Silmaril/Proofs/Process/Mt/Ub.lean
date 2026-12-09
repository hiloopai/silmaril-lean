module

public import Silmaril.Process.Mt.Ub.Defs
public import Silmaril.Process.Mt.Refine.Thms
public import Silmaril.Prelude.UB.Thms

/-!
# Proofs: explicit UB for multithreaded process models

The header is `Silmaril/Process/Mt/Ub/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Ub

open Silmaril.Process (Memory)
open Silmaril.Process.Mt

/-! ## Arrows -/

section
variable {α β δ ε : Type}

theorem reach {S : FSys α} {T : FSys β} (h : FSys.Hom S T) {a a' : α} {b : β} (r : h.R a b)
    (hr : S.Reach a a') : ∃ b', T.Reach b b' ∧ h.R a' b' := by
  induction hr with
  | refl => exact ⟨b, .refl, r⟩
  | tail _ hs ih =>
    obtain ⟨b1, hb1, r1⟩ := ih
    obtain ⟨b2, hb2, r2⟩ := h.step r1 hs
    exact ⟨b2, hb1.trans hb2, r2⟩

theorem fhom_ext {S : FSys α} {T : FSys β} {h h' : FSys.Hom S T} (e : h.R = h'.R) : h = h' := by
  obtain ⟨R, _, _⟩ := h
  obtain ⟨R', _, _⟩ := h'
  cases e
  rfl

theorem uhom_ext {S : USys α} {T : USys β} {h h' : USys.Hom S T} (e : h.R = h'.R) : h = h' := by
  obtain ⟨⟨R, _, _⟩, _⟩ := h
  obtain ⟨⟨R', _, _⟩, _⟩ := h'
  cases e
  rfl

theorem comp_eq_left {R : α → β → Prop} : Relation.Comp (@Eq α) R = R := by
  funext a c
  exact propext ⟨fun ⟨_, e, r⟩ => e ▸ r, fun r => ⟨a, rfl, r⟩⟩

theorem comp_eq_right {R : α → β → Prop} : Relation.Comp R (@Eq β) = R := by
  funext a c
  exact propext ⟨fun ⟨_, r, e⟩ => e ▸ r, fun r => ⟨c, r, rfl⟩⟩

theorem comp_assoc {R₁ : α → β → Prop} {R₂ : β → δ → Prop} {R₃ : δ → ε → Prop} :
    Relation.Comp (Relation.Comp R₁ R₂) R₃ = Relation.Comp R₁ (Relation.Comp R₂ R₃) := by
  funext a d
  exact propext ⟨fun ⟨c, ⟨b, r₁, r₂⟩, r₃⟩ => ⟨b, r₁, c, r₂, r₃⟩,
    fun ⟨b, r₁, c, r₂, r₃⟩ => ⟨c, ⟨b, r₁, r₂⟩, r₃⟩⟩

end

/-! ## Weakest preconditions -/

section
variable {α β : Type}

theorem pre_mono {S : USys α} {Q Q' X X' : α → Prop} (hQ : ∀ a, Q a → Q' a)
    (hX : ∀ a, X a → X' a) {a : α} (h : S.Pre Q X a) : S.Pre Q' X' a := by
  obtain ⟨hu, hq | ⟨hf, hp, hs⟩⟩ := h
  · exact ⟨hu, .inl (hQ a hq)⟩
  · exact ⟨hu, .inr ⟨hf, hp, fun b hb => hX b (hs b hb)⟩⟩

theorem twp_iff_pre {S : USys α} {Q : α → Prop} {a : α} : S.Twp Q a ↔ S.Pre Q (S.Twp Q) a := by
  constructor
  · intro h
    cases h with
    | done hu hq => exact ⟨hu, .inl hq⟩
    | step hu hf hp hs => exact ⟨hu, .inr ⟨hf, hp, hs⟩⟩
  · rintro ⟨hu, hq | ⟨hf, hp, hs⟩⟩
    · exact .done hu hq
    · exact .step hu hf hp hs

theorem twp_least {S : USys α} {Q X : α → Prop} (hX : ∀ a, S.Pre Q X a → X a) {a : α}
    (h : S.Twp Q a) : X a := by
  induction h with
  | done hu hq => exact hX _ ⟨hu, .inl hq⟩
  | step hu hf hp _ ih => exact hX _ ⟨hu, .inr ⟨hf, hp, ih⟩⟩

theorem lwp_iff_pre {S : USys α} {Q : α → Prop} {a : α} : S.Lwp Q a ↔ S.Pre Q (S.Lwp Q) a := by
  have fwd : ∀ {b}, S.Lwp Q b → S.Pre Q (S.Lwp Q) b := fun ⟨I, hI, hc⟩ =>
    pre_mono (fun _ h => h) (fun c hc' => ⟨I, hc', hc⟩) (hc _ hI)
  refine ⟨fwd, fun h => ⟨S.Pre Q (S.Lwp Q), h, fun b hb => ?_⟩⟩
  exact pre_mono (fun _ h => h) (fun c hc => fwd hc) hb

theorem twp_mono {S : USys α} {Q Q' : α → Prop} (hQ : ∀ a, Q a → Q' a) {a : α}
    (h : S.Twp Q a) : S.Twp Q' a := by
  induction h with
  | done hu hq => exact .done hu (hQ _ hq)
  | step hu hf hp _ ih => exact .step hu hf hp ih

theorem lwp_iff_runs {S : USys α} {Q : α → Prop} {a : α} :
    S.Lwp Q a ↔ ∀ b, Relation.ReflTransGen (S.QStep Q) a b →
      ¬ S.ub b ∧ (Q b ∨ (¬ S.fault b ∧ S.Prog b)) := by
  constructor
  · rintro ⟨I, hI, hc⟩ b hb
    have hIb : I b := by
      induction hb with
      | refl => exact hI
      | tail _ hs ih =>
        obtain ⟨hnq, hs⟩ := hs
        obtain ⟨_, hq | ⟨_, _, hall⟩⟩ := hc _ ih
        · exact absurd hq hnq
        · exact hall _ hs
    obtain ⟨hu, hq | ⟨hf, hp, _⟩⟩ := hc b hIb
    · exact ⟨hu, .inl hq⟩
    · exact ⟨hu, .inr ⟨hf, hp⟩⟩
  · intro h
    refine ⟨fun b => Relation.ReflTransGen (S.QStep Q) a b, .refl, fun b hb => ?_⟩
    obtain ⟨hu, hq | ⟨hf, hp⟩⟩ := h b hb
    · exact ⟨hu, .inl hq⟩
    · by_cases hq : Q b
      · exact ⟨hu, .inl hq⟩
      · exact ⟨hu, .inr ⟨hf, hp, fun c hc => hb.tail ⟨hq, hc⟩⟩⟩

theorem twp_iff {S : USys α} {Q : α → Prop} {a : α} :
    S.Twp Q a ↔ S.Lwp Q a ∧ Acc (fun y x => S.QStep Q x y) a := by
  constructor
  · intro h
    refine ⟨⟨S.Twp Q, h, fun b hb => twp_iff_pre.1 hb⟩, ?_⟩
    induction h with
    | done _ hq => exact ⟨_, fun _ ⟨hnq, _⟩ => absurd hq hnq⟩
    | step _ _ _ _ ih => exact ⟨_, fun y ⟨_, hs⟩ => ih y hs⟩
  · rintro ⟨hl, hacc⟩
    induction hacc with
    | intro x _ ih =>
      obtain ⟨hu, hq | ⟨hf, hp, hs⟩⟩ := lwp_iff_pre.1 hl
      · exact .done hu hq
      · by_cases hq : Q x
        · exact .done hu hq
        · exact .step hu hf hp fun b hb => ih b ⟨hq, hb⟩ (hs b hb)

theorem twp_toU {S : FSys α} {Q : α → Prop} {a : α} : S.toU.Twp Q a ↔ S.Twp Q a := by
  constructor
  · intro h
    induction h with
    | done _ hq => exact .done hq
    | step _ hf hp _ ih => exact .step hf hp ih
  · intro h
    induction h with
    | done hq => exact .done id hq
    | step hf hp _ ih => exact .step id hf hp ih

theorem pre_toU {S : FSys α} {Q X : α → Prop} {a : α} : S.toU.Pre Q X a ↔ S.Pre Q X a :=
  ⟨fun h => h.2, fun h => ⟨id, h⟩⟩

theorem lwp_toU {S : FSys α} {Q : α → Prop} {a : α} : S.toU.Lwp Q a ↔ S.Lwp Q a :=
  ⟨fun ⟨I, hI, hc⟩ => ⟨I, hI, fun b hb => pre_toU.1 (hc b hb)⟩,
    fun ⟨I, hI, hc⟩ => ⟨I, hI, fun b hb => pre_toU.2 (hc b hb)⟩⟩

theorem twp_erase {S : USys α} {Q : α → Prop} {a : α} :
    S.Twp Q a ↔ S.erase.Twp (fun b => Q b ∧ ¬ S.ub b) a := by
  constructor
  · intro h
    induction h with
    | done hu hq => exact .done ⟨hq, hu⟩
    | step hu hf hp _ ih => exact .step (fun h => h.elim hf hu) hp ih
  · intro h
    induction h with
    | done hq => exact .done hq.2 hq.1
    | step hf hp _ ih => exact .step (fun h => hf (.inr h)) (fun h => hf (.inl h)) hp ih

theorem pre_erase {S : USys α} {Q X : α → Prop} {a : α} :
    S.Pre Q X a ↔ S.erase.Pre (fun b => Q b ∧ ¬ S.ub b) X a := by
  constructor
  · rintro ⟨hu, hq | ⟨hf, hp, hs⟩⟩
    · exact .inl ⟨hq, hu⟩
    · exact .inr ⟨fun h => h.elim hf hu, hp, hs⟩
  · rintro (⟨hq, hu⟩ | ⟨hf, hp, hs⟩)
    · exact ⟨hu, .inl hq⟩
    · exact ⟨fun h => hf (.inr h), .inr ⟨fun h => hf (.inl h), hp, hs⟩⟩

theorem lwp_erase {S : USys α} {Q : α → Prop} {a : α} :
    S.Lwp Q a ↔ S.erase.Lwp (fun b => Q b ∧ ¬ S.ub b) a :=
  ⟨fun ⟨I, hI, hc⟩ => ⟨I, hI, fun b hb => pre_erase.1 (hc b hb)⟩,
    fun ⟨I, hI, hc⟩ => ⟨I, hI, fun b hb => pre_erase.2 (hc b hb)⟩⟩

theorem twp_smust {S : FSys α} {Q : α → Prop} {a : α} (h : S.Twp Q a) :
    SMust S.step S.fault Q a := by
  induction h with
  | done hq => exact .done hq
  | step hf _ _ ih => exact .step hf ih

theorem smust_twp {S : FSys α} {Q : α → Prop} {a : α} (h : SMust S.step S.fault Q a)
    (hp : ∀ b, S.Reach a b → ¬ Q b → ¬ S.fault b → S.Prog b) : S.Twp Q a := by
  induction h with
  | done hq => exact .done hq
  | @step a hf _ ih =>
    by_cases hq : Q a
    · exact .done hq
    · exact .step hf (hp a .refl hq hf) fun b hb => ih b hb fun c hc => hp c (.head hb hc)

theorem twp_pullback {S : USys α} {T : USys β} (h : USys.Hom S T) (hl : h.Lock)
    {QS : α → Prop} {QT : β → Prop} (hp : ∀ {a b}, h.R a b → T.Prog b → S.Prog a)
    (hQ : ∀ {a b}, h.R a b → QT b → QS a) {a : α} {b : β} (ht : T.Twp QT b) (r : h.R a b) :
    S.Twp QS a := by
  induction ht generalizing a with
  | done hu hq => exact .done (fun h' => hu (h.ub r h')) (hQ r hq)
  | step hu hf hpr _ ih =>
    refine .step (fun h' => hu (h.ub r h')) (fun h' => hf (h.fault r h')) (hp r hpr) fun a' ha' => ?_
    obtain ⟨b', hb', r'⟩ := hl r ha'
    exact ih b' hb' r'

theorem lwp_pullback {S : USys α} {T : USys β} (h : USys.Hom S T) (hl : h.Lock)
    {QS : α → Prop} {QT : β → Prop} (hp : ∀ {a b}, h.R a b → T.Prog b → S.Prog a)
    (hQ : ∀ {a b}, h.R a b → QT b → QS a) {a : α} {b : β} (ht : T.Lwp QT b) (r : h.R a b) :
    S.Lwp QS a := by
  refine ⟨fun a => ∃ b, h.R a b ∧ T.Lwp QT b, ⟨b, r, ht⟩, ?_⟩
  rintro a ⟨b, r, hb⟩
  obtain ⟨hu, hq | ⟨hf, hpr, hs⟩⟩ := lwp_iff_pre.1 hb
  · exact ⟨fun h' => hu (h.ub r h'), .inl (hQ r hq)⟩
  · refine ⟨fun h' => hu (h.ub r h'), .inr ⟨fun h' => hf (h.fault r h'), hp r hpr, ?_⟩⟩
    intro a' ha'
    obtain ⟨b', hb', r'⟩ := hl r ha'
    exact ⟨b', r', hs b' hb'⟩

theorem erase_toU {S : FSys α} : S.toU.erase = S := by
  obtain ⟨step, fault⟩ := S
  simp [USys.erase, FSys.toU]

theorem not_twp_stuck {S : FSys α} {Q : α → Prop} {a : α} (hs : ∀ b, ¬ S.step a b)
    (hq : ¬ Q a) : ¬ S.Twp Q a := by
  intro h; cases h with
  | done h => exact hq h
  | step _ hp _ => exact hp.elim fun b hb => hs b hb

theorem safe_iff_erase {S : USys α} {a : α} :
    S.Safe a ↔ ∀ b, S.Reach a b → ¬ S.erase.fault b :=
  ⟨fun h b hb hf => hf.elim (h b hb).1 (h b hb).2, fun h b hb => ⟨fun hf => h b hb (.inl hf),
    fun hu => h b hb (.inr hu)⟩⟩

/-- Erasure of arrows is not surjective: an ordinary arrow may send a UB state to a fault. -/
theorem erase_not_surj :
    ∃ (S T : USys Unit) (f : FSys.Hom S.erase T.erase), ∀ g : USys.Hom S T, g.erase ≠ f := by
  refine ⟨⟨⟨fun _ _ => False, fun _ => False⟩, fun _ => True⟩,
    ⟨⟨fun _ _ => False, fun _ => True⟩, fun _ => False⟩,
    ⟨fun _ _ => True, fun _ (hs : False) => hs.elim, fun _ _ => Or.inl trivial⟩, fun g hg => ?_⟩
  have hR : g.R () () := by
    have : g.erase.R = fun _ _ => True := congrArg FSys.Hom.R hg
    exact this ▸ trivial
  exact g.ub hR trivial

/-- The two systems of the stuttering counterexample. -/
def loopS : USys Unit := ⟨⟨fun _ _ => True, fun _ => False⟩, fun _ => False⟩

def oneT : USys Bool := ⟨⟨fun b b' => b = false ∧ b' = true, fun _ => False⟩, fun _ => False⟩

/-- `loopS` is simulated by `oneT` with stuttering: the loop is matched by no step. -/
def stutterHom : USys.Hom loopS oneT where
  R _ b := b = false
  step {_ b _} r _ := ⟨b, .refl, r⟩
  fault _ hf := hf
  ub _ hu := hu

theorem not_twp_loop (a : Unit) : ¬ loopS.Twp (fun _ => False) a := by
  intro h
  induction h with
  | done _ hq => exact hq
  | step _ _ _ _ ih => exact ih () trivial

theorem twp_one : oneT.Twp (fun b => b = true) false :=
  .step id id ⟨true, rfl, rfl⟩ fun _ hb => .done id hb.2

end

/-! ## Multithreaded processes -/

section
variable {γ : Type} {M : MemSys} {P : PrimTable γ} {base : Base γ}

/-- `MtStep` reads the ISA only at outcomes other than `stop`. -/
theorem mtStep_mono {U : UIsa γ} {s₂ : Nat → U.St → Memory → γ → UOut U.St γ → Prop}
    (h : ∀ t s m g o, o ≠ .stop → U.step t s m g o → s₂ t s m g o)
    {C C' : MtCfg U.St γ M.S} (hs : MtStep U M P base C C') :
    MtStep { U with step := s₂ } M P base C C' := by
  cases hs with
  | user hl ht hr hs hm => exact .user hl ht hr (h _ _ _ _ _ nofun hs) hm
  | lib hl ht hr hy hs => exact .lib hl ht hr hy (h _ _ _ _ _ nofun hs)
  | prim hl ht hr hy hs hp hpre hpost => exact .prim hl ht hr hy (h _ _ _ _ _ nofun hs) hp hpre hpost
  | gettid hl ht hr hy hs => exact .gettid hl ht hr hy (h _ _ _ _ _ nofun hs)
  | setTid hl ht hr hy hs => exact .setTid hl ht hr hy (h _ _ _ _ _ nofun hs)
  | futexBlock hl ht hr hy hs hop hal hw =>
    exact .futexBlock hl ht hr hy (h _ _ _ _ _ nofun hs) hop hal hw
  | futexAgain hl ht hr hy hs hop hal hw hne =>
    exact .futexAgain hl ht hr hy (h _ _ _ _ _ nofun hs) hop hal hw hne
  | futexWake hl ht hr hy hs hop hal hws =>
    exact .futexWake hl ht hr hy (h _ _ _ _ _ nofun hs) hop hal hws
  | spurious hl ht hr => exact .spurious hl ht hr
  | clone hl ht hr hy hs hf hfresh h0 hmax hpt =>
    exact .clone hl ht hr hy (h _ _ _ _ _ nofun hs) hf hfresh h0 hmax hpt
  | exitClear hl ht hr hy hs hct hmap hlive hws =>
    exact .exitClear hl ht hr hy (h _ _ _ _ _ nofun hs) hct hmap hlive hws
  | exitPlain hl ht hr hy hs hnc => exact .exitPlain hl ht hr hy (h _ _ _ _ _ nofun hs) hnc
  | exitGroup hl ht hr hy hs => exact .exitGroup hl ht hr hy (h _ _ _ _ _ nofun hs)
  | base hl ht hr hy hs hn hb => exact .base hl ht hr hy (h _ _ _ _ _ nofun hs) hn hb
  | flush hf => exact .flush hf

theorem mtStep_erase {U : UIsaU γ} {C C' : MtCfg U.St γ M.S} :
    MtStep U.erase M P base C C' ↔ MtStep U.toUIsa M P base C C' := by
  constructor
  · exact mtStep_mono (U := U.erase) (s₂ := U.step) fun _ _ _ _ _ ho hs =>
      hs.resolve_right fun ⟨e, _⟩ => ho e
  · exact mtStep_mono (U := U.toUIsa) fun _ _ _ _ _ _ hs => .inl hs

theorem mtFault_erase {U : UIsaU γ} {C : MtCfg U.St γ M.S} :
    MtFault U.erase M P C ↔ MtFault U.toUIsa M P C ∨ MtUB U M C := by
  constructor
  · rintro ⟨hl, t, r, s, ht, hr, (hs | hs) | ⟨p, args, k, hk, hpre⟩⟩
    · exact .inl ⟨hl, t, r, s, ht, hr, .inl hs⟩
    · obtain ⟨-, ρ, hu⟩ := hs
      exact .inr ⟨t, ρ, hl, r, s, ht, hr, hu⟩
    · refine .inl ⟨hl, t, r, s, ht, hr, .inr ⟨p, args, k, ?_, hpre⟩⟩
      exact hk.resolve_right fun ⟨e, _⟩ => by cases e
  · rintro (⟨hl, t, r, s, ht, hr, hs | ⟨p, args, k, hk, hpre⟩⟩ | ⟨t, ρ, hl, r, s, ht, hr, hu⟩)
    · exact ⟨hl, t, r, s, ht, hr, .inl (.inl hs)⟩
    · exact ⟨hl, t, r, s, ht, hr, .inr ⟨p, args, k, .inl hk, hpre⟩⟩
    · exact ⟨hl, t, r, s, ht, hr, .inl (.inr ⟨rfl, ρ, hu⟩)⟩

theorem mtUSys_erase {U : UIsaU γ} :
    (mtUSys U M P base).erase = mtSys U.erase M P base := by
  have h1 : MtStep U.toUIsa M P base = MtStep U.erase M P base := by
    funext C C'
    exact propext mtStep_erase.symm
  have h2 : (fun C => MtFault U.toUIsa M P C ∨ MtUB U M C) = MtFault U.erase M P := by
    funext C
    exact propext mtFault_erase.symm
  exact congrArg₂ FSys.mk h1 h2

theorem mtUSys_toU {U : UIsa γ} : mtUSys U.toU M P base = (mtSys U M P base).toU := by
  have h : MtUB U.toU M = fun (_ : MtCfg U.St γ M.S) => False := by
    funext C
    exact propext ⟨fun ⟨_, _, _, _, _, _, _, h⟩ => h, False.elim⟩
  exact congrArg (USys.mk (mtSys U M P base)) h

theorem toU_erase {U : UIsa γ} : U.toU.erase = U := by
  obtain ⟨St, step, ended⟩ := U
  simp only [UIsaU.erase, UIsa.toU, UIsa.mk.injEq, heq_eq_eq, true_and, and_true]
  funext t s m g o
  exact propext ⟨fun h => h.elim id fun ⟨_, _, h⟩ => h.elim, .inl⟩

theorem ub_sim {U V : UIsaU γ} {Ok : PlainCond} {N : MemSys} {u : UIsaU.Hom U V}
    {h : MemSys.Hom Ok M N} {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S}
    (hD : CfgRel u.toHom h C D) (hu : MtUB U M C) : MtUB V N D := by
  obtain ⟨t, ρ, ⟨hs, hen⟩, r, s, ht, hr, hub⟩ := hu
  obtain ⟨hth, hms, -, hg, -, hst⟩ := hD
  refine ⟨t, ρ, ⟨hst ▸ hs, ?_⟩, r.map u.f, u.f s, ?_, ?_, ?_⟩
  · show V.ended D.g = none
    rw [hg, u.ended]
    exact hen
  · rw [hth]
    simp [mapTh, ht]
  · simp [TRec.map, hr, TSt.map]
  · rw [h.view hms, hg]
    exact u.ub hub

theorem isUB_toUB {σ : Type} (o : UOutU σ γ) : Silmaril.IsUB o.toUB ↔ o.isUB = true := by
  cases o
  · exact ⟨fun h => (Silmaril.UB.not_isUB_ok _ h).elim, nofun⟩
  · exact ⟨fun _ => rfl, fun _ => Silmaril.UB.isUB_ub⟩

theorem mtStep_congr {σ : Type} {s₁ s₂ : Nat → σ → Memory → γ → UOut σ γ → Prop}
    {e : γ → Option Nat} (h : ∀ t s m g o, s₁ t s m g o ↔ s₂ t s m g o) {C C' : MtCfg σ γ M.S} :
    MtStep ⟨σ, s₁, e⟩ M P base C C' ↔ MtStep ⟨σ, s₂, e⟩ M P base C C' := by
  obtain rfl : s₁ = s₂ := by funext t s m g o; exact propext (h t s m g o)
  rfl

theorem mtReach_congr {σ : Type} {s₁ s₂ : Nat → σ → Memory → γ → UOut σ γ → Prop}
    {e : γ → Option Nat} (h : ∀ t s m g o, s₁ t s m g o ↔ s₂ t s m g o) {C C' : MtCfg σ γ M.S} :
    MtReach ⟨σ, s₁, e⟩ M P base C C' ↔ MtReach ⟨σ, s₂, e⟩ M P base C C' := by
  obtain rfl : s₁ = s₂ := by funext t s m g o; exact propext (h t s m g o)
  rfl

theorem mtFault_congr {σ : Type} {s₁ s₂ : Nat → σ → Memory → γ → UOut σ γ → Prop}
    {e : γ → Option Nat} (h : ∀ t s m g o, s₁ t s m g o ↔ s₂ t s m g o) {C : MtCfg σ γ M.S} :
    MtFault ⟨σ, s₁, e⟩ M P C ↔ MtFault ⟨σ, s₂, e⟩ M P C := by
  obtain rfl : s₁ = s₂ := by funext t s m g o; exact propext (h t s m g o)
  rfl

theorem reach_mt_erase {U : UIsaU γ} :
    MtReach U.erase M P base = MtReach U.toUIsa M P base := by
  have h : MtStep U.erase M P base = MtStep U.toUIsa M P base := by
    funext C C'; exact propext mtStep_erase
  exact congrArg Relation.ReflTransGen h

theorem safe_erase {U : UIsaU γ} {C : MtCfg U.St γ M.S} :
    (mtUSys U M P base).Safe C ↔ ∀ C', MtReach U.erase M P base C C' → ¬ MtFault U.erase M P C' := by
  rw [safe_iff_erase, mtUSys_erase, reach_mt_erase]; rfl

theorem twp_mt_erase {U : UIsaU γ} {Q : MtCfg U.St γ M.S → Prop} {C : MtCfg U.St γ M.S} :
    (mtUSys U M P base).Twp Q C ↔ (mtSys U.erase M P base).Twp (fun D => Q D ∧ ¬ MtUB U M D) C := by
  rw [twp_erase, mtUSys_erase]; rfl

theorem erase_forgets :
    ∃ U V : UIsaU γ, U.erase = V.erase ∧ (∀ t s m g, U.ub t s m g .unsupported) ∧
      ∀ t s m g ρ, ¬ V.ub t s m g ρ := by
  refine ⟨⟨⟨Unit, fun _ _ _ _ _ => False, fun _ => none⟩, fun _ _ _ _ _ => True⟩,
    ⟨⟨Unit, fun _ _ _ _ o => o = .stop, fun _ => none⟩, fun _ _ _ _ _ => False⟩, ?_,
    fun _ _ _ _ => trivial, fun _ _ _ _ _ h => h⟩
  simp only [UIsaU.erase, UIsa.mk.injEq, heq_eq_eq, true_and, and_true]
  funext t s m g o
  simpa using fun _ => ⟨UbReason.unsupported⟩

theorem twp_mt_toU {U : UIsa γ} {Q : MtCfg U.St γ M.S → Prop} {C : MtCfg U.St γ M.S} :
    (mtUSys U.toU M P base).Twp Q C ↔ (mtSys U M P base).Twp Q C := by
  rw [mtUSys_toU]; exact twp_toU

theorem lwp_mt_toU {U : UIsa γ} {Q : MtCfg U.St γ M.S → Prop} {C : MtCfg U.St γ M.S} :
    (mtUSys U.toU M P base).Lwp Q C ↔ (mtSys U M P base).Lwp Q C := by
  rw [mtUSys_toU]; exact lwp_toU

end

end Silmaril.Proofs.Process.Mt.Ub
