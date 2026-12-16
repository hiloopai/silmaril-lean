module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (History clean detects record)

variable {A : Interface.{0, 0}} {T Q F : Type}

-- Isolate one command and its dependent reply when applying the public
-- factorization theorem. Event equality alone need not identify a command.
theorem sc_handle {t : T} {c r e s u} (obs : Observes t c r e) (hs : SCStep s e u) :
    Control.sc t c r e s u := by
  let P : Program x86Interface T Unit := ⟨fun _ _ _ => False,
    fun _ _ d v _ => (⟨d, v⟩ : Sigma x86Interface.Reply) = ⟨c, r⟩⟩
  have thread : e.thread = t := by cases obs <;> rfl
  obtain ⟨d, v, eq, hh⟩ := (sc_factors P ((), s) (.effect t e) ((), u)).mpr
    ⟨⟨c, r, rfl, obs⟩, thread, hs⟩
  have : d = c := congrArg Sigma.fst eq
  subst d
  have : v = r := eq_of_heq (Sigma.mk.inj eq).2
  subst v
  exact hh

variable [DecidableEq T] {M N : Profile A T F} {sync : Edges T F}
    {P : Program (Extension.sum x86Interface A) T Q} {q : Q} {m : Mem}

@[expose] def advance (sync : Edges T F) (h : History T) (e : F) : History T :=
  match sync e with
  | none => h
  | some (t, op) => record h (.sync t op)

private theorem clean_right (e : F) (h : History T) (es : List (XEvent T ⊕ F)) :
    clean .conflict h (actions sync (.inr e :: es)) =
      clean .conflict (advance sync h e) (actions sync es) := by
  cases he : sync e with
  | none => simp [actions, advance, he]
  | some x => cases x; simp [actions, advance, he, clean, detects]

-- All three RA profiles lack independent propagation. State projection
-- preserves every tick of a clean schedule, including both kinds of offer.
theorem replay_clean (π : M.model.base.State → N.model.base.State)
    (Inv : History T → M.model.base.State → Prop)
    (init : π (M.initial m) = N.initial m) (inv : Inv [] (M.initial m))
    (ready : ∀ t s, M.enabled t s → N.enabled t (π s))
    (done : ∀ s u, M.final s u → N.final (π s) u)
    (env : ∀ s v, ¬ M.model.base.env s v)
    (mem : ∀ {a t c r b e s v h}, P.issue a t (.inl c) r b → M.model.base.handle t c r e s v →
      Inv h s → detects .conflict h (.mem e) = false →
      N.model.base.handle t c r e (π s) (π v) ∧ Inv (record h (.mem e)) v)
    (extra : ∀ {a t c r b f s v h}, P.issue a t (.inr c) r b → M.model.extra t c r f s v →
      Inv h s → N.model.extra t c r f (π s) (π v) ∧ Inv (advance sync h f) v) :
    Replay M N sync .conflict P q m := by
  have lift {x zs y} (path : (run M P).MTr x zs y) (h : History T)
      (hx : Inv h x.2) (ok : clean .conflict h (actions sync (Visible.events zs)) = true) :
      (run N P).MTr (x.1, π x.2) zs (y.1, π y.2) := by
    induction path generalizing h with
    | refl => exact .refl
    | @stepL x z v zs y hz _ ih =>
      cases z with
      | env => exact (env _ _ hz.1.2).elim
      | silent t =>
        exact .stepL ⟨⟨hz.1.1, congrArg π hz.1.2⟩, ready t _ hz.2⟩ (ih h (hz.1.2 ▸ hx) ok)
      | effect t e =>
        obtain ⟨c, r, issue, step⟩ := hz.1
        cases c <;> cases e
        case inl.inr | inr.inl => exact step.elim
        case inl.inl c e =>
          change clean .conflict h (.mem e :: actions sync (Visible.events zs)) = true at ok
          simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at ok
          obtain ⟨next, hv⟩ := mem issue step hx ok.1
          refine .stepL ?_ (ih _ hv ok.2)
          exact ⟨⟨.inl c, r, issue, next⟩, trivial⟩
        case inr.inr c e =>
          change clean .conflict h (actions sync (.inr e :: Visible.events zs)) = true at ok
          rw [clean_right] at ok
          obtain ⟨next, hv⟩ := extra issue step hx
          refine .stepL ?_ (ih _ hv ok)
          exact ⟨⟨.inr c, r, issue, next⟩, trivial⟩
  rintro _ _ s ⟨zs, path, rfl⟩ ok
  rw [← init]
  exact ⟨π s, ⟨zs, lift path [] inv ok, rfl⟩, fun t => ready t s, done s⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs
