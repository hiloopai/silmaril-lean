module

public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Prefix

/-! Invert a replacement statement from any typing. Hidden witnesses need
only be opened where they already occur in the given derivation. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Escape RecordSaturation SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {t : RTm (model N) Γ l (.lab (.arr A))} {c : RTm (model N) Γ (.arr A) .reg}
  {r : RTm (model N) Γ l .reg} {P R F : Assn (model N) Γ} {i : Nat}
  {L : LTyR (model N) Γ l} {m : Mode} {ε : Fx}

private def Extract : Site.J N → Prop
  | .reg _ _ r P _ => ∀ {A} i (t : RTm _ _ _ (.lab (.arr A))) c, Spell i t c r → Joined t c r P
  | _ => True

private theorem extract {j : Site.J N} (h : Proven j) : Extract j := by
  have orig := h
  induction h
  all_goals try exact trivial
  all_goals intro A i t c b
  case bot => exact ⟨empty t c, .botEq _ _⟩
  case conseq d hp ih => exact (ih d i t c b).restrict hp
  case frameReg d F ih => exact (ih d i t c b).frame F
  case roInv d _ G F _ ih => exact ((ih d i t c b).restrict (R := Assn.and _ G) (fun _ _ h => h.1)).frame F
  case exReg d ih => exact Joined.hide (ih d i _ _ (under b))
  case or a d f g =>
    obtain ⟨u, v⟩ := f a i t c b
    obtain ⟨x, y⟩ := g d i t c b
    exact ⟨union u x, .orEq v y⟩
  case eqEffectReg ih _ _ => exact ih (by assumption) i t c b
  all_goals try {rename_i ih; exact ih (by assumption) i t c b}
  all_goals cases b
  all_goals try exact Joined.jump _ (by assumption) orig
  case exhale.release b x hd d ih => exact Joined.release x hd (ih d _ _ _ b)
  case inhale.receive d ih _ b => exact Joined.receive (ih d _ _ _ b)
  case inhaleTotal.receive d ih _ b => exact Joined.receive (ih d _ _ _ b)
  case new.fresh d ih _ b => exact Joined.fresh (ih d _ _ _ b)
  case refillTotal.release b => cases b
  case newInhaleTotal.fresh d ih _ b =>
    cases b with
    | receive _ b =>
      refine Joined.fresh (Joined.receive ((ih d _ _ _ b).restrict ?_))
      rintro δ w ⟨p, q, hp, ⟨hq, hf⟩, j⟩
      exact ⟨⟨p, q, hp, hq, j⟩, hf⟩

variable {u : RTm (model N) (A :: Γ) l .reg} {Q : Assn (model N) (A :: Addr :: Γ)}
  {K : LTyR (model N) Γ (.arr A)} {n : Mode} {δ : Fx}

theorem statement (d : Proven (.reg m L (Standard.statement P Q u) R ε)) :
    Split (.lam u) (RTm.specTm P Q) R ∧
      Proven (.eqReg (exits (model N) Γ l) (.slet (.lam u) (RTm.specTm P Q)) (Standard.statement P Q u) R) := by
  have h := extract d _ _ _ (written P Q u)
  exact ⟨h.1, h.bind⟩

theorem compare (a : Proven (.reg m L (.slet (.lam u) c) R ε))
    (b : Proven (.reg n L (Standard.statement P Q u) R δ)) (e : Proven (.eqReg K c (RTm.specTm P Q) R)) :
    Proven (.eqReg L (.slet (.lam u) c) (Standard.statement P Q u) R) := by
  obtain ⟨h, q⟩ := statement b
  exact ChangeExits.region a b ((compose (split a) h e).transReg q)

end SSA.BasePreservation.ProducerTest.Proofs
