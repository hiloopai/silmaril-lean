module

public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Split

/-! Invert either kind of call at unrestricted exits. Compare two producers
at the union of the interfaces, then recover the original exit. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Escape RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {t : RTm (model N) Γ l (.lab (.arr A))} {c v : RTm (model N) Γ (.arr A) .reg}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ (.arr A)}
  {m n : Mode} {ε δ : Fx}

private inductive Call (t : RTm (model N) Γ l (.lab (.arr A))) :
    RTm (model N) Γ (.arr A) .reg → RTm (model N) Γ l .reg → Prop
  | bind (c : _) : Call t c (.slet t c)
  | jump (x : _) : Call t (.app .stoup x) (.app t x)

private theorem under {r : RTm (model N) Γ l .reg} (b : Call t c r) : Call (t.wk (A := B)) c.wk r.wk := by
  cases b with
  | bind => exact .bind _
  | jump => exact .jump _

private def Cuts : Site.J N → Prop
  | .reg _ _ r P _ => ∀ {A} (t : RTm _ _ _ (.lab (.arr A))) c, Call t c r → Split t c P
  | _ => True

private theorem cuts {j : Site.J N} (h : Proven j) : Cuts j := by
  induction h
  all_goals try exact trivial
  all_goals intro A t c b
  case bot => exact empty t c
  case conseq hp ih => exact restrict (ih t c b) hp
  case frameReg F ih => exact extend (ih t c b) F
  case roInv _ G F _ ih => exact extend (restrict (Q := Assn.and _ G) (ih t c b) (fun _ _ h => h.1)) F
  case exReg ih => exact hide (ih _ _ (under b))
  case or i j => exact union (i t c b) (j t c b)
  case eqEffectReg ih _ _ => exact ih t c b
  all_goals try {rename_i ih; exact ih t c b}
  all_goals cases b
  case app.jump h x hv _ => exact separate h (.app .stoup x hv)
  case sletReg.bind => exact separate (by assumption) (by assumption)

theorem split (h : Proven (.reg m L (.slet t c) P ε)) : Split t c P :=
  cuts h t c (.bind c)

theorem jump (x : Tm sig .pure Γ A) (h : Proven (.reg m L (.app t x) P ε)) : Split t (.app .stoup x) P :=
  cuts h t _ (.jump x)

theorem compose (a : Split t c P) (b : Split t v P) (e : Proven (.eqReg K c v P)) :
    Proven (.eqReg (exits (model N) Γ l) (.slet t c) (.slet t v) P) := by
  obtain ⟨_, d, p, q⟩ := both a b
  exact .congSletReg (.reflLab d) (ChangeExits.region p q e)

theorem bind (a : Proven (.reg m L (.slet t c) P ε)) (b : Proven (.reg n L (.slet t v) P δ))
    (e : Proven (.eqReg K c v P)) : Proven (.eqReg L (.slet t c) (.slet t v) P) :=
  ChangeExits.region a b (compose (split a) (split b) e)

end SSA.BasePreservation.ProducerTest.Proofs
