module

public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Ports

/-! Recover intermediate interfaces from unrestricted partial or total typings. -/

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)} {A : sig.Ty}

def Inspect (L : LTyR (model N) Γ l) : {k : sig.LTy} →
    RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | _, .fst r, B => ∃ C, Checks L r (.prod B C)
  | _, .snd r, C => ∃ B, Checks L r (.prod B C)
  | _, .pair r s, .prod B C => Checks L r B ∧ Checks L s C
  | _, .slet r s, C => ∃ B, Checks L r B ∧ Checks B s C
  | _, .fix r s, M => ∃ B C, Inc M C ∧ Checks L r B ∧ Checks (.prod B C) s C
  | _, _, _ => True

private theorem Inspect.change (d : Inspect L t M) (h : Inc L K) (f : Inc V M) : Inspect K t V := by
  cases t with
  | stoup | top | lam => trivial
  | fst => obtain ⟨C, a⟩ := d; exact ⟨C, (a.output h).input (f.prod (.id C))⟩
  | snd => obtain ⟨B, a⟩ := d; exact ⟨B, (a.output h).input ((Inc.id B).prod f)⟩
  | pair =>
    cases M; cases V
    exact ⟨(d.1.output h).input (fun γ x => f γ (.inl x)), (d.2.output h).input (fun γ x => f γ (.inr x))⟩
  | slet => obtain ⟨B, a, b⟩ := d; exact ⟨B, a.output h, b.input f⟩
  | fix => obtain ⟨B, C, i, a, b⟩ := d; exact ⟨B, C, f.comp i, a.output h, b⟩

private theorem Inspect.union (a : Inspect L t M) (b : Inspect L t V) : Inspect L t (M.meet V) := by
  cases t with
  | stoup | top | lam => trivial
  | fst | snd =>
    obtain ⟨B, f⟩ := a
    obtain ⟨C, g⟩ := b
    exact ⟨B.meet C, f.union g⟩
  | pair => cases M; cases V; exact ⟨a.1.union b.1, a.2.union b.2⟩
  | slet =>
    obtain ⟨B, d, e⟩ := a
    obtain ⟨C, f, g⟩ := b
    exact ⟨B.meet C, d.union f, e.combine g⟩
  | fix =>
    obtain ⟨B, C, i, d, e⟩ := a
    obtain ⟨F, G, h, f, g⟩ := b
    exact ⟨B.meet F, C.meet G, i.union h, d.union f, e.combine g⟩

private theorem Checks.framed (d : Checks L t M) (F : Assn (model N) Γ) :
    Checks (L.star F) t (M.star F) := by
  unfold Checks Types
  rw [LTyR.set_star, LTyR.set_star]
  exact d.frameLab F

private theorem Inspect.frame (d : Inspect L t M) (F : Assn (model N) Γ) :
    Inspect (L.star F) t (M.star F) := by
  cases t with
  | stoup | top | lam => trivial
  | fst | snd => obtain ⟨B, a⟩ := d; exact ⟨B.star F, a.framed F⟩
  | pair => cases M; exact ⟨d.1.framed F, d.2.framed F⟩
  | slet => obtain ⟨B, a, b⟩ := d; exact ⟨B.star F, a.framed F, b.framed F⟩
  | fix =>
    obtain ⟨B, C, i, a, b⟩ := d
    refine ⟨B.star F, C.star F, ?_, a.framed F, b.framed F⟩
    intro γ x
    rw [LTyR.at_star, LTyR.at_star]
    rintro w ⟨v, f, hv, hf, j⟩
    exact ⟨v, f, i γ x hv, hf, j⟩

variable {X : LTyR (model N) (A :: Γ) k}
private theorem exists_wk (B : LTyR (model N) (A :: Γ) k) : Inc B B.ex.wk := by
  rintro ⟨γ, y⟩ x w h
  rw [LTyR.at_wk, LTyR.at_ex]
  exact ⟨y, h⟩

private theorem set_ex (B : LTyR (model N) (A :: Γ) k) : (B.set .none).ex = B.ex.set .none := by
  induction B <;> simp only [LTyR.set, LTyR.ex, *]

private theorem Checks.hide (d : Checks L.wk t.wk X) : Checks L t X.ex := by
  unfold Checks Types at *
  rw [← set_ex]
  apply Der.exLab
  rw [← Standard.seq_none, LTyR.seq_wk, Standard.seq_none]
  exact d

private theorem Inspect.hide (d : Inspect L.wk t.wk X) : Inspect L t X.ex := by
  cases t with
  | stoup | top | lam => trivial
  | fst | snd =>
    obtain ⟨B, a⟩ := d
    exact ⟨B.ex, a.hide⟩
  | pair => cases X; exact ⟨d.1.hide, d.2.hide⟩
  | slet =>
    obtain ⟨B, a, b⟩ := d
    exact ⟨B.ex, a.hide, (b.output (exists_wk B)).hide⟩
  | fix =>
    obtain ⟨B, C, i, a, b⟩ := d
    refine ⟨B.ex, C.ex, ?_, a.hide, Checks.hide (L := .prod B.ex C.ex) (b.output (exists_wk (.prod B C)))⟩
    intro γ x
    rw [LTyR.at_ex, LTyR.at_ex]
    rintro w ⟨y, h⟩
    exact ⟨y, i (γ, y) x h⟩

private def Ports : Site.J N → Prop
  | .lab _ L t M => Inspect L t M
  | _ => True

private theorem operands {z : Site.J N} (d : Proven z) : Ports z := by
  induction d <;> try exact trivial
  case fst d _ | snd d _ => exact ⟨_, Checks.of_der d⟩
  case pair a b _ _ => exact ⟨Checks.of_der a, Checks.of_der b⟩
  case sletLab a b _ _ => exact ⟨_, Checks.of_der a, Checks.of_der b⟩
  case fix a b _ _ => exact ⟨_, _, .id _, Checks.of_der a, Checks.of_der b⟩
  case fixTotal K M s t ρ hρ _ a b _ _ =>
    have i : Inc (M.lower ρ hρ) M.ex.wk := by
      rintro ⟨γ, n⟩ x
      rw [LTyR.at_lower, LTyR.at_wk, LTyR.at_ex]
      rintro w ⟨v, _, h⟩
      exact ⟨v, h⟩
    exact ⟨K, M.ex, .id _, Checks.of_der a,
      Checks.hide (L := .prod K M.ex) ((Checks.of_der b).output ((Inc.id _).prod i))⟩
  case narrowLab h a => exact Inspect.change a h.sound.1 (.id _)
  case subLab h a => exact Inspect.change a (.id _) h.sound.1
  case meet a b => exact Inspect.union a b
  case exLab a => exact Inspect.hide a
  case frameLab F a => exact Inspect.frame a F
  case forgetLab a => exact a
  case thenLab φ a =>
    apply Inspect.change a <;> intro γ x <;> rw [LTyR.at_seq]
  case eqEffectLab h _ _ a _ _ =>
    apply Inspect.change a (.id _)
    intro γ x
    have i := congrArg (fun Z => Z.at γ x) h
    rw [LTyR.at_set, LTyR.at_set] at i
    exact i.ge

theorem Checks.inspect (d : Checks L t M) : Inspect L t M :=
  Inspect.change (operands d) (fun γ x => by rw [LTyR.at_set]) (fun γ x => by rw [LTyR.at_set])

end SSA.WitnessCuts.Proofs
