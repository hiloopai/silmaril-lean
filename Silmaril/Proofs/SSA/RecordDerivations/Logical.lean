module

public import Silmaril.Proofs.SSA.RecordDerivations.Call

/-!
The pointwise relation keeps opaque reflexive handlers as syntax.
A body comparison is needed only at leaves that actually differ.
-/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BaseStructure BasePreservation.Escape RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k} {t u v : RTm (model N) Γ l (.lab k)}

def Rel : {k : sig.LTy} → LTyR (model N) Γ k →
    RTm (model N) Γ l (.lab k) → RTm (model N) Γ l (.lab k) → Prop
  | _, .top, _, _ => True
  | _, .prod B C, t, u => Rel B (.fst t) (.fst u) ∧ Rel C (.snd t) (.snd u)
  | _, .arr A P _, t, u => norm t = norm u ∨
      Proven (.eqReg (exits (model N) (A :: Γ) l) (run (norm t)) (run (norm u)) P)

theorem permit (L : LTyR (model N) Γ l) : SubD (exits (model N) Γ l) L := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ _ => trivial) (Fx.one_le _)
  | prod _ _ a b => exact .prod a b

theorem permits_wk (A : sig.Ty) :
    (exits (model N) Γ l).wk (A := A) = exits (model N) (A :: Γ) l := by
  induction l with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem equal_norm (h : norm t = norm u) : Rel M t u := by
  induction M with
  | top => trivial
  | arr => exact .inl h
  | prod _ _ a b => exact ⟨a (congrArg first h), b (congrArg second h)⟩

theorem Rel.flip (h : Rel M t u) : Rel M u t := by
  induction M with
  | top => trivial
  | arr => exact h.imp Eq.symm Der.symmReg
  | prod _ _ a b => exact ⟨a h.1, b h.2⟩

theorem Rel.comp (h : Rel M t u) (g : Rel M u v) : Rel M t v := by
  induction M with
  | top => trivial
  | prod _ _ a b => exact ⟨a h.1 g.1, b h.2 g.2⟩
  | arr =>
    rcases h with a | a <;> rcases g with b | b
    · exact .inl (a.trans b)
    · exact .inr (a ▸ b)
    · exact .inr (b ▸ a)
    · exact .inr (a.transReg b)

theorem Rel.adjust (h : Rel M t u) (e : Below V M) : Rel V t u := by
  induction M with
  | top => cases V; trivial
  | prod _ _ a b =>
    cases V
    exact ⟨a h.1 (fun γ x => e γ (.inl x)), b h.2 (fun γ x => e γ (.inr x))⟩
  | arr =>
    cases V
    rcases h with h | h
    · exact .inl h
    · exact .inr (((h.frameEq .top).narrowEq (permit _)).conseqEq (fun ⟨γ, x⟩ => e γ x))

private theorem Rel.convert {s w : RTm (model N) Γ l (.lab k)}
    (a : Rel M t u) (h : norm s = norm t) (g : norm u = norm w) : Rel M s w :=
  (equal_norm h).comp (a.comp (equal_norm g))

private def CheckRel : Site.J N → Prop
  | .eqLab _ t u M => Rel M t u
  | a => Proven a

private theorem step {b : Rule} (ok : RecordRule b)
    (h : Step (specs N) (HeapTypicality.effects N) CheckRel b (.eqLab L t u M)) : Rel M t u := by
  cases h with
  | congFix | fixSim | fixUnique | fixNat | fixDiag | fixBeta | congSletLab | stoupBetaLab =>
    exact ok.elim
  | symmLab d => exact Rel.flip d
  | transLab d e => exact Rel.comp d e
  | reflLab | andBeta1 | andBeta2 => exact equal_norm rfl
  | andEta => cases ‹LTyR _ _ (.prod _ _)›; exact ⟨equal_norm rfl, equal_norm rfl⟩
  | topEta => cases ‹LTyR _ _ .top›; trivial
  | arrEta a _ =>
    cases ‹LTyR _ _ (.arr _)›
    exact .inr ((run_eta a).narrowEq (permit _))
  | congLam a => exact .inr (Der.narrowEq a (permit _))
  | congFst a => exact a.1
  | congSnd a => exact a.2
  | congPair a b =>
    exact ⟨Rel.convert a rfl rfl, Rel.convert b rfl rfl⟩
  | subEq a e => exact Rel.adjust a (below e.sound.1)
  | narrowEqLab a _ => exact a
  | effEqLab a _ e =>
    refine Rel.adjust a (below ?_)
    intro γ x
    have g := congrArg (fun B => B.at γ x) e
    rw [LTyR.at_set, LTyR.at_set] at g
    exact g.ge
  | frameEqLab a F =>
    refine Rel.adjust a ?_
    intro γ x
    rw [LTyR.at_star, close, LTyR.at_star]
    rintro _ ⟨w, f, hw, _, g⟩
    exact ⟨w, f, hw, trivial, g⟩

private theorem logical {a : Site.J N} (d : Outer RecordRule a) : CheckRel a := by
  induction d with
  | lab a | reg a | eqReg a => exact a
  | eqLab ok h _ ih => exact step ok (step_mono ih h)

theorem related (d : Outer RecordRule (.eqLab L t u M)) : Rel M t u := logical d

end SSA.RecordDerivations.Proofs
