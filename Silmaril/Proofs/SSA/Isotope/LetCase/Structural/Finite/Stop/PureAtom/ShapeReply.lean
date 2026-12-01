module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Defs

/-! # Requests with replies of any finite shape

A reply of any type is inspected through its outer shapes (`Shape`): a sum
chooses a branch, a product combines, unit has one shape, empty has none,
and an atom is one slot. `s.open Δ t` substitutes the shape's value, built
from fresh atom slots, for the reply slot of `t`; so a program that inspects
the reply at any depth, and also uses or rebuilds the whole reply, becomes
at each shape a program over atom slots.

- `mrun_rename`: renaming reads the environment through the index map, in
  any instruction model.
- `mrun_open_pull`: in an admissible choice model, running a shape's opening
  runs the body at the environment read back through the shape, extended by
  the shape's value.
- `shape_cancel`: two requests with the same pending head and equal runs give
  equal runs of the openings of their continuations, at every environment
  of every shape: the request is cancelled at the reply that is the shape's
  value there.
- `shape_iff`: completeness for two programs `r ← g(a); t` and
  `r ← g'(a'); u` whose openings at every reply shape are in the fragment.
  The heads are aligned by their pending request; each shape is compared by
  `ClosureProofs.main` at the shape's context; the continuations are
  reassembled by shape extensionality (`shape_ext_at`). With no reply shape,
  the continuations collapse and the request stays.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReplyProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Runs

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem extend_agreement [HasTy Φ (Ty α)] {n m : Nat} {β : BoundCtx (Ty α) n}
    {δ : BoundCtx (Ty α) m} (ren : BoundCtx.Renaming β δ) {src : BoundEnv (CVal α Φ) β}
    {tgt : BoundEnv (CVal α Φ) δ}
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) {A : Ty α} (a : CVal α Φ A) :
    ∀ i, HEq ((tgt.snoc a) ((ren.up A).toFun i)) ((src.snoc a) i) :=
  Fin.cases HEq.rfl (fun i => agree i)

omit [HasEff Φ ε] in
/-- Renaming reads the environment through the index map, in any model. -/
theorem mrun_rename {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}
    {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (src : BoundEnv (CVal α Φ) β) (tgt : BoundEnv (CVal α Φ) δ)
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) :
    mrun M (d.rename ren) tgt = mrun M d src := by
  induction d generalizing m with
  | fv | unit => rfl
  | @bv n β i =>
    rw [Derivation.rename]
    have typed : δ.get (ren.toFun i) = β.get i := ren.typed i
    have interpret : ∀ {B} (h : δ.get (ren.toFun i) = B),
        mrun M (h ▸ (.bv : Derivation Φ Γ₀ δ (.bv (ren.toFun i)) _) :
          Derivation Φ Γ₀ δ (.bv (ren.toFun i)) B) tgt =
        pure (cast (congrArg (CVal α Φ) h) (tgt (ren.toFun i))) := by
      intro B h
      cases h
      rfl
    exact (interpret typed).trans (congrArg pure (eq_of_heq ((cast_heq _ _).trans (agree i))))
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [mrun] at ih ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, ih ren src tgt agree]
  | pair _ _ left right =>
    simp only [mrun] at left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, left ren src tgt agree,
      right ren src tgt agree]
  | let₁ _ _ producer body =>
    simp only [mrun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement ren agree value)
  | let₂ _ _ producer body =>
    simp only [mrun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement _ (extend_agreement ren agree _) _)
  | case _ _ _ scrutinee left right =>
    simp only [mrun] at scrutinee left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, scrutinee ren src tgt agree]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Φ) _ _ value with
    | inl a => exact left _ _ _ (extend_agreement ren agree a)
    | inr b => exact right _ _ _ (extend_agreement ren agree b)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem cpull_up_snoc [HasTy Φ (Ty α)] {n m : Nat} {β : BoundCtx (Ty α) n}
    {δ : BoundCtx (Ty α) m} (W : BoundCtx.Renaming β δ) (X : Ty α) (ρ : BoundEnv (CVal α Φ) δ)
    (y : CVal α Φ X) : cpullEnv (W.up X) (ρ.snoc y) = (cpullEnv W ρ).snoc y :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- Running a shape's opening, in an admissible choice model at a separated
environment, runs the body at the environment read back through the shape,
extended by the shape's value. -/
theorem mrun_open_pull {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {n : Nat}
    {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Φ (n + 1)} (dk : Derivation Φ Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Φ) (s.extend Δ).2) (sep : Separated ρ) :
    mrun (choiceModel pe ch) dopen ρ = mrun (choiceModel pe ch) dk
      ((cpullEnv (s.weaken Δ) ρ).snoc ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ)).eval ρ)) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have beta := Equiv.letBeta (pureEff := pe) (Bool.BoolProofs.symbol_pure (s.symbol Δ))
    (symbol_typed (s.symbol Δ)) (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [ReplyQueryProofs.choiceRuns_of_abortEquiv dopen
    (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R))) (Refinement.equiv beta.symm)
    ch htot ρ sep]
  change (mrun _ (s.symbol Δ).derivation ρ >>= fun y =>
    mrun _ (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [SumPayloadProofs.mrun_symbol (pe := pe), pure_bind, ← cpull_up_snoc]
  exact mrun_rename dk _ _ _ (fun _ => (cast_heq _ _).symm)

/-- **Shape cancellation.** Equal runs of two requests with the same
effectful head give equal runs of the openings of their continuations at
every separated environment of every reply shape: the pending request is
cancelled at the reply that is the shape's value there. -/
theorem shape_cancel {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {n : Nat}
    {Δ : BoundCtx (Ty α) n} {g : Φ} (hg : ¬ IsPure pe g) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    {t u : Tm Empty Φ (n + 1)} {D : Ty α}
    (dt : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) t D)
    (du : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) u D)
    (s : Shape (instrTrg (τ := Ty α) g))
    (dot : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ t) D)
    (dou : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ u) D)
    (ρ : BoundEnv (CVal α Φ) (s.extend Δ).2) (sep : Separated ρ)
    (h : mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) dt) (cpullEnv (s.weaken Δ) ρ) =
      mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) du) (cpullEnv (s.weaken Δ) ρ)) :
    mrun (choiceModel pe ch) dot ρ = mrun (choiceModel pe ch) dou ρ := by
  rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at h
  rw [mrun_open_pull htot s dt dot ρ sep, mrun_open_pull htot s du dou ρ sep]
  exact ReplyQueryProofs.pending_cancel h _

end Runs

/-- **Completeness for shape requests.** Two programs that each send one
effectful request and continue over the whole reply, whose continuations at
every reply shape are in the fragment, are validly equal only if natively
equal. The continuations may inspect the reply at any depth, key tests and
argue later requests with its atoms, and also use or rebuild the whole
reply. -/
theorem shape_iff (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {Δ : BoundCtx (Ty α) d}
    {C : Ty α} (g g' : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (a' : Symbol Δ (instrSrc (τ := Ty α) g')) {t u : Tm Empty Φ (d + 1)}
    (dt : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) t C)
    (du : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g')) u C)
    (hg : ¬ IsPure pe g) (hg' : ¬ IsPure pe g')
    (ht : ∀ s : Shape (instrTrg (τ := Ty α) g), Frag pe (s.extend Δ).2 (s.open Δ t))
    (hu : ∀ s : Shape (instrTrg (τ := Ty α) g'), Frag pe (s.extend Δ).2 (s.open Δ u)) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) t) (.let₁ (.op g' a'.term) u) C ↔
      ValidAt pe (.let₁ (.op (f := g) a.derivation) dt) (.let₁ (.op (f := g') a'.derivation) du) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have runs : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Δ,
      mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) dt) ρ =
        mrun (choiceModel pe ch) (.let₁ (.op (f := g') a'.derivation) du) ρ :=
    fun ch htot ρ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Δ with ⟨ρ, sep⟩ | hdead
  · have run := runs _ (ClosureProofs.left_total hps) ρ
    rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg'] at run
    obtain ⟨hgg, hx⟩ := ClosureProofs.heads run
    subst hgg
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
    subst ha
    refine Refinement.let₁ (Refinement.refl
      (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ Δ _ _).toHasType) ?_
    refine MixedProofs.shape_ext_at _ dt.toHasType du.toHasType (fun s => ?_)
    have tt := s.open_typed dt.toHasType
    have tu := s.open_typed du.toHasType
    let dot : Derivation Φ Γ₀ _ _ C := Classical.choice (Derivation.ofHasType tt)
    let dou : Derivation Φ Γ₀ _ _ C := Classical.choice (Derivation.ofHasType tu)
    obtain ⟨T, F, ET, oT, rT⟩ := FragProofs.compile (ht s) tt
    obtain ⟨U, G, EU, oU, rU⟩ := FragProofs.compile (hu s) tu
    have core := ClosureProofs.main hps _ _ ClosureProofs.PCtx.root T F U G rfl rfl trivial trivial
      oT oU rT rU (fun ch htot ρ' sep' _ =>
        (ReplyQueryProofs.choiceRuns_of_abortEquiv (T.derivation F) dot (.equiv ET.symm) ch htot ρ'
          sep').trans ((shape_cancel htot hg a dt du s dot dou ρ' sep'
            (runs ch htot (cpullEnv (s.weaken Δ) ρ'))).trans
          (ReplyQueryProofs.choiceRuns_of_abortEquiv dou (U.derivation G) (.equiv EU) ch htot ρ'
            sep')))
    have N : AbortEquiv pe Γ₀ _ _ _ C := .equiv ET
    have N' : AbortEquiv pe Γ₀ _ _ _ C := .equiv EU.symm
    exact N.trans (core.trans N')
  · exact DeadReplyProofs.dead_collapse hdead (.let₁ (.op (f := g) a.derivation) dt)
      (.let₁ (.op (f := g') a'.derivation) du)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReplyProofs
