module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Reflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Named
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Defs

/-! # Mixed reflection at every bound context

The non-atom slots are eliminated one at a time. Exchange a non-atom slot to the
newest position, split it by shape extensionality at the current purity test,
and read the code-model environment back across the renaming and the shape
opening. Each step lowers the number of non-atom slots; atomic contexts are the
base case.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs

open LocallyNameless (AbortEquiv Derivation Equiv Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open PureAtomProofs (free_pure)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

/-- Read a target environment back along a renaming. -/
@[expose] def cpullEnv {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (CVal α Φ) δ) : BoundEnv (CVal α Φ) β :=
  fun i => cast (congrArg (CVal α Φ) (ren.typed i)) (tgt (ren.toFun i))

theorem crun_rename_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (CVal α Φ) δ) :
    crun pe (d.rename ren) tgt = crun pe d (cpullEnv ren tgt) :=
  crun_rename d ren _ tgt (fun _ => (cast_heq _ _).symm)

/-- Running a shape's opening at any environment runs the body at the
environment read back through the shape, extended by the shape's value. -/
theorem crun_open_pull (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Φ (n + 1)} (dk : Derivation Φ Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Φ) (s.extend Δ).2) :
    crun pe dopen ρ = crun pe dk (cpullEnv ((s.weaken Δ).up R)
      (ρ.snoc ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ)).eval ρ))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have spure : LocallyNameless.Pure pe ((s.symbol Δ).term : Tm Empty Φ _) := by
    have := free_pure (Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ))
    rwa [ofSymbol_term] at this
  have beta := Equiv.letBeta spure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [crun_of_abortEquiv hpa dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (crun pe (s.symbol Δ).derivation ρ >>= fun y =>
    crun pe (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [crun_symbol, pure_bind]
  exact crun_rename_pull dk _ _

/-- Repaired equality at purity test `pe` is reflected along the exchange of a
slot to the newest position. -/
private theorem unexchange {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} (k : Fin (n + 1))
    {t u : Tm Empty Φ (n + 1)} {A : Ty α}
    (h : AbortEquiv pe Γ₀ ((removeSlot Γ k).snoc (Γ.get k))
      (t.rename (exchange Γ k).toFun) (u.rename (exchange Γ k).toFun) A) :
    AbortEquiv pe Γ₀ Γ t u A := by
  have back := abortEquiv_rename_at h (exchangeInv Γ k)
  have id_t : (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)
  have id_u : (u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = u := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) u).trans (Tm.rename_id u)
  rwa [id_t, id_u] at back

private theorem reflect_count (hpa : PureProduct (α := α) (Φ := Φ) pe) :
    ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A),
      (∀ ρ : BoundEnv (CVal α Φ) Γ, crun pe d ρ = crun pe e ρ) → AbortEquiv pe Γ₀ Γ t u A := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc t u A d e eq
    by_cases zero : c = 0
    · exact abortEquiv_of_crun hpa (atomic_of_nonAtoms (hc.trans zero)) d e (eq _)
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply unexchange k
        apply shape_ext_at _ (d.rename (exchange _ k)).toHasType (e.rename (exchange _ k)).toHasType
        intro s
        obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed (d.rename (exchange _ k)).toHasType)
        obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed (e.rename (exchange _ k)).toHasType)
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dopen eopen ?_
        · rw [nonAtoms_extend]
          omega
        · intro ρ
          rw [crun_open_pull hpa s _ dopen, crun_open_pull hpa s _ eopen, crun_rename_pull,
            crun_rename_pull, eq]

/-- Equal code-model runs at every input reflect at every bound context. -/
theorem abortEquiv_of_crun_general (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (eq : ∀ ρ : BoundEnv (CVal α Φ) Γ, crun pe d ρ = crun pe e ρ) : AbortEquiv pe Γ₀ Γ t u A :=
  reflect_count hpa _ rfl d e eq

/-- Completeness with declared-pure atom results, at every bound context. -/
theorem abortEquiv_iff_validAt_general (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    AbortEquiv pe Γ₀ Γ t u A ↔ ValidAt pe d e :=
  ⟨validAt_of_abortEquiv d e,
    fun h => abortEquiv_of_crun_general hpa d e (PureAtomProofs.crun_of_validAt hpa h)⟩

section Named

open CategoryTheory
open LocallyNameless (HasType)
open LetIter.Semantics.Categorical (denote_abortEquiv_of_coherent_shared_tensor)
open LetIter.Semantics.Categorical.Syntactic
  (RepairedNamedLocallySmallValidity RepairedLocallySmallValidity
    abortEquiv_iff_repairedLocallySmallValidity)
open LetIter.Semantics.Categorical.Syntactic.NamedContext
  (closeDerivation denote_eq_iff_closed typingCoherent_named_of_closing
    typingCoherent_empty_of_named)

universe w

variable {ν : Type w} [DecidableEq ν] {Γ : Ctx ν (Ty α)}

/-- Named and closed repaired LetIter validity agree at any purity test. -/
theorem named_iff_closed_at {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : LetIter.LocallyNameless.Tm ν Φ n} {A : Ty α}
    (da : LetIter.LocallyNameless.Derivation Φ Γ β a A)
    (db : LetIter.LocallyNameless.Derivation Φ Γ β b A) :
    RepairedNamedLocallySmallValidity pe da db ↔
      RepairedLocallySmallValidity pe (closeDerivation da) (closeDerivation db) := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
    exact (denote_eq_iff_closed J M da db).mp
      (h J M (typingCoherent_named_of_closing J M coherent) shared pureInstr)
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
    exact (denote_eq_iff_closed J M da db).mpr
      (h J M (typingCoherent_empty_of_named J M coherent) shared pureInstr)

/-- Native repaired equations at a named context are sound for named validity. -/
theorem namedValidAt_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n}
    {A : Ty α} (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A)
    (h : AbortEquiv pe Γ β t u A) : NamedValidAt pe d e := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
  exact denote_abortEquiv_of_coherent_shared_tensor J M coherent shared pureInstr
    h.toLetIter (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)

/-- With declared-pure atom results, named validity at `pe` is the ambient
relation at `pe`. -/
theorem namedValidAt_iff_ambientAt (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n} {A : Ty α}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) :
    NamedValidAt pe d e ↔ AmbientAt pe Γ β t u A := by
  obtain ⟨dc⟩ := Derivation.ofHasType (Named.NamedProofs.closeHasType d.toHasType)
  obtain ⟨ec⟩ := Derivation.ofHasType (Named.NamedProofs.closeHasType e.toHasType)
  unfold NamedValidAt AmbientAt
  rw [named_iff_closed_at, ← abortEquiv_iff_repairedLocallySmallValidity,
    ← Named.NamedProofs.embed_closeTm, ← Named.NamedProofs.embed_closeTm,
    abortEquiv_iff_repairedLocallySmallValidity pe (Morphism.CaseIter.derivation dc)
      (Morphism.CaseIter.derivation ec)]
  exact (abortEquiv_iff_validAt_general hpa dc ec).symm

end Named

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs
