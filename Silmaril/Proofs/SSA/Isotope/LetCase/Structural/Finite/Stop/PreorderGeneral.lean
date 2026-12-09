module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PreorderReflect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: soundness, arbitrary contexts and Elgot conservativity for a preorder

- `pre_sound`: the preorder trace model satisfies every axiom
  `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t`, by inclusion of downsets (`oeval_mono`).
- `refine_general_pre`: #8157's reduction from arbitrary to atomic contexts.
  It exchanges a non-atom slot to the newest position and splits it by shapes.
- `orun_le_of_valid`: ordered strong Elgot validity gives inclusion of runs at
  every environment.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open Ordered.Preorder (PSig preModel preTheory)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => PSig K P src trg
local notation "Q" => Ordered.caseTheory (preTheory (K := K) (P := P) (src := src) (trg := trg))
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α (PSig K P src trg)))
local notation "MT" => ofTypeModel (Val α)

theorem pre_coherent :
    letI := ofInstructionModel (Val α) (preModel (K := K) (P := P) (src := src) (trg := trg))
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) preModel

/-- **The preorder trace model satisfies every primitive axiom.** -/
theorem pre_sound :
    letI := ofInstructionModel (Val α) (preModel (K := K) (P := P) (src := src) (trg := trg))
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory preTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (Val α) (preModel (K := K) (P := P) (src := src) (trg := trg))
  intro m γ x y B ⟨a, b, ⟨k, p, q, t, hpq, ha, hb⟩, hx, hy⟩ dx dy
  subst ha hb hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op ⟨k, p⟩ (Morphism.CaseIter.embed t)) B at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [pre_coherent dx (.op dt), pre_coherent dy (.op (f := (⟨k, q⟩ : Σ')) dt)]
    exact traceLaws.comp_mono le_rfl (fun z => oeval_mono hpq z)

theorem orun_rename_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (Val α) δ) :
    orun (d.rename ren) tgt = orun d (pullEnv ren tgt) :=
  orun_rename d ren _ tgt (fun _ => (cast_heq _ _).symm)

theorem orun_open_pull {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (Val α) (s.extend Δ).2) :
    orun dopen ρ = orun dk (pullEnv ((s.weaken Δ).up R) (ρ.snoc ((s.symbol Δ).eval ρ))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have beta := Equiv.letBeta (pureEff := false) (s.symbol Δ).pure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [orun_of_abortEquiv dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (orun (s.symbol Δ).derivation ρ >>= fun y =>
    orun (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [symbol_orun, pure_bind]
  exact orun_rename_pull dk _ _

private theorem unexchange_pre {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} (k : Fin (n + 1))
    {t u : Tm Empty Σ' (n + 1)} {A : Ty α}
    (h : Refinement false Γ₀ Q ((removeSlot Γ k).snoc (Γ.get k))
      (t.rename (exchange Γ k).toFun) (u.rename (exchange Γ k).toFun) A) :
    Refinement false Γ₀ Q Γ t u A := by
  have back := refine_rename pre_renameStable h (exchangeInv Γ k)
  have id_t : (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)
  have id_u : (u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = u := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) u).trans (Tm.rename_id u)
  rwa [id_t, id_u] at back

private theorem reflect_pre_count : ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A),
      (∀ ρ : BoundEnv (Val α) Γ, Tagged.outcomes (orun d ρ) ⊆ Tagged.outcomes (orun e ρ)) →
        Refinement false Γ₀ Q Γ t u A := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc t u A d e le
    by_cases zero : c = 0
    · exact refine_atomic_pre (atomic_of_nonAtoms (hc.trans zero)) d e (le _)
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply unexchange_pre k
        apply refine_shape_ext pre_renameStable _ (d.rename (exchange _ k)).toHasType
          (e.rename (exchange _ k)).toHasType
        intro s
        obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed (d.rename (exchange _ k)).toHasType)
        obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed (e.rename (exchange _ k)).toHasType)
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dopen eopen ?_
        · rw [nonAtoms_extend]
          omega
        · intro ρ
          rw [orun_open_pull s _ dopen, orun_open_pull s _ eopen, orun_rename_pull,
            orun_rename_pull]
          exact le _

/-- **Preorder readback at every bound context.** -/
theorem refine_general_pre {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (le : ∀ ρ : BoundEnv (Val α) Γ, Tagged.outcomes (orun d ρ) ⊆ Tagged.outcomes (orun e ρ)) :
    Refinement false Γ₀ Q Γ t u A :=
  reflect_pre_count _ rfl d e le

omit [∀ k, Preorder (P k)] in
theorem boundEnv_surjective_pre {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (Val α) (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

theorem arrow_apply_pre {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (Val α) (preModel (K := K) (P := P) (src := src) (trg := trg))
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      orun d (boundEnv (Val α) packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (Val α) preModel (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, orun]
  congr 1
  funext x
  exact x.elim

/-- Ordered strong Elgot validity includes preorder runs at every environment. -/
theorem orun_le_of_valid {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity false
      (Ordered.embedTheory (preTheory (K := K) (P := P) (src := src) (trg := trg)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (Val α) β) : Tagged.outcomes (orun d ρ) ⊆ Tagged.outcomes (orun e ρ) := by
  classical
  let _ := ofInstructionModel (Val α) (preModel (K := K) (P := P) (src := src) (trg := trg))
  have hle := hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws pre_coherent
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ hf => absurd (show (true : Bool) = false from hf) (by decide))
    pre_sound
  obtain ⟨packed, hpacked⟩ := boundEnv_surjective_pre β ρ
  have hin := hle (PUnit.unit, packed)
  rw [arrow_apply_pre d packed, arrow_apply_pre e packed, hpacked] at hin
  exact hin

/-- Refinement over the preorder theory includes runs at every environment. -/
theorem orun_le_of_refinement {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : Refinement false Γ₀ Q β t u A) (ρ : BoundEnv (Val α) β) :
    Tagged.outcomes (orun d ρ) ⊆ Tagged.outcomes (orun e ρ) :=
  orun_le_of_valid d e (Ordered.valid_of_refinement false h d e) ρ

/-- `x : src k ⊢ op ⟨k, p⟩ x`. -/
abbrev opBv (k : K) (p : P k) :
    Derivation Σ' Γ₀ (BoundCtx.nil.snoc (src k)) (.op ⟨k, p⟩ (.bv 0)) (trg k) :=
  .op (f := (⟨k, p⟩ : Σ')) (.bv (ι := 0))

theorem orun_opBv (k : K) (p : P k) (ρ : BoundEnv (Val α) (BoundCtx.nil.snoc (src k))) :
    orun (opBv k p) ρ =
      (preModel (K := K) (P := P) (src := src) (trg := trg)).eval ⟨k, p⟩ (ρ 0) :=
  pure_bind _ _

/-- **Primitive comparison is the preorder**, at an inhabited operand type. -/
theorem op_refines_iff_proof {k : K} {p q : P k} (x : Val α (src k)) :
    Refinement false Γ₀ Q (BoundCtx.nil.snoc (src k)) (.op ⟨k, p⟩ (.bv 0)) (.op ⟨k, q⟩ (.bv 0))
      (trg k) ↔ p ≤ q := by
  constructor
  · intro h
    let ρ : BoundEnv (Val α) (BoundCtx.nil.snoc (src k)) :=
      Isotope.Semantics.BoundEnv.snoc (fun i => i.elim0) x
    have hin := orun_le_of_refinement (opBv k p) (opBv k q) h ρ
    rw [orun_opBv, orun_opBv] at hin
    have tag : (Except.error ⟨(⟨k, p⟩ : Σ'), ρ 0⟩, (1 : LetSeq.StraightLine.Structural.Log α Σ')) ∈
        Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval ⟨k, p⟩ (ρ 0)) :=
      mem_oeval.mpr ⟨p, le_rfl, mem_pend_pre.mpr (.inl ⟨rfl, rfl⟩)⟩
    obtain ⟨_, p', hp', hc⟩ := oeval_error (hin tag)
    obtain ⟨hsig, _⟩ := Call.mk.inj hc
    obtain ⟨_, hpp⟩ := PSig.mk.inj hsig
    exact (eq_of_heq hpp) ▸ hp'
  · intro hpq
    exact .primitive (Or.inl ⟨k, p, q, .bv 0, hpq, rfl, rfl⟩) (.op .bv) (.op .bv)

/-- **Head criterion**: if a closed request on `⟨k, p⟩` refines one on `⟨k, q⟩`
at the same closed operand, then `p ≤ q`. -/
theorem head_le_of_refinement_proof {k : K} {p q : P k} {A : Ty α}
    (a : Symbol (.nil : BoundCtx (Ty α) 0) (src k)) {k₁ l₁ : Tm Empty Σ' 1}
    (dk : Derivation Σ' Γ₀ (BoundCtx.nil.snoc (trg k)) k₁ A)
    (dl : Derivation Σ' Γ₀ (BoundCtx.nil.snoc (trg k)) l₁ A)
    (h : Refinement false Γ₀ Q .nil (.let₁ (.op ⟨k, p⟩ a.term) k₁) (.let₁ (.op ⟨k, q⟩ a.term) l₁) A) :
    p ≤ q := by
  have hin := orun_le_of_refinement (.let₁ (.op (f := (⟨k, p⟩ : Σ')) a.derivation) dk)
    (.let₁ (.op (f := (⟨k, q⟩ : Σ')) a.derivation) dl) h (fun i => i.elim0)
  obtain ⟨c, hc, p', hp', hcall⟩ := request_one_pre (hin (request_tag_pre ⟨k, p⟩ a dk _))
  obtain rfl := (Except.error.inj hc).symm
  obtain ⟨hsig, _⟩ := Call.mk.inj hcall
  obtain ⟨_, hpp⟩ := PSig.mk.inj hsig
  exact (eq_of_heq hpp) ▸ hp'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
