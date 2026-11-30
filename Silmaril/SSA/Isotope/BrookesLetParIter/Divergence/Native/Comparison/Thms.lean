module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.NonFeedback
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Congruence
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.SequencingMachines
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Sequencing
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Substitution

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.LocallyNameless (Pure Tm)
open LetIter.ProofRelevant.LocallyNameless (HasType TypedSubst)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

theorem mutual_refl {A : Type} (p : Lowered A) : p.MutuallySimulates p :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.mutual_refl p

theorem mutual_symm {A : Type} {p q : Lowered A} (h : p.MutuallySimulates q) :
    q.MutuallySimulates p := ⟨h.2, h.1⟩

theorem mutual_trans {A : Type} {p q r : Lowered A}
    (h : p.MutuallySimulates q) (k : q.MutuallySimulates r) : p.MutuallySimulates r :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.mutual_trans h k

theorem mutual_observations {A : Type} {p q : Lowered A} (h : p.MutuallySimulates q) :
    p.machine.ObservationsLE p.entry q.machine q.entry ∧
      q.machine.ObservationsLE q.entry p.machine p.entry :=
  ⟨h.1.elim fun sim ranks => ranks.elim fun _ related => sim.observationsLE related,
    h.2.elim fun sim ranks => ranks.elim fun _ related => sim.observationsLE related⟩

/-- Compare each indexed continuation at the value supplied by the two
related first machines. -/
theorem mutual_bind {A B : Type} {p q : Lowered A} {k l : A → Lowered B}
    (h : p.MutuallySimulates q) (next : ∀ a, (k a).MutuallySimulates (l a)) :
    (p.bind k).MutuallySimulates (q.bind l) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.mutual_bind h next

theorem mutual_bind_assoc {A B C : Type} (p : Lowered A) (next : A → Lowered B)
    (last : B → Lowered C) :
    ((p.bind next).bind last).MutuallySimulates (p.bind fun a => (next a).bind last) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.mutual_bind_assoc p next last

theorem mutual_bind_leftUnit {A B : Type} (a : A) (next : A → Lowered B) :
    ((Lowered.returning a).bind next).MutuallySimulates (next a) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.mutual_bind_leftUnit a next

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n}
  {t : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}

theorem equivalent_letEta (d : HasType Instr Γ β t A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ d HasType.newest) γ ρ).MutuallySimulates (lowerNative d γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_letEta γ ρ d

theorem equivalent_unitEta (d : HasType Instr Γ β t Silmaril.unit) (γ : CtxDen Γ)
    (ρ : BoundDen β) :
    (lowerNative (.let₁ d .unit) γ ρ).MutuallySimulates (lowerNative d γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_unitEta γ ρ d

theorem equivalent_pairEta {B : SCType} (d : HasType Instr Γ β t (product A B))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₂ d (.pair HasType.previous HasType.newest)) γ ρ).MutuallySimulates
      (lowerNative d γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_pairEta γ ρ d

theorem equivalent_caseEta {B : SCType} (d : HasType Instr Γ β t (coprod A B))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.case d (.inl HasType.newest) (.inr HasType.newest)) γ ρ).MutuallySimulates
      (lowerNative d γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_caseEta γ ρ d

/-- Both continuations are unreachable. The empty operand can still take
the same visible or silent steps on either side. -/
theorem equivalent_emptyInitial {b c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    {B : SCType} (d : HasType Instr Γ β t Silmaril.empty)
    (e : HasType Instr Γ (.snoc β A) b B) (f : HasType Instr Γ (.snoc β A) c B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.abort d) e) γ ρ).MutuallySimulates (lowerNative (.let₁ (.abort d) f) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_emptyInitial γ ρ d e f

/-- A pure native term has a deterministic silent return under every typing
derivation and environment. The length includes every explicit coercion. -/
theorem pure_lowerNative_silentReturn (d : HasType Instr Γ β t A) (hp : Pure (⊥ : Bool) t)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative d γ ρ
    ∃ k a, p.machine.SilentReturn p.entry k a :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.pure_lowerNative_silentReturn γ ρ d hp

section Sequencing

variable {B C D : SCType}

/-- Reassociate two native single-binder lets while preserving their shared-store steps. -/
theorem equivalent_bindLet {a : LetIter.LocallyNameless.Tm ν Instr n}
    {b c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ (.snoc β A) b B)
    (hc : HasType Instr Γ (.snoc β B) c C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.let₁ ha hb) hc) γ ρ).MutuallySimulates
      (lowerNative (.let₁ ha (.let₁ hb hc.underBinder)) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_bindLet ha hb hc γ ρ

/-- Move a continuation under a pair elimination without changing either bound result. -/
theorem equivalent_bindLetPair {e : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    {d : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (product A B))
    (hc : HasType Instr Γ (.snoc (.snoc β A) B) c C) (hd : HasType Instr Γ (.snoc β C) d D)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.let₂ he hc) hd) γ ρ).MutuallySimulates
      (lowerNative (.let₂ he (.let₁ hc (hd.underBinder.underBinder))) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_bindLetPair he hc hd γ ρ

/-- Move a continuation into the selected branch of a native sum elimination. -/
theorem equivalent_bindLetCase {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r d : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (coprod A B))
    (hl : HasType Instr Γ (.snoc β A) l C) (hr : HasType Instr Γ (.snoc β B) r C)
    (hd : HasType Instr Γ (.snoc β C) d D) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.case he hl hr) hd) γ ρ).MutuallySimulates
      (lowerNative (.case he (.let₁ hl hd.underBinder) (.let₁ hr hd.underBinder)) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_bindLetCase he hl hr hd γ ρ

theorem equivalent_caseBetaL {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e A) (hl : HasType Instr Γ (.snoc β A) l C)
    (hr : HasType Instr Γ (.snoc β B) r C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.case (.inl he) hl hr) γ ρ).MutuallySimulates (lowerNative (.let₁ he hl) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_caseBetaL he hl hr γ ρ

theorem equivalent_caseBetaR {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e B) (hl : HasType Instr Γ (.snoc β A) l C)
    (hr : HasType Instr Γ (.snoc β B) r C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.case (.inr he) hl hr) γ ρ).MutuallySimulates (lowerNative (.let₁ he hr) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_caseBetaR he hl hr γ ρ

theorem equivalent_pairBeta {a b : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ β b B)
    (hc : HasType Instr Γ (.snoc (.snoc β A) B) c C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₂ (.pair ha hb) hc) γ ρ).MutuallySimulates
      (lowerNative (.let₁ ha (.let₁ (hb.lift (B := A)) hc)) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_pairBeta ha hb hc γ ρ

end Sequencing

section Substitution

variable {k : Nat} {δ : BoundCtx SCType k} {σ : Fin n → Tm ν Instr k}

/-- Substitution preserves comparison when each replacement compares to
returning its corresponding source environment value. -/
theorem lowerNative_bsubst {t : Tm ν Instr n} (d : HasType Instr Γ β t A)
    (s : TypedSubst (Γ := Γ) β δ σ) (γ : CtxDen Γ)
    (ρ : BoundDen β) (ρ' : BoundDen δ)
    (h : ∀ i, (lowerNative (s i) γ ρ').MutuallySimulates (.returning (BoundDen.get ρ i))) :
    (lowerNative (d.bsubst s) γ ρ').MutuallySimulates (lowerNative d γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.lowerNative_bsubst d s γ ρ ρ' h

/-- Opening the newest binder with a computation that silently returns
`result` compares to supplying that value in the bound environment. -/
theorem lowerNative_instantiate_silentReturn {B : SCType} {a : Tm ν Instr n} {b : Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ (.snoc β A) b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {len : Nat} {result : value A}
    (returned : (lowerNative ha γ ρ).machine.SilentReturn (lowerNative ha γ ρ).entry len result) :
    (lowerNative (hb.instantiate ha) γ ρ).MutuallySimulates (lowerNative hb γ (ρ, result)) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.lowerNative_instantiate ha hb γ ρ returned

theorem lowerNative_instantiate {B : SCType} {a : Tm ν Instr n} {b : Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ (.snoc β A) b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {len : Nat} {result : value A}
    (returned : (lowerNative ha γ ρ).machine.SilentReturn (lowerNative ha γ ρ).entry len result) :
    (lowerNative (hb.instantiate ha) γ ρ).MutuallySimulates (lowerNative hb γ (ρ, result)) :=
  lowerNative_instantiate_silentReturn ha hb γ ρ returned

/-- A pure state image can open a weakened native body at its original
typed entry with the mapped value. -/
theorem lowerNative_underBinder_instantiate {A' B : SCType} {h b : Tm ν Instr (n + 1)}
    (hh : HasType Instr Γ (.snoc β A) h A') (hb : HasType Instr Γ (.snoc β A') b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) (a : value A) {len : Nat} {mapped : value A'}
    (returned : (lowerNative hh γ (ρ, a)).machine.SilentReturn
      (lowerNative hh γ (ρ, a)).entry len mapped) :
    (lowerNative ((hb.underBinder (X := A)).instantiate hh) γ (ρ, a)).MutuallySimulates
      (lowerNative hb γ (ρ, mapped)) :=
  (lowerNative_underBinder (X := A) hb γ ρ a mapped) ▸
    lowerNative_instantiate_silentReturn hh (hb.underBinder (X := A)) γ (ρ, a) returned

theorem equivalent_letBeta {B : SCType} {a : Tm ν Instr n} {b : Tm ν Instr (n + 1)}
    (hp : Pure (⊥ : Bool) a) (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ ha hb) γ ρ).MutuallySimulates (lowerNative (hb.instantiate ha) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.equivalent_letBeta hp ha hb γ ρ

end Substitution

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
