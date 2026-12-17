module

public import Silmaril.SSA.BasePreservation.StagedObservation.Thms

/-!
# Passing observation witnesses to labels

New S2 proofs for Neel Krishnaswami's *ssa-v2*, base §§4.10–11 and
theory §§1.3, 1.9. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.BasePreservation.ObservationRelay
open Ref SSA.Std StagedObservation

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Separate each observation from its continuation, including in label
definitions and recursive bodies. Parallel is opaque. With `crossAlloc = false`,
leave allocation and its continuation unchanged. -/
noncomputable def relay (crossAlloc : Bool) : {Γ : Ctx sig} → {l : sig.LTy} →
    {i : sig.CTy} → RTm (model N) Γ l i → RTm (model N) Γ l i
  | _, _, _, .stoup => .stoup
  | _, _, _, .top => .top
  | _, _, _, .fst t => .fst (relay crossAlloc t)
  | _, _, _, .snd t => .snd (relay crossAlloc t)
  | _, _, _, .pair t u => .pair (relay crossAlloc t) (relay crossAlloc u)
  | _, _, _, .lam r => .lam (relay crossAlloc r)
  | _, _, _, .fix t u => .fix (relay crossAlloc t) (relay crossAlloc u)
  | _, _, _, .slet t u => .slet (relay crossAlloc t) (relay crossAlloc u)
  | _, _, _, .app t v => .app (relay crossAlloc t) v
  | _, _, _, .abort v => .abort v
  | _, _, _, .par r s t => .par r s t
  | _, _, _, .observe _ Q r => bind Q (relay crossAlloc r)
  | _, _, _, .let_ v r => .let_ v (relay crossAlloc r)
  | _, _, _, .letpair v r => .letpair v (relay crossAlloc r)
  | _, _, _, .case v r s => .case v (relay crossAlloc r) (relay crossAlloc s)
  | _, _, _, .op f v r => if stop crossAlloc f then .op f v r else .op f v (relay crossAlloc r)
  | _, _, _, .new r => .new (relay crossAlloc r)
  | _, _, _, .inhale B P r => .inhale B P (relay crossAlloc r)
  | _, _, _, .exhale B P r => .exhale B P (relay crossAlloc r)

/-- Congruence on fresh replies for actions declared fresh. This is a property
of the derivable equations. The full heap table supplies it by allocation expansion. -/
def FreshCongruence (S : Specs (model N)) : Prop :=
  ∀ {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} {f : SEOp}
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (S.sp f).G)
    {F : Assn (model N) Γ} {r t : RTm (model N) (sig.etrg f :: Γ) l .reg},
    S.fresh f → Der S (HeapTypicality.effects N) (.eqReg L.wk r t ((((S.sp f).postAt v e).star F.wk).and .fresh)) →
    Der S (HeapTypicality.effects N) (.eqReg L (.op f v r) (.op f v t) (((S.sp f).preAt v e).star F))

open Ref SSA.Std BaseStructure Escape Parameters

variable {Γ : Ctx sig}

/-- With no inhale, the fresh witness may occur anywhere or be unused.
With confined inhales, exclude isolated cells on enabled inputs. -/
def Ready (p : Code N Γ) (v : RTm (model N) Γ (.arr p.A) .reg) : Prop :=
  ProtectedNames.Relayed true v ∨
    ProtectedNames.Relayed false v ∧ ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ

/-- A producer proof using ordinary allocation and no replacement
can itself be moved to every caller context. -/
def Ordinary (r : Rule) : Prop := r ≠ .replace ∧ r ≠ .opFresh

/-- Check only the producer at replacement. Use all original rules in
the caller and the two endpoint proofs. With an ordinary producer proof,
the pass may traverse allocation as well. -/
def Passes (s : Site N) : Prop :=
  (∃ v, ChangeExits.Edit s.c v ∧ Ready (ProducerTest.code s) (relay false v)) ∨
    Ready (ProducerTest.code s) (relay true s.c) ∧ On (specs N) (HeapTypicality.effects N) Ordinary s.produce

/-- Derivations with producer checks at replacements and no other rule restriction. -/
abbrev Checked (j : Site.J N) : Prop := ProtectedNames.WithSites Passes j

end SSA.BasePreservation.ObservationRelay
