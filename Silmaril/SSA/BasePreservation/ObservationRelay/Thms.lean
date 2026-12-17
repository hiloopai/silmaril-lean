module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Defs
public import Silmaril.SSA.BaseRuleRepair.StandardRecords.Thms
public import Silmaril.SSA.SpawnLaws.Image.Thms
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.NoInhale
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Producer

/-!
# Preserving base judgments while passing observation witnesses to labels

Independent proofs using Neel Krishnaswami's *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/base-observation-relays.md`.
-/

public section
namespace SSA.BasePreservation.ObservationRelay
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {i : sig.CTy}
  {r : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)}
  {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {P : Assn (model N) Γ}
  {m : Mode} {ε : Fx} {b : Bool} {R : Rule → Prop}

/-- The transformation commutes with simultaneous value substitution. -/
theorem relay_subst (b : Bool) (u : RTm (model N) Γ l i) (σ : Subst Γ Δ) :
    relay b (u.subst σ) = (relay b u).subst σ :=
  Proofs.reindex b u σ

/-- Keep all 123 rules. Leave allocation continuations and parallel nodes alone. -/
theorem region (d : Proven (.reg m L r P ε)) :
    Proven (.reg m L (relay false r) P ε) ∧ Proven (.eqReg L r (relay false r) P) :=
  Proofs.region (fun _ => rfl) (toOn d)

/-- Preserve the whole entry record and derive the original label equation,
even at a meet, an existential, or a well-founded recursive label. -/
theorem label (d : Proven (.lab m L t M)) :
    Proven (.lab m L (relay false t) M) ∧ Proven (.eqLab L t (relay false t) M) :=
  Proofs.label (fun _ => rfl) (toOn d)

/-- With ordinary allocation, descend into its continuation too. -/
theorem region_through (no : ¬ R .opFresh) (d : On (specs N) (HeapTypicality.effects N) R (.reg m L r P ε)) :
    Proven (.reg m L (relay true r) P ε) ∧ Proven (.eqReg L r (relay true r) P) :=
  Proofs.region (fun h => (no h).elim) d

/-- The corresponding result for label terms. -/
theorem label_through (no : ¬ R .opFresh) (d : On (specs N) (HeapTypicality.effects N) R (.lab m L t M)) :
    Proven (.lab m L (relay true t) M) ∧ Proven (.eqLab L t (relay true t) M) :=
  Proofs.label (fun h => (no h).elim) d

/-- Cross every allocation, including fresh-action typing, in a table
with fresh-reply congruence. Parallel subterms stay intact. -/
theorem region_all {S : Specs (model N)} (h : FreshCongruence S)
    (d : Der S (HeapTypicality.effects N) (.reg m L r P ε)) :
    Der S (HeapTypicality.effects N) (.reg m L (relay true r) P ε) ∧
      Der S (HeapTypicality.effects N) (.eqReg L r (relay true r) P) :=
  Proofs.regionAll h d

/-- Preserve recursive label typings and derive label equations through fresh actions. -/
theorem label_all {S : Specs (model N)} (h : FreshCongruence S)
    (d : Der S (HeapTypicality.effects N) (.lab m L t M)) :
    Der S (HeapTypicality.effects N) (.lab m L (relay true t) M) ∧
      Der S (HeapTypicality.effects N) (.eqLab L t (relay true t) M) :=
  Proofs.labelAll h d

/-! ## The producer test -/

variable {p : Code N Γ} {v : RTm (model N) Γ (.arr p.A) .reg}

/-- At any substitution compare the *original* implementation and its
specification. Optionally edit the implementation before staging. -/
theorem edited (σ : Subst Γ Δ) (e : ChangeExits.Edit p.c v) (h : Ready p (relay false v))
    (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.edited σ e h d

/-- The same comparison with a choice of allocation policy. -/
theorem equation (σ : Subst Γ Δ) (ok : R .opFresh → b = false) (h : Ready p (relay b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ ok h d

/-- Solve the one-address trial with all original inference rules. -/
theorem fresh (h : Ready p (relay false p.c)) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  Proofs.fresh (fun _ => rfl) h (toOn d)

/-- Stage under ordinary allocations too. With no inhale, there is no
restriction on the location of the private name in the output. -/
theorem fresh_through (no : ¬ R .opFresh) (h : Ready p (relay true p.c))
    (d : On (specs N) (HeapTypicality.effects N) R (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  Proofs.fresh (fun g => (no g).elim) h d

/-- The full pass handles arbitrary observation footprints throughout
inhale-free syntax. No restriction on the depth of loops. -/
theorem relayed_of_noInhale {u : RTm (model N) Γ l i}
    (h : Silmaril.SSA.SpawnLaws.NoInhale u) : ProtectedNames.Relayed true (relay true u) :=
  Proofs.noInhale u h

/-- For an inhale-free producer, one trial omitting fresh-action typing
suffices. The witness may appear in the result, anywhere in the heap, or neither. -/
theorem fresh_of_noInhale (no : ¬ R .opFresh) (h : Silmaril.SSA.SpawnLaws.NoInhale p.c)
    (d : On (specs N) (HeapTypicality.effects N) R (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  fresh_through no (.inl (relayed_of_noInhale h)) d

/-- At replacement only the producer needs an ordinary derivation. -/
theorem passes_of_noInhale {s : Site N} (h : Silmaril.SSA.SpawnLaws.NoInhale s.c)
    (d : On (specs N) (HeapTypicality.effects N) Ordinary s.produce) : Passes s :=
  .inr ⟨.inl (relayed_of_noInhale h), d⟩

/-- Earlier edits can, for example, turn an empty-heap location inhale
into generation. Compare the original producer either way. -/
theorem trial_edited (e : ChangeExits.Edit p.c v) (h : Ready p (relay false v))
    (d : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) :=
  Proofs.trial_edited e h d

/-! ## All four judgments and the entry record equations -/

variable {j : Site.J N} {A : sig.Ty} {B : LTyR (model N) (A :: Γ) k}
  {u : RTm (model N) Γ l (.lab k)} {U : LTyR (model N) Γ k}

/-- Simultaneously substitute through arbitrarily nested checked replacements. -/
theorem Checked.substitute (d : Checked j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) :=
  ProtectedNames.WithSites.substitute Proofs.passes d σ

theorem Checked.weaken (d : Checked j) (C : sig.Ty) : Proven (wk C j) :=
  wk_subst j C ▸ Checked.substitute d (Subst.ofRen (Ren.wk (A := C)))

theorem Checked.der (d : Checked j) : Proven j := by
  have h := Checked.substitute d (Subst.id (ctx j))
  cases j <;> simp only [subst, ctx, LTyR.substS_id, Assn.substS_id, RuleCorrespondence.subst_identity] at h <;> exact h

/-- The two proofs may have different cuts, middle terms and replacement sites. -/
theorem meet (d : Checked (.eqLab L t u M)) (e : Checked (.eqLab L t u U)) :
    Proven (.eqLab L t u (M.meet U)) :=
  BaseRuleRepair.meet_at_arguments d.der e.der (fun C _ => d.weaken C) (fun C _ => e.weaken C)

/-- Hide any witness. Intermediate terms need not omit it. -/
theorem ex (d : Checked (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  BaseRuleRepair.ex_at_arguments d.der (fun C _ => d.weaken C)

end SSA.BasePreservation.ObservationRelay
