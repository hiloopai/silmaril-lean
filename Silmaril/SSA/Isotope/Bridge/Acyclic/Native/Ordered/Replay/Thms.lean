module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Rename.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay

/-! # Native ordered replay on written structured λSSA

For the test signature `TSig` at `TEff.pure` (pure generators and the test are
value maps; no equations between generators) and single-exit written code
(`Code`, compiled as `Code.endpoint` with exit layout `[A]`):

**Soundness** (no extra hypotheses).
- `OpLe.refine`: the native operand order is compiled refinement (each step
  an instance of the label law, in a LetCase context);
- `CodeLe.refine`: native ordered replay is compiled refinement. The native
  equational step (`PureReplayEqv` of the guarded embeddings: the captured
  replay seed and native pure β) is sound in every admissible model
  (`PureReplayEqv.sound`; the admissible models interpret the pure test and
  generators by value maps); the other rules map to LetCase congruences;
- **`CodeLe.sound`**: native ordered replay gives **native ordered validity**
  (`OrderedRegionValidity`) of the written endpoints.

**Typed renaming** (admissible, no new rule): `CodeLe.rename` closes native
ordered replay under every typed bound renaming (`Code.rename`): the native
equational step through `Code.guardedSSA_rename` and the renaming closure of
the contextual relation (`Eqv.renameVars`), the operand steps through
`opLe_rename`, every binder (`let`, `let₂`, `case` arms, `join` blocks)
lifting the renaming.

**Replay of LetCase refinement constructors** onto native renderings
(`Code.ofLetCase`), all unconditional:
- primitive label law (`CodeLe.of_label`): one native operand step;
- equations (`CodeLe.of_equiv`): native replay with pure β
  (`reify_equiv_pure`), so test insertion and pruning and generator sharing
  replay natively;
- `let` (`of_let₁`), `case` branches (`of_case_branches`), `let₂` body
  (`of_let₂_body`): native congruences; `trans`: `CodeLe.trans`;
- the operand-position congruences `op` (`of_op`), `inl`, `inr`, `case`
  scrutinee and `let₂` scrutinee, each by its A-normal equation
  (`f(a) = let x = a in f(x)`, `inl a = let x = a in inl x`, `bindCase`,
  `bindPair`) and a native `join` congruence;
- both `pair` components (`of_pair_left`, `of_pair_right`), by the native
  left-to-right A-normal form `(a, b) = let x = a in let y = b in (x, y)`; the
  second component is replayed under the first binder by `CodeLe.rename`;
- empty sequencing `abort a = let x = a in abort x` (`CodeLe.abort_seq`, both
  directions as native replay) by the existing native seed
  `ReturnStep.splitAbort` (sound in every model by
  `denote_abort_boundReturn_sequencing`), and the `abort` congruence
  (`of_abort`).

**Completeness on reified renderings.** `CodeLe.of_refinement`: every compiled
refinement over `caseTheory tTheory` replays natively; so
**`CodeLe.ofLetCase_iff`**: `CodeLe` between reified renderings is exactly
LetCase refinement, and **`CodeLe.ofLetCase_iff_valid`**: exactly native
ordered validity of their endpoints.

**The written-code round trip** (`CodeLe.roundTrip`): written code and the
reification of its compiled term (`c` and `Code.ofLetCase c.toLetCase.2`)
replay into each other, by `Code.roundTrip_in` in the sound seed
`PureReplayEqv`. It is a structural induction on the written code
(`Code.roundTrip_of_operand`): written `let` becomes a native join by the
linked join law; `let₂`, `case` and `join` are native congruences; every
branch operand round-trips by the replay seed's operand reifier
(`operand_roundTrip_in`). No step of the admitted-code seed `RoundTripSeed`
is needed.

**Completeness at the written endpoints.** **`CodeLe.iff_refine`**: on written
single-exit code, `CodeLe` is exactly LetCase refinement of the compiled
terms; **`CodeLe.iff_valid`**: exactly native ordered validity
(`OrderedRegionValidity`) of the outward single-exit endpoints
(`Code.endpoint`).

**Exact hypotheses**: the test signature `TSig` at `TEff.pure`, ordered labels,
written single-exit structured code (`Code`, exit layout `[A]`) at the
outward single-exit endpoint; validity over admissible models (pure
instructions are value maps). No claim is made for multi-exit endpoints,
other signatures or other purity tests.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open LetCase.LocallyNameless (Derivation Equiv HasType Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-! ## Soundness -/

theorem OpLe.refine {n : Nat} {β : BoundCtx (Ty α) n} {a a' : LTm Σ' n} {A : Ty α} (h : OpLe a a')
    (ha : HasType Σ' Γ₀ β a A) : Refinement TEff.pure Γ₀ Q β a a' A :=
  opLe_refine h ha

theorem CodeLe.refine {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) : Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A :=
  codeLe_refine h

/-- **Native ordered replay gives native ordered validity** of the written
endpoints. -/
theorem CodeLe.sound {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) c.endpoint.typed
      d.endpoint.typed :=
  (Code.endpoint_orderedRegionValidity_iff_refine c d).mpr (codeLe_refine h)

/-- The captured native replay embeds. -/
theorem CodeLe.of_replay {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : Positional.Capture.ReplayEqv TEff.pure β.toList (c.guardedSSA 0) (d.guardedSSA 0) [A]) :
    CodeLe c d :=
  CodeLe.replay (PureReplayEqv.of_replay h)

/-! ## Replay of refinement constructors -/

variable {n : Nat} {β : BoundCtx (Ty α) n}

theorem CodeLe.of_label {k : K} {p q : P k} (hpq : p ≤ q) {t : LTm Σ' n} {A : Ty α}
    (d₁ : Derivation Σ' Γ₀ β (.op (TSig.eprim k p) t) A) (d₂ : Derivation Σ' Γ₀ β (.op (TSig.eprim k q) t) A) :
    CodeLe (Code.ofLetCase d₁) (Code.ofLetCase d₂) :=
  codeLe_of_label hpq d₁ d₂

theorem CodeLe.of_let₁ {a a' : LTm Σ' n} {b b' : LTm Σ' (n + 1)} {X A : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (db : Derivation Σ' Γ₀ (β.snoc X) b A) (db' : Derivation Σ' Γ₀ (β.snoc X) b' A)
    (ha : CodeLe (Code.ofLetCase da) (Code.ofLetCase da'))
    (hb : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.let₁ da db)) (Code.ofLetCase (.let₁ da' db')) :=
  codeLe_of_let₁ da da' db db' ha hb

theorem CodeLe.of_case_branches {e : LTm Σ' n} {l l' r r' : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dl' : Derivation Σ' Γ₀ (β.snoc X) l' A)
    (dr : Derivation Σ' Γ₀ (β.snoc Y) r A) (dr' : Derivation Σ' Γ₀ (β.snoc Y) r' A)
    (hl : CodeLe (Code.ofLetCase dl) (Code.ofLetCase dl'))
    (hr : CodeLe (Code.ofLetCase dr) (Code.ofLetCase dr')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de dl' dr')) :=
  codeLe_of_case_branches de dl dl' dr dr' hl hr

theorem CodeLe.of_let₂_body {e : LTm Σ' n} {c c' : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A) (dc' : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c' A)
    (hc : CodeLe (Code.ofLetCase dc) (Code.ofLetCase dc')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de dc')) :=
  codeLe_of_let₂_body de dc dc' hc

/-- **Equations replay natively**, through native replay with pure β. -/
theorem CodeLe.of_equiv {a b : LTm Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A) (h : Equiv TEff.pure Γ₀ β a b A) :
    CodeLe (Code.ofLetCase da) (Code.ofLetCase db) :=
  codeLe_of_equiv da db h

theorem CodeLe.of_op (f : Σ') {a a' : LTm Σ' n}
    (da : Derivation Σ' Γ₀ β a (instrSrc (τ := Ty α) f)) (da' : Derivation Σ' Γ₀ β a' (instrSrc (τ := Ty α) f))
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.op (f := f) da)) (Code.ofLetCase (.op (f := f) da')) :=
  codeLe_of_op f da da' h

theorem CodeLe.of_inl {a a' : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.inl (B := Y) da)) (Code.ofLetCase (.inl (B := Y) da')) :=
  codeLe_of_inl da da' h

theorem CodeLe.of_inr {b b' : LTm Σ' n} {X Y : Ty α}
    (db : Derivation Σ' Γ₀ β b Y) (db' : Derivation Σ' Γ₀ β b' Y)
    (h : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.inr (A := X) db)) (Code.ofLetCase (.inr (A := X) db')) :=
  codeLe_of_inr db db' h

theorem CodeLe.of_case_scrutinee {e e' : LTm Σ' n} {l r : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y)) (de' : Derivation Σ' Γ₀ β e' (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dr : Derivation Σ' Γ₀ (β.snoc Y) r A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de' dl dr)) :=
  codeLe_of_case_scrutinee de de' dl dr h

theorem CodeLe.of_let₂_scrutinee {e e' : LTm Σ' n} {c : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y)) (de' : Derivation Σ' Γ₀ β e' (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de' dc)) :=
  codeLe_of_let₂_scrutinee de de' dc h

/-! ## Typed renaming, pairs and `abort` -/

/-- **Native ordered replay is closed under typed renaming.** -/
theorem CodeLe.rename {m : Nat} {δ : BoundCtx (Ty α) m} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) (ρ : BoundCtx.Renaming β δ) : CodeLe (c.rename ρ) (d.rename ρ) :=
  codeLe_rename h ρ

theorem CodeLe.of_pair_left {a a' b : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X) (db : Derivation Σ' Γ₀ β b Y)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.pair da db)) (Code.ofLetCase (.pair da' db)) :=
  codeLe_of_pair_left da da' db h

/-- **The second component of a pair replays**, under the first binder. -/
theorem CodeLe.of_pair_right {a b b' : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (db : Derivation Σ' Γ₀ β b Y) (db' : Derivation Σ' Γ₀ β b' Y)
    (h : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.pair da db)) (Code.ofLetCase (.pair da db')) :=
  codeLe_of_pair_right da db db' h

omit [∀ k, Preorder (P k)] in
/-- **Native empty sequencing**, `abort a = let x = a in abort x`, as native
replay of the reified renderings. -/
theorem PureReplayEqv.abort_seq {a : LTm Σ' n} {D : Ty α} (da : Derivation Σ' Γ₀ β a .empty) :
    PureReplayEqv TEff.pure β.toList ((Code.ofLetCase (.abort (C := D) da)).guardedSSA 0)
      ((Code.ofLetCase (.let₁ da (.abort (C := D) (Derivation.bv (β := β.snoc .empty) (ι := 0))))).guardedSSA
        0) [D] :=
  abort_seq_replay da

theorem CodeLe.of_abort {a a' : LTm Σ' n} {D : Ty α}
    (da : Derivation Σ' Γ₀ β a .empty) (da' : Derivation Σ' Γ₀ β a' .empty)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.abort (C := D) da)) (Code.ofLetCase (.abort (C := D) da')) :=
  codeLe_of_abort da da' h

/-! ## Completeness on reified renderings -/

/-- **Every compiled refinement replays natively** between reified renderings. -/
theorem CodeLe.of_refinement {a b : LTm Σ' n} {A : Ty α} (h : Refinement TEff.pure Γ₀ Q β a b A)
    (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A) :
    CodeLe (Code.ofLetCase da) (Code.ofLetCase db) :=
  codeLe_of_refinement h da db

/-- **Native ordered replay on reified renderings is exactly compiled refinement.** -/
theorem CodeLe.ofLetCase_iff {a b : LTm Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A) :
    CodeLe (Code.ofLetCase da) (Code.ofLetCase db) ↔ Refinement TEff.pure Γ₀ Q β a b A :=
  codeLe_ofLetCase_iff da db

/-- **Native ordered replay on reified renderings is exactly native ordered
validity** of their endpoints. -/
theorem CodeLe.ofLetCase_iff_valid {a b : LTm Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A) :
    CodeLe (Code.ofLetCase da) (Code.ofLetCase db) ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A)
        (Code.ofLetCase da).endpoint.typed (Code.ofLetCase db).endpoint.typed :=
  ⟨CodeLe.sound, fun h => (codeLe_ofLetCase_iff da db).mpr (by
    have := (Code.endpoint_orderedRegionValidity_iff_refine _ _).mp h
    rwa [Code.toLetCase_ofLetCase, Code.toLetCase_ofLetCase] at this)⟩

/-! ## Written code -/

/-- **The native round trip of written code.** -/
theorem CodeLe.roundTrip {A : Ty α} (c : Code Σ' β A) :
    CodeLe c (Code.ofLetCase c.toLetCase.2) ∧ CodeLe (Code.ofLetCase c.toLetCase.2) c :=
  codeLe_roundTrip c

/-- **Native ordered replay on written code is exactly compiled refinement.** -/
theorem CodeLe.iff_refine {A : Ty α} (c d : Code Σ' β A) :
    CodeLe c d ↔ Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A :=
  codeLe_iff_refine c d

/-- **Native ordered replay on written code is exactly native ordered validity**
of the outward single-exit endpoints. -/
theorem CodeLe.iff_valid {A : Ty α} (c d : Code Σ' β A) :
    CodeLe c d ↔ Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A)
      c.endpoint.typed d.endpoint.typed :=
  codeLe_iff_valid c d

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
