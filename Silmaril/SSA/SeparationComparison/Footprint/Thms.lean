module

public import Silmaril.SSA.SeparationComparison.RA.Thms
public import Silmaril.SSA.SeparationComparison.Havoc.Thms
import Silmaril.Proofs.SSA.SeparationComparison.RAFootprint

/-! Raw release/acquire exchange for Neel Krishnaswami's *ssa-v2* §9.3,
conditions (I3) and (I5). See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine RA MergeRuns

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {a : (raSig A V).Act} {w w' : Store A V} {B : Finset A} {b : (raSig A V).R a}

/-- Only fork and allocation bind a name. Only join can release room in the raw store. -/
theorem ra_step_footprint (s : (raMachine A V).Step (Tree.op a) w B (Tree.ret b) w') :
    (HasZero w → HasZero w') ∧ (a.kind ≠ RKind.join → room w' ⊆ room w) ∧
      (B = ∅ ↔ a.kind ≠ RKind.fork ∧ a.kind ≠ RKind.alloc) :=
  Proofs.ra_step_footprint s

/-- Timestamp-zero initialization survives arbitrary finite raw execution. -/
theorem zero_reaches {X : Type} [Nominal A X] {c d : Tree (raSig A V).R X}
    (hr : (raMachine A V).Reaches c w d w') (hz : HasZero w) : HasZero w' :=
  Proofs.zero_reaches hr hz

/-- Two enabled actions on disjoint raw parts commute with their results in fixed slots. -/
theorem ra_exchange (a b : (raSig A V).Act) {h k : Store A V}
    (j : Join h k w) (ha : (raMachine A V).step a h ≠ none) (hb : (raMachine A V).step b k ≠ none)
    {n : Finset A} (sa : supp a ⊆ n) (sb : supp b ⊆ n) (sw : supp w ⊆ n) :
    (raMachine A V).AgreeNom n (two a b Prod.mk) (two b a fun y x => (x, y)) w :=
  Proofs.ra_exchange a b j ha hb sa sb sw

variable {T X : Type} {El : T → Type} [∀ t, Nominal A (El t)] [Nominal A X]
  {t : T} {Q : Fam A (El t) (Store A V)} {u : El t} {n : Finset A} {r p : Store A V}
  {k : (raSig A V).R a → Tree (ghostSig A (raSig A V) El (Store A V)).R X}

/-- Exchange havoc with a separate raw memory step other than join. -/
theorem ra_commute_havoc (hn : a.kind ≠ RKind.join)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hw : supp w ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p w) (hp : p ∈ Q.sat u) (ok : (raMachine A V).step a r ≠ none) :
    ((raMachine A V).withGhostT El).AgreeNom n
      ((exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => (actT a).bind k)
      ((actT a).bind fun x => (exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => k x) w :=
  Proofs.ra_commute_havoc hn ha hq hw hk hd j hp ok

/-- Absorb repeated havoc across any separate raw action, including join. -/
theorem ra_havoc_past
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hw : supp w ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p w) (hp : p ∈ Q.sat u) (ok : (raMachine A V).step a r ≠ none) :
    ((raMachine A V).withGhostT El).AgreeNom n
      ((exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => (actT a).bind fun x =>
        (exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => k x)
      ((actT a).bind fun x => (exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => k x) w :=
  Proofs.ra_havoc_past ha hq hw hk hd j hp ok

end SSA.SeparationComparison
