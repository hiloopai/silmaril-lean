module

public import Silmaril.SSA.WitnessViews.Defs
import Silmaril.Proofs.SSA.WitnessViews.Components
import Silmaril.Proofs.SSA.WitnessViews.Bounds

/-! # Existential label equations by reversible observation

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

public section

namespace SSA.WitnessViews

open Ref Nom SSA.Std SepAlg RecordSaturation RecordBasis
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z Y : sig.Ty}
  {l k : sig.LTy} {L : LTyR (model N) Γ l}
  {t u : RTm (model N) Γ l (.lab (.arr A))}
  {R : Assn (model N) (A :: Z :: Γ)} {P : Assn (model N) (A :: Y :: Γ)}
  {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}

/-- On visible footprints the argument itself can serve as key. -/
theorem of_visible (h : (hidden P).Entails ((hidden (visible P)).star .top)) : HasView P :=
  Proofs.of_visible h

/-- A unit key suffices if the argument is already recoverable after hiding. -/
theorem entries_of_recoverable {B : LTyR (model N) (Y :: Γ) k}
    (f : BaseRecordEquality.Recoverable B.ex) : Entries B :=
  Proofs.entries_of_recoverable f

/-- The composition preserves the whole heap and the argument by derivation. -/
theorem restore {R : Assn (model N) (A :: Z :: Γ)}
    (f : Reads R) (g : Reads (WitnessPackets.swap R)) :
    Der (specs N) (HeapTypicality.effects N) (.eqLab (.arr A (hidden R) .none)
      (.slet (.slet .stoup (view R)) (send R)) .stoup (.arr A (hidden R) .none)) :=
  Proofs.restore f g

/-- Reuse the entire premise without opening it under the argument binder. -/
theorem on_view (d : EqAt L.wk t.wk u.wk P) (f : Reads R) (g : Reads (WitnessPackets.swap R))
    (h : Exposes R P) : EqAt L t u (hidden R) :=
  Proofs.on_view d f g h

theorem ex_arrow (d : EqAt L.wk t.wk u.wk P) (h : HasView P) : EqAt L t u (hidden P) :=
  Proofs.ex_arrow d h

/-- Hide an arbitrary witness, preserving both labels, the stoup and every entry grade. -/
theorem ex {t u : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (Y :: Γ) k}
    (d : Der (specs N) (HeapTypicality.effects N) (.eqLab L.wk t.wk u.wk B)) (h : Entries B) :
    Der (specs N) (HeapTypicality.effects N) (.eqLab L t u B.ex) :=
  Proofs.ex d h

/-- No functionality assumptions on either graph. The key sort may differ
from the witness sort, and may carry argument data. -/
theorem key_iff {Q : Assn (model N) (A :: Z :: Γ)}
    (d : EqAt L.wk t.wk u.wk P) (h : Exposes Q P)
    (c : (hidden P).Entails ((hidden Q).star .top)) :
    EqAt L t u (hidden P) ↔ EqAt L t u (remainder Q) :=
  Proofs.key_iff d h c

/-- No additional hypotheses for the default key. -/
theorem remainder_iff (d : EqAt L.wk t.wk u.wk P) :
    EqAt L t u (hidden P) ↔ EqAt L t u (remainder P) :=
  Proofs.remainder_iff d

/-- Every counterexample must exhibit a clash. This condition alone is insufficient. -/
theorem clash_of_failure (d : EqAt L.wk t.wk u.wk P) (bad : ¬ EqAt L t u (hidden P)) :
    ∃ δ, ((clash P).sat δ).Nonempty :=
  Proofs.clash_of_failure d bad

/-- Exact for the chosen graph. This characterizes an empty remainder. -/
theorem remainder_empty_iff (Q : Assn (model N) (A :: Z :: Γ)) :
    (remainder Q).Entails .bot ↔ Reads Q ∧ Reads (WitnessPackets.swap Q) :=
  Proofs.remainder_empty_iff Q

/-- Enlarge the remainder to preserve every original ambiguity constraint. -/
theorem retain_iff (d : EqAt L.wk t.wk u.wk P) :
    EqAt L t u (hidden P) ↔ EqAt L t u (hidden (retain P)) :=
  Proofs.retain_iff d

/-- Restricting by whole components is idempotent. -/
theorem retain_twice (P : Assn (model N) (A :: Y :: Γ)) : retain (retain P) = retain P :=
  Proofs.retain_twice P

/-- Exact at the original context and witness sort, without assuming either record rule. -/
theorem ambiguous_failure_iff : AmbiguousFailure N Γ Y ↔ ClashFailure N Γ Y :=
  Proofs.ambiguous_failure_iff

/-- Unconditional. The separate binary test is unchanged. -/
theorem failure_iff :
    (∃ Γ Y, ExFailure N Γ Y) ↔
      (∃ Γ, ReducedFailure N Γ) ∨ (∃ Γ b, ClashFailure N Γ (.base b)) :=
  Proofs.failure_iff

/-- At a minimal input, the environment, heap and some witness must
supply all argument names. Failure excludes every key sort. -/
theorem view_bound {P : Assn (model N) (A :: Y :: Γ)} (c : HasView P)
    {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (h : w ∈ (basis (hidden P)).sat (γ, x)) :
    ∃ y, w ∈ P.sat ((γ, y), x) ∧ supp (𝔸 := N) x ⊆ supp ((γ, y), w) :=
  Proofs.view_bound c h

/-- When no cell address is in the environment, a second compatible
copy can change an argument name outside the environment. -/
theorem ambiguous_of_disjoint {Q : Assn (model N) (A :: Γ)}
    (p : w ∈ Q.sat (γ, x)) (hd : Disjoint w.dom (supp γ)) (hx : ¬ supp (𝔸 := N) x ⊆ supp γ) :
    w ∈ (ambiguous Q).sat (γ, x) :=
  Proofs.ambiguous_of_disjoint p hd hx

/-- The key has to respect *every* witness in its orbit, even though
the definition of exposure asks for just one of them. -/
theorem key_support {R : Assn (model N) (A :: Z :: Γ)} {P : Assn (model N) (A :: Y :: Γ)}
    (g : Reads (WitnessPackets.swap R)) (e : Exposes R P) (o : OneOrbit P)
    {z : (model N).ty Z} (r : w ∈ R.sat ((γ, z), x))
    {y : (model N).ty Y} (p : w ∈ P.sat ((γ, y), x)) : supp (𝔸 := N) z ⊆ supp (γ, y) :=
  Proofs.key_support g e o r p

/-- A necessary test for reversible observation, independent of the sort of key.
The two witness supports may share names from the environment. -/
theorem symmetry_bound {P : Assn (model N) (A :: Y :: Γ)}
    (h : HasView P) (o : OneOrbit P) (a : Antichain (hidden P))
    {y v : (model N).ty Y} (hp : w ∈ P.sat ((γ, y), x)) (hq : w ∈ P.sat ((γ, v), x))
    (hv : supp (𝔸 := N) y ∩ supp v ⊆ supp γ) (hw : Disjoint w.dom (supp γ)) :
    supp (𝔸 := N) x ⊆ supp γ :=
  Proofs.symmetry_bound h o a hp hq hv hw

/-- If every minimal input fails the support or symmetry test, *every* covering
exposed graph retains the entire problem, even a nonfunctional graph. -/
theorem irreducible {P : Assn (model N) (A :: Y :: Γ)} (o : OneOrbit P)
    (m : Antichain (hidden P)) (i : (visible P).Entails .bot)
    (blocked : ∀ γ x w, w ∈ (hidden P).sat (γ, x) →
      (∀ y, w ∈ P.sat ((γ, y), x) → ¬ supp (𝔸 := N) x ⊆ supp ((γ, y), w)) ∨
      (Disjoint w.dom (supp γ) ∧ ∃ y v, w ∈ P.sat ((γ, y), x) ∧ w ∈ P.sat ((γ, v), x) ∧
        supp y ∩ supp v ⊆ supp (𝔸 := N) γ))
    {Q : Assn (model N) (A :: Z :: Γ)} (e : Exposes Q P) (c : (hidden P).Entails ((hidden Q).star .top)) :
    remainder Q = hidden P :=
  Proofs.irreducible o m i blocked e c

end SSA.WitnessViews
