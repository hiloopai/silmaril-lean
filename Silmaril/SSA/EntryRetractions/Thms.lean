module

public import Silmaril.SSA.EntryRetractions.Defs
public import Silmaril.SSA.EntryExchange.Thms
public import Silmaril.SSA.WitnessPackets.Names.Thms
import Silmaril.Proofs.SSA.EntryRetractions.Consequences

/-!
# Limits of reversible changes to SSA label entries

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.11 and theory §1.9.
See `NOTICES/KrishnaswamiSSA` for the original release and attribution.
-/

public section
namespace SSA.EntryRetractions
open Nom Ref SSA.Std SepAlg Machine

variable {N : Type} [DecidableEq N] [Infinite N]

section Runs
variable {X Y : Type} [Nominal N X] [Nominal N Y] {c c' : (model N).T X}
    {w w' u u' f q : Heap N} {G B : Finset N} {x : X}

/-- A fixed successful step can be replayed beside any frame that fits at
both ends and does not mention the names it binds. -/
theorem frame_step (h : (model N).M.Step c w B c' u)
    (d : Disjoint B (supp f)) (j : Join w f w') (k : Join u f u') :
    (model N).M.Step c w' B c' u' :=
  Proofs.frame_step h d j k

/-- The finite set can contain just the keys in the intermediate heaps. Only the
names bound by the run must also be absent from stored pointers. -/
theorem frame_run (r : (model N).M.Exits c w B x u) :
    ∃ H : Finset N, ∀ f w' u', Disjoint H f.dom → Disjoint B (supp f) →
      Join w f w' → Join u f u' → (model N).M.Exits c w' B x u' :=
  Proofs.frame_run r

/-- In a successful identity round trip, suppose the intermediate heap
consists of an environment-supported part and a part with no ambient keys.
If the input carries a name outside the environment, so does the
intermediate value. These names can differ. -/
theorem payload_support {w v r : Heap N} {y : Y} {B E : Finset N}
    {send : (model N).T Y} {recv : Y → (model N).T X}
    (hx : ¬ supp (𝔸 := N) x ⊆ G) (scope : FunSupports (↑G : Set N) recv)
    (fold : ∀ f u, Join w f u → (model N).M.out (Tree.bind send recv) u =
      (model N).M.out (Tree.ret x) u)
    (a : (model N).M.Exits send w B y v) (b : (model N).M.Exits (recv y) v E x w)
    (db : Disjoint (B ∪ E) G) (j : Join q r v) (hq : Disjoint q.dom G) (hr : supp (𝔸 := N) r ⊆ G) :
    ¬ supp (𝔸 := N) y ⊆ G :=
  Proofs.payload_support hx scope fold a b db j hq hr

end Runs

open RecordBasis EntryExchange HeapTypicality
variable {Γ : Ctx sig} {γ : (model N).env Γ} {l k : sig.LTy} {Y : sig.Ty}
    {K L R : LTyR (model N) Γ l} {U V : LTyR (model N) Γ k}
    {W : LTyR (model N) (Y :: Γ) k}
    {send : RTm (model N) Γ k (.lab l)} {recv : RTm (model N) Γ l (.lab k)}

/-! ## Reversible changes of the argument and owned heap -/

/-- If the whole heap owns no ambient address, the same new argument and
whole heap work for *every* admitted decomposition.
The frame is unchanged, and every applicable receiver typing reflects
saturated membership back to the old part. -/
theorem factor_frames {x : (model N).lab l} {w : Heap N}
    (hx : ¬ supp (𝔸 := N) x ⊆ supp γ) (vacant : Disjoint w.dom (supp γ))
    (inh : w ∈ SepAlg.star (L.at γ x) Set.univ)
    (pack : TypLab U send L) (fold : AgreeLab (.slet recv send) .stoup L) :
    ∃ y v, ¬ supp (𝔸 := N) y ⊆ supp γ ∧ Disjoint v.dom (supp γ) ∧
      ∀ p f, p ∈ L.at γ x → Join p f w →
        ∃ q, q ∈ U.at γ y ∧ Join q f v ∧
          ∀ (R : LTyR (model N) Γ l) (V : LTyR (model N) Γ k), TypLab (R.star .top) recv V →
            q ∈ SepAlg.star (V.at γ y) Set.univ → p ∈ SepAlg.star (R.at γ x) Set.univ :=
  Proofs.factor_frames hx vacant inh pack fold

/-- Both sides of an exclusive conflict survive the same change of representation.
Each receiver typing may admit arbitrary extra resources at its exits. -/
theorem conflict_preserved (h : ConflictAt L R γ)
    (pack : TypLab ((U.meet V).star .top) send (L.meet R))
    (left : TypLab (L.star .top) recv U) (right : TypLab (R.star .top) recv V)
    (fold : AgreeLab (.slet recv send) .stoup (L.meet R)) : ConflictAt U V γ :=
  Proofs.conflict_preserved h pack left right fold

/-- The sender's typing suffices, even without a separate receiver typing. -/
theorem missing_preserved (h : MissingName L γ)
    (pack : TypLab (U.star .top) send L)
    (fold : AgreeLab (.slet recv send) .stoup L) : MissingName U γ :=
  Proofs.missing_preserved h pack fold

/-! ## Tests on minimal heaps and individual entries -/

variable {A : sig.Ty} {x : (model N).ty A} {P Q : Assn (model N) (A :: Γ)} {p : Heap N}

/-- Frames can contain both an admitted footprint and a renamed copy
requiring a different argument. -/
theorem ambiguous_of_disjoint (off : Disjoint p.dom (supp γ)) (hx : ¬ supp (𝔸 := N) x ⊆ supp γ)
    (h : p ∈ P.sat (γ, x)) : p ∈ (ambiguous P).sat (γ, x) :=
  Proofs.ambiguous_of_disjoint off hx h

/-- Visibility, functional recovery and every first exchange fail here. -/
theorem not_staged (off : Disjoint p.dom (supp γ)) (hx : ¬ supp (𝔸 := N) x ⊆ supp γ)
    (h : p ∈ P.sat (γ, x)) : ¬ Staged P :=
  Proofs.not_staged off hx h

/-- An exclusive conflict at arbitrary owned parts persists after
minimizing both sides and removing name-free and unambiguous entries. -/
theorem conflict_core (hx : ¬ supp (𝔸 := N) x ⊆ supp γ)
    (h : Conflict (supp γ) (P.sat (γ, x)) (Q.sat (γ, x))) :
    Conflict (supp γ) (((core P Q).and P).sat (γ, x)) ((diff (core P Q) P).sat (γ, x)) :=
  Proofs.conflict_core hx h

/-- When the environment carries no names, every inhabited reduced test
has the required saturated conflict. -/
theorem conflict_of_reduced {φ ψ : Fx} (closed : supp (𝔸 := N) γ = ∅)
    (h : Reduced P Q) (active : ((P.or Q).sat (γ, x)).Nonempty) :
    ConflictAt (.arr A P φ) (.arr A Q ψ) γ :=
  Proofs.conflict_of_reduced closed h active

/-- Even restricting to the joint core does not enable cell exchanges. -/
theorem no_meet_entries (h : ConflictAt L R γ) :
    ¬ MeetEntries L R :=
  Proofs.no_meet_entries h

/-- No functional observation can choose an admissible side. -/
theorem no_cover (h : ConflictAt L R γ) : ¬ BaseRecordEquality.Covered L R :=
  Proofs.no_cover h

/-- Taking minimal heaps after hiding retains a missing name. -/
theorem no_ex_entries (h : MissingName W.ex γ) : ¬ ExEntries W :=
  Proofs.no_ex_entries h

/-- Even after an arbitrary reversible change, witnesses confined to the
environment cannot expose the argument or supply fresh packet keys. -/
theorem no_packet
    (small : ∀ y x, (W.at (γ, y) x).Nonempty → supp (𝔸 := N) y ⊆ supp γ)
    (h : MissingName W.ex γ) : ¬ WitnessPackets.Covered W :=
  Proofs.no_packet small h

/-! ## Underivability in the original 123-rule calculus -/

variable {m n d : Mode} {s : RTm (model N) Γ k (.lab l)} {r : RTm (model N) Γ l (.lab k)}

/-- A typing with an unsaturated stoup also suffices for each test. -/
theorem relax (p : Der (specs N) (effects N) (.lab m U s L)) :
    Der (specs N) (effects N) (.lab m (U.star .top) s L) :=
  Proofs.relax p

/-- Given these three typings for transporting and reflecting arbitrary
side equations, there is no derivation of the retraction at either specified target. -/
theorem no_meet_retraction (h : ConflictAt L R γ)
    (send : Der (specs N) (effects N) (.lab m ((U.meet V).star .top) s (L.meet R)))
    (left : Der (specs N) (effects N) (.lab n (L.star .top) r U))
    (right : Der (specs N) (effects N) (.lab d (R.star .top) r V))
    (target : MeetEntries U V ∨ BaseRecordEquality.Covered U V) :
    ¬ Der (specs N) (effects N) (.eqLab K (.slet r s) .stoup (L.meet R)) :=
  Proofs.no_meet_retraction h send left right target

/-- The source can be any hidden domain. The target witness sort can change.
Use the witness support test only if trying to finish via a covering packet. -/
theorem no_ex_retraction (h : MissingName L γ)
    (send : Der (specs N) (effects N) (.lab m (W.ex.star .top) s L))
    (target : ExEntries W ∨
      (∀ y x, (W.at (γ, y) x).Nonempty → supp (𝔸 := N) y ⊆ supp γ) ∧ WitnessPackets.Covered W) :
    ¬ Der (specs N) (effects N) (.eqLab K (.slet r s) .stoup L) :=
  Proofs.no_ex_retraction h send target

end SSA.EntryRetractions
