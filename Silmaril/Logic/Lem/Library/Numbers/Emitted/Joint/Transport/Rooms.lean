module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Transfer
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Rooms

/-! # Transport numerical comparisons into larger source and target signatures -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Standard.VerifiedTargets.Emitted.Joint (hol4_map_iff)
open CategoryTheory (homOfLE)
variable {ss k} {p : Row} {A : Development.Signature}

namespace Hol
variable {T : HOL4.Signature O} (h : signature ≤ T) {m : Meaning}

/-- A common visible extension also requires the principal schemes to agree. -/
theorem extend_visible_iff (cs : List Certified) (x : Raw .negative) (y : Raw .reduced)
    (m : Meaning) (P : HOL4.Signature O) :
    ((∃ T, signature ≤ T ∧ P ≤ T) ∧
      ∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ SatisfiedOn cs x y n) ↔
      (∀ q s t, signature.lookup q = some s → P.lookup q = some t → s = t) ∧
        Compatible (used cs x y) P m :=
  and_congr (Proofs.common_iff P) (extend_joint_iff cs x y m P)

theorem SatisfiedOn.map {cs x y} (ok : SatisfiedOn cs x y m) :
    ¬ (HOL4.room T).Sat (.mk ((kernel m).restrict T)) ((universal x.term).map h) ∧
    ¬ (HOL4.room T).Sat (.mk ((kernel m).restrict T)) ((universal y.term).map h) ∧
    ∀ z ∈ cs, (HOL4.room T).Sat (.mk ((kernel m).restrict T)) (z.read.lower.map h) :=
  ⟨fun e => ok.2.1.2 ((hol4_map_iff h _ _).mp e),
   fun e => ok.2.2.1.2 ((hol4_map_iff h _ _).mp e),
   fun z hz => (hol4_map_iff h _ _).mpr (ok.2.2.2 z hz)⟩

theorem Resolved.source_map_iff {d : Standard.Linked .hol ss} (x : Resolved p .bool)
    (o : Compared d k p) (q : Shallow.NamedClaim d.development k) (ok : Aligned m (Lem.ToHOL.refs x.term))
    (f : Development.Embedding (Development.adapted d.development) A) (L : A.Model) :
    (HOL4.room T).Sat (.mk ((kernel m).restrict T)) (x.lower.map h) ↔
      ((Development.assertion q.claim).map f.hom).holds L.val :=
  ((hol4_map_iff h _ _).trans (x.source_iff o q ok)).trans
    ((Standard.VerifiedTargets.Emitted.Joint.source_iff q f L).trans q.holds_iff).symm

end Hol

namespace Slots
universe u
variable {rows : List Row} {T : Institution.Metatheory.HolSig}

/-- Inclusion preserves the slots of the common numerical layout. -/
theorem source_map_iff {d : Standard.Linked .isabelle ss} (o : Compared d k p)
    (q : Shallow.NamedClaim d.development k) (hit : p ∈ rows) {v} (e : p.term? true .bool = some v)
    (h : ((used rows).layout (locals rows)).sign ≤ T) (Z : (Isabelle.HOL.inst.{u}.I.obj T).Mod)
    (ok : Aligned (rows := rows) ((Isabelle.HOL.inst.{u}.I.map (homOfLE h)).mod.obj Z))
    (f : Development.Embedding (Development.adapted d.development) A) (L : A.Model) :
    (Isabelle.HOL.inst.{u}.I.obj T).Sat Z ((sentence hit e).map h) ↔
      ((Development.assertion q.claim).map f.hom).holds L.val :=
  (((Isabelle.HOL.inst.I.map (homOfLE h)).sat Z _).trans (source_iff o q ok hit e)).trans
    ((Standard.VerifiedTargets.Emitted.Joint.source_iff q f L).trans q.holds_iff).symm

end Slots
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
