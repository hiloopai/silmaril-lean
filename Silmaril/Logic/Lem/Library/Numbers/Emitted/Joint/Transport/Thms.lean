module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Coordinates
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Parent

/-! # Projection laws, installed values and extension of an existing interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Core

namespace Coordinates

theorem hol_iff (z : Rat) (n : Rat → Int) (b : Rat → Nat) :
    hol z n b ↔ n = Rat.num ∧ b = Rat.den := Proofs.hol_iff z n b

theorem isabelle_iff (p : Rat → Int × Int) :
    isabelle p ↔ p = fun x => (x.num,denominator x) := Proofs.isabelle_iff p

theorem installed_eq {t ss} {d : Standard.Linked t ss} (on : t = .hol ∨ t = .isabelle) (L : Source.Entries d) :
    installed L = fun x => (x.num,denominator x) := by
  funext x; unfold installed
  rw [Source.Entries.installed on L .num,Source.Entries.installed on L .den]; rfl

/-- The reduction laws are necessary and sufficient for agreement
with the source projections on every rational. -/
theorem hol_source {ss} {d : Standard.Linked .hol ss} (L : Source.Entries d)
    (z : Rat) (n : Rat → Int) (b : Rat → Nat) :
    hol z n b ↔ (fun x => (n x,Int.ofNat (b x))) = installed L := by
  rw [hol_iff,installed_eq (.inl rfl)]
  exact ⟨fun ⟨h,k⟩ => by rw [h,k]; rfl,fun h => ⟨funext fun x => congrArg Prod.fst (congrFun h x),
    funext fun x => Int.ofNat.inj (congrArg Prod.snd (congrFun h x))⟩⟩

theorem isabelle_source {ss} {d : Standard.Linked .isabelle ss} (L : Source.Entries d) (p : Rat → Int × Int) :
    isabelle p ↔ p = installed L := by rw [isabelle_iff,installed_eq (.inr rfl)]

/-- These are the very same typed references used by the numerical model. -/
theorem hol_equations (z : Rat) (n : Rat → Int) (b : Rat → Nat) :
    hol z n b ↔ Equations false num n ∧ Equations false den b := by
  erw [hol_iff,equations_iff,equations_iff,Proofs.numerator_eq,Proofs.denominator_eq]; rfl

theorem isabelle_equations (p : Rat → Int × Int) :
    isabelle p ↔ Equations true pair p := by
  erw [isabelle_iff,equations_iff,Proofs.pair_eq]; rfl

end Coordinates

namespace Hol

variable {c : Claim} {m : Meaning}

def ratN := (declaration? Coordinates.num (.arr .rat .int)).get (by exact Coordinates.Proofs.ratN_visible)
def ratD := (declaration? Coordinates.den (.arr .rat .nat)).get (by exact Coordinates.Proofs.ratD_visible)

/-- Read both parameters from the installed Num projections themselves. -/
theorem Raw.installed {ss xs} {d : Standard.Linked .hol ss} (u : Raw c) (o : Paired d c xs)
    (ok : Aligned m (Lem.ToHOL.refs u.term.term)) :
    u.term.lower.closed ((kernel m).restrict signature)
        (fun x => (Coordinates.installed o.source.L x).1) (fun x => (Coordinates.installed o.source.L x).2) =
      original o.named.claim := by
  rw [Coordinates.installed_eq (.inl rfl)]
  exact (u.distinguished ok).1.trans (o.named.holds_iff.mp o.source.holds).symm

theorem projections_iff (z : Rat) {s t} (n : Declaration Coordinates.num s) (b : Declaration Coordinates.den t) :
    Coordinates.hol z (n.pull m) (b.pull m) ↔ n.Law m ∧ b.Law m :=
  (Coordinates.hol_equations z _ _).trans (and_congr (n.equations_iff m) (b.equations_iff m))

/-- Agreement on the original two functions, after the printed natural-to-integer conversion. -/
theorem projections_source_iff {ss s t} {d : Standard.Linked .hol ss} (L : Source.Entries d)
    (n : Declaration Coordinates.num s) (b : Declaration Coordinates.den t) :
    n.Law m ∧ b.Law m ↔ (fun x => (n.pull m x,Int.ofNat (b.pull m x))) = Coordinates.installed L :=
  (projections_iff 0 n b).symm.trans (Coordinates.hol_source L 0 _ _)

/-- Both declarations occur in each of the compared closed terms. -/
theorem projections_used {ss xs} {d : Standard.Linked .hol ss} (o : Paired d c xs)
    (x : Resolved ⟨.projection,xs⟩ .bool) :
    Coordinates.num ∈ Lem.ToHOL.refs x.term ∧ Coordinates.den ∈ Lem.ToHOL.refs x.term :=
  Coordinates.Proofs.projections o x

theorem projections_source {ss xs s t} {d : Standard.Linked .hol ss} (o : Paired d c xs)
    (x : Resolved ⟨.projection,xs⟩ .bool) (ok : Aligned m (Lem.ToHOL.refs x.term))
    (n : Declaration Coordinates.num s) (b : Declaration Coordinates.den t) :
    (fun r => (n.pull m r,Int.ofNat (b.pull m r))) = Coordinates.installed o.source.L := by
  obtain ⟨hn,hb⟩ := projections_used o x
  exact (projections_source_iff o.source.L n b).mp ⟨ok _ hn _ n,ok _ hb _ b⟩

/-- Plug the model's actual RATN and converted RATD into the open term. -/
theorem Raw.projected {ss xs s t} {d : Standard.Linked .hol ss} (u : Raw c)
    (o : Paired d c xs) (x : Resolved ⟨.projection,xs⟩ .bool)
    (hx : Aligned m (Lem.ToHOL.refs x.term)) (hu : Aligned m (Lem.ToHOL.refs u.term.term))
    (n : Declaration Coordinates.num s) (b : Declaration Coordinates.den t) :
    u.term.lower.closed ((kernel m).restrict signature) (n.pull m) (fun r => Int.ofNat (b.pull m r)) =
      original o.named.claim := by
  have h := u.installed o hu
  rw [← projections_source o x hx n b] at h
  exact h

/-- Keep a parent on every visible principal declaration and all its
substitutions. Check its equations only where the requested instances overlap. -/
theorem extend_iff (rs : List (Ref F 0)) (m : Meaning) (P : HOL4.Signature O)
    (known : ∀ r ∈ rs, (value? false (name r) r.type).isSome) :
    (∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ Aligned n rs) ↔ Compatible rs P m :=
  Proofs.extend_iff rs m P known

theorem satisfiedOn_iff {cs x y} : SatisfiedOn cs x y m ↔ Aligned m (used cs x y) :=
  Proofs.satisfiedOn_iff

/-- The criterion concerns aligned satisfaction, including the two
counterexamples. Truth of the closed batch alone is weaker. -/
theorem extend_joint_iff (cs : List Certified) (x : Raw .negative) (y : Raw .reduced)
    (m : Meaning) (P : HOL4.Signature O) :
    (∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ SatisfiedOn cs x y n) ↔
      Compatible (used cs x y) P m := by
  simp only [satisfiedOn_iff]
  exact extend_iff _ _ _ Proofs.known

end Hol

namespace Slots
universe u

/-- Agreement at the actual ground quotient_of slot. -/
theorem quotient_source_iff {ss rows} {d : Standard.Linked .isabelle ss} (L : Source.Entries d)
    (N : (room.{u} rows).Mod) (E : Lem.ToHOL.AtomEquiv Native.D ((used rows).layout (locals rows)) Fin.elim0 N.obj.as.object) :
    Equations true Coordinates.pair (pull N E Coordinates.pair) ↔
      pull N E Coordinates.pair = Coordinates.installed L :=
  (Coordinates.isabelle_equations _).symm.trans (Coordinates.isabelle_source L _)

theorem quotient_used {ss c xs rows} {d : Standard.Linked .isabelle ss} (o : Paired d c xs)
    (hit : Row.mk .projection xs ∈ rows) : Coordinates.pair ∈ (used rows).instances :=
  Coordinates.Proofs.quotient o hit

theorem quotient_source {ss c xs rows} {d : Standard.Linked .isabelle ss} (o : Paired d c xs)
    (hit : Row.mk .projection xs ∈ rows)
    (N : (room.{u} rows).Mod) (E : Lem.ToHOL.AtomEquiv Native.D ((used rows).layout (locals rows)) Fin.elim0 N.obj.as.object)
    (ok : ∀ r ∈ (used rows).instances, Equations true r (pull N E r)) :
    pull N E Coordinates.pair = Coordinates.installed o.source.L :=
  (quotient_source_iff o.source.L N E).mp (ok _ (quotient_used o hit))

end Slots
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
