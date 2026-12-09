module

public import Silmaril.Prelude.Stream.Operations.Finite.Thms
public import Silmaril.Prelude.Stream.Finite.Views.Thms
public import Silmaril.Prelude.Stream.Operations.Thms

/-! The existing finite-view quotients use the shared indexed operations through
`Observed`. Converting to `Observed` reads the representative's length and getter.
Converting back uses a canonical zero tail. -/

@[expose] public section

namespace Silmaril.Streams

namespace FiniteView

/-- The bit prefix quotient of a coherent representation. -/
abbrev Prefix {α : Type} (rep : StreamRepresentation α) := Quotient (prefixSetoid rep)

namespace Prefix

variable {α : Type} {rep : StreamRepresentation α}

def toObserved (q : Prefix rep) : Observed Bool :=
  Quotient.liftOn q (fun s => Observed.ofIndexed s.toRaw.toIndexed)
    (fun _ _ h => Quotient.sound h)

def ofObserved (q : Observed Bool) : Prefix rep :=
  Quotient.mk _ (ofRaw rep q.toIndexed.toFiniteValid.toFiniteRaw)

theorem toList_toObserved (q : Prefix rep) :
    q.toObserved.toList = prefixQuotientEquiv rep q :=
  Quotient.ind (motive := fun (q : Prefix rep) => q.toObserved.toList = prefixQuotientEquiv rep q) (fun _ => rfl) q

theorem toList_ofObserved (q : Observed Bool) :
    prefixQuotientEquiv rep (ofObserved (rep := rep) q) = q.toList := by
  change (ofRaw rep q.toIndexed.toFiniteValid.toFiniteRaw).toRaw.toList = _
  rw [toRaw_ofRaw]
  exact (Indexed.toList_toFiniteValid _).trans (Observed.toList_toIndexed q)

/-- The shared indexed quotient presents the original bit prefix quotient. -/
def observedEquiv (rep : StreamRepresentation α) : Prefix rep ≃ Observed Bool where
  toFun := toObserved
  invFun := ofObserved
  left_inv q := (prefixQuotientEquiv rep).injective
    ((toList_ofObserved q.toObserved).trans (toList_toObserved q))
  right_inv q := Observed.eq_of_toList_eq
    ((toList_toObserved (ofObserved (rep := rep) q)).trans (toList_ofObserved q))

def cat (s t : Prefix rep) : Prefix rep := ofObserved (s.toObserved.cat t.toObserved)

def take (s : Prefix rep) (count : Nat) : Prefix rep := ofObserved (s.toObserved.take count)

def drop (s : Prefix rep) (count : Nat) : Prefix rep := ofObserved (s.toObserved.drop count)

def slice (s : Prefix rep) (start count : Nat) : Prefix rep :=
  ofObserved (s.toObserved.slice start count)

def memcpy (dst : Prefix rep) (dstStart : Nat) (src : Prefix rep) (srcStart count : Nat) :
    Prefix rep :=
  ofObserved (dst.toObserved.memcpy dstStart src.toObserved srcStart count)

def memset (dst : Prefix rep) (start count : Nat) (value : Bool) : Prefix rep :=
  ofObserved (dst.toObserved.memset start count value)

def memchr (s : Prefix rep) (start count : Nat) (value : Bool) : Option Nat :=
  s.toObserved.memchr start count value

def memcmp (s : Prefix rep) (start : Nat) (t : Prefix rep) (otherStart count : Nat) : Ordering :=
  s.toObserved.memcmp start t.toObserved otherStart count

def split (s : Prefix rep) : Prefix rep × Prefix rep :=
  let parts := s.toObserved.split
  (ofObserved parts.1, ofObserved parts.2)

end Prefix
end FiniteView

namespace ByteAlignedView

/-- The raw aligned byte prefix quotient. -/
abbrev Prefix := Quotient prefixSetoid

namespace Prefix

def toObserved (q : Prefix) : Observed UInt8 :=
  Quotient.liftOn q (fun s => Observed.ofIndexed s.toIndexed) fun s t h =>
    Quotient.sound ((toList_toIndexed s).trans
      ((congrArg ByteAligned.toBytes ((normalize_eq_iff s t).2 h)).trans (toList_toIndexed t).symm))

def ofAligned (s : ByteAligned) : ByteAlignedView :=
  ⟨FiniteView.ofRaw StreamRepresentation.byte s.val.toFiniteRaw, s.property⟩

def ofObserved (q : Observed UInt8) : Prefix :=
  Quotient.mk _ (ofAligned q.toIndexed.toByteAligned)

theorem toList_toObserved (q : Prefix) : q.toObserved.toList = prefixQuotientEquiv q :=
  Quotient.ind (motive := fun (q : Prefix) => q.toObserved.toList = prefixQuotientEquiv q) toList_toIndexed q

private theorem normalize_ofAligned (s : ByteAligned) : (ofAligned s).normalize = s := by
  apply Subtype.ext
  change (FiniteView.ofRaw StreamRepresentation.byte s.val.toFiniteRaw).toRaw.normalize = s.val
  rw [FiniteView.toRaw_ofRaw]
  exact FiniteValid.ofList_toList s.val

theorem toList_ofObserved (q : Observed UInt8) :
    prefixQuotientEquiv (ofObserved q) = q.toList := by
  change (ofAligned q.toIndexed.toByteAligned).normalize.toBytes = q.toList
  rw [normalize_ofAligned, Indexed.toBytes_toByteAligned, Observed.toList_toIndexed]

/-- The shared indexed quotient presents the original aligned byte prefix quotient. -/
def observedEquiv : Prefix ≃ Observed UInt8 where
  toFun := toObserved
  invFun := ofObserved
  left_inv q := prefixQuotientEquiv.injective
    ((toList_ofObserved q.toObserved).trans (toList_toObserved q))
  right_inv q := Observed.eq_of_toList_eq
    ((toList_toObserved (ofObserved q)).trans (toList_ofObserved q))

def cat (s t : Prefix) : Prefix := ofObserved (s.toObserved.cat t.toObserved)

def take (s : Prefix) (count : Nat) : Prefix := ofObserved (s.toObserved.take count)

def drop (s : Prefix) (count : Nat) : Prefix := ofObserved (s.toObserved.drop count)

def slice (s : Prefix) (start count : Nat) : Prefix :=
  ofObserved (s.toObserved.slice start count)

def memcpy (dst : Prefix) (dstStart : Nat) (src : Prefix) (srcStart count : Nat) :
    Prefix :=
  ofObserved (dst.toObserved.memcpy dstStart src.toObserved srcStart count)

def memset (dst : Prefix) (start count : Nat) (value : UInt8) : Prefix :=
  ofObserved (dst.toObserved.memset start count value)

def memchr (s : Prefix) (start count : Nat) (value : UInt8) : Option Nat :=
  s.toObserved.memchr start count value

def memcmp (s : Prefix) (start : Nat) (t : Prefix) (otherStart count : Nat) : Ordering :=
  s.toObserved.memcmp start t.toObserved otherStart count

def split (s : Prefix) : Prefix × Prefix :=
  let parts := s.toObserved.split
  (ofObserved parts.1, ofObserved parts.2)

end Prefix
end ByteAlignedView

end Silmaril.Streams
