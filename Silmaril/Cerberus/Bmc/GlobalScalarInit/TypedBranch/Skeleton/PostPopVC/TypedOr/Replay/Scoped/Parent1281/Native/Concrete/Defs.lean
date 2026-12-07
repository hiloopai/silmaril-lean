module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete

open Bounds.Realization (Ptr Addr)
open Bounds.Realization.Lower (ambient WireDecl)
open Silmaril.Logic.Smt.Uflia (Carriers SortCode)

def user (other : Carriers String) (n : String) : Type :=
  if n = "Ptr_PNVI" then Body1.Pointer Int else if n = "Addr_PNVI" then Int else other.user n

def carriers (other : Carriers String) : Carriers String := ⟨user other, by
  intro n
  unfold user
  split
  · exact ⟨.null⟩
  split
  · exact ⟨0⟩
  exact other.nonempty n⟩

abbrev Assignment (p : LinkedPacket) (other : Carriers String) :=
  ∀ {n : Nat} {inputs : Fin n → SortCode String} {out : SortCode String},
    WireDecl p n inputs out → ((i : Fin n) → (carriers other).value (inputs i)) →
      (carriers other).value out

theorem pointerType (other : Carriers String) : (carriers other).value Ptr = Body1.Pointer Int := by
  change user other "Ptr_PNVI" = _
  simp [user]

theorem addressType (other : Carriers String) : (carriers other).value Addr = Int := by
  change user other "Addr_PNVI" = _
  simp [user]

def pointer (other : Carriers String) : (carriers other).value Ptr → Body1.Pointer Int :=
  cast (pointerType other)

def address (other : Carriers String) : (carriers other).value Addr → Int :=
  cast (addressType other)

def allocated (other : Carriers String) (z : Int) (a : (carriers other).value Addr) :
    (carriers other).value Ptr :=
  cast (pointerType other).symm (.allocated z (address other a))

/-- One typed interpretation for all packet-indexed heads. Give the exact
allocated head its constructor semantics; read every other head from the
same assignment. Arity, domain and codomain are checked before dispatch. -/
noncomputable def operation {p : LinkedPacket} {other : Carriers String} (base : Assignment p other)
    {n : Nat} {inputs : Fin n → SortCode String} {out : SortCode String}
    (d : WireDecl p n inputs out) (xs : (i : Fin n) → (carriers other).value (inputs i)) :
    (carriers other).value out := by
  classical
  by_cases hn : n = 2
  · subst n
    by_cases hi : inputs = allocInputs
    · subst inputs
      by_cases ho : out = Ptr
      · subst out
        exact if d.val = pnviAllocated then allocated other (xs 0) (xs 1) else base d xs
      · exact base d xs
    · exact base d xs
  · exact base d xs

noncomputable def model {p : LinkedPacket} (other : Carriers String) (base : Assignment p other) : UModel (ambient p) :=
  ⟨carriers other, fun d xs => operation base d xs⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete
