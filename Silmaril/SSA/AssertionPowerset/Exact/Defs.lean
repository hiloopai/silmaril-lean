module

public import Silmaril.SSA.AssertionPowerset.Simulation.Thms

/-! # Exactness and independence in the powerset model (M8) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB SSA.SepAlg

universe u
variable {H X Y : Type u} [SSA.SepAlg H]

/-- On safe inputs this is membership in the returned set. -/
def Out (c : Beh H X) (h : H) (x : X) (a : H) : Prop := (x, a) ∈ (c h).forget

/-- The demonic tests describe precisely the outcomes on an extension.
Taking the test constantly true also requires safety. -/
def Exact (S : Set H) (c : Beh H X) : Prop :=
  ∀ h ∈ S, ∀ g w, Join h g w → ∀ Q, Catastrophic.wp Q (c w) ↔
    ∀ x a, Out c h x a → ∀ v, Join a g v → Q (x, v)

def Compatible (a b : H) : Prop := ∃ w, Join a b w

/-- On finite maps this means domain inclusion, irrespective of the values. -/
def Grows (a b : H) : Prop := ∀ f, Compatible b f → Compatible a f

def NoFree (S : Set H) (c : Beh H X) : Prop := ∀ h ∈ S, ∀ x a, Out c h x a → Grows h a

def NoAlloc (S : Set H) (c : Beh H X) : Prop := ∀ h ∈ S, ∀ x a, Out c h x a → Grows a h

/-- Preserve the order of values supplied to the arbitrary continuation. -/
def Commutes (S : Set H) (c : Beh H X) (d : Beh H Y) : Prop :=
  ∀ (Z : Type u) (k : X → Y → Beh H Z),
    Agree S (seq c fun x => seq d (k x)) (seq d fun y => seq c fun x => k x y)

end Silmaril.SSA.AssertionPowerset
