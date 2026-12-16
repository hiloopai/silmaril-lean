module

public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Defs

/-!
# Resources of the relay

Lock invariants for the relay in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open SepAlg
open scoped ProdAlg

/-- The cell remaining after halving a whole share `i` times. -/
def fraction (i : ℕ) (b : Bool) (f : Formula) : LCell Formula :=
  ⟨1 / 2 ^ i, b, f, one_div_pos.mpr (pow_pos two_pos _),
    (div_le_one₀ (pow_pos two_pos _)).2 (one_le_pow₀ (by norm_num))⟩

def handling (wire : ℤ) (i : ℕ) (b : Bool) : PartR :=
  cell World wire (fraction i b .channel)

def sealPart (y : ℤ) (c : Credit) (i : ℕ) : PartR :=
  cell World y (fraction i false (.credential c))

/-- A certificate travels with the entire held cell of its lock. -/
def badge (ℓ y x : ℤ) (n : ℕ) : PartR :=
  cell World ℓ (LCell.full true (.sign y x n))

def attachment : Msg → PartR
  | .proof ℓ y x n => badge ℓ y x n
  | _ => emp

def payload (m : Msg) : PartR := (some ⟨m⟩, (attachment m).2)

/-- The channel carries one message. To release a certificate lock, a
thread must deposit half of a credential permitting the named level. -/
def sem : Formula → Set PartR
  | .channel => Set.range payload
  | .done => ∅
  | .credential _ => {emp}
  | .sign y x n => {r | ∃ c, permits c x n ∧ r = sealPart y c 1}
  | .send wire y c i => {r | Join (handling wire i false) (sealPart y c 0) r}

end SSA.LocalDivergence.Relay
