module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Thms

/-! Value histories for SC♭ in Neel Krishnaswami's *ssa-v2*, cas.md §2.
The current value comes first. Store earlier messages newest first,
including duplicates but omitting gaps, timestamps and views. -/

@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

structure Trail (𝔸 : Type) where
  last : Val 𝔸
  past : List (Val 𝔸)

namespace Trail
variable {𝔸 : Type}

def one (v : Val 𝔸) : Trail 𝔸 := ⟨v, []⟩
def values (r : Trail 𝔸) := r.last :: r.past
def push (r : Trail 𝔸) (v : Val 𝔸) : Trail 𝔸 := ⟨v, r.values⟩

instance : MulAction (FinPerm 𝔸) (Trail 𝔸) where
  smul π r := ⟨π • r.last, r.past.map (π • ·)⟩
  one_smul r := by change mk (1 • r.last) (r.past.map (1 • ·)) = r; simp
  mul_smul π ρ r := by
    change mk _ _ = mk (π • ρ • r.last) ((r.past.map (ρ • ·)).map (π • ·))
    simp [mul_smul, List.map_map, Function.comp_def]

/-- All entries strictly before the indicated timestamp. -/
def before (h : Hist 𝔸) : ℕ → List (Val 𝔸)
  | 0 => []
  | t + 1 => match h.msg t with
    | some e => e.1 :: before h t
    | none => before h t

noncomputable def ofHist (h : Hist 𝔸) : Trail 𝔸 := ⟨h.lastVal, before h h.lastTs⟩

end Trail
end Silmaril.SSA.MixedSCBounds
