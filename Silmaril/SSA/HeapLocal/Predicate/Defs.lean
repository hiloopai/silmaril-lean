module

public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/-! # The frame-preserving precondition from Neel Krishnaswami's heap note §5.4 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA _root_.SSA.SepAlg
variable {W U V Z : Type}

abbrev Prog (W U : Type) := W → Set (W × U)

def ret (x : U) : Prog W U := fun w => {(w, x)}

def bind (c : Prog W U) (f : U → Prog W V) : Prog W V :=
  fun w => {p | ∃ h x, (h, x) ∈ c w ∧ p ∈ f x h}

def keep (x : U) (d : Prog W V) : Prog W (U × V) :=
  fun w => {p | p.2.1 = x ∧ (p.1, p.2.2) ∈ d w}

def reindex (f : U → V) (c : Prog W U) : Prog W V := bind c (ret ∘ f)

def forward (c : Prog W U) (d : Prog W V) : Prog W (U × V) :=
  bind c (fun x => keep x d)

def backward (c : Prog W U) (d : Prog W V) : Prog W (U × V) :=
  fun w => {p | (p.1, (p.2.2, p.2.1)) ∈ forward d c w}

theorem forward_iff (c : Prog W U) (d : Prog W V) (w h : W) (x : U) (y : V) :
    (h, (x, y)) ∈ forward c d w ↔ ∃ m, (m, x) ∈ c w ∧ (h, y) ∈ d m := by
  simp [forward, bind, keep]

theorem backward_iff (c : Prog W U) (d : Prog W V) (w h : W) (x : U) (y : V) :
    (h, (x, y)) ∈ backward c d w ↔ ∃ m, (m, y) ∈ d w ∧ (h, x) ∈ c m :=
  forward_iff d c w h y x

variable [SepAlg W]

def post (P : U → Set W) (Q : V → Set W) (p : U × V) : Set W := star (P p.1) (Q p.2)

/-- Every framed run has at least one result, and *each* result leaves the frame intact.
The owned result may depend on the frame. -/
def wp (c : Prog W U) (P : U → Set W) : Set W :=
  {h | ∀ g w, Join h g w → (c w).Nonempty ∧
    ∀ k x, (k, x) ∈ c w → ∃ v, v ∈ P x ∧ Join v g k}

end Silmaril.SSA.HeapLocal.Predicate
