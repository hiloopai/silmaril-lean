module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Institution

/-! # Comparing data returns of λ_lab classes and native λSSA exits -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational

open Silmaril.MLIR.Institution (Model Assignment Equation)
open Silmaril.MLIRSSA (sig packet)
open Observable (Maps push run Commutes)

variable {S : Vocabulary} {M N : Model S} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

def dataFields (M : Model S) (Δ : Fin m → S.Ty) :
    Assignment M.carrier Δ ≃ (packet (data ∘ Δ)).interp (carrier M) :=
  fields (standard M).carrier (data ∘ Δ)

/-- The complete relation at a packed input, including the exit tag. -/
def results (M : Model S) (t : Meaning S Γ Δ) (x : Assignment M.carrier Γ) :
    Set (PEmpty ⊕ (packet (data ∘ Δ)).interp (carrier M)) :=
  let F : (interp (standard M)).ctx (ports Γ) → _ := observe M t
  F (input (standard M) (data ∘ Γ) x)

theorem results_canonical (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (x : Assignment M.carrier Γ) :
    results M (canonical (lower u)) x = {Sum.inr (dataFields M Δ (run M u x))} :=
  (branch_value (standard M) (lower u) x).trans
    (congrArg (fun y => {Sum.inr (dataFields M Δ y)}) (funext fun i => denote_direct M (u i) x))

namespace Form

variable (b : Form)

def Returns (M : Model S) (u : b.Normal S Γ Δ) (x : Assignment M.carrier Γ)
    (y : Assignment M.carrier Δ) : Prop :=
  Sum.inr (dataFields M Δ y) ∈ results M (b.meaning u).val x

theorem returns_blocks (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (x : Assignment M.carrier Γ) (y : Assignment M.carrier Δ) :
    b.Returns M (b.blocks u) x y ↔ y = run M u x := by
  rw [Returns, meaning_blocks, results_canonical, Set.mem_singleton_iff, Sum.inr.injEq]
  exact (dataFields M Δ).injective.eq_iff

/-- Agreement on individual outputs of the two native semantics. -/
theorem returns_exits (c : Presentation) (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (x : Assignment M.carrier Γ) (y : Assignment M.carrier Δ) :
    b.Returns M (b.blocks u) x y ↔
      Silmaril.MLIRSSA.exits (standard M) (data ∘ Γ) (c.native (c.blocks u)) x 0 (encodeData M y) := by
  rw [returns_blocks, Observable.encoded_iff]
  exact ⟨fun h => ⟨rfl, h⟩, And.right⟩

def Transports (f : Maps M N) : Prop :=
  ∀ {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty} (u : b.Normal S Γ Δ)
    (x : Assignment M.carrier Γ) (y : Assignment M.carrier Δ),
    b.Returns M u x y → b.Returns N u (push f x) (push f y)

end Form

/-- Model-specific certificates suffice for arbitrary candidate classes,
even when their meanings are outside the provable compiler image. -/
theorem validate (M : Model S) (e : Equation S) (x y : Meaning S e.context e.results)
    (hx : observe M x = observe M (canonical (lower e.lhs)))
    (hy : observe M y = observe M (canonical (lower e.rhs))) :
    e.Holds M ↔ observe M x = observe M y := by
  rw [hx, hy]
  exact (agree M e).symm

end SSA.Indexed.MLIR.Regions.Relational
