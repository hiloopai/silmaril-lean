module

public import Silmaril.SSA.EntryRetractions.Thms
public import Silmaril.SSA.RecordBasis.Example.Thms

/-! Test the empty context with a location argument and one cell
at an arbitrary address, as in Silmaril.SSA.RecordBasis.Example.Thms. -/

@[expose] public noncomputable section
namespace SSA.EntryRetractions.Client
open Ref Nom SSA.Std SepAlg RecordBasis EntryExchange HeapTypicality RecordObstruction
open RecordBasis.Example (Loc)

abbrev side (n : ℕ) : LTyR (model ℕ) [] (.arr Loc) := .arr Loc (RecordBasis.Example.cell n) .none

theorem cells {m n : ℕ} (h : m ≠ n) : ConflictAt (side m) (side n) () :=
  conflict_of_reduced (x := 0) (supp_punit ()) (Example.cells_reduced h)
    ⟨Heap.single 1 (.num m), .inl ⟨1, rfl⟩⟩

theorem enabled : MissingName ((side 0).meet (side 1)) () := by
  obtain ⟨x, hx, p, hp, _⟩ := cells Nat.zero_ne_one
  exact ⟨x, hx, p, .inl hp, by rw [supp_punit]; simp⟩

theorem bit (b : (model ℕ).ty Bit) : supp (𝔸 := ℕ) b = ∅ := by
  cases b with
  | inl x => exact (Res.supp_inl x).trans (supp_punit x)
  | inr x => exact (Res.supp_inr x).trans (supp_punit x)

local notation "D" => Der (specs ℕ) (effects ℕ)
variable {k : sig.LTy} {U V : LTyR (model ℕ) [] k}
    {W : LTyR (model ℕ) [Bit] k} {m n : Mode}
    {s : RTm (model ℕ) [] k (.lab (.arr Loc))} {r : RTm (model ℕ) [] (.arr Loc) (.lab k)}

/-- Arbitrary representation, including side tags, a fresh packet key
and temporary heap storage. The typings can even be partial. -/
theorem meet_test (send : D (.lab m (U.meet V) s ((side 0).meet (side 1))))
    (left : D (.lab n (side 0) r U)) (right : D (.lab n (side 1) r V))
    (test : MeetEntries U V ∨ BaseRecordEquality.Covered U V) :
    ¬ D (.eqLab ((side 0).meet (side 1)) (.slet r s) .stoup ((side 0).meet (side 1))) :=
  no_meet_retraction (cells Nat.zero_ne_one) (relax send) (relax left) (relax right) test

/-- The target still has a bit witness but may use *any* record.
No receiver typing is assumed. -/
theorem hide_test (send : D (.lab m W.ex s ((side 0).meet (side 1))))
    (test : ExEntries W ∨ WitnessPackets.Covered W) :
    ¬ D (.eqLab ((side 0).meet (side 1)) (.slet r s) .stoup ((side 0).meet (side 1))) :=
  no_ex_retraction enabled (relax send) (test.imp_right fun c => ⟨fun y _ _ => by rw [bit]; simp, c⟩)

-- The same two sides admit the identity retraction when the target test is dropped.
example : D (.eqLab ((side 0).meet (side 1)) (.slet .stoup .stoup) .stoup ((side 0).meet (side 1))) :=
  .stoupBetaLab (.sletLab .stoup .stoup) .stoup

-- For these particular clients the equation at the union is derivable.
example : EqAt (.arr Loc ((RecordBasis.Example.cell 0).or (RecordBasis.Example.cell 1)) .none)
    (.snd (.pair .stoup .stoup)) .stoup ((RecordBasis.Example.cell 0).or (RecordBasis.Example.cell 1)) :=
  .andBeta2 (.snd (.pair .stoup .stoup)) .stoup

end SSA.EntryRetractions.Client
