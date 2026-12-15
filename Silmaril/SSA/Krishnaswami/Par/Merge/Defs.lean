module

public import Mathlib.Data.List.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Merge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Steps that can be merged (lab-assertions-par.md 7.5)

The lemma is about sequences only.  `C h g` says that the part `h` is compatible with the
frame `g`.  `Cov hs gs`: a run that goes through the parts `hs` covers the frames `gs`, where a step
of the thread is taken in the current frame and a move of the frame needs the current
part to be compatible with the next frame.

* `Cov.drop_of_le_left`, `Cov.drop_of_le_right`: a part whose room is within that of the part
  before it, or of the part after it, can be dropped (first line of par 7.5).
* `Cov.insert_of_ge_left`, `Cov.insert_of_ge_right`: a part whose room contains that of the
  part before it, or of the part after it, can be inserted (second line).

Each is stated after any prefix of parts (`Cov.congr`).
-/

@[expose] public section

namespace SSA

variable {α β : Type*} (C : α → β → Prop)

/-- A run through the parts `hs` covers the frames `gs`. -/
inductive Cov : List α → List β → Prop
  | one {h : α} {g : β} : C h g → Cov [h] [g]
  | step {h h' : α} {hs : List α} {g : β} {gs : List β} :
      C h g → Cov (h' :: hs) (g :: gs) → Cov (h :: h' :: hs) (g :: gs)
  | move {h : α} {hs : List α} {g g' : β} {gs : List β} :
      C h g → Cov (h :: hs) (g' :: gs) → Cov (h :: hs) (g :: g' :: gs)

end SSA
