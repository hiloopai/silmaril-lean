module

public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRSmul.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolScript.lean
   Revision e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

/-- One observer event records its fresh names, label, acceptance flag and resulting part. -/
structure SRec (𝔸 W Fml X : Type u) : Type u where
  made : Finset 𝔸
  lbl : MvLbl 𝔸 W Fml X
  acc : Bool
  part : Part 𝔸 W Fml

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The identity permutation leaves a finite set unchanged. -/
theorem FinPerm.map_one' (B : Finset 𝔸) : B.map (1 : FinPerm 𝔸).toEmbedding = B :=
  FinPerm.map_eq_of_fixes fun _ _ => rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- Mapping by a product composes the two changes of names. -/
theorem FinPerm.map_mul' (π ρ : FinPerm 𝔸) (B : Finset 𝔸) :
    B.map (π * ρ).toEmbedding = (B.map ρ.toEmbedding).map π.toEmbedding := by
  rw [Finset.map_map]
  rfl

namespace SRec

instance : SMul (FinPerm 𝔸) (SRec 𝔸 W Fml X) where
  smul π r := ⟨r.made.map π.toEmbedding, π • r.lbl, r.acc, π • r.part⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Rename the event and its resulting part while retaining the flag. -/
theorem smul_def (π : FinPerm 𝔸) (r : SRec 𝔸 W Fml X) :
    π • r = ⟨r.made.map π.toEmbedding, π • r.lbl, r.acc, π • r.part⟩ :=
  rfl

instance : MulAction (FinPerm 𝔸) (SRec 𝔸 W Fml X) where
  one_smul r := by
    rw [smul_def, FinPerm.map_one', one_smul, one_smul]
  mul_smul π ρ r := by
    rw [smul_def, smul_def, smul_def, FinPerm.map_mul', mul_smul, mul_smul]

end SRec

/-- An initial observer part followed by a chronological list of records. -/
structure SHist (𝔸 W Fml X : Type u) : Type u where
  init : Part 𝔸 W Fml
  recs : List (SRec 𝔸 W Fml X)

namespace SHist

/-- The current observer part. -/
def part (h : SHist 𝔸 W Fml X) : Part 𝔸 W Fml :=
  match h.recs.getLast? with
  | some r => r.part
  | none => h.init

/-- Append one observer event. -/
def snoc (h : SHist 𝔸 W Fml X) (r : SRec 𝔸 W Fml X) : SHist 𝔸 W Fml X := ⟨h.init, h.recs ++ [r]⟩

instance : SMul (FinPerm 𝔸) (SHist 𝔸 W Fml X) where
  smul π h := ⟨π • h.init, h.recs.map (π • ·)⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Permute the initial part and all records. -/
theorem smul_def (π : FinPerm 𝔸) (h : SHist 𝔸 W Fml X) :
    π • h = ⟨π • h.init, h.recs.map (π • ·)⟩ := rfl

instance : MulAction (FinPerm 𝔸) (SHist 𝔸 W Fml X) where
  one_smul h := by
    rw [smul_def, one_smul]
    simp
  mul_smul π ρ h := by
    rw [smul_def, smul_def, smul_def, mul_smul, List.map_map]
    congr 1
    exact List.map_congr_left fun r _ => mul_smul π ρ r

end SHist

/-- Append a matching record. The extended history must be a permutation of a member of `H` fixing `G`.
The learned set may contain additional names. -/
def Script.Mv (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)) (q : SHist 𝔸 W Fml X) (B N : Finset 𝔸)
    (l : MvLbl 𝔸 W Fml X) (acc : Bool) (q' : SHist 𝔸 W Fml X) : Prop :=
  ∃ r : SRec 𝔸 W Fml X, q' = q.snoc r ∧ r.made = B ∧ B ⊆ N ∧
    r.lbl = l ∧ r.acc = acc ∧ ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧ ∃ h ∈ H, q' = π • h

/-- Use histories as the observer states of a native pool environment. -/
def Env.script (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)) : _root_.SSA.Pool.Env 𝔸 W Fml X where
  Q := SHist 𝔸 W Fml X
  part := SHist.part
  move := Script.Mv G H

/-- Use the history action for this environment's states. -/
instance Env.script.instMulAction (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)) :
    MulAction (FinPerm 𝔸) (Env.script G H).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (SHist 𝔸 W Fml X))

/-- Bound label allocations and the support of each appended record. -/
structure Script.Ok (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)) : Prop where
  fresh : ∀ (h : SHist 𝔸 W Fml X) (r : SRec 𝔸 W Fml X), h.snoc r ∈ H → r.lbl.made ⊆ r.made
  made : ∀ (h : SHist 𝔸 W Fml X) (r : SRec 𝔸 W Fml X), h.snoc r ∈ H → ∀ s : Finset 𝔸, G ⊆ s →
    Supports (↑s : Set 𝔸) h → Supports (↑(s ∪ r.made ∪ r.lbl.given) : Set 𝔸) r

namespace SHist

/-- History prefix with identical initial part. -/
def Pre (h h' : SHist 𝔸 W Fml X) : Prop := h.init = h'.init ∧ h.recs <+: h'.recs

end SHist

namespace Script

variable {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

/-- Generate a history by moves of an environment from a specified initial state. -/
inductive Gen (E : _root_.SSA.Pool.Env 𝔸 W Fml X) (q₀ : E.Q) : SHist 𝔸 W Fml X → E.Q → Prop
  | nil : Gen E q₀ ⟨E.part q₀, []⟩ q₀
  | snoc {h : SHist 𝔸 W Fml X} {q q' : E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} :
      Gen E q₀ h q → E.move q B N l acc q' → Gen E q₀ (h.snoc ⟨B, l, acc, E.part q'⟩) q'

/-- Histories generated from the initial state, allowing any final state. -/
def hists (E : _root_.SSA.Pool.Env 𝔸 W Fml X) (q₀ : E.Q) : Set (SHist 𝔸 W Fml X) := {h | ∃ q, Gen E q₀ h q}

end Script

end SSA.SC.Pool

namespace SSA.Pool
export _root_.SSA.SC.Pool (SRec SHist)
end SSA.Pool

namespace SSA.Pool.FinPerm
export _root_.SSA.SC.Pool.FinPerm (map_one' map_mul')
end SSA.Pool.FinPerm

namespace SSA.Pool.SRec
export _root_.SSA.SC.Pool.SRec (instSMulFinPerm smul_def instMulActionFinPerm mk made lbl acc part)
end SSA.Pool.SRec

namespace SSA.Pool.SHist
export _root_.SSA.SC.Pool.SHist (part snoc instSMulFinPerm smul_def instMulActionFinPerm Pre mk init recs)
end SSA.Pool.SHist

namespace SSA.Pool.Script
export _root_.SSA.SC.Pool.Script (Mv Ok Gen hists)
end SSA.Pool.Script

namespace SSA.Pool.Env
export _root_.SSA.SC.Pool.Env (script)
end SSA.Pool.Env

namespace SSA.Pool.Env.script
export _root_.SSA.SC.Pool.Env.script (instMulAction)
end SSA.Pool.Env.script

namespace SSA.Pool.Script.Ok
export _root_.SSA.SC.Pool.Script.Ok (mk fresh made)
end SSA.Pool.Script.Ok

namespace SSA.Pool.Script.Gen
export _root_.SSA.SC.Pool.Script.Gen (nil snoc)
end SSA.Pool.Script.Gen
