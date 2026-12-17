module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Defs
import Silmaril.Proofs.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolTotBelow.lean
   Revision 18441d559317ae12b4923737e10daf7ca64b1f30. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- A tree of the total relation is valid on runs, for postconditions that grow with the names
known. -/
theorem _root_.SSA.Machine.SafeDTotRev.validRuns {tot : Prop}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    (h : M.SafeDTotRev tot sem lvl Q Sp D c p m O) :
    ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
      p :=
  _root_.SSA.Machine.SafeDTotRev.proof_validRuns hQ hSp h

/-- The total relation is inside (T↓): a tree is below itself. -/
theorem TotBelow.of_safeDTot (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (h : M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D c p m O) : TotBelow M sem lvl Q D c p m O :=
  TotBelow.proof_of_safeDTot hQ h

/-- (T↓) is a lower set of the order on runs. -/
theorem TotBelow.of_le (hle : LeRet M sem D c' c p) (h : TotBelow M sem lvl Q D c p m O) :
    TotBelow M sem lvl Q D c' p m O :=
  TotBelow.proof_of_le hle h

/-- The prefix clause is monotone in the relation on the upper tree. -/
theorem TotClBelow.mono {R R' : SafeRelDT 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p m O, R Q Sp D c p m O → R' Q Sp D c p m O)
    (h : TotClBelow M sem R Q Sp D c p m O) : TotClBelow M sem R' Q Sp D c p m O :=
  TotClBelow.proof_mono hR h

/-- Unfold the stage at `α` into validity and a smaller stage for either clause. -/
theorem totClO_iff {α : Ordinal.{u}} : TotClO M sem lvl α Q Sp D c p m O ↔
    ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
        p ∧
      ∃ β, β < α ∧ (M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D c p m O ∨
        TotClBelow M sem (TotClO M sem lvl β) Q Sp D c p m O) :=
  proof_totClO_iff

/-- A stage is in every later stage. -/
theorem TotClO.mono_rank {α α' : Ordinal.{u}} (h : α ≤ α')
    (hs : TotClO M sem lvl α Q Sp D c p m O) : TotClO M sem lvl α' Q Sp D c p m O :=
  TotClO.proof_mono_rank h hs

/-- (valid): a tree of (T⇓) is valid on runs. -/
theorem TotCl.validRuns (h : TotCl M sem lvl Q Sp D c p m O) :
    ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
      p :=
  TotCl.proof_validRuns h

/-- Either the total step or the prefix clause applies. See also `TotCl.validRuns`. -/
theorem TotCl.unfold (h : TotCl M sem lvl Q Sp D c p m O) :
    M.SafeDTFRev True sem lvl (TotCl M sem lvl) Q Sp D c p m O ∨
      TotClBelow M sem (TotCl M sem lvl) Q Sp D c p m O :=
  TotCl.proof_unfold h

/-- All of (T⇓) is in one stage: the tuples are the elements of a type. -/
theorem totCl_stage (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
    (X : Type u) [Nominal 𝔸 X] :
    ∃ α : Ordinal.{u}, ∀ (Q : PostT 𝔸 W Fml X) Sp D c p m O,
      TotCl M sem lvl Q Sp D c p m O → TotClO M sem lvl α Q Sp D c p m O :=
  proof_totCl_stage M sem lvl X

/-- (step): a tree that is valid on runs and has one unfolding of the total relation, with
(T⇓) for what comes after, is in (T⇓). -/
theorem TotCl.step
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
      (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c p)
    (h : M.SafeDTFRev True sem lvl (TotCl M sem lvl) Q Sp D c p m O) :
    TotCl M sem lvl Q Sp D c p m O :=
  TotCl.proof_step hv h

/-- (below): `c₀ ; k`, valid on runs, is in (T⇓) if `c₀ ≤ c₀'` on runs, for a thread that does
not stop, and `c₀' ; k` is in (T⇓).  The tree above may know more names. -/
theorem TotCl.below {Y : Type u} [Nominal 𝔸 Y] {c₀ c₀' : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} {D₁ : Finset 𝔸}
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
      (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D (c₀.bind k) p)
    (hD : D ⊆ D₁) (hk : FunSupports (↑D₁ : Set 𝔸) k) (hle : LeRet M sem D₁ c₀ c₀' p)
    (h : TotCl M sem lvl Q Sp D₁ (c₀'.bind k) p m O) :
    TotCl M sem lvl Q Sp D (c₀.bind k) p m O :=
  TotCl.proof_below hv hD hk hle h

/-- (T⇓) is a lower set of the order on runs, at the trees that are valid. -/
theorem TotCl.of_le {D₁ : Finset 𝔸}
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
      (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c' p)
    (hD : D ⊆ D₁) (hle : LeRet M sem D₁ c' c p) (h : TotCl M sem lvl Q Sp D₁ c p m O) :
    TotCl M sem lvl Q Sp D c' p m O :=
  TotCl.proof_of_le hv hD hle h

/-- Induction on (T⇓). -/
theorem TotCl.induction {P : SafeRelDT 𝔸 S W Fml X}
    (hstep : ∀ Q Sp D c p m O,
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        c p →
      M.SafeDTFRev True sem lvl
        (fun Q Sp D c p m O => TotCl M sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O) Q Sp D c p m O →
      P Q Sp D c p m O)
    (hbelow : ∀ Q Sp D c p m O,
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        c p →
      TotClBelow M sem
        (fun Q Sp D c p m O => TotCl M sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O) Q Sp D c p m O →
      P Q Sp D c p m O)
    (hs : TotCl M sem lvl Q Sp D c p m O) : P Q Sp D c p m O :=
  TotCl.proof_induction hstep hbelow hs

/-- The total relation is inside (T⇓). -/
theorem TotCl.of_safeDTot (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    (h : M.SafeDTotRev True sem lvl Q Sp D c p m O) : TotCl M sem lvl Q Sp D c p m O :=
  TotCl.proof_of_safeDTot hQ hSp h

/-- A pointwise witness gives hereditary closure when the lower tree is run-valid
at the original reservation and the return post grows with the names. -/
theorem TotBelow.totCl (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun _ => ∅) D c p)
    (h : TotBelow M sem lvl Q D c p m O) : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O :=
  TotBelow.proof_totCl hQ hv h

end SC.Pool

end SSA
