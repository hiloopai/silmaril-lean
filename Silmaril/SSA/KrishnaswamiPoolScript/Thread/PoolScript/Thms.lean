module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolScript.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolScript.Thread.PoolScript

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolScript.lean
   Revision e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace SHist

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Renaming commutes with appending one event. -/
theorem smul_snoc (π : FinPerm 𝔸) (h : SHist 𝔸 W Fml X) (r : SRec 𝔸 W Fml X) :
    π • h.snoc r = (π • h).snoc (π • r) :=
  Proofs.SHist.smul_snoc π h r

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Taking the current part commutes with renaming. -/
theorem part_smul (π : FinPerm 𝔸) (h : SHist 𝔸 W Fml X) : (π • h).part = π • h.part :=
  Proofs.SHist.part_smul π h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- Recover both the prefix and last record from equality of extended histories. -/
theorem snoc_inj {h h' : SHist 𝔸 W Fml X} {r r' : SRec 𝔸 W Fml X} (e : h.snoc r = h'.snoc r') :
    h = h' ∧ r = r' :=
  Proofs.SHist.snoc_inj e

omit [Infinite 𝔸] in
/-- A common support for a history and a record supports their concatenation. -/
theorem supports_snoc {s : Set 𝔸} {h : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hh : Supports s h) (hr : Supports s r) : Supports s (h.snoc r) :=
  Proofs.SHist.supports_snoc hh hr

end SHist

namespace Script

variable {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}

omit [Infinite 𝔸] in
/-- Transport a script move by a permutation fixing the reserved names. -/
theorem Mv.smul {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : Mv G H q B N l acc q') (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) :
    Mv G H (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc (π • q') :=
  Proofs.Script.Mv.smul h π hπ

omit [Infinite 𝔸] in
/-- Undo the renaming on the entire extended history. -/
theorem Mv.back {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : Mv G H q B N l acc q') :
    ∃ (r : SRec 𝔸 W Fml X) (π₀ : FinPerm 𝔸), q' = q.snoc r ∧ r.made = B ∧ B ⊆ N ∧
      r.lbl = l ∧ r.acc = acc ∧ (∀ a ∈ G, π₀ a = a) ∧ (π₀⁻¹ • q).snoc (π₀⁻¹ • r) ∈ H :=
  Proofs.Script.Mv.back h

omit [Infinite 𝔸] in
/-- The observer learns all the names it makes. -/
theorem Mv.known {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : Mv G H q B N l acc q') : B ⊆ N :=
  Proofs.Script.Mv.known h

/-- Every allocation in the label is declared by the move. -/
theorem Mv.fresh (hH : Ok G H) {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : Mv G H q B N l acc q') : l.made ⊆ B :=
  Proofs.Script.Mv.fresh hH h

/-- Bound the new state and label by prior support, fresh names and names given by the pool. -/
theorem Mv.made (hH : Ok G H) {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : Mv G H q B N l acc q') {s : Finset 𝔸} (hG : G ⊆ s)
    (hq : Supports (↑s : Set 𝔸) q) :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) q' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l :=
  Proofs.Script.Mv.made hH h hG hq

end Script

/-- A script satisfying the record bounds defines a named observer. -/
theorem Env.script_named {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} (hH : Script.Ok G H) :
    (Env.script G H).Named G :=
  Proofs.Env.script_named hH

omit [DecidableEq 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- If every permutation fixing the support set preserves a finite set, the latter is contained in that
support. -/
theorem subset_of_map_fixed {s B : Finset 𝔸}
    (h : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → B.map π.toEmbedding = B) : B ⊆ s :=
  Proofs.subset_of_map_fixed h

namespace SHist

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- Every history is a prefix of itself. -/
theorem Pre.refl (h : SHist 𝔸 W Fml X) : Pre h h :=
  Proofs.SHist.Pre.refl h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- Compose two history prefixes. -/
theorem Pre.trans {h₁ h₂ h₃ : SHist 𝔸 W Fml X} (h : Pre h₁ h₂) (h' : Pre h₂ h₃) : Pre h₁ h₃ :=
  Proofs.SHist.Pre.trans h h'

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The original history precedes the extension. -/
theorem pre_snoc (h : SHist 𝔸 W Fml X) (r : SRec 𝔸 W Fml X) : Pre h (h.snoc r) :=
  Proofs.SHist.pre_snoc h r

omit [Infinite 𝔸] in
/-- A support for the extension also supports the prefix and final record. -/
theorem supports_of_snoc {s : Set 𝔸} {h : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hs : Supports s (h.snoc r)) : Supports s h ∧ Supports s r :=
  Proofs.SHist.supports_of_snoc hs

end SHist

namespace Script

variable {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- A generated history records the actual final observer part. -/
theorem Gen.part {q₀ q : E.Q} {h : SHist 𝔸 W Fml X} (hg : Gen E q₀ h q) : h.part = E.part q :=
  Proofs.Script.Gen.part hg

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- Recover the preceding state and observer move. -/
theorem Gen.of_snoc {q₀ q' : E.Q} {h : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hg : Gen E q₀ (h.snoc r) q') :
    ∃ q N, Gen E q₀ h q ∧ E.move q r.made N r.lbl r.acc q' ∧ r.part = E.part q' :=
  Proofs.Script.Gen.of_snoc hg

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- Each prefix is generated from the same initial state. -/
theorem Gen.pre {q₀ q : E.Q} {h h₁ : SHist 𝔸 W Fml X} (hg : Gen E q₀ h q) (hp : h₁.Pre h) :
    h₁ ∈ hists E q₀ :=
  Proofs.Script.Gen.pre hg hp

variable [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- Support of a generated history also supports the observer state under the naming hypotheses. -/
theorem Gen.supports (hN : E.Named G) {q₀ q : E.Q} (hq₀ : Supports (↑G : Set 𝔸) q₀)
    {h : SHist 𝔸 W Fml X} (hg : Gen E q₀ h q) {s : Finset 𝔸} (hG : G ⊆ s)
    (hs : Supports (↑s : Set 𝔸) h) : Supports (↑s : Set 𝔸) q :=
  Proofs.Script.Gen.supports hN hq₀ hg hG hs

/-- The histories of a named observer satisfy the script bounds. -/
theorem hists_ok (hN : E.Named G) {q₀ : E.Q} (hq₀ : Supports (↑G : Set 𝔸) q₀) :
    Ok G (hists E q₀) :=
  Proofs.Script.hists_ok hN hq₀

/-- Restrict the set of histories without losing the bounds. -/
theorem Ok.anti {H H' : Set (SHist 𝔸 W Fml X)} (h : Ok G H) (hH : H' ⊆ H) : Ok G H' :=
  Proofs.Script.Ok.anti h hH

end Script

section Replay

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- Choose one extended history before choosing the script parameters. Every script admitting all its
prefixes replays the same final reservation and pool. -/
theorem Script.replay
    (hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {q₀ q : E.Q}
    {h : SHist 𝔸 W Fml X} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hg : Script.Gen E q₀ h q) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) u') :
    ∃ h', Script.Gen E q₀ h' u'.2.2 ∧ h.Pre h' ∧ ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)),
      (∀ h₁ : SHist 𝔸 W Fml X, h₁.Pre h' → h₁ ∈ H) →
        (sys M sem (Env.script G H)).Reach (D, σ, h) (u'.1, u'.2.1, h') :=
  Proofs.Script.replay hkn hg hr

end Replay

end SSA.SC.Pool

namespace SSA.Pool.SHist
export _root_.SSA.SC.Pool.SHist (smul_snoc part_smul snoc_inj supports_snoc pre_snoc supports_of_snoc)
end SSA.Pool.SHist

namespace SSA.Pool.Script.Mv
export _root_.SSA.SC.Pool.Script.Mv (smul back known fresh made)
end SSA.Pool.Script.Mv

namespace SSA.Pool.Env
export _root_.SSA.SC.Pool.Env (script_named)
end SSA.Pool.Env

namespace SSA.Pool
export _root_.SSA.SC.Pool (subset_of_map_fixed)
end SSA.Pool

namespace SSA.Pool.SHist.Pre
export _root_.SSA.SC.Pool.SHist.Pre (refl trans)
end SSA.Pool.SHist.Pre

namespace SSA.Pool.Script.Gen
export _root_.SSA.SC.Pool.Script.Gen (part of_snoc pre supports)
end SSA.Pool.Script.Gen

namespace SSA.Pool.Script
export _root_.SSA.SC.Pool.Script (hists_ok replay)
end SSA.Pool.Script

namespace SSA.Pool.Script.Ok
export _root_.SSA.SC.Pool.Script.Ok (anti)
end SSA.Pool.Script.Ok
