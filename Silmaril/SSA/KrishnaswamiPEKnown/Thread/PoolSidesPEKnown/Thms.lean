module

public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown.Defs
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEFalse.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEKnown.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
theorem FinPerm.map_map_perm (π ρ : FinPerm 𝔸) (B : Finset 𝔸) :
    (B.map ρ.toEmbedding).map π.toEmbedding = B.map (π * ρ).toEmbedding :=
  FinPerm.proof_map_map_perm π ρ B

namespace Script

variable {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}

omit [Infinite 𝔸] in
/-- **A move of the script, renamed, is a move of the renamed script.** -/
theorem Mv.conj {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : Mv G H q B N l acc q') (π : FinPerm 𝔸) :
    Mv (G.map π.toEmbedding) (π • H) (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l)
      acc (π • q') :=
  Mv.proof_conj h π

omit [Infinite 𝔸] in
/-- A move of the renamed script is a move of the script, renamed. -/
theorem Mv.conj_iff {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (π : FinPerm 𝔸) :
    Mv (G.map π.toEmbedding) (π • H) (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l)
      acc (π • q') ↔ Mv G H q B N l acc q' :=
  Mv.proof_conj_iff π

omit [Infinite 𝔸] in
/-- A move of the renamed script from a state is the renamed move of the script. -/
theorem Mv.conj_of {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (π : FinPerm 𝔸) (h : Mv (G.map π.toEmbedding) (π • H) q B N l acc q') :
    Mv G H (π⁻¹ • q) (B.map π⁻¹.toEmbedding) (N.map π⁻¹.toEmbedding) (π⁻¹ • l) acc (π⁻¹ • q') :=
  Mv.proof_conj_of π h

end Script

/-- **The renamed script has names**: those of the script, renamed. -/
theorem Env.Named.script_conj {G D : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    (hN : (Env.script G H).Named D) (π : FinPerm 𝔸) :
    (Env.script (G.map π.toEmbedding) (π • H)).Named (D.map π.toEmbedding) :=
  Env.Named.proof_script_conj hN π

end SSA.Veacde6ef.SC.Pool
