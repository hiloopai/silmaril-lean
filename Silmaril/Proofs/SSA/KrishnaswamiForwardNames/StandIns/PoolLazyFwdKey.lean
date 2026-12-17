module

public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackAux.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdEnvLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdKey.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V96c4f21a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fwdk_tbl_of
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {a b c d e f h A : Finset 𝔸} (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) :
    Disjoint (c ∪ d) A :=
  h0.mono_left (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem FwdAt.proof_free_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) : x.env.free ⊆ l.1 := by
  have hK := hat.knownL
  rw [hat.st] at hK
  have hx : Supports (↑l.1 : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  exact (LibSt.supports_iff.1 (LzSt.supports_iff.1 hx).2.2.1).2.2.2.1

theorem FwdAt.proof_privTk_fresh {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {B : Finset 𝔸} (hB : Disjoint B l.1) :
    Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) (x.priv ∪ B) := by
  have hK := hat.knownL
  rw [hat.st] at hK
  have hx : Supports (↑l.1 : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  have he : Supports (↑l.1 : Set 𝔸) x.env := (LzSt.supports_iff.1 hx).2.2.1
  have hp : Supports (↑l.1 : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) := fun π hπ => by
    rw [← lib_part_smul, he π hπ]
  refine Finset.disjoint_union_right.2 ⟨hat.privTk, ?_⟩
  exact (hB.symm.mono_left (tkn_subset_of_supports hp))

end SSA.V96c4f21a.SC.Pool
