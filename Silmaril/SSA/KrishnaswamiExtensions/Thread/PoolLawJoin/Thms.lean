module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawJoin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {t a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **The relation is kept**, beside an environment whose moves make the names of their labels, if
the part has a handle of `b`.  The first `join` of the left is no step of the right; its second is
the two of the right. -/
theorem jj_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B)
    (hb : ∃ (Qb : Fml) (x : Part 𝔸 W Fml), Join x (hdl W b Qb) p) :
    (sys M sem E).ISim (sys M sem E) (JJRel (S := S) sem E t a b r p) :=
  proof_jj_isim hfr hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem JJRel.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : JJRel sem E t a b r p n u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) :=
  JJRel.proof_same h

/-- **What `join a; join b; r` shows, `join b; join a; r` shows**, at each part with which both are
safe. -/
theorem LeS.join_join {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeS M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  LeS.proof_join_join hs hs'

/-- **`join-join`.**  `join a; join b; r ≃ join b; join a; r`, at each part with which both are safe.  The
thread may stop with a part of `Sp`. -/
theorem EquivS.join_join {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    EquivS M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  ⟨LeS.join_join hs hs', LeS.join_join hs' hs⟩

end Pool

end SSA
