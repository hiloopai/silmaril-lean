module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolEnv.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The order -/

section Order

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- `c` is safe with the part `p`, with the split determined, knowing `D`, for any result, and it
does not stop its thread: nothing is allowed at `stop`. -/
def SafeRetRev (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p

/-- `c ≤ c'` at the part `p`, when the names `D` are known, for a thread that may stop with a part of
`Sp`: both are safe with `p`, for any result and for `Sp` at `stop`, and what the pool of `c` shows, the
pool of `c'` shows. -/
structure LeSRev (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop where
  /-- `c` is safe -/
  safe : M.SafeDRev sem (fun _ => Set.univ) Sp D c p
  /-- `c'` is safe -/
  safe' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p
  /-- the pool of `c'` shows what the pool of `c` shows -/
  shows : ShowsLeS M sem Sp D c c' p

/-- `c ≤ c'` at the part `p`, knowing `D`: both are safe with `p` and do not stop their thread, and
what the pool of `c` shows, the pool of `c'` shows. -/
abbrev LeRev (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeSRev M sem (fun _ => ∅) D c c' p

/-- `c ≃ c'` at the part `p`, knowing `D`, for a thread that may stop with a part of `Sp`: the two
pools show the same. -/
def EquivSRev (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeSRev M sem Sp D c c' p ∧ LeSRev M sem Sp D c' c p

/-- `c ≃ c'` at the part `p`, knowing `D`: the two pools show the same. -/
abbrev EquivRev (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  EquivSRev M sem (fun _ => ∅) D c c' p

end Order

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

namespace ShowsLeS

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- The finite half of the order. -/
theorem finRev (h : ShowsLeS M sem Sp D c c' p) : ShowsFinS M sem Sp D c c' p :=
  ⟨h.ends, h.covers⟩

end ShowsLeS

namespace LeSRev

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem refl (h : M.SafeDRev sem (fun _ => Set.univ) Sp D c p) : LeSRev M sem Sp D c c p :=
  ⟨h, h, ShowsLeS.refl Sp D c p⟩

theorem trans (h : LeSRev M sem Sp D c c' p) (h' : LeSRev M sem Sp D c' c'' p) :
    LeSRev M sem Sp D c c'' p :=
  ⟨h.safe, h'.safe', h.shows.trans h'.shows⟩

/-- `c ≤ c'` when some names are known gives `c ≤ c'` when more are, if `Sp` grows with the names. -/
theorem mono {D' : Finset 𝔸} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (h : LeSRev M sem Sp D c c' p) (hD : D ⊆ D') : LeSRev M sem Sp D' c c' p :=
  ⟨h.safe.weaken hD (fun _ _ _ => Set.Subset.rfl) hSp,
    h.safe'.weaken hD (fun _ _ _ => Set.Subset.rfl) hSp, h.shows.mono hD⟩

end LeSRev

/-- `c ≤ c'` when some names are known gives `c ≤ c'` when more are. -/
theorem LeRev.mono {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : LeRev M sem D c c' p) (hD : D ⊆ D') : LeRev M sem D' c c' p :=
  LeSRev.mono (fun _ _ _ => Set.Subset.rfl) h hD

theorem EquivSRev.symm {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : EquivSRev M sem Sp D c c' p) : EquivSRev M sem Sp D c' c p := ⟨h.2, h.1⟩

theorem EquivSRev.trans {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : EquivSRev M sem Sp D c c' p) (h' : EquivSRev M sem Sp D c' c'' p) :
    EquivSRev M sem Sp D c c'' p :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem EquivRev.mono {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : EquivRev M sem D c c' p) (hD : D ⊆ D') : EquivRev M sem D' c c' p :=
  ⟨LeRev.mono h.1 hD, LeRev.mono h.2 hD⟩

/-! ## A good pool stays good -/

/-- A thread that is safe and does not stop its thread is safe knowing more. -/
theorem SafeRetRev.mono {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : SafeRetRev M sem D c p) (hD : D ⊆ D') : SafeRetRev M sem D' c p :=
  h.weaken hD (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)

/-- A good pool is good knowing more. -/
theorem GoodRev.mono {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (h : GoodRev M sem D σ g) (hD : D ⊆ D') : GoodRev M sem D' σ g :=
  ⟨h.fits, fun t c p ht =>
    (h.safe t c p ht).weaken hD (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ hq => hq)⟩

end Pool

end SSA
