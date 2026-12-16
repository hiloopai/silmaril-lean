module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetachFork.Defs
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolLawDetachFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetachFork.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The pool after a `fork` and a step of the parent is the pool after the `fork` from another
tree and part of the parent. -/
theorem fork_then_eq (T₀ T₁ T₂ T' : Tbl 𝔸 W Fml) (t b : 𝔸)
    (xU xV : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) (cc c₁ c' : Tree (thrSigF 𝔸 Fml S).R X)
    (pc p₁ p' : Part 𝔸 W Fml) (tk : FMap 𝔸 Fml) (out : FMap 𝔸 (X × Part 𝔸 W Fml))
    (rest : Part 𝔸 W Fml) (Qf : Fml) :
    ((((((⟨T₀, FMap.single t xV, tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr b cc pc).withTbl
      T₁).setThr t c₁ p₁).setTok b Qf).withTbl T').setThr t c' p' =
    ((((⟨T₂, FMap.single t xU, tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr b cc pc).withTbl
      T').setThr t c' p').setTok b Qf :=
  proof_fork_then_eq T₀ T₁ T₂ T' t b xU xV cc c₁ c' pc p₁ p' tk out rest Qf

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-! ## From left to right -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- When the left, which has detached `a`, forks, the right forks the same child, with the handle
of `a` in the part of the parent, and the parent detaches `a`. -/
theorem daf_mid : DAMid (S := S) M sem E t a κ (detachK a κ) p :=
  proof_daf_mid

/-- **What `detach a; fork c r` shows, `fork c (b. detach a; r b)` shows**, at each part with which both
are safe. -/
theorem LeS.detach_fork {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeS M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p :=
  LeS.proof_detach_fork hs hs'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The relation is kept by what the other threads do. -/
theorem ahR_carries {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} :
    CarriesTh (AhR (S := S) (X := X) sem a t Q c p p₀) (fun s => s ≠ t ∧ s ≠ a) a none :=
  proof_ahR_carries

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool ahead fits where the pool behind does, with the same state of the model and the same
run tokens. -/
theorem AhR.fitsAt {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml}
    {σ τ : Cfg 𝔸 S W Fml X} (h : AhR sem a t Q c p p₀ σ τ) (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp) {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem τ g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 :=
  AhR.proof_fitsAt h hj hQ hF

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A pool that is behind by a `detach`, with any other threads, is simulated by the pool
ahead.**  A step of another thread is its step on the table without `a`; a move is a move; and the
`detach` is no step of the pool ahead. -/
theorem ahead_isim {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml}
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp) :
    (sys M sem E).ISim (sys M sem E) (AheadRel (S := S) sem E t a Q c p p₀) :=
  proof_ahead_isim hj hQ

/-- **The relation is kept.**  When the left forks, the right detaches `a` and forks the same
child: the part that the child takes is the same, since the formula is precise and the right is
safe after the `detach`. -/
theorem dfb_isim {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : M.SafeD sem Qr Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DFRel (S := S) sem E t a κ p Q) :=
  proof_dfb_isim hj hQ hs₀

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem DFRel.same {Q : Fml} {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DFRel sem E t a κ p Q n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  DFRel.proof_same h

/-! ## The law -/

/-- **What `fork c (b. detach a; r b)` shows, `detach a; fork c r` shows**, at each part with which both are
safe. -/
theorem LeS.fork_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeS M sem Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ))
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p :=
  LeS.proof_fork_detach hs hs'

/-- **`detach-past`, for `fork`**: `detach a; fork c r ≃ fork c (b. detach a; r b)`, at each part with which both
are safe. -/
theorem EquivS.detach_fork {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivS M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p :=
  ⟨LeS.detach_fork hs hs', LeS.fork_detach hs hs'⟩

end Pool

end SSA
