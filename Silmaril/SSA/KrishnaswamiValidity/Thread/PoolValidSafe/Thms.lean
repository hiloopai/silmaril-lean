module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Thread.PoolValidSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidSafe.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- After the step of a thread at `stop`, the thread is not in the pool. -/
theorem Step.gone_of_stop {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ')
    (hs : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    σ'.pool.val t = none :=
  Step.proof_gone_of_stop h hs

namespace KeptS

variable {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}
  {g g' : Part 𝔸 W Fml}

theorem mono (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (h : KeptS M sem t Q Sp D σ g) (hD : D ⊆ D') : KeptS M sem t Q Sp D' σ g :=
  ⟨h.kept.mono hQ hD, hD h.id, fun c r ht => (h.thr c r ht).weaken hD hQ hSp⟩

/-- A step beside an environment. -/
theorem sys_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptS M sem t Q Sp u.1 u.2.1 (E.part u.2.2))
    (hs : (sys M sem E).step u u') : KeptS M sem t Q Sp u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_sys_step hQ hSp h hs

/-- A move beside an environment. -/
theorem sys_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {E : Env 𝔸 W Fml X} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptS M sem t Q Sp u.1 u.2.1 (E.part u.2.2))
    (hm : (sys M sem E).move u acc u') : KeptS M sem t Q Sp u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_sys_move hQ hSp h hm

/-- A run beside an environment. -/
theorem reach (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h : KeptS M sem t Q Sp u.1 u.2.1 (E.part u.2.2)) :
    KeptS M sem t Q Sp u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_reach hQ hSp hr h

/-- A state with it is as (R) asks. -/
theorem okAt (h : KeptS M sem t Q Sp D σ g) : OkAt M sem Q Sp t D σ :=
  ⟨h.kept.good.not_lfault, h.kept.out, fun κ r ht => (h.thr _ r ht).unfold.stop κ rfl⟩

end KeptS

/-- The pool of one thread that is safe, knowing some of the names known, has `KeptS`, where it
fits: for a run token, or none, by which the thread may stop as it does. -/
theorem keptS_one {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D D₁ : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} (hs : M.SafeDRev sem Q Sp D c p)
    (hD : D ⊆ D₁) {T : Tbl 𝔸 W Fml} {t : 𝔸} (ht : t ∈ D₁) {o : Option Fml}
    (hSo : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t c p o) g) :
    KeptS M sem t Q Sp D₁ (Cfg.one T t c p o) g :=
  proof_keptS_one hQ hSp hs hD ht hSo hF

/-- **(S) gives (R).**  A tree that is safe with its part is valid on runs with it, for
postconditions that grow with the names known. -/
theorem _root_.SSA.Machine.SafeDRev.validRuns {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs : M.SafeDRev sem Q Sp D c p) :
    ValidRuns M sem Q Sp D c p :=
  ⟨hs.unfold.sup, fun _ _ D₁ q t T o hD hS hSo hF D' σ' q' hr =>
    (KeptS.reach (u := (D₁, Cfg.one T t c p o, q)) (u' := (D', σ', q')) hQ hSp hr
      (keptS_one hQ hSp hs hD hS.id hSo hF)).okAt⟩

end Pool

end SSA

namespace SSA.SC.Pool

export _root_.SSA.Pool (KeptS keptS_one)

namespace KeptS
export _root_.SSA.Pool.KeptS (mk rec kept id thr mono sys_step sys_move reach okAt)
end KeptS

namespace Step
export _root_.SSA.Pool.Step (gone_of_stop)
end Step

end SSA.SC.Pool
