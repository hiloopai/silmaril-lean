module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms

/-! Name flow in Neel Krishnaswami's SC pool. The thread side includes
forked children, tokens, outbox and detached parts. The shared table
is a possible *source* of names as well as a destination. -/

@[expose] public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- Strip just the shared thread and lock tables. -/
def own (σ : Cfg 𝔸 S W Fml X) := σ.withTbl Tbl.nil

/-- Names in resources sent *to* the table. For the opposite direction
use the native `MvLbl.given`. A detached stop may discard its part. -/
noncomputable def deposited : MvLbl 𝔸 W Fml X → Finset 𝔸
  | .node (.stop _ p) | .node (.newlock _ _ p) | .node (.release _ p) => supp p
  | _ => ∅

/-- A pool action viewed from the table. A detached stop has no entry. -/
inductive Exchange (sem : Fml → Set (Part 𝔸 W Fml)) :
    Tbl 𝔸 W Fml → MvLbl 𝔸 W Fml X → Tbl 𝔸 W Fml → Prop where
  | quiet {T} : Exchange sem T .quiet T
  | node {T T' p p' l} : TAct sem T p l T' p' → Exchange sem T (.node l) T'
  | gone {T a p} : T.th.val a = none → Exchange sem T (.node (.stop a p)) T

/-- A name already stored in a transferable payload. The key or
formula of an entry alone does not count. -/
def Stored (w : 𝔸) (T : Tbl 𝔸 W Fml) : Prop :=
  (∃ a Q p, T.th.val a = some (Q, .stopped p) ∧ w ∈ supp p) ∨
  (∃ ℓ R p, T.lk.val ℓ = some (R, .free p) ∧ w ∈ supp p)

/-- Omit a single known atom from a finite support on the thread side.
There is no restriction on the environment's own knowledge of it. -/
def Apart (w : 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ s : Finset 𝔸, w ∉ s ∧ Supports (↑s : Set 𝔸) (own σ)

/-- Label one tick from the thread side. A move by the environment
is silent here. It may take an outbox result or change the table. -/
def Tick (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (σ τ : Cfg 𝔸 S W Fml X) (B : Finset 𝔸) (l : MvLbl 𝔸 W Fml X) : Prop :=
  (∃ t N, BStep M sem (own σ) t B N l (own τ) ∧ Exchange sem σ.toTbl l τ.toTbl) ∨
  (B = ∅ ∧ l = .quiet ∧ ∃ g m g', Move sem σ g m τ g')

/-- Support budget just before tick n. Only names made or received by
this side enlarge it. The global set of known names can be much larger. -/
noncomputable def budget (s : Finset 𝔸) (B : ℕ → Finset 𝔸)
    (l : ℕ → MvLbl 𝔸 W Fml X) : ℕ → Finset 𝔸
  | 0 => s
  | n+1 => budget s B l n ∪ B n ∪ (l n).given

end SSA.Pool.RoundNames
