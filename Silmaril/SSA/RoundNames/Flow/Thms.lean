module

public import Silmaril.SSA.RoundNames.Flow.Defs
import Silmaril.Proofs.SSA.RoundNames.Steps
import Silmaril.Proofs.SSA.RoundNames.Table
import Silmaril.Proofs.SSA.RoundNames.Prefixes

public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- Expose any safe step, including fork, as a table exchange and a step
of the table-free side. The label points from the viewpoint of that side. -/
theorem expose_step (hw : NomSepAlg.W1 𝔸 W) {D B N : Finset 𝔸} {g t}
    {σ τ : Cfg 𝔸 S W Fml X} (known : Supports (↑D : Set 𝔸) σ)
    (safe : ¬ LFault M sem D σ) (fresh : Disjoint B D) (h : Step M sem σ g t B N τ) :
    ∃ l, BStep M sem (own σ) t B N l (own τ) ∧ Exchange sem σ.toTbl l τ.toTbl :=
  Proofs.expose_step hw known safe fresh h

/-- A move of the outside changes no thread-side support. A continuation
takes the result and token out of this side; both were already supported. -/
theorem own_move {d : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {l g g'}
    (bound : Supports (↑d : Set 𝔸) (own σ)) (h : Move sem σ g l τ g') :
    Supports (↑d : Set 𝔸) (own τ) :=
  Proofs.own_move bound h

theorem deposited_subset (l : MvLbl 𝔸 W Fml X) : deposited l ⊆ l.names :=
  Proofs.deposited_subset l

variable {w : 𝔸} {T T' : Tbl 𝔸 W Fml}

/-- Receiving a name requires a pre-existing payload. Creating such a
payload requires a deposit. Neither direction constrains the keys. -/
theorem exchange_flow {l : MvLbl 𝔸 W Fml X} (h : Exchange sem T l T') (old : ¬ Stored w T) :
    w ∉ l.given ∧ (w ∉ deposited l → ¬ Stored w T') :=
  Proofs.exchange_flow h old

omit [Nominal 𝔸 X] in
theorem exchange_of_eAct {l g g'} (act : EAct sem T g l T' g') :
    Exchange (X := X) sem T (.node l) T' :=
  Proofs.exchange_of_eAct act

/-- One name budget works for all children and the outgoing label. -/
theorem tick_bound (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {σ τ : Cfg 𝔸 S W Fml X} {B d : Finset 𝔸} {l}
    (atStep : Tick M sem σ τ B l) (bound : Supports (↑d : Set 𝔸) (own σ)) :
    Supports (↑(d ∪ B ∪ l.given) : Set 𝔸) (own τ) ∧ l.names ⊆ d ∪ B ∪ l.given :=
  Proofs.tick_bound hw hm hi atStep bound

/-- No restriction on the number of forks or the length of the run.
The hypotheses are needed only through the prefix in question. -/
theorem prefix_bound (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {σ : ℕ → Cfg 𝔸 S W Fml X} {B : ℕ → Finset 𝔸} {l : ℕ → MvLbl 𝔸 W Fml X} {d : Finset 𝔸}
    (init : Supports (↑d : Set 𝔸) (own (σ 0))) (n : ℕ)
    (ticks : ∀ i < n, Tick M sem (σ i) (σ (i+1)) (B i) (l i)) :
    Supports (↑(budget d B l n) : Set 𝔸) (own (σ n)) ∧
      ∀ i < n, (l i).names ⊆ budget d B l (i+1) :=
  Proofs.prefix_bound hw hm hi init n ticks

theorem budget_mem {B : ℕ → Finset 𝔸} {l : ℕ → MvLbl 𝔸 W Fml X} {d : Finset 𝔸}
    (w : 𝔸) (n : ℕ) :
    w ∈ budget d B l n ↔ w ∈ d ∨ ∃ i < n, w ∈ B i ∨ w ∈ (l i).given :=
  Proofs.budget_mem w n

/-- (N) A name neither present initially nor minted here cannot
occur in any private slot or deposit before an earlier receipt. -/
theorem no_first_deposit (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {σ : ℕ → Cfg 𝔸 S W Fml X} {B : ℕ → Finset 𝔸} {l : ℕ → MvLbl 𝔸 W Fml X} {w : 𝔸}
    (init : Apart w (σ 0)) (n : ℕ) (ticks : ∀ i ≤ n, Tick M sem (σ i) (σ (i+1)) (B i) (l i))
    (fresh : ∀ i ≤ n, w ∉ B i) (received : ∀ i < n, w ∉ (l i).given) :
    Apart w (σ n) ∧ w ∉ deposited (l n) :=
  Proofs.no_first_deposit hw hm hi init n ticks fresh received

theorem apart_out {w : 𝔸} {σ : Cfg 𝔸 S W Fml X} {t x p}
    (clean : Apart w σ) (out : σ.out.val t = some (x, p)) :
    w ∉ (MvLbl.cont t x p (σ.tok.val t)).given :=
  Proofs.apart_out clean out

end SSA.Pool.RoundNames
