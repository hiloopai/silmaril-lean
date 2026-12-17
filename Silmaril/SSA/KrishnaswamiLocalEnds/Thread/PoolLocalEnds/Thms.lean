module

public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolValidFirst.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLocalEnds.Thread.PoolLocalEnds

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/PoolLocalEnds.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

universe u

namespace SSA.Vf103e7f4

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (TotCl)
open Nom SepAlg
open scoped Pointwise ProdAlg

/-- Absence of divergence gives accessibility for the converse of the step relation. -/
theorem Sys.acc_of_not_div {St : Type*} {S : Sys St} {s : St} (h : ¬ S.Div s) :
    Acc (fun b a => S.step a b) s :=
  Proofs.Sys.acc_of_not_div h

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- At a known fitting state, fault freedom and nondivergence on reachable states
give total safety of the local tree for arbitrary ceiling and lockset. -/
theorem safeDTot_of_local_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (lvl : Fml → ℕ) (m : WithTop ℕ) (O : Finset ℕ)
    (hloc : Machine.Acts (M.LocalNode Fml) c) (hK : Known E D (Cfg.one T t c p o) q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (hnf : ∀ u', (sys M sem E).Reach (D, Cfg.one T t c p o, q) u' → ¬ LFault M sem u'.1 u'.2.1)
    (hnd : ∀ u', (sys M sem E).Reach (D, Cfg.one T t c p o, q) u' → ¬ (sys M sem E).Div u') :
    M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => Set.univ) D c p m O :=
  Proofs.SC.Pool.safeDTot_of_local_runs hW hsem hnb lvl m O hloc hK hF hnf hnd

/-- At a part with a start, a hereditary local tree admits an original total triple.
The new posts require known names. They need not enforce the original return post. -/
theorem TotCl.safeDTot_of_local (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {lvl lvl' : Fml → ℕ} (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl' (π • φ) = lvl' φ)
    {Q : PostT 𝔸 W Fml X} {m : WithTop ℕ} {O : Finset ℕ} (m' : WithTop ℕ) (O' : Finset ℕ)
    (hst : HasStart S X sem D p) (hloc : Machine.Acts (M.LocalNode Fml) c) (hp : supp p ⊆ D)
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) :
    M.SafeDTotRev True sem lvl' (Machine.namesPostT fun _ => Set.univ)
      (Machine.namesStopT fun _ => Set.univ) D c p m' O' :=
  Proofs.SC.Pool.TotCl.safeDTot_of_local hW hM hE hI hsem hnb hlvl m' O' hst hloc hp hs

variable {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
  {O : Finset ℕ}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
/-- The full free cell of a lock with an unsatisfiable invariant has no fitting start. -/
theorem not_hasStart_cell {ℓ : 𝔸} {R : Fml} (hR : sem R = ∅) :
    ¬ HasStart S X sem D (cell W ℓ (LCell.full false R)) :=
  Proofs.SC.Pool.not_hasStart_cell hR

/-- Without a start, an admissible supported return suffices for bottom to be hereditary. -/
theorem TotCl.bot_of_not_hasStart (h : ¬ HasStart S X sem D p) {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hQ : (x, p) ∈ Q O D) : TotCl M sem lvl Q Sp D ⊥ p m O :=
  TotCl.of_le (ValidRuns.of_not_hasStart h fun π _ => Tree.smul_bot π) subset_rfl
    (LeR.of_not_hasStart h (fun π _ => Tree.smul_bot π) hx)
    (TotCl.step (ValidRuns.of_not_hasStart h hx) (Machine.safeDTF_retRev hx hQ))

/-- Bottom does not have an original total triple. -/
theorem not_safeDTot_bot : ¬ M.SafeDTotRev True sem lvl Q Sp D ⊥ p m O :=
  fun h => h.unfold.bot rfl trivial

end SC.Pool
end SSA.Vf103e7f4
