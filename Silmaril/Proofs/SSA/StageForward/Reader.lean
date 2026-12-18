module

public import Silmaril.SSA.StageForward.Batch.Thms
public import Silmaril.SSA.StageReader.Stage.Defs
import Silmaril.SSA.StageReader.Batch.Thms
import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms

/-! Re-enter the reader or finish through the external join.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y}

open SSA.SC.Pool (LibSt)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {τ : A → X} {own : W → Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (BackHyp)
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {s : Full S E} {m : Cfg 𝔸 S W Fml Y} {π : FinPerm 𝔸}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

namespace Proofs

/-- At one common reservation the F0 outcome needs only the external join.
The other outcome enters the reader with an actual positive batch. -/
theorem advance
    (entry : StageReader.Next M sem E own J₀ J' sd G c b τ D T t a p tk o π s m)
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hle : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (launches : Active M sem (liberal M sem E (fun _ => False)) t (D, Cfg.one T t (Tree.dagger c a) p tk, o) →
      ∀ k, 0 < k → ∃ n, k ≤ n ∧ Launch M sem E own G (Machine.namesPost J₀) c τ D T t a p tk o n) :
    (sys M sem E).Inf s ∨ StageReader.AfterMark M sem E own J₀ J' sd G c b τ D t s := by
  rcases alternative h hle sdG ha mem (back.named.mono entry.stage.gD) entry.ready entry.stage.fit
    entry.original launches with done | ⟨n, pos, _, gated⟩
  · exact .inl (SSA.Ve4af7af9.SC.Pool.libJoinF_inf h.hW h.hE h.hI h.hM back.loc h.hsem
      back.tokNamed back.named entry.joined done)
  have sub := sdG.trans entry.stage.gD
  have image : Supports (↑D : Set 𝔸) (τ a) := fun π fixed =>
    (h.hτs π (fun i hi => fixed i (sub hi)) a).trans (congrArg τ (ha π fixed))
  exact StageReader.stage_rounds h sdG hJ back image (h.hτJ _ _ _ mem) entry.joined pos entry.ready gated

/-- Adapt StageReader's marked coinduction to the two forward outcomes.
The simulation is only needed at active reachable boundaries. -/
theorem external
    (entry : StageReader.Next M sem E own J₀ J' sd G c b τ D T t a p tk o π s m)
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hle : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (launches : ∀ K T a p tk q π v m, D ⊆ K → (sys M sem E).Reach s v →
      Supports (↑K : Set 𝔸) a → (a, p) ∈ Machine.namesPost J₀ K →
      StageReader.Next M sem E own J₀ J' sd G c b τ K T t a p tk q π v m →
      Active M sem (liberal M sem E (fun _ => False)) t (K, Cfg.one T t (Tree.dagger c a) p tk, q) →
      ∀ k, 0 < k → ∃ n, k ≤ n ∧ Launch M sem E own G (Machine.namesPost J₀) c τ K T t a p tk q n) :
    (sys M sem E).Inf s := by
  let V := sys M sem E
  let I := fun u => V.Inf u ∨ ∃ v K T a p tk q π m,
    V.Reach u v ∧ V.Reach s v ∧ D ⊆ K ∧ Supports (↑K : Set 𝔸) a ∧
    (a, p) ∈ Machine.namesPost J₀ K ∧ StageReader.Next M sem E own J₀ J' sd G c b τ K T t a p tk q π v m
  refine ⟨I, .inr ⟨s, D, T, a, p, tk, o, π, m, .refl _, .refl _, subset_rfl, ha, mem, entry⟩, ?_⟩
  intro u inv
  rcases inv with run | ⟨v, K, T, a, p, tk, q, π, m, tail, reached, sub, sup, mem, next⟩
  · obtain ⟨x, y, path, mark, inf⟩ := run.unfold
    exact ⟨x, y, path, mark, .inl inf⟩
  rcases advance next h hle sdG hJ back sup mem (launches K T a p tk q π v m sub reached sup mem next) with
    run | ⟨x, y, w, path, mark, rest, L, T', _, p', tk', o', π', m', kl, _, _, all⟩
  · obtain ⟨x, y, path, mark, inf⟩ := run.unfold
    exact ⟨x, y, tail.trans path, mark, .inl inf⟩
  obtain ⟨a', j, _, ha', _, mem', next'⟩ := all ∅
  have toNext := ((reached.trans path).tail (.inr ⟨true, mark⟩)).trans rest
  exact ⟨x, y, tail.trans path, mark, .inr ⟨w, L ∪ j, T', a', p', tk', o', π', m',
    rest, toNext, (sub.trans kl).trans Finset.subset_union_left, ha', mem', next'⟩⟩

end Proofs

end SSA.Pool.StageForward
