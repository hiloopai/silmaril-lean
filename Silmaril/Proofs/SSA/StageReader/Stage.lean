module

public import Silmaril.SSA.StageReader.Stage.Defs
public import Silmaril.SSA.StageReader.Feedback.Thms
public import Silmaril.SSA.StageReader.Resumed.Thms
public import Silmaril.SSA.StagePrefix.Stage.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open StagePrefix (Point AtStart beside)
open StageLink (Rs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q} {D G sn : Finset 𝔸} {g : Part 𝔸 W Fml}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {root : 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

namespace Proofs

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A'] [Nominal 𝔸 Y] in
private theorem unrestrict {H : Env 𝔸 W Fml (Y ⊕ A')}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × H.Q}
    (path : (StagePrefix.before M sem H).Reach u v) : (sys M sem H).Reach u v := by
  obtain ⟨_, path, rfl⟩ := StagePrefix.before_sim.reach rfl path
  exact path

omit [Nominal 𝔸 A'] in
private theorem pending {w : Point S E A'}
    (h : Resumed M sem E G (Tree.go b) (beside w) s) (sw : AtStart w) :
    let x := lzOf w.2.2.1
    ∃ π D₀ v m, BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (Tree.go b)
      (w.1, w.2.1, ((LzSt.start S Y x.prod x.env x.seen).pool, x.prod, x.env)) (D₀, v, x.env) ∧
      LibJoinF M sem E G π (D₀, v, x.env) s m := by
  intro x
  obtain ⟨π, ⟨D₀, v, q⟩, m, br, join⟩ := h
  have eq : q = x.env := br.q_eq
  subst q
  have st : x = LzSt.start S Y x.prod x.env x.seen := congrArg lzOf sw
  refine ⟨π, D₀, v, m, ?_, join⟩
  rw [← st]
  exact br

theorem stage
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (free : Disjoint (supp (𝔸 := 𝔸) g.1) o.free)
    (start : Resumed M sem E G (Tree.go b) (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) s) :
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    Valid M sem H (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) root
      (D, σ, .inl (LzSt.start S Y g o sn)) →
    Infs M sem (H.gate fun _ => False) D σ (.inl (LzSt.start S Y g o sn), false) →
    (sys M sem E).Inf s ∨ AfterMark M sem E own J₀ J' sd G c b τ D root s := by
  intro H valid inf
  let u : Point S E A' := (D, σ, .inl (LzSt.start S Y g o sn), false)
  have su : AtStart u := rfl
  have rel : Resumed M sem E G (Tree.go b) (beside u) s := start
  rcases StagePrefix.first_collection (Tree.go b) su rfl inf with ⟨_, run⟩ | first
  · exact .inl (rel.inf back (StagePrefix.before_sim.inf rfl run))
  obtain ⟨w, _, v, path, sw, besidePath, _, _, run, t, z, p, tk, B, whole,
    _, names, fit, cont, mv, _, fresh, _, prior⟩ := first
  have pre' := (StagePrefix.keep back.w1 back.noInv back.pers back.named su path pre free).1
  obtain ⟨_, raw, rfl⟩ := (gate_sim _).reach rfl (unrestrict path)
  have sub : D ⊆ w.1 := reach_names raw
  have val := valid.reach raw
  change w.2.2.1 = _ at sw
  rw [sw] at val
  rw [names] at run
  have dis : Disjoint B w.1 := fresh.mono_right Finset.subset_union_left
  cases z with
  | inl y =>
    obtain ⟨s', ext, rel'⟩ := rel.reach back (unrestrict besidePath)
    obtain ⟨_, _, _, _, br, join⟩ := pending rel' sw
    have hc := unif.hcs.mono (Finset.coe_subset.mpr sdG)
    have ht := unif.hτs.mono (Finset.coe_subset.mpr sdG)
    exact .inl (Sys.Inf.of_reach ext (exit_inf hc ht hJ back pre' br join fit cont mv dis val run))
  | inr a' =>
    rcases prior a' rfl with impossible | ⟨_, _, _, _, _, head, mark, tail⟩
    · exact impossible.elim
    obtain ⟨s₁, p₁, rel₁⟩ := rel.reach back (unrestrict head)
    obtain ⟨s₂, yes, rel₂⟩ := rel₁.mark back mark.1
    obtain ⟨s', p₂, rel'⟩ := rel₂.reach back (unrestrict tail)
    obtain ⟨π, _, _, m, br, join⟩ := pending rel' sw
    obtain ⟨eq, post, bs, q, _, _, ok, all⟩ :=
      feedback unif sdG hJ back pre' br join fit cont mv dis val run
    subst t
    let K := w.1 ∪ B ∪ supp (𝔸 := 𝔸) whole.1 ∪ (bs.map Prod.snd).toFinset
    have wk : w.1 ⊆ K :=
      (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
    exact .inr ⟨s₁, s₂, s', p₁, yes, p₂, K, v.2.1.toTbl, a', p, tk, q, π, m, sub.trans wk,
      unif.hJ' _ _ wk post, ok, all⟩

end Proofs
end SSA.Pool.StageReader
