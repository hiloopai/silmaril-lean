module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms
public import Silmaril.SSA.Refinement.NoFault.Split.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Compatibility.Thms

/-! Project a single transition in both orientations of a pool split.
Based on Neel Krishnaswami's pool and resumption simulations in *ssa-v2*.
The two projections need agree only on which threads and results they own. -/

@[expose] public section

namespace SSA.Refinement.RunBind.Proofs

open Nom SepAlg Pool LocalOutcomes
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {d : X → Tree (thrSigF A F S).R Y}
  {K K' : Finset A} {q q' : E.Q} {σ σ' l r l' r' : Cfg A S W F Y}

/-- The idle side keeps its threads. Only the outside environment can
remove an idle side's result. -/
def Update (act : Option A) (l r l' r' : Cfg A S W F Y) : Prop :=
  match act with
  | none => l'.pool = l.pool ∧ r'.pool = r.pool ∧ r'.out.dom ⊆ r.out.dom
  | some s => (s ∈ l.pool.dom ∧ r' = r) ∨
      (s ∈ r.pool.dom ∧ l'.pool = l.pool ∧ l'.out = l.out)

def Projects (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F Y)
    (act : Option A) (u v : Finset A × Cfg A S W F Y × E.Q) : Prop :=
  ∀ l r g, Split u.2.1 l r → BigJoin (r.part (E.part u.2.2)) r.slots g →
    ∃ l' r' g', Split v.2.1 l' r' ∧ BigJoin (r'.part (E.part v.2.2)) r'.slots g' ∧
      (sys M sem (E.beside M sem (fun _ => True))).tr
        (u.1, l, (r, g, u.2.2)) (v.1, l', (r', g', v.2.2)) ∧ Update act l r l' r'

theorem projects [MulAction (FinPerm A) E.Q] (hw : NomSepAlg.W1 A W)
    {u v : Finset A × Cfg A S W F Y × E.Q} (hn : Known E u.1 u.2.1 u.2.2)
    (hf : ¬ LFault M sem u.1 u.2.1) (ht : (sys M sem E).tr u v) :
    ∃ a, Projects M sem E a u v := by
  rcases ht with st | ⟨acc, mv⟩
  · cases st with
    | @mk D σ σ' q s B N z fit st fresh =>
      refine ⟨some s, fun l r g sp prod => ?_⟩
      have fit₁ := sp.fitsAt_left prod fit
      obtain ⟨⟨c, p⟩, atS⟩ := FMap.mem_dom_iff.mp st.mem_pool
      rcases sp.pool.cases atS with ⟨hl, _⟩ | ⟨hr, _⟩
      · obtain ⟨l', step, sp'⟩ := st.split_left sp prod fit hl
        exact ⟨l', r, g, sp', prod, Or.inl (.mk fit₁ step fresh),
          Or.inl ⟨FMap.mem_dom_of_eq_some hl, rfl⟩⟩
      · obtain ⟨r', g', a, l', bs, prod', move, sp'⟩ :=
          NoFault.split_right hw st sp prod fit (Cfg.supports_thr hn.pool atS).2.1
            (fun f => hf ⟨s, c, p, atS, thrFault_iff.mpr f⟩)
            (fresh.mono_right Finset.subset_union_left) hr
        obtain ⟨z', fit'⟩ := st.fits ⟨z, fit⟩
        have keep : l'.out = l.out := move.out_eq (by cases bs <;> simp)
        exact ⟨l', r', g', sp', prod', Or.inr ⟨false, .mk fit₁
          (Or.inl ⟨BsThr.mk bs prod', fun _ => trivial⟩) move
          ⟨z', sp'.fitsAt_left prod' fit'⟩ fresh⟩,
          Or.inr ⟨FMap.mem_dom_of_eq_some hr, move.ids.1, keep⟩⟩
  · cases mv with
    | @mk D σ σ' q q' B N a z fit env move fit' fresh =>
      refine ⟨none, fun l r g sp prod => ?_⟩
      have fit₁ := sp.fitsAt_left prod fit
      rcases move.split_env fit' sp prod with
        ⟨l', g', sp', prod', ml, disj⟩ | ⟨s, x, p, p', rfl, ho, hp, hg, sp', prod'⟩
      · obtain ⟨z', hz'⟩ := fit'
        exact ⟨l', r, g', sp', prod', Or.inr ⟨acc, .mk fit₁
          (Or.inr (BsEnv.env env disj move.ok prod')) ml ⟨z', sp'.fitsAt_left prod' hz'⟩ fresh⟩,
          ml.ids.1, rfl, Finset.Subset.refl _⟩
      · exact ⟨l, (r.dropOut s).dropTok s, g, sp', prod', Or.inr ⟨acc, .mk fit₁
          (Or.inr (BsEnv.take env ho hp hg prod')) (.quiet rfl) ⟨z, fit₁⟩ fresh⟩,
          rfl, rfl, Finset.erase_subset _ _⟩

def NoReturn (τ : Cfg A S W F X) : Prop :=
  ∀ s x p, τ.pool.val s ≠ some (Tree.ret x, p)

variable {τ : Cfg A S W F X}

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X] [Nominal A Y] in
theorem same_head (h : PRel (Cont d) NoRes τ l) (nr : NoReturn τ)
    {s : A} {c : Tree (thrSigF A F S).R Y} {a : Tree (thrSigF A F S).R X} {p : Part A W F}
    (hc : l.pool.val s = some (c, p)) (ha : τ.pool.val s = some (a, p)) (hn : c ≠ ⊥) :
    Head (Cont d) NoRes a c := by
  obtain ⟨b, he, hb⟩ := h.thr ha
  have eq : c = Tree.bind a d := (congrArg Prod.fst (Option.some.inj (hc.symm.trans he))).trans hb
  subst c
  exact head_cont d (fun e => hn (by rw [e, Tree.bot_bind]))
    (fun x e => nr s x p (e ▸ ha))

omit [Nominal A X] [Nominal A Y] in
theorem unbind (h : PRel (Cont d) NoRes τ l) (nr : NoReturn τ)
    {v v' : Cfg A S W F Y × Part A W F × E.Q}
    (ht : (sys M sem (E.beside M sem (fun _ => True))).tr (K, l, v) (K', l', v')) :
    ∃ τ', PRel (Cont d) NoRes τ' l' ∧
      (sys M sem (E.resume M sem d (fun _ => True))).tr (K, τ, v) (K', τ', v') := by
  rcases ht with st | ⟨acc, mv⟩
  · cases st with
    | mk fit st fresh =>
      obtain ⟨τ', step, rel⟩ := st.rel h.flip fun _ _ _ hc ha hn => (same_head h nr hc ha hn).flip
      exact ⟨τ', rel.flip, Or.inl (.mk (h.fitsAt_iff.mp fit) step fresh)⟩
  · cases mv with
    | mk fit env move fit' fresh =>
      obtain ⟨a, τ', ml, rel, lab⟩ := move.rel h.flip
      obtain ⟨z, hz⟩ := fit'
      refine ⟨τ', rel.flip, Or.inr ⟨acc, .mk (h.fitsAt_iff.mp fit) ?_ ml ⟨z, rel.fitsAt hz⟩ fresh⟩⟩
      rcases env with ⟨bs, mark⟩ | bs
      · exact Or.inl ⟨.thr lab.flip bs, mark⟩
      · exact Or.inr ⟨_, lab.flip, bs⟩

end SSA.Refinement.RunBind.Proofs
