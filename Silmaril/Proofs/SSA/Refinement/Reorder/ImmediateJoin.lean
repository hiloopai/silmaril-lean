module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Before
import Silmaril.Proofs.SSA.Refinement.Reorder.Show
import Silmaril.Proofs.SSA.Refinement.Reorder.InlineOrder

/-! Adapted from Neel Krishnaswami’s SC `PoolLawForkJoin`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Inline

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {Z : Type u} {t a : 𝔸} {Q : Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ →
    Tree (thrSigF 𝔸 Fml S).R X}
  {σ τ : Cfg 𝔸 S W Fml X} {pp pp' px ps : Part 𝔸 W Fml}

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q : E.Q}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

variable {G : Finset 𝔸} {P : Fml} {p : Part 𝔸 W Fml}
  {c : Tree (thrSigF 𝔸 Fml S).R Z}

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))

include hw he hs in
private theorem start_step {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (kids : Tree.ChildStops c)
    (pre : Before M sem E t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) (c.bind fun _ => r) p G u v)
    (l : Ready M sem E t u) (k : Ready M sem E t v) (st : (sys M sem E).step u w) :
    Shows M sem E G w v ∧ Shows M sem E G v w := by
  have next := l.reach hw (Sys.Reach.step st)
  cases pre with
  | @mk D D' T tk out rest q sub fixed _ _ _ =>
    cases st with
    | @mk _ _ τ _ i B N z fit step _ =>
      obtain rfl : i = t := one_thr_eq step.mem_pool
      have ft := step.fits ⟨_, fit⟩
      obtain ⟨pc, pp, pp', z₀, a, T', rfl, rfl, _, _, split, fresh, empty, act, prod, noTok, rfl⟩ :=
        step.fork_inv (FMap.val_single_self _ _)
      obtain ⟨tab, token, rfl⟩ := act.fork_inv
      obtain rfl : z = z₀ := fit.prod.func prod
      have diff : a ≠ i := fun eq => fresh (eq ▸ FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
      have tk' : tk.val a = none := by
        cases ht : tk.val a with
        | none => rfl
        | some Q' =>
          obtain ⟨_, _, j⟩ := fit.prod.take (Cfg.tok_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
          rw [Cfg.part_tok_of ht] at j
          exact (noTok (FMap.mem_dom_of_eq_some (runTok_sub ⟨_, join_comm j⟩))).elim
      have ext : D' ⊆ D ∪ {a} ∪ supp z.1 :=
        sub.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have id : a ∈ D ∪ {a} ∪ supp z.1 :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
      obtain ⟨up, down⟩ := order hw he hs id
        (FJMid.start diff tab tk' (FMap.not_mem_dom_iff.mp empty) split token) kids (k.more ext) next ft
      exact ⟨Shows.fewer hw he hs (Shows.of_pool down) ext,
        (Shows.more hw he hs k.known fixed ext).trans (Shows.of_pool up) (k.more ext).known⟩

include hw he hs in
private theorem into_serial (kids : Tree.ChildStops c)
    (pre : Before M sem E t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) (c.bind fun _ => r) p G u v)
    (l : Ready M sem E t u) (k : Ready M sem E t v) (fit : Fits sem u.2.1 (E.part u.2.2)) :
    Shows M sem E G u v := by
  let R := Before M sem E t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) (c.bind fun _ => r) p G
  have matchMove : (sys M sem E).Lead (sys M sem E) R (fun _ _ => True) :=
    before_lead fun _ _ _ _ _ _ => trivial
  have sim : (sys M sem E).Lead (sys M sem E)
      (fun x y => R x y ∧ Ready M sem E t x ∧ Ready M sem E t y) (Shows M sem E G) := {
    step := fun _ _ _ rel st => (start_step hw he hs kids rel.1 rel.2.1 rel.2.2 st).1
    move := fun _ _ _ _ rel mv => by
      obtain ⟨b, w, mv', mark, new⟩ := matchMove.move _ _ _ _ rel.1 mv
      exact ⟨b, w, mv', mark, new, rel.2.1.reach hw (.move mv), rel.2.2.reach hw (.move mv')⟩
    bot := fun _ _ rel hb => matchMove.bot _ _ rel.1 hb }
  refine Shows.of_lead hw sim (fun _ _ m => m.1.same) ?_ ⟨pre, l, k⟩
  intro _ _ path rel
  cases rel.1 with
  | mk _ _ _ _ _ => exact no_dead_fork l.free fit path (FMap.val_single_self _ _)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
private theorem initial_step (nf : Free M sem E (D, σ, q)) (fit : Fits sem σ (E.part q))
    (ent : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p)) :
    ∃ w, (sys M sem E).step (D, σ, q) w := by
  obtain ⟨z, hf⟩ := fit
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset
    (D ∪ supp z.1 ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom)
  simp only [Finset.mem_union, not_or] at fresh
  obtain ⟨⟨⟨⟨⟨d, w⟩, live⟩, out⟩, tab⟩, token⟩ := fresh
  obtain ⟨_, _, st⟩ := step_fork hf ent
    (fun bad => free_iff_no_lFault.mp nf _ (.refl _) ⟨t, _, p, ent, bad⟩)
    live out (FMap.not_mem_dom_iff.mp tab) token
  exact ⟨_, EStep.mk hf st (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim d w)⟩

include hw he hs in
theorem fork_join (kids : Tree.ChildStops c)
    (parallel : Domain M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (serial : Domain M sem (fun _ => ∅) D (c.bind fun _ => r) p) :
    NoFault.EquivS M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (c.bind fun _ => r) p := by
  constructor
  · refine ⟨parallel, serial, fun E _ K q t T o sub start _ fit => ?_⟩
    have l := Ready.start hw hs parallel sub start fit
    have v := Ready.start hw hs serial sub start (fits_one_iff.mp fit)
    have pre := Before.mk (Finset.Subset.refl K) (Finset.Subset.refl K) l.known l.free v.free
    exact Shows.pool hw he hs (into_serial hw he hs kids pre l v fit) v.known
  · refine ⟨serial, parallel, fun E _ K q t T o sub start _ fit => ?_⟩
    have fits := (fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))).mp fit
    have l := Ready.start hw hs parallel sub start fits
    have v := Ready.start hw hs serial sub start fit
    have pre := Before.mk (Finset.Subset.refl K) (Finset.Subset.refl K) l.known l.free v.free
    obtain ⟨_, st⟩ := initial_step l.free fits (FMap.val_single_self _ _)
    have cmp := (start_step hw he hs kids pre l v st).2
    exact Shows.pool hw he hs (Shows.of_reach hw (.step st) cmp) l.known

end SSA.Refinement.Reorder.Proofs.Inline
