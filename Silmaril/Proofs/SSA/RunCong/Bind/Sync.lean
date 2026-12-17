module

public import Silmaril.Proofs.SSA.RunCong.Bind.Merge
public import Silmaril.Proofs.SSA.RunCong.Bind.Reading
public import Silmaril.Proofs.SSA.RunCong.Bind.Until

/-!
# Synchronize two composites up to the principal's return

Independent proofs of **Neel Krishnaswami**'s *ssa-v2* §4.15 sketch.
Before a return, both ways of reading and reassembling a transition
are available. This reverse direction matters for joint deadlock.
-/

public section

namespace SSA.RunCong.Bind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {d d' : Z → Tree (thrSigF A F S).R Y}
  {u u' : State S E} {v v' : Shadow S E Z}
variable [MulAction (FinPerm A) E.Q] {Mid : Finset A → Set (Z × Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {t : A} {D : Finset A} {gone : Prop}
  {w w' : State S E}

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

theorem classify (h : Paired M sem E d d' Mid Sp t D gone u w v) :
    SyncV M sem E d d' Mid Sp t D gone u w ∨ SwV M sem E d d' Mid Sp t D gone u w := by
  by_cases ret : ∃ s z p, v.2.1.pool.val s = some (Tree.ret z, p)
  · obtain ⟨s, z, p, hit⟩ := ret
    obtain rfl : s = t := h.valid.ret_id hit
    exact .inr ⟨v, h, z, p, hit⟩
  · exact .inl ⟨v, h, fun s z p hit => ret ⟨s, z, p, hit⟩⟩

include hW in
private theorem advance (h : Paired M sem E d d' Mid Sp t D gone u w v)
    (src : (sys M sem E).tr u u') (tgt : (sys M sem E).tr w w')
    (shadow : (W3r M sem E d).joined.tr v v')
    (left : Reads sem E d u' v') (right : Reads sem E d' w' v') (eq : v'.1 = u'.1)
    (keep : t ∈ v'.2.1.pool.dom → t ∈ v.2.1.pool.dom) :
    Paired M sem E d d' Mid Sp t D gone u' w' v' := by
  have s : (sys M sem E).Reach u u' := Relation.ReflTransGen.single src
  have r : (sys M sem E).Reach w w' := Relation.ReflTransGen.single tgt
  refine ⟨left, right, eq, h.sub.trans (reach_names s), h.valid.tr (resume_tr shadow),
    h.source.tr src, h.target.tr tgt, Known.reach hW s h.known, Known.reach hW r h.known',
    reach_names r h.id, ?_, fun b mem => h.absent b (keep mem)⟩
  intro live
  rcases tgt with st | ⟨_, mv⟩
  · cases st with
    | @mk _ _ _ _ _ B _ _ _ step fresh =>
      have ht : t ∉ B := fun mem => Finset.disjoint_left.mp fresh mem (Finset.mem_union_left _ h.id)
      rw [step.tok_of ht live]
      exact h.token ((Finset.mem_union.mp (step.pool_dom live)).resolve_right ht)
  · cases mv with
    | mk fit _ move _ _ =>
      have mem := move.ids.1 ▸ live
      rw [move.tok_of fit.out mem]
      exact h.token mem

include hW hM in
theorem sync_until :
    (sys M sem E).Until (sys M sem E)
      (SyncV M sem E d d' Mid Sp t D gone) (SwV M sem E d d' Mid Sp t D gone) where
  step := by
    rintro u w u' ⟨v, h, nr⟩ st
    have id : t ∈ u.1 := h.names ▸ (projections h.right).1 h.id
    obtain ⟨v', trans, left, eq, keep⟩ := split_step hW h.left h.names nr h.source id st
    obtain ⟨w', st', right⟩ := rmerge_step hW hM h.right nr trans
    exact ⟨w', st', classify (advance hW h (.inl st) (.inl st') (.inl trans) left right eq keep)⟩
  move := by
    rintro u w b u' ⟨v, h, _⟩ mv
    obtain ⟨v', trans, left, eq, same⟩ := split_move h.left h.names mv
    obtain ⟨b', w', mv', mark, right⟩ := rmerge_move hW hM h.right trans
    exact ⟨b', w', mv', mark, classify (advance hW h (.inr ⟨b, mv⟩) (.inr ⟨b', mv'⟩)
      (.inr ⟨b, trans⟩) left right eq (fun mem => same ▸ mem))⟩
  bot := fun _ _ ⟨_, h, nr⟩ bot => (bottom h.right nr).mpr ((bottom h.left nr).mp bot)

include hW hM hE hsem in
theorem sync_dead (s : SyncV M sem E d d' Mid Sp t D gone u w)
    (dead : (sys M sem E).Dead u) : (sys M sem E).Dead w := by
  obtain ⟨v, h, nr⟩ := s
  have hr := raise h.right
  have sub := (projections h.right).1
  have sound : Sound M sem E (v.1, w.2) := h.target.mono sub
  apply dead_names hW hE hsem (D' := v.1) h.known'
  refine ⟨fun bot => dead.1 ((bottom h.left nr).mpr ((bottom hr nr).mp bot)), ?_⟩
  rintro _ (st | ⟨b, mv⟩)
  · obtain ⟨_, trans, _⟩ := split_step hW hr rfl nr sound (sub h.id) st
    obtain ⟨_, step, _⟩ := rmerge_step hW hM h.left nr trans
    exact dead.2 _ (.inl step)
  · obtain ⟨_, trans, _⟩ := split_move hr rfl mv
    obtain ⟨b', _, move, _⟩ := rmerge_move hW hM h.left trans
    exact dead.2 _ (.inr ⟨b', move⟩)

include hW hM hE hsem in
theorem of_switch {K : Finset A} {σ τ : Cfg A S W F Y} {q : E.Q}
    (sw : ∀ u w, SwV M sem E d d' Mid Sp t D gone u w → PoolLeR M sem E u.1 u.2.1 w.2.1 u.2.2)
    (h : Paired M sem E d d' Mid Sp t D gone (K, σ, q) (K, τ, q) v) :
    PoolLeR M sem E K σ τ q := by
  rcases classify h with sync | hit
  · have sim := sync_until (E := E) (sem := sem) (d := d) (d' := d') (Mid := Mid)
      (Sp := Sp) (t := t) (D := D) (gone := gone) hW hM
    have same : ∀ u w v, Paired M sem E d d' Mid Sp t D gone u w v →
        w.1 ⊆ u.1 ∧ w.2.2 = u.2.2 ∧ w.2.1.pool.dom = u.2.1.pool.dom := by
      intro u w v rel
      obtain ⟨_, q, dom⟩ := projections rel.left
      obtain ⟨sub, q', dom'⟩ := projections rel.right
      exact ⟨rel.names ▸ sub, q'.trans q.symm, dom'.trans dom.symm⟩
    obtain ⟨ends, covers, div, inf⟩ := of_until_sub sim
      (fun _ _ ⟨_, rel, _⟩ => ⟨(same _ _ _ rel).2.1, finished rel.left rel.right⟩)
      (fun u w hit => by
        have le := (sw u w hit).le
        obtain ⟨_, rel, _⟩ := hit
        obtain ⟨sub, eq, _⟩ := same _ _ _ rel
        exact ⟨sub, eq, le⟩) sync
    refine ⟨⟨ends, covers, div, inf⟩, fun _ hs => stuck_of_until sim ?_ ?_ sync hs⟩
    · intro u w rel dead live
      have dead' := sync_dead hW hM hE hsem rel dead
      obtain ⟨_, paired, _⟩ := rel
      obtain ⟨_, eq, dom⟩ := same _ _ _ paired
      exact ⟨eq, dom ▸ live, dead'⟩
    · intro u w hit r hs
      have hs' := (sw u w hit).stuck r hs
      obtain ⟨_, rel, _⟩ := hit
      obtain ⟨sub, eq, _⟩ := same _ _ _ rel
      rw [← eq] at hs'
      exact stuck_fewer hW hE hsem sub rel.known' hs'
  · exact sw _ _ hit

end SSA.RunCong.Bind.Proofs
