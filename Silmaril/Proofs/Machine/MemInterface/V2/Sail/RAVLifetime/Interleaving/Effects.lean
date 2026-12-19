module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Trace

/-! Per-worker projections, transferred parts and residual continuations. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

section
variable {I : Type} [DecidableEq I] {ds ys : Streams I} {ps : List (I × Byte)}

theorem shuffle_iff : Execution Consume ds ps ys ↔ ∀ i, ds i = stream i ps ++ ys i := by
  induction ps generalizing ds with
  | nil =>
    constructor
    · intro go; cases go; exact fun _ => rfl
    · intro agree
      have : ds = ys := funext agree
      subst ds
      exact .nil _
  | cons p ps ih =>
    constructor
    · intro go
      cases go with
      | cons step rest =>
        obtain ⟨xs, head, rfl⟩ := step
        intro i
        have cur := ih.1 rest i
        by_cases same : i = p.1
        · subst i
          simpa [head, stream] using cur
        · simpa [stream, same] using cur
    · intro h
      let tail := stream p.1 ps ++ ys p.1
      have hd : ds p.1 = p.2 :: tail := by simpa [stream, tail] using h p.1
      refine .cons (t := Function.update ds p.1 tail) ⟨tail, hd, rfl⟩ (ih.2 ?_)
      intro i
      by_cases same : i = p.1
      · subst i; simp [tail]
      · simpa [stream, same] using h i

variable {f : Workers I} {u u' : SailState X} {v v' : RAVState X}
    {w : I × Byte} {tr : List (SailState X × RAVState X)}

theorem resulting (ok : Ready f ds u v) (play : Execution Consume ds ps ys)
    (path : Trace (Paired f) (u, v) ps tr (u', v')) {i : I} {b : Byte}
    (holds : Owns v.2 (f.id i) (f.cell i).addr b) :
    Owns v'.2 (f.id i) (f.cell i).addr (Relay.result b (stream i ps)) := by
  induction play generalizing u v tr b with
  | nil => cases path; exact holds
  | @cons ds ts ys p ps take tail ih =>
    obtain ⟨j, d⟩ := p
    cases path with
    | @cons _ middle _ _ _ _ hop run =>
      obtain ⟨s, r⟩ := middle
      obtain ⟨old, raw⟩ := unzip_step hop
      have inv := (zip_step ok take old raw).2
      obtain ⟨_, head, _⟩ := take
      obtain ⟨_, _, _, node⟩ := heads ok head
      obtain ⟨g, b₀, seen⟩ := ok.currency j
      obtain ⟨k, gt, e⟩ := (clock_iff node seen).1 raw.1
      have out : r.2 = v.2.stamp (f.id j) (f.cell j).addr d k :=
        congrArg (fun x => Data.mk x.1.2 x.2) e
      by_cases same : i = j
      · subst j
        have reply : Reply v.2 (f.put (i, d)).event r.2 := (write_iff seen).2 ⟨k, gt, out⟩
        have eq : stream i ((i, d) :: ps) = d :: stream i ps := by simp [stream]
        rw [eq]
        exact ih inv run (b := d) ⟨g, after_write seen reply⟩
      · obtain ⟨g, h⟩ := holds
        have returned : Owns r.2 (f.id i) (f.cell i).addr b := by
          rw [out]
          exact ⟨_, preserve (w := f.put (j, d)) h (f.workers.ne same) (f.cells.ne same) k⟩
        simpa [stream, same] using ih inv run returned

end

open _root_.SSA.Nom
variable {I : Type} {f : Workers I} {ds ys ts : Streams I}

section
variable {S : SSA.ActSig} [∀ k, Nominal Nat (S.Arg k)] [∀ k, Nominal Nat (S.Ret k)]
    {σ τ ρ : SSA.St Nat S X} {W : Nat → Byte → Program S X → Program S X}

private theorem evolve [DecidableEq I] {i : I} {b : Byte} {rest : List Byte}
    {tr : Program S X} (head : ds i = b :: rest)
    (node : σ.tree (.inl (f.id i)) = some (W (f.cell i).addr b tr))
    (inj : Function.Injective (W (f.cell i).addr b))
    (seen : (σ.setTree (.inl (f.id i)) tr).tree (.inl (f.id i)) = some tr) :
    Stable f W ds (Function.update ds i rest) σ (σ.setTree (.inl (f.id i)) tr) := by
  refine ⟨St.tree_setTree_of_ne (show Thr.main ≠ .inl (f.id i) from fun e => nomatch e) _, St.thr_dom_setTree ..,
    fun _ => St.mode_setTree .., ?_⟩
  intro j r e
  by_cases eq : j = i
  · subst j
    rw [head, List.foldr_cons] at e
    rw [Function.update_self, seen, inj (Option.some.inj (node.symm.trans e))]
  · rw [Function.update_of_ne eq, St.tree_setTree_of_ne (Sum.inl_injective.ne (f.workers.ne eq))]
    exact e
end

variable [DecidableEq I] {u u' : SailState X} {v v' : RAVState X} {ps : List (I × Byte)}
    {tr : List (SailState X × RAVState X)}

theorem frame (ok : Ready f ds u v) (play : Execution Consume ds ps ys)
    (path : Trace (Paired f) (u, v) ps tr (u', v')) :
    u'.1.ledger = u.1.ledger ∧ u'.1.world = u.1.world ∧
    Stable f legacyStore ds ys u.1.site.pool u'.1.site.pool ∧ Stable f ravStore ds ys v.1 v'.1 := by
  induction play generalizing u v tr with
  | nil => cases path; exact ⟨rfl, rfl, .refl, .refl⟩
  | @cons ds ts ys p ps take tail ih =>
    obtain ⟨i, d⟩ := p
    cases path with
    | @cons _ middle _ _ _ _ hop run =>
      obtain ⟨s, r⟩ := middle
      obtain ⟨old, raw⟩ := unzip_step hop
      have inv := (zip_step ok take old raw).2
      obtain ⟨l, w, src, dst⟩ := ih inv run
      obtain ⟨bs, head, rfl⟩ := take
      obtain ⟨x, y, a, b⟩ := heads ok head
      have he := (offered (w := f.put (i, d)) (f.pos i) (ok.active i) (ok.fits i) (ok.live i) a).1 old.1
      rw [he] at l w src
      obtain ⟨z, _, he⟩ := (seen_iff b).1 raw.1
      have slotEq : slot (f.id i) = .inl (f.id i) := ite_eq_right (f.pos i)
      have eq : r.1 = v.1.setTree (slot (f.id i)) (bs.foldr (ravStore (f.cell i).addr) y) :=
        congrArg (fun p => p.1.1) he
      rw [eq, slotEq] at dst
      change v.1.tree (slot (f.id i)) = _ at b
      rw [slotEq] at b
      refine ⟨l, w, Stable.trans ?_ src, Stable.trans ?_ dst⟩
      · apply evolve (W := legacyStore) head a
        · intro _ _ h; exact congrFun (SSA.Tree.node_mk_inj h).2 .unit
        · exact St.tree_setTree_self (St.mem_threads.2 ⟨_, a⟩)
            ⟨_, SSA.Tree.supports_node_sub (St.supports_tree (supp_supports _) a) .unit⟩
      · apply evolve (W := ravStore) head b
        · intro _ _ h; exact congrFun (SSA.Tree.node_mk_inj h).2 .unit
        · exact St.tree_setTree_self (St.mem_threads.2 ⟨_, b⟩)
            ⟨_, SSA.Tree.supports_node_sub (St.supports_tree (supp_supports _) b) .unit⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs
