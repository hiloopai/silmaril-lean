module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Step

/-! Construct missing executions or zip two given trajectories, retaining
every state. Infer the unlabelled schedule from changed RAV histories. -/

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
variable {S A : Type} {r : S → A → S → Prop} {s z : S} {es : List A} {ss : List S}

theorem Trace.execution (h : Trace r s es ss z) : Execution r s es z := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

theorem record (h : Execution r s es z) : ∃ ss, Trace r s es ss z := by
  induction h with
  | nil => exact ⟨[], .nil _⟩
  | cons step _ ih => obtain ⟨_, tr⟩ := ih; exact ⟨_, .cons step tr⟩

variable {I : Type} {f : Workers I} {ds ys : Streams I} {ps : List (I × Byte)}
    {u u' : SailState X} {v v' : RAVState X} {us : List (SailState X)} {vs : List (RAVState X)}
    {pairs : List (SailState X × RAVState X)}

theorem project_trace {a b : SailState X × RAVState X} (tr : Trace (Paired f) a ps pairs b) :
    Trace (CheckedStep f) a.1 ps (pairs.map Prod.fst) b.1 ∧
    Trace (RawStep f) a.2 ps (pairs.map Prod.snd) b.2 := by
  induction tr with
  | nil => exact ⟨.nil _, .nil _⟩
  | cons step _ ih =>
    obtain ⟨checked, raw⟩ := unzip_step step
    exact ⟨.cons checked ih.1, .cons raw ih.2⟩

theorem couple_trace {a b : SailState X × RAVState X}
    (h : agrees a.1.2.bytes (SSA.RAV.erase a.2.2.mem)) (tr : Trace (Paired f) a ps pairs b) :
    Coupled a.1.1 a.1.2 a.2.1 a.2.2 (ps.map fun p => (f.put p).event) b.1.1 b.1.2 b.2.1 b.2.2 := by
  induction tr with
  | nil => exact .nil h
  | @cons z y x p ps tail step _ ih =>
    obtain ⟨⟨q, k⟩, σ, s⟩ := z
    obtain ⟨⟨o, l⟩, τ, t⟩ := y
    cases step with
    | cons _ offer act req ans finish =>
      cases finish with | nil eq => exact .cons h offer act req ans (ih eq)

variable [DecidableEq I]

theorem zip_trace (ok : Ready f ds u v) (go : Execution Consume ds ps ys)
    (old : Trace (CheckedStep f) u ps us u') (raw : Trace (RawStep f) v ps vs v') :
    ∃ pairs, Trace (Paired f) (u, v) ps pairs (u', v') ∧ pairs.map Prod.fst = us ∧
      pairs.map Prod.snd = vs ∧ Ready f ys u' v' := by
  induction go generalizing u v us vs with
  | nil => cases old; cases raw; exact ⟨[], .nil _, rfl, rfl, ok⟩
  | cons take _ ih =>
    cases old with
    | cons step1 tail1 =>
      cases raw with
      | cons step2 tail2 =>
        obtain ⟨pair, inv⟩ := zip_step ok take step1 step2
        obtain ⟨_, tr, rfl, rfl, inv'⟩ := ih inv tail1 tail2
        exact ⟨_, .cons pair tr, rfl, rfl, inv'⟩

theorem realize (ok : Ready f ds u v) (go : Execution Consume ds ps ys) :
    ∃ u' v' pairs, Trace (Paired f) (u, v) ps pairs (u', v') ∧ Ready f ys u' v' := by
  induction go generalizing u v with
  | nil => exact ⟨_, _, [], .nil _, ok⟩
  | @cons ds ts ys p ps take _ ih =>
    obtain ⟨i, d⟩ := p
    obtain ⟨_, head, _⟩ := show Consume .. from take
    obtain ⟨⟨o, step1⟩, step2⟩ := both ok head
    let now := (v.2.view (f.id i)).ts (f.cell i).addr
    obtain ⟨z, raw, _⟩ := step2 ⟨now + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
    obtain ⟨pair, inv⟩ := zip_step ok take step1 raw
    obtain ⟨_, _, _, tr, inv'⟩ := ih inv
    exact ⟨_, _, _, .cons pair tr, inv'⟩

theorem raw_iff (ok : Ready f ds u v) (go : Execution Consume ds ps ys) :
    Trace (RawStep f) v ps vs v' ↔ ∃ u' pairs,
      Trace (Paired f) (u, v) ps pairs (u', v') ∧ pairs.map Prod.snd = vs ∧ Ready f ys u' v' := by
  constructor
  · intro raw
    obtain ⟨_, _, _, path, _⟩ := realize ok go
    obtain ⟨_, tr, _, eq, inv⟩ := zip_trace ok go (project_trace path).1 raw
    exact ⟨_, _, tr, eq, inv⟩
  · rintro ⟨_, _, tr, rfl, _⟩
    exact (project_trace tr).2

theorem checked_iff (ok : Ready f ds u v) (go : Execution Consume ds ps ys) :
    Trace (CheckedStep f) u ps us u' ↔ ∃ v' pairs,
      Trace (Paired f) (u, v) ps pairs (u', v') ∧ pairs.map Prod.fst = us ∧ Ready f ys u' v' := by
  constructor
  · intro old
    obtain ⟨_, _, _, path, _⟩ := realize ok go
    obtain ⟨_, tr, eq, _, inv⟩ := zip_trace ok go old (project_trace path).2
    exact ⟨_, _, tr, eq, inv⟩
  · rintro ⟨_, _, tr, rfl, _⟩
    exact (project_trace tr).1

end

variable {I : Type} {f : Workers I} {u u' : SailState X} {v v' : RAVState X} {ds ys : Streams I}

variable [DecidableEq I]

private theorem cut {B : Finset Nat} (closed : Closed f ds v) (go : Delta v B v') :
    B = ∅ ∧ ∃ p ys, Consume ds p ys ∧ RawStep f v p v' ∧ Closed f ys v' := by
  obtain ⟨σ, V, m⟩ := v
  obtain ⟨τ, U, n⟩ := v'
  obtain ⟨hop, changed⟩ := go
  cases hop with
  | @base _ _ j k x κ _ _ _ a new node act _ _ =>
    rcases closed _ _ node with h | ⟨i, r, rfl, e, h⟩
    · exact (h _ _ _ rfl).elim
    cases eq : ds i with
    | nil =>
      simp only [eq, List.foldr_nil] at e
      exact (h _ _ _ e.symm).elim
    | cons d rest =>
      simp only [eq, List.foldr_cons] at e
      have ek : k = .write := Sum.inl.inj (SSA.Tree.node_kind_eq e)
      subst k
      obtain ⟨rfl, rfl⟩ := SSA.Tree.node_mk_inj e
      cases a
      obtain ⟨_, phase, hit, sub, _⟩ := show _ from act
      obtain ⟨_, entry, _⟩ := SSA.RAV.write_ne_none (phase.trans_ne (Option.some_ne_none _))
      obtain ⟨_, rfl, _⟩ := SSA.RAV.write_mem entry phase hit sub
      have ident : slot (f.id i) = .inl (f.id i) := ite_eq_right (f.pos i)
      refine ⟨rfl, (i, d), _, ⟨rest, eq, rfl⟩, ?_, ?_⟩
      · let w := f.put (i, d)
        have hd : Pending σ w (fun _ => rest.foldr (ravStore (f.cell i).addr) r) := by
          unfold Pending w Workers.put; rw [ident]; exact node
        apply raw_of_seen hd
        apply (seen_iff hd).2
        refine ⟨⟨V.setView (.inl (f.id i)) new, n⟩, ?_, ?_⟩
        · change ∃ U, (SSA.RAV.mach Nat).ActStep ⟨.write, (((f.cell i).addr, value d), V.view (slot (f.id i)))⟩
                m ∅ (.unit, U) n ∧ V.setView (.inl (f.id i)) new = V.setView (slot (f.id i)) U
          rw [ident]; exact ⟨new, act, rfl⟩
        · change _ = config (σ.setTree (slot (f.id i)) _) _
          rw [ident]; rfl
      · intro j tr a
        change (σ.setTree (.inl (f.id i)) (rest.foldr (ravStore (f.cell i).addr) r)).tree j = some tr at a
        by_cases same : j = .inl (f.id i)
        · subst j
          have self := St.tree_setTree_self (St.mem_threads.2 ⟨_, node⟩)
            ⟨_, SSA.Tree.supports_node_sub (St.supports_tree (SSA.Nom.supp_supports _) node) .unit⟩
          exact .inr ⟨i, r, rfl, by rw [Function.update_self]; exact Option.some.inj (a.symm.trans self), h⟩
        · rw [St.tree_setTree_of_ne same] at a
          rcases closed j tr a with h | ⟨j', t, rfl, e, h⟩
          · exact .inl h
          have diff : j' ≠ i := fun h => same (by rw [h])
          exact .inr ⟨j', t, rfl, by rw [Function.update_of_ne diff]; exact e, h⟩
  | _ => exact (changed rfl).elim

theorem recover_changes {bs : List (Finset Nat)} {vs : List (RAVState X)}
    (closed : Closed f ds v) (go : Trace Delta v bs vs v') :
    ∃ ps ys, Execution Consume ds ps ys ∧ labels ps = bs ∧ Trace (RawStep f) v ps vs v' ∧ Closed f ys v' := by
  induction go generalizing ds with
  | nil => exact ⟨[], ds, .nil _, rfl, .nil _, closed⟩
  | cons step _ ih =>
    obtain ⟨rfl, p, ts, take, raw, closed⟩ := cut closed step
    obtain ⟨ps, ys, go, rfl, tape, fin⟩ := ih closed
    exact ⟨p :: ps, ys, .cons take go, rfl, .cons raw tape, fin⟩

omit [DecidableEq I] in
theorem forget_workers {ps : List (I × Byte)} {vs : List (RAVState X)}
    (go : Trace (RawStep f) v ps vs v') : Trace Delta v (labels ps) vs v' := by
  induction go with
  | nil => exact .nil _
  | cons act _ ih => exact .cons ⟨act.1.1, act.1.2.1⟩ ih

/-- Recover the schedule and replies from arbitrary memory-changing raw prefixes. -/
theorem changing_iff {bs : List (Finset Nat)} {vs : List (RAVState X)}
    (ok : Ready f ds u v) (closed : Closed f ds v) :
    Trace Delta v bs vs v' ↔ ∃ ps ys u' ts, Execution Consume ds ps ys ∧
      labels ps = bs ∧ Trace (Paired f) (u, v) ps ts (u', v') ∧ ts.map Prod.snd = vs ∧ Ready f ys u' v' := by
  constructor
  · intro tr
    obtain ⟨ps, ys, go, eq, raw, _⟩ := recover_changes closed tr
    obtain ⟨_, _, tr, matchVs, inv⟩ := (raw_iff ok go).1 raw
    exact ⟨_, _, _, _, go, eq, tr, matchVs, inv⟩
  · rintro ⟨_, _, _, _, _, rfl, tr, rfl, _⟩
    exact forget_workers (project_trace tr).2

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs
