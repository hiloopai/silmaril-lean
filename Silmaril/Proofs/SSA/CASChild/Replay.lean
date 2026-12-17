module

public import Silmaril.Proofs.SSA.CASChild.Finish

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Schedule a whole isolated prefix at the chosen slot. In this
direction it suffices to leave all its siblings idle. -/

variable {i : Thr A} {H B F : Finset A} {s : Cfg A Y} {c d : Cfg A X}
  {K : Y → Flip.Program A X} {m n p : Mem A} {t : Flip.Program A Y}
  {x y : Y} {U V : RA.View A} {f : Bit → Y}

structure Prefix (f : Bit → Y) (t : Flip.Program A Y) : Prop where
  supported : HasSupp t
  iso : ∀ V, Flip.Isolated (St.init t, Views.init V) emp
  fixed : ∀ (π : FinPerm A) b, π • f b = f b
  exits : ∀ V b, ∃ B W n, RPoolExitsV (Atomic.mach A) (St.init t, Views.init V) emp B (f b) W n
  clean : ∀ {V B y W n}, RPoolExitsV (Atomic.mach A) (St.init t, Views.init V) emp B y W n →
    n = emp ∧ CASContinuation.ViewEq B W V ∧ ∃ b, y = f b

abbrev Step (a : State A X) (B : Finset A) (b : State A X) :=
  RPoolStep (Atomic.mach A) a.1 a.2 B b.1 b.2

private abbrev Both (A X Y : Type) [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] :=
  State A Y × State A X × Finset A

private def Move (F : Finset A) (a : Both A X Y) (B : Finset A) (b : Both A X Y) : Prop :=
  Step a.1 B b.1 ∧ Step a.2.1 B b.2.1 ∧ b.2.2 ⊆ B ∪ a.2.2 ∧ Disjoint B F

private theorem paths {a b : Both A X Y} (h : Machine.Chain (Move F) a B b) :
    Machine.Chain Step a.1 B b.1 ∧ Machine.Chain Step a.2.1 B b.2.1 ∧
    b.2.2 ⊆ B ∪ a.2.2 ∧ Disjoint B F := by
  induction h with
  | refl => exact ⟨.refl _, .refl _, Finset.subset_union_right, Finset.disjoint_empty_left _⟩
  | step k _ ih =>
    refine ⟨.step k.1 ih.1, .step k.2.1 ih.2.1, ?_, Finset.disjoint_union_left.mpr ⟨k.2.2.2, ih.2.2.2⟩⟩
    intro a ha
    rcases Finset.mem_union.mp (ih.2.2.1 ha) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp (k.2.2.1 h) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h

private theorem exiting {a b : State A Y} (path : Machine.Chain Step a B b) (done : b.1.1.Done y) :
    RPoolExitsV (Atomic.mach A) a.1 a.2 B y (b.1.2.view Thr.main) b.2 := by
  induction path with
  | refl => exact .done done
  | step hs _ ih => exact .step hs (ih done)

private theorem ended_blank (iso : Flip.Isolated s p) (done : s.1.Done y) :
    s = (St.init (Tree.ret y), Views.init (s.2.view Thr.main)) := by
  cases iso with
  | ret =>
    have e := (St.done_iff.mp done).1
    rw [St.tree_init_main (Tree.finSupp_ret _)] at e
    cases Tree.ret_inj (Option.some.inj e)
    rfl
  | more _ en => exact (St.not_done_of_enabled en.choose_spec ⟨_, done⟩).elim

private theorem no_step {s' : Cfg A Y}
    (h : RPoolStep (Atomic.mach A) (St.init (Tree.ret y), Views.init V) p B s' n) : False := by
  cases h
  all_goals
    have tr := ‹(St.init _).tree _ = _›
    have hi := St.mem_threads.mpr ⟨_, tr⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    rw [hi, St.tree_init_main (Tree.finSupp_ret _)] at tr
    exact Tree.ret_ne_node _ _ _ (Option.some.inj tr)

theorem Prefix.replay (pre : Prefix f t) (b : Bit) (hk : Binds K)
    (tr : d.1.tree i = some (Tree.bind t K)) (n : Mem A) (F : Finset A) :
    ∃ B c, Machine.Chain Step (d, n) B (c, n) ∧ Disjoint B F ∧
      Le (resume d i (K (f b))) n c n ∧ c.1 = d.1.setTree i (K (f b)) ∧ CASContinuation.ViewsEq B c.2 d.2 := by
  let V := d.2.view i
  let s := (St.init t, Views.init V)
  let N := F ∪ supp (𝔸 := A) (d, n)
  let P := fun s p (a : Both A X Y) => a.1 = (s, p) ∧ Flip.Isolated s p ∧
    Group i a.2.2 K s a.2.1.1 d ∧ Join p n a.2.1.2
  have init : P s emp ((s, emp), (d, n), ∅) :=
    ⟨rfl, pre.iso V, ⟨Socket.initial tr pre.supported, Peers.refl ..⟩, join_comm (join_emp n)⟩
  obtain ⟨_, _, _, run⟩ := pre.exits V b
  obtain ⟨B, y, p, u, a, path, ⟨eq, iso, g, split⟩, done, obs⟩ :=
    RPoolExitsV.chain Atomic.equivariant P (fun a => N ∪ supp a.2.1) (Move N)
      (fun s p a C u q pair st avoid => by
        obtain ⟨eq, iso, g, split⟩ := pair
        cases iso with
        | ret => exact (no_step st).elim
        | more hd _ safe next =>
          obtain ⟨c, m, H, sub, hs, ju, group⟩ :=
            g.push hk hd safe split st (avoid.mono_right Finset.subset_union_right)
          refine ⟨((u, q), (c, m), H), ⟨?_, hs, sub, avoid.mono_right Finset.subset_union_left⟩,
            rfl, next _ _ _ st, group, ju⟩
          rw [eq]; exact st) run init
  obtain ⟨π, image, _⟩ := Res.mk_eq_mk.mp obs
  have value : y = f b := (congrArg Prod.fst image).symm.trans (pre.fixed π b)
  subst y
  obtain ⟨r, go, sub, avoid⟩ := paths path
  rw [eq] at r
  obtain ⟨clear, vu, _⟩ := pre.clean (exiting r done)
  change p = emp at clear
  subst p
  have restore := join_func split (join_comm (join_emp n))
  have blank := ended_blank iso done
  rw [blank] at g
  have tail := (g.finish (St.mem_threads.mpr ⟨_, tr⟩) (by simpa only [Finset.union_empty] using sub)
    (avoid.mono_right Finset.subset_union_right) vu).2
  refine ⟨B, a.2.1.1, ?_, avoid.mono_right Finset.subset_union_left, tail⟩
  rw [show (a.2.1.1, n) = a.2.1 from Prod.ext rfl restore.symm]
  exact go

private theorem prepend {a b : State A X} (path : Machine.Chain Step a B b) :
    Reply B b.1 b.2 a.1 a.2 := by
  induction path with
  | refl => exact ⟨fun z h => by rwa [Res.nu_empty], id, id⟩
  | step hs _ ih =>
    refine ⟨fun z r => ?_, fun r => .of_step hs (ih.div r), fun r => dead_next hs (ih.dead r)⟩
    have got := returns_next hs (ih.returns z r)
    induction z using Res.ind with
    | h D p => simpa only [Res.nu_mk, Finset.union_assoc] using got

theorem Prefix.intro_choice (pre : Prefix f t) (b : Bit) (hk : Binds K)
    (tr : d.1.tree i = some (Tree.bind t K)) (n : Mem A) :
    Le (resume d i (K (f b))) n d n := by
  obtain ⟨B, c, go, fr, tail, _⟩ := pre.replay b hk tr n (supp (𝔸 := A) (resume d i (K (f b)), n))
  have h := prepend go
  refine ⟨fun z r => ?_, h.div ∘ tail.diverges, h.dead ∘ tail.deadlocks⟩
  have got := h.returns z (tail.returns z r)
  rwa [Res.nu_eq_of_disjoint (fr.mono_right (returns_supp r))] at got

end
end SSA.CASChild.Proofs
