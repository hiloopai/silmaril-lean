module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Immediate.Defs
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Detached.Stop

/-! Track the one outstanding detach across arbitrary interleavings in
Neel Krishnaswami's SSA-v2 pool. See
[the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

namespace SSA.LoopConversion.SilentTransfer.Proofs.Detached

open Pool Nom SepAlg Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A]
variable {c : (thr A).Tr X} {b : Option A} {k : X → (thr A).Tr Y}

private theorem worker_bind (w : BaseToStop c) : BaseToStop (Tree.bind c k) := by
  induction w with
  | stop => rw [Tree.stopT_bind]; exact .stop
  | base _ ih => rw [Tree.bind_node]; exact .base ih

public theorem bind (w : Immediate b c) (next : ∀ x, Immediate none (k x)) :
    Immediate b (Tree.bind c k) := by
  induction w with
  | ret x => rw [Tree.ret_bind]; exact next x
  | base _ ih => rw [Tree.bind_node]; exact .base ih
  | fork child _ ih => rw [Tree.bind_node]; exact .fork (worker_bind child) ih
  | detach _ ih => rw [Tree.bind_node]; exact .detach ih

private noncomputable abbrev sig (A : Type) [DecidableEq A] [Infinite A] := thrSigF A (thr A).Fml (model A).sig

private def rule (b : Option A) (t i : A) (α : (sig A).Act) :
    ((sig A).R α → (thr A).Tr X) → Prop :=
  match α with
  | ⟨.inl _, _⟩ => fun κ => (i = t ∧ ∀ x, Immediate b (κ x)) ∨ (i ≠ t ∧ ∀ x, BaseToStop (κ x))
  | ⟨.inr .fork, _⟩ => fun κ => i = t ∧ b = none ∧ BaseToStop (κ (.inr .unit)) ∧
      ∀ a, Immediate (some a) (κ (.inl a))
  | ⟨.inr .detach, a⟩ => fun κ => i = t ∧ b = some a ∧ Immediate none (κ .unit)
  | ⟨.inr .stop, _⟩ => fun _ => i ≠ t
  | _ => fun _ => False

private abbrev roles (t i : A) (b : Option A) (c : (thr A).Tr X) :=
  (i = t ∧ Immediate b c) ∨ (i ≠ t ∧ BaseToStop c)

private theorem at_node {t i : A} {α : (sig A).Act} {κ : (sig A).R α → (thr A).Tr X}
    (h : roles t i b c) (eq : c = Tree.node α κ) : rule b t i α κ := by
  rcases h with ⟨same, hw⟩ | ⟨ne, hw⟩
  · cases hw with
    | ret _ => exact (Tree.ret_ne_node _ _ _ eq).elim
    | base next =>
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact .inl ⟨same, next⟩
    | fork child parent =>
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact ⟨same, rfl, child, parent⟩
    | detach next =>
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact ⟨same, rfl, next⟩
  · cases hw with
    | stop =>
      rw [Tree.stopT_eq] at eq
      obtain rfl := Tree.node_act_inj eq
      exact ne
    | base next =>
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact .inr ⟨ne, next⟩

private theorem at_ret {t i : A} {x : X} (h : roles t i b c) (eq : c = Tree.ret x) :
    i = t ∧ b = none := by
  rcases h with ⟨same, hw⟩ | ⟨_, hw⟩
  · cases hw with
    | ret => exact ⟨same, rfl⟩
    | base | fork | detach => exact (Tree.ret_ne_node _ _ _ eq.symm).elim
  · cases hw with
    | stop => rw [Tree.stopT_eq] at eq; exact (Tree.ret_ne_node _ _ _ eq.symm).elim
    | base => exact (Tree.ret_ne_node _ _ _ eq.symm).elim


private abbrev PartS (A : Type) [DecidableEq A] [Infinite A] := Part A (Heap A) (thr A).Fml
private abbrev Table (A : Type) [DecidableEq A] [Infinite A] := Tbl A (Heap A) (thr A).Fml
private abbrev Jobs (A X : Type) [DecidableEq A] [Infinite A] := FMap A ((thr A).Tr X × PartS A)

private structure Family (t : A) (b : Option A) (L : Jobs A X) (T : Table A) : Prop where
  pending : b ≠ none → t ∈ L.dom
  code : ∀ i c p, L.val i = some (c, p) → roles t i b c
  gone : ∀ i ∈ L.dom, i ≠ t → b ≠ some i → T.th.val i = none

namespace Family

variable {t s : A} {T T' : Table A} {L : Jobs A X} {p : PartS A}
  (h : Family t b L T)

include h

private theorem edit {v : Option A} (alive : s ∈ L.dom) (new : roles t s v c)
    (change : b ≠ v → s = t)
    (gone : ∀ i ∈ L.dom, i ≠ t → v ≠ some i → T'.th.val i = none) :
    Family t v (L.insert s (c, p)) T' where
  pending due := by
    by_cases e : b = v
    · exact Finset.mem_insert_of_mem (h.pending (e.symm ▸ due))
    · rw [change e]; exact Finset.mem_insert_self ..
  code i d w eq := by
    by_cases e : i = s
    · subst i
      rw [FMap.val_insert_self] at eq
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj eq)
      exact new
    rw [FMap.val_insert_of_ne _ e] at eq
    rcases h.code _ _ _ eq with ⟨same, code⟩ | child
    · have keep : b = v := by by_contra diff; exact e (same.trans (change diff).symm)
      exact .inl ⟨same, keep ▸ code⟩
    · exact .inr child
  gone := by rw [FMap.dom_insert, Finset.insert_eq_of_mem alive]; exact gone

private theorem drop (still : b ≠ none → t ≠ s) (keep : ∀ i ≠ s, T'.th.val i = T.th.val i) :
    Family t b (L.erase s) T' where
  pending due := Finset.mem_erase.mpr ⟨still due, h.pending due⟩
  code i d w eq := by
    have ne := (Finset.mem_erase.mp (FMap.mem_dom_of_eq_some eq)).1
    rw [FMap.val_erase_of_ne _ ne] at eq
    exact h.code _ _ _ eq
  gone i live ne due := by
    obtain ⟨diff, hit⟩ := Finset.mem_erase.mp live
    exact (keep i diff).trans (h.gone i hit ne due)

omit h in
private theorem add (h : Family t (some s) L T) (ne : s ≠ t) (child : BaseToStop c) :
    Family t (some s) (L.insert s (c, p)) T where
  pending due := Finset.mem_insert_of_mem (h.pending due)
  code i d w eq := by
    by_cases e : i = s
    · subst i
      rw [FMap.val_insert_self] at eq
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj eq)
      exact .inr ⟨ne, child⟩
    rw [FMap.val_insert_of_ne _ e] at eq
    exact h.code _ _ _ eq
  gone i live other due := by
    rcases Finset.mem_insert.mp live with rfl | hit
    · exact (due rfl).elim
    exact h.gone i hit other due

end Family

variable {σ σ' : Cfg A (model A).sig (Heap A) (thr A).Fml X} {s t : A}

private theorem step {g B N} (go : Step (model A).Mt (thr A).sem σ g s B N σ')
    (h : Family t b σ.pool σ.toTbl) : ∃ v, Family t v σ'.pool σ'.toTbl := by
  have live := go.mem_pool
  cases go with
  | ret ht =>
    have em := (at_ret (h.code _ _ _ ht) rfl).2
    exact ⟨b, h.drop (fun due => (due em).elim) (fun _ _ => rfl)⟩
  | stop ht _ _ _ =>
    have ne : s ≠ t := at_node (h.code _ _ _ ht) rfl
    exact ⟨b, h.drop (fun _ => ne.symm) (fun _ diff => FMap.val_insert_of_ne _ diff _)⟩
  | stopRest ht _ _ _ _ =>
    have ne : s ≠ t := at_node (h.code _ _ _ ht) rfl
    exact ⟨b, h.drop (fun _ => ne.symm) (fun _ _ => rfl)⟩
  | @base _ _ κ _ _ _ _ x _ _ ht _ _ _ _ =>
    have shape : roles t s b (κ x) := by
      rcases at_node (h.code _ _ _ ht) rfl with ⟨e, parent⟩ | ⟨e, child⟩
      · exact .inl ⟨e, parent x⟩
      · exact .inr ⟨e, child x⟩
    exact ⟨b, h.edit live shape (fun ne => (ne rfl).elim) h.gone⟩
  | @detach i κ _ _ T' ht act =>
    obtain ⟨root, debt, next⟩ := at_node (h.code _ _ _ ht) rfl
    cases act
    refine ⟨none, h.edit live (.inl ⟨root, next⟩) (fun _ => root) ?_⟩
    intro j hj ne _
    by_cases eq : j = i
    · subst j; exact FMap.val_erase_self ..
    exact (FMap.val_erase_of_ne _ eq).trans (h.gone j hj ne (fun same => eq (Option.some.inj (same.symm.trans debt))))
  | @fork P Q κ _ pc _ r _ i T' ht _ _ _ new _ act _ _ =>
    obtain ⟨root, clear, child, par⟩ := at_node (h.code _ _ _ ht) rfl
    have ne : i ≠ s := fun e => new (e.symm ▸ live)
    cases act
    let parent := (κ (.inl i), r)
    let worker := (κ (.inr .unit), pc)
    let table := σ.toTbl.thIns i (Q, .running)
    change ∃ v, Family t v ((σ.pool.insert i worker).insert s parent) table
    rw [FMap.insert_comm _ ne]
    have set : Family t (some i) (σ.pool.insert s parent) table := by
      refine h.edit live (.inl ⟨root, par i⟩) (fun _ => root) ?_
      intro j hj diff _
      have outside : j ≠ i := fun e => new (e ▸ hj)
      exact (FMap.val_insert_of_ne _ outside _).trans (h.gone j hj diff (by simp [clear]))
    exact ⟨_, set.add (root ▸ ne) child⟩
  | join ht _ | newlock ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact False.elim (at_node (h.code _ _ _ ht) rfl)

private theorem move {g g' l} (go : Move (thr A).sem σ g l σ' g')
    (h : Family t b σ.pool σ.toTbl) : Family t b σ'.pool σ'.toTbl := by
  cases go with
  | quiet | cont => exact h
  | node act fresh =>
    refine ⟨h.pending, h.code, fun i hi ne due => ?_⟩
    exact Ahead.missing_node act (h.gone i hi ne due)
      (fun e => Finset.disjoint_left.mp fresh e (Finset.mem_union_left _ hi))

private theorem reach {E : Pool.Env A (Heap A) (thr A).Fml X} {u v}
    (run : (sys (model A).Mt (thr A).sem E).Reach u v)
    (init : ∃ b, Family t b u.2.1.pool u.2.1.toTbl) : ∃ b, Family t b v.2.1.pool v.2.1.toTbl := by
  induction run with
  | refl => exact init
  | tail _ tr ih =>
    obtain ⟨b, h⟩ := ih
    rcases tr with go | ⟨_, go⟩
    · cases go with
      | mk _ st _ => exact step st h
    · cases go with
      | mk _ _ mv _ _ => exact ⟨b, move mv h⟩

variable [Nominal A X] [Nominal A Y]

public theorem immediate {s : Finset A} {P : Set (X × Part A (Heap A) (thr A).Fml)}
    {c : X → (thr A).Tr (Y ⊕ X)} (ok : ∀ x, Immediate none (c x)) : DetachedBatches s P c := by
  have all (n : ℕ) (x : X) : Immediate none (Tree.rounds c n x) := by
    induction n generalizing x with
    | zero => exact .ret _
    | succ n ih =>
      apply bind (ok x)
      rintro (y | z)
      · exact .ret _
      · exact ih z
  intro E _ D T i x p o q _ _ _ fit n
  refine ⟨n, le_rfl, ?_⟩
  intro V ρ r y w path out
  have init : Family i none (FMap.single i (Tree.rounds c n x, p)) T := by
    refine ⟨fun e => (e rfl).elim, ?_, fun j hj ne => (ne (Finset.mem_singleton.mp hj)).elim⟩
    intro j f g hj
    have eq := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hj)
    subst j
    rw [FMap.val_single_self] at hj
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hj)
    exact .inl ⟨rfl, all n x⟩
  obtain ⟨b, h⟩ := reach path ⟨none, init⟩
  obtain ⟨_, final⟩ := fits_reach path (fits_one_iff.mp fit)
  have ended : i ∉ ρ.pool.dom := fun hit => Finset.disjoint_left.mp final.out hit (FMap.mem_dom_of_eq_some out)
  have clear : b = none := by by_contra due; exact ended (h.pending due)
  intro j f g hj
  have al := FMap.mem_dom_of_eq_some hj
  have ne : j ≠ i := fun eq => ended (eq ▸ al)
  exact ⟨h.gone j al ne (by simp [clear]), ((h.code j f g hj).resolve_left fun h => ne h.1).2⟩

end SSA.LoopConversion.SilentTransfer.Proofs.Detached
