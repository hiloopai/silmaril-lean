module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.JoinedTree
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms

/-!
# Live ancestry in a pool of joined forks

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

namespace Proofs

variable {W : Type u}

abbrev Jobs (𝔸 : Type u) (S : ActSig.{u}) (W Fml X : Type u) :=
  FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)

/-- Each live non-root thread has a run token and a live parent of
smaller generation that still owes its join. -/
structure Family (t : 𝔸) (L : Jobs 𝔸 S W Fml X) (K : FMap 𝔸 Fml)
    (B : 𝔸 → Finset 𝔸) (d : 𝔸 → ℕ) : Prop where
  code : ∀ i w r, L.val i = some (w, r) → Joined (B i) w
  token : ∀ i ∈ L.dom, i ≠ t → i ∈ K.dom
  parent : ∀ i ∈ L.dom, i ≠ t → ∃ j ∈ L.dom, i ∈ B j ∧ d j < d i

namespace Family

variable {t s : 𝔸} {L : Jobs 𝔸 S W Fml X} {K : FMap 𝔸 Fml} {B : 𝔸 → Finset 𝔸} {d : 𝔸 → ℕ}
  (h : Family t L K B d)

include h

private theorem root {i : 𝔸} (hi : i ∈ L.dom) : t ∈ L.dom := by
  generalize e : d i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases same : i = t
    · exact same ▸ hi
    obtain ⟨j, hj, _, less⟩ := h.parent i hi same
    exact ih _ (e ▸ less) hj rfl

private theorem edit {w r V} (hs : s ∈ L.dom) (hw : Joined V w)
    (keep : ∀ i ∈ L.dom, i ≠ t → i ∈ B s → i ∈ V) :
    Family t (L.insert s (w, r)) K (Function.update B s V) d := by
  have dom : (L.insert s (w, r)).dom = L.dom := by rw [FMap.dom_insert, Finset.insert_eq_of_mem hs]
  constructor
  · intro i y p val
    by_cases eq : i = s
    · subst i
      rw [FMap.val_insert_self] at val
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj val)
      rw [Function.update_self]
      exact hw
    · rw [FMap.val_insert_of_ne _ eq] at val
      rw [Function.update_of_ne eq]
      exact h.code _ _ _ val
  · rw [dom]
    exact h.token
  · rw [dom]
    intro i hi ne
    obtain ⟨j, hj, child, rank⟩ := h.parent i hi ne
    refine ⟨j, hj, ?_, rank⟩
    by_cases eq : j = s
    · subst j
      rw [Function.update_self]
      exact keep i hi ne child
    · rw [Function.update_of_ne eq]
      exact child

private theorem erase (empty : B s = ∅) : Family t (L.erase s) K B d := by
  constructor
  · intro i w r val
    have ne := (Finset.mem_erase.mp (FMap.mem_dom_of_eq_some val)).1
    rw [FMap.val_erase_of_ne _ ne] at val
    exact h.code _ _ _ val
  · intro i hi ne
    exact h.token _ (Finset.mem_of_mem_erase hi) ne
  · intro i hi ne
    obtain ⟨j, hj, child, rank⟩ := h.parent i (Finset.mem_of_mem_erase hi) ne
    have diff : j ≠ s := by rintro rfl; simp [empty] at child
    exact ⟨j, Finset.mem_erase.mpr ⟨diff, hj⟩, child, rank⟩

private theorem dropToken (gone : s ∉ L.dom) : Family t L (K.erase s) B d := by
  refine ⟨h.code, ?_, h.parent⟩
  intro i hi ne
  exact Finset.mem_erase.mpr ⟨fun e => gone (e ▸ hi), h.token i hi ne⟩

private theorem add {i : 𝔸} {w r Q} (new : i ∉ L.dom) (hs : s ∈ L.dom) (debt : i ∈ B s)
    (hw : Joined ∅ w) : Family t (L.insert i (w, r)) (K.insert i Q)
      (Function.update B i ∅) (Function.update d i (d s + 1)) := by
  have diff : ∀ j ∈ L.dom, j ≠ i := fun j hj e => new (e ▸ hj)
  constructor
  · intro j y p val
    by_cases eq : j = i
    · subst j
      rw [FMap.val_insert_self] at val
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj val)
      rw [Function.update_self]
      exact hw
    · rw [FMap.val_insert_of_ne _ eq] at val
      rw [Function.update_of_ne eq]
      exact h.code _ _ _ val
  · intro j hj ne
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (h.token _ hj ne)
  · intro j hj ne
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨s, Finset.mem_insert_of_mem hs, ?_, ?_⟩
      · rwa [Function.update_of_ne (diff s hs)]
      · rw [Function.update_of_ne (diff s hs), Function.update_self]
        exact Nat.lt_succ_self _
    · obtain ⟨k, hk, child, rank⟩ := h.parent j hj ne
      refine ⟨k, Finset.mem_insert_of_mem hk, ?_, ?_⟩
      · rwa [Function.update_of_ne (diff k hk)]
      · rwa [Function.update_of_ne (diff k hk), Function.update_of_ne (diff j hj)]

end Family

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)} {t s : 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}

private theorem family_step {g z N U} (fit : FitsAt sem σ g z) (st : Step M sem σ g s N U σ')
    (hh : ∃ B d, Family t σ.pool σ.tok B d) : ∃ B d, Family t σ'.pool σ'.tok B d := by
  obtain ⟨B, d, h⟩ := hh
  have plain : ∀ {w r w' r'}, σ.pool.val s = some (w, r) → Joined (B s) w' →
      ∃ V f, Family t (σ.pool.insert s (w', r')) σ.tok V f :=
    fun ht hw => ⟨_, _, h.edit (FMap.mem_dom_of_eq_some ht) hw fun _ _ _ h => h⟩
  cases st with
  | ret ht => exact ⟨_, _, h.erase ((h.code _ _ _ ht 1).1 _ rfl)⟩
  | stop ht _ _ _ | stopRest ht _ _ _ _ =>
    have em := (joined_node.mp (h.code _ _ _ ht)).1 rfl
    exact ⟨_, _, (h.erase em).dropToken (Finset.notMem_erase _ _)⟩
  | @join i κ _ _ _ _ ht act =>
    have keep : ∀ j ∈ σ.pool.dom, j ≠ t → j ∈ B s → j ∈ (B s).erase i := by
      intro j live ne hj
      refine Finset.mem_erase.mpr ⟨?_, hj⟩
      intro eq
      subst j
      obtain ⟨Q, tok⟩ := FMap.mem_dom_iff.mp (h.token i live ne)
      obtain ⟨_, _, _, stopped, _⟩ := act.join_inv
      have no := fit.agree.stopped _ _ _ stopped
      rw [Cfg.tok_whole fit.prod tok] at no
      cases no
    exact ⟨_, _, h.edit (FMap.mem_dom_of_eq_some ht) ((joined_node.mp (h.code _ _ _ ht)).2 PUnit.unit) keep⟩
  | @fork P Q κ p pc pp r _ i _ ht _ _ _ new _ _ _ _ =>
    have mem := FMap.mem_dom_of_eq_some ht
    have ne : i ≠ s := fun e => new (e.symm ▸ mem)
    have br := (joined_node.mp (h.code _ _ _ ht)).2
    let parent := (κ (Sum.inl i), r)
    let child := (κ (Sum.inr PUnit.unit), pc)
    change ∃ V f, Family t ((σ.pool.insert i child).insert s parent) (σ.tok.insert i Q) V f
    rw [FMap.insert_comm _ ne]
    have par := h.edit (r := r) mem (br (.inl i)) (fun _ _ _ h => Finset.mem_insert_of_mem h)
    have fresh : i ∉ (σ.pool.insert s parent).dom := by simp [new, ne]
    exact ⟨_, _, par.add (s := s) fresh (Finset.mem_insert_self _ _)
      (by rw [Function.update_self]; exact Finset.mem_insert_self _ _) (br (.inr PUnit.unit))⟩
  | base ht _ _ _ _ | newlock ht _ | detach ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact plain ht ((joined_node.mp (h.code _ _ _ ht)).2 _)

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem family_move {g g' z l} (fit : FitsAt sem σ g z) (mv : Move sem σ g l σ' g')
    (hh : ∃ B d, Family t σ.pool σ.tok B d) : ∃ B d, Family t σ'.pool σ'.tok B d := by
  cases mv with
  | quiet _ | node _ _ => exact hh
  | cont out _ _ =>
    obtain ⟨B, d, h⟩ := hh
    exact ⟨_, _, h.dropToken fun hi => Finset.disjoint_left.mp fit.out hi (FMap.mem_dom_of_eq_some out)⟩

variable {E : Env 𝔸 W Fml X} {D U : Finset 𝔸} {T : Tbl 𝔸 W Fml} {w : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q z : E.Q}

private theorem family_reach {a b} (r : (sys M sem E).Reach a b)
    (h : ∃ B d, Family t a.2.1.pool a.2.1.tok B d) : ∃ B d, Family t b.2.1.pool b.2.1.tok B d := by
  induction r with
  | refl => exact h
  | tail r tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | mk hf st _ => exact family_step hf st ih
    · cases mv with
      | mk hf _ mv _ _ => exact family_move hf mv ih

theorem joined_out (hw : Joined ∅ w) (fit : Fits sem (Cfg.one T t w p o) (E.part q))
    (r : (sys M sem E).Reach (D, Cfg.one T t w p o, q) (U, σ, z)) (out : t ∈ σ.out.dom) :
    σ.pool.dom = ∅ := by
  have h : Family t (FMap.single t (w, p)) (tokOne t o) (fun _ => ∅) (fun _ => 0) := by
    constructor
    · intro i y v val
      have eq : i = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some val)
      subst i
      rw [FMap.val_single_self] at val
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj val)
      exact hw
    · exact fun i hi ne => (ne (Finset.mem_singleton.mp hi)).elim
    · exact fun i hi ne => (ne (Finset.mem_singleton.mp hi)).elim
  obtain ⟨_, _, links⟩ := family_reach r ⟨_, _, h⟩
  obtain ⟨_, endpoint⟩ := fits_reach r fit
  exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi => Finset.disjoint_left.mp endpoint.out (links.root hi) out

variable [∀ k, Nominal 𝔸 (S.Arg k)] {A A' : Type u} [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {J : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {τ : A → A'}

theorem checkpoints_of_joined (h : ∀ a, Joined ∅ (c a)) : Checkpoints M sem J sd c τ := by
  intro D a p _ _ E act T t o q _ fit n
  refine ⟨n, le_rfl, ?_⟩
  intro v w V σ z x r pre mark post out
  exact Or.inl (joined_out (joined_rounds h n a) (fits_one_iff.mp fit)
    ((pre.trans (Sys.Reach.move mark)).trans post) (FMap.mem_dom_of_eq_some out))

end Proofs

end SSA.Pool.UniformSwap
