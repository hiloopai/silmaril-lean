module

public import Silmaril.SSA.LocalDivergence.Relay.Challenge.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerEdge.Thms
import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
import Silmaril.SSA.LocalDivergence.Relay.Bound.Thms
import Silmaril.SSA.LocalDivergence.Relay.Hidden.Thms
import Silmaril.SSA.LocalDivergence.Relay.Nominal.Thms

/-!
# Recording the challenge bound before disclosure

A read can replace the hidden-name invariant by a certificate bound.
For later challenges the worker holds the channel payload, so the bound
applies even if an environment has supplied the certificate.

The step, move and name laws are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Challenge

open Nom Pool SepAlg
open scoped ProdAlg

variable {w : Worker} {o : Option (ℤ × ℕ)} {k k' : Phase} {i n cap : ℕ}
  {a : Task} {m : Msg} {x y : ℤ}

theorem within (hp : Progress w o k) (hk : 1 ≤ cap)
    (hb : (o.map (fun p => p.2 + 1)).getD 0 ≤ cap) : Within cap k := by
  intro prev j next e
  subst k
  have hj := hp.2.1
  cases o <;> simp only [Option.map_none, Option.map_some, Option.getD_none,
    Option.getD_some] at hj hb <;> omega

private theorem issuing (hp : Progress w o (.make x n a)) : Progress w o (issue w x n a) := by
  unfold issue
  split_ifs
  · exact hp
  · trivial

variable {X : Type} [Nominal ℤ X] {E : Env ℤ World Formula X} [MulAction (FinPerm ℤ) E.Q]
  {D D' B N : Finset ℤ} {σ σ' : Config X} {q q' : E.Q} {acc : Bool}
  {s : ℤ} {p z : PartR} {c : Code X}

private theorem before (hg : Guard E w.key D σ q none) (hp : a.announced none)
    (hseed : w.key ≠ seed) (hid : w.key ≠ w.id) (hm : w.key ∉ m.names)
    (hello : ∀ y, m = .hello y → ∃ n, Guard E w.key D σ q (some (y, n))) :
    ∃ o', Guard E w.key D σ q o' ∧ Progress w o' (respond w a m) := by
  cases a with
  | start b =>
    cases b
    · exact ⟨none, hg, rfl, fun _ => by simpa [Msg.names] using hid⟩
    · exact ⟨none, hg, issuing ⟨rfl, le_rfl, fun _ => hseed⟩⟩
  | awaitKey =>
    cases m with
    | key x =>
      have hx : w.key ≠ x := by simpa [Msg.names] using hm
      exact ⟨none, hg, issuing ⟨rfl, le_rfl, fun _ => hx⟩⟩
    | _ => exact ⟨none, hg, trivial⟩
  | awaitId prev =>
    cases m with
    | hello y =>
      obtain ⟨n, hn⟩ := hello y rfl
      exact ⟨some (y, n), hn, ⟨n, rfl⟩, fun e => by cases e⟩
    | _ => exact ⟨none, hg, trivial⟩
  | check =>
    obtain ⟨_, e⟩ := hp
    cases e

private theorem after (hg : Guard E w.key D σ q (some (y, n))) (hp : a.announced (some (y, n)))
    (hf : FitsAt sem σ (E.part q) z) (hm : Sub (payload m) z) :
    Progress w (some (y, n)) (respond w a m) := by
  cases a with
  | check prev next j =>
    obtain ⟨_, hnext⟩ := hp
    have hy : y = next := congrArg Prod.fst (Option.some.inj hnext)
    subst next
    cases m with
    | proof ℓ id key level =>
      by_cases he : id = y ∧ key = w.key ∧ level = j
      · rw [respond, ite_eq_left he]
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact issuing ⟨⟨n, rfl⟩, hg.2.payload hf hm, fun e => by cases e⟩
      · rw [respond, ite_eq_right he]
        trivial
    | _ => trivial
  | _ => cases hp

private theorem node_erase {j : (thrSigF ℤ Formula sig).Kind}
    {v : (thrSigF ℤ Formula sig).Arg j} {κ : (thrSigF ℤ Formula sig).Ret j → Code X}
    (hc : Supports (↑D : Set ℤ) (Tree.node ⟨j, v⟩ κ : Code X)) (hx : x ∉ supp v) :
    RootSupported (D.erase x) (Tree.node ⟨j, v⟩ κ) := by
  have hv : supp v ⊆ D := supp_subset (Tree.supports_node_arg hc)
  have hv' : supp v ⊆ D.erase x := Finset.subset_erase.mpr ⟨hv, hx⟩
  exact .nodeArg (supports_iff_supp.mpr hv')

private theorem root (hc : Supports (↑D : Set ℤ) (work (X := X) w k))
    (hp : Progress w none k) (hw : w.key ≠ wire) (hid : w.key ≠ w.id) :
    RootSupported (D.erase w.key) (work (X := X) w k) := by
  rw [work_eq] at hc ⊢
  cases k with
  | take | give =>
    have hx : w.key ∉ supp wire := by simpa [supp_name] using hw
    exact node_erase hc hx
  | look | blocked =>
    have hx : w.key ∉ supp () := by simp
    exact node_erase hc hx
  | make a n t =>
    have hx : w.key ∉ supp (Formula.sign w.id a n) := by simp [hid, hp.2.2 rfl]
    exact node_erase hc hx
  | collect a n t ℓ =>
    have hx : w.key ∉ supp ℓ := by simpa [supp_name] using (hp.2 rfl).2
    exact node_erase hc hx
  | write m t =>
    have hx : w.key ∉ supp m := by rw [Msg.supp_eq]; exact hp.2 rfl
    exact node_erase hc hx

theorem step (hg : Guard E x D σ q o) (hx : x ∈ D)
    (hf : FitsAt sem σ (E.part q) z) (hs : Step engine sem σ (E.part q) s B N σ')
    (hB : Disjoint B D) (ht : σ.pool.val s = some (c, p))
    (hc : o = none → RootSupported (D.erase x) c) : Guard E x (D ∪ N) σ' q o := by
  cases o with
  | none =>
    obtain ⟨hh, he, hq⟩ := hg
    have hsub : D.erase x ⊆ (D ∪ N).erase x := Finset.erase_subset_erase x Finset.subset_union_left
    exact ⟨hh.step hx (he.supp_part (by rfl) hq) hs hB ht (hc rfl),
      he.mono hsub, hq.mono hsub⟩
  | some pair =>
    obtain ⟨y, n⟩ := pair
    exact ⟨Finset.mem_union_left _ hg.1, hg.2.step hf hs (Finset.disjoint_right.mp hB hg.1)⟩

theorem move (hg : Guard E x D σ q o) (hx : x ∈ D) (hK : Known E D σ q)
    (hm : (sys engine sem E).move (D, σ, q) acc (D', σ', q')) : Guard E x D' σ' q' o := by
  cases o with
  | none => exact hg.1.move hx hg.2.1 hg.2.2 hm
  | some pair =>
    obtain ⟨y, n⟩ := pair
    cases hm with
    | mk hf he hm _ hd =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hg.1), hg.2.move hf hm ?_⟩
      exact fun e => Finset.disjoint_right.mp hd (Finset.mem_union_left _ hg.1)
        (hK.env.fresh _ _ _ _ acc _ he e)

omit [Nominal ℤ X] [MulAction (FinPerm ℤ) E.Q] in
/-- At a read, the register value identifies the payload in the worker's part. -/
private theorem read_sub (hf : FitsAt sem σ (E.part q) z)
    (ht : σ.pool.val s = some (work w (.look a), p)) (ho : Owned w i (.look a) p)
    (hm : p.1 = some ⟨m⟩) : Sub (payload m) z := by
  obtain ⟨m', hm', hp, _⟩ := ho.look_read
  have e : m' = m := congrArg Excl.val (Option.some.inj (hm'.symm.trans hm))
  subst m'
  obtain ⟨_, _, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact hp.trans (Sub.of_join_left hj)

private theorem read (hg : Guard E w.key D σ q o) (hp : Progress w o (.look a))
    (hseed : w.key ≠ seed) (hid : w.key ≠ w.id) (hf : FitsAt sem σ (E.part q) z)
    (ht : σ.pool.val s = some (work w (.look a), p)) (ho : Owned w i (.look a) p)
    (hm : p.1 = some ⟨m⟩) :
    ∃ o', (o ≠ none → o' = o) ∧ Guard E w.key D σ q o' ∧ Progress w o' (respond w a m) := by
  cases o with
  | none =>
    have hn : m.names ⊆ D.erase w.key := by
      have hp' := hg.1.part ht
      rw [supp_prod, hm, supp_register, Msg.supp_eq] at hp'
      exact Finset.subset_union_left.trans hp'
    have hm' : w.key ∉ m.names := fun e => Finset.ne_of_mem_erase (hn e) rfl
    have hello (y : ℤ) (e : m = .hello y) : ∃ n, Guard E w.key D σ q (some (y, n)) := by
      obtain ⟨n, hb⟩ := exists_bounded (y := y) (fun _ => hg.1.noCredential)
      exact ⟨n, Finset.mem_of_mem_erase (hn (by simp [e, Msg.names])), hb⟩
    obtain ⟨o', hg', hp'⟩ := before hg hp hseed hid hm' hello
    exact ⟨o', fun e => (e rfl).elim, hg', hp'⟩
  | some pair =>
    obtain ⟨y, n⟩ := pair
    exact ⟨_, fun _ => rfl, hg, after hg hp hf (read_sub hf ht ho hm)⟩

theorem worker (hg : Guard E w.key D σ q o) (hK : Known E D σ q)
    (hf : FitsAt sem σ (E.part q) z) (hD : params ⊆ D.erase w.key) (hid : w.id ∈ D.erase w.key)
    (hx : w.key ∈ D) (hp : Progress w o k) (he : WEdge w s k σ B N k' σ')
    (ht : σ.pool.val s = some (work w k, p)) (ho : Owned w i k p)
    (hs : Step engine sem σ (E.part q) s B N σ') (hB : Disjoint B D) :
    ∃ o', (o ≠ none → o' = o) ∧ Guard E w.key (D ∪ N) σ' q o' ∧ Progress w o' k' := by
  have hseed : w.key ≠ seed := (Finset.ne_of_mem_erase (hD (by simp [params]))).symm
  have hw : w.key ≠ wire := (Finset.ne_of_mem_erase (hD (by simp [params]))).symm
  have hi := (Finset.ne_of_mem_erase hid).symm
  have hc (e : o = none) : RootSupported (D.erase w.key) (work (X := X) w k) :=
    root (Cfg.supports_thr hK.pool ht).2.1 (e ▸ hp) hw hi
  have hg' := step hg hx hf hs hB ht hc
  cases he with
  | take | give => exact ⟨o, fun _ => rfl, hg', hp⟩
  | write => exact ⟨o, fun _ => rfl, hg', hp.1⟩
  | make =>
    refine ⟨o, fun _ => rfl, hg', hp.1, fun e => ⟨hp.2.2 e, ?_⟩⟩
    exact fun hh => Finset.disjoint_right.mp hB hx (Finset.mem_singleton.mpr hh)
  | collect =>
    refine ⟨o, fun _ => rfl, hg', hp.1, fun e => ?_⟩
    simp [Msg.names, hi, (hp.2 e).1, (hp.2 e).2]
  | look ht' hm =>
    have heq := (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).2
    obtain ⟨o', he', hg'', hp'⟩ := read hg hp hseed hi hf ht ho (heq.symm ▸ hm)
    refine ⟨o', he', step hg'' hx hf hs hB ht ?_, hp'⟩
    intro e
    by_cases h : o = none
    · exact hc h
    · exact (h ((he' h).symm.trans e)).elim

end SSA.LocalDivergence.Relay.Proofs.Challenge
