module

import Silmaril.SSA.LazyStopOrigin.Standard.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.SSA.Krishnaswami.Model.Heap.Algebra.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms

/-! Independent example for Neel Krishnaswami's standard SC system and lazy
observer. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Pool.StopOrigin.Example

open SSA.V2a3fbcd1.SC.Pool (LzSt)
open SSA.SC.Pool (stripTok)
open Nom SepAlg
open scoped ProdAlg Pointwise
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ
abbrev L := MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) (Val ℕ)
abbrev Outside := Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ)

abbrev formula : Std.Fml ℕ := ⟨.hdl 2 .emp 0, 1⟩
abbrev payload : R := hdl (Heap ℕ) 2 ⟨.emp, 0⟩
abbrev token : R := runTok (Heap ℕ) 1 formula
abbrev label : L := .node (.stop 1 payload)
abbrev root : Outside := Cfg.one Tbl.nil 0 (Tree.ret (.num 0)) emp none
abbrev names := {0, 1, 2} ∪ supp (𝔸 := ℕ) token ∪ supp (𝔸 := ℕ) payload

abbrev E : Env ℕ (Heap ℕ) (Std.Fml ℕ) (Val ℕ) where
  Q := R
  part r := r
  move x B N l acc y := x = token ∧ B = ∅ ∧ N = ∅ ∧ l = label ∧ acc = true ∧ y = emp

abbrev rs := fun (_ : Val ℕ) (_ : R) (_ : Tree (thrSigF ℕ (Std.Fml ℕ) S).R (Val ℕ)) => True
abbrev lazyE := SSA.V2a3fbcd1.SC.Pool.Env.lazy M sem E names (fun _ => ∅) rs (fun _ => False)
abbrev checked := guarded M sem E names (fun _ => ∅) rs (fun _ => False)
abbrev State := LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) R
abbrev src (P : Finset ℕ) : State := { LzSt.start S (Val ℕ) token token names with priv := P }
abbrev dst (P : Finset ℕ) : State := { src P with prod := emp, env := emp, seen := names ∪ ∅ ∪ label.names }

private theorem supported : Supports (↑names : Set ℕ) token :=
  supports_iff_supp.mpr (Finset.subset_union_right.trans Finset.subset_union_left)

private theorem label_support : Supports (↑names : Set ℕ) label := by
  have h : Supports (↑names : Set ℕ) payload := supports_iff_supp.mpr Finset.subset_union_right
  intro π hπ
  change MvLbl.node (.stop (π 1) (π • payload)) = label
  rw [h π hπ, hπ 1 (by simp [names])]

private theorem named : E.Named names where
  part _ _ _ := rfl
  move := by
    rintro π h _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨supported π h, Finset.map_empty _, Finset.map_empty _, label_support π h, rfl,
      NomSepAlg.smul_emp π⟩
  known := by rintro _ _ _ _ _ _ ⟨_, rfl, _⟩; exact Finset.empty_subset _
  made := by
    rintro s _ _ _ _ _ _ hs _ ⟨_, _, _, rfl, _, rfl⟩
    exact ⟨fun π _ => NomSepAlg.smul_emp π, label_support.mono
      (Finset.coe_subset.mpr (hs.trans (Finset.subset_union_left.trans Finset.subset_union_left)))⟩
  fresh := by rintro _ _ _ _ _ _ ⟨_, _, _, rfl, _⟩; exact Finset.empty_subset _

private theorem init (P : Finset ℕ) (hP : P ⊆ names) :
    Start lazyE names Tbl.nil 0 emp none (.inl (src P)) := by
  have pers := Ref.ModelD16.mt_persAct (I := Std.modelD16 ℕ) Std.localActD16 Heap.w1
  have hn : lazyE.Named names :=
    SSA.V2a3fbcd1.SC.Pool.Env.Named.lazy Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
      (Std.thrD16 ℕ).sem_smul (fun _ _ _ _ _ _ => trivial) named
      (fun _ _ _ h => h) (fun _ _ _ => (Finset.map_empty _).symm)
  have hs : Supports (↑names : Set ℕ) (src P) :=
    LzSt.supports_iff.mpr
      ⟨Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
        fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩, supported, supported,
        Finset.empty_subset _, hP, by simp [LzSt.start], subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩
  exact ⟨hn, by simp [names], Tbl.supports_nil, by simp [NomSepAlg.supp_emp], fun _ e => (nomatch e),
    fun π hp => congrArg Sum.inl (hs π hp)⟩

private theorem orphan : NontrivialOrphan sem Tbl.nil token 1 formula := by
  refine ⟨rfl, FMap.val_single_self _ _, payload, Set.mem_singleton _, ?_⟩
  intro e
  have d := congrArg (fun v : R => v.2.1.dom) e
  exact Finset.singleton_ne_empty 2 d

private theorem fit (v : R) (hv : Tbl.Agree Tbl.nil v) : FitsAt sem root v v := by
  have slots : root.slots = {.thr 0, .rest, .env} := by
    simp [root, Cfg.one, Cfg.slots, Tbl.nil, tokOne]
    decide
  refine ⟨?_, hv, ?_, Finset.disjoint_empty_right _⟩
  · rw [slots]
    have h := BigJoin.singleton (root.part v) .env
    have h' : BigJoin (root.part v) {.rest, .env} v :=
      BigJoin.insert (by simp) h (join_comm (join_emp v))
    refine BigJoin.insert (by simp) h' ?_
    simpa [Cfg.part, root, Cfg.one] using join_comm (join_emp v)
  · exact ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

private theorem entered : FitsAt sem root token token :=
  fit _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
private theorem finished : FitsAt sem root emp emp :=
  fit _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

private theorem visible (P : Finset ℕ) (ne : 1 ∉ P) :
    lazyE.part (.inl (src P)) = token ∧ lazyE.part (.inl (dst P)) = emp := by
  have keep : ∀ {α : Type} (m : FMap ℕ α), m.dom ⊆ {1} → m.without P = m := by
    intro α m h
    apply FMap.ext_val
    funext i
    by_cases hi : i ∈ P
    · have ni : i ∉ m.dom := fun e => ne (Finset.mem_singleton.mp (h e) ▸ hi)
      simp [FMap.without, hi, FMap.not_mem_dom_iff.mp ni]
    · simp [FMap.without, hi]
  have e : ∀ v : R, v.2.1.dom ⊆ {1} → v.2.2.1.dom ⊆ {1} → v.2.2.2.dom ⊆ {1} →
      SSA.SC.Pool.markHeld (∅ \ P) (stripTok P v) = v := by
    intro v h k r
    rw [Finset.empty_sdiff, SSA.SC.Pool.markHeld_empty, stripTok, keep _ h, keep _ k, keep _ r]
  exact ⟨e _ (Finset.empty_subset _) (Finset.empty_subset _) subset_rfl,
    e _ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)⟩

private theorem act : EAct sem Tbl.nil token (.stop 1 payload) Tbl.nil emp :=
  EAct.gone 1 formula payload (join_comm (join_emp _)) rfl (Set.mem_singleton _)

private theorem per (P : Finset ℕ) :
    lazyE.move (.inl (src P)) ∅ ∅ label true (.inl (dst P)) := by
  refine ⟨.inr (.inr ⟨label, .node _, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩),
    Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩
  refine .env ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ⟨Tbl.nil, Tbl.nil, act⟩ ?_
  · rintro _ e
    cases e
    exact Finset.disjoint_empty_left _
  · have slots : (src P).pool.slots = {.rest, .env} := by simp [LzSt.start, Cfg.slots, Tbl.nil]
    erw [slots]
    exact BigJoin.insert (by simp) (BigJoin.singleton ((src P).pool.part emp) .env) (join_emp _)

abbrev first (P : Finset ℕ) : Finset ℕ × Outside × lazyE.Q := (names, root, .inl (src P))
abbrev last (P : Finset ℕ) : Finset ℕ × Outside × lazyE.Q := (names, root, .inl (dst P))

private theorem mark (P : Finset ℕ) (ne : 1 ∉ P) : (sys M sem lazyE).move (first P) true (last P) := by
  obtain ⟨before, after⟩ := visible P ne
  have h : (sys M sem lazyE).move (first P) true (names ∪ ∅ ∪ supp token.1, root, .inl (dst P)) := by
    refine EMove.mk (z := token) ?_ (per P) ?_ ?_ (Finset.disjoint_empty_left _)
    · rw [before]; exact entered
    · rw [before, after]
      exact .node act (Finset.disjoint_empty_left _)
    · rw [after]; exact ⟨_, finished⟩
  have e : supp (𝔸 := ℕ) token.1 = ∅ := NomSepAlg.supp_emp
  rwa [e, Finset.union_empty, Finset.union_empty] at h

/-- A named, fitting lazy start with a nontrivial orphan. An actual marked
stop has a nonempty label, and survives the check at the same endpoint. -/
theorem orphanStart :
    Start lazyE names Tbl.nil 0 emp none (.inl (src ∅)) ∧
    FitsAt sem root (lazyE.part (.inl (src ∅))) token ∧
    NontrivialOrphan sem Tbl.nil token 1 formula ∧
    (sys M sem lazyE).move (first ∅) true (last ∅) ∧
    (sys M sem checked).move (first ∅) true (last ∅) := by
  have hs := init ∅ (Finset.empty_subset _)
  have hf : FitsAt sem root (lazyE.part (.inl (src ∅))) token := by
    rw [(visible ∅ (by simp)).1]
    exact entered
  have hm := mark ∅ (by simp)
  have agr := at_start (Std.tokNamed ℕ) hs ⟨_, hf⟩ rfl
  exact ⟨hs, hf, orphan, hm, (agr.move _ (.refl _) true _).mp hm⟩

abbrev published := (root.dropThr 0).putOut 0 (.num 0) emp
abbrev middle : Finset ℕ × Outside × lazyE.Q := (names, published, .inl (src ∅))

/-- The same marked stop after the root has taken a real pool step.
The reachable state has a result in its outbox. -/
theorem afterPublication :
    (sys M sem lazyE).step (first ∅) middle ∧
    ∃ D, (sys M sem lazyE).move middle true (D, published, .inl (dst ∅)) ∧
      (sys M sem checked).move middle true (D, published, .inl (dst ∅)) := by
  obtain ⟨hs, hf, _⟩ := orphanStart
  obtain ⟨before, after⟩ := visible ∅ (by simp)
  have step (g : R) : Step M sem root g 0 ∅ ∅ published := .ret (FMap.val_single_self _ _)
  have st : (sys M sem lazyE).step (first ∅) middle := by
    have e : supp (𝔸 := ℕ) token.1 = ∅ := NomSepAlg.supp_emp
    have h := EStep.mk (D := names) hf (step _) (Finset.disjoint_empty_left _)
    rwa [e, Finset.union_empty, Finset.union_empty] at h
  obtain ⟨z, fit⟩ := (step _).fits ⟨_, hf⟩
  let D := names ∪ ∅ ∪ supp z.1
  have mv : (sys M sem lazyE).move middle true (D, published, .inl (dst ∅)) := by
    refine EMove.mk fit (per ∅) ?_ ?_ (Finset.disjoint_empty_left _)
    · rw [before, after]
      exact .node act (Finset.disjoint_empty_left _)
    · rw [after]; exact (step emp).fits ⟨_, finished⟩
  have agr := at_start (Std.tokNamed ℕ) hs ⟨_, hf⟩ rfl
  exact ⟨st, D, mv, (agr.move _ (.step st) true _).mp mv⟩

private theorem forced {σ σ' : Outside} {g g' : R} {q q' : E.Q} {B N : Finset ℕ} {l : L}
    (m : BsEnv sem E (σ, g, q) B N l true (σ', g', q')) : l = label := by
  cases m with
  | env per _ _ _ => exact per.2.2.2.1
  | take per _ _ _ _ => cases per.2.2.2.1

private theorem blocked {B N : Finset ℕ} {l : L} {x : State}
    (per : checked.move (.inl (src {2})) B N l true (.inl x)) : False := by
  obtain ⟨⟨(ht | hp | ⟨l', rel, mv, _⟩), _⟩, guard⟩ := per
  · exact ht.2.1 rfl
  · cases hp.2.2.2.1
  · have e := forced mv
    subst l'
    cases rel
    have e := guard 1 payload rfl
    have k := congrArg (fun v : R => 2 ∈ v.2.1.dom) e
    change (2 ∈ ({2} : Finset ℕ) \ {2}) = (2 ∈ ({2} : Finset ℕ)) at k
    simp at k

/-- Putting 2 into the initial private set still permits a fitting named
Start. This supplied observer state is not an LzSt.start. Its original
marked transition cannot be matched at the same endpoint with the check. -/
theorem suppliedPrivate :
    Start lazyE names Tbl.nil 0 emp none (.inl (src {2})) ∧
    FitsAt sem root (lazyE.part (.inl (src {2}))) token ∧
    (sys M sem lazyE).move (first {2}) true (last {2}) ∧
    ¬ (sys M sem checked).move (first {2}) true (last {2}) := by
  refine ⟨init {2} (by simp [names]), ?_, mark {2} (by decide), ?_⟩
  · rw [(visible {2} (by decide)).1]
    exact entered
  · intro hm
    generalize he : last {2} = b at hm
    cases hm with
    | mk _ hp _ _ _ =>
      have e := congrArg (fun s : Finset ℕ × Outside × lazyE.Q => s.2.2) he
      dsimp only [last] at e
      erw [← e] at hp
      exact blocked hp

end
end SSA.Pool.StopOrigin.Example
