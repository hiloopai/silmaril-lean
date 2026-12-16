module

public import Silmaril.SSA.RetainedNames.RoundTrip.Defs
import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms
import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/-! # A restored heap with a changed set of known names -/

public section

namespace Silmaril.SSA.RetainedNames.Proofs

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

omit [Infinite 𝔸] in
theorem known_room (h : W) (K : Finset 𝔸) (g : W × Kn 𝔸) :
    room (h, Kn.some K) g ↔ room h g.1 ∧ g.2 = Kn.none := by
  constructor
  · rintro ⟨w, hj⟩
    obtain ⟨hj, he, _⟩ := known_join_some.1 hj
    exact ⟨⟨w.1, hj⟩, he⟩
  · rintro ⟨⟨w, hj⟩, he⟩
    exact ⟨(w, Kn.some K), known_join_some.2 ⟨hj, he, rfl⟩⟩

variable {M : Machine 𝔸 S W} (L : Context 𝔸 El W) (i : ι)
  {P : Set W} {D K : Finset 𝔸}

theorem roundTrip_acts : Acts (Allowed M L) (roundTrip S L i) := by
  exact Acts.node_intro rfl fun _ => Acts.op rfl

theorem roundTrip_support :
    Supports (↑(supp (𝔸 := 𝔸) (L.family i)) : Set 𝔸) (roundTrip S L i) := by
  refine Tree.supports_node_const ?_ (Tree.supports_op ?_)
  all_goals exact fun π hp => ActSig.Act.ext rfl (heq_of_eq (supp_supports (L.family i) π hp))

theorem restored_support (hP : Supports (↑D : Set 𝔸) P) :
    Supports (↑D : Set 𝔸) (restored L i P) := by
  refine supports_set fun π hp q hq => ⟨Supports.smul_mem hP hp hq.1, ?_⟩
  change π • q.1 = L.reply i
  rw [hq.2]
  exact smul_eq_of_fixes_supp (by simp [L.nameless])

theorem roundTrip_triple (he : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hd : (L.family i).Determinate) (hP : Supports (↑D : Set 𝔸) P) :
    (M.withKnown El).Triple (roundTrip S L i) (kn P) (knPost (restored L i P)) := by
  let acq : (knownSig 𝔸 S El W).Act := ⟨.inr (.take i), L.family i⟩
  let rel : (knownSig 𝔸 S El W).Act := ⟨.inr (.give i), L.family i⟩
  have e : roundTrip S L i =
      Tree.bind (Tree.op (R := (knownSig 𝔸 S El W).R) acq) (fun _ => Tree.op rel) := by
    simp only [Tree.op, Tree.bind_node, Tree.ret_bind]
    rfl
  rw [e]
  refine Triple.bind (withKnown_equivariant he) (Tree.supports_op (supp_supports acq))
    (supports_knPost (supports_inhalePost (L.family i) hP))
    (supports_knPost (restored_support L i hP)) (triple_takeK hW (L.family i) hP) ?_
  intro b z hz
  obtain ⟨⟨r, p, hr, hp, hj⟩, hk⟩ := hz
  have eq := L.single i b r hr
  subst b
  exact (triple_giveK (M := M) hW hd (L.reply i) hP).1 z ⟨⟨r, p, hr, hp, hj⟩, hk⟩

theorem roundTrip_exits {r : W} (hr : r ∈ L.guard i) (K : Finset 𝔸) :
    (M.withKnown El).Exits (roundTrip S L i) (emp, Kn.some K)
      (supp r \ (K ∪ supp (L.family i))) (L.reply i) (emp, Kn.some (K ∪ supp r)) := by
  have hs := roundTrip_support (S := S) L i
  have hp : Disjoint (supp (L.family i) \ (K ∪ supp (L.family i))) (supp r) := by
    rw [Finset.sdiff_eq_empty_iff_subset.2 Finset.subset_union_right]
    exact Finset.disjoint_empty_left _
  have st := take_step (K := K) M L i _ hs (by simp only [NomSepAlg.supp_emp, Finset.empty_subset])
    hp hr (join_comm (join_emp r))
  have hs' := Tree.supports_node_sub hs (L.reply i)
  have st' := give_step (K := K ∪ supp r) M L i _ hs' hr (join_comm (join_emp r))
  rw [Finset.union_assoc, Finset.union_self] at st'
  have ex := Exits.step st (Exits.step st' (Exits.ret _ _))
  simp only [Finset.union_empty] at ex
  exact ex

theorem roundTrip_ne_ret {r : W} (hr : r ∈ L.guard i) (hnew : ¬ supp r ⊆ K) :
    (M.withKnown El).out (roundTrip S L i) (emp, Kn.some K) ≠
      (M.withKnown El).out (Tree.ret (L.reply i)) (emp, Kn.some K) := by
  intro eq
  let B := supp r \ (K ∪ supp (L.family i))
  let z := (L.reply i, ((emp : W), Kn.some (K ∪ supp r)))
  have he := (out_eq_iff.1 eq.symm).2 (not_faults_ret _)
  obtain ⟨_, _, _, hret, e⟩ := (he.1 (Res.mk B z)).2
    ⟨_, _, _, roundTrip_exits L i hr K, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := (exits_ret_iff _).1 hret
  have hb : B ⊆ supp z := by
    rw [show supp z = supp (L.reply i) ∪ (supp (emp : W) ∪ (K ∪ supp r)) by
      unfold z; rw [supp_prod, supp_knownState]]
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans Finset.subset_union_right))
  have hz := (res_eq_empty e hb).1
  have hk : K ∪ supp r = K := Kn.some.inj (congrArg (fun p => p.2.2) hz)
  exact hnew (Finset.union_eq_left.1 hk)

theorem inter_roundTrip_exits [DecidableEq ι] (σ : (shared M L).Sched) (hi : M.NoInvent)
    (w : W) {F : Finset ι} (free : i ∈ F) :
    (shared M L).Exits (σ.inter (roundTrip S L i) (roundTrip S L i)) (w, Free.some F)
      ∅ (L.reply i, L.reply i) (w, Free.some F) := by
  let c := roundTrip S L i
  let z := (w, Free.some F)
  let d : Tree (knownSig 𝔸 S El W).R (El i) :=
    Tree.op (R := (knownSig 𝔸 S El W).R) ⟨.inr (.give i), L.family i⟩
  have hs := roundTrip_support (S := S) L i
  have h₁ : (shared M L).Step c z ∅ d (w, Free.some (F.erase i)) :=
    step_node_empty hs (b := L.reply i) rfl ⟨_, F, rfl, free, rfl, rfl⟩
  have hs' := Tree.supports_node_sub hs (L.reply i)
  have h₂ : (shared M L).Step d (w, Free.some (F.erase i)) ∅ (Tree.ret (L.reply i)) z :=
    step_node_empty hs' (b := L.reply i) rfl
      ⟨_, F.erase i, rfl, rfl, by rw [Finset.insert_erase free]⟩
  have ex (T : Finset 𝔸) : (shared M L).ExitsD T c z ∅ (L.reply i) z := by
    have run := ExitsD.step h₁ (Finset.disjoint_empty_left T)
      (ExitsD.step h₂ (Finset.disjoint_empty_left _) (.ret _ _ _))
    simpa only [Finset.union_empty] using run
  let T := supp (𝔸 := 𝔸) (L.family i) ∪ supp z
  have ht : Supports (↑T : Set 𝔸) c := supports_mono Finset.subset_union_left hs
  have run := PExits.of_seq (ex T) (ex (T ∪ ∅))
  rw [Finset.union_empty] at run
  exact (σ.exitsD_of_pExits (shared_noInvent hi) run ⟨ht, ht, Finset.subset_union_right⟩).exits

end Silmaril.SSA.RetainedNames.Proofs
