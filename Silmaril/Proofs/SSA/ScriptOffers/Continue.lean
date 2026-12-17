module

public import Silmaril.SSA.ScriptOffers.Suffix.Thms
public import Silmaril.SSA.ScriptOffers.Landing.Thms
public import Silmaril.SSA.ScriptOffers.Contact.Thms

/-! A compatible source suffix in every landing of a target reply. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

open _root_.SSA.Std (localActD16 equivariantD16)
variable {v : Site E X} {n i : ℕ} {x : X} {p : Owned A} {o : Option (thr A).Fml}
  (r : Batch v c n) {vis : PoolScripts.Visible (r.script τ) v.names}
  (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)

private theorem reserve {D : Finset A} {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y}
    {q : E.Q} (k : Known E D σ q) (run : Infs (model A).Mt (thr A).sem E D σ q) (extra : Finset A) :
    Infs (model A).Mt (thr A).sem E (D ∪ extra) σ q := by
  have rel : MoreRel E D extra (D, σ, q) (D ∪ extra, σ, q) := by
    refine ⟨subset_rfl, k, 1, fun _ _ => rfl, ?_⟩
    rw [one_smul, one_smul, FinPerm.map_eq_of_fixes (π := 1) (fun _ _ => rfl)]
  exact (more_sim Heap.w1 (Ref.Model.mt_equivariant (I := model A) equivariantD16)
    (thr A).sem_smul k.env extra).inf rel run


include sq e in
/-- Every answer to the full projected offer yields a cut. In its
actual landing, replacing just the head by the source continuation
still admits infinitely many outside marks. No child quiescence or
assumption about the target's returned table is needed. -/
theorem Batch.cut (pub : r.exposed τ) (a : Reply (r.query vis) d τ)
    (eq : (r.word.line i).label = .cont v.root (.inr x) p o) :
    ∃ k : Cut a, k.pos = i ∧ k.side = r.side ∧
      k.image = τ (a.perms (i+1) • x) ∧ k.part = a.perms (i+1) • p ∧ k.token = a.perms (i+1) • o ∧
      k.continues J (fun u => u.input = a.perms (i+1) • x ∧
        u.names = (a.cores (i+1)).1 ∪ supp u.input ∧
        (sys (model A).Mt (thr A).sem E).Inf (shadow c u)) := by
  let π := a.perms (i+1)
  let D := (a.cores (i+1)).1
  let u := Tree.dagger c (π • x)
  let peer := π • r.side (i+1)
  have on := r.run.live i
  have fix : ∀ b ∈ v.names, π b = b := a.play.allowed i on
  have base : ∀ b ∈ sc, π b = b := fun b hb => fix b (e.base hb)
  have id := fix v.root (Cfg.supports_thr e.known.pool e.head).1
  have only (j : ℕ) (h : j ≠ i) : ¬ r.feedback j :=
    fun k => h (r.unique sq e k ⟨_, _, _, _, eq⟩)
  have res : (((r.query vis).word.line i).rename π).label =
      .cont v.root (.inr (τ (π • x))) (π • p) (π • o) := by
    change π • mapLabel (Sum.map _ τ) (r.word.line i).label = _
    rw [eq, mapLabel, Sum.map_inr, MvLbl.smul_cont, id, ← sq.map π base x]
    rfl
  let k : Cut a := ⟨i, r.side, r.reading vis (fun j lt => only j (Nat.ne_of_lt lt)),
    on, τ (π • x), π • p, π • o, res⟩
  have sync : k.peers = π • r.side i := synchronized r a e sq.left sq.right pub i
  obtain ⟨_, install, state, product⟩ := r.return_side eq
  have env : peer.2.2 = k.peers.2.2 := by
    rw [sync]
    exact congrArg (π • ·) state
  have switched : peer.1 = (k.peers.1.setThr v.root u k.part).putTok v.root k.token := by
    rw [sync]
    change π • (r.side (i+1)).1 = ((π • (r.side i).1).setThr v.root u (π • p)).putTok v.root (π • o)
    rw [install, Cfg.smul_putTok, Cfg.smul_setThr, id, sq.left.dagger π base x]
  have join : BigJoin (peer.1.part (E.part peer.2.2)) peer.1.slots peer.2.1 := by
    change BigJoin ((π • (r.side (i+1)).1).part (E.part (π • (r.side (i+1)).2.2)))
      (π • (r.side (i+1)).1).slots (π • (r.side (i+1)).2.1)
    rw [e.known.env.part π fix, Cfg.slots_smul]
    exact Cfg.prod_smul π product
  obtain ⟨old, seen, ids⟩ := reply_names r a sq e (i+1)
  have supported : Supports (↑D : Set A) peer :=
    (supports_map_smul π (r.supported e sq.left sq.right pub (i+1))).mono (Finset.coe_subset.mpr seen)
  have peers := Cfg.ids_of_supportsD16 (σ := peer.1) (fun ρ h => congrArg Prod.fst (supported ρ h))
  have tree : Supports (↑D : Set A) u := by
    change Supports _ (Tree.dagger c (π • x))
    rw [← sq.left.dagger π base x]
    exact (supports_map_smul π (pub _ _ _ _ _ eq)).mono (Finset.coe_subset.mpr seen)
  have marks := suffix r a e sq.left sq.right pub (i := i+1) (fun j le => only j (Nat.ne_of_gt le))
  have member : (π • x, π • p) ∈ J := by
    rw [← sq.leftSupp π base]
    exact Set.smul_mem_smul_set (r.contact sq e eq).2
  refine ⟨k, rfl, rfl, rfl, rfl, rfl, fun σ h => ?_⟩
  obtain ⟨known, fit⟩ := landing_known k e sq.right h
  have br := reattach k h fit ids peer u env switched join peers
  have inf := (resume_merge Heap.w1 (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)).inf br
    (Sys3.inf_apart_false_iff.mp (inf_resume_iff.mp marks))
  obtain ⟨tid, _, part⟩ := Cfg.supports_thr known.pool (Reply.landing_head h)
  have fresh : Known E D (σ.setThr v.root u k.part) k.peers.2.2 :=
    ⟨known.env, Cfg.supports_setThr known.pool tid tree (supports_iff_supp.mpr part), known.state⟩
  exact ⟨D ∪ supp (π • x), π • x, Finset.union_subset_union_left (Finset.union_subset old subset_rfl),
    rfl, member, rfl, rfl, reserve fresh inf _⟩

end SSA.Designated.SC.Std.ScriptOffers.Proofs
