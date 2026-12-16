module

public import Silmaril.SSA.RAMovingFrame.Defs

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {c d : Tree (raSig A V).R X} {h : WStore A V} {s : Finset A}

/-- Erase frame changes from a nonfaulting thread's exit, including the exact private names. -/
theorem project_exit {E : Env A (WStore A V)} {q q' : E.Q} {D B N : Finset A} {x : X}
    {k : WStore A V} (e : (raW A V).AExits E D c h q B N x k q')
    (safe : ¬ (raW A V).Faults c h) : (raW A V).Exits c h B x k := by
  induction e with
  | ret => exact .ret ..
  | move _ _ _ _ _ ih => exact ih safe
  | step j st j' _ _ ih =>
    obtain ⟨l, jl, _, sl⟩ := raW_persInv.frame ⟨acts_true _, safe⟩ j st
    rw [join_cancel jl j'] at sl
    exact .step (raW_persInv.step_alone ⟨acts_true _, safe⟩ j st j') (ih sl)

omit [Infinite A] in
private theorem extendNames {D B N B' : Finset A} :
    D ∪ B ∪ N ⊆ D ∪ N ∪ (B ∪ B') := by
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

/-- Continuations need only refine on the ordinary unframed exits of the implementation. -/
theorem nominal_bind {f g : X → Tree (raSig A V).R Y}
    (hc : Supports (↑s : Set A) c) (hd : Supports (↑s : Set A) d) (hh : supp h ⊆ s)
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g)
    (safe : ¬ (raW A V).Faults c h) (ref : (raW A V).RefNom s c d h)
    (next : ∀ B x k, (raW A V).Exits c h B x k →
      (raW A V).RefNom (s ∪ supp x ∪ supp k) (f x) (g x) k) :
    (raW A V).RefNom s (Tree.bind c f) (Tree.bind d g) h := by
  apply RelHalf.refNom raW_noInvent WStore.w1
    (by simpa using Tree.supports_bind hc hf) (by simpa using Tree.supports_bind hd hg) hh
  apply RelHalf.bind raW_equivariant raW_noInvent WStore.w1 hc hd hh hf hg
    (ref.relHalf raW_equivariant hd hh)
  rintro E _ D q ss env qs _ B N x k q' B' _ e _ rfl
  have start : AKnown E D c h q := ⟨env, hc.mono (Finset.coe_subset.mpr ss), hh.trans ss, qs⟩
  have fin := (e.known raW_noInvent WStore.w1 start).mono (extendNames (B' := B'))
  have ss' := ss.trans (Finset.subset_union_left.trans Finset.subset_union_left :
    D ⊆ D ∪ N ∪ (B ∪ B'))
  have sx := Finset.union_subset ss' fin.supp_ret
  have r := (next B x k (project_exit e safe)).mono (Finset.union_subset sx fin.part)
  exact r.relHalf raW_equivariant ((hg.apply x).mono (Finset.coe_subset.mpr sx)) fin.part

/-- One-way refinement of possibly infinite loops. Only unframed back edges must restore I. -/
theorem nominal_dagger {b b' : X → Tree (raSig A V).R (Y ⊕ X)}
    (hb : FunSupports (↑s : Set A) b) (hb' : FunSupports (↑s : Set A) b')
    (I : X → WStore A V → Prop)
    (safe : ∀ x k, I x k → ¬ (raW A V).Faults (b x) k)
    (back : ∀ x k B z l, I x k → (raW A V).Exits (b x) k B (.inr z) l → I z l)
    (body : ∀ x k, I x k → (raW A V).RefNom (s ∪ supp x ∪ supp k) (b x) (b' x) k)
    {x : X} (hi : I x h) :
    (raW A V).RefNom (s ∪ supp x ∪ supp h) (Tree.dagger b x) (Tree.dagger b' x) h := by
  let J := fun G u v k => u = v ∧ I u k ∧ s ∪ supp u ∪ supp k ⊆ G
  have inv : ∀ G u v k, J G u v k → s ∪ supp u ∪ supp v ∪ supp k ⊆ G := by
    rintro G u _ k ⟨rfl, _, sub⟩
    simpa [Finset.union_assoc] using sub
  have round : ∀ G u v k, J G u v k →
      (raW A V).RelHalf (sumRel (fun _ y y' _ => y = y') J) G (b u) (b' v) k := by
    rintro G u _ k ⟨rfl, iu, sub⟩
    have sk := Finset.subset_union_right.trans sub
    have su := Finset.subset_union_left.trans sub
    have hr := ((body u k iu).mono sub).relHalf raW_equivariant
      ((hb'.apply u).mono (Finset.coe_subset.mpr su)) sk
    apply hr.mono_exits
    rintro E _ D q ss env qs _ B N z l q' B' _ e _ rfl
    cases z with
    | inl => rfl
    | inr z =>
      have start : AKnown E D (b u) k q := ⟨env,
        (hb.apply u).mono (Finset.coe_subset.mpr (su.trans ss)), sk.trans ss, qs⟩
      have fin := (e.known raW_noInvent WStore.w1 start).mono (extendNames (B' := B'))
      refine ⟨rfl, back u k B z l iu (project_exit e (safe u k iu)),
        Finset.union_subset (Finset.union_subset ?_ (supp_subset_of_supports_ret_inr fin.tree))
          fin.part⟩
      exact (Finset.subset_union_left.trans (su.trans ss)).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
  have hx : J (s ∪ supp x ∪ supp h) x x h := ⟨rfl, hi, subset_rfl⟩
  have r := RelHalf.dagger raW_equivariant raW_noInvent WStore.w1 hb hb' inv round hx
  exact r.refNom raW_noInvent WStore.w1
    ((hb.dagger.apply x).mono (Finset.coe_subset.mpr Finset.subset_union_left))
    ((hb'.dagger.apply x).mono (Finset.coe_subset.mpr Finset.subset_union_left))
    Finset.subset_union_right

/-- The ordinary RA machine has no blocking actions, so refinement preserves total triples. -/
theorem refines_total {P : Set (WStore A V)} {Q : Set (X × WStore A V)}
    (ref : (raW A V).Refines c d P) (tr : (raW A V).TripleTotal d P Q) :
    (raW A V).TripleTotal c P Q := by
  refine ⟨ref.triple tr.1, fun h hp g w j => ⟨?_, ?_⟩⟩
  · exact ref.not_diverges hp j (tr.1 h hp g w j).1 (tr.2 h hp g w j).1
  · rintro ⟨_, _, a, _, _, _, blocked⟩
    exact raW_not_blocked a _ blocked

end Silmaril.Proofs.SSA.RAMovingFrame
