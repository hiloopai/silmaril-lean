module

public import Silmaril.SSA.EffectResults.Defs

/-!
# Constructing a schedule for Neel Krishnaswami's existential nonblocking predicate

One thread at a time runs its ordinary segment. Steps inside it need only
retain a possible completion in the current frame. The other threads keep
the full predicate for every frame. The erasure and resource bookkeeping
adapt Krishnaswami's `SafeD.safeT`, `GoodAt.step_base` and Silmaril's
`ClosedPoolSafety` proof of K5.
-/

public section

universe u

namespace SSA.EffectResults.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml X : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)}

noncomputable section

private abbrev May (M : Machine 𝔸 S W) (c : Tree S.R X) (w : W) :=
  M.Diverges c w ∨ ∃ o, M.ExitsTo c w o

/-- A segment in progress retains the original effect obligations at every end. -/
private abbrev Segment (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    SafeRelD 𝔸 S W Fml X :=
  M.PiSafeF sem (fun _ _ _ c h => ¬ M.Faults c h) (thrGen .nb) (M.PiSafe sem M.psiNb (thrGen .nb))

section Annotated

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

private theorem threadNode {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hn : Segment M sem Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    thrGen .nb (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p ∧
    M.SafeDF sem (M.PiSafe sem M.psiNb (thrGen .nb)) Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p := by
  have hh := hn.node
  rw [Tree.cut_thr] at hh
  have ht := hh _ _ _ (SegEnd.ret _ _ _)
  rw [Tree.fs_val hn.sup] at ht
  exact ⟨ht.1 _ _ rfl, ht.2⟩

private theorem baseNode (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X}
    (hn : Segment M sem Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ) p)
    {g w : W} (hj : Join p.1 g w) :
    M.step ⟨k, v⟩ w ≠ none ∧
    ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
      ∃ h', Join h' g w' ∧ Segment M sem Q Sp
        (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) := by
  have hs := hn.seg
  rw [Tree.cut_node] at hs
  have ok : M.step ⟨k, v⟩ p.1 ≠ none := fun h => hs ⟨_, _, _, _, .refl _ _, rfl, h⟩
  refine ⟨(hP _).safe ok hj, ?_⟩
  intro B b w' ha hd
  have hcut := Tree.supports_cut hn.sup
  rw [Tree.cut_node] at hcut
  have hstep : M.Step (Tree.node (⟨k, v⟩ : S.Act) fun b => Tree.cut (κ b)) w B
      (Tree.cut (κ b)) w' := by
    obtain ⟨O, hO, hm, hb, hw⟩ := ha
    exact ⟨_, _, O, b, rfl, hO, hm, hb, ⟨D, hcut, hd⟩, hw, rfl⟩
  have hp := persInv_acts (X := Tree.End 𝔸 Fml S X) hW
    (𝒜 := fun _ : S.Act => True) fun a _ => hP a
  obtain ⟨h', hj', _, hs'⟩ := hp.frame ⟨acts_true _, hs⟩ hj hstep
  have hb : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) b := by
    refine supports_mono ?_ (supp_supports b)
    rw [supp_prod]
    exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
  refine ⟨h', hj', ⟨Tree.supports_sub_of_supports hn.sup
    (Finset.subset_union_left.trans Finset.subset_union_left) hb, hs', ?_, ?_⟩⟩
  · intro D' x h'' hx
    apply hn.exit D' x h''
    rw [Tree.cut_node]
    exact .step hj ha hd hj' hx
  · intro D' t h'' hx
    apply hn.node D' t h''
    rw [Tree.cut_node]
    exact .step hj ha hd hj' hx

/-- Unrestricted runs track only safety. The chosen run has all threads ready
except possibly one active thread with a possible completion at the current world. -/
private inductive Phase (W : Type u)
  | any
  | ready
  | active (w : W)

private def track (M : Machine 𝔸 S W) (z : Phase W) (D : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W) : Prop :=
  match z with
  | .any => True
  | .ready => M.psiNb _ D (Tree.cut c) h
  | .active w => May M (Tree.cut c) w

/-- In a structural turn all ordinary actions are disabled. This auxiliary
machine is used only to transport the registry through a thread operation. -/
private def turns (M : Machine 𝔸 S W) (b : Bool) : Machine 𝔸 S W :=
  if b then ⟨fun _ _ => some ∅⟩ else M

private def phase (b : Bool) (z : Phase W) : Phase W := if b then .ready else z

private theorem fresh (b : Bool) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem M.psiNb (thrGen .nb) Q Sp D c p) :
    Segment M sem Q Sp D c p ∧ track M (phase b .any) D c p.1 := by
  have u := hn.unfold
  refine ⟨⟨u.sup, psiNb_safe u.seg, u.exit, u.node⟩, ?_⟩
  cases b
  · trivial
  · exact u.seg

end Annotated

private def stage (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (b : Bool) :
    Phase W → SafeRel 𝔸 S W Fml X := fun z Q' Sp' D' c' p _ _ =>
  ∃ Q Sp D c, D ⊆ D' ∧ c' = Tree.forget c ∧
    (∀ O D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' O D₂) ∧
    (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' O D₂) ∧
    Segment M sem Q Sp D c p ∧ track M (phase b z) D c p.1

private theorem stages (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) (b : Bool) :
    (turns M b).Stages False sem (fun _ => 0) (stage (X := X) M sem b) (fun _ _ => True) where
  mono := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨Q, Sp, D, c, hD, hrest⟩ hd
    exact ⟨Q, Sp, D, c, hD.trans hd, hrest⟩
  unfold := by
    rintro _ Q' Sp' D' _ p m O ⟨Q, Sp, D, c, hD, rfl, hQ, hSp, hn, _⟩
    refine ⟨.any, trivial, ?_⟩
    exact
      { sup := supports_mono hD (Tree.forget_supports hn.sup)
        bot := fun _ => id
        ret := fun x e => by
          have hx := hn.exit
          rw [Tree.forget_eq_ret e, Tree.cut_ret] at hx
          exact hQ O _ _ hD (hx _ _ _ (SegEnd.ret _ _ _))
        stop := fun κ' e => by
          obtain ⟨v, κ, rfl, _, _⟩ := Tree.forget_eq_node e
          exact hSp O _ _ hD ((threadNode hn).2.stop κ rfl)
        base := fun k v κ' e g w hj => by
          obtain ⟨v₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          cases b
          · obtain ⟨hnf, hst⟩ := baseNode hW hP hn hj
            refine ⟨hnf, False.elim, fun B x w' hs hd => ?_⟩
            obtain ⟨h', hj', hr⟩ := hst B x w' hs (hd.mono_right hD)
            exact ⟨h', hj', Q, Sp, _, κ x, Finset.union_subset_union_left
              (Finset.union_subset_union_left hD), rfl, hQ, hSp, hr, trivial⟩
          · refine ⟨Option.some_ne_none _, False.elim, fun _ _ _ hs _ => ?_⟩
            obtain ⟨_, he, hx, _⟩ := hs
            obtain rfl := Option.some.inj he
            exact hx.elim
        fork := fun κ' e => by
          obtain ⟨⟨P, Qf⟩, κ, rfl, _, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨_, pc, pp, _, hj, h⟩ := (threadNode hn).2.fork P Qf κ rfl
          have hs : Supports (↑D : Set 𝔸) Qf := fun π hπ =>
            congrArg Prod.snd (supports_arg (Tree.supports_node_act hn.sup) π hπ)
          refine ⟨Qf, pc, pp, (supp_subset hs).trans hD, hj, False.elim, fun a ha => ?_⟩
          obtain ⟨hc, hp⟩ := h a (fun h' => ha (hD h'))
          have hd := Finset.insert_subset_insert a hD
          exact ⟨⟨_, _, _, _, hd, rfl, fun _ _ _ _ => Set.Subset.rfl,
            fun _ _ _ _ _ hq => ⟨hq, False.elim⟩, fresh b hc⟩,
            fun pp' hpp => ⟨Q, Sp, _, _, hd, rfl, hQ, hSp, fresh b (hp pp' hpp)⟩⟩
        join := fun a κ' e => by
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hn).1.elim
        detach := fun a κ' e => by
          obtain ⟨a₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨Qf, p₀, hj, he, h⟩ := (threadNode hn).2.detach a₀ κ rfl
          exact ⟨Qf, p₀, hj, he, Q, Sp, _, _, hD, rfl, hQ, hSp, fresh b h⟩
        newlock := fun κ' e => by
          obtain ⟨Rf, κ, rfl, _, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨_, pR, p₀, hm, hj, h⟩ := (threadNode hn).2.newlock Rf κ rfl
          have hs : Supports (↑D : Set 𝔸) (show Fml from Rf) :=
            supports_arg (S' := thrSigF 𝔸 Fml S) (k := .inr .newlock)
              (Tree.supports_node_act hn.sup)
          exact ⟨Rf, pR, p₀, (supp_subset hs).trans hD, hm, hj, False.elim, fun ℓ hl p' hp' =>
            ⟨Q, Sp, _, _, Finset.insert_subset_insert ℓ hD, rfl, hQ, hSp,
              fresh b (h ℓ (fun h' => hl (hD h')) p' hp')⟩⟩
        acquire := fun ℓ κ' e => by
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hn).1.elim
        release := fun ℓ κ' e => by
          obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := (threadNode hn).2.release ℓ₀ κ rfl
          exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', False.elim, fun p' hp' =>
            ⟨Q, Sp, _, _, hD, rfl, hQ, hSp, fresh b (h p' hp')⟩⟩
        destroy := fun ℓ κ' e => by
          obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨Rf, p₀, hj, h⟩ := (threadNode hn).2.destroy ℓ₀ κ rfl
          exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
            ⟨Q, Sp, _, _, Finset.union_subset_union_left hD, rfl, hQ, hSp, fresh b (h pR hpR p' hp')⟩⟩ }


end
end SSA.EffectResults.Proofs
