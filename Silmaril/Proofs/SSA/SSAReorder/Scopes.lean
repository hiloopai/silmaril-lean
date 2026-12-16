module

public import Silmaril.SSA.SSAReorder.Defs

/-!
Distinctness of the full lexical contexts in Neel Krishnaswami's erasure.
The child enumerations use the position argument from his proof of (R4)
in `lean/SSA/Ord/Erase.lean`. We propagate `Iface.Good` down the tree.
-/

public section

namespace SSA.Ord.Proofs

open Flow

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty}

private theorem roots (t : STree S Γ L) :
    Iface.Enum (P := t.iface) t.lab (fun _ c => (t.root c).idx) {y | t.par y = none} := by
  refine ⟨fun _ _ _ h => t.root_inj (At.idx_inj h), ?_, ?_⟩
  · intro B c
    refine ⟨trivial, ?_⟩
    change t.par ⟨⟨B, (t.root c).idx⟩, trivial⟩ = none
    rw [t.par_idx, t.root_par]
    rfl
  · rintro ⟨⟨B, y⟩, _⟩ hy
    have hp : (t.pos y).par = none := Option.map_eq_none_iff.mp hy
    obtain ⟨c, hc⟩ := At.par_none _ hp
    exact ⟨c, hc ▸ t.idx_pos y⟩

private theorem children (t : STree S Γ L) (q : At t A) :
    Iface.Enum (P := t.iface) q.tree.lab (fun _ c => (q.child c).idx)
      {y | t.par y = some ⟨⟨A, q.idx⟩, trivial⟩} := by
  refine ⟨fun _ _ _ h => q.child_inj (At.idx_inj h), ?_, ?_⟩
  · intro B c
    refine ⟨trivial, ?_⟩
    change t.par ⟨⟨B, (q.child c).idx⟩, trivial⟩ = _
    rw [t.par_idx, q.par_child]
    rfl
  · rintro ⟨⟨B, y⟩, _⟩ hy
    change (t.pos y).par.map _ = some _ at hy
    obtain ⟨⟨C, p⟩, hp, he⟩ := Option.map_eq_some_iff.mp hy
    have he' : (⟨C, p.idx⟩ : Lab t.N) = ⟨A, q.idx⟩ := congrArg Subtype.val he
    have hCA : C = A := congrArg Sigma.fst he'
    subst C
    have hpq := At.idx_inj (eq_of_heq (Sigma.mk.inj he').2)
    subst p
    obtain ⟨c, hc⟩ := At.par_some _ q hp
    exact ⟨c, hc ▸ t.idx_pos y⟩

private def atGood (t : STree S Γ L) (q : At t A) : Prop :=
  Iface.Good t.par (some ⟨⟨A, q.idx⟩, trivial⟩) (q.info t.env).vname (q.info t.env).lname

private theorem childGood (t : STree S Γ L) (x : Var t.N A) (h : atGood t (t.pos x))
    {B : S.Ty} (c : Var (t.pos x).tree.lab B) : atGood t ((t.pos x).child c) := by
  have e := children t (t.pos x)
  unfold atGood at h ⊢
  rw [t.idx_pos] at h e
  rw [At.info_child, t.scopeName_some]
  exact Iface.Good.child_dom t.rooted h (e.mem c).choose_spec e

private theorem good (t : STree S Γ L) (q : At t A) : atGood t q := by
  suffices ∀ (k : Nat) {B : S.Ty} (p : At t B), p.depth = k → atGood t p from this _ q rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro B p hk
    cases hp : p.par with
    | none =>
      obtain ⟨c, rfl⟩ := p.par_none hp
      unfold atGood
      rw [t.root_info, t.scopeName_none]
      exact Iface.Good.child_dom t.rooted (Iface.Good.root t.par) ((roots t).mem c).choose_spec
        (roots t)
    | some b =>
      obtain ⟨C, r⟩ := b
      have hr := ih r.depth (hk ▸ p.depth_par r hp) r rfl
      have step := @childGood S Γ L C t r.idx
      rw [t.pos_idx] at step
      obtain ⟨c, rfl⟩ := p.par_some r hp
      exact step hr c

/-- Lexical assumptions and available jump labels have distinct global names. -/
theorem STree.names_injective (t : STree S Γ L) (n : t.iface.Node) :
    Inj (t.iface.useName n) ∧ Inj (t.iface.jmpName n) := by
  rcases n with _ | ⟨B, x⟩
  · have h := Iface.Good.root t.par
    exact ⟨h.1, (roots t).inj_labName h.2.1 (fun y hy => h.2.2.2 y (hy ▸ sanc_par y))⟩
  · have h := good t (t.pos x)
    exact ⟨h.1, (children t (t.pos x)).inj_labName h.2.1
      (fun y hy => h.2.2.2 y (hy ▸ sanc_par y))⟩

end SSA.Ord.Proofs
