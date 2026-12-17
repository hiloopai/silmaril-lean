module

public import Silmaril.Proofs.SSA.EntryRetractions.Hiding
public import Silmaril.SSA.WitnessPackets.Names.Thms

/-! Consequences for the five original specifications. The failed
equation is the auxiliary retraction, never the meet or hiding rule. -/

public section

namespace SSA.EntryRetractions.Proofs
open Ref SSA.Std Nom RecordBasis EntryExchange RecordSaturation HeapTypicality SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {γ : (model N).env Γ}
    {l k : sig.LTy} {Y : sig.Ty} {m n d : Mode}
    {K L R : LTyR (model N) Γ l} {U V : LTyR (model N) Γ k} {W : LTyR (model N) (Y :: Γ) k}
    {s : RTm (model N) Γ k (.lab l)} {r : RTm (model N) Γ l (.lab k)}

theorem no_cover (h : ConflictAt L R γ) : ¬ BaseRecordEquality.Covered L R := by
  induction L with
  | top => obtain ⟨x, _⟩ := h; cases x
  | arr A P φ =>
    cases R with
    | arr _ Q _ =>
      obtain ⟨x, _, p, hp, q, hq, np, nq, w, f, g, j, k, _⟩ := h
      rintro ⟨S, T, hs, ht, b, stop⟩
      have a := (b (γ, x) (.inl hp)).resolve_right
        (fun z => np ⟨p, emp, ht (γ, x) z, trivial, join_emp p⟩)
      have c := (b (γ, x) (.inr hq)).resolve_left
        (fun z => nq ⟨q, emp, hs (γ, x) z, trivial, join_emp q⟩)
      exact stop _ _ _ _ _ _ a c (join_comm j) (join_comm k)
  | prod M U i j =>
    cases R with
    | prod V W =>
      obtain ⟨x, hx, h⟩ := h
      cases x with
      | inl y => exact fun t => i ⟨y, fun e => hx ((Res.supp_inl y).subset.trans e), h⟩ t.1
      | inr y => exact fun t => j ⟨y, fun e => hx ((Res.supp_inr y).subset.trans e), h⟩ t.2

/-- Even after an arbitrary reversible change, witnesses confined to the
environment cannot expose the argument or supply fresh packet keys. -/
theorem no_packet
    (small : ∀ y x, (W.at (γ, y) x).Nonempty → supp (𝔸 := N) y ⊆ supp γ)
    (h : MissingName W.ex γ) : ¬ WitnessPackets.Covered W := by
  induction W with
  | top => obtain ⟨x, _⟩ := h; cases x
  | arr _ P _ =>
    obtain ⟨x, hx, p, hp, _⟩ := h
    obtain ⟨a, _, ha, _⟩ := basis_covers (hidden P) (γ, x) hp
    rintro ⟨_, _, covered⟩
    rcases WitnessPackets.packet_bound covered γ x with visible | spare
    · obtain ⟨y, mem, hy⟩ := visible ha
      change supp (𝔸 := N) x ⊆ supp (γ, y) at hy
      rw [supp_prod] at hy
      exact hx (hy.trans (Finset.union_subset (Finset.Subset.refl _) (small y x ⟨a, mem⟩)))
    · obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) (γ, x) ∪ a.dom)
      obtain ⟨y, mem, hw⟩ := spare a ha v hv
      rw [supp_prod] at hv
      exact hv (Finset.mem_union_left _ (Finset.mem_union_left _ (small y x ⟨a, hw⟩ mem)))
  | prod M U i j =>
    obtain ⟨x, hx, h⟩ := h
    cases x with
    | inl y =>
      exact fun t => i (fun a x => small a (.inl x))
        ⟨y, fun e => hx ((Res.supp_inl y).subset.trans e), h⟩ t.1
    | inr y =>
      exact fun t => j (fun a x => small a (.inr x))
        ⟨y, fun e => hx ((Res.supp_inr y).subset.trans e), h⟩ t.2

local notation "D" => Der (specs N) (effects N)

private theorem sound {j : Judg (model N) (effects N)} (p : D j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 specs_valid (fun _ _ _ _ h => h.elim) p

/-- A typing with an unsaturated stoup also suffices for each test. -/
theorem relax (p : D (.lab m U s L)) : D (.lab m (U.star .top) s L) := by
  have a : ∀ {b} (V : LTyR (model N) Γ b), SubD (V.star .top) V := by
    intro b V
    induction V with
    | top => exact .top
    | arr _ _ _ => exact .arr (fun _ w h => ⟨w, emp, h, trivial, join_emp w⟩) (Fx.le_refl _)
    | prod _ _ i j => exact .prod i j
  exact p.narrowLab (a U)

/-- Given these three typings for transporting and reflecting arbitrary
side equations, there is no derivation of the retraction at either specified target. -/
theorem no_meet_retraction (h : ConflictAt L R γ)
    (send : D (.lab m ((U.meet V).star .top) s (L.meet R)))
    (left : D (.lab n (L.star .top) r U)) (right : D (.lab d (R.star .top) r V))
    (target : MeetEntries U V ∨ BaseRecordEquality.Covered U V) :
    ¬ D (.eqLab K (.slet r s) .stoup (L.meet R)) := by
  intro eq
  have out := conflict_preserved h (ValidLab.typ (sound send))
    (ValidLab.typ (sound left)) (ValidLab.typ (sound right)) (sound eq).2.2
  exact target.elim (no_meet_entries out) (no_cover out)

/-- The source can be any hidden domain. The target witness sort can change.
Use the witness support test only if trying to finish via a covering packet. -/
theorem no_ex_retraction (h : MissingName L γ)
    (send : D (.lab m (W.ex.star .top) s L))
    (target : ExEntries W ∨
      (∀ y x, (W.at (γ, y) x).Nonempty → supp (𝔸 := N) y ⊆ supp γ) ∧ WitnessPackets.Covered W) :
    ¬ D (.eqLab K (.slet r s) .stoup L) := by
  intro eq
  have out := missing_preserved h (ValidLab.typ (sound send)) (sound eq).2.2
  exact target.elim (no_ex_entries out) (fun e => no_packet e.1 out e.2)

end SSA.EntryRetractions.Proofs
