module

public import Silmaril.Proofs.SSA.WitnessViews.Cycle
import Silmaril.Proofs.SSA.WitnessViews.Observe

/-! # A key that keeps the argument tag

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

public section

namespace SSA.WitnessViews.Tagged.Proofs

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (I Loc edge heap)
open SSA.WitnessViews.Proofs

private theorem empty_tag (b : I.ty Bit) : supp (𝔸 := ℕ) b = ∅ := by
  cases b with
  | inl a => exact (Res.supp_inl _).trans (supp_punit a)
  | inr a => exact (Res.supp_inr _).trans (supp_punit a)

theorem hasView : HasView domain := by
  refine ⟨Arg, graph, ?_, ?_, ?_, ?_⟩
  · rintro ⟨γ, ⟨y, _⟩⟩ _ _ _ _ _ ⟨x, b⟩ ⟨a, d⟩ j k h p
    exact Prod.ext (Cycle.Proofs.backward (γ, y) j k h.1 p.1) (h.2.symm.trans p.2)
  · rintro ⟨γ, ⟨x, _⟩⟩ _ _ _ _ _ ⟨y, b⟩ ⟨a, d⟩ j k h p
    exact Prod.ext (Cycle.Proofs.forward (γ, x) j k h.1 p.1) (h.2.trans p.2.symm)
  · rintro γ ⟨y, b⟩ x w ⟨p, _⟩
    refine ⟨y, p, ?_⟩
    change supp (𝔸 := ℕ) (y, b) ⊆ supp (γ, y)
    rw [supp_prod, empty_tag, Finset.union_empty, supp_prod]
    exact Finset.subset_union_right
  · rintro ⟨γ, ⟨x, b⟩⟩ w ⟨y, h⟩
    exact ⟨w, emp, ⟨(y, b), h, rfl⟩, trivial, join_emp w⟩

theorem hide {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab (.arr Arg))}
    (d : EqAt L.wk t.wk u.wk domain) : EqAt L t u (hidden domain) := ex_arrow d hasView

theorem admitted : heap 0 1 ∈ domain.sat (((), (1 : ℕ)), ((0 : ℕ), Sum.inl ())) :=
  Cycle.Proofs.admitted Nat.zero_ne_one

theorem even_fixed : domain.Entails (ambiguous domain) := by
  rintro ⟨⟨γ, y⟩, ⟨x, b⟩⟩ w p
  have diff : ∃ z : I.ty Bit, z ≠ b := by
    cases b
    · exact ⟨.inr (), Sum.inr_ne_inl⟩
    · exact ⟨.inl (), Sum.inl_ne_inr⟩
  obtain ⟨z, ne⟩ := diff
  exact ⟨p, (x, z), fun h => ne (Prod.mk.inj h).2, w, p, w, emp, emp,
    join_comm (join_emp w), join_comm (join_emp w)⟩

theorem unchanged : retain domain = domain := by
  apply Assn.ext
  rintro ⟨⟨γ, y⟩, x⟩
  ext w
  exact ⟨fun h => h.1, fun p => ⟨p, ⟨x, y, p⟩, w, ⟨x, .inl ⟨y, even_fixed _ p⟩⟩, .refl⟩⟩

theorem not_functional : ¬ Reads domain := by
  intro f
  obtain ⟨_, _, ne, _, p, _, _, _, j, k⟩ := even_fixed _ admitted
  exact ne (f ((), (1 : ℕ)) k j p admitted)

theorem minimal : Antichain (hidden domain) :=
  fun δ p f w hp hw j => Cycle.Proofs.minimal (δ.1, δ.2.1) p f w hp hw j

theorem one : OneOrbit domain := by
  rintro γ ⟨x, b⟩ w y z p q
  have e := Cycle.Proofs.forward (γ, x) (join_comm (join_emp w)) (join_comm (join_emp w)) p q
  exact ⟨1, one_smul .., one_smul .., one_smul .., (one_smul ..).trans e⟩

theorem invisible : (visible domain).Entails .bot := by
  rintro ⟨⟨γ, y⟩, ⟨x, b⟩⟩ w ⟨p, h⟩
  change supp (𝔸 := ℕ) (x, b) ⊆ supp (γ, y) at h
  rw [supp_prod] at h
  exact Cycle.Proofs.invisible (a := w) ((γ, y), x) ⟨p, Finset.Subset.trans Finset.subset_union_left h⟩

theorem ambiguous_inputs : (hidden domain).Entails (ambiguous (hidden domain)) := by
  rintro ⟨γ, x⟩ w ⟨y, p⟩
  obtain ⟨_, z, n, q, b, c⟩ := even_fixed ((γ, y), x) p
  exact ⟨⟨y, p⟩, z, n, q, ⟨y, b⟩, c⟩

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden domain)) :=
  outside_stage (P := domain) ⟨(1 : ℕ), admitted⟩ minimal invisible ambiguous_inputs

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Arg Z) : ¬ q.Covers domain :=
  outside_packets (P := domain) (γ := ()) ⟨(1 : ℕ), admitted⟩ minimal invisible
    (fun _ h => Cycle.Proofs.owned h) q

/-- For every grade the released recovery test fails both before and after hiding. -/
theorem not_recoverable (φ : Fx) :
    ¬ BaseRecordEquality.Recoverable (.arr Arg domain φ) ∧
    ¬ BaseRecordEquality.Recoverable (LTyR.arr Arg domain φ).ex := by
  refine ⟨not_functional, fun f => not_functional ?_⟩
  exact fun ⟨γ, y⟩ _ _ _ _ _ _ _ j k p q => f γ j k ⟨y, p⟩ ⟨y, q⟩

private theorem to_witness {Q : Assn I [Loc, Arg]} (f : Reads Q)
    (h : (WitnessPackets.swap domain).Entails Q) :
    EqAt (LTyR.arr Loc .top .one).wk (view Q).wk byWitness domain := by
  let v : Tm sig .pure [Arg, Loc] Loc := .var (.s .z)
  have seen : domain.Entails ((liftView Q Loc).subst v) := by
    rintro ⟨⟨γ, y⟩, a⟩ w p
    change w ∈ Q.sat ((γ, a), I.val (.var (.s .z)) ((γ, y), a))
    rw [Model.val_var]
    exact h ((γ, a), y) p
  have e := (look_at (Q := liftView Q Loc) (T := .top)
    (fun δ => f (δ.1.1, δ.2)) v seen (fun _ _ _ => trivial)).2
  rw [view_wk]
  have eq : EqAt (LTyR.arr Loc .top .none).wk (view (liftView Q Loc)) byWitness domain := .congLam e
  exact .effEqLab eq rfl rfl

/-- Both observations return the witness in the extended context. -/
theorem partner_premise :
    EqAt (LTyR.arr Loc .top .one).wk (view (WitnessPackets.swap domain)).wk byWitness domain ∧
    EqAt (LTyR.arr Loc .top .one).wk byWitness (view outward).wk domain := by
  have link : (WitnessPackets.swap domain).Entails outward := by
    rintro ⟨⟨γ, ⟨x, b⟩⟩, y⟩ w ⟨_, rfl⟩
    exact Cycle.Proofs.at_left x y
  have f : Reads outward := BaseRecordEquality.recover_from_cell
    (fun δ => δ.2.1) Val.name (fun _ _ e => Val.name.inj e) (fun _ _ _ p => p)
  have g : Reads (WitnessPackets.swap domain) :=
    fun γ _ _ _ _ _ _ _ j k p q => f γ j k (link _ p) (link _ q)
  exact ⟨to_witness g (fun _ _ p => p), (to_witness f link).symmLab⟩

end SSA.WitnessViews.Tagged.Proofs
