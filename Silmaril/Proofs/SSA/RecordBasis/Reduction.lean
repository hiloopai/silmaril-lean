module

public import Silmaril.Proofs.SSA.RecordBasis.Meet
import Silmaril.SSA.RecordObstruction.Thms

public section

namespace SSA.RecordBasis.Proofs

open Ref Nom SSA.Std SepAlg BaseRuleRepair RecordSaturation RecordObstruction Relation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

omit [Infinite N] in
private theorem reverse {a b : Heap N} (h : Compatible a b) : Compatible b a := by
  obtain ⟨w, f, g, j, k⟩ := h
  exact ⟨w, g, f, k, j⟩

-- A component cut preserves the entire path back to each witness.
private theorem keep {X Y : Assn (model N) Γ} {δ : (model N).env Γ}
    (stable : ∀ p q, p ∈ Y.sat δ → q ∈ X.sat δ → Compatible p q → q ∈ Y.sat δ)
    {a b : Heap N} (path : ReflTransGen (Edge (X.sat δ)) a b) (hb : b ∈ Y.sat δ) :
    a ∈ Y.sat δ ∧ ReflTransGen (Edge (Y.sat δ)) a b := by
  induction path with
  | refl => exact ⟨hb, .refl⟩
  | tail _ e ih =>
    have prev := stable _ _ hb e.1 (reverse e.2.2)
    obtain ⟨ha, p⟩ := ih prev
    exact ⟨ha, p.tail ⟨prev, hb, e.2.2⟩⟩

theorem core_reduced (P Q : Assn (model N) (A :: Γ)) :
    Reduced ((core P Q).and P) (diff (core P Q) P) := by
  let U := unknown P Q
  let M := mixed P Q
  let R := core P Q
  have stable (δ : (model N).env (A :: Γ)) (p q : Heap N)
      (hp : p ∈ R.sat δ) (hq : q ∈ U.sat δ) (k : Compatible p q) : q ∈ R.sat δ :=
    spread_stable _ _ δ p q hp (spread_stable _ _ δ p q hp.1 hq k) k
  change Reduced (R.and P) (diff R P)
  constructor
  · rw [partition]
    exact fun δ p f w hp hw => basis_antichain (P.or Q) δ p f w hp.1.1.1 hw.1.1.1
  · exact fun _ => Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha.2)
  · rw [partition]
    rintro _ ⟨_, hw⟩
    exact hw.1.1.2
  · rw [partition]
    intro δ w hw
    obtain ⟨p, ⟨hp, q, hq, c⟩, path⟩ := hw.1.2
    obtain ⟨p', path'⟩ := keep (stable δ) path hw
    have q' := stable δ p q p' hq.1 c
    exact ⟨hw, p, ⟨⟨p', hp.2⟩, q, ⟨q', hq.2⟩, c⟩, path'⟩
  · rw [partition]
    rintro ⟨γ, x⟩ w hw
    obtain ⟨p, ⟨hp, y, ne, q, hq, c⟩, path⟩ := hw.2
    obtain ⟨p', path'⟩ := keep (spread_stable M (ambiguous M) (γ, x)) path hw
    have q' : q ∈ R.sat (γ, y) := ⟨hq, q, ⟨hq, x, ne.symm, p, hp, reverse c⟩, .refl⟩
    exact ⟨hw, p, ⟨p', y, ne, q, q', c⟩, path'⟩

private theorem spread_eq {S T : Assn (model N) Γ} (h : S.Entails (spread S T)) : spread S T = S :=
  Assn.ext fun δ => Set.Subset.antisymm (fun _ hw => hw.1) (h δ)

theorem core_eq {P Q : Assn (model N) (A :: Γ)} (r : Reduced P Q) : core P Q = P.or Q := by
  let U := P.or Q
  have hu : unknown P Q = U := by
    apply Assn.ext
    intro δ
    ext w
    refine ⟨fun hw => hw.1.1, fun hw => ⟨⟨hw, ?_⟩, r.missing δ ⟨w, hw⟩⟩⟩
    rintro ⟨p, f, hp, ⟨_, he⟩, j⟩
    exact he (r.antichain δ p f w hp hw j)
  have hl : U.and P = P :=
    Assn.ext fun _ => Set.ext fun _ => ⟨fun a => a.2, fun a => ⟨.inl a, a⟩⟩
  have hr : diff U P = Q :=
    Assn.ext fun δ => Set.ext fun _ => ⟨fun a => a.1.resolve_left a.2,
      fun a => ⟨.inr a, fun b => Set.disjoint_left.mp (r.disjoint δ) b a⟩⟩
  have hm : mixed P Q = U := by
    simp only [mixed, hu, hl, hr]
    exact spread_eq r.conflict
  simp only [core, hm]
  exact spread_eq r.ambiguity

theorem meet_failure_iff : MeetFailure N Γ ↔ ReducedFailure N Γ := by
  constructor
  · intro h
    obtain ⟨C, T, t, u, B, _, d, f⟩ := RecordSaturation.meet_failure_iff.mp h
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    let J := LTyR.arr (I := model N) T B .none
    have w := typed d
    have sep : Separation (specs N) (HeapTypicality.effects N) L t u J.ex :=
      ⟨.exLab w.left, .exLab w.right, f⟩
    obtain ⟨M, U, a, b, hn⟩ := (failure_iff (BaseStructure.heapSubst N)).mpr ⟨J, w, sep⟩
    cases M with
    | arr _ P _ =>
      cases U with
      | arr _ Q _ =>
        have da : EqAt L t u P := a.equation.effEqLab rfl rfl
        have db : EqAt L t u Q := b.equation.effEqLab rfl rfl
        obtain ⟨left, right⟩ := divide (R := core P Q) da db (fun _ _ z => z.1.1.1.1)
        refine ⟨C, T, t, u, _, _, core_reduced P Q, left, right, fun h => ?_⟩
        rw [partition] at h
        exact hn.fails (((meet_core_iff da db).mpr h).effEqLab rfl rfl)
  · rintro ⟨C, T, t, u, P, Q, _, d, e, f⟩
    have a := typed d
    have b := typed e
    refine ⟨_, _, _, t, u, _, _, a, b, ?_, ?_, fun h => f (h.effEqLab rfl rfl)⟩
    · exact (a.left.meet b.left).subLab (.arr (fun _ _ z => z) (Fx.le_none _))
    · exact (a.right.meet b.right).subLab (.arr (fun _ _ z => z) (Fx.le_none _))

end SSA.RecordBasis.Proofs
