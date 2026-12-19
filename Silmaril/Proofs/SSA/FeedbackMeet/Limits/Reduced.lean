module

public import Silmaril.SSA.FeedbackMeet.Limits.Defs
public import Silmaril.SSA.RecordBasis.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Limits.Obstruction

/-! # Repeated jumps on minimal footprints

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Limits.Proofs

open Ref Nom SepAlg SSA.Std RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
    {P Q : Assn (model N) (A :: Γ)} {δ : (model N).env (A :: Γ)}

/-- Saturation cannot change the side of a minimal footprint. -/
private theorem exclusive (r : RecordBasis.Reduced P Q)
    {p q : Heap N} (a : p ∈ P.sat δ) (b : q ∈ Q.sat δ) :
    p ∉ (Q.star .top).sat δ ∧ q ∉ (P.star .top).sat δ := by
  constructor
  · rintro ⟨t, f, ht, _, j⟩
    rw [r.antichain δ t f p (.inr ht) (.inl a) j] at j
    exact Set.disjoint_left.mp (r.disjoint δ) a ((join_func j (join_emp t)).symm ▸ ht)
  · rintro ⟨t, f, ht, _, j⟩
    rw [r.antichain δ t f q (.inl ht) (.inr b) j] at j
    exact Set.disjoint_left.mp (r.disjoint δ) ((join_func j (join_emp t)).symm ▸ ht) b

theorem conflict (h : RecordBasis.Reduced P Q) (inh : ((P.or Q).sat δ).Nonempty) :
    ∃ p q f g w, p ∈ P.sat δ ∧ q ∈ Q.sat δ ∧ Join p f w ∧ Join q g w ∧
      p ∉ (Q.star .top).sat δ ∧ q ∉ (P.star .top).sat δ := by
  obtain ⟨_, hw⟩ := inh
  obtain ⟨_, p, ⟨a, q, b, w, f, g, j, k⟩, _⟩ := h.conflict δ hw
  exact ⟨p, q, f, g, w, a, b, join_comm j, join_comm k, exclusive h a b⟩

variable {j k : sig.LTy} {r : RTm (model N) Γ (.prod j k) (.lab k)}
    {K : LTyR (model N) Γ j} {B M V : LTyR (model N) Γ k}
    {Sg : Specs (model N)} {E : EffAlg (model N)}
    {x : (model N).lab k} {γ : (model N).env Γ} {p q f g w : Heap N}

theorem stationary (sound : ∀ {i : Judg (model N) E}, Der Sg E i → i.Valid)
    (h : p ∈ M.at γ x) (h' : q ∈ V.at γ x) (a : Join p f w) (b : Join q g w)
    (s : p ∉ (close V).at γ x) (t : q ∉ (close M).at γ x)
    (e : (model N).M.ExitsTo (r.den γ x) w (Res.mk ∅ (.inr x, w))) :
    ¬ Reach Sg E K r B M V (M.meet V) := by
  let c : Parts (model N) k := ⟨x, p, q⟩
  have all : Persistent r γ M V {c} := by
    rintro _ rfl
    exact ⟨fun l => t l.2, fun m => s m.1, c, rfl, f, g, w, w, a, b, a, b, e⟩
  have ok : c.accepts γ (M.meet V) := by
    unfold Parts.accepts
    simp only [close, LTyR.at_star, LTyR.at_meet]
    exact ⟨⟨p, emp, .inl h, trivial, join_emp p⟩, ⟨q, emp, .inr h', trivial, join_emp q⟩⟩
  exact impossible (Machine.withGhost_equivariant equivariant) sound all (Set.mem_singleton c) ok

variable {r' : RTm (model N) Γ (.prod j (.arr A)) (.lab (.arr A))} {φ ψ : Fx}

theorem identity (sound : ∀ {i : Judg (model N) E}, Der Sg E i → i.Valid)
    (h : RecordBasis.Reduced P Q) (inh : ((P.or Q).sat δ).Nonempty)
    (eq : AgreeLab r' (.snd .stoup) (.arr A (P.or Q) (φ.both ψ))) :
    ¬ Reach Sg E K r' (.arr A (P.or Q) (φ.both ψ)) (.arr A P φ) (.arr A Q ψ)
      (.arr A (P.or Q) (φ.both ψ)) := by
  obtain ⟨p, q, f, g, w, hp, hq, a, b, s, t⟩ := conflict h inh
  have same := (eq δ.1 δ.2 p (.inl hp) f w a).symm
  have seen := ((Machine.out_eq_iff.mp same).2 (model N).M.not_faults_ret).1
    (Res.mk ∅ (.inr δ.2, w))
  exact stationary (M := .arr A P φ) (V := .arr A Q ψ) (γ := δ.1) (x := δ.2)
    sound hp hq a b s t (seen.mp ⟨_, _, _, .ret _ _, rfl⟩)

end SSA.FeedbackMeet.Limits.Proofs
