module

public import Silmaril.Proofs.SSA.RecordBasis.Reduction
import Silmaril.Proofs.SSA.RecordBasis.Dispatch

public section

namespace SSA.RecordBasis.Proofs

open Ref Nom SSA.Std SepAlg BaseRuleRepair RecordSaturation HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
    {P Q : Assn (model N) (A :: Γ)} {δ : (model N).env (A :: Γ)}
    {h : RTm (model N) Γ (.prod (.arr A) (.arr A)) (.lab (.arr A))}

-- Even after framing with true, each minimal footprint retains its exclusive color.
private theorem unframe (a : Antichain (P.or Q))
    {T : Assn (model N) (A :: Γ)} (sub : T.Entails (P.or Q))
    {w : Heap N} (hw : w ∈ (P.or Q).sat δ) (ht : w ∈ (T.star .top).sat δ) :
    w ∈ T.sat δ := by
  obtain ⟨p, f, hp, _, j⟩ := ht
  rw [a δ p f w (sub δ hp) hw j] at j
  rwa [join_func j (join_emp p)]

theorem no_dispatch (r : Reduced P Q) (active : ((P.or Q).sat δ).Nonempty)
    {φ ψ θ : Fx}
    (typed : TypLab (.prod (.arr A (P.star .top) φ) (.arr A (Q.star .top) ψ))
      h (.arr A (P.or Q) θ)) :
    ¬ AgreeLab (.slet (.pair .stoup .stoup) h) .stoup (.arr A (P.or Q) θ) := by
  intro eq
  obtain ⟨_, hw⟩ := active
  obtain ⟨_, p, ⟨hp, q, hq, w, f, g, j, k⟩, _⟩ := r.conflict δ hw
  rcases dispatch_overlap (Machine.withGhost_equivariant equivariant) typed eq
    (γ := δ.1) (x := δ.2) (.inl hp) (.inr hq) (join_comm j) (join_comm k) with hb | hb
  · exact Set.disjoint_left.mp (r.disjoint δ)
      (unframe r.antichain (fun _ _ b => .inl b) (.inr hq) hb.2) hq
  · exact Set.disjoint_left.mp (r.disjoint δ) hp
      (unframe r.antichain (fun _ _ b => .inr b) (.inl hp) hb.1)

private theorem sound {j : Judg (model N) (effects N)} (d : Der (specs N) (effects N) j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim) d

theorem no_derived_dispatch (r : Reduced P Q) (active : ((P.or Q).sat δ).Nonempty)
    {m : Mode} {φ ψ θ : Fx}
    (typed : Der (specs N) (effects N)
      (.lab m (.prod (.arr A (P.star .top) φ) (.arr A (Q.star .top) ψ)) h (.arr A (P.or Q) θ))) :
    ¬ EqAt (.arr A (P.or Q) .none) (.slet (.pair .stoup .stoup) h) .stoup (P.or Q) := by
  intro eq
  have ht := ValidLab.typ (sound typed)
  exact no_dispatch r active ht (sound eq).2.2

theorem active_of_failure {l : sig.LTy} {L : LTyR (model N) Γ l}
    {t u : RTm (model N) Γ l (.lab (.arr A))}
    (d : EqAt L t u P) (f : ¬ EqAt L t u (P.or Q)) :
    ∃ δ, ((P.or Q).sat δ).Nonempty := by
  by_contra hn
  exact f (restrict d (fun δ w hw => (hn ⟨δ, w, hw⟩).elim))

end SSA.RecordBasis.Proofs
