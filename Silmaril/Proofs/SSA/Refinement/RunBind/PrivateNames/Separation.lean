module

public import Silmaril.SSA.Refinement.RunBind.PrivateNames.Thms
public import Silmaril.SSA.Refinement.IndexedPosts.Thms

/-! Silmaril applies the private-name observation on Neel Krishnaswami's N5
to the choice of an intermediate assertion for sequencing. -/

public section

namespace SSA.Refinement.RunBind.Proofs

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

/-- An indexed intermediate assertion works, but **every** independent
choice fails. The last program just returns. The final post is monotone
and equivariant. A completed N5 run exists by `Outbox.N5.ends`. -/
theorem private_intermediate (hl : l ∈ D) :
    let M := (Std.modelD16 A).Mt
    let sem := Std.Fml.sem (𝔸 := A)
    let Q := IndexedPosts.atLeast (D.card + 1)
    let Sp := fun _ => ∅
    let d : PUnit → Outbox.N5.Code A := Tree.ret
    let p := part l (.num 0)
    ValidRuns M sem (resumeAt M sem Q Sp d) Sp D (wide l) p ∧
      ¬ ValidRuns M sem (fun _ => uniformPost M sem Q Sp d D) Sp D (wide l) p := by
  dsimp only
  obtain ⟨eq, _, h, bad⟩ := IndexedPosts.hidden_count hl
  constructor
  · refine (RunValidity.Bridge.of_outbox h).conseq ?_ (fun _ => Set.Subset.rfl)
    rintro B ⟨x, r⟩ hx
    exact Machine.SafeDRev.validRuns (fun _ _ k => IndexedPosts.atLeast_mono k)
      (fun _ _ _ => Set.Subset.rfl) (Machine.safeD_retRev (fun π _ => Tree.smul_ret π x) hx)
  · intro first
    have q := RunBind.bind_of_le Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1)
      Std.mt_equivariantD16 Std.mt_noInventD16 (Std.thr A).sem_smul
      (fun π _ x => Tree.smul_ret π x) monotone_const eq.1 first
    rw [Tree.ret_bind] at q
    exact bad (RunValidity.Bridge.to_event q).returns

end SSA.Refinement.RunBind.Proofs
