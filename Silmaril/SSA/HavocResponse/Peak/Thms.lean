module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
import Silmaril.Proofs.SSA.HavocResponse.Peak

/-! # A refill peak beside moving frames
New proofs for Neel Krishnaswami's SSA. See
[the notice](../../../../NOTICES/KrishnaswamiSSA).
-/

public section

namespace SSA.HavocResponse

open Nom Ref SepAlg SSA.Std Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "I" => model 𝔸
local notation "M" => Model.Mt (model 𝔸)

variable {Q J : Fam 𝔸 Unit (Heap 𝔸)} {h : Heap 𝔸} {n : Finset 𝔸}

/-- A successful refill can be repeated after a determinate removal if
all the names of the part belong to the refill family. No global
availability hypothesis is needed. The comparison uses moving frames. -/
theorem inhale_sandwich (sub : J.sat () ⊆ Q.sat ()) (hd : Q.Determinate)
    (hn : ∀ p ∈ J.sat (), supp (𝔸 := 𝔸) p ⊆ supp J)
    (sj : supp (𝔸 := 𝔸) J ⊆ n) (sq : supp Q ⊆ n) (sh : supp h ⊆ n) :
    (M).AgreeNom n (((I).inhale .unit J).bind fun _ =>
      ((I).exhale .unit Q).bind fun _ => (I).inhale .unit J) ((I).inhale .unit J) h :=
  Proofs.inhale_sandwich sub hd hn sj sq sh

/-- Absorb the first reset even with different removal and refill families.
The first refill either uses the original predicate or agrees with the
second refill and introduces no fresh names. -/
theorem reset_absorb {P K : Fam 𝔸 Unit (Heap 𝔸)}
    (sub : P.sat () ⊆ Q.sat ()) (fj : J.sat () ⊆ Q.sat ())
    (hd : Q.Determinate) (dp : P.Determinate) (hp : h ∈ star (P.sat ()) Set.univ)
    (alt : K = P ∨ (K = J ∧ ∀ p ∈ J.sat (), supp (𝔸 := 𝔸) p ⊆ supp J))
    (sj : supp J ⊆ n) (sq : supp Q ⊆ n) (sp : supp P ⊆ n) (sh : supp h ⊆ n) :
    (M).AgreeNom n (((I).exhale .unit P).bind fun _ => ((I).inhale .unit K).bind fun _ =>
      ((I).exhale .unit Q).bind fun _ => (I).inhale .unit J)
      (((I).exhale .unit Q).bind fun _ => (I).inhale .unit J) h :=
  Proofs.reset_absorb sub fj hd dp hp alt sj sq sp sh

end SSA.HavocResponse
