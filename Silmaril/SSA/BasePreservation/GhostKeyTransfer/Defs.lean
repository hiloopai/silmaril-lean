module

public import Silmaril.SSA.BasePreservation.StagedObservation.Thms

/-! # Which ghost premises can change ownership of an added address?

New results for Neel Krishnaswami's *ssa-v2*, base S2.
See `NOTICES/KrishnaswamiSSA`. The derivations use the five original contracts.
-/

@[expose] public section
namespace SSA.BasePreservation.GhostKeyTransfer
open Nom Ref SSA.Std BaseStructure Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}

/-- Only heap keys are reserved. Stored pointers and returned names are unrestricted. -/
noncomputable def vacant (σ : Subst Γ Δ) : Assn (model N) Δ where
  sat δ := {w | Disjoint w.dom (AddressTest.extra σ δ)}
  smul_mem π δ _ h := Finset.disjoint_left.mpr fun _ i j =>
    Finset.disjoint_left.mp h (FinPerm.mem_map.mp i)
      (by simpa only [AddressTest.extra, Model.substEnv_smul, Finset.mem_sdiff, mem_supp_smul] using j)

/-- A heap predicate reserving some finite subset of the names in scope. -/
def Reservation (G : Assn (model N) Γ) : Prop :=
  ∀ γ, ∃ D : Finset N, D ⊆ supp γ ∧ ∀ w, w ∈ G.sat γ ↔ Disjoint w.dom D

/-- The same reservation below any number of binders, including hidden variants. -/
inductive Lift (G : Assn (model N) Γ) : {Δ : Ctx sig} → Assn (model N) Δ → Prop
  | here : Lift G G
  | next {Δ : Ctx sig} {H : Assn (model N) Δ} {A} : Lift G H → Lift G (H.wk (A := A))

/-- An input heap and a possible heap in a ghost typing premise. In particular
an observation has the same witness and frame but may use a different footprint.
This is a relation on typing premises, not a machine transition. -/
inductive Offer (γ : (model N).env Γ) : Rule → RTm (model N) Γ l .reg → Heap N → Heap N → Prop
  | observe {A P r a p q f w u} : p ∈ P.sat (γ, a) → q ∈ P.sat (γ, a) →
      Join p f w → Join q f u → Offer γ .observe (.observe A P r) w u
  | inhale {b A P r a q w u} : b = .inhale ∨ b = .inhaleTotal →
      q ∈ P.sat (γ, a) → Join q w u → Offer γ b (.inhale A P r) w u
  | refill {A B P Q r a c p q f w u} : p ∈ P.sat (γ, a) → q ∈ Q.sat ((γ, a), c) →
      Join p f w → Join q f u → Offer γ .refillTotal (.exhale A P (.inhale B Q r)) w u
  | fresh {A P r y a q w u} : y ∉ supp γ → q ∈ P.sat ((γ, y), a) →
      Join q w u → Offer γ .newInhaleTotal (.new (.inhale A P r)) w u

/-- At this inference, no offered heap can acquire a reserved key.
Test only enabled, marker-free inputs. Other rules have no offers. -/
def Keeps (G : Assn (model N) Γ) (b : Rule) : Site.J N → Prop
  | .reg _ _ r P _ => ∀ H, Lift G H → ∀ γ w u,
      w ∈ (P.and H).sat γ → Offer γ b r w u → u ∈ H.sat γ
  | _ => True

/-- At each environment all offered footprints agree on the Boolean
question of avoiding the reservation. Other keys may vary. -/
def Agrees (H P : Assn (model N) Γ) : Prop :=
  ∀ γ p q, p ∈ P.sat γ → q ∈ P.sat γ → p ∈ H.sat γ → q ∈ H.sat γ

/-- An easier local test. For observation, keep the witness fixed. In
total acquisition rules, compare across witnesses of the acquired family.
An unpaired partial inhale has no availability guarantee. -/
def Uniform (G : Assn (model N) Γ) : Rule → Site.J N → Prop
  | .observe, .reg _ _ (.observe _ P _) _ _ => ∀ H, Lift G H → Agrees H.wk P
  | .inhaleTotal, .reg _ _ (.inhale _ P _) _ _ => ∀ H, Lift G H → Agrees H P.ex
  | .refillTotal, .reg _ _ (.exhale _ _ (.inhale _ Q _)) _ _ => ∀ H, Lift G H → Agrees H.wk Q.ex
  | .newInhaleTotal, .reg _ _ (.new (.inhale _ Q _)) _ _ => ∀ H, Lift G H → Agrees H.wk Q.ex
  | .inhale, .reg _ _ (.inhale _ P _) F _ => ∀ H, Lift G H → (P.star (F.and H).wk).Entails H.wk
  | _, _ => True

/-- An ordinary proof with a footprint check only at ghost introductions.
Equations, read-only subtrees and stoups already excluding the reserved keys
can be used whole. This certificate does not add an inference to `Ref.Der`. -/
inductive Checked (G : Assn (model N) Γ) : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : Keeps G b j → Step (specs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Checked G i) → Checked G j
  | eqReg {Δ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Δ l} {r s P} : Proven (.eqReg L r s P) → Checked G (.eqReg L r s P)
  | eqLab {Δ : Ctx sig} {l k : sig.LTy} {L : LTyR (model N) Δ l} {M : LTyR (model N) Δ k} {t u} :
      Proven (.eqLab L t u M) → Checked G (.eqLab L t u M)
  | readOnly {Δ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Δ l} {m r P} {ε : Fx} :
      Proven (.reg m L r P ε) → ε.ro → Checked G (.reg m L r P ε)
  | region {Δ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Δ l} {m r P ε} :
      Proven (.reg m L r P ε) → (∀ H, Lift G H → SubD (L.and H) L) → Checked G (.reg m L r P ε)
  | label {Δ : Ctx sig} {l k : sig.LTy} {L : LTyR (model N) Δ l} {M : LTyR (model N) Δ k} {m t} :
      Proven (.lab m L t M) → (∀ H, Lift G H → SubD (L.and H) L) → Checked G (.lab m L t M)

/-- The observation is the last heap action before returning to the caller. -/
inductive Relay : {l : sig.LTy} → RTm (model N) Γ l .reg → Prop
  | exit {A} (v : Tm sig .pure Γ A) : Relay (RTm.exit (I := model N) v)

/-- A sufficient code test for using an ordinary typing without a proof certificate.
Observations relay a value or have fixed keys at the witness. A total receiver (`donating = false`)
can acquire heaps with fixed keys across witnesses. A partial effect donor
(`true`) excludes inhale and parallel. Unreachable parallel heads
in total code need no inspection. -/
def Fixed (donating : Bool) : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} →
    RTm (model N) Γ l i → Prop
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ => True
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .app t _ => Fixed donating t
  | _, _, _, .slet t u | _, _, _, .fix t u | _, _, _, .pair t u => Fixed donating t ∧ Fixed donating u
  | _, _, _, .lam r | _, _, _, .let_ _ r | _, _, _, .letpair _ r | _, _, _, .op _ _ r
  | _, _, _, .exhale _ _ r | _, _, _, .new r => Fixed donating r
  | _, _, _, .case _ r s => Fixed donating r ∧ Fixed donating s
  | _, _, _, .observe _ P r => Relay r ∨ AllocationKeys.FixedKeys P ∧ Fixed donating r
  | _, _, _, .inhale _ Q r => donating = false ∧ AllocationKeys.FixedKeys Q.ex ∧ Fixed donating r
  | _, _, _, .par .. => donating = false

end SSA.BasePreservation.GhostKeyTransfer
