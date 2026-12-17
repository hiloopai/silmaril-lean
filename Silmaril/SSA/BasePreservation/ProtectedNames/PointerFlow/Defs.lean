module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Thms
public import Silmaril.SSA.BasePreservation.ObservationRelay.Defs

/-! # Pointer and witness dependencies of base SSA code

Independent tests for **Neel Krishnaswami**'s *ssa-v2*, base S2.
See `NOTICES/KrishnaswamiSSA`. The tests inspect the code and ghost
assertions, never the rules used in a typing or equation proof. -/

@[expose] public section
namespace SSA.BasePreservation.PointerFlow
open Nom Ref SSA.Std Visibility

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

/-- At a fixed witness, if one offered heap has no pointer entering the
protected set, all alternatives share that property. -/
def Agrees (P : Assn (model N) Γ) : Prop :=
  ∀ γ D w v, Disjoint (supp (𝔸 := N) γ) D → w ∈ P.sat γ → v ∈ P.sat γ →
    NoIncoming D w → NoIncoming D v

/-- The continuation only uses the parameters selected by `σ`. They
introduce no new names. Keys are unrestricted, but stored pointers
must be self-pointers or point into the original parameters. -/
def Acquires (P : Assn (model N) (A :: Γ)) (σ : Subst Δ (A :: Γ)) : Prop :=
  ∀ (γ : (model N).env Γ) (a : (model N).ty A) w, w ∈ P.sat (γ, a) →
    supp (𝔸 := N) ((model N).substEnv σ (γ, a)) ⊆ supp γ ∧
      ∀ k v, w.val k = some (.name v) → k = v ∨ v ∈ supp γ

/-- Follow ordinary code, including both loop forms. An observation may
instead jump directly. At an inhale check only the projected inputs
of the body, so the witness itself may contain arbitrary names. -/
inductive Checked : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} → RTm (model N) Γ l i → Prop
  | stoup {Γ l} : Checked (.stoup (Γ := Γ) (L := l))
  | top {Γ l} : Checked (.top (Γ := Γ) (L := l))
  | abort {Γ l} (v : Tm sig .pure Γ .zero) : Checked (.abort (L := l) v)
  | fst {Γ l j k} {t : RTm (model N) Γ l (.lab (.prod j k))} : Checked t → Checked (.fst t)
  | snd {Γ l j k} {t : RTm (model N) Γ l (.lab (.prod j k))} : Checked t → Checked (.snd t)
  | pair {Γ l j k} {t : RTm (model N) Γ l (.lab j)} {u : RTm (model N) Γ l (.lab k)} :
      Checked t → Checked u → Checked (.pair t u)
  | fix {Γ l j k} {t : RTm (model N) Γ l (.lab j)} {u : RTm (model N) Γ (.prod j k) (.lab k)} :
      Checked t → Checked u → Checked (.fix t u)
  | slet {Γ l j i} {t : RTm (model N) Γ l (.lab j)} {u : RTm (model N) Γ j i} :
      Checked t → Checked u → Checked (.slet t u)
  | lam {Γ l A} {r : RTm (model N) (A :: Γ) l .reg} : Checked r → Checked (.lam r)
  | app {Γ l A} {t : RTm (model N) Γ l (.lab (.arr A))} (v : Tm sig .pure Γ A) : Checked t → Checked (.app t v)
  | op {Γ l} (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) {r : RTm (model N) (sig.etrg f :: Γ) l .reg} :
      Checked r → Checked (.op f v r)
  | let_ {Γ l A} (v : Tm sig .pure Γ A) {r : RTm (model N) (A :: Γ) l .reg} : Checked r → Checked (.let_ v r)
  | letpair {Γ l A B} (v : Tm sig .pure Γ (.prod A B)) {r : RTm (model N) (B :: A :: Γ) l .reg} :
      Checked r → Checked (.letpair v r)
  | case {Γ l A B} (v : Tm sig .pure Γ (.sum A B)) {r : RTm (model N) (A :: Γ) l .reg}
      {t : RTm (model N) (B :: Γ) l .reg} : Checked r → Checked t → Checked (.case v r t)
  | new {Γ l} {r : RTm (model N) (Escape.Addr :: Γ) l .reg} : Checked r → Checked (.new r)
  | exhale {Γ l A} (P : Assn (model N) (A :: Γ)) {r : RTm (model N) (A :: Γ) l .reg} :
      Checked r → Checked (.exhale A P r)
  | observe {Γ l A} {P : Assn (model N) (A :: Γ)} {r : RTm (model N) (A :: Γ) l .reg} :
      Agrees P ∨ ProtectedNames.Jump r → Checked r → Checked (.observe A P r)
  | acquire {Γ Δ l A} {P : Assn (model N) (A :: Γ)} (σ : Subst Δ (A :: Γ)) {r : RTm (model N) Δ l .reg} :
      Acquires P σ → Checked r → Checked (.inhale A P (r.subst σ))

/-- Check only replacement sites. The two callers and the producer typing
are transported by induction. Existing supported subderivations can be reused. -/
def Passes (s : Escape.Site N) : Prop :=
  (∀ γ, (s.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden s.Q γ) ∧
    (Checked s.c ∨ ∃ v, ChangeExits.Edit s.c v ∧ Checked (ObservationRelay.relay false v))

abbrev WithSites (j : Escape.Site.J N) := ProtectedNames.WithSites Passes j

end SSA.BasePreservation.PointerFlow
