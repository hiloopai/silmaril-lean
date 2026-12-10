module

public import Silmaril.Logic.Lem.ToIsabelle.Institution

@[expose] public section

/-! # Nonrecursive declarations as Isabelle/HOL definition equations -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core

variable {T : Core.TypeModel} {F G : Fragment} {n d k : Nat} {Γ : Ctx n d} {a : Ty n} {L : Frame F n}

/-- Reserve a name at slot zero. Previously linked terms start one slot later. -/
def Frame.prepend (L : Frame F n) (r : Ref F n) (hr : atoms r.type ⊆ L.types) : Frame F n :=
  ⟨⟨L.types, r.type :: L.layout.slots, List.forall_mem_cons.mpr ⟨hr, L.layout.covers⟩⟩,
    ⟨r :: L.binding.refs, by rw [List.map_cons, L.binding.types]⟩⟩

theorem Frame.Fits.prepend {t : Term F Γ a} (h : L.Fits k t)
    (r : Ref F n) (hr : atoms r.type ⊆ L.types) : (L.prepend r hr).Fits (k + 1) t where
  locals := h.locals
  body := h.body
  globals j r' hj := by
    have e : k + 1 + j = (k + j) + 1 := by omega
    rw [e]
    exact h.globals j r' hj

theorem Frame.Fits.global (r : Ref F n) (e : r.type = a)
    (h : L.binding.refs[k]? = some r) : L.Fits k (r.term (Γ := Fin.elim0) e) := by
  cases e
  refine ⟨fun i => i.elim0, by simp [Ref.term, Lem.ToHOL.domains], ?_⟩
  intro j s hj; cases j <;> simp [Ref.term, Lem.ToHOL.refs] at hj; exact hj ▸ h

/-- A target definition body has no local variables. Read its value out
of checked target syntax, then transport to the primitive table's carrier. -/
noncomputable def value (N : Table T F) (t : Term F (Fin.elim0 : Ctx n 0) a)
    (δ : TyEnv n) : Native T δ a :=
  let M := (frame t).model (decodeTable N) δ
  let ρ := HOLLight.Carrier.assignment.{0} []
  let ν : HOLLight.FreeEnv M ρ := fun _ A => Classical.choice (HOLLight.Value M ρ A).property
  nativeEquiv T δ a ((encode T δ ρ (fits t).result).symm
    ((fits t).checked.denote M ρ ν HOLLight.BoundEnv.empty))

/-- Install the new values simultaneously. The bodies only see the old table. -/
noncomputable def extend (defs : Definitions F G) (N : Table T F) : Table T (F.sum G) :=
  fun s => Sum.elim (N s) (fun c => value N (defs s c))

namespace Declaration

variable (defs : Definitions F G) (s : Scheme) (c : G.Const s)

/-- Resolve the new declaration at its own type parameters. -/
def name : Ref (F.sum G) s.arity := ⟨s, .inr c, Ty.param⟩

theorem name_type : (name (F := F) s c).type = s.body := s.body.subst_id

def lhs : Term (F.sum G) Fin.elim0 s.body :=
  (name s c).term (name_type s c)

def rhs : Term (F.sum G) Fin.elim0 s.body :=
  (defs s c).map Hom.left

theorem name_covered : atoms (name (F := F) s c).type ⊆ (frame (rhs defs s c)).types := by
  rw [name_type]
  exact (fits (rhs defs s c)).result

def view : Frame (F.sum G) s.arity :=
  (frame (rhs defs s c)).prepend (name s c) (name_covered defs s c)

theorem rhs_fits : (view defs s c).Fits 1 (rhs defs s c) :=
  (fits (rhs defs s c)).prepend _ _

theorem lhs_fits : (view defs s c).Fits 0 (lhs s c) :=
  Frame.Fits.global _ (name_type s c) rfl

/-- `Trueprop (name = rhs)` with both sides linked in the same signature. -/
def equation : Judgment (F.sum G) :=
  let e := (lhs_fits defs s c).equation (rhs_fits defs s c)
  ⟨s.arity, view defs s c, e.val, e.property⟩

end Declaration

/-- All named equations of the batch, each at its own specialization. -/
def equations (defs : Definitions F G) : Set (Judgment (F.sum G)) :=
  {q | ∃ s c, Declaration.equation defs s c = q}

end Silmaril.Logic.Lem.ToIsabelle
