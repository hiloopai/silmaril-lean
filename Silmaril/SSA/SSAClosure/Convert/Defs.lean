module

public import Silmaril.SSA.SSAClosure.Defs
public import Silmaril.SSA.Krishnaswami.Complete.Inst.Thms
public import Silmaril.SSA.SSAOrdinary.Regions.Thms

/-! # Compile typed continuations to a first-order tail loop and erase to ordinary SSA -/

@[expose] public section

namespace SSA.Closure

open Schema

variable {S : Sig} {Γ : Ctx S}

/-- Materialize the entire declared free context, in binder order. -/
def capture : (E : Ctx S) → Ren E Γ → Ord.Val S Γ (frame E)
  | [], _ => .unit
  | _ :: E, ρ => .pair (capture E (Ren.wk.comp ρ)) (.var (ρ .z))

/-- Relocate every free variable to its field in the packet. -/
def unpack : (E : Ctx S) → Tm S .pure Γ (frame E) → Subst E Γ
  | [], _ => fun _ x => nomatch x
  | _ :: E, v => (unpack E v.pr₁).cons v.pr₂

variable {M : Schema} {R : M.T}

/-- Return a result, or request the next call. A label literal becomes a
pure constructor applied to a product of the selected variables. -/
def Body.step : {Γ : Ctx M.sig} → Body M R Γ → Tm M.sig .imp Γ (.sum R (M.packet M.sites))
  | _, .ret v => (Tm.inl v.tm).up
  | _, .call (k := k) f v => (Tm.inr (Tm.pop (S := M.sig) (Op.request k) (.pair f.tm v.tm))).up
  | _, .abort v => .abort v.tm.up
  | _, .label i ρ b => .let_ (Tm.pop (S := M.sig) (Op.save i) (capture _ ρ).tm).up b.step
  | _, .let_ v b => .let_ v.tm.up b.step
  | _, .pop p v b => .let_ (Tm.pop (S := M.sig) (Op.user p) v.tm).up b.step
  | _, .eop f v b => .let_ (.eop f v.tm.up) b.step
  | _, .letpair v b => .letpair v.tm.up b.step
  | _, .case v l r => .case v.tm.up l.step r.step

/-- Syntactic packet for a statically known code position. -/
def inject {Δ : Ctx M.sig} {k : M.Kind} {E : List M.T} :
    {s : List (M.Kind × List M.T)} → At s (k, E) →
    Tm M.sig .pure Δ (.prod (frame E) (M.arg k)) → Tm M.sig .pure Δ (M.packet s)
  | _, .here, p => .inl p
  | _, .there i, p => .inr (inject i p)

/-- Test the tag and run the selected body with only its packet in scope.
The final arm eliminates the empty sum. No body is a primitive operation. -/
def dispatch : (s : List (M.Kind × List M.T)) →
    (∀ {k E}, At s (k, E) → Body M R (M.arg k :: E)) →
    {Δ : Ctx M.sig} → Tm M.sig .imp (M.packet s :: Δ) (.sum R (M.packet M.sites))
  | [], _, _ => .abort (.var .z)
  | (k, E) :: s, b, _ => .case (.var .z)
    ((b .here).step.subst (unpack (M.arg k :: E) (.var .z)))
    (dispatch s (fun i => b (.there i)))

namespace Program

variable {Γ : Ctx M.sig} (P : Program M Γ R)

/-- The distinguished entry runs once. Later transfers iterate the
dispatcher, independently of the dynamic caller's locals. -/
def term : Tm M.sig .imp Γ R :=
  .case P.main.step (.var .z) (.iter (.var .z) (dispatch M.sites P.block))

def lexical : Rgn M.sig Γ [R] := .let_ P.term (.br .z (.var .z))

def strict : Ord.SRgn M.sig Γ [R] := (Sharing.normalize P.lexical).ssa

/-- Typed ordinary blocks with minimal uses and exact jump labels. -/
noncomputable def ordinary : Ord.Prog P.strict.blocksIface := P.strict.blocks

end Program

end SSA.Closure
