module

public import Silmaril.SSA.CalculusInstitution.ModelReduct
public import Silmaril.SSA.CalculusInstitution.Inlined
public import Silmaril.SSA.CalculusInstitution.Translations

/-! # Equation satisfaction is invariant under changes of effect representation -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe w v u i d

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {H : Type i} {K : H → IndexedElgotFreyd.{w} V} {S : Sig} {ε : Eff}

namespace ModelIso

variable {I J : Model K S} (e : ModelIso I J)
include e

theorem direct_iff {Γ : Ctx S} {A : S.Ty} (a b : Tm S ε Γ A) :
    J.interp.interp a = J.interp.interp b ↔ I.interp.interp a = I.interp.interp b := by
  rw [← e.primitives]
  exact (eq_iff_of_heq (I.interp.map_interp e.equiv e.map_iter a)
    (I.interp.map_interp e.equiv e.map_iter b)).trans ⟨e.equiv.fwd_injective, congrArg e.equiv.fwd⟩

theorem pure_iff {Γ : Ctx S} {A : S.Ty} (a b : Tm S .pure Γ A) :
    J.interp.interpP a = J.interp.interpP b ↔ I.interp.interpP a = I.interp.interpP b := by
  rw [← e.primitives]
  exact eq_iff_of_heq (I.interp.map_interpP e.equiv a) (I.interp.map_interpP e.equiv b)

theorem mapL_injective {X l : V} (P : S.CTy) :
    Function.Injective (I.interp.mapL e.equiv (X := X) (l := l) P) := by
  cases P <;> exact fun _ _ h => e.equiv.fwd_injective h

theorem label_iff {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (a b : LTm S Γ L P) :
    J.interp.interpL a = J.interp.interpL b ↔ I.interp.interpL a = I.interp.interpL b := by
  rw [← e.primitives]
  exact (eq_iff_of_heq (I.interp.map_interpL e.equiv e.map_iter a)
    (I.interp.map_interpL e.equiv e.map_iter b)).trans (e.mapL_injective P).eq_iff

/-- Restrict the isomorphism together with the two models before testing equality. -/
theorem sat_iter (p : Sentence (direct ε) S) :
    (((iter ε).withIsos K).room S).Sat J p ↔ (((iter ε).withIsos K).room S).Sat I p :=
  (e.restrict p.link).direct_iff p.equation.lhs p.equation.rhs

theorem sat_pure (p : Sentence (direct .pure) S) :
    ((pure.withIsos K).room S).Sat J p ↔ ((pure.withIsos K).room S).Sat I p :=
  (e.restrict p.link).pure_iff p.equation.lhs p.equation.rhs

theorem sat_lab (p : Sentence labels S) :
    ((lab.withIsos K).room S).Sat J p ↔ ((lab.withIsos K).room S).Sat I p :=
  (e.restrict p.link).label_iff p.equation.lhs p.equation.rhs

theorem sat_region (p : Sentence regions S) :
    ((lexical.withIsos K).room S).Sat J p ↔ ((lexical.withIsos K).room S).Sat I p :=
  e.sat_lab (p.translate regionToLabel.equation)

theorem sat_strict (p : Sentence strict S) :
    ((strictRegion.withIsos K).room S).Sat J p ↔ ((strictRegion.withIsos K).room S).Sat I p :=
  e.sat_region (p.translate strictToRegion.equation)

theorem sat_anf (p : Sentence anf S) :
    ((anfRegion.withIsos K).room S).Sat J p ↔ ((anfRegion.withIsos K).room S).Sat I p :=
  e.sat_region (p.translate anfToRegion.equation)

theorem sat_program (p : Sentence ordinary S) :
    ((program.withIsos K).room S).Sat J p ↔ ((program.withIsos K).room S).Sat I p :=
  e.sat_region (p.translate programToRegion.equation)

end ModelIso

variable (K)

/-- A lowering retains the whole model groupoid, including each effect isomorphism. -/
def lowerIsos {L L' : Language.{1, 0, 0} Sig} (a : Lowering L L') (F : Fragment.{w, v, u, d} L') :
    Inst.CoHom ((a.inherited F).withIsos K).inst (F.withIsos K).inst :=
  Semantics.comorphism _ _ a.equation (𝟙 _) (fun _ _ _ => Iff.rfl)

def CIsos (ε : Eff) : Inst.CoHom ((iter ε).withIsos K).inst (lab.withIsos K).inst :=
  Semantics.comorphism _ _ toLabel (𝟙 _)
    (fun S M e => holds_C (world K) ε S ⟨⟨M.bg, M.interp⟩⟩ e)

def DIsos : Inst.CoHom (lab.withIsos K).inst ((iter .imp).withIsos K).inst :=
  Semantics.comorphism _ _ toDirect (𝟙 _)
    (fun S M e => holds_D (world K) S ⟨⟨M.bg, M.interp⟩⟩ e)

/-- The same groupoids also support equations without explicit links. -/
def iterClassicIsos (ε : Eff) : ClassicInstitution Sig :=
  (Inlined.iterAction ε).classic ((iter ε).withIsos K)
    (fun _ p M => sat_inlineIter (world K) p ⟨⟨M.bg, M.interp⟩⟩)

def pureClassicIsos : ClassicInstitution Sig :=
  (Inlined.iterAction .pure).classic (pure.withIsos K)
    (fun _ p M => sat_inlinePure (world K) p ⟨⟨M.bg, M.interp⟩⟩)

def labClassicIsos : ClassicInstitution Sig :=
  Inlined.labAction.classic (lab.withIsos K)
    (fun _ p M => sat_inlineLab (world K) p ⟨⟨M.bg, M.interp⟩⟩)

end Silmaril.SSA.CalculusInstitution.Freyd
