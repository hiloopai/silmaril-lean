module

public import Silmaril.Logic.Lem.NameRestriction.Defs

/-! # Name restrictions on the installed arrow of a plain numeric family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Names
open NameRestriction (Table Allowed head? FamilyTail FamilySafe FamilyOK InstallOK)
open Elaboration (Scope Key Check World Namespace Publication reject)

variable {n k m : Nat}

/-- No size evaluation can change a nominal head. A bare type
parameter can specialize to *any* restricted type. -/
def subject (a : Ty n k) (key : Key) : Bool :=
  match a with
  | .named c .. => c.modulePath ++ [c.name] == key
  | .param _ => true
  | _ => false

theorem subject_of_head {a : Ty n k} {ν : Assignment k} {τ : Fin n → Core.Ty m} {key : Key}
    (h : head? ((a.erase ν).subst τ) = some key) : subject a key := by
  cases a <;> simp_all [subject, head?, Ty.erase, Core.Ty.subst, Core.Ty.specialize]

def tail : Nat → (e : Surface.Expr) → Check (PLift (FamilyTail e.val))
  | 0, e => reject e.span "name check depth exhausted"
  | fuel+1, ⟨sp, e⟩ => match e with
    | .ident p => .ok ⟨.name p⟩
    | .lit v => .ok ⟨.lit v⟩
    | .lengthVar x => .ok ⟨.size x⟩
    | .paren u => do return ⟨.paren (← tail fuel u).down⟩
    | .block u => do return ⟨.block (← tail fuel u).down⟩
    | .typed u _ => do return ⟨.typed (← tail fuel u).down⟩
    | .access u .. => do return ⟨.access (← tail fuel u).down⟩
    | .app f x => do return ⟨.app (← tail fuel f).down (← tail fuel x).down⟩
    | .ite c t f => do return ⟨.ite (← tail fuel c).down (← tail fuel t).down (← tail fuel f).down⟩
    | .vector xs => do
      let all ← Elaboration.gather fun i => tail fuel (xs.get i)
      return ⟨.vector fun i => (all i).down⟩
    | _ => reject sp "cannot check restricted variable names in this numeric body"

/-- The installed domains account for unused binders and for type
abbreviations already expanded in the original declaration scope. -/
def binders (rs : Table) (ns : Namespace) : Nat → (a : Ty n k) → (e : Surface.Expr) →
    Check (PLift (∀ ν m (τ : Fin n → Core.Ty m), FamilySafe rs ns ((a.erase ν).subst τ) e.val))
  | 0, _, e => reject e.span "name check depth exhausted"
  | fuel+1, .arr a b, ⟨_, .lambda (p :: ps) body⟩ =>
    match spell : Elaboration.simple p with
    | none => reject p.span "expected a simple numeric binder under name restrictions"
    | some (x, _) =>
      if free : ns.constructorAt [x.val] = none then
        if ok : ∀ r ∈ rs, subject a r.1 → r.2.Admits x.val then do
          let more ← binders rs ns fuel b (Elaboration.curry ps body)
          return ⟨fun ν m τ => .lam spell free
            (fun r mem eq => ok r mem (subject_of_head eq)) (more.down ν m τ)⟩
        else reject x.span s!"variable name {x.val} is restricted at a numeric family domain"
      else reject x.span "constructor pattern under numeric name restrictions"
  | fuel+1, _, e => do
    let h ← tail (fuel+1) e
    return ⟨fun _ _ _ => .tail h.down⟩

/-- Use the world produced by this exact job. A dictionary or
another publication would invalidate the source/domain alignment. -/
def installed (rs : Table) (fuel : Nat) (s : Scope) (d : Surface.Decl) (p : Publication) (v : World) :
    Check (PLift (InstallOK rs s d.val p v)) :=
  let unsupported : Surface.Diagnostic := ⟨d.span, "cannot check restricted variable names in an adapted declaration"⟩
  match d.val with
  | .value (.plain ts b) =>
    match shape : Elaboration.bindingRhs b with
    | none => .error unsupported
    | some (x, rhs) =>
      let key := s.key x.val
      if ok : p = {families := [x.val]} ∧ v.lookup key = none ∧
          Elaboration.Shape.familyNotes v.rules v.notes key = [] then
        match found : v.familyAt key with
        | none => .error unsupported
        | some f => do
          let some ⟨ν, hv⟩ := witness? f.scheme.ranges | reject d.span "uninhabited numeric name profile"
          let safe ← binders rs s.visible fuel f.scheme.body rhs
          let proof : FamilyOK rs s.visible rhs f.profile := ⟨⟨ν, hv⟩, fun u _ => safe.down u⟩
          return ⟨.inr ⟨ts, b, x, rhs, f, rfl, shape, ok.1, ok.2.1, found, ok.2.2, proof⟩⟩
      else .error unsupported
  | _ => .error unsupported

end Silmaril.Logic.Lem.Numeric.Adapter.Names
