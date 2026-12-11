module

public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # The exact installation step of a recursive search -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search
open Elaboration

/-- A position in the typed schedule. In particular, the predecessor
world and lexical scope must come from the *same* installation. -/
structure Site (v : World) where
  scope : Scope
  decl : Surface.Decl
  pub : Publication
  before : World
  suffix : Extension before v

namespace Site
variable {v : World} {t : Surface.Target}

def job (x : Site v) := Job.install x.scope x.decl x.pub

def inCode {w js z : _} (x : Site v) (after : Extension z v) (c : Code w js z) : Prop :=
  match (generalizing := true) c with
  | .done _ => False
  | .install (s := s) (d := d) (p := p) i _ rest =>
    x = ⟨s, d, p, _, (i.extension.comp rest.extension).comp after⟩ ∨ x.inCode after rest
  | .defn _ _ _ _ rest | .claim _ rest => x.inCode after rest

def inFiles {reg w fs out v : _} (x : Site v) (f : Files t reg w fs out v) : Prop :=
  match (generalizing := true) f with
  | .nil .. => False
  | .cons a rest => x.inCode rest.extension a.code ∨ x.inFiles rest

def code? {w js z : _} (name : Elaboration.Key) (after : Extension z v) (c : Code w js z) :
    Option {x : Site v // x.inCode after c ∧ x.job ∈ js} :=
  match w, js, z, c, after with
  | _, _, _, .done _, _ => none
  | _, _, _, .install (s := s) (d := d) (p := p) i _ rest, after =>
    if p.values.any (fun k => s.key k == name) then
      some ⟨⟨s, d, p, _, (i.extension.comp rest.extension).comp after⟩, .inl rfl, .head _⟩
    else (code? name after rest).map fun ⟨x, h, hj⟩ => ⟨x, .inr h, .tail _ hj⟩
  | _, _, _, .defn _ _ _ _ rest, after | _, _, _, .claim _ rest, after =>
    (code? name after rest).map fun ⟨x, h, hj⟩ => ⟨x, h, .tail _ hj⟩

def find? {reg w fs out v : _} (name : Elaboration.Key) (f : Files t reg w fs out v) :
    Option {x : Site v // x.inFiles f ∧ x.job ∈ f.jobs} :=
  match (generalizing := true) f with
  | .nil .. => none
  | .cons a rest =>
    if name.head? == some a.name then
      (code? name rest.extension a.code).map fun ⟨x, h, hj⟩ => ⟨x, .inl h, List.mem_append_left _ hj⟩
    else (find? name rest).map fun ⟨x, h, hj⟩ => ⟨x, .inr h, List.mem_append_right _ hj⟩

end Site
end Silmaril.Logic.Lem.Recursion.Spine.Search
