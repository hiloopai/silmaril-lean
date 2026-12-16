module

/-! # Names of C struct and union declarations -/

@[expose] public section
namespace Silmaril

universe u v

namespace CName

/-- Whether the source declares a tag. A typedef alone does not settle this. -/
inductive Tag where
  | unknown
  | anonymous
  | named (spelling : String)
  deriving DecidableEq, Repr

/-- Bare C identifiers, without a keyword, namespace or declarator.
A missing typedef means no typedef was recorded. -/
inductive Decl where
  | struct (tag : Tag) (typedef? : Option String)
  | union (tag : Tag) (typedef? : Option String)
  deriving DecidableEq, Repr

def Decl.tag : Decl → Tag
  | .struct t _ | .union t _ => t

def Decl.typedef? : Decl → Option String
  | .struct _ n | .union _ n => n

end CName

/-- Explicit C metadata on a carrier type or a particular family descriptor. -/
class HasCName {X : Sort u} (x : X) where
  decl : CName.Decl

abbrev cNameOf {X : Sort u} (x : X) [HasCName x] : CName.Decl := HasCName.decl x

/-- Only a declared association requires the same kind, tag and typedef.
This does not transport names or identify the two representations. -/
class CName.Agrees (T : Type u) {Fam : Sort v} (F : Fam) [HasCName T] [HasCName F] : Prop where
  eq : cNameOf T = cNameOf F

end Silmaril
