module

public import Silmaril.Logic.Lem.Reconstruction.Defs

/-! # Erase intrinsic terms and declaration evidence at their original scopes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Core Elaboration

def eraseMatrix {w ns e} : ClaimBody w ns e → Matrix w.frag
  | .concrete t => .concrete t.term.erase
  | .schema ls ds src _ t => .schema ls ds src t.term.erase

def eraseCode {w jobs v} : Code w jobs v → Script w jobs v
  | .done w => .done w
  | .defn sig t _ _ rest => .defn sig t.term.erase (eraseCode rest)
  | .install i _ rest => .install i.extension (eraseCode rest)
  | .claim c rest => .claim (eraseMatrix c) (eraseCode rest)

def eraseFile {t reg w f v} (a : TypedFile t reg w f v) : File w v :=
  ⟨a.name, a.finalScope, a.jobs, eraseCode a.code⟩

def eraseFiles {t reg w fs out v} : Files t reg w fs out v → Chain reg w fs out v
  | .nil reg w => .nil reg w
  | .cons first tail => .cons (eraseFile first) (eraseFiles tail)

/-- Inspect ordered installations, equations and assertions before intrinsic recovery. -/
def Chain.jobs {reg w fs out v} : Chain reg w fs out v → List Job
  | .nil .. => []
  | .cons a tail => a.jobs ++ tail.jobs

def Chain.append {reg mid out w u v xs ys}
    (head : Chain reg w xs mid u) (tail : Chain mid u ys out v) : Chain reg w (xs ++ ys) out v :=
  match head with
  | .nil .. => tail
  | .cons a more => .cons a (more.append tail)

end Silmaril.Logic.Lem.Reconstruction
