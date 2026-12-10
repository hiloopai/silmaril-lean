module

public import Silmaril.Calculi.ForspSyntax.Defs
public import Silmaril.Calculi.ForspLisp.Program

/-! # Forsp source of the fixed Lisp interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp.Host

/-- Stack input (top first) is a Lisp machine state and a natural number.
The outer parentheses delimit the file's computation. -/
def source : String := "
((
  $self ':final hasTag
    ($s $tmp ^s)
    ($s ':zero hasTag
      ($tmp ^s)
      (pred ^s ':eval hasTag
        (unpack view ':literal hasTag
          (unpack $arg $env ^arg datum mkRet ^self self)
          (':quote hasTag
            (unpack $arg $env ^arg datum mkRet ^self self)
            (':var hasTag
              (unpack lookup ':ok hasTag
                (unpack mkRet ^self self)
                (unpack $arg $k ^arg mkError ^self self)
              choose $selected selected)
              (':lam hasTag
                (unpack closure mkRet ^self self)
                (':branch hasTag
                  (unpack $test $yes $no $env ^env ^no ^yes mkBranch ^env ^test mkEval ^self self)
                  (':app hasTag
                    (unpack $f $args $env ^env ^args mkCall ^env ^f mkEval ^self self)
                    ($tmp $env $k '#badForm mkError ^self self)
                  choose $selected selected)
                choose $selected selected)
              choose $selected selected)
            choose $selected selected)
          choose $selected selected)
        choose $selected selected)
        (':ret hasTag
          (unpack ':halt hasTag
            ($tmp mkDone ^self self)
            (':branch hasTag
              (unpack $yes $no $env $k truth ':yes hasTag
                ($tmp ^k ^env ^yes mkEval ^self self)
                ($tmp ^k ^env ^no mkEval ^self self)
              choose $selected selected)
              (':call hasTag
                (unpack $args $env $k $f ^k ^env '#values ^args ^f mkArgs ^self self)
                (unpack $f $args $vals $env $k $arg
                 ^k ^env ^vals ^arg cons ^args ^f mkArgs ^self self)
              choose $selected selected)
            choose $selected selected)
          choose $selected selected)
          (unpack ':empty hasTag
            ($tmp ':closure hasTag
              ($f $vals $env ^vals ':single hasTag
                (unpack $arg ^f unpack unpack $body $param $recName
                 ^f ^recName bind ^arg ^param bind ^body mkEval ^self self)
                ($tmp $k '#arity mkError ^self self)
              choose $selected selected)
              (':builtin hasTag
                (unpack $f $vals $env ^vals reverse ^f invoke ':ok hasTag
                  (unpack mkRet ^self self)
                  (unpack $arg $k ^arg mkError ^self self)
                choose $selected selected)
                ($tmp $vals $env $k '#notCallable mkError ^self self)
              choose $selected selected)
            choose $selected selected)
            (unpack $arg $args $f $vals $env
             ^env ^vals ^args ^f mkCollect ^env ^arg mkEval ^self self)
          choose $selected selected)
        choose $selected selected)
      choose $selected selected)
    choose $selected selected)
  choose $selected selected
) $self ^self self)"

/-- The alphabet of this program. Unrecognized tokens become inert guest symbols. -/
def scalar : String → Name ⊕ Cell
  | "quote" => .inl .quote
  | "self" => .inl .self
  | "selected" => .inl .selected
  | "push" => .inl (.prim .push)
  | "pop" => .inl (.prim .pop)
  | "hasTag" => .inl (.prim .hasTag)
  | "choose" => .inl (.prim .choose)
  | "unpack" => .inl (.prim (.word .unpack))
  | "view" => .inl (.prim (.word .view))
  | "datum" => .inl (.prim (.word .datum))
  | "closure" => .inl (.prim (.word .closure))
  | "lookup" => .inl (.prim (.word .lookup))
  | "invoke" => .inl (.prim (.word .invoke))
  | "bind" => .inl (.prim (.word .bind))
  | "cons" => .inl (.prim (.word .cons))
  | "reverse" => .inl (.prim (.word .reverse))
  | "truth" => .inl (.prim (.word .truth))
  | "pred" => .inl (.prim (.word .pred))
  | "mkEval" => .inl (.prim (.word .mkEval))
  | "mkRet" => .inl (.prim (.word .mkRet))
  | "mkArgs" => .inl (.prim (.word .mkArgs))
  | "mkDone" => .inl (.prim (.word .mkDone))
  | "mkError" => .inl (.prim (.word .mkError))
  | "mkBranch" => .inl (.prim (.word .mkBranch))
  | "mkCall" => .inl (.prim (.word .mkCall))
  | "mkCollect" => .inl (.prim (.word .mkCollect))
  | "tmp" => .inl (.var .tmp)
  | "s" => .inl (.var .s)
  | "env" => .inl (.var .env)
  | "k" => .inl (.var .k)
  | "f" => .inl (.var .f)
  | "arg" => .inl (.var .arg)
  | "args" => .inl (.var .args)
  | "vals" => .inl (.var .vals)
  | "test" => .inl (.var .test)
  | "yes" => .inl (.var .yes)
  | "no" => .inl (.var .no)
  | "body" => .inl (.var .body)
  | "param" => .inl (.var .param)
  | "recName" => .inl (.var .recName)
  | ":final" => .inr (.label .final)
  | ":zero" => .inr (.label .zero)
  | ":eval" => .inr (.label .eval)
  | ":ret" => .inr (.label .ret)
  | ":literal" => .inr (.label .literal)
  | ":quote" => .inr (.label .quote)
  | ":var" => .inr (.label .var)
  | ":lam" => .inr (.label .lam)
  | ":branch" => .inr (.label .branch)
  | ":app" => .inr (.label .app)
  | ":ok" => .inr (.label .ok)
  | ":halt" => .inr (.label .halt)
  | ":call" => .inr (.label .call)
  | ":yes" => .inr (.label .yes)
  | ":empty" => .inr (.label .empty)
  | ":closure" => .inr (.label .closure)
  | ":single" => .inr (.label .single)
  | ":builtin" => .inr (.label .builtin)
  | "#badForm" => .inr (.fault .badForm)
  | "#arity" => .inr (.fault .arity)
  | "#notCallable" => .inr (.fault .notCallable)
  | "#values" => .inr (.vals [])
  | s => .inr (.expr (.sym s))

def alphabet : ForspSyntax.Alphabet Name Cell := ⟨.quote, scalar, scalar⟩

def readSource : Except ForspSyntax.ReadError (List Obj) :=
  ForspSyntax.readText {} alphabet source

end Silmaril.Calculi.ForspLisp.Host
