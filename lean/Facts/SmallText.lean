import Facts.Small
import Facts.Source

/-!
# A small program as text

For people only: what the search has found, in short lines. `#3` is the thing at the place with the number 3.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact

/-- The text of a String. -/
def showText (t : Text) : String := s!"\"{Source.toText t.units}\""

/-- A value without parts. -/
def showValue : Val sorts → String
  | .undefined => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .str t => showText t
  | .num _ => "a Number"
  | .obj r => s!"the object at {r}"
  | .sym r => s!"the Symbol at {r}"
  | _ => "another value"

mutual
def Form.show : Form → String
  | .exactly v => showValue v.val
  | .text most => s!"a String of at most {most}"
  | .number => "a Number"
  | .any => "anything"
  | .object fs => "{" ++ String.intercalate ", " (showParts fs) ++ "}"
  | .list fs => "[" ++ String.intercalate ", " (showForms fs) ++ "]"
def showParts : List (Text × Form) → List String
  | [] => []
  | (s, f) :: fs => s!"{Source.toText s.units}: {f.show}" :: showParts fs
def showForms : List Form → List String
  | [] => []
  | f :: fs => f.show :: showForms fs
end

mutual
def showAtom : Atom → String
  | .at i => s!"#{i}"
  | .text us => s!"\"{Source.toText us}\""
  | .int n | .num n => toString n
  | .bool b => toString b
  | .app op args => s!"({(reprStr op).replace "Facts.Op." ""}{showAtoms args})"
def showAtoms : Atoms → String
  | .nil => ""
  | .cons a as => s!" {showAtom a}{showAtoms as}"
end

mutual
def Arg.show : Arg → String
  | .atom a => showAtom a
  | .const v => showValue v
  | .object ps => "{" ++ String.intercalate ", " (showArgParts ps) ++ "}"
  | .list es => "[" ++ String.intercalate ", " (showArgs es) ++ "]"
def showArgParts : List (Text × Arg) → List String
  | [] => []
  | (s, a) :: ps => s!"{Source.toText s.units}: {a.show}" :: showArgParts ps
def showArgs : List Arg → List String
  | [] => []
  | a :: as => a.show :: showArgs as
end

mutual
/-- The lines of a program, behind `pad`. -/
def Prog.show (pad : String) : Prog → String
  | .give outs => s!"{pad}give {String.intercalate ", " (showArgs outs)}\n"
  | .ask op args yes .nothing => s!"{pad}when {showAtom (.app op args)}\n{yes.show pad}"
  | .ask op args yes no => s!"{pad}if {showAtom (.app op args)}\n{yes.show (pad ++ "  ")}{pad}else\n{no.show (pad ++ "  ")}"
  | .call i args depth rest => s!"{pad}call {i} with {String.intercalate ", " (showArgs args)}, above {depth} contexts\n{rest.show pad}"
  | .nothing => s!"{pad}nothing is known\n"
def Cases.show (pad : String) : Cases → String
  | .none => ""
  | .case fs prog .none => s!"{pad}for {String.intercalate ", " (showForms fs)}\n{prog.show pad}"
  | .case fs prog more => s!"{pad}for {String.intercalate ", " (showForms fs)}\n{prog.show (pad ++ "  ")}{more.show pad}"
end

/-- All pieces, each with its number. -/
def showCode (code : List Part) : String := String.join (code.zipIdx.map fun (part, i) => s!"piece {i}, with at most {part.height} contexts\n{part.cases.show "  "}")

end Facts.Pieces
