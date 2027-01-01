import Facts.Values

/-!
# Primitives that pass unknowns on as they are

Each of these reads its arguments and the store at most, or makes one new value, and `prim` proves by cases that it follows (spec 020 FR8).
-/

namespace Facts.Prims

open Ecma Ecma.Machine

variable {M : Model}

/-! ## Numbers -/

theorem abs : Follows (M := M) Prim.abs := by prim [Prim.abs]
theorem approximatePower : Follows (M := M) Prim.approximatePower := by prim [Prim.approximatePower]
theorem bitAnd : Follows (M := M) Prim.bitAnd := by prim [Prim.bitAnd]
theorem bitOr : Follows (M := M) Prim.bitOr := by prim [Prim.bitOr]
theorem bitXor : Follows (M := M) Prim.bitXor := by prim [Prim.bitXor]
theorem bitString32 : Follows (M := M) Prim.bitString32 := by prim [Prim.bitString32]
theorem clamp : Follows (M := M) Prim.clamp := by prim [Prim.clamp]
theorem closestDigits : Follows (M := M) Prim.closestDigits := by prim [Prim.closestDigits]
theorem complement32 : Follows (M := M) Prim.complement32 := by prim [Prim.complement32]
theorem convert : Follows (M := M) Prim.convert := by prim [Prim.convert]
theorem div : Follows (M := M) Prim.div := by prim [Prim.div]
theorem integral : Follows (M := M) Prim.integral := by prim [Prim.integral]
theorem neg : Follows (M := M) Prim.neg := by prim [Prim.neg]
theorem numberOf : Follows (M := M) Prim.numberOf := by prim [Prim.numberOf]
theorem ofBitString32 : Follows (M := M) Prim.ofBitString32 := by prim [Prim.ofBitString32]
theorem pi : Follows (M := M) Prim.pi := by prim [Prim.pi]
theorem toExtendedMath : Follows (M := M) Prim.toExtendedMath := by prim [Prim.toExtendedMath]
theorem toMath : Follows (M := M) Prim.toMath := by prim [Prim.toMath]
theorem truncate : Follows (M := M) Prim.truncate := by prim [Prim.truncate]

/-! ## Dates -/

theorem dateTimeString : Follows (M := M) Prim.dateTimeString := by prim [Prim.dateTimeString]
theorem parseDate : Follows (M := M) Prim.parseDate := by prim [Prim.parseDate]
theorem yearOfTime : Follows (M := M) Prim.yearOfTime := by prim [Prim.yearOfTime]

/-! ## Lists -/

theorem byteCount : Follows (M := M) Prim.byteCount := by prim [Prim.byteCount]
theorem drop : Follows (M := M) Prim.drop := by prim [Prim.drop]
theorem first : Follows (M := M) Prim.first := by prim [Prim.first]
theorem integersFromTo : Follows (M := M) Prim.integersFromTo := by prim [Prim.integersFromTo]
theorem last : Follows (M := M) Prim.last := by prim [Prim.last]
theorem listLength : Follows (M := M) Prim.listLength := by prim [Prim.listLength]
theorem listOf : Follows (M := M) Prim.listOf := by prim [Prim.listOf]
theorem replicate : Follows (M := M) Prim.replicate := by prim [Prim.replicate]
theorem reverse : Follows (M := M) Prim.reverse := by prim [Prim.reverse]
theorem take : Follows (M := M) Prim.take := by prim [Prim.take]

/-! ## Strings and source text -/

theorem asciiLowercase : Follows (M := M) Prim.asciiLowercase := by prim [Prim.asciiLowercase]
theorem bytesOfBase64 : Follows (M := M) Prim.bytesOfBase64 := by prim [Prim.bytesOfBase64]
theorem codeUnitAt : Follows (M := M) Prim.codeUnitAt := by prim [Prim.codeUnitAt]
theorem escapedPattern : Follows (M := M) Prim.escapedPattern := by prim [Prim.escapedPattern]
theorem integerInRadix : Follows (M := M) Prim.integerInRadix := by prim [Prim.integerInRadix]
theorem leadingOnes : Follows (M := M) Prim.leadingOnes := by prim [Prim.leadingOnes]
theorem listSeparator : Follows (M := M) Prim.listSeparator := by prim [Prim.listSeparator]
theorem localeCompare : Follows (M := M) Prim.localeCompare := by prim [Prim.localeCompare]
theorem numericValue : Follows (M := M) Prim.numericValue := by prim [Prim.numericValue]
theorem radixDigitsEnd : Follows (M := M) Prim.radixDigitsEnd := by prim [Prim.radixDigitsEnd]
theorem radixString : Follows (M := M) Prim.radixString := by prim [Prim.radixString]
theorem replaceAll : Follows (M := M) Prim.replaceAll := by prim [Prim.replaceAll]
theorem stringLength : Follows (M := M) Prim.stringLength := by prim [Prim.stringLength]
theorem substring : Follows (M := M) Prim.substring := by prim [Prim.substring]
theorem substringFrom : Follows (M := M) Prim.substringFrom := by prim [Prim.substringFrom]
theorem trim : Follows (M := M) Prim.trim := by prim [Prim.trim]

/-! ## Parse Nodes -/

theorem childOf : Follows (M := M) Prim.childOf := by prim [Prim.childOf]
theorem covered : Follows (M := M) Prim.covered := by prim [Prim.covered]
theorem goalSymbol : Follows (M := M) Prim.goalSymbol := by prim [Prim.goalSymbol]

/-! ## Sets of characters -/

theorem allCodePoints : Follows (M := M) Prim.allCodePoints := by prim [Prim.allCodePoints]
theorem allCodeUnits : Follows (M := M) Prim.allCodeUnits := by prim [Prim.allCodeUnits]
theorem characterRange : Follows (M := M) Prim.characterRange := by prim [Prim.characterRange]
theorem charSetDifference : Follows (M := M) Prim.charSetDifference := by prim [Prim.charSetDifference]
theorem charSetIntersection : Follows (M := M) Prim.charSetIntersection := by prim [Prim.charSetIntersection]
theorem charSetUnion : Follows (M := M) Prim.charSetUnion := by prim [Prim.charSetUnion]
theorem onlyCharacter : Follows (M := M) Prim.onlyCharacter := by prim [Prim.onlyCharacter]
theorem simpleCaseFolding : Follows (M := M) Prim.simpleCaseFolding := by prim [Prim.simpleCaseFolding]
theorem singleCharacters : Follows (M := M) Prim.singleCharacters := by prim [Prim.singleCharacters]
theorem unfoldedCodePoints : Follows (M := M) Prim.unfoldedCodePoints := by prim [Prim.unfoldedCodePoints]

/-! ## Objects, Records and execution contexts -/

theorem agentRecord : Follows (M := M) Prim.agentRecord := by prim [Prim.agentRecord]
theorem newCodeContext : Follows (M := M) Prim.newCodeContext := by prim [Prim.newCodeContext]
theorem newContext : Follows (M := M) Prim.newContext := by prim [Prim.newContext]
theorem newPrivateName : Follows (M := M) Prim.newPrivateName := by prim [Prim.newPrivateName]
theorem newRecord : Follows (M := M) Prim.newRecord := by prim [Prim.newRecord]
theorem ownProperty : Follows (M := M) Prim.ownProperty := by prim [Prim.ownProperty]
theorem runningContext : Follows (M := M) Prim.runningContext := by prim [Prim.runningContext]
theorem secondContext : Follows (M := M) Prim.secondContext := by prim [Prim.secondContext]
theorem symbolRegistry : Follows (M := M) Prim.symbolRegistry := by prim [Prim.symbolRegistry]

end Facts.Prims
