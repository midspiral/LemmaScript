import Lake
open Lake DSL System

require velvet from ".." / "velvet"

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

package LemmaScript where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]

lean_lib LemmaScript

@[default_target]
lean_lib Examples where
  srcDir := "examples"
  roots := #[
    `«binarySearch.types», `«binarySearch.spec», `«binarySearch.def», `«binarySearch.proof»,
    `«arraySum.spec», `«arraySum.def», `«arraySum.proof»,
    `«linearSearch.def», `«linearSearch.proof»,
    `«transition.types», `«transition.spec», `«transition.def», `«transition.proof»,
    `«packet.types», `«packet.def», `«packet.proof»,
    `«maxElement.def», `«maxElement.proof»,
    `«mathMinMaxInt.types», `«mathMinMaxInt.spec», `«mathMinMaxInt.def», `«mathMinMaxInt.proof»,
    `«isSorted.def», `«isSorted.proof»,
    `«arrayContains.def», `«arrayContains.proof»,
    `«hof.types», `«hof.def», `«hof.proof»,
    `«spec.types», `«spec.def», `«spec.proof»,
    `«clamp.def», `«clamp.proof»,
    `«safeInteger.types», `«safeInteger.def», `«safeInteger.proof»,
    `«clampAll.def», `«clampAll.proof»,
    `«crossFileNat.types», `«crossFileNat.def», `«crossFileNat.proof»,
    `«crossFileOverloads.types», `«crossFileOverloads.def», `«crossFileOverloads.proof»,
    `«toposort.spec», `«toposort.def», `«toposort.proof»,
    `«majority.types», `«majority.spec», `«majority.def», `«majority.proof»,
    `«perm.types», `«perm.def», `«perm.proof»,
    `«fieldlessVariant.types», `«fieldlessVariant.def», `«fieldlessVariant.proof»,
    `«unionInArray.types», `«unionInArray.def»,
    `«unionKeyCollision.types», `«unionKeyCollision.def», `«unionKeyCollision.proof»,
    `«truthiness.types», `«truthiness.def», `«truthiness.proof»,
    `«conditionalCalls.def», `«conditionalCalls.proof»,
    `«optionalLookup.types», `«optionalLookup.def», `«optionalLookup.proof»,
    `«nullish.types», `«nullish.def», `«nullish.proof»,
    `«objectDefaults.types», `«objectDefaults.def», `«objectDefaults.proof»,
    `«iff.types», `«iff.def», `«iff.proof»,
    `«setFromArray.types», `«setFromArray.def», `«setFromArray.proof»,
    `«setSpread.types», `«setSpread.def», `«setSpread.proof»,
    `«templateConcat.types», `«templateConcat.def», `«templateConcat.proof»,
    `«stringIndex.types», `«stringIndex.spec», `«stringIndex.def», `«stringIndex.proof»,
    `«stringScan.types», `«stringScan.def», `«stringScan.proof»,
    `«nestedPush.types», `«nestedPush.def», `«nestedPush.proof»,
    `«discriminantTrailing.types», `«discriminantTrailing.def», `«discriminantTrailing.proof»,
    `«spreadMerge.types», `«spreadMerge.def»,
    `«recordIndexByEnum.types», `«recordIndexByEnum.def»,
    `«leftPad.def», `«leftPad.proof»,
    `«swap.def»,
    `«andChainStmt.types», `«andChainStmt.def»,
    `«postTags.types», `«postTags.def»,
    `«nameClash.types», `«nameClash.def»,
    `«tuples.types», `«tuples.def», `«tuples.proof»,
    `«forContinue.types», `«forContinue.def», `«forContinue.proof»,
    `«arrayFind.types», `«arrayFind.def»,
    `«ctorName.types», `«ctorName.def»,
    `«switchEnumField.types», `«switchEnumField.def», `«switchEnumField.proof»,
    `«mathTruncRound.types», `«mathTruncRound.def», `«mathTruncRound.proof»,
    `«optionReassign.types», `«optionReassign.def», `«optionReassign.proof»,
    `«unionReassign.types», `«unionReassign.def», `«unionReassign.proof»,
    `«indexedPathNarrowing.types», `«indexedPathNarrowing.def», `«indexedPathNarrowing.proof»,
    `«whileConditionCalls.types», `«whileConditionCalls.def», `«whileConditionCalls.proof»,
    `«optChainElse.types», `«optChainElse.def», `«optChainElse.proof»,
    `«optionalPush.types», `«optionalPush.def», `«optionalPush.proof»,
    `«switchNoDefault.types», `«switchNoDefault.def», `«switchNoDefault.proof»,
    `«compoundNarrowing.types», `«compoundNarrowing.def», `«compoundNarrowing.proof»,
    `«indexedUndefined.types», `«indexedUndefined.def», `«indexedUndefined.proof»
  ]
