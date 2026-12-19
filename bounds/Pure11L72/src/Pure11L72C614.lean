import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220316 : CertTree := (.conflictDup 2 5 7 10)
theorem t220316_ok : checkTreeNode 11 72 15 [1,2,14,7,4,6,9,12,8,5] [] [] t220316 = true := by
  decide +kernel
def t220315 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220315_ok : checkTreeNode 11 72 15 [1,2,0,7,4,6,9,12,8,5] [14] [] t220315 = true := by
  decide +kernel
def t207659 : CertTree := (.conflictDup 4 7 8 10)
theorem t207659_ok : checkTreeNode 11 72 14 [1,2,9,0,4,6,8,7,13,5] [] [] t207659 = true := by
  decide +kernel
def t207658 : CertTree := (.conflictDup 0 4 4 8)
theorem t207658_ok : checkTreeNode 11 72 14 [1,2,9,13,4,6,8,7,0,5] [] [] t207658 = true := by
  decide +kernel
def t207657 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207657_ok : checkTreeNode 11 72 14 [1,2,9,0,4,6,8,7,0,5] [13] [] t207657 = true := by
  decide +kernel
def t207656 : CertTree := (.branch false t220315 [(2,t220316)])
theorem t207656_ok : checkTreeNode 11 72 14 [1,2,0,7,4,6,9,12,8,5] [] [] t207656 = true := by
  dsimp only [t207656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220315_ok,t220316_ok]
  decide +kernel
def t207655 : CertTree := (.conflictDup 0 5 7 10)
theorem t207655_ok : checkTreeNode 11 72 14 [1,2,13,6,4,7,8,12,9,5] [] [] t207655 = true := by
  decide +kernel
def t207654 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207654_ok : checkTreeNode 11 72 14 [1,2,0,6,4,7,8,12,9,5] [13] [] t207654 = true := by
  decide +kernel
def t207653 : CertTree := (.conflictDup 0 4 7 10)
theorem t207653_ok : checkTreeNode 11 72 14 [1,2,6,13,4,12,11,7,10,5] [] [] t207653 = true := by
  decide +kernel
def t207652 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207652_ok : checkTreeNode 11 72 14 [1,2,6,0,4,12,11,7,10,5] [13] [] t207652 = true := by
  decide +kernel
def t207651 : CertTree := (.conflictDup 2 5 7 10)
theorem t207651_ok : checkTreeNode 11 72 14 [1,2,6,13,4,10,12,7,11,5] [] [] t207651 = true := by
  decide +kernel
def t207650 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207650_ok : checkTreeNode 11 72 14 [1,2,6,0,4,10,12,7,11,5] [13] [] t207650 = true := by
  decide +kernel
def t207649 : CertTree := (.conflictDup 3 5 8 10)
theorem t207649_ok : checkTreeNode 11 72 14 [1,2,6,13,4,10,11,7,12,5] [] [] t207649 = true := by
  decide +kernel
def t207648 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207648_ok : checkTreeNode 11 72 14 [1,2,6,0,4,10,11,7,12,5] [13] [] t207648 = true := by
  decide +kernel
def t207647 : CertTree := (.conflictDup 0 5 7 10)
theorem t207647_ok : checkTreeNode 11 72 14 [1,2,6,13,4,12,7,11,10,5] [] [] t207647 = true := by
  decide +kernel
def t207646 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207646_ok : checkTreeNode 11 72 14 [1,2,6,0,4,12,7,11,10,5] [13] [] t207646 = true := by
  decide +kernel
def t207645 : CertTree := (.conflictDup 2 5 7 9)
theorem t207645_ok : checkTreeNode 11 72 14 [1,2,6,13,4,10,7,12,11,5] [] [] t207645 = true := by
  decide +kernel
def t207644 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207644_ok : checkTreeNode 11 72 14 [1,2,6,0,4,10,7,12,11,5] [13] [] t207644 = true := by
  decide +kernel
def t183374 : CertTree := (.branch false t207657 [(3,t207658),(8,t207659)])
theorem t183374_ok : checkTreeNode 11 72 13 [1,2,9,0,4,6,8,7,0,5] [] [] t183374 = true := by
  dsimp only [t183374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207657_ok,t207658_ok,t207659_ok]
  decide +kernel
def t183373 : CertTree := (.advance 8 10 t207656)
theorem t183373_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,9,12,8,5] [] [] t183373 = true := by
  dsimp only [t183373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207656_ok]
  decide +kernel
def t183372 : CertTree := (.conflictDup 0 3 5 7)
theorem t183372_ok : checkTreeNode 11 72 13 [1,2,12,7,4,6,9,0,8,5] [] [] t183372 = true := by
  decide +kernel
def t183371 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t183371_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,9,0,8,5] [12] [] t183371 = true := by
  decide +kernel
def t183370 : CertTree := (.conflictDup 2 4 7 9)
theorem t183370_ok : checkTreeNode 11 72 13 [1,2,12,6,4,9,8,7,11,5] [] [] t183370 = true := by
  decide +kernel
def t183369 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183369_ok : checkTreeNode 11 72 13 [1,2,0,6,4,9,8,7,11,5] [12] [] t183369 = true := by
  decide +kernel
def t183368 : CertTree := (.conflictDup 4 7 7 9)
theorem t183368_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,9,12,8,5] [] [] t183368 = true := by
  decide +kernel
def t183367 : CertTree := (.conflictDup 1 4 4 7)
theorem t183367_ok : checkTreeNode 11 72 13 [1,2,12,6,4,7,9,0,8,5] [] [] t183367 = true := by
  decide +kernel
def t183366 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t183366_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,9,0,8,5] [12] [] t183366 = true := by
  decide +kernel
def t183365 : CertTree := (.branch false t207654 [(2,t207655)])
theorem t183365_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,8,12,9,5] [] [] t183365 = true := by
  dsimp only [t183365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207654_ok,t207655_ok]
  decide +kernel
def t183364 : CertTree := (.conflictDup 1 3 8 10)
theorem t183364_ok : checkTreeNode 11 72 13 [1,2,12,6,4,7,8,0,9,5] [] [] t183364 = true := by
  decide +kernel
def t183363 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183363_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,8,0,9,5] [12] [] t183363 = true := by
  decide +kernel
def t183362 : CertTree := (.branch false t207652 [(3,t207653)])
theorem t183362_ok : checkTreeNode 11 72 13 [1,2,6,0,4,12,11,7,10,5] [] [] t183362 = true := by
  dsimp only [t183362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207652_ok,t207653_ok]
  decide +kernel
def t183361 : CertTree := (.conflictDup 2 5 7 10)
theorem t183361_ok : checkTreeNode 11 72 13 [1,2,6,12,4,0,11,7,10,5] [] [] t183361 = true := by
  decide +kernel
def t183360 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183360_ok : checkTreeNode 11 72 13 [1,2,6,0,4,0,11,7,10,5] [12] [] t183360 = true := by
  decide +kernel
def t183359 : CertTree := (.conflictDup 4 6 8 10)
theorem t183359_ok : checkTreeNode 11 72 13 [1,2,6,0,4,12,10,7,11,5] [] [] t183359 = true := by
  decide +kernel
def t183358 : CertTree := (.conflictDup 3 5 8 10)
theorem t183358_ok : checkTreeNode 11 72 13 [1,2,6,12,4,0,10,7,11,5] [] [] t183358 = true := by
  decide +kernel
def t183357 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183357_ok : checkTreeNode 11 72 13 [1,2,6,0,4,0,10,7,11,5] [12] [] t183357 = true := by
  decide +kernel
def t183356 : CertTree := (.conflictDup 6 8 8 10)
theorem t183356_ok : checkTreeNode 11 72 13 [1,2,6,0,4,11,10,7,12,5] [] [] t183356 = true := by
  decide +kernel
def t183355 : CertTree := (.conflictDup 0 4 5 7)
theorem t183355_ok : checkTreeNode 11 72 13 [1,2,6,12,4,11,10,7,0,5] [] [] t183355 = true := by
  decide +kernel
def t183354 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183354_ok : checkTreeNode 11 72 13 [1,2,6,0,4,11,10,7,0,5] [12] [] t183354 = true := by
  decide +kernel
def t183353 : CertTree := (.branch false t207650 [(3,t207651)])
theorem t183353_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,12,7,11,5] [] [] t183353 = true := by
  dsimp only [t183353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207650_ok,t207651_ok]
  decide +kernel
def t183352 : CertTree := (.conflictDup 3 5 8 10)
theorem t183352_ok : checkTreeNode 11 72 13 [1,2,6,12,4,10,0,7,11,5] [] [] t183352 = true := by
  decide +kernel
def t183351 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t183351_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,0,7,11,5] [12] [] t183351 = true := by
  decide +kernel
def t183350 : CertTree := (.branch false t207648 [(3,t207649)])
theorem t183350_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,11,7,12,5] [] [] t183350 = true := by
  dsimp only [t183350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207648_ok,t207649_ok]
  decide +kernel
def t183349 : CertTree := (.conflictDup 2 4 6 8)
theorem t183349_ok : checkTreeNode 11 72 13 [1,2,6,12,4,10,11,7,0,5] [] [] t183349 = true := by
  decide +kernel
def t183348 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183348_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,11,7,0,5] [12] [] t183348 = true := by
  decide +kernel
def t183347 : CertTree := (.branch false t207646 [(3,t207647)])
theorem t183347_ok : checkTreeNode 11 72 13 [1,2,6,0,4,12,7,11,10,5] [] [] t183347 = true := by
  dsimp only [t183347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207646_ok,t207647_ok]
  decide +kernel
def t183346 : CertTree := (.conflictDup 0 4 7 9)
theorem t183346_ok : checkTreeNode 11 72 13 [1,2,6,12,4,0,7,11,10,5] [] [] t183346 = true := by
  decide +kernel
def t183345 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183345_ok : checkTreeNode 11 72 13 [1,2,6,0,4,0,7,11,10,5] [12] [] t183345 = true := by
  decide +kernel
def t183344 : CertTree := (.conflictDup 4 6 8 10)
theorem t183344_ok : checkTreeNode 11 72 13 [1,2,6,0,4,12,7,10,11,5] [] [] t183344 = true := by
  decide +kernel
def t183343 : CertTree := (.conflictDup 3 5 8 10)
theorem t183343_ok : checkTreeNode 11 72 13 [1,2,6,12,4,0,7,10,11,5] [] [] t183343 = true := by
  decide +kernel
def t183342 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183342_ok : checkTreeNode 11 72 13 [1,2,6,0,4,0,7,10,11,5] [12] [] t183342 = true := by
  decide +kernel
def t183341 : CertTree := (.conflictDup 6 8 8 10)
theorem t183341_ok : checkTreeNode 11 72 13 [1,2,6,0,4,11,7,10,12,5] [] [] t183341 = true := by
  decide +kernel
def t183340 : CertTree := (.conflictDup 2 4 5 7)
theorem t183340_ok : checkTreeNode 11 72 13 [1,2,6,12,4,11,7,10,0,5] [] [] t183340 = true := by
  decide +kernel
def t183339 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183339_ok : checkTreeNode 11 72 13 [1,2,6,0,4,11,7,10,0,5] [12] [] t183339 = true := by
  decide +kernel
def t183338 : CertTree := (.branch false t207644 [(3,t207645)])
theorem t183338_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,7,12,11,5] [] [] t183338 = true := by
  dsimp only [t183338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207644_ok,t207645_ok]
  decide +kernel
def t183337 : CertTree := (.conflictDup 3 5 8 10)
theorem t183337_ok : checkTreeNode 11 72 13 [1,2,6,12,4,10,7,0,11,5] [] [] t183337 = true := by
  decide +kernel
def t183336 : CertTree := (.dual 1 [] [])
theorem t183336_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,7,0,11,5] [12] [] t183336 = true := by
  decide +kernel
def t183335 : CertTree := (.conflictDup 5 7 8 10)
theorem t183335_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,7,11,12,5] [] [] t183335 = true := by
  decide +kernel
def t183334 : CertTree := (.conflictDup 2 4 6 8)
theorem t183334_ok : checkTreeNode 11 72 13 [1,2,6,12,4,10,7,11,0,5] [] [] t183334 = true := by
  decide +kernel
def t183333 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183333_ok : checkTreeNode 11 72 13 [1,2,6,0,4,10,7,11,0,5] [12] [] t183333 = true := by
  decide +kernel
def t150793 : CertTree := (.conflictDup 3 6 6 8)
theorem t150793_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,11,8,7,5] [] [] t150793 = true := by
  decide +kernel
def t150792 : CertTree := (.conflictDup 2 4 7 10)
theorem t150792_ok : checkTreeNode 11 72 12 [1,2,11,9,4,6,0,8,7,5] [] [] t150792 = true := by
  decide +kernel
def t150791 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t150791_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,0,8,7,5] [11] [] t150791 = true := by
  decide +kernel
def t150790 : CertTree := (.conflictDup 3 6 7 10)
theorem t150790_ok : checkTreeNode 11 72 12 [1,2,0,11,4,6,8,9,7,5] [] [] t150790 = true := by
  decide +kernel
def t150789 : CertTree := (.conflictDup 0 3 5 7)
theorem t150789_ok : checkTreeNode 11 72 12 [1,2,11,0,4,6,8,9,7,5] [] [] t150789 = true := by
  decide +kernel
def t150788 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150788_ok : checkTreeNode 11 72 12 [1,2,0,0,4,6,8,9,7,5] [11] [] t150788 = true := by
  decide +kernel
def t150787 : CertTree := (.conflictDup 4 7 7 9)
theorem t150787_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,8,11,7,5] [] [] t150787 = true := by
  decide +kernel
def t150786 : CertTree := (.conflictDup 0 3 5 7)
theorem t150786_ok : checkTreeNode 11 72 12 [1,2,11,9,4,6,8,0,7,5] [] [] t150786 = true := by
  decide +kernel
def t150785 : CertTree := (.dual 15 [(1,p 0x15290714830a41442083c718838c2)] [])
theorem t150785_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,8,0,7,5] [11] [] t150785 = true := by
  decide +kernel
def t150784 : CertTree := (.conflictDup 4 7 7 9)
theorem t150784_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,8,7,11,5] [] [] t150784 = true := by
  decide +kernel
def t150783 : CertTree := (.conflictDup 0 3 5 7)
theorem t150783_ok : checkTreeNode 11 72 12 [1,2,11,9,4,6,8,7,0,5] [] [] t150783 = true := by
  decide +kernel
def t150782 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150782_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,8,7,0,5] [11] [] t150782 = true := by
  decide +kernel
def t150781 : CertTree := (.advance 0 3 t183374)
theorem t150781_ok : checkTreeNode 11 72 12 [1,2,9,0,4,6,8,7,0,5] [] [] t150781 = true := by
  dsimp only [t150781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183374_ok]
  decide +kernel
def t150780 : CertTree := (.conflictDup 4 7 7 10)
theorem t150780_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,11,7,9,5] [] [] t150780 = true := by
  decide +kernel
def t150779 : CertTree := (.conflictDup 0 3 8 10)
theorem t150779_ok : checkTreeNode 11 72 12 [1,2,11,8,4,6,0,7,9,5] [] [] t150779 = true := by
  decide +kernel
def t150778 : CertTree := (.dual 10002 [(698,p 0xa94730839439c834518828c2),(232,p 0x54839839ca2c418820c2),(233,p 0x2239cc24418820c2)] [])
theorem t150778_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,0,7,9,5] [11] [] t150778 = true := by
  decide +kernel
def t150777 : CertTree := (.conflictDup 6 8 8 10)
theorem t150777_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,9,7,11,5] [] [] t150777 = true := by
  decide +kernel
def t150776 : CertTree := (.conflictDup 0 4 5 8)
theorem t150776_ok : checkTreeNode 11 72 12 [1,2,11,8,4,6,9,7,0,5] [] [] t150776 = true := by
  decide +kernel
def t150775 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150775_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,9,7,0,5] [11] [] t150775 = true := by
  decide +kernel
def t150774 : CertTree := (.conflictDup 3 7 7 10)
theorem t150774_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,7,11,9,5] [] [] t150774 = true := by
  decide +kernel
def t150773 : CertTree := (.conflictDup 0 3 8 10)
theorem t150773_ok : checkTreeNode 11 72 12 [1,2,11,8,4,6,7,0,9,5] [] [] t150773 = true := by
  decide +kernel
def t150772 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150772_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,7,0,9,5] [11] [] t150772 = true := by
  decide +kernel
def t150771 : CertTree := (.conflictDup 6 8 8 10)
theorem t150771_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,7,9,11,5] [] [] t150771 = true := by
  decide +kernel
def t150770 : CertTree := (.conflictDup 0 4 5 8)
theorem t150770_ok : checkTreeNode 11 72 12 [1,2,11,8,4,6,7,9,0,5] [] [] t150770 = true := by
  decide +kernel
def t150769 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150769_ok : checkTreeNode 11 72 12 [1,2,0,8,4,6,7,9,0,5] [11] [] t150769 = true := by
  decide +kernel
def t150768 : CertTree := (.branch false t183371 [(2,t183372),(7,t183373)])
theorem t150768_ok : checkTreeNode 11 72 12 [1,2,0,7,4,6,9,0,8,5] [] [] t150768 = true := by
  dsimp only [t150768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183371_ok,t183372_ok,t183373_ok]
  decide +kernel
def t150767 : CertTree := (.conflictDup 5 7 7 10)
theorem t150767_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,9,8,7,5] [] [] t150767 = true := by
  decide +kernel
def t150766 : CertTree := (.conflictDup 0 4 7 10)
theorem t150766_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,9,8,7,5] [] [] t150766 = true := by
  decide +kernel
def t150765 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150765_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,9,8,7,5] [11] [] t150765 = true := by
  decide +kernel
def t150764 : CertTree := (.conflictDup 5 7 7 10)
theorem t150764_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,11,8,7,5] [] [] t150764 = true := by
  decide +kernel
def t150763 : CertTree := (.conflictDup 0 4 7 10)
theorem t150763_ok : checkTreeNode 11 72 12 [1,2,11,6,4,9,0,8,7,5] [] [] t150763 = true := by
  decide +kernel
def t150762 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t150762_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,0,8,7,5] [11] [] t150762 = true := by
  decide +kernel
def t150761 : CertTree := (.conflictDup 3 6 7 10)
theorem t150761_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,8,9,7,5] [] [] t150761 = true := by
  decide +kernel
def t150760 : CertTree := (.conflictDup 2 5 7 10)
theorem t150760_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,8,9,7,5] [] [] t150760 = true := by
  decide +kernel
def t150759 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150759_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,8,9,7,5] [11] [] t150759 = true := by
  decide +kernel
def t150758 : CertTree := (.conflictDup 3 6 6 8)
theorem t150758_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,8,11,7,5] [] [] t150758 = true := by
  decide +kernel
def t150757 : CertTree := (.conflictDup 2 4 5 7)
theorem t150757_ok : checkTreeNode 11 72 12 [1,2,11,6,4,9,8,0,7,5] [] [] t150757 = true := by
  decide +kernel
def t150756 : CertTree := (.dual 33 [(1,p 0x15290714830a41452083c618830c2),(2,p 0x152907108308414420834518828c2)] [])
theorem t150756_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,8,0,7,5] [11] [] t150756 = true := by
  decide +kernel
def t150755 : CertTree := (.conflictDup 5 7 7 10)
theorem t150755_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,9,7,8,5] [] [] t150755 = true := by
  decide +kernel
def t150754 : CertTree := (.conflictDup 1 3 8 10)
theorem t150754_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,9,7,8,5] [] [] t150754 = true := by
  decide +kernel
def t150753 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150753_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,9,7,8,5] [11] [] t150753 = true := by
  decide +kernel
def t150752 : CertTree := (.conflictDup 3 6 7 10)
theorem t150752_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,8,7,9,5] [] [] t150752 = true := by
  decide +kernel
def t150751 : CertTree := (.conflictDup 0 3 8 10)
theorem t150751_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,8,7,9,5] [] [] t150751 = true := by
  decide +kernel
def t150750 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150750_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,8,7,9,5] [11] [] t150750 = true := by
  decide +kernel
def t150749 : CertTree := (.branch false t183369 [(2,t183370)])
theorem t150749_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,8,7,11,5] [] [] t150749 = true := by
  dsimp only [t150749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183369_ok,t183370_ok]
  decide +kernel
def t150748 : CertTree := (.conflictDup 0 5 5 8)
theorem t150748_ok : checkTreeNode 11 72 12 [1,2,11,6,4,9,8,7,0,5] [] [] t150748 = true := by
  decide +kernel
def t150747 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150747_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,8,7,0,5] [11] [] t150747 = true := by
  decide +kernel
def t150746 : CertTree := (.conflictDup 3 6 6 8)
theorem t150746_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,11,7,9,5] [] [] t150746 = true := by
  decide +kernel
def t150745 : CertTree := (.conflictDup 0 3 8 10)
theorem t150745_ok : checkTreeNode 11 72 12 [1,2,11,6,4,8,0,7,9,5] [] [] t150745 = true := by
  decide +kernel
def t150744 : CertTree := (.dual 10002 [(698,p 0xa94730839439c834518828c2),(232,p 0x54839839ca2c418820c2),(233,p 0x2239cc24418820c2)] [])
theorem t150744_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,0,7,9,5] [11] [] t150744 = true := by
  decide +kernel
def t150743 : CertTree := (.conflictDup 6 8 8 10)
theorem t150743_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,9,7,11,5] [] [] t150743 = true := by
  decide +kernel
def t150742 : CertTree := (.conflictDup 0 5 5 8)
theorem t150742_ok : checkTreeNode 11 72 12 [1,2,11,6,4,8,9,7,0,5] [] [] t150742 = true := by
  decide +kernel
def t150741 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150741_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,9,7,0,5] [11] [] t150741 = true := by
  decide +kernel
def t150740 : CertTree := (.conflictDup 4 7 7 10)
theorem t150740_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,7,9,8,5] [] [] t150740 = true := by
  decide +kernel
def t150739 : CertTree := (.conflictDup 1 3 8 10)
theorem t150739_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,7,9,8,5] [] [] t150739 = true := by
  decide +kernel
def t150738 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150738_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,7,9,8,5] [11] [] t150738 = true := by
  decide +kernel
def t150737 : CertTree := (.conflictDup 4 7 7 10)
theorem t150737_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,7,8,9,5] [] [] t150737 = true := by
  decide +kernel
def t150736 : CertTree := (.conflictDup 0 3 8 10)
theorem t150736_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,7,8,9,5] [] [] t150736 = true := by
  decide +kernel
def t150735 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150735_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,7,8,9,5] [11] [] t150735 = true := by
  decide +kernel
def t150734 : CertTree := (.conflictDup 5 7 8 10)
theorem t150734_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,7,8,11,5] [] [] t150734 = true := by
  decide +kernel
def t150733 : CertTree := (.conflictDup 0 5 5 8)
theorem t150733_ok : checkTreeNode 11 72 12 [1,2,11,6,4,9,7,8,0,5] [] [] t150733 = true := by
  decide +kernel
def t150732 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150732_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,7,8,0,5] [11] [] t150732 = true := by
  decide +kernel
def t150731 : CertTree := (.conflictDup 3 7 7 10)
theorem t150731_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,7,11,9,5] [] [] t150731 = true := by
  decide +kernel
def t150730 : CertTree := (.conflictDup 0 3 8 10)
theorem t150730_ok : checkTreeNode 11 72 12 [1,2,11,6,4,8,7,0,9,5] [] [] t150730 = true := by
  decide +kernel
def t150729 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150729_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,7,0,9,5] [11] [] t150729 = true := by
  decide +kernel
def t150728 : CertTree := (.conflictDup 6 8 8 10)
theorem t150728_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,7,9,11,5] [] [] t150728 = true := by
  decide +kernel
def t150727 : CertTree := (.conflictDup 0 5 5 8)
theorem t150727_ok : checkTreeNode 11 72 12 [1,2,11,6,4,8,7,9,0,5] [] [] t150727 = true := by
  decide +kernel
def t150726 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150726_ok : checkTreeNode 11 72 12 [1,2,0,6,4,8,7,9,0,5] [11] [] t150726 = true := by
  decide +kernel
def t150725 : CertTree := (.branch false t183366 [(2,t183367),(7,t183368)])
theorem t150725_ok : checkTreeNode 11 72 12 [1,2,0,6,4,7,9,0,8,5] [] [] t150725 = true := by
  dsimp only [t150725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183366_ok,t183367_ok,t183368_ok]
  decide +kernel
def t150724 : CertTree := (.branch false t183363 [(2,t183364),(7,t183365)])
theorem t150724_ok : checkTreeNode 11 72 12 [1,2,0,6,4,7,8,0,9,5] [] [] t150724 = true := by
  dsimp only [t150724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183363_ok,t183364_ok,t183365_ok]
  decide +kernel
def t150723 : CertTree := (.branch false t183360 [(3,t183361),(5,t183362)])
theorem t150723_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,11,7,10,5] [] [] t150723 = true := by
  dsimp only [t150723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183360_ok,t183361_ok,t183362_ok]
  decide +kernel
def t150722 : CertTree := (.conflictDup 4 6 8 10)
theorem t150722_ok : checkTreeNode 11 72 12 [1,2,6,0,4,11,0,7,10,5] [] [] t150722 = true := by
  decide +kernel
def t150721 : CertTree := (.conflictDup 3 5 8 10)
theorem t150721_ok : checkTreeNode 11 72 12 [1,2,6,11,4,0,0,7,10,5] [] [] t150721 = true := by
  decide +kernel
def t150720 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t150720_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,0,7,10,5] [11] [] t150720 = true := by
  decide +kernel
def t150719 : CertTree := (.branch false t183357 [(3,t183358),(5,t183359)])
theorem t150719_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,10,7,11,5] [] [] t150719 = true := by
  dsimp only [t150719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183357_ok,t183358_ok,t183359_ok]
  decide +kernel
def t150718 : CertTree := (.branch false t183354 [(3,t183355),(8,t183356)])
theorem t150718_ok : checkTreeNode 11 72 12 [1,2,6,0,4,11,10,7,0,5] [] [] t150718 = true := by
  dsimp only [t150718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183354_ok,t183355_ok,t183356_ok]
  decide +kernel
def t150717 : CertTree := (.conflictDup 2 4 6 8)
theorem t150717_ok : checkTreeNode 11 72 12 [1,2,6,11,4,0,10,7,0,5] [] [] t150717 = true := by
  decide +kernel
def t150716 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t150716_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,10,7,0,5] [11] [] t150716 = true := by
  decide +kernel
def t150715 : CertTree := (.branch false t183351 [(3,t183352),(6,t183353)])
theorem t150715_ok : checkTreeNode 11 72 12 [1,2,6,0,4,10,0,7,11,5] [] [] t150715 = true := by
  dsimp only [t150715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183351_ok,t183352_ok,t183353_ok]
  decide +kernel
def t150714 : CertTree := (.branch false t183348 [(3,t183349),(8,t183350)])
theorem t150714_ok : checkTreeNode 11 72 12 [1,2,6,0,4,10,11,7,0,5] [] [] t150714 = true := by
  dsimp only [t150714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183348_ok,t183349_ok,t183350_ok]
  decide +kernel
def t150713 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t150713_ok : checkTreeNode 11 72 12 [1,2,6,11,4,10,0,7,0,5] [] [] t150713 = true := by
  decide +kernel
def t150712 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150712_ok : checkTreeNode 11 72 12 [1,2,6,0,4,10,0,7,0,5] [11] [] t150712 = true := by
  decide +kernel
def t150711 : CertTree := (.branch false t183345 [(3,t183346),(5,t183347)])
theorem t150711_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,7,11,10,5] [] [] t150711 = true := by
  dsimp only [t150711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183345_ok,t183346_ok,t183347_ok]
  decide +kernel
def t150710 : CertTree := (.conflictDup 4 6 8 10)
theorem t150710_ok : checkTreeNode 11 72 12 [1,2,6,0,4,11,7,0,10,5] [] [] t150710 = true := by
  decide +kernel
def t150709 : CertTree := (.conflictDup 3 5 8 10)
theorem t150709_ok : checkTreeNode 11 72 12 [1,2,6,11,4,0,7,0,10,5] [] [] t150709 = true := by
  decide +kernel
def t150708 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t150708_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,7,0,10,5] [11] [] t150708 = true := by
  decide +kernel
def t150707 : CertTree := (.branch false t183342 [(3,t183343),(5,t183344)])
theorem t150707_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,7,10,11,5] [] [] t150707 = true := by
  dsimp only [t150707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183342_ok,t183343_ok,t183344_ok]
  decide +kernel
def t150706 : CertTree := (.branch false t183339 [(3,t183340),(8,t183341)])
theorem t150706_ok : checkTreeNode 11 72 12 [1,2,6,0,4,11,7,10,0,5] [] [] t150706 = true := by
  dsimp only [t150706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183339_ok,t183340_ok,t183341_ok]
  decide +kernel
def t150705 : CertTree := (.conflictDup 2 4 6 8)
theorem t150705_ok : checkTreeNode 11 72 12 [1,2,6,11,4,0,7,10,0,5] [] [] t150705 = true := by
  decide +kernel
def t150704 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t150704_ok : checkTreeNode 11 72 12 [1,2,6,0,4,0,7,10,0,5] [11] [] t150704 = true := by
  decide +kernel
def t150703 : CertTree := (.branch false t183336 [(3,t183337),(7,t183338)])
theorem t150703_ok : checkTreeNode 11 72 12 [1,2,6,0,4,10,7,0,11,5] [] [] t150703 = true := by
  dsimp only [t150703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183336_ok,t183337_ok,t183338_ok]
  decide +kernel
def t150702 : CertTree := (.branch false t183333 [(3,t183334),(8,t183335)])
theorem t150702_ok : checkTreeNode 11 72 12 [1,2,6,0,4,10,7,11,0,5] [] [] t150702 = true := by
  dsimp only [t150702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183333_ok,t183334_ok,t183335_ok]
  decide +kernel
def t150701 : CertTree := (.conflictDup 2 4 5 7)
theorem t150701_ok : checkTreeNode 11 72 12 [1,2,6,11,4,10,7,0,0,5] [] [] t150701 = true := by
  decide +kernel
def t150700 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t150700_ok : checkTreeNode 11 72 12 [1,2,6,0,4,10,7,0,0,5] [11] [] t150700 = true := by
  decide +kernel
def t111905 : CertTree := (.branch false t150791 [(2,t150792),(6,t150793)])
theorem t111905_ok : checkTreeNode 11 72 11 [1,2,0,9,4,6,0,8,7,5] [] [] t111905 = true := by
  dsimp only [t111905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150791_ok,t150792_ok,t150793_ok]
  decide +kernel
def t111904 : CertTree := (.branch false t150788 [(2,t150789),(3,t150790)])
theorem t111904_ok : checkTreeNode 11 72 11 [1,2,0,0,4,6,8,9,7,5] [] [] t111904 = true := by
  dsimp only [t111904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150788_ok,t150789_ok,t150790_ok]
  decide +kernel
def t111903 : CertTree := (.branch false t150785 [(2,t150786),(7,t150787)])
theorem t111903_ok : checkTreeNode 11 72 11 [1,2,0,9,4,6,8,0,7,5] [] [] t111903 = true := by
  dsimp only [t111903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150785_ok,t150786_ok,t150787_ok]
  decide +kernel
def t111902 : CertTree := (.branch false t150782 [(2,t150783),(8,t150784)])
theorem t111902_ok : checkTreeNode 11 72 11 [1,2,0,9,4,6,8,7,0,5] [] [] t111902 = true := by
  dsimp only [t111902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150782_ok,t150783_ok,t150784_ok]
  decide +kernel
def t111901 : CertTree := (.advance 1 3 t150781)
theorem t111901_ok : checkTreeNode 11 72 11 [1,2,9,0,4,6,8,7,0,5] [] [] t111901 = true := by
  dsimp only [t111901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150781_ok]
  decide +kernel
def t111900 : CertTree := (.branch false t150778 [(2,t150779),(6,t150780)])
theorem t111900_ok : checkTreeNode 11 72 11 [1,2,0,8,4,6,0,7,9,5] [] [] t111900 = true := by
  dsimp only [t111900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150778_ok,t150779_ok,t150780_ok]
  decide +kernel
def t111899 : CertTree := (.branch false t150775 [(2,t150776),(8,t150777)])
theorem t111899_ok : checkTreeNode 11 72 11 [1,2,0,8,4,6,9,7,0,5] [] [] t111899 = true := by
  dsimp only [t111899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150775_ok,t150776_ok,t150777_ok]
  decide +kernel
def t111898 : CertTree := (.branch false t150772 [(2,t150773),(7,t150774)])
theorem t111898_ok : checkTreeNode 11 72 11 [1,2,0,8,4,6,7,0,9,5] [] [] t111898 = true := by
  dsimp only [t111898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150772_ok,t150773_ok,t150774_ok]
  decide +kernel
def t111897 : CertTree := (.branch false t150769 [(2,t150770),(8,t150771)])
theorem t111897_ok : checkTreeNode 11 72 11 [1,2,0,8,4,6,7,9,0,5] [] [] t111897 = true := by
  dsimp only [t111897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150769_ok,t150770_ok,t150771_ok]
  decide +kernel
def t111896 : CertTree := (.advance 3 5 t150768)
theorem t111896_ok : checkTreeNode 11 72 11 [1,2,0,7,4,6,9,0,8,5] [] [] t111896 = true := by
  dsimp only [t111896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150768_ok]
  decide +kernel
def t111895 : CertTree := (.branch false t150765 [(2,t150766),(5,t150767)])
theorem t111895_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,9,8,7,5] [] [] t111895 = true := by
  dsimp only [t111895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150765_ok,t150766_ok,t150767_ok]
  decide +kernel
def t111894 : CertTree := (.branch false t150762 [(2,t150763),(6,t150764)])
theorem t111894_ok : checkTreeNode 11 72 11 [1,2,0,6,4,9,0,8,7,5] [] [] t111894 = true := by
  dsimp only [t111894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150762_ok,t150763_ok,t150764_ok]
  decide +kernel
def t111893 : CertTree := (.branch false t150759 [(2,t150760),(5,t150761)])
theorem t111893_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,8,9,7,5] [] [] t111893 = true := by
  dsimp only [t111893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150759_ok,t150760_ok,t150761_ok]
  decide +kernel
def t111892 : CertTree := (.branch false t150756 [(2,t150757),(7,t150758)])
theorem t111892_ok : checkTreeNode 11 72 11 [1,2,0,6,4,9,8,0,7,5] [] [] t111892 = true := by
  dsimp only [t111892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150756_ok,t150757_ok,t150758_ok]
  decide +kernel
def t111891 : CertTree := (.branch false t150753 [(2,t150754),(5,t150755)])
theorem t111891_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,9,7,8,5] [] [] t111891 = true := by
  dsimp only [t111891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150753_ok,t150754_ok,t150755_ok]
  decide +kernel
def t111890 : CertTree := (.branch false t150750 [(2,t150751),(5,t150752)])
theorem t111890_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,8,7,9,5] [] [] t111890 = true := by
  dsimp only [t111890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150750_ok,t150751_ok,t150752_ok]
  decide +kernel
def t111889 : CertTree := (.branch false t150747 [(2,t150748),(8,t150749)])
theorem t111889_ok : checkTreeNode 11 72 11 [1,2,0,6,4,9,8,7,0,5] [] [] t111889 = true := by
  dsimp only [t111889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150747_ok,t150748_ok,t150749_ok]
  decide +kernel
def t111888 : CertTree := (.branch false t150744 [(2,t150745),(6,t150746)])
theorem t111888_ok : checkTreeNode 11 72 11 [1,2,0,6,4,8,0,7,9,5] [] [] t111888 = true := by
  dsimp only [t111888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150744_ok,t150745_ok,t150746_ok]
  decide +kernel
def t111887 : CertTree := (.branch false t150741 [(2,t150742),(8,t150743)])
theorem t111887_ok : checkTreeNode 11 72 11 [1,2,0,6,4,8,9,7,0,5] [] [] t111887 = true := by
  dsimp only [t111887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150741_ok,t150742_ok,t150743_ok]
  decide +kernel
def t111886 : CertTree := (.branch false t150738 [(2,t150739),(5,t150740)])
theorem t111886_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,7,9,8,5] [] [] t111886 = true := by
  dsimp only [t111886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150738_ok,t150739_ok,t150740_ok]
  decide +kernel
def t111885 : CertTree := (.branch false t150735 [(2,t150736),(5,t150737)])
theorem t111885_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,7,8,9,5] [] [] t111885 = true := by
  dsimp only [t111885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150735_ok,t150736_ok,t150737_ok]
  decide +kernel
def t111884 : CertTree := (.branch false t150732 [(2,t150733),(8,t150734)])
theorem t111884_ok : checkTreeNode 11 72 11 [1,2,0,6,4,9,7,8,0,5] [] [] t111884 = true := by
  dsimp only [t111884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150732_ok,t150733_ok,t150734_ok]
  decide +kernel
def t111883 : CertTree := (.branch false t150729 [(2,t150730),(7,t150731)])
theorem t111883_ok : checkTreeNode 11 72 11 [1,2,0,6,4,8,7,0,9,5] [] [] t111883 = true := by
  dsimp only [t111883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150729_ok,t150730_ok,t150731_ok]
  decide +kernel
def t111882 : CertTree := (.branch false t150726 [(2,t150727),(8,t150728)])
theorem t111882_ok : checkTreeNode 11 72 11 [1,2,0,6,4,8,7,9,0,5] [] [] t111882 = true := by
  dsimp only [t111882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150726_ok,t150727_ok,t150728_ok]
  decide +kernel
def t111881 : CertTree := (.advance 4 6 t150725)
theorem t111881_ok : checkTreeNode 11 72 11 [1,2,0,6,4,7,9,0,8,5] [] [] t111881 = true := by
  dsimp only [t111881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150725_ok]
  decide +kernel
def t111880 : CertTree := (.advance 4 6 t150724)
theorem t111880_ok : checkTreeNode 11 72 11 [1,2,0,6,4,7,8,0,9,5] [] [] t111880 = true := by
  dsimp only [t111880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150724_ok]
  decide +kernel
def t111879 : CertTree := (.branch false t150720 [(3,t150721),(5,t150722),(6,t150723)])
theorem t111879_ok : checkTreeNode 11 72 11 [1,2,6,0,4,0,0,7,10,5] [] [] t111879 = true := by
  dsimp only [t111879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150720_ok,t150721_ok,t150722_ok,t150723_ok]
  decide +kernel
def t111878 : CertTree := (.branch false t150716 [(3,t150717),(5,t150718),(8,t150719)])
theorem t111878_ok : checkTreeNode 11 72 11 [1,2,6,0,4,0,10,7,0,5] [] [] t111878 = true := by
  dsimp only [t111878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150716_ok,t150717_ok,t150718_ok,t150719_ok]
  decide +kernel
def t111877 : CertTree := (.branch false t150712 [(3,t150713),(6,t150714),(8,t150715)])
theorem t111877_ok : checkTreeNode 11 72 11 [1,2,6,0,4,10,0,7,0,5] [] [] t111877 = true := by
  dsimp only [t111877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150712_ok,t150713_ok,t150714_ok,t150715_ok]
  decide +kernel
def t111876 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t111876_ok : checkTreeNode 11 72 11 [1,2,6,10,4,0,0,7,0,5] [] [] t111876 = true := by
  decide +kernel
def t111875 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t111875_ok : checkTreeNode 11 72 11 [1,2,6,0,4,0,0,7,0,5] [10] [] t111875 = true := by
  decide +kernel
def t111874 : CertTree := (.branch false t150708 [(3,t150709),(5,t150710),(7,t150711)])
theorem t111874_ok : checkTreeNode 11 72 11 [1,2,6,0,4,0,7,0,10,5] [] [] t111874 = true := by
  dsimp only [t111874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150708_ok,t150709_ok,t150710_ok,t150711_ok]
  decide +kernel
def t111873 : CertTree := (.branch false t150704 [(3,t150705),(5,t150706),(8,t150707)])
theorem t111873_ok : checkTreeNode 11 72 11 [1,2,6,0,4,0,7,10,0,5] [] [] t111873 = true := by
  dsimp only [t111873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150704_ok,t150705_ok,t150706_ok,t150707_ok]
  decide +kernel
def t111872 : CertTree := (.branch false t150700 [(3,t150701),(7,t150702),(8,t150703)])
theorem t111872_ok : checkTreeNode 11 72 11 [1,2,6,0,4,10,7,0,0,5] [] [] t111872 = true := by
  dsimp only [t111872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150700_ok,t150701_ok,t150702_ok,t150703_ok]
  decide +kernel
def t111871 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t111871_ok : checkTreeNode 11 72 11 [1,2,6,10,4,0,7,0,0,5] [] [] t111871 = true := by
  decide +kernel
def t111870 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t111870_ok : checkTreeNode 11 72 11 [1,2,6,0,4,0,7,0,0,5] [10] [] t111870 = true := by
  decide +kernel
def t72415 : CertTree := (.conflictDup 5 7 7 9)
theorem t72415_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,9,8,7,5] [] [] t72415 = true := by
  decide +kernel
def t72414 : CertTree := (.advance 4 6 t111905)
theorem t72414_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,0,8,7,5] [] [] t72414 = true := by
  dsimp only [t72414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111905_ok]
  decide +kernel
def t72413 : CertTree := (.conflictDup 0 3 8 10)
theorem t72413_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,0,8,7,5] [] [] t72413 = true := by
  decide +kernel
def t72412 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t72412_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,0,8,7,5] [9] [] t72412 = true := by
  decide +kernel
def t72411 : CertTree := (.advance 4 6 t111904)
theorem t72411_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,9,7,5] [] [] t72411 = true := by
  dsimp only [t72411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111904_ok]
  decide +kernel
def t72410 : CertTree := (.advance 4 6 t111903)
theorem t72410_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,8,0,7,5] [] [] t72410 = true := by
  dsimp only [t72410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111903_ok]
  decide +kernel
def t72409 : CertTree := (.conflictDup 0 3 8 10)
theorem t72409_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,8,0,7,5] [] [] t72409 = true := by
  decide +kernel
def t72408 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t72408_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,0,7,5] [9] [] t72408 = true := by
  decide +kernel
def t72407 : CertTree := (.conflictDup 5 7 7 9)
theorem t72407_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,9,7,8,5] [] [] t72407 = true := by
  decide +kernel
def t72406 : CertTree := (.conflictDup 3 5 8 10)
theorem t72406_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,0,7,8,5] [] [] t72406 = true := by
  decide +kernel
def t72405 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t72405_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,0,7,8,5] [] [] t72405 = true := by
  decide +kernel
def t72404 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t72404_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,0,7,8,5] [9] [] t72404 = true := by
  decide +kernel
def t72403 : CertTree := (.conflictDup 5 7 8 10)
theorem t72403_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,7,9,5] [] [] t72403 = true := by
  decide +kernel
def t72402 : CertTree := (.advance 4 6 t111902)
theorem t72402_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,8,7,0,5] [] [] t72402 = true := by
  dsimp only [t72402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111902_ok]
  decide +kernel
def t72401 : CertTree := (.advance 4 6 t111901)
theorem t72401_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,8,7,0,5] [] [] t72401 = true := by
  dsimp only [t72401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111901_ok]
  decide +kernel
def t72400 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72400_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,7,0,5] [9] [] t72400 = true := by
  decide +kernel
def t72399 : CertTree := (.advance 4 6 t111900)
theorem t72399_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,0,7,9,5] [] [] t72399 = true := by
  dsimp only [t72399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111900_ok]
  decide +kernel
def t72398 : CertTree := (.advance 4 6 t111899)
theorem t72398_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,9,7,0,5] [] [] t72398 = true := by
  dsimp only [t72398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111899_ok]
  decide +kernel
def t72397 : CertTree := (.conflictDup 0 3 3 5)
theorem t72397_ok : checkTreeNode 11 72 10 [1,2,9,8,4,6,0,7,0,5] [] [] t72397 = true := by
  decide +kernel
def t72396 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72396_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,0,7,0,5] [9] [] t72396 = true := by
  decide +kernel
def t72395 : CertTree := (.conflictDup 4 7 7 9)
theorem t72395_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,7,8,9,5] [] [] t72395 = true := by
  decide +kernel
def t72394 : CertTree := (.conflictDup 3 5 5 7)
theorem t72394_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,7,8,0,5] [] [] t72394 = true := by
  decide +kernel
def t72393 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t72393_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,7,8,0,5] [] [] t72393 = true := by
  decide +kernel
def t72392 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72392_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,7,8,0,5] [9] [] t72392 = true := by
  decide +kernel
def t72391 : CertTree := (.advance 4 6 t111898)
theorem t72391_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,7,0,9,5] [] [] t72391 = true := by
  dsimp only [t72391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111898_ok]
  decide +kernel
def t72390 : CertTree := (.advance 4 6 t111897)
theorem t72390_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,7,9,0,5] [] [] t72390 = true := by
  dsimp only [t72390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111897_ok]
  decide +kernel
def t72389 : CertTree := (.conflictDup 2 4 4 7)
theorem t72389_ok : checkTreeNode 11 72 10 [1,2,9,8,4,6,7,0,0,5] [] [] t72389 = true := by
  decide +kernel
def t72388 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72388_ok : checkTreeNode 11 72 10 [1,2,0,8,4,6,7,0,0,5] [9] [] t72388 = true := by
  decide +kernel
def t72387 : CertTree := (.conflictDup 3 6 7 9)
theorem t72387_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,9,8,5] [] [] t72387 = true := by
  decide +kernel
def t72386 : CertTree := (.advance 4 6 t111896)
theorem t72386_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,9,0,8,5] [] [] t72386 = true := by
  dsimp only [t72386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111896_ok]
  decide +kernel
def t72385 : CertTree := (.conflictDup 1 3 3 5)
theorem t72385_ok : checkTreeNode 11 72 10 [1,2,9,7,4,6,0,0,8,5] [] [] t72385 = true := by
  decide +kernel
def t72384 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72384_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,0,8,5] [9] [] t72384 = true := by
  decide +kernel
def t72383 : CertTree := (.conflictDup 3 6 7 9)
theorem t72383_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,8,9,5] [] [] t72383 = true := by
  decide +kernel
def t72382 : CertTree := (.conflictDup 3 6 6 8)
theorem t72382_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,9,8,0,5] [] [] t72382 = true := by
  decide +kernel
def t72381 : CertTree := (.conflictDup 1 3 3 5)
theorem t72381_ok : checkTreeNode 11 72 10 [1,2,9,7,4,6,0,8,0,5] [] [] t72381 = true := by
  decide +kernel
def t72380 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72380_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,8,0,5] [9] [] t72380 = true := by
  decide +kernel
def t72379 : CertTree := (.conflictDup 5 7 8 10)
theorem t72379_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,8,0,9,5] [] [] t72379 = true := by
  decide +kernel
def t72378 : CertTree := (.conflictDup 3 6 6 8)
theorem t72378_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,8,9,0,5] [] [] t72378 = true := by
  decide +kernel
def t72377 : CertTree := (.conflictDup 1 4 4 7)
theorem t72377_ok : checkTreeNode 11 72 10 [1,2,9,7,4,6,8,0,0,5] [] [] t72377 = true := by
  decide +kernel
def t72376 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72376_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,8,0,0,5] [9] [] t72376 = true := by
  decide +kernel
def t72375 : CertTree := (.advance 3 5 t111895)
theorem t72375_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,9,8,7,5] [] [] t72375 = true := by
  dsimp only [t72375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111895_ok]
  decide +kernel
def t72374 : CertTree := (.advance 3 5 t111894)
theorem t72374_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,0,8,7,5] [] [] t72374 = true := by
  dsimp only [t72374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111894_ok]
  decide +kernel
def t72373 : CertTree := (.conflictDup 0 3 8 10)
theorem t72373_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,0,8,7,5] [] [] t72373 = true := by
  decide +kernel
def t72372 : CertTree := (.dual 10002 [(645,p 0x154c9314418834618828c2),(323,p 0x133c731431882c518828c2),(645,p 0x39ce)] [])
theorem t72372_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,0,8,7,5] [9] [] t72372 = true := by
  decide +kernel
def t72371 : CertTree := (.advance 3 5 t111893)
theorem t72371_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,9,7,5] [] [] t72371 = true := by
  dsimp only [t72371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111893_ok]
  decide +kernel
def t72370 : CertTree := (.advance 3 5 t111892)
theorem t72370_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,8,0,7,5] [] [] t72370 = true := by
  dsimp only [t72370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111892_ok]
  decide +kernel
def t72369 : CertTree := (.conflictDup 0 3 8 10)
theorem t72369_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,8,0,7,5] [] [] t72369 = true := by
  decide +kernel
def t72368 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t72368_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,0,7,5] [9] [] t72368 = true := by
  decide +kernel
def t72367 : CertTree := (.advance 3 5 t111891)
theorem t72367_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,9,7,8,5] [] [] t72367 = true := by
  dsimp only [t72367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111891_ok]
  decide +kernel
def t72366 : CertTree := (.conflictDup 4 6 8 10)
theorem t72366_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,0,7,8,5] [] [] t72366 = true := by
  decide +kernel
def t72365 : CertTree := (.conflictDup 2 4 7 9)
theorem t72365_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,0,7,8,5] [] [] t72365 = true := by
  decide +kernel
def t72364 : CertTree := (.dual 10002 [(645,p 0x154c9314418834618828c2),(323,p 0x133c731431882c518828c2),(645,p 0x39ce)] [])
theorem t72364_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,0,7,8,5] [9] [] t72364 = true := by
  decide +kernel
def t72363 : CertTree := (.advance 3 5 t111890)
theorem t72363_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,7,9,5] [] [] t72363 = true := by
  dsimp only [t72363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111890_ok]
  decide +kernel
def t72362 : CertTree := (.advance 3 5 t111889)
theorem t72362_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,8,7,0,5] [] [] t72362 = true := by
  dsimp only [t72362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111889_ok]
  decide +kernel
def t72361 : CertTree := (.conflictDup 2 4 6 8)
theorem t72361_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,8,7,0,5] [] [] t72361 = true := by
  decide +kernel
def t72360 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72360_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,7,0,5] [9] [] t72360 = true := by
  decide +kernel
def t72359 : CertTree := (.advance 3 5 t111888)
theorem t72359_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,0,7,9,5] [] [] t72359 = true := by
  dsimp only [t72359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111888_ok]
  decide +kernel
def t72358 : CertTree := (.advance 3 5 t111887)
theorem t72358_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,9,7,0,5] [] [] t72358 = true := by
  dsimp only [t72358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111887_ok]
  decide +kernel
def t72357 : CertTree := (.conflictDup 0 3 4 6)
theorem t72357_ok : checkTreeNode 11 72 10 [1,2,9,6,4,8,0,7,0,5] [] [] t72357 = true := by
  decide +kernel
def t72356 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72356_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,0,7,0,5] [9] [] t72356 = true := by
  decide +kernel
def t72355 : CertTree := (.advance 3 5 t111886)
theorem t72355_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,9,8,5] [] [] t72355 = true := by
  dsimp only [t72355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111886_ok]
  decide +kernel
def t72354 : CertTree := (.conflictDup 4 6 8 10)
theorem t72354_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,7,0,8,5] [] [] t72354 = true := by
  decide +kernel
def t72353 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t72353_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,7,0,8,5] [] [] t72353 = true := by
  decide +kernel
def t72352 : CertTree := (.dual 10003 [(714,p 0x2a520e44831439882c518818c2),(715,p 0x2a520e3c731439882c518818c2)] [])
theorem t72352_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,0,8,5] [9] [] t72352 = true := by
  decide +kernel
def t72351 : CertTree := (.advance 3 5 t111885)
theorem t72351_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,8,9,5] [] [] t72351 = true := by
  dsimp only [t72351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111885_ok]
  decide +kernel
def t72350 : CertTree := (.advance 3 5 t111884)
theorem t72350_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,7,8,0,5] [] [] t72350 = true := by
  dsimp only [t72350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111884_ok]
  decide +kernel
def t72349 : CertTree := (.conflictDup 2 4 6 8)
theorem t72349_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,7,8,0,5] [] [] t72349 = true := by
  decide +kernel
def t72348 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72348_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,8,0,5] [9] [] t72348 = true := by
  decide +kernel
def t72347 : CertTree := (.advance 3 5 t111883)
theorem t72347_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,7,0,9,5] [] [] t72347 = true := by
  dsimp only [t72347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111883_ok]
  decide +kernel
def t72346 : CertTree := (.advance 3 5 t111882)
theorem t72346_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,7,9,0,5] [] [] t72346 = true := by
  dsimp only [t72346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111882_ok]
  decide +kernel
def t72345 : CertTree := (.conflictDup 2 4 5 7)
theorem t72345_ok : checkTreeNode 11 72 10 [1,2,9,6,4,8,7,0,0,5] [] [] t72345 = true := by
  decide +kernel
def t72344 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72344_ok : checkTreeNode 11 72 10 [1,2,0,6,4,8,7,0,0,5] [9] [] t72344 = true := by
  decide +kernel
def t72343 : CertTree := (.conflictDup 3 6 7 9)
theorem t72343_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,9,8,5] [] [] t72343 = true := by
  decide +kernel
def t72342 : CertTree := (.advance 3 5 t111881)
theorem t72342_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,9,0,8,5] [] [] t72342 = true := by
  dsimp only [t72342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111881_ok]
  decide +kernel
def t72341 : CertTree := (.conflictDup 1 3 4 6)
theorem t72341_ok : checkTreeNode 11 72 10 [1,2,9,6,4,7,0,0,8,5] [] [] t72341 = true := by
  decide +kernel
def t72340 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72340_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,0,8,5] [9] [] t72340 = true := by
  decide +kernel
def t72339 : CertTree := (.conflictDup 3 6 7 9)
theorem t72339_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,8,9,5] [] [] t72339 = true := by
  decide +kernel
def t72338 : CertTree := (.conflictDup 3 6 6 8)
theorem t72338_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,9,8,0,5] [] [] t72338 = true := by
  decide +kernel
def t72337 : CertTree := (.conflictDup 1 3 4 6)
theorem t72337_ok : checkTreeNode 11 72 10 [1,2,9,6,4,7,0,8,0,5] [] [] t72337 = true := by
  decide +kernel
def t72336 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72336_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,8,0,5] [9] [] t72336 = true := by
  decide +kernel
def t72335 : CertTree := (.advance 3 5 t111880)
theorem t72335_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,8,0,9,5] [] [] t72335 = true := by
  dsimp only [t72335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111880_ok]
  decide +kernel
def t72334 : CertTree := (.conflictDup 3 6 6 8)
theorem t72334_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,8,9,0,5] [] [] t72334 = true := by
  decide +kernel
def t72333 : CertTree := (.conflictDup 2 4 5 7)
theorem t72333_ok : checkTreeNode 11 72 10 [1,2,9,6,4,7,8,0,0,5] [] [] t72333 = true := by
  decide +kernel
def t72332 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72332_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,8,0,0,5] [9] [] t72332 = true := by
  decide +kernel
def t72331 : CertTree := (.branch false t111875 [(3,t111876),(5,t111877),(6,t111878),(8,t111879)])
theorem t72331_ok : checkTreeNode 11 72 10 [1,2,6,0,4,0,0,7,0,5] [] [] t72331 = true := by
  dsimp only [t72331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111875_ok,t111876_ok,t111877_ok,t111878_ok,t111879_ok]
  decide +kernel
def t72330 : CertTree := (.branch false t111870 [(3,t111871),(5,t111872),(7,t111873),(8,t111874)])
theorem t72330_ok : checkTreeNode 11 72 10 [1,2,6,0,4,0,7,0,0,5] [] [] t72330 = true := by
  dsimp only [t72330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111870_ok,t111871_ok,t111872_ok,t111873_ok,t111874_ok]
  decide +kernel
def t40170 : CertTree := (.branch false t72412 [(2,t72413),(3,t72414),(6,t72415)])
theorem t40170_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,8,7,5] [] [] t40170 = true := by
  dsimp only [t40170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72412_ok,t72413_ok,t72414_ok,t72415_ok]
  decide +kernel
def t40169 : CertTree := (.branch false t72408 [(2,t72409),(3,t72410),(7,t72411)])
theorem t40169_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,8,0,7,5] [] [] t40169 = true := by
  dsimp only [t40169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72408_ok,t72409_ok,t72410_ok,t72411_ok]
  decide +kernel
def t40168 : CertTree := (.conflictDup 3 5 8 10)
theorem t40168_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,0,0,7,5] [] [] t40168 = true := by
  decide +kernel
def t40167 : CertTree := (.conflictDup 1 3 4 6)
theorem t40167_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,0,0,7,5] [] [] t40167 = true := by
  decide +kernel
def t40166 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t40166_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,0,7,5] [8] [] t40166 = true := by
  decide +kernel
def t40165 : CertTree := (.branch false t72404 [(2,t72405),(3,t72406),(6,t72407)])
theorem t40165_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,7,8,5] [] [] t40165 = true := by
  dsimp only [t40165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72404_ok,t72405_ok,t72406_ok,t72407_ok]
  decide +kernel
def t40164 : CertTree := (.branch false t72400 [(2,t72401),(3,t72402),(8,t72403)])
theorem t40164_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,8,7,0,5] [] [] t40164 = true := by
  dsimp only [t40164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72400_ok,t72401_ok,t72402_ok,t72403_ok]
  decide +kernel
def t40163 : CertTree := (.branch false t72396 [(2,t72397),(6,t72398),(8,t72399)])
theorem t40163_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,0,7,0,5] [] [] t40163 = true := by
  dsimp only [t40163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72396_ok,t72397_ok,t72398_ok,t72399_ok]
  decide +kernel
def t40162 : CertTree := (.conflictDup 1 3 4 6)
theorem t40162_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,0,7,0,5] [] [] t40162 = true := by
  decide +kernel
def t40161 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40161_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,7,0,5] [8] [] t40161 = true := by
  decide +kernel
def t40160 : CertTree := (.conflictDup 5 7 8 10)
theorem t40160_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,7,0,8,5] [] [] t40160 = true := by
  decide +kernel
def t40159 : CertTree := (.branch false t72392 [(2,t72393),(3,t72394),(8,t72395)])
theorem t40159_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,7,8,0,5] [] [] t40159 = true := by
  dsimp only [t40159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72392_ok,t72393_ok,t72394_ok,t72395_ok]
  decide +kernel
def t40158 : CertTree := (.branch false t72388 [(2,t72389),(7,t72390),(8,t72391)])
theorem t40158_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,7,0,0,5] [] [] t40158 = true := by
  dsimp only [t40158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72388_ok,t72389_ok,t72390_ok,t72391_ok]
  decide +kernel
def t40157 : CertTree := (.conflictDup 1 3 4 6)
theorem t40157_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,7,0,0,5] [] [] t40157 = true := by
  decide +kernel
def t40156 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40156_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,7,0,0,5] [8] [] t40156 = true := by
  decide +kernel
def t40155 : CertTree := (.branch false t72384 [(2,t72385),(6,t72386),(7,t72387)])
theorem t40155_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,0,0,8,5] [] [] t40155 = true := by
  dsimp only [t40155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72384_ok,t72385_ok,t72386_ok,t72387_ok]
  decide +kernel
def t40154 : CertTree := (.branch false t72380 [(2,t72381),(6,t72382),(8,t72383)])
theorem t40154_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,0,8,0,5] [] [] t40154 = true := by
  dsimp only [t40154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72380_ok,t72381_ok,t72382_ok,t72383_ok]
  decide +kernel
def t40153 : CertTree := (.branch false t72376 [(2,t72377),(7,t72378),(8,t72379)])
theorem t40153_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,8,0,0,5] [] [] t40153 = true := by
  dsimp only [t40153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72376_ok,t72377_ok,t72378_ok,t72379_ok]
  decide +kernel
def t40152 : CertTree := (.conflictDup 1 3 4 6)
theorem t40152_ok : checkTreeNode 11 72 9 [1,2,8,7,4,6,0,0,0,5] [] [] t40152 = true := by
  decide +kernel
def t40151 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t40151_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,0,0,0,5] [8] [] t40151 = true := by
  decide +kernel
def t40150 : CertTree := (.branch false t72372 [(2,t72373),(5,t72374),(6,t72375)])
theorem t40150_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,8,7,5] [] [] t40150 = true := by
  dsimp only [t40150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72372_ok,t72373_ok,t72374_ok,t72375_ok]
  decide +kernel
def t40149 : CertTree := (.branch false t72368 [(2,t72369),(5,t72370),(7,t72371)])
theorem t40149_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,8,0,7,5] [] [] t40149 = true := by
  dsimp only [t40149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72368_ok,t72369_ok,t72370_ok,t72371_ok]
  decide +kernel
def t40148 : CertTree := (.conflictDup 4 6 8 10)
theorem t40148_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,0,0,7,5] [] [] t40148 = true := by
  decide +kernel
def t40147 : CertTree := (.conflictDup 1 3 3 5)
theorem t40147_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,0,0,7,5] [] [] t40147 = true := by
  decide +kernel
def t40146 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t40146_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,0,7,5] [8] [] t40146 = true := by
  decide +kernel
def t40145 : CertTree := (.branch false t72364 [(2,t72365),(5,t72366),(6,t72367)])
theorem t40145_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,7,8,5] [] [] t40145 = true := by
  dsimp only [t40145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72364_ok,t72365_ok,t72366_ok,t72367_ok]
  decide +kernel
def t40144 : CertTree := (.branch false t72360 [(2,t72361),(5,t72362),(8,t72363)])
theorem t40144_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,8,7,0,5] [] [] t40144 = true := by
  dsimp only [t40144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72360_ok,t72361_ok,t72362_ok,t72363_ok]
  decide +kernel
def t40143 : CertTree := (.branch false t72356 [(2,t72357),(6,t72358),(8,t72359)])
theorem t40143_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,0,7,0,5] [] [] t40143 = true := by
  dsimp only [t40143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72356_ok,t72357_ok,t72358_ok,t72359_ok]
  decide +kernel
def t40142 : CertTree := (.conflictDup 1 3 3 5)
theorem t40142_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,0,7,0,5] [] [] t40142 = true := by
  decide +kernel
def t40141 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t40141_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,7,0,5] [8] [] t40141 = true := by
  decide +kernel
def t40140 : CertTree := (.branch false t72352 [(2,t72353),(5,t72354),(7,t72355)])
theorem t40140_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,7,0,8,5] [] [] t40140 = true := by
  dsimp only [t40140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72352_ok,t72353_ok,t72354_ok,t72355_ok]
  decide +kernel
def t40139 : CertTree := (.branch false t72348 [(2,t72349),(5,t72350),(8,t72351)])
theorem t40139_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,7,8,0,5] [] [] t40139 = true := by
  dsimp only [t40139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72348_ok,t72349_ok,t72350_ok,t72351_ok]
  decide +kernel
def t40138 : CertTree := (.branch false t72344 [(2,t72345),(7,t72346),(8,t72347)])
theorem t40138_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,7,0,0,5] [] [] t40138 = true := by
  dsimp only [t40138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72344_ok,t72345_ok,t72346_ok,t72347_ok]
  decide +kernel
def t40137 : CertTree := (.conflictDup 1 3 3 5)
theorem t40137_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,7,0,0,5] [] [] t40137 = true := by
  decide +kernel
def t40136 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t40136_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,7,0,0,5] [8] [] t40136 = true := by
  decide +kernel
def t40135 : CertTree := (.branch false t72340 [(2,t72341),(6,t72342),(7,t72343)])
theorem t40135_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,0,0,8,5] [] [] t40135 = true := by
  dsimp only [t40135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72340_ok,t72341_ok,t72342_ok,t72343_ok]
  decide +kernel
def t40134 : CertTree := (.branch false t72336 [(2,t72337),(6,t72338),(8,t72339)])
theorem t40134_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,0,8,0,5] [] [] t40134 = true := by
  dsimp only [t40134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72336_ok,t72337_ok,t72338_ok,t72339_ok]
  decide +kernel
def t40133 : CertTree := (.branch false t72332 [(2,t72333),(7,t72334),(8,t72335)])
theorem t40133_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,8,0,0,5] [] [] t40133 = true := by
  dsimp only [t40133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72332_ok,t72333_ok,t72334_ok,t72335_ok]
  decide +kernel
def t40132 : CertTree := (.conflictDup 0 3 4 6)
theorem t40132_ok : checkTreeNode 11 72 9 [1,2,8,6,4,7,0,0,0,5] [] [] t40132 = true := by
  decide +kernel
def t40131 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t40131_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,0,0,0,5] [8] [] t40131 = true := by
  decide +kernel
def t40130 : CertTree := (.advance 0 3 t72331)
theorem t40130_ok : checkTreeNode 11 72 9 [1,2,6,0,4,0,0,7,0,5] [] [] t40130 = true := by
  dsimp only [t40130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72331_ok]
  decide +kernel
def t40129 : CertTree := (.advance 0 3 t72330)
theorem t40129_ok : checkTreeNode 11 72 9 [1,2,6,0,4,0,7,0,0,5] [] [] t40129 = true := by
  dsimp only [t40129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72330_ok]
  decide +kernel
def t19319 : CertTree := (.branch false t40166 [(2,t40167),(3,t40168),(6,t40169),(7,t40170)])
theorem t19319_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,0,7,5] [] [] t19319 = true := by
  dsimp only [t19319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40166_ok,t40167_ok,t40168_ok,t40169_ok,t40170_ok]
  decide +kernel
def t19318 : CertTree := (.branch false t40161 [(2,t40162),(3,t40163),(6,t40164),(8,t40165)])
theorem t19318_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,7,0,5] [] [] t19318 = true := by
  dsimp only [t19318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40161_ok,t40162_ok,t40163_ok,t40164_ok,t40165_ok]
  decide +kernel
def t19317 : CertTree := (.branch false t40156 [(2,t40157),(3,t40158),(7,t40159),(8,t40160)])
theorem t19317_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,7,0,0,5] [] [] t19317 = true := by
  dsimp only [t19317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40156_ok,t40157_ok,t40158_ok,t40159_ok,t40160_ok]
  decide +kernel
def t19316 : CertTree := (.branch false t40151 [(2,t40152),(6,t40153),(7,t40154),(8,t40155)])
theorem t19316_ok : checkTreeNode 11 72 8 [1,2,0,7,4,6,0,0,0,5] [] [] t19316 = true := by
  dsimp only [t19316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40151_ok,t40152_ok,t40153_ok,t40154_ok,t40155_ok]
  decide +kernel
def t19315 : CertTree := (.conflictDup 0 3 4 6)
theorem t19315_ok : checkTreeNode 11 72 8 [1,2,7,0,4,6,0,0,0,5] [] [] t19315 = true := by
  decide +kernel
def t19314 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t19314_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,0,0,5] [7] [] t19314 = true := by
  decide +kernel
def t19313 : CertTree := (.branch false t40146 [(2,t40147),(5,t40148),(6,t40149),(7,t40150)])
theorem t19313_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,0,7,5] [] [] t19313 = true := by
  dsimp only [t19313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40146_ok,t40147_ok,t40148_ok,t40149_ok,t40150_ok]
  decide +kernel
def t19312 : CertTree := (.branch false t40141 [(2,t40142),(5,t40143),(6,t40144),(8,t40145)])
theorem t19312_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,7,0,5] [] [] t19312 = true := by
  dsimp only [t19312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40141_ok,t40142_ok,t40143_ok,t40144_ok,t40145_ok]
  decide +kernel
def t19311 : CertTree := (.branch false t40136 [(2,t40137),(5,t40138),(7,t40139),(8,t40140)])
theorem t19311_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,7,0,0,5] [] [] t19311 = true := by
  dsimp only [t19311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40136_ok,t40137_ok,t40138_ok,t40139_ok,t40140_ok]
  decide +kernel
def t19310 : CertTree := (.branch false t40131 [(2,t40132),(6,t40133),(7,t40134),(8,t40135)])
theorem t19310_ok : checkTreeNode 11 72 8 [1,2,0,6,4,7,0,0,0,5] [] [] t19310 = true := by
  dsimp only [t19310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40131_ok,t40132_ok,t40133_ok,t40134_ok,t40135_ok]
  decide +kernel
def t19309 : CertTree := (.conflictDup 0 3 3 5)
theorem t19309_ok : checkTreeNode 11 72 8 [1,2,7,6,4,0,0,0,0,5] [] [] t19309 = true := by
  decide +kernel
def t19308 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t19308_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,0,0,5] [7] [] t19308 = true := by
  decide +kernel
def t19307 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t19307_ok : checkTreeNode 11 72 8 [1,2,6,0,4,0,0,0,7,5] [] [] t19307 = true := by
  decide +kernel
def t19306 : CertTree := (.advance 1 3 t40130)
theorem t19306_ok : checkTreeNode 11 72 8 [1,2,6,0,4,0,0,7,0,5] [] [] t19306 = true := by
  dsimp only [t19306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40130_ok]
  decide +kernel
def t19305 : CertTree := (.advance 1 3 t40129)
theorem t19305_ok : checkTreeNode 11 72 8 [1,2,6,0,4,0,7,0,0,5] [] [] t19305 = true := by
  dsimp only [t19305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40129_ok]
  decide +kernel
def t19304 : CertTree := (.dual 20 [(1,p 0xaaa88e730739468c41862083102),(8,p 0x1544739c2108),(8,p 0x2239ce)] [])
theorem t19304_ok : checkTreeNode 11 72 8 [1,2,6,0,4,7,0,0,0,5] [] [] t19304 = true := by
  decide +kernel
def t19303 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t19303_ok : checkTreeNode 11 72 8 [1,2,6,7,4,0,0,0,0,5] [] [] t19303 = true := by
  decide +kernel
def t19302 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t19302_ok : checkTreeNode 11 72 8 [1,2,6,0,4,0,0,0,0,5] [7] [] t19302 = true := by
  decide +kernel
def t6999 : CertTree := (.branch false t19314 [(2,t19315),(3,t19316),(6,t19317),(7,t19318),(8,t19319)])
theorem t6999_ok : checkTreeNode 11 72 7 [1,2,0,0,4,6,0,0,0,5] [] [] t6999 = true := by
  dsimp only [t6999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19314_ok,t19315_ok,t19316_ok,t19317_ok,t19318_ok,t19319_ok]
  decide +kernel
def t6998 : CertTree := (.branch false t19308 [(2,t19309),(5,t19310),(6,t19311),(7,t19312),(8,t19313)])
theorem t6998_ok : checkTreeNode 11 72 7 [1,2,0,6,4,0,0,0,0,5] [] [] t6998 = true := by
  dsimp only [t6998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19308_ok,t19309_ok,t19310_ok,t19311_ok,t19312_ok,t19313_ok]
  decide +kernel
def t6997 : CertTree := (.branch false t19302 [(3,t19303),(5,t19304),(6,t19305),(7,t19306),(8,t19307)])
theorem t6997_ok : checkTreeNode 11 72 7 [1,2,6,0,4,0,0,0,0,5] [] [] t6997 = true := by
  dsimp only [t6997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19302_ok,t19303_ok,t19304_ok,t19305_ok,t19306_ok,t19307_ok]
  decide +kernel
end Pure11L72
