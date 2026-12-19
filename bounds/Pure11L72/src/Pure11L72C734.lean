import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230004 : CertTree := (.conflictDup 3 7 7 10)
theorem t230004_ok : checkTreeNode 11 72 18 [1,3,12,9,5,6,7,17,8,2] [] [] t230004 = true := by
  decide +kernel
def t230003 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t230003_ok : checkTreeNode 11 72 18 [1,3,12,9,5,6,7,0,8,2] [17] [] t230003 = true := by
  decide +kernel
def t229005 : CertTree := (.conflictDup 1 4 6 10)
theorem t229005_ok : checkTreeNode 11 72 17 [1,3,10,16,5,6,12,8,7,2] [] [] t229005 = true := by
  decide +kernel
def t229004 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t229004_ok : checkTreeNode 11 72 17 [1,3,10,0,5,6,12,8,7,2] [16] [] t229004 = true := by
  decide +kernel
def t229003 : CertTree := (.conflictDup 0 4 6 10)
theorem t229003_ok : checkTreeNode 11 72 17 [1,3,16,9,5,6,12,7,8,2] [13] [] t229003 = true := by
  decide +kernel
def t229002 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229002_ok : checkTreeNode 11 72 17 [1,3,0,9,5,6,12,7,8,2] [16,13] [] t229002 = true := by
  decide +kernel
def t229001 : CertTree := (.conflictDup 0 4 6 9)
theorem t229001_ok : checkTreeNode 11 72 17 [1,3,9,16,5,6,14,7,8,2] [] [] t229001 = true := by
  decide +kernel
def t229000 : CertTree := (.dual 1 [] [])
theorem t229000_ok : checkTreeNode 11 72 17 [1,3,9,0,5,6,14,7,8,2] [16] [] t229000 = true := by
  decide +kernel
def t228999 : CertTree := (.conflictDup 1 5 6 9)
theorem t228999_ok : checkTreeNode 11 72 17 [1,3,9,14,5,6,16,7,8,2] [] [] t228999 = true := by
  decide +kernel
def t228998 : CertTree := (.dual 1 [] [])
theorem t228998_ok : checkTreeNode 11 72 17 [1,3,9,14,5,6,0,7,8,2] [16] [] t228998 = true := by
  decide +kernel
def t228997 : CertTree := (.branch false t230003 [(7,t230004)])
theorem t228997_ok : checkTreeNode 11 72 17 [1,3,12,9,5,6,7,0,8,2] [] [] t228997 = true := by
  dsimp only [t228997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230003_ok,t230004_ok]
  decide +kernel
def t228996 : CertTree := (.conflictDup 2 4 7 10)
theorem t228996_ok : checkTreeNode 11 72 17 [1,3,16,7,5,6,9,13,8,2] [14] [] t228996 = true := by
  decide +kernel
def t228995 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228995_ok : checkTreeNode 11 72 17 [1,3,0,7,5,6,9,13,8,2] [16,14] [] t228995 = true := by
  decide +kernel
def t228994 : CertTree := (.conflictDup 1 5 6 9)
theorem t228994_ok : checkTreeNode 11 72 17 [1,3,16,7,5,6,9,14,8,2] [13] [] t228994 = true := by
  decide +kernel
def t228993 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228993_ok : checkTreeNode 11 72 17 [1,3,0,7,5,6,9,14,8,2] [16,13] [] t228993 = true := by
  decide +kernel
def t228992 : CertTree := (.conflictDup 2 5 6 9)
theorem t228992_ok : checkTreeNode 11 72 17 [1,3,16,6,5,9,12,7,8,2] [13] [] t228992 = true := by
  decide +kernel
def t228991 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228991_ok : checkTreeNode 11 72 17 [1,3,0,6,5,9,12,7,8,2] [16,13] [] t228991 = true := by
  decide +kernel
def t226781 : CertTree := (.branch false t229004 [(3,t229005)])
theorem t226781_ok : checkTreeNode 11 72 16 [1,3,10,0,5,6,12,8,7,2] [] [] t226781 = true := by
  dsimp only [t226781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229004_ok,t229005_ok]
  decide +kernel
def t226780 : CertTree := (.conflictDup 2 4 7 9)
theorem t226780_ok : checkTreeNode 11 72 16 [1,3,14,8,5,6,10,15,7,2] [12] [] t226780 = true := by
  decide +kernel
def t226779 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226779_ok : checkTreeNode 11 72 16 [1,3,14,8,5,6,10,0,7,2] [15,12] [] t226779 = true := by
  decide +kernel
def t226778 : CertTree := (.branch false t229002 [(2,t229003)])
theorem t226778_ok : checkTreeNode 11 72 16 [1,3,0,9,5,6,12,7,8,2] [13] [] t226778 = true := by
  dsimp only [t226778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229002_ok,t229003_ok]
  decide +kernel
def t226777 : CertTree := (.branch false t229000 [(3,t229001)])
theorem t226777_ok : checkTreeNode 11 72 16 [1,3,9,0,5,6,14,7,8,2] [] [] t226777 = true := by
  dsimp only [t226777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229000_ok,t229001_ok]
  decide +kernel
def t226776 : CertTree := (.branch false t228998 [(6,t228999)])
theorem t226776_ok : checkTreeNode 11 72 16 [1,3,9,14,5,6,0,7,8,2] [] [] t226776 = true := by
  dsimp only [t226776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228998_ok,t228999_ok]
  decide +kernel
def t226775 : CertTree := (.advance 0 3 t228997)
theorem t226775_ok : checkTreeNode 11 72 16 [1,3,12,9,5,6,7,0,8,2] [] [] t226775 = true := by
  dsimp only [t226775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228997_ok]
  decide +kernel
def t226774 : CertTree := (.conflictDup 0 3 7 10)
theorem t226774_ok : checkTreeNode 11 72 16 [1,3,15,7,5,6,14,9,8,2] [13] [] t226774 = true := by
  decide +kernel
def t226773 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226773_ok : checkTreeNode 11 72 16 [1,3,0,7,5,6,14,9,8,2] [15,13] [] t226773 = true := by
  decide +kernel
def t226772 : CertTree := (.branch false t228995 [(2,t228996)])
theorem t226772_ok : checkTreeNode 11 72 16 [1,3,0,7,5,6,9,13,8,2] [14] [] t226772 = true := by
  dsimp only [t226772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228995_ok,t228996_ok]
  decide +kernel
def t226771 : CertTree := (.branch false t228993 [(2,t228994)])
theorem t226771_ok : checkTreeNode 11 72 16 [1,3,0,7,5,6,9,14,8,2] [13] [] t226771 = true := by
  dsimp only [t226771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228993_ok,t228994_ok]
  decide +kernel
def t226770 : CertTree := (.branch false t228991 [(2,t228992)])
theorem t226770_ok : checkTreeNode 11 72 16 [1,3,0,6,5,9,12,7,8,2] [13] [] t226770 = true := by
  dsimp only [t226770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228991_ok,t228992_ok]
  decide +kernel
def t226769 : CertTree := (.conflictDup 0 3 7 10)
theorem t226769_ok : checkTreeNode 11 72 16 [1,3,15,6,5,7,13,9,8,2] [14] [] t226769 = true := by
  decide +kernel
def t226768 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226768_ok : checkTreeNode 11 72 16 [1,3,0,6,5,7,13,9,8,2] [15,14] [] t226768 = true := by
  decide +kernel
def t226767 : CertTree := (.conflictDup 0 3 7 10)
theorem t226767_ok : checkTreeNode 11 72 16 [1,3,15,6,5,7,14,9,8,2] [13] [] t226767 = true := by
  decide +kernel
def t226766 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226766_ok : checkTreeNode 11 72 16 [1,3,0,6,5,7,14,9,8,2] [15,13] [] t226766 = true := by
  decide +kernel
def t226765 : CertTree := (.conflictDup 1 4 7 10)
theorem t226765_ok : checkTreeNode 11 72 16 [1,3,15,6,5,7,9,14,8,2] [13] [] t226765 = true := by
  decide +kernel
def t226764 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226764_ok : checkTreeNode 11 72 16 [1,3,0,6,5,7,9,14,8,2] [15,13] [] t226764 = true := by
  decide +kernel
def t222446 : CertTree := (.advance 7 9 t226781)
theorem t222446_ok : checkTreeNode 11 72 15 [1,3,10,0,5,6,12,8,7,2] [] [] t222446 = true := by
  dsimp only [t222446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226781_ok]
  decide +kernel
def t222445 : CertTree := (.conflictDup 4 7 7 9)
theorem t222445_ok : checkTreeNode 11 72 15 [1,3,0,8,5,6,10,14,7,2] [12] [] t222445 = true := by
  decide +kernel
def t222444 : CertTree := (.branch false t226779 [(7,t226780)])
theorem t222444_ok : checkTreeNode 11 72 15 [1,3,14,8,5,6,10,0,7,2] [12] [] t222444 = true := by
  dsimp only [t222444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226779_ok,t226780_ok]
  decide +kernel
def t222443 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222443_ok : checkTreeNode 11 72 15 [1,3,0,8,5,6,10,0,7,2] [14,12] [] t222443 = true := by
  decide +kernel
def t222442 : CertTree := (.advance 7 9 t226778)
theorem t222442_ok : checkTreeNode 11 72 15 [1,3,0,9,5,6,12,7,8,2] [13] [] t222442 = true := by
  dsimp only [t222442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226778_ok]
  decide +kernel
def t222441 : CertTree := (.advance 7 9 t226777)
theorem t222441_ok : checkTreeNode 11 72 15 [1,3,9,0,5,6,14,7,8,2] [] [] t222441 = true := by
  dsimp only [t222441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226777_ok]
  decide +kernel
def t222440 : CertTree := (.advance 7 9 t226776)
theorem t222440_ok : checkTreeNode 11 72 15 [1,3,9,14,5,6,0,7,8,2] [] [] t222440 = true := by
  dsimp only [t222440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226776_ok]
  decide +kernel
def t222439 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222439_ok : checkTreeNode 11 72 15 [1,3,9,0,5,6,0,7,8,2] [14] [] t222439 = true := by
  decide +kernel
def t222438 : CertTree := (.advance 1 3 t226775)
theorem t222438_ok : checkTreeNode 11 72 15 [1,3,12,9,5,6,7,0,8,2] [] [] t222438 = true := by
  dsimp only [t222438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226775_ok]
  decide +kernel
def t222437 : CertTree := (.branch false t226773 [(2,t226774)])
theorem t222437_ok : checkTreeNode 11 72 15 [1,3,0,7,5,6,14,9,8,2] [13] [] t222437 = true := by
  dsimp only [t222437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226773_ok,t226774_ok]
  decide +kernel
def t222436 : CertTree := (.conflictDup 1 3 7 9)
theorem t222436_ok : checkTreeNode 11 72 15 [1,3,14,7,5,6,0,9,8,2] [13] [] t222436 = true := by
  decide +kernel
def t222435 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222435_ok : checkTreeNode 11 72 15 [1,3,0,7,5,6,0,9,8,2] [14,13] [] t222435 = true := by
  decide +kernel
def t222434 : CertTree := (.conflictDup 2 4 7 9)
theorem t222434_ok : checkTreeNode 11 72 15 [1,3,14,7,5,6,9,13,8,2] [] [] t222434 = true := by
  decide +kernel
def t222433 : CertTree := (.advance 5 7 t226772)
theorem t222433_ok : checkTreeNode 11 72 15 [1,3,0,7,5,6,9,13,8,2] [14] [] t222433 = true := by
  dsimp only [t222433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226772_ok]
  decide +kernel
def t222432 : CertTree := (.advance 5 7 t226771)
theorem t222432_ok : checkTreeNode 11 72 15 [1,3,0,7,5,6,9,14,8,2] [13] [] t222432 = true := by
  dsimp only [t222432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226771_ok]
  decide +kernel
def t222431 : CertTree := (.conflictDup 0 3 3 6)
theorem t222431_ok : checkTreeNode 11 72 15 [1,3,14,7,5,6,9,0,8,2] [13] [] t222431 = true := by
  decide +kernel
def t222430 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222430_ok : checkTreeNode 11 72 15 [1,3,0,7,5,6,9,0,8,2] [14,13] [] t222430 = true := by
  decide +kernel
def t222429 : CertTree := (.conflictDup 4 7 7 10)
theorem t222429_ok : checkTreeNode 11 72 15 [1,3,0,6,5,8,10,14,7,2] [12] [] t222429 = true := by
  decide +kernel
def t222428 : CertTree := (.conflictDup 0 3 5 7)
theorem t222428_ok : checkTreeNode 11 72 15 [1,3,14,6,5,8,10,0,7,2] [12] [] t222428 = true := by
  decide +kernel
def t222427 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222427_ok : checkTreeNode 11 72 15 [1,3,0,6,5,8,10,0,7,2] [14,12] [] t222427 = true := by
  decide +kernel
def t222426 : CertTree := (.advance 7 9 t226770)
theorem t222426_ok : checkTreeNode 11 72 15 [1,3,0,6,5,9,12,7,8,2] [13] [] t222426 = true := by
  dsimp only [t222426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226770_ok]
  decide +kernel
def t222425 : CertTree := (.conflictDup 0 5 7 10)
theorem t222425_ok : checkTreeNode 11 72 15 [1,3,9,6,5,0,7,14,8,2] [] [] t222425 = true := by
  decide +kernel
def t222424 : CertTree := (.conflictDup 0 4 4 6)
theorem t222424_ok : checkTreeNode 11 72 15 [1,3,9,6,5,14,7,0,8,2] [] [] t222424 = true := by
  decide +kernel
def t222423 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t222423_ok : checkTreeNode 11 72 15 [1,3,9,6,5,0,7,0,8,2] [14] [] t222423 = true := by
  decide +kernel
def t222422 : CertTree := (.conflictDup 1 3 7 9)
theorem t222422_ok : checkTreeNode 11 72 15 [1,3,14,6,5,7,13,9,8,2] [] [] t222422 = true := by
  decide +kernel
def t222421 : CertTree := (.branch false t226768 [(2,t226769)])
theorem t222421_ok : checkTreeNode 11 72 15 [1,3,0,6,5,7,13,9,8,2] [14] [] t222421 = true := by
  dsimp only [t222421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226768_ok,t226769_ok]
  decide +kernel
def t222420 : CertTree := (.branch false t226766 [(2,t226767)])
theorem t222420_ok : checkTreeNode 11 72 15 [1,3,0,6,5,7,14,9,8,2] [13] [] t222420 = true := by
  dsimp only [t222420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226766_ok,t226767_ok]
  decide +kernel
def t222419 : CertTree := (.conflictDup 1 3 7 9)
theorem t222419_ok : checkTreeNode 11 72 15 [1,3,14,6,5,7,0,9,8,2] [13] [] t222419 = true := by
  decide +kernel
def t222418 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222418_ok : checkTreeNode 11 72 15 [1,3,0,6,5,7,0,9,8,2] [14,13] [] t222418 = true := by
  decide +kernel
def t222417 : CertTree := (.branch false t226764 [(2,t226765)])
theorem t222417_ok : checkTreeNode 11 72 15 [1,3,0,6,5,7,9,14,8,2] [13] [] t222417 = true := by
  dsimp only [t222417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226764_ok,t226765_ok]
  decide +kernel
def t222416 : CertTree := (.conflictDup 0 3 3 6)
theorem t222416_ok : checkTreeNode 11 72 15 [1,3,14,6,5,7,9,0,8,2] [13] [] t222416 = true := by
  decide +kernel
def t222415 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222415_ok : checkTreeNode 11 72 15 [1,3,0,6,5,7,9,0,8,2] [14,13] [] t222415 = true := by
  decide +kernel
def t212358 : CertTree := (.advance 0 3 t222446)
theorem t212358_ok : checkTreeNode 11 72 14 [1,3,10,0,5,6,12,8,7,2] [] [] t212358 = true := by
  dsimp only [t212358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222446_ok]
  decide +kernel
def t212357 : CertTree := (.conflictDup 3 6 6 8)
theorem t212357_ok : checkTreeNode 11 72 14 [1,3,0,10,5,6,8,13,7,2] [12] [] t212357 = true := by
  decide +kernel
def t212356 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t212356_ok : checkTreeNode 11 72 14 [1,3,13,10,5,6,8,0,7,2] [12] [] t212356 = true := by
  decide +kernel
def t212355 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212355_ok : checkTreeNode 11 72 14 [1,3,0,10,5,6,8,0,7,2] [13,12] [] t212355 = true := by
  decide +kernel
def t212354 : CertTree := (.branch false t222443 [(2,t222444),(7,t222445)])
theorem t212354_ok : checkTreeNode 11 72 14 [1,3,0,8,5,6,10,0,7,2] [12] [] t212354 = true := by
  dsimp only [t212354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222443_ok,t222444_ok,t222445_ok]
  decide +kernel
def t212353 : CertTree := (.conflictDup 0 3 7 10)
theorem t212353_ok : checkTreeNode 11 72 14 [1,3,13,9,5,6,12,7,8,2] [] [] t212353 = true := by
  decide +kernel
def t212352 : CertTree := (.advance 3 5 t222442)
theorem t212352_ok : checkTreeNode 11 72 14 [1,3,0,9,5,6,12,7,8,2] [13] [] t212352 = true := by
  dsimp only [t212352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222442_ok]
  decide +kernel
def t212351 : CertTree := (.conflictDup 3 6 6 8)
theorem t212351_ok : checkTreeNode 11 72 14 [1,3,0,9,5,6,13,7,8,2] [12] [] t212351 = true := by
  decide +kernel
def t212350 : CertTree := (.conflictDup 0 3 7 10)
theorem t212350_ok : checkTreeNode 11 72 14 [1,3,13,9,5,6,0,7,8,2] [12] [] t212350 = true := by
  decide +kernel
def t212349 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212349_ok : checkTreeNode 11 72 14 [1,3,0,9,5,6,0,7,8,2] [13,12] [] t212349 = true := by
  decide +kernel
def t212348 : CertTree := (.branch false t222439 [(3,t222440),(6,t222441)])
theorem t212348_ok : checkTreeNode 11 72 14 [1,3,9,0,5,6,0,7,8,2] [] [] t212348 = true := by
  dsimp only [t212348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222439_ok,t222440_ok,t222441_ok]
  decide +kernel
def t212347 : CertTree := (.advance 3 5 t222438)
theorem t212347_ok : checkTreeNode 11 72 14 [1,3,12,9,5,6,7,0,8,2] [] [] t212347 = true := by
  dsimp only [t212347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222438_ok]
  decide +kernel
def t212346 : CertTree := (.conflictDup 5 7 7 10)
theorem t212346_ok : checkTreeNode 11 72 14 [1,3,0,7,5,6,13,9,8,2] [] [] t212346 = true := by
  decide +kernel
def t212345 : CertTree := (.conflictDup 0 3 7 9)
theorem t212345_ok : checkTreeNode 11 72 14 [1,3,13,7,5,6,0,9,8,2] [] [] t212345 = true := by
  decide +kernel
def t212344 : CertTree := (.branch false t222435 [(2,t222436),(6,t222437)])
theorem t212344_ok : checkTreeNode 11 72 14 [1,3,0,7,5,6,0,9,8,2] [13] [] t212344 = true := by
  dsimp only [t212344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222435_ok,t222436_ok,t222437_ok]
  decide +kernel
def t212343 : CertTree := (.branch false t222433 [(2,t222434)])
theorem t212343_ok : checkTreeNode 11 72 14 [1,3,0,7,5,6,9,13,8,2] [] [] t212343 = true := by
  dsimp only [t212343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222433_ok,t222434_ok]
  decide +kernel
def t212342 : CertTree := (.conflictDup 2 4 4 7)
theorem t212342_ok : checkTreeNode 11 72 14 [1,3,13,7,5,6,9,0,8,2] [] [] t212342 = true := by
  decide +kernel
def t212341 : CertTree := (.branch false t222430 [(2,t222431),(7,t222432)])
theorem t212341_ok : checkTreeNode 11 72 14 [1,3,0,7,5,6,9,0,8,2] [13] [] t212341 = true := by
  dsimp only [t212341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222430_ok,t222431_ok,t222432_ok]
  decide +kernel
def t212340 : CertTree := (.conflictDup 4 6 6 8)
theorem t212340_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,10,8,7,2] [12] [] t212340 = true := by
  decide +kernel
def t212339 : CertTree := (.conflictDup 0 3 7 10)
theorem t212339_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,10,8,7,2] [12] [] t212339 = true := by
  decide +kernel
def t212338 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212338_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,10,8,7,2] [13,12] [] t212338 = true := by
  decide +kernel
def t212337 : CertTree := (.conflictDup 4 6 6 8)
theorem t212337_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,8,10,7,2] [12] [] t212337 = true := by
  decide +kernel
def t212336 : CertTree := (.conflictDup 2 4 7 10)
theorem t212336_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,8,10,7,2] [12] [] t212336 = true := by
  decide +kernel
def t212335 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212335_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,8,10,7,2] [13,12] [] t212335 = true := by
  decide +kernel
def t212334 : CertTree := (.conflictDup 3 6 6 8)
theorem t212334_ok : checkTreeNode 11 72 14 [1,3,0,6,5,10,8,13,7,2] [12] [] t212334 = true := by
  decide +kernel
def t212333 : CertTree := (.conflictDup 0 4 4 7)
theorem t212333_ok : checkTreeNode 11 72 14 [1,3,13,6,5,10,8,0,7,2] [12] [] t212333 = true := by
  decide +kernel
def t212332 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212332_ok : checkTreeNode 11 72 14 [1,3,0,6,5,10,8,0,7,2] [13,12] [] t212332 = true := by
  decide +kernel
def t212331 : CertTree := (.branch false t222427 [(2,t222428),(7,t222429)])
theorem t212331_ok : checkTreeNode 11 72 14 [1,3,0,6,5,8,10,0,7,2] [12] [] t212331 = true := by
  dsimp only [t212331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222427_ok,t222428_ok,t222429_ok]
  decide +kernel
def t212330 : CertTree := (.conflictDup 3 6 6 9)
theorem t212330_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,9,7,8,2] [12] [] t212330 = true := by
  decide +kernel
def t212329 : CertTree := (.conflictDup 0 3 7 10)
theorem t212329_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,9,7,8,2] [12] [] t212329 = true := by
  decide +kernel
def t212328 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212328_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,9,7,8,2] [13,12] [] t212328 = true := by
  decide +kernel
def t212327 : CertTree := (.conflictDup 0 3 7 10)
theorem t212327_ok : checkTreeNode 11 72 14 [1,3,13,6,5,9,12,7,8,2] [] [] t212327 = true := by
  decide +kernel
def t212326 : CertTree := (.advance 4 6 t222426)
theorem t212326_ok : checkTreeNode 11 72 14 [1,3,0,6,5,9,12,7,8,2] [13] [] t212326 = true := by
  dsimp only [t212326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222426_ok]
  decide +kernel
def t212325 : CertTree := (.conflictDup 3 6 6 8)
theorem t212325_ok : checkTreeNode 11 72 14 [1,3,0,6,5,9,13,7,8,2] [12] [] t212325 = true := by
  decide +kernel
def t212324 : CertTree := (.conflictDup 0 3 7 10)
theorem t212324_ok : checkTreeNode 11 72 14 [1,3,13,6,5,9,0,7,8,2] [12] [] t212324 = true := by
  decide +kernel
def t212323 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212323_ok : checkTreeNode 11 72 14 [1,3,0,6,5,9,0,7,8,2] [13,12] [] t212323 = true := by
  decide +kernel
def t212322 : CertTree := (.conflictDup 3 6 6 8)
theorem t212322_ok : checkTreeNode 11 72 14 [1,3,0,6,5,9,13,7,10,2] [8] [] t212322 = true := by
  decide +kernel
def t212321 : CertTree := (.conflictDup 2 4 7 10)
theorem t212321_ok : checkTreeNode 11 72 14 [1,3,13,6,5,9,0,7,10,2] [8] [] t212321 = true := by
  decide +kernel
def t212320 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212320_ok : checkTreeNode 11 72 14 [1,3,0,6,5,9,0,7,10,2] [13,8] [] t212320 = true := by
  decide +kernel
def t212319 : CertTree := (.conflictDup 3 6 6 9)
theorem t212319_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,7,9,8,2] [12] [] t212319 = true := by
  decide +kernel
def t212318 : CertTree := (.conflictDup 2 4 7 10)
theorem t212318_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,7,9,8,2] [12] [] t212318 = true := by
  decide +kernel
def t212317 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212317_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,7,9,8,2] [13,12] [] t212317 = true := by
  decide +kernel
def t212316 : CertTree := (.conflictDup 4 7 7 9)
theorem t212316_ok : checkTreeNode 11 72 14 [1,3,0,6,5,9,7,13,8,2] [12] [] t212316 = true := by
  decide +kernel
def t212315 : CertTree := (.conflictDup 1 3 5 7)
theorem t212315_ok : checkTreeNode 11 72 14 [1,3,13,6,5,9,7,0,8,2] [12] [] t212315 = true := by
  decide +kernel
def t212314 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212314_ok : checkTreeNode 11 72 14 [1,3,0,6,5,9,7,0,8,2] [13,12] [] t212314 = true := by
  decide +kernel
def t212313 : CertTree := (.branch false t222423 [(5,t222424),(7,t222425)])
theorem t212313_ok : checkTreeNode 11 72 14 [1,3,9,6,5,0,7,0,8,2] [] [] t212313 = true := by
  dsimp only [t212313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222423_ok,t222424_ok,t222425_ok]
  decide +kernel
def t212312 : CertTree := (.branch false t222421 [(2,t222422)])
theorem t212312_ok : checkTreeNode 11 72 14 [1,3,0,6,5,7,13,9,8,2] [] [] t212312 = true := by
  dsimp only [t212312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222421_ok,t222422_ok]
  decide +kernel
def t212311 : CertTree := (.conflictDup 2 4 7 10)
theorem t212311_ok : checkTreeNode 11 72 14 [1,3,13,6,5,7,0,9,8,2] [] [] t212311 = true := by
  decide +kernel
def t212310 : CertTree := (.branch false t222418 [(2,t222419),(6,t222420)])
theorem t212310_ok : checkTreeNode 11 72 14 [1,3,0,6,5,7,0,9,8,2] [13] [] t212310 = true := by
  dsimp only [t212310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222418_ok,t222419_ok,t222420_ok]
  decide +kernel
def t212309 : CertTree := (.conflictDup 4 7 7 9)
theorem t212309_ok : checkTreeNode 11 72 14 [1,3,0,6,5,7,9,13,8,2] [] [] t212309 = true := by
  decide +kernel
def t212308 : CertTree := (.conflictDup 1 3 5 7)
theorem t212308_ok : checkTreeNode 11 72 14 [1,3,13,6,5,7,9,0,8,2] [] [] t212308 = true := by
  decide +kernel
def t212307 : CertTree := (.branch false t222415 [(2,t222416),(7,t222417)])
theorem t212307_ok : checkTreeNode 11 72 14 [1,3,0,6,5,7,9,0,8,2] [13] [] t212307 = true := by
  dsimp only [t212307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222415_ok,t222416_ok,t222417_ok]
  decide +kernel
def t192539 : CertTree := (.conflictDup 3 5 7 10)
theorem t192539_ok : checkTreeNode 11 72 13 [1,3,0,12,5,6,10,8,7,2] [] [] t192539 = true := by
  decide +kernel
def t192538 : CertTree := (.conflictDup 1 3 7 9)
theorem t192538_ok : checkTreeNode 11 72 13 [1,3,12,0,5,6,10,8,7,2] [] [] t192538 = true := by
  decide +kernel
def t192537 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t192537_ok : checkTreeNode 11 72 13 [1,3,0,0,5,6,10,8,7,2] [12] [] t192537 = true := by
  decide +kernel
def t192536 : CertTree := (.advance 1 3 t212358)
theorem t192536_ok : checkTreeNode 11 72 13 [1,3,10,0,5,6,12,8,7,2] [] [] t192536 = true := by
  dsimp only [t192536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212358_ok]
  decide +kernel
def t192535 : CertTree := (.conflictDup 3 5 7 10)
theorem t192535_ok : checkTreeNode 11 72 13 [1,3,10,12,5,6,0,8,7,2] [] [] t192535 = true := by
  decide +kernel
def t192534 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t192534_ok : checkTreeNode 11 72 13 [1,3,10,0,5,6,0,8,7,2] [12] [] t192534 = true := by
  decide +kernel
def t192533 : CertTree := (.conflictDup 3 6 7 10)
theorem t192533_ok : checkTreeNode 11 72 13 [1,3,0,10,5,6,8,12,7,2] [] [] t192533 = true := by
  decide +kernel
def t192532 : CertTree := (.conflictDup 1 3 3 5)
theorem t192532_ok : checkTreeNode 11 72 13 [1,3,12,10,5,6,8,0,7,2] [] [] t192532 = true := by
  decide +kernel
def t192531 : CertTree := (.branch false t212355 [(2,t212356),(7,t212357)])
theorem t192531_ok : checkTreeNode 11 72 13 [1,3,0,10,5,6,8,0,7,2] [12] [] t192531 = true := by
  dsimp only [t192531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212355_ok,t212356_ok,t212357_ok]
  decide +kernel
def t192530 : CertTree := (.conflictDup 4 7 7 10)
theorem t192530_ok : checkTreeNode 11 72 13 [1,3,0,8,5,6,10,12,7,2] [] [] t192530 = true := by
  decide +kernel
def t192529 : CertTree := (.conflictDup 0 3 5 7)
theorem t192529_ok : checkTreeNode 11 72 13 [1,3,12,8,5,6,10,0,7,2] [] [] t192529 = true := by
  decide +kernel
def t192528 : CertTree := (.advance 3 5 t212354)
theorem t192528_ok : checkTreeNode 11 72 13 [1,3,0,8,5,6,10,0,7,2] [12] [] t192528 = true := by
  dsimp only [t192528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212354_ok]
  decide +kernel
def t192527 : CertTree := (.branch false t212352 [(2,t212353)])
theorem t192527_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,12,7,8,2] [] [] t192527 = true := by
  dsimp only [t192527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212352_ok,t212353_ok]
  decide +kernel
def t192526 : CertTree := (.conflictDup 1 3 7 9)
theorem t192526_ok : checkTreeNode 11 72 13 [1,3,12,9,5,6,0,7,8,2] [] [] t192526 = true := by
  decide +kernel
def t192525 : CertTree := (.branch false t212349 [(2,t212350),(6,t212351)])
theorem t192525_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,0,7,8,2] [12] [] t192525 = true := by
  dsimp only [t192525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212349_ok,t212350_ok,t212351_ok]
  decide +kernel
def t192524 : CertTree := (.advance 0 3 t212348)
theorem t192524_ok : checkTreeNode 11 72 13 [1,3,9,0,5,6,0,7,8,2] [] [] t192524 = true := by
  dsimp only [t192524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212348_ok]
  decide +kernel
def t192523 : CertTree := (.conflictDup 3 5 7 9)
theorem t192523_ok : checkTreeNode 11 72 13 [1,3,0,12,5,6,7,9,8,2] [] [] t192523 = true := by
  decide +kernel
def t192522 : CertTree := (.conflictDup 0 3 6 8)
theorem t192522_ok : checkTreeNode 11 72 13 [1,3,12,0,5,6,7,9,8,2] [] [] t192522 = true := by
  decide +kernel
def t192521 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t192521_ok : checkTreeNode 11 72 13 [1,3,0,0,5,6,7,9,8,2] [12] [] t192521 = true := by
  decide +kernel
def t192520 : CertTree := (.conflictDup 3 6 7 9)
theorem t192520_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,7,12,8,2] [] [] t192520 = true := by
  decide +kernel
def t192519 : CertTree := (.advance 5 7 t212347)
theorem t192519_ok : checkTreeNode 11 72 13 [1,3,12,9,5,6,7,0,8,2] [] [] t192519 = true := by
  dsimp only [t192519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212347_ok]
  decide +kernel
def t192518 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t192518_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,7,0,8,2] [12] [] t192518 = true := by
  decide +kernel
def t192517 : CertTree := (.branch false t212344 [(2,t212345),(6,t212346)])
theorem t192517_ok : checkTreeNode 11 72 13 [1,3,0,7,5,6,0,9,8,2] [] [] t192517 = true := by
  dsimp only [t192517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212344_ok,t212345_ok,t212346_ok]
  decide +kernel
def t192516 : CertTree := (.branch false t212341 [(2,t212342),(7,t212343)])
theorem t192516_ok : checkTreeNode 11 72 13 [1,3,0,7,5,6,9,0,8,2] [] [] t192516 = true := by
  dsimp only [t192516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212341_ok,t212342_ok,t212343_ok]
  decide +kernel
def t192515 : CertTree := (.conflictDup 4 6 7 10)
theorem t192515_ok : checkTreeNode 11 72 13 [1,3,0,6,5,12,10,8,7,2] [] [] t192515 = true := by
  decide +kernel
def t192514 : CertTree := (.conflictDup 1 3 7 9)
theorem t192514_ok : checkTreeNode 11 72 13 [1,3,12,6,5,0,10,8,7,2] [] [] t192514 = true := by
  decide +kernel
def t192513 : CertTree := (.branch false t212338 [(2,t212339),(5,t212340)])
theorem t192513_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,10,8,7,2] [12] [] t192513 = true := by
  dsimp only [t192513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212338_ok,t212339_ok,t212340_ok]
  decide +kernel
def t192512 : CertTree := (.conflictDup 4 6 7 9)
theorem t192512_ok : checkTreeNode 11 72 13 [1,3,0,6,5,12,8,10,7,2] [] [] t192512 = true := by
  decide +kernel
def t192511 : CertTree := (.conflictDup 0 5 6 10)
theorem t192511_ok : checkTreeNode 11 72 13 [1,3,12,6,5,0,8,10,7,2] [] [] t192511 = true := by
  decide +kernel
def t192510 : CertTree := (.branch false t212335 [(2,t212336),(5,t212337)])
theorem t192510_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,8,10,7,2] [12] [] t192510 = true := by
  dsimp only [t192510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212335_ok,t212336_ok,t212337_ok]
  decide +kernel
def t192509 : CertTree := (.conflictDup 3 6 7 10)
theorem t192509_ok : checkTreeNode 11 72 13 [1,3,0,6,5,10,8,12,7,2] [] [] t192509 = true := by
  decide +kernel
def t192508 : CertTree := (.conflictDup 2 4 5 7)
theorem t192508_ok : checkTreeNode 11 72 13 [1,3,12,6,5,10,8,0,7,2] [] [] t192508 = true := by
  decide +kernel
def t192507 : CertTree := (.branch false t212332 [(2,t212333),(7,t212334)])
theorem t192507_ok : checkTreeNode 11 72 13 [1,3,0,6,5,10,8,0,7,2] [12] [] t192507 = true := by
  dsimp only [t192507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212332_ok,t212333_ok,t212334_ok]
  decide +kernel
def t192506 : CertTree := (.conflictDup 2 5 7 10)
theorem t192506_ok : checkTreeNode 11 72 13 [1,3,10,6,5,0,8,12,7,2] [] [] t192506 = true := by
  decide +kernel
def t192505 : CertTree := (.conflictDup 0 4 5 7)
theorem t192505_ok : checkTreeNode 11 72 13 [1,3,10,6,5,12,8,0,7,2] [] [] t192505 = true := by
  decide +kernel
def t192504 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192504_ok : checkTreeNode 11 72 13 [1,3,10,6,5,0,8,0,7,2] [12] [] t192504 = true := by
  decide +kernel
def t192503 : CertTree := (.conflictDup 3 6 7 9)
theorem t192503_ok : checkTreeNode 11 72 13 [1,3,0,6,5,8,10,12,7,2] [] [] t192503 = true := by
  decide +kernel
def t192502 : CertTree := (.conflictDup 2 4 5 7)
theorem t192502_ok : checkTreeNode 11 72 13 [1,3,12,6,5,8,10,0,7,2] [] [] t192502 = true := by
  decide +kernel
def t192501 : CertTree := (.advance 4 6 t212331)
theorem t192501_ok : checkTreeNode 11 72 13 [1,3,0,6,5,8,10,0,7,2] [12] [] t192501 = true := by
  dsimp only [t192501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212331_ok]
  decide +kernel
def t192500 : CertTree := (.conflictDup 4 6 7 10)
theorem t192500_ok : checkTreeNode 11 72 13 [1,3,0,6,5,12,9,7,8,2] [] [] t192500 = true := by
  decide +kernel
def t192499 : CertTree := (.conflictDup 1 3 7 9)
theorem t192499_ok : checkTreeNode 11 72 13 [1,3,12,6,5,0,9,7,8,2] [] [] t192499 = true := by
  decide +kernel
def t192498 : CertTree := (.branch false t212328 [(2,t212329),(5,t212330)])
theorem t192498_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,9,7,8,2] [12] [] t192498 = true := by
  dsimp only [t192498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212328_ok,t212329_ok,t212330_ok]
  decide +kernel
def t192497 : CertTree := (.branch false t212326 [(2,t212327)])
theorem t192497_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,12,7,8,2] [] [] t192497 = true := by
  dsimp only [t192497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212326_ok,t212327_ok]
  decide +kernel
def t192496 : CertTree := (.conflictDup 1 3 7 9)
theorem t192496_ok : checkTreeNode 11 72 13 [1,3,12,6,5,9,0,7,8,2] [] [] t192496 = true := by
  decide +kernel
def t192495 : CertTree := (.branch false t212323 [(2,t212324),(6,t212325)])
theorem t192495_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,0,7,8,2] [12] [] t192495 = true := by
  dsimp only [t192495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212323_ok,t212324_ok,t212325_ok]
  decide +kernel
def t192494 : CertTree := (.branch false t212320 [(2,t212321),(6,t212322)])
theorem t192494_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,0,7,10,2] [8] [] t192494 = true := by
  dsimp only [t192494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212320_ok,t212321_ok,t212322_ok]
  decide +kernel
def t192493 : CertTree := (.conflictDup 5 7 7 10)
theorem t192493_ok : checkTreeNode 11 72 13 [1,3,0,6,5,12,7,9,8,2] [] [] t192493 = true := by
  decide +kernel
def t192492 : CertTree := (.conflictDup 1 5 6 10)
theorem t192492_ok : checkTreeNode 11 72 13 [1,3,12,6,5,0,7,9,8,2] [] [] t192492 = true := by
  decide +kernel
def t192491 : CertTree := (.branch false t212317 [(2,t212318),(5,t212319)])
theorem t192491_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,7,9,8,2] [12] [] t192491 = true := by
  dsimp only [t192491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212317_ok,t212318_ok,t212319_ok]
  decide +kernel
def t192490 : CertTree := (.conflictDup 3 6 7 9)
theorem t192490_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,7,12,8,2] [] [] t192490 = true := by
  decide +kernel
def t192489 : CertTree := (.conflictDup 0 3 5 7)
theorem t192489_ok : checkTreeNode 11 72 13 [1,3,12,6,5,9,7,0,8,2] [] [] t192489 = true := by
  decide +kernel
def t192488 : CertTree := (.branch false t212314 [(2,t212315),(7,t212316)])
theorem t192488_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,7,0,8,2] [12] [] t192488 = true := by
  dsimp only [t192488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212314_ok,t212315_ok,t212316_ok]
  decide +kernel
def t192487 : CertTree := (.advance 0 3 t212313)
theorem t192487_ok : checkTreeNode 11 72 13 [1,3,9,6,5,0,7,0,8,2] [] [] t192487 = true := by
  dsimp only [t192487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212313_ok]
  decide +kernel
def t192486 : CertTree := (.branch false t212310 [(2,t212311),(6,t212312)])
theorem t192486_ok : checkTreeNode 11 72 13 [1,3,0,6,5,7,0,9,8,2] [] [] t192486 = true := by
  dsimp only [t192486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212310_ok,t212311_ok,t212312_ok]
  decide +kernel
def t192485 : CertTree := (.branch false t212307 [(2,t212308),(7,t212309)])
theorem t192485_ok : checkTreeNode 11 72 13 [1,3,0,6,5,7,9,0,8,2] [] [] t192485 = true := by
  dsimp only [t192485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212307_ok,t212308_ok,t212309_ok]
  decide +kernel
def t163300 : CertTree := (.branch false t192537 [(2,t192538),(3,t192539)])
theorem t163300_ok : checkTreeNode 11 72 12 [1,3,0,0,5,6,10,8,7,2] [] [] t163300 = true := by
  dsimp only [t163300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192537_ok,t192538_ok,t192539_ok]
  decide +kernel
def t163299 : CertTree := (.branch false t192534 [(3,t192535),(6,t192536)])
theorem t163299_ok : checkTreeNode 11 72 12 [1,3,10,0,5,6,0,8,7,2] [] [] t163299 = true := by
  dsimp only [t163299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192534_ok,t192535_ok,t192536_ok]
  decide +kernel
def t163298 : CertTree := (.branch false t192531 [(2,t192532),(7,t192533)])
theorem t163298_ok : checkTreeNode 11 72 12 [1,3,0,10,5,6,8,0,7,2] [] [] t163298 = true := by
  dsimp only [t163298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192531_ok,t192532_ok,t192533_ok]
  decide +kernel
def t163297 : CertTree := (.branch false t192528 [(2,t192529),(7,t192530)])
theorem t163297_ok : checkTreeNode 11 72 12 [1,3,0,8,5,6,10,0,7,2] [] [] t163297 = true := by
  dsimp only [t163297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192528_ok,t192529_ok,t192530_ok]
  decide +kernel
def t163296 : CertTree := (.branch false t192525 [(2,t192526),(6,t192527)])
theorem t163296_ok : checkTreeNode 11 72 12 [1,3,0,9,5,6,0,7,8,2] [] [] t163296 = true := by
  dsimp only [t163296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192525_ok,t192526_ok,t192527_ok]
  decide +kernel
def t163295 : CertTree := (.advance 1 3 t192524)
theorem t163295_ok : checkTreeNode 11 72 12 [1,3,9,0,5,6,0,7,8,2] [] [] t163295 = true := by
  dsimp only [t163295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192524_ok]
  decide +kernel
def t163294 : CertTree := (.branch false t192521 [(2,t192522),(3,t192523)])
theorem t163294_ok : checkTreeNode 11 72 12 [1,3,0,0,5,6,7,9,8,2] [] [] t163294 = true := by
  dsimp only [t163294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192521_ok,t192522_ok,t192523_ok]
  decide +kernel
def t163293 : CertTree := (.branch false t192518 [(2,t192519),(7,t192520)])
theorem t163293_ok : checkTreeNode 11 72 12 [1,3,0,9,5,6,7,0,8,2] [] [] t163293 = true := by
  dsimp only [t163293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192518_ok,t192519_ok,t192520_ok]
  decide +kernel
def t163292 : CertTree := (.advance 3 5 t192517)
theorem t163292_ok : checkTreeNode 11 72 12 [1,3,0,7,5,6,0,9,8,2] [] [] t163292 = true := by
  dsimp only [t163292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192517_ok]
  decide +kernel
def t163291 : CertTree := (.advance 3 5 t192516)
theorem t163291_ok : checkTreeNode 11 72 12 [1,3,0,7,5,6,9,0,8,2] [] [] t163291 = true := by
  dsimp only [t163291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192516_ok]
  decide +kernel
def t163290 : CertTree := (.branch false t192513 [(2,t192514),(5,t192515)])
theorem t163290_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,10,8,7,2] [] [] t163290 = true := by
  dsimp only [t163290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192513_ok,t192514_ok,t192515_ok]
  decide +kernel
def t163289 : CertTree := (.branch false t192510 [(2,t192511),(5,t192512)])
theorem t163289_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,8,10,7,2] [] [] t163289 = true := by
  dsimp only [t163289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192510_ok,t192511_ok,t192512_ok]
  decide +kernel
def t163288 : CertTree := (.branch false t192507 [(2,t192508),(7,t192509)])
theorem t163288_ok : checkTreeNode 11 72 12 [1,3,0,6,5,10,8,0,7,2] [] [] t163288 = true := by
  dsimp only [t163288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192507_ok,t192508_ok,t192509_ok]
  decide +kernel
def t163287 : CertTree := (.branch false t192504 [(5,t192505),(7,t192506)])
theorem t163287_ok : checkTreeNode 11 72 12 [1,3,10,6,5,0,8,0,7,2] [] [] t163287 = true := by
  dsimp only [t163287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192504_ok,t192505_ok,t192506_ok]
  decide +kernel
def t163286 : CertTree := (.branch false t192501 [(2,t192502),(7,t192503)])
theorem t163286_ok : checkTreeNode 11 72 12 [1,3,0,6,5,8,10,0,7,2] [] [] t163286 = true := by
  dsimp only [t163286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192501_ok,t192502_ok,t192503_ok]
  decide +kernel
def t163285 : CertTree := (.branch false t192498 [(2,t192499),(5,t192500)])
theorem t163285_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,9,7,8,2] [] [] t163285 = true := by
  dsimp only [t163285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192498_ok,t192499_ok,t192500_ok]
  decide +kernel
def t163284 : CertTree := (.branch false t192495 [(2,t192496),(6,t192497)])
theorem t163284_ok : checkTreeNode 11 72 12 [1,3,0,6,5,9,0,7,8,2] [] [] t163284 = true := by
  dsimp only [t163284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192495_ok,t192496_ok,t192497_ok]
  decide +kernel
def t163283 : CertTree := (.advance 8 10 t192494)
theorem t163283_ok : checkTreeNode 11 72 12 [1,3,0,6,5,9,0,7,10,2] [8] [] t163283 = true := by
  dsimp only [t163283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192494_ok]
  decide +kernel
def t163282 : CertTree := (.branch false t192491 [(2,t192492),(5,t192493)])
theorem t163282_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,7,9,8,2] [] [] t163282 = true := by
  dsimp only [t163282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192491_ok,t192492_ok,t192493_ok]
  decide +kernel
def t163281 : CertTree := (.branch false t192488 [(2,t192489),(7,t192490)])
theorem t163281_ok : checkTreeNode 11 72 12 [1,3,0,6,5,9,7,0,8,2] [] [] t163281 = true := by
  dsimp only [t163281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192488_ok,t192489_ok,t192490_ok]
  decide +kernel
def t163280 : CertTree := (.advance 1 3 t192487)
theorem t163280_ok : checkTreeNode 11 72 12 [1,3,9,6,5,0,7,0,8,2] [] [] t163280 = true := by
  dsimp only [t163280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192487_ok]
  decide +kernel
def t163279 : CertTree := (.advance 4 6 t192486)
theorem t163279_ok : checkTreeNode 11 72 12 [1,3,0,6,5,7,0,9,8,2] [] [] t163279 = true := by
  dsimp only [t163279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192486_ok]
  decide +kernel
def t163278 : CertTree := (.advance 4 6 t192485)
theorem t163278_ok : checkTreeNode 11 72 12 [1,3,0,6,5,7,9,0,8,2] [] [] t163278 = true := by
  dsimp only [t163278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192485_ok]
  decide +kernel
def t126760 : CertTree := (.advance 4 6 t163300)
theorem t126760_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,10,8,7,2] [] [] t126760 = true := by
  dsimp only [t126760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163300_ok]
  decide +kernel
def t126759 : CertTree := (.conflictDup 3 5 7 9)
theorem t126759_ok : checkTreeNode 11 72 11 [1,3,0,10,5,6,0,8,7,2] [] [] t126759 = true := by
  decide +kernel
def t126758 : CertTree := (.advance 4 6 t163299)
theorem t126758_ok : checkTreeNode 11 72 11 [1,3,10,0,5,6,0,8,7,2] [] [] t126758 = true := by
  dsimp only [t126758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163299_ok]
  decide +kernel
def t126757 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t126757_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,0,8,7,2] [10] [] t126757 = true := by
  decide +kernel
def t126756 : CertTree := (.conflictDup 4 7 7 10)
theorem t126756_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,8,10,7,2] [] [] t126756 = true := by
  decide +kernel
def t126755 : CertTree := (.advance 4 6 t163298)
theorem t126755_ok : checkTreeNode 11 72 11 [1,3,0,10,5,6,8,0,7,2] [] [] t126755 = true := by
  dsimp only [t126755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163298_ok]
  decide +kernel
def t126754 : CertTree := (.conflictDup 0 3 5 7)
theorem t126754_ok : checkTreeNode 11 72 11 [1,3,10,0,5,6,8,0,7,2] [] [] t126754 = true := by
  decide +kernel
def t126753 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t126753_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,8,0,7,2] [10] [] t126753 = true := by
  decide +kernel
def t126752 : CertTree := (.conflictDup 3 6 7 10)
theorem t126752_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,10,7,2] [] [] t126752 = true := by
  decide +kernel
def t126751 : CertTree := (.advance 4 6 t163297)
theorem t126751_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,10,0,7,2] [] [] t126751 = true := by
  dsimp only [t126751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163297_ok]
  decide +kernel
def t126750 : CertTree := (.conflictDup 1 3 3 5)
theorem t126750_ok : checkTreeNode 11 72 11 [1,3,10,8,5,6,0,0,7,2] [] [] t126750 = true := by
  decide +kernel
def t126749 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t126749_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,0,7,2] [10] [] t126749 = true := by
  decide +kernel
def t126748 : CertTree := (.advance 4 6 t163296)
theorem t126748_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,0,7,8,2] [] [] t126748 = true := by
  dsimp only [t126748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163296_ok]
  decide +kernel
def t126747 : CertTree := (.advance 4 6 t163295)
theorem t126747_ok : checkTreeNode 11 72 11 [1,3,9,0,5,6,0,7,8,2] [] [] t126747 = true := by
  dsimp only [t126747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163295_ok]
  decide +kernel
def t126746 : CertTree := (.conflictDup 1 3 8 10)
theorem t126746_ok : checkTreeNode 11 72 11 [1,3,9,0,5,6,8,7,10,2] [] [] t126746 = true := by
  decide +kernel
def t126745 : CertTree := (.conflictDup 3 5 6 8)
theorem t126745_ok : checkTreeNode 11 72 11 [1,3,9,10,5,6,8,7,0,2] [] [] t126745 = true := by
  decide +kernel
def t126744 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t126744_ok : checkTreeNode 11 72 11 [1,3,9,0,5,6,8,7,0,2] [10] [] t126744 = true := by
  decide +kernel
def t126743 : CertTree := (.conflictDup 3 6 7 10)
theorem t126743_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,9,7,10,2] [] [] t126743 = true := by
  decide +kernel
def t126742 : CertTree := (.conflictDup 0 4 5 8)
theorem t126742_ok : checkTreeNode 11 72 11 [1,3,10,8,5,6,9,7,0,2] [] [] t126742 = true := by
  decide +kernel
def t126741 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126741_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,9,7,0,2] [10] [] t126741 = true := by
  decide +kernel
def t126740 : CertTree := (.conflictDup 3 6 7 10)
theorem t126740_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,7,10,2] [9] [] t126740 = true := by
  decide +kernel
def t126739 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126739_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,10,7,0,2] [9] [] t126739 = true := by
  decide +kernel
def t126738 : CertTree := (.conflictDup 1 3 3 5)
theorem t126738_ok : checkTreeNode 11 72 11 [1,3,10,8,5,6,0,7,0,2] [9] [] t126738 = true := by
  decide +kernel
def t126737 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126737_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,7,0,2] [10,9] [] t126737 = true := by
  decide +kernel
def t126736 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t126736_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,0,7,10,2] [8] [] t126736 = true := by
  decide +kernel
def t126735 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126735_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,10,7,0,2] [8] [] t126735 = true := by
  decide +kernel
def t126734 : CertTree := (.conflictDup 0 3 3 5)
theorem t126734_ok : checkTreeNode 11 72 11 [1,3,10,9,5,6,0,7,0,2] [8] [] t126734 = true := by
  decide +kernel
def t126733 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126733_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,0,7,0,2] [10,8] [] t126733 = true := by
  decide +kernel
def t126732 : CertTree := (.advance 4 6 t163294)
theorem t126732_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,7,9,8,2] [] [] t126732 = true := by
  dsimp only [t126732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163294_ok]
  decide +kernel
def t126731 : CertTree := (.advance 4 6 t163293)
theorem t126731_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,7,0,8,2] [] [] t126731 = true := by
  dsimp only [t126731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163293_ok]
  decide +kernel
def t126730 : CertTree := (.conflictDup 3 6 7 10)
theorem t126730_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,7,8,10,2] [] [] t126730 = true := by
  decide +kernel
def t126729 : CertTree := (.conflictDup 1 3 5 7)
theorem t126729_ok : checkTreeNode 11 72 11 [1,3,10,9,5,6,7,8,0,2] [] [] t126729 = true := by
  decide +kernel
def t126728 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126728_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,7,8,0,2] [10] [] t126728 = true := by
  decide +kernel
def t126727 : CertTree := (.advance 4 6 t163292)
theorem t126727_ok : checkTreeNode 11 72 11 [1,3,0,7,5,6,0,9,8,2] [] [] t126727 = true := by
  dsimp only [t126727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163292_ok]
  decide +kernel
def t126726 : CertTree := (.advance 4 6 t163291)
theorem t126726_ok : checkTreeNode 11 72 11 [1,3,0,7,5,6,9,0,8,2] [] [] t126726 = true := by
  dsimp only [t126726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163291_ok]
  decide +kernel
def t126725 : CertTree := (.conflictDup 3 5 8 10)
theorem t126725_ok : checkTreeNode 11 72 11 [1,3,0,7,5,6,9,8,10,2] [] [] t126725 = true := by
  decide +kernel
def t126724 : CertTree := (.conflictDup 2 4 6 8)
theorem t126724_ok : checkTreeNode 11 72 11 [1,3,10,7,5,6,9,8,0,2] [] [] t126724 = true := by
  decide +kernel
def t126723 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126723_ok : checkTreeNode 11 72 11 [1,3,0,7,5,6,9,8,0,2] [10] [] t126723 = true := by
  decide +kernel
def t126722 : CertTree := (.conflictDup 3 5 8 10)
theorem t126722_ok : checkTreeNode 11 72 11 [1,3,0,7,5,6,8,9,10,2] [] [] t126722 = true := by
  decide +kernel
def t126721 : CertTree := (.conflictDup 2 4 6 8)
theorem t126721_ok : checkTreeNode 11 72 11 [1,3,10,7,5,6,8,9,0,2] [] [] t126721 = true := by
  decide +kernel
def t126720 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126720_ok : checkTreeNode 11 72 11 [1,3,0,7,5,6,8,9,0,2] [10] [] t126720 = true := by
  decide +kernel
def t126719 : CertTree := (.advance 3 5 t163290)
theorem t126719_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,10,8,7,2] [] [] t126719 = true := by
  dsimp only [t126719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163290_ok]
  decide +kernel
def t126718 : CertTree := (.conflictDup 4 6 7 9)
theorem t126718_ok : checkTreeNode 11 72 11 [1,3,0,6,5,10,0,8,7,2] [] [] t126718 = true := by
  decide +kernel
def t126717 : CertTree := (.dual 16 [(1,p 0x153c73143188),(1,p 0x113c63143188),(7,p 0x1e318c)] [])
theorem t126717_ok : checkTreeNode 11 72 11 [1,3,10,6,5,0,0,8,7,2] [] [] t126717 = true := by
  decide +kernel
def t126716 : CertTree := (.dual 16 [(1,p 0x153c731431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t126716_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,0,8,7,2] [10] [] t126716 = true := by
  decide +kernel
def t126715 : CertTree := (.advance 3 5 t163289)
theorem t126715_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,8,10,7,2] [] [] t126715 = true := by
  dsimp only [t126715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163289_ok]
  decide +kernel
def t126714 : CertTree := (.advance 3 5 t163288)
theorem t126714_ok : checkTreeNode 11 72 11 [1,3,0,6,5,10,8,0,7,2] [] [] t126714 = true := by
  dsimp only [t126714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163288_ok]
  decide +kernel
def t126713 : CertTree := (.advance 3 5 t163287)
theorem t126713_ok : checkTreeNode 11 72 11 [1,3,10,6,5,0,8,0,7,2] [] [] t126713 = true := by
  dsimp only [t126713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163287_ok]
  decide +kernel
def t126712 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t126712_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,8,0,7,2] [10] [] t126712 = true := by
  decide +kernel
def t126711 : CertTree := (.conflictDup 3 6 7 10)
theorem t126711_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,10,7,2] [] [] t126711 = true := by
  decide +kernel
def t126710 : CertTree := (.advance 3 5 t163286)
theorem t126710_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,10,0,7,2] [] [] t126710 = true := by
  dsimp only [t126710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163286_ok]
  decide +kernel
def t126709 : CertTree := (.conflictDup 1 3 4 6)
theorem t126709_ok : checkTreeNode 11 72 11 [1,3,10,6,5,8,0,0,7,2] [] [] t126709 = true := by
  decide +kernel
def t126708 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t126708_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,0,7,2] [10] [] t126708 = true := by
  decide +kernel
def t126707 : CertTree := (.advance 3 5 t163285)
theorem t126707_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,9,7,8,2] [] [] t126707 = true := by
  dsimp only [t126707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163285_ok]
  decide +kernel
def t126706 : CertTree := (.advance 3 5 t163284)
theorem t126706_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,0,7,8,2] [] [] t126706 = true := by
  dsimp only [t126706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163284_ok]
  decide +kernel
def t126705 : CertTree := (.conflictDup 5 7 7 9)
theorem t126705_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,8,7,10,2] [] [] t126705 = true := by
  decide +kernel
def t126704 : CertTree := (.conflictDup 1 5 5 8)
theorem t126704_ok : checkTreeNode 11 72 11 [1,3,10,6,5,9,8,7,0,2] [] [] t126704 = true := by
  decide +kernel
def t126703 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t126703_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,8,7,0,2] [10] [] t126703 = true := by
  decide +kernel
def t126702 : CertTree := (.conflictDup 3 6 7 10)
theorem t126702_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,9,7,10,2] [] [] t126702 = true := by
  decide +kernel
def t126701 : CertTree := (.conflictDup 2 4 6 8)
theorem t126701_ok : checkTreeNode 11 72 11 [1,3,10,6,5,8,9,7,0,2] [] [] t126701 = true := by
  decide +kernel
def t126700 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t126700_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,9,7,0,2] [10] [] t126700 = true := by
  decide +kernel
def t126699 : CertTree := (.conflictDup 3 6 7 10)
theorem t126699_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,7,10,2] [9] [] t126699 = true := by
  decide +kernel
def t126698 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t126698_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,10,7,0,2] [9] [] t126698 = true := by
  decide +kernel
def t126697 : CertTree := (.conflictDup 1 3 4 6)
theorem t126697_ok : checkTreeNode 11 72 11 [1,3,10,6,5,8,0,7,0,2] [9] [] t126697 = true := by
  decide +kernel
def t126696 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126696_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,7,0,2] [10,9] [] t126696 = true := by
  decide +kernel
def t126695 : CertTree := (.advance 3 5 t163283)
theorem t126695_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,0,7,10,2] [8] [] t126695 = true := by
  dsimp only [t126695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163283_ok]
  decide +kernel
def t126694 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t126694_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,10,7,0,2] [8] [] t126694 = true := by
  decide +kernel
def t126693 : CertTree := (.conflictDup 0 3 4 6)
theorem t126693_ok : checkTreeNode 11 72 11 [1,3,10,6,5,9,0,7,0,2] [8] [] t126693 = true := by
  decide +kernel
def t126692 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126692_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,0,7,0,2] [10,8] [] t126692 = true := by
  decide +kernel
def t126691 : CertTree := (.advance 3 5 t163282)
theorem t126691_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,7,9,8,2] [] [] t126691 = true := by
  dsimp only [t126691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163282_ok]
  decide +kernel
def t126690 : CertTree := (.advance 3 5 t163281)
theorem t126690_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,7,0,8,2] [] [] t126690 = true := by
  dsimp only [t126690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163281_ok]
  decide +kernel
def t126689 : CertTree := (.advance 3 5 t163280)
theorem t126689_ok : checkTreeNode 11 72 11 [1,3,9,6,5,0,7,0,8,2] [] [] t126689 = true := by
  dsimp only [t126689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163280_ok]
  decide +kernel
def t126688 : CertTree := (.conflictDup 3 6 7 10)
theorem t126688_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,7,8,10,2] [] [] t126688 = true := by
  decide +kernel
def t126687 : CertTree := (.conflictDup 1 5 5 8)
theorem t126687_ok : checkTreeNode 11 72 11 [1,3,10,6,5,9,7,8,0,2] [] [] t126687 = true := by
  decide +kernel
def t126686 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t126686_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,7,8,0,2] [10] [] t126686 = true := by
  decide +kernel
def t126685 : CertTree := (.conflictDup 3 6 7 9)
theorem t126685_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,7,9,10,2] [] [] t126685 = true := by
  decide +kernel
def t126684 : CertTree := (.conflictDup 2 4 6 8)
theorem t126684_ok : checkTreeNode 11 72 11 [1,3,10,6,5,8,7,9,0,2] [] [] t126684 = true := by
  decide +kernel
def t126683 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126683_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,7,9,0,2] [10] [] t126683 = true := by
  decide +kernel
def t126682 : CertTree := (.advance 3 5 t163279)
theorem t126682_ok : checkTreeNode 11 72 11 [1,3,0,6,5,7,0,9,8,2] [] [] t126682 = true := by
  dsimp only [t126682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163279_ok]
  decide +kernel
def t126681 : CertTree := (.advance 3 5 t163278)
theorem t126681_ok : checkTreeNode 11 72 11 [1,3,0,6,5,7,9,0,8,2] [] [] t126681 = true := by
  dsimp only [t126681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163278_ok]
  decide +kernel
def t126680 : CertTree := (.conflictDup 4 6 8 10)
theorem t126680_ok : checkTreeNode 11 72 11 [1,3,0,6,5,7,9,8,10,2] [] [] t126680 = true := by
  decide +kernel
def t126679 : CertTree := (.conflictDup 1 5 5 8)
theorem t126679_ok : checkTreeNode 11 72 11 [1,3,10,6,5,7,9,8,0,2] [] [] t126679 = true := by
  decide +kernel
def t126678 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126678_ok : checkTreeNode 11 72 11 [1,3,0,6,5,7,9,8,0,2] [10] [] t126678 = true := by
  decide +kernel
def t126677 : CertTree := (.conflictDup 4 6 8 10)
theorem t126677_ok : checkTreeNode 11 72 11 [1,3,0,6,5,7,8,9,10,2] [] [] t126677 = true := by
  decide +kernel
def t126676 : CertTree := (.conflictDup 1 5 5 8)
theorem t126676_ok : checkTreeNode 11 72 11 [1,3,10,6,5,7,8,9,0,2] [] [] t126676 = true := by
  decide +kernel
def t126675 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126675_ok : checkTreeNode 11 72 11 [1,3,0,6,5,7,8,9,0,2] [10] [] t126675 = true := by
  decide +kernel
def t87568 : CertTree := (.branch false t126757 [(2,t126758),(3,t126759),(6,t126760)])
theorem t87568_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,8,7,2] [] [] t87568 = true := by
  dsimp only [t87568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126757_ok,t126758_ok,t126759_ok,t126760_ok]
  decide +kernel
def t87567 : CertTree := (.branch false t126753 [(2,t126754),(3,t126755),(7,t126756)])
theorem t87567_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,8,0,7,2] [] [] t87567 = true := by
  dsimp only [t87567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126753_ok,t126754_ok,t126755_ok,t126756_ok]
  decide +kernel
def t87566 : CertTree := (.branch false t126749 [(2,t126750),(6,t126751),(7,t126752)])
theorem t87566_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,0,0,7,2] [] [] t87566 = true := by
  dsimp only [t87566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126749_ok,t126750_ok,t126751_ok,t126752_ok]
  decide +kernel
def t87565 : CertTree := (.conflictDup 5 7 7 9)
theorem t87565_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,9,7,8,2] [] [] t87565 = true := by
  decide +kernel
def t87564 : CertTree := (.advance 8 10 t126748)
theorem t87564_ok : checkTreeNode 11 72 10 [1,3,0,9,5,6,0,7,8,2] [] [] t87564 = true := by
  dsimp only [t87564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126748_ok]
  decide +kernel
def t87563 : CertTree := (.advance 8 10 t126747)
theorem t87563_ok : checkTreeNode 11 72 10 [1,3,9,0,5,6,0,7,8,2] [] [] t87563 = true := by
  dsimp only [t87563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126747_ok]
  decide +kernel
def t87562 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t87562_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,7,8,2] [9] [] t87562 = true := by
  decide +kernel
def t87561 : CertTree := (.conflictDup 4 6 8 10)
theorem t87561_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,8,7,9,2] [] [] t87561 = true := by
  decide +kernel
def t87560 : CertTree := (.conflictDup 3 5 5 7)
theorem t87560_ok : checkTreeNode 11 72 10 [1,3,0,9,5,6,8,7,0,2] [] [] t87560 = true := by
  decide +kernel
def t87559 : CertTree := (.branch false t126744 [(3,t126745),(8,t126746)])
theorem t87559_ok : checkTreeNode 11 72 10 [1,3,9,0,5,6,8,7,0,2] [] [] t87559 = true := by
  dsimp only [t87559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126744_ok,t126745_ok,t126746_ok]
  decide +kernel
def t87558 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87558_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,8,7,0,2] [9] [] t87558 = true := by
  decide +kernel
def t87557 : CertTree := (.conflictDup 4 6 8 10)
theorem t87557_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,0,7,9,2] [] [] t87557 = true := by
  decide +kernel
def t87556 : CertTree := (.branch false t126741 [(2,t126742),(8,t126743)])
theorem t87556_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,9,7,0,2] [] [] t87556 = true := by
  dsimp only [t87556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126741_ok,t126742_ok,t126743_ok]
  decide +kernel
def t87555 : CertTree := (.conflictDup 0 3 3 5)
theorem t87555_ok : checkTreeNode 11 72 10 [1,3,9,8,5,6,0,7,0,2] [] [] t87555 = true := by
  decide +kernel
def t87554 : CertTree := (.branch false t126737 [(2,t126738),(6,t126739),(8,t126740)])
theorem t87554_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,0,7,0,2] [9] [] t87554 = true := by
  dsimp only [t87554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126737_ok,t126738_ok,t126739_ok,t126740_ok]
  decide +kernel
def t87553 : CertTree := (.conflictDup 4 6 8 10)
theorem t87553_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,7,9,2] [8] [] t87553 = true := by
  decide +kernel
def t87552 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f34618830c2),(555,p 0xa94940d1c318818c2),(556,p 0xa94940b1c318818c2)] [])
theorem t87552_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,9,7,0,2] [8] [] t87552 = true := by
  decide +kernel
def t87551 : CertTree := (.branch false t126733 [(2,t126734),(6,t126735),(8,t126736)])
theorem t87551_ok : checkTreeNode 11 72 10 [1,3,0,9,5,6,0,7,0,2] [8] [] t87551 = true := by
  dsimp only [t87551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126733_ok,t126734_ok,t126735_ok,t126736_ok]
  decide +kernel
def t87550 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t87550_ok : checkTreeNode 11 72 10 [1,3,9,0,5,6,0,7,0,2] [8] [] t87550 = true := by
  decide +kernel
def t87549 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t87549_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,7,0,2] [9,8] [] t87549 = true := by
  decide +kernel
def t87548 : CertTree := (.advance 8 10 t126732)
theorem t87548_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,7,9,8,2] [] [] t87548 = true := by
  dsimp only [t87548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126732_ok]
  decide +kernel
def t87547 : CertTree := (.advance 8 10 t126731)
theorem t87547_ok : checkTreeNode 11 72 10 [1,3,0,9,5,6,7,0,8,2] [] [] t87547 = true := by
  dsimp only [t87547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126731_ok]
  decide +kernel
def t87546 : CertTree := (.conflictDup 0 3 5 7)
theorem t87546_ok : checkTreeNode 11 72 10 [1,3,9,0,5,6,7,0,8,2] [] [] t87546 = true := by
  decide +kernel
def t87545 : CertTree := (.dual 10000 [(1111,p 0xa90838b1c318818c2),(2222,p 0x10840b1c318818c2),(3334,p 0x84202108)] [])
theorem t87545_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,7,0,8,2] [9] [] t87545 = true := by
  decide +kernel
def t87544 : CertTree := (.conflictDup 4 6 8 10)
theorem t87544_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,7,8,9,2] [] [] t87544 = true := by
  decide +kernel
def t87543 : CertTree := (.branch false t126728 [(2,t126729),(8,t126730)])
theorem t87543_ok : checkTreeNode 11 72 10 [1,3,0,9,5,6,7,8,0,2] [] [] t87543 = true := by
  dsimp only [t87543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126728_ok,t126729_ok,t126730_ok]
  decide +kernel
def t87542 : CertTree := (.conflictDup 0 3 5 7)
theorem t87542_ok : checkTreeNode 11 72 10 [1,3,9,0,5,6,7,8,0,2] [] [] t87542 = true := by
  decide +kernel
def t87541 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87541_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,7,8,0,2] [9] [] t87541 = true := by
  decide +kernel
def t87540 : CertTree := (.advance 8 10 t126727)
theorem t87540_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,9,8,2] [] [] t87540 = true := by
  dsimp only [t87540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126727_ok]
  decide +kernel
def t87539 : CertTree := (.advance 8 10 t126726)
theorem t87539_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,9,0,8,2] [] [] t87539 = true := by
  dsimp only [t87539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126726_ok]
  decide +kernel
def t87538 : CertTree := (.conflictDup 1 3 3 5)
theorem t87538_ok : checkTreeNode 11 72 10 [1,3,9,7,5,6,0,0,8,2] [] [] t87538 = true := by
  decide +kernel
def t87537 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t87537_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,0,8,2] [9] [] t87537 = true := by
  decide +kernel
def t87536 : CertTree := (.conflictDup 4 6 8 10)
theorem t87536_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,8,9,2] [] [] t87536 = true := by
  decide +kernel
def t87535 : CertTree := (.branch false t126723 [(2,t126724),(8,t126725)])
theorem t87535_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,9,8,0,2] [] [] t87535 = true := by
  dsimp only [t87535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126723_ok,t126724_ok,t126725_ok]
  decide +kernel
def t87534 : CertTree := (.conflictDup 1 3 3 5)
theorem t87534_ok : checkTreeNode 11 72 10 [1,3,9,7,5,6,0,8,0,2] [] [] t87534 = true := by
  decide +kernel
def t87533 : CertTree := (.dual 9998 [(833,p 0x54a4a0a90730839439c834618830c2),(2500,p 0xa4a439ce)] [])
theorem t87533_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,8,0,2] [9] [] t87533 = true := by
  decide +kernel
def t87532 : CertTree := (.conflictDup 4 6 8 10)
theorem t87532_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,8,0,9,2] [] [] t87532 = true := by
  decide +kernel
def t87531 : CertTree := (.branch false t126720 [(2,t126721),(8,t126722)])
theorem t87531_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,8,9,0,2] [] [] t87531 = true := by
  dsimp only [t87531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126720_ok,t126721_ok,t126722_ok]
  decide +kernel
def t87530 : CertTree := (.conflictDup 1 4 4 7)
theorem t87530_ok : checkTreeNode 11 72 10 [1,3,9,7,5,6,8,0,0,2] [] [] t87530 = true := by
  decide +kernel
def t87529 : CertTree := (.dual 10000 [(556,p 0x2aa948388418420a2c518828c2),(555,p 0x1554a41c420c2c518828c2),(1667,p 0x2a4210)] [])
theorem t87529_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,8,0,0,2] [9] [] t87529 = true := by
  decide +kernel
def t87528 : CertTree := (.branch false t126716 [(2,t126717),(5,t126718),(6,t126719)])
theorem t87528_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,8,7,2] [] [] t87528 = true := by
  dsimp only [t87528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126716_ok,t126717_ok,t126718_ok,t126719_ok]
  decide +kernel
def t87527 : CertTree := (.branch false t126712 [(2,t126713),(5,t126714),(7,t126715)])
theorem t87527_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,8,0,7,2] [] [] t87527 = true := by
  dsimp only [t87527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126712_ok,t126713_ok,t126714_ok,t126715_ok]
  decide +kernel
def t87526 : CertTree := (.branch false t126708 [(2,t126709),(6,t126710),(7,t126711)])
theorem t87526_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,0,0,7,2] [] [] t87526 = true := by
  dsimp only [t87526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126708_ok,t126709_ok,t126710_ok,t126711_ok]
  decide +kernel
def t87525 : CertTree := (.advance 8 10 t126707)
theorem t87525_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,9,7,8,2] [] [] t87525 = true := by
  dsimp only [t87525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126707_ok]
  decide +kernel
def t87524 : CertTree := (.advance 8 10 t126706)
theorem t87524_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,0,7,8,2] [] [] t87524 = true := by
  dsimp only [t87524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126706_ok]
  decide +kernel
def t87523 : CertTree := (.conflictDup 2 4 7 9)
theorem t87523_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,0,7,8,2] [] [] t87523 = true := by
  decide +kernel
def t87522 : CertTree := (.dual 4 [(1,p 0x89a318a24318818c2),(2,p 0x1e318c)] [])
theorem t87522_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,7,8,2] [9] [] t87522 = true := by
  decide +kernel
def t87521 : CertTree := (.conflictDup 3 5 8 10)
theorem t87521_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,8,7,9,2] [] [] t87521 = true := by
  decide +kernel
def t87520 : CertTree := (.branch false t126703 [(2,t126704),(8,t126705)])
theorem t87520_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,8,7,0,2] [] [] t87520 = true := by
  dsimp only [t87520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126703_ok,t126704_ok,t126705_ok]
  decide +kernel
def t87519 : CertTree := (.conflictDup 2 4 6 8)
theorem t87519_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,8,7,0,2] [] [] t87519 = true := by
  decide +kernel
def t87518 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87518_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,8,7,0,2] [9] [] t87518 = true := by
  decide +kernel
def t87517 : CertTree := (.conflictDup 3 5 8 10)
theorem t87517_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,0,7,9,2] [] [] t87517 = true := by
  decide +kernel
def t87516 : CertTree := (.branch false t126700 [(2,t126701),(8,t126702)])
theorem t87516_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,9,7,0,2] [] [] t87516 = true := by
  dsimp only [t87516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126700_ok,t126701_ok,t126702_ok]
  decide +kernel
def t87515 : CertTree := (.conflictDup 0 3 4 6)
theorem t87515_ok : checkTreeNode 11 72 10 [1,3,9,6,5,8,0,7,0,2] [] [] t87515 = true := by
  decide +kernel
def t87514 : CertTree := (.branch false t126696 [(2,t126697),(6,t126698),(8,t126699)])
theorem t87514_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,0,7,0,2] [9] [] t87514 = true := by
  dsimp only [t87514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126696_ok,t126697_ok,t126698_ok,t126699_ok]
  decide +kernel
def t87513 : CertTree := (.conflictDup 3 5 8 10)
theorem t87513_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,7,9,2] [8] [] t87513 = true := by
  decide +kernel
def t87512 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87512_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,9,7,0,2] [8] [] t87512 = true := by
  decide +kernel
def t87511 : CertTree := (.branch false t126692 [(2,t126693),(6,t126694),(8,t126695)])
theorem t87511_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,0,7,0,2] [8] [] t87511 = true := by
  dsimp only [t87511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126692_ok,t126693_ok,t126694_ok,t126695_ok]
  decide +kernel
def t87510 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t87510_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,0,7,0,2] [8] [] t87510 = true := by
  decide +kernel
def t87509 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t87509_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,7,0,2] [9,8] [] t87509 = true := by
  decide +kernel
def t87508 : CertTree := (.advance 8 10 t126691)
theorem t87508_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,9,8,2] [] [] t87508 = true := by
  dsimp only [t87508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126691_ok]
  decide +kernel
def t87507 : CertTree := (.advance 8 10 t126690)
theorem t87507_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,7,0,8,2] [] [] t87507 = true := by
  dsimp only [t87507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126690_ok]
  decide +kernel
def t87506 : CertTree := (.advance 8 10 t126689)
theorem t87506_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,7,0,8,2] [] [] t87506 = true := by
  dsimp only [t87506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126689_ok]
  decide +kernel
def t87505 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t87505_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,0,8,2] [9] [] t87505 = true := by
  decide +kernel
def t87504 : CertTree := (.conflictDup 3 5 8 10)
theorem t87504_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,8,9,2] [] [] t87504 = true := by
  decide +kernel
def t87503 : CertTree := (.branch false t126686 [(2,t126687),(8,t126688)])
theorem t87503_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,7,8,0,2] [] [] t87503 = true := by
  dsimp only [t87503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126686_ok,t126687_ok,t126688_ok]
  decide +kernel
def t87502 : CertTree := (.conflictDup 2 4 6 8)
theorem t87502_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,7,8,0,2] [] [] t87502 = true := by
  decide +kernel
def t87501 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87501_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,8,0,2] [9] [] t87501 = true := by
  decide +kernel
def t87500 : CertTree := (.conflictDup 3 5 8 10)
theorem t87500_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,7,0,9,2] [] [] t87500 = true := by
  decide +kernel
def t87499 : CertTree := (.branch false t126683 [(2,t126684),(8,t126685)])
theorem t87499_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,7,9,0,2] [] [] t87499 = true := by
  dsimp only [t87499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126683_ok,t126684_ok,t126685_ok]
  decide +kernel
def t87498 : CertTree := (.conflictDup 2 4 5 7)
theorem t87498_ok : checkTreeNode 11 72 10 [1,3,9,6,5,8,7,0,0,2] [] [] t87498 = true := by
  decide +kernel
def t87497 : CertTree := (.dual 10000 [(556,p 0x2aa948388418420a2c518828c2),(555,p 0x1554a41c420c2c518828c2),(1667,p 0x2a4210)] [])
theorem t87497_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,7,0,0,2] [9] [] t87497 = true := by
  decide +kernel
def t87496 : CertTree := (.advance 8 10 t126682)
theorem t87496_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,9,8,2] [] [] t87496 = true := by
  dsimp only [t87496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126682_ok]
  decide +kernel
def t87495 : CertTree := (.advance 8 10 t126681)
theorem t87495_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,9,0,8,2] [] [] t87495 = true := by
  dsimp only [t87495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126681_ok]
  decide +kernel
def t87494 : CertTree := (.conflictDup 1 3 4 6)
theorem t87494_ok : checkTreeNode 11 72 10 [1,3,9,6,5,7,0,0,8,2] [] [] t87494 = true := by
  decide +kernel
def t87493 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t87493_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,0,8,2] [9] [] t87493 = true := by
  decide +kernel
def t87492 : CertTree := (.conflictDup 3 5 8 10)
theorem t87492_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,8,9,2] [] [] t87492 = true := by
  decide +kernel
def t87491 : CertTree := (.branch false t126678 [(2,t126679),(8,t126680)])
theorem t87491_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,9,8,0,2] [] [] t87491 = true := by
  dsimp only [t87491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126678_ok,t126679_ok,t126680_ok]
  decide +kernel
def t87490 : CertTree := (.conflictDup 1 3 4 6)
theorem t87490_ok : checkTreeNode 11 72 10 [1,3,9,6,5,7,0,8,0,2] [] [] t87490 = true := by
  decide +kernel
def t87489 : CertTree := (.dual 10001 [(781,p 0x54a4a0a90730839439c834518828c2),(313,p 0x1529282239cc2c418820c2),(2031,p 0xa4a439ce)] [])
theorem t87489_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,8,0,2] [9] [] t87489 = true := by
  decide +kernel
def t87488 : CertTree := (.conflictDup 3 5 8 10)
theorem t87488_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,8,0,9,2] [] [] t87488 = true := by
  decide +kernel
def t87487 : CertTree := (.branch false t126675 [(2,t126676),(8,t126677)])
theorem t87487_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,8,9,0,2] [] [] t87487 = true := by
  dsimp only [t87487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126675_ok,t126676_ok,t126677_ok]
  decide +kernel
def t87486 : CertTree := (.conflictDup 2 4 5 7)
theorem t87486_ok : checkTreeNode 11 72 10 [1,3,9,6,5,7,8,0,0,2] [] [] t87486 = true := by
  decide +kernel
def t87485 : CertTree := (.dual 10000 [(556,p 0x2aa948388418420a2c518828c2),(555,p 0x1554a41c420c2c518828c2),(1667,p 0x2a4210)] [])
theorem t87485_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,8,0,0,2] [9] [] t87485 = true := by
  decide +kernel
def t52558 : CertTree := (.advance 8 10 t87568)
theorem t52558_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,8,7,2] [] [] t52558 = true := by
  dsimp only [t52558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87568_ok]
  decide +kernel
def t52557 : CertTree := (.advance 8 10 t87567)
theorem t52557_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,8,0,7,2] [] [] t52557 = true := by
  dsimp only [t52557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87567_ok]
  decide +kernel
def t52556 : CertTree := (.advance 8 10 t87566)
theorem t52556_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,0,0,7,2] [] [] t52556 = true := by
  dsimp only [t52556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87566_ok]
  decide +kernel
def t52555 : CertTree := (.conflictDup 1 3 4 6)
theorem t52555_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,0,0,7,2] [] [] t52555 = true := by
  decide +kernel
def t52554 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t52554_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,0,7,2] [8] [] t52554 = true := by
  decide +kernel
def t52553 : CertTree := (.branch false t87562 [(2,t87563),(3,t87564),(6,t87565)])
theorem t52553_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,7,8,2] [] [] t52553 = true := by
  dsimp only [t52553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87562_ok,t87563_ok,t87564_ok,t87565_ok]
  decide +kernel
def t52552 : CertTree := (.branch false t87558 [(2,t87559),(3,t87560),(8,t87561)])
theorem t52552_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,8,7,0,2] [] [] t52552 = true := by
  dsimp only [t52552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87558_ok,t87559_ok,t87560_ok,t87561_ok]
  decide +kernel
def t52551 : CertTree := (.branch false t87554 [(2,t87555),(6,t87556),(8,t87557)])
theorem t52551_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,0,7,0,2] [] [] t52551 = true := by
  dsimp only [t52551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87554_ok,t87555_ok,t87556_ok,t87557_ok]
  decide +kernel
def t52550 : CertTree := (.conflictDup 1 3 4 6)
theorem t52550_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,0,7,0,2] [] [] t52550 = true := by
  decide +kernel
def t52549 : CertTree := (.branch false t87549 [(2,t87550),(3,t87551),(6,t87552),(8,t87553)])
theorem t52549_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,7,0,2] [8] [] t52549 = true := by
  dsimp only [t52549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87549_ok,t87550_ok,t87551_ok,t87552_ok,t87553_ok]
  decide +kernel
def t52548 : CertTree := (.branch false t87545 [(2,t87546),(3,t87547),(7,t87548)])
theorem t52548_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,7,0,8,2] [] [] t52548 = true := by
  dsimp only [t52548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87545_ok,t87546_ok,t87547_ok,t87548_ok]
  decide +kernel
def t52547 : CertTree := (.branch false t87541 [(2,t87542),(3,t87543),(8,t87544)])
theorem t52547_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,7,8,0,2] [] [] t52547 = true := by
  dsimp only [t52547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87541_ok,t87542_ok,t87543_ok,t87544_ok]
  decide +kernel
def t52546 : CertTree := (.conflictDup 3 5 5 7)
theorem t52546_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,7,0,0,2] [] [] t52546 = true := by
  decide +kernel
def t52545 : CertTree := (.conflictDup 1 3 4 6)
theorem t52545_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,7,0,0,2] [] [] t52545 = true := by
  decide +kernel
def t52544 : CertTree := (.dual 10001 [(435,p 0xaaa520e210610828f2c518828c2),(435,p 0x2aa90838d1c318818c2),(1304,p 0x2a990838b1c318818c2),(869,p 0x1521081618c6)] [])
theorem t52544_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,7,0,0,2] [8] [] t52544 = true := by
  decide +kernel
def t52543 : CertTree := (.branch false t87537 [(2,t87538),(6,t87539),(7,t87540)])
theorem t52543_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,0,0,8,2] [] [] t52543 = true := by
  dsimp only [t52543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87537_ok,t87538_ok,t87539_ok,t87540_ok]
  decide +kernel
def t52542 : CertTree := (.branch false t87533 [(2,t87534),(6,t87535),(8,t87536)])
theorem t52542_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,0,8,0,2] [] [] t52542 = true := by
  dsimp only [t52542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87533_ok,t87534_ok,t87535_ok,t87536_ok]
  decide +kernel
def t52541 : CertTree := (.branch false t87529 [(2,t87530),(7,t87531),(8,t87532)])
theorem t52541_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,8,0,0,2] [] [] t52541 = true := by
  dsimp only [t52541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87529_ok,t87530_ok,t87531_ok,t87532_ok]
  decide +kernel
def t52540 : CertTree := (.conflictDup 1 3 4 6)
theorem t52540_ok : checkTreeNode 11 72 9 [1,3,8,7,5,6,0,0,0,2] [] [] t52540 = true := by
  decide +kernel
def t52539 : CertTree := (.dual 5000 [(341,p 0xaaaa90730839439c834518828c2),(227,p 0x55544739839ca2c418820c2),(1023,p 0xaa239ce)] [])
theorem t52539_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,0,0,0,2] [8] [] t52539 = true := by
  decide +kernel
def t52538 : CertTree := (.advance 8 10 t87528)
theorem t52538_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,8,7,2] [] [] t52538 = true := by
  dsimp only [t52538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87528_ok]
  decide +kernel
def t52537 : CertTree := (.advance 8 10 t87527)
theorem t52537_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,8,0,7,2] [] [] t52537 = true := by
  dsimp only [t52537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87527_ok]
  decide +kernel
def t52536 : CertTree := (.advance 8 10 t87526)
theorem t52536_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,0,0,7,2] [] [] t52536 = true := by
  dsimp only [t52536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87526_ok]
  decide +kernel
def t52535 : CertTree := (.conflictDup 1 3 3 5)
theorem t52535_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,0,0,7,2] [] [] t52535 = true := by
  decide +kernel
def t52534 : CertTree := (.dual 10000 [(1111,p 0x5533c731431882c518828c2),(4445,p 0x89e318c)] [])
theorem t52534_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,0,7,2] [8] [] t52534 = true := by
  decide +kernel
def t52533 : CertTree := (.branch false t87522 [(2,t87523),(5,t87524),(6,t87525)])
theorem t52533_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,7,8,2] [] [] t52533 = true := by
  dsimp only [t52533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87522_ok,t87523_ok,t87524_ok,t87525_ok]
  decide +kernel
def t52532 : CertTree := (.branch false t87518 [(2,t87519),(5,t87520),(8,t87521)])
theorem t52532_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,8,7,0,2] [] [] t52532 = true := by
  dsimp only [t52532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87518_ok,t87519_ok,t87520_ok,t87521_ok]
  decide +kernel
def t52531 : CertTree := (.branch false t87514 [(2,t87515),(6,t87516),(8,t87517)])
theorem t52531_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,0,7,0,2] [] [] t52531 = true := by
  dsimp only [t52531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87514_ok,t87515_ok,t87516_ok,t87517_ok]
  decide +kernel
def t52530 : CertTree := (.conflictDup 1 3 3 5)
theorem t52530_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,0,7,0,2] [] [] t52530 = true := by
  decide +kernel
def t52529 : CertTree := (.branch false t87509 [(2,t87510),(5,t87511),(6,t87512),(8,t87513)])
theorem t52529_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,7,0,2] [8] [] t52529 = true := by
  dsimp only [t52529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87509_ok,t87510_ok,t87511_ok,t87512_ok,t87513_ok]
  decide +kernel
def t52528 : CertTree := (.branch false t87505 [(2,t87506),(5,t87507),(7,t87508)])
theorem t52528_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,7,0,8,2] [] [] t52528 = true := by
  dsimp only [t52528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87505_ok,t87506_ok,t87507_ok,t87508_ok]
  decide +kernel
def t52527 : CertTree := (.branch false t87501 [(2,t87502),(5,t87503),(8,t87504)])
theorem t52527_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,7,8,0,2] [] [] t52527 = true := by
  dsimp only [t52527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87501_ok,t87502_ok,t87503_ok,t87504_ok]
  decide +kernel
def t52526 : CertTree := (.branch false t87497 [(2,t87498),(7,t87499),(8,t87500)])
theorem t52526_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,7,0,0,2] [] [] t52526 = true := by
  dsimp only [t52526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87497_ok,t87498_ok,t87499_ok,t87500_ok]
  decide +kernel
def t52525 : CertTree := (.conflictDup 1 3 3 5)
theorem t52525_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,7,0,0,2] [] [] t52525 = true := by
  decide +kernel
def t52524 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44731439882c518828c2),(1667,p 0x548420318c)] [])
theorem t52524_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,7,0,0,2] [8] [] t52524 = true := by
  decide +kernel
def t52523 : CertTree := (.branch false t87493 [(2,t87494),(6,t87495),(7,t87496)])
theorem t52523_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,0,0,8,2] [] [] t52523 = true := by
  dsimp only [t52523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87493_ok,t87494_ok,t87495_ok,t87496_ok]
  decide +kernel
def t52522 : CertTree := (.branch false t87489 [(2,t87490),(6,t87491),(8,t87492)])
theorem t52522_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,0,8,0,2] [] [] t52522 = true := by
  dsimp only [t52522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87489_ok,t87490_ok,t87491_ok,t87492_ok]
  decide +kernel
def t52521 : CertTree := (.branch false t87485 [(2,t87486),(7,t87487),(8,t87488)])
theorem t52521_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,8,0,0,2] [] [] t52521 = true := by
  dsimp only [t52521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87485_ok,t87486_ok,t87487_ok,t87488_ok]
  decide +kernel
def t52520 : CertTree := (.conflictDup 0 3 4 6)
theorem t52520_ok : checkTreeNode 11 72 9 [1,3,8,6,5,7,0,0,0,2] [] [] t52520 = true := by
  decide +kernel
def t52519 : CertTree := (.dual 5000 [(341,p 0xaaaa90730839439c834518828c2),(227,p 0x55544739839ca2c418820c2),(1023,p 0xaa239ce)] [])
theorem t52519_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,0,0,0,2] [8] [] t52519 = true := by
  decide +kernel
def t26920 : CertTree := (.branch false t52554 [(2,t52555),(3,t52556),(6,t52557),(7,t52558)])
theorem t26920_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,0,7,2] [] [] t26920 = true := by
  dsimp only [t26920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52554_ok,t52555_ok,t52556_ok,t52557_ok,t52558_ok]
  decide +kernel
def t26919 : CertTree := (.branch false t52549 [(2,t52550),(3,t52551),(6,t52552),(8,t52553)])
theorem t26919_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,7,0,2] [] [] t26919 = true := by
  dsimp only [t26919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52549_ok,t52550_ok,t52551_ok,t52552_ok,t52553_ok]
  decide +kernel
def t26918 : CertTree := (.branch false t52544 [(2,t52545),(3,t52546),(7,t52547),(8,t52548)])
theorem t26918_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,7,0,0,2] [] [] t26918 = true := by
  dsimp only [t26918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52544_ok,t52545_ok,t52546_ok,t52547_ok,t52548_ok]
  decide +kernel
def t26917 : CertTree := (.branch false t52539 [(2,t52540),(6,t52541),(7,t52542),(8,t52543)])
theorem t26917_ok : checkTreeNode 11 72 8 [1,3,0,7,5,6,0,0,0,2] [] [] t26917 = true := by
  dsimp only [t26917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52539_ok,t52540_ok,t52541_ok,t52542_ok,t52543_ok]
  decide +kernel
def t26916 : CertTree := (.conflictDup 0 3 4 6)
theorem t26916_ok : checkTreeNode 11 72 8 [1,3,7,0,5,6,0,0,0,2] [] [] t26916 = true := by
  decide +kernel
def t26915 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t26915_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,0,0,2] [7] [] t26915 = true := by
  decide +kernel
def t26914 : CertTree := (.branch false t52534 [(2,t52535),(5,t52536),(6,t52537),(7,t52538)])
theorem t26914_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,0,7,2] [] [] t26914 = true := by
  dsimp only [t26914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52534_ok,t52535_ok,t52536_ok,t52537_ok,t52538_ok]
  decide +kernel
def t26913 : CertTree := (.branch false t52529 [(2,t52530),(5,t52531),(6,t52532),(8,t52533)])
theorem t26913_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,7,0,2] [] [] t26913 = true := by
  dsimp only [t26913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52529_ok,t52530_ok,t52531_ok,t52532_ok,t52533_ok]
  decide +kernel
def t26912 : CertTree := (.branch false t52524 [(2,t52525),(5,t52526),(7,t52527),(8,t52528)])
theorem t26912_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,7,0,0,2] [] [] t26912 = true := by
  dsimp only [t26912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52524_ok,t52525_ok,t52526_ok,t52527_ok,t52528_ok]
  decide +kernel
def t26911 : CertTree := (.branch false t52519 [(2,t52520),(6,t52521),(7,t52522),(8,t52523)])
theorem t26911_ok : checkTreeNode 11 72 8 [1,3,0,6,5,7,0,0,0,2] [] [] t26911 = true := by
  dsimp only [t26911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52519_ok,t52520_ok,t52521_ok,t52522_ok,t52523_ok]
  decide +kernel
def t26910 : CertTree := (.conflictDup 0 3 3 5)
theorem t26910_ok : checkTreeNode 11 72 8 [1,3,7,6,5,0,0,0,0,2] [] [] t26910 = true := by
  decide +kernel
def t26909 : CertTree := (.dual 10 [(1,p 0x1555544731439882c518828c2),(1,p 0x1544f34631418c6),(1,p 0x2a89e318c)] [])
theorem t26909_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,0,0,2] [7] [] t26909 = true := by
  decide +kernel
def t11076 : CertTree := (.branch false t26915 [(2,t26916),(3,t26917),(6,t26918),(7,t26919),(8,t26920)])
theorem t11076_ok : checkTreeNode 11 72 7 [1,3,0,0,5,6,0,0,0,2] [] [] t11076 = true := by
  dsimp only [t11076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26915_ok,t26916_ok,t26917_ok,t26918_ok,t26919_ok,t26920_ok]
  decide +kernel
def t11075 : CertTree := (.branch false t26909 [(2,t26910),(5,t26911),(6,t26912),(7,t26913),(8,t26914)])
theorem t11075_ok : checkTreeNode 11 72 7 [1,3,0,6,5,0,0,0,0,2] [] [] t11075 = true := by
  dsimp only [t11075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26909_ok,t26910_ok,t26911_ok,t26912_ok,t26913_ok,t26914_ok]
  decide +kernel
end Pure11L72
