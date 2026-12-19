import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208974 : CertTree := (.conflictDup 2 4 8 11)
theorem t208974_ok : checkTreeNode 12 85 16 [1,3,15,7,6,5,14,9,12,8,2] [] [] t208974 = true := by
  decide +kernel
def t208973 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208973_ok : checkTreeNode 12 85 16 [1,3,0,7,6,5,14,9,12,8,2] [15] [] t208973 = true := by
  decide +kernel
def t208972 : CertTree := (.conflictDup 3 7 7 9)
theorem t208972_ok : checkTreeNode 12 85 16 [1,3,0,7,6,5,9,12,15,8,2] [] [] t208972 = true := by
  decide +kernel
def t208971 : CertTree := (.conflictDup 0 4 5 8)
theorem t208971_ok : checkTreeNode 12 85 16 [1,3,15,7,6,5,9,12,0,8,2] [] [] t208971 = true := by
  decide +kernel
def t208970 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208970_ok : checkTreeNode 12 85 16 [1,3,0,7,6,5,9,12,0,8,2] [15] [] t208970 = true := by
  decide +kernel
def t208969 : CertTree := (.conflictDup 1 3 8 10)
theorem t208969_ok : checkTreeNode 12 85 16 [1,3,15,6,8,5,12,10,11,7,2] [] [] t208969 = true := by
  decide +kernel
def t208968 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208968_ok : checkTreeNode 12 85 16 [1,3,0,6,8,5,12,10,11,7,2] [15] [] t208968 = true := by
  decide +kernel
def t204245 : CertTree := (.conflictDup 3 7 7 11)
theorem t204245_ok : checkTreeNode 12 85 15 [1,3,0,14,6,5,7,13,9,8,2] [] [] t204245 = true := by
  decide +kernel
def t204244 : CertTree := (.conflictDup 1 3 8 10)
theorem t204244_ok : checkTreeNode 12 85 15 [1,3,14,0,6,5,7,13,9,8,2] [] [] t204244 = true := by
  decide +kernel
def t204243 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t204243_ok : checkTreeNode 12 85 15 [1,3,0,0,6,5,7,13,9,8,2] [14] [] t204243 = true := by
  decide +kernel
def t204242 : CertTree := (.conflictDup 3 6 8 11)
theorem t204242_ok : checkTreeNode 12 85 15 [1,3,0,13,6,5,7,9,14,8,2] [] [] t204242 = true := by
  decide +kernel
def t204241 : CertTree := (.conflictDup 2 4 4 8)
theorem t204241_ok : checkTreeNode 12 85 15 [1,3,14,13,6,5,7,9,0,8,2] [] [] t204241 = true := by
  decide +kernel
def t204240 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204240_ok : checkTreeNode 12 85 15 [1,3,0,13,6,5,7,9,0,8,2] [14] [] t204240 = true := by
  decide +kernel
def t204239 : CertTree := (.conflictDup 6 8 8 10)
theorem t204239_ok : checkTreeNode 12 85 15 [1,3,0,9,6,5,7,14,13,8,2] [] [] t204239 = true := by
  decide +kernel
def t204238 : CertTree := (.conflictDup 2 4 8 11)
theorem t204238_ok : checkTreeNode 12 85 15 [1,3,14,9,6,5,7,0,13,8,2] [] [] t204238 = true := by
  decide +kernel
def t204237 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204237_ok : checkTreeNode 12 85 15 [1,3,0,9,6,5,7,0,13,8,2] [14] [] t204237 = true := by
  decide +kernel
def t204236 : CertTree := (.conflictDup 5 7 8 11)
theorem t204236_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,14,12,9,8,2] [] [] t204236 = true := by
  decide +kernel
def t204235 : CertTree := (.conflictDup 1 3 8 10)
theorem t204235_ok : checkTreeNode 12 85 15 [1,3,14,7,6,5,0,12,9,8,2] [] [] t204235 = true := by
  decide +kernel
def t204234 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204234_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,0,12,9,8,2] [14] [] t204234 = true := by
  decide +kernel
def t204233 : CertTree := (.branch false t208973 [(2,t208974)])
theorem t204233_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,14,9,12,8,2] [] [] t204233 = true := by
  dsimp only [t204233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208973_ok,t208974_ok]
  decide +kernel
def t204232 : CertTree := (.conflictDup 0 5 7 11)
theorem t204232_ok : checkTreeNode 12 85 15 [1,3,14,7,6,5,0,9,12,8,2] [] [] t204232 = true := by
  decide +kernel
def t204231 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204231_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,0,9,12,8,2] [14] [] t204231 = true := by
  decide +kernel
def t204230 : CertTree := (.conflictDup 4 7 7 9)
theorem t204230_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,12,9,14,8,2] [] [] t204230 = true := by
  decide +kernel
def t204229 : CertTree := (.conflictDup 2 4 6 8)
theorem t204229_ok : checkTreeNode 12 85 15 [1,3,14,7,6,5,12,9,0,8,2] [] [] t204229 = true := by
  decide +kernel
def t204228 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204228_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,12,9,0,8,2] [14] [] t204228 = true := by
  decide +kernel
def t204227 : CertTree := (.branch false t208970 [(2,t208971),(8,t208972)])
theorem t204227_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,9,12,0,8,2] [] [] t204227 = true := by
  dsimp only [t204227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208970_ok,t208971_ok,t208972_ok]
  decide +kernel
def t204226 : CertTree := (.conflictDup 5 7 8 10)
theorem t204226_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,14,8,9,10,2] [] [] t204226 = true := by
  decide +kernel
def t204225 : CertTree := (.conflictDup 2 4 8 11)
theorem t204225_ok : checkTreeNode 12 85 15 [1,3,14,7,6,5,0,8,9,10,2] [] [] t204225 = true := by
  decide +kernel
def t204224 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204224_ok : checkTreeNode 12 85 15 [1,3,0,7,6,5,0,8,9,10,2] [14] [] t204224 = true := by
  decide +kernel
def t204223 : CertTree := (.branch false t208968 [(2,t208969)])
theorem t204223_ok : checkTreeNode 12 85 15 [1,3,0,6,8,5,12,10,11,7,2] [] [] t204223 = true := by
  dsimp only [t204223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208968_ok,t208969_ok]
  decide +kernel
def t192771 : CertTree := (.branch false t204243 [(2,t204244),(3,t204245)])
theorem t192771_ok : checkTreeNode 12 85 14 [1,3,0,0,6,5,7,13,9,8,2] [] [] t192771 = true := by
  dsimp only [t192771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204243_ok,t204244_ok,t204245_ok]
  decide +kernel
def t192770 : CertTree := (.conflictDup 3 5 8 11)
theorem t192770_ok : checkTreeNode 12 85 14 [1,3,0,13,6,5,7,0,9,8,2] [] [] t192770 = true := by
  decide +kernel
def t192769 : CertTree := (.conflictDup 0 3 8 10)
theorem t192769_ok : checkTreeNode 12 85 14 [1,3,13,0,6,5,7,0,9,8,2] [] [] t192769 = true := by
  decide +kernel
def t192768 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t192768_ok : checkTreeNode 12 85 14 [1,3,0,0,6,5,7,0,9,8,2] [13] [] t192768 = true := by
  decide +kernel
def t192767 : CertTree := (.conflictDup 5 8 8 10)
theorem t192767_ok : checkTreeNode 12 85 14 [1,3,0,0,6,5,7,9,13,8,2] [] [] t192767 = true := by
  decide +kernel
def t192766 : CertTree := (.branch false t204240 [(2,t204241),(8,t204242)])
theorem t192766_ok : checkTreeNode 12 85 14 [1,3,0,13,6,5,7,9,0,8,2] [] [] t192766 = true := by
  dsimp only [t192766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204240_ok,t204241_ok,t204242_ok]
  decide +kernel
def t192765 : CertTree := (.conflictDup 1 3 6 8)
theorem t192765_ok : checkTreeNode 12 85 14 [1,3,13,0,6,5,7,9,0,8,2] [] [] t192765 = true := by
  decide +kernel
def t192764 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t192764_ok : checkTreeNode 12 85 14 [1,3,0,0,6,5,7,9,0,8,2] [13] [] t192764 = true := by
  decide +kernel
def t192763 : CertTree := (.branch false t204237 [(2,t204238),(7,t204239)])
theorem t192763_ok : checkTreeNode 12 85 14 [1,3,0,9,6,5,7,0,13,8,2] [] [] t192763 = true := by
  dsimp only [t192763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204237_ok,t204238_ok,t204239_ok]
  decide +kernel
def t192762 : CertTree := (.conflictDup 3 6 6 8)
theorem t192762_ok : checkTreeNode 12 85 14 [1,3,0,9,6,5,7,13,0,8,2] [] [] t192762 = true := by
  decide +kernel
def t192761 : CertTree := (.dual 1 [(1,p 0x264210)] [])
theorem t192761_ok : checkTreeNode 12 85 14 [1,3,13,9,6,5,7,0,0,8,2] [] [] t192761 = true := by
  decide +kernel
def t192760 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t192760_ok : checkTreeNode 12 85 14 [1,3,0,9,6,5,7,0,0,8,2] [13] [] t192760 = true := by
  decide +kernel
def t192759 : CertTree := (.branch false t204234 [(2,t204235),(6,t204236)])
theorem t192759_ok : checkTreeNode 12 85 14 [1,3,0,7,6,5,0,12,9,8,2] [] [] t192759 = true := by
  dsimp only [t192759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204234_ok,t204235_ok,t204236_ok]
  decide +kernel
def t192758 : CertTree := (.branch false t204231 [(2,t204232),(6,t204233)])
theorem t192758_ok : checkTreeNode 12 85 14 [1,3,0,7,6,5,0,9,12,8,2] [] [] t192758 = true := by
  dsimp only [t192758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204231_ok,t204232_ok,t204233_ok]
  decide +kernel
def t192757 : CertTree := (.branch false t204228 [(2,t204229),(8,t204230)])
theorem t192757_ok : checkTreeNode 12 85 14 [1,3,0,7,6,5,12,9,0,8,2] [] [] t192757 = true := by
  dsimp only [t192757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204228_ok,t204229_ok,t204230_ok]
  decide +kernel
def t192756 : CertTree := (.advance 5 7 t204227)
theorem t192756_ok : checkTreeNode 12 85 14 [1,3,0,7,6,5,9,12,0,8,2] [] [] t192756 = true := by
  dsimp only [t192756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204227_ok]
  decide +kernel
def t192755 : CertTree := (.branch false t204224 [(2,t204225),(6,t204226)])
theorem t192755_ok : checkTreeNode 12 85 14 [1,3,0,7,6,5,0,8,9,10,2] [] [] t192755 = true := by
  dsimp only [t192755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204224_ok,t204225_ok,t204226_ok]
  decide +kernel
def t192754 : CertTree := (.conflictDup 2 4 8 10)
theorem t192754_ok : checkTreeNode 12 85 14 [1,3,13,6,11,5,10,8,12,7,2] [] [] t192754 = true := by
  decide +kernel
def t192753 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t192753_ok : checkTreeNode 12 85 14 [1,3,0,6,11,5,10,8,12,7,2] [13] [] t192753 = true := by
  decide +kernel
def t192752 : CertTree := (.advance 3 5 t204223)
theorem t192752_ok : checkTreeNode 12 85 14 [1,3,0,6,8,5,12,10,11,7,2] [] [] t192752 = true := by
  dsimp only [t192752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204223_ok]
  decide +kernel
def t169358 : CertTree := (.branch false t192768 [(2,t192769),(3,t192770),(7,t192771)])
theorem t169358_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,7,0,9,8,2] [] [] t169358 = true := by
  dsimp only [t169358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192768_ok,t192769_ok,t192770_ok,t192771_ok]
  decide +kernel
def t169357 : CertTree := (.branch false t192764 [(2,t192765),(3,t192766),(8,t192767)])
theorem t169357_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,7,9,0,8,2] [] [] t169357 = true := by
  dsimp only [t169357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192764_ok,t192765_ok,t192766_ok,t192767_ok]
  decide +kernel
def t169356 : CertTree := (.branch false t192760 [(2,t192761),(7,t192762),(8,t192763)])
theorem t169356_ok : checkTreeNode 12 85 13 [1,3,0,9,6,5,7,0,0,8,2] [] [] t169356 = true := by
  dsimp only [t169356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192760_ok,t192761_ok,t192762_ok,t192763_ok]
  decide +kernel
def t169355 : CertTree := (.advance 3 5 t192759)
theorem t169355_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,0,12,9,8,2] [] [] t169355 = true := by
  dsimp only [t169355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192759_ok]
  decide +kernel
def t169354 : CertTree := (.conflictDup 5 7 8 10)
theorem t169354_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,12,0,9,8,2] [] [] t169354 = true := by
  decide +kernel
def t169353 : CertTree := (.conflictDup 2 4 8 11)
theorem t169353_ok : checkTreeNode 12 85 13 [1,3,12,7,6,5,0,0,9,8,2] [] [] t169353 = true := by
  decide +kernel
def t169352 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t169352_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,0,0,9,8,2] [12] [] t169352 = true := by
  decide +kernel
def t169351 : CertTree := (.advance 3 5 t192758)
theorem t169351_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,0,9,12,8,2] [] [] t169351 = true := by
  dsimp only [t169351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192758_ok]
  decide +kernel
def t169350 : CertTree := (.advance 3 5 t192757)
theorem t169350_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,12,9,0,8,2] [] [] t169350 = true := by
  dsimp only [t169350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192757_ok]
  decide +kernel
def t169349 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t169349_ok : checkTreeNode 12 85 13 [1,3,12,7,6,5,0,9,0,8,2] [] [] t169349 = true := by
  decide +kernel
def t169348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169348_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,0,9,0,8,2] [12] [] t169348 = true := by
  decide +kernel
def t169347 : CertTree := (.conflictDup 4 7 8 10)
theorem t169347_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,9,0,12,8,2] [] [] t169347 = true := by
  decide +kernel
def t169346 : CertTree := (.advance 3 5 t192756)
theorem t169346_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,9,12,0,8,2] [] [] t169346 = true := by
  dsimp only [t169346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192756_ok]
  decide +kernel
def t169345 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t169345_ok : checkTreeNode 12 85 13 [1,3,12,7,6,5,9,0,0,8,2] [] [] t169345 = true := by
  decide +kernel
def t169344 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169344_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,9,0,0,8,2] [12] [] t169344 = true := by
  decide +kernel
def t169343 : CertTree := (.advance 3 5 t192755)
theorem t169343_ok : checkTreeNode 12 85 13 [1,3,0,7,6,5,0,8,9,10,2] [] [] t169343 = true := by
  dsimp only [t169343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192755_ok]
  decide +kernel
def t169342 : CertTree := (.conflictDup 4 6 8 11)
theorem t169342_ok : checkTreeNode 12 85 13 [1,3,0,6,12,5,11,10,8,7,2] [] [] t169342 = true := by
  decide +kernel
def t169341 : CertTree := (.conflictDup 1 3 8 10)
theorem t169341_ok : checkTreeNode 12 85 13 [1,3,12,6,0,5,11,10,8,7,2] [] [] t169341 = true := by
  decide +kernel
def t169340 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169340_ok : checkTreeNode 12 85 13 [1,3,0,6,0,5,11,10,8,7,2] [12] [] t169340 = true := by
  decide +kernel
def t169339 : CertTree := (.branch false t192753 [(2,t192754)])
theorem t169339_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,10,8,12,7,2] [] [] t169339 = true := by
  dsimp only [t169339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192753_ok,t192754_ok]
  decide +kernel
def t169338 : CertTree := (.conflictDup 2 4 6 8)
theorem t169338_ok : checkTreeNode 12 85 13 [1,3,12,6,11,5,10,8,0,7,2] [] [] t169338 = true := by
  decide +kernel
def t169337 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169337_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,10,8,0,7,2] [12] [] t169337 = true := by
  decide +kernel
def t169336 : CertTree := (.conflictDup 6 8 8 11)
theorem t169336_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,12,8,11,7,2] [] [] t169336 = true := by
  decide +kernel
def t169335 : CertTree := (.conflictDup 2 4 8 10)
theorem t169335_ok : checkTreeNode 12 85 13 [1,3,12,6,10,5,0,8,11,7,2] [] [] t169335 = true := by
  decide +kernel
def t169334 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169334_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,0,8,11,7,2] [12] [] t169334 = true := by
  decide +kernel
def t169333 : CertTree := (.conflictDup 3 6 7 9)
theorem t169333_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,8,10,12,7,2] [] [] t169333 = true := by
  decide +kernel
def t169332 : CertTree := (.conflictDup 2 4 6 8)
theorem t169332_ok : checkTreeNode 12 85 13 [1,3,12,6,11,5,8,10,0,7,2] [] [] t169332 = true := by
  decide +kernel
def t169331 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169331_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,8,10,0,7,2] [12] [] t169331 = true := by
  decide +kernel
def t169330 : CertTree := (.conflictDup 0 4 8 11)
theorem t169330_ok : checkTreeNode 12 85 13 [1,3,11,6,0,5,8,10,12,7,2] [] [] t169330 = true := by
  decide +kernel
def t169329 : CertTree := (.conflictDup 3 5 6 8)
theorem t169329_ok : checkTreeNode 12 85 13 [1,3,11,6,12,5,8,10,0,7,2] [] [] t169329 = true := by
  decide +kernel
def t169328 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t169328_ok : checkTreeNode 12 85 13 [1,3,11,6,0,5,8,10,0,7,2] [12] [] t169328 = true := by
  decide +kernel
def t169327 : CertTree := (.conflictDup 6 8 8 11)
theorem t169327_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,8,12,11,7,2] [] [] t169327 = true := by
  decide +kernel
def t169326 : CertTree := (.conflictDup 2 4 8 10)
theorem t169326_ok : checkTreeNode 12 85 13 [1,3,12,6,10,5,8,0,11,7,2] [] [] t169326 = true := by
  decide +kernel
def t169325 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169325_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,8,0,11,7,2] [12] [] t169325 = true := by
  decide +kernel
def t169324 : CertTree := (.conflictDup 3 6 8 11)
theorem t169324_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,8,11,12,7,2] [] [] t169324 = true := by
  decide +kernel
def t169323 : CertTree := (.conflictDup 1 3 4 6)
theorem t169323_ok : checkTreeNode 12 85 13 [1,3,12,6,10,5,8,11,0,7,2] [] [] t169323 = true := by
  decide +kernel
def t169322 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169322_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,8,11,0,7,2] [12] [] t169322 = true := by
  decide +kernel
def t169321 : CertTree := (.advance 4 6 t192752)
theorem t169321_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,12,10,11,7,2] [] [] t169321 = true := by
  dsimp only [t169321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192752_ok]
  decide +kernel
def t169320 : CertTree := (.conflictDup 2 4 8 10)
theorem t169320_ok : checkTreeNode 12 85 13 [1,3,12,6,8,5,0,10,11,7,2] [] [] t169320 = true := by
  decide +kernel
def t169319 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169319_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,0,10,11,7,2] [12] [] t169319 = true := by
  decide +kernel
def t169318 : CertTree := (.conflictDup 6 8 8 11)
theorem t169318_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,11,10,12,7,2] [] [] t169318 = true := by
  decide +kernel
def t169317 : CertTree := (.conflictDup 1 4 6 8)
theorem t169317_ok : checkTreeNode 12 85 13 [1,3,12,6,8,5,11,10,0,7,2] [] [] t169317 = true := by
  decide +kernel
def t169316 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169316_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,11,10,0,7,2] [12] [] t169316 = true := by
  decide +kernel
def t169315 : CertTree := (.conflictDup 4 7 7 9)
theorem t169315_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,12,11,7,2] [] [] t169315 = true := by
  decide +kernel
def t169314 : CertTree := (.conflictDup 2 4 8 10)
theorem t169314_ok : checkTreeNode 12 85 13 [1,3,12,6,8,5,10,0,11,7,2] [] [] t169314 = true := by
  decide +kernel
def t169313 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169313_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,0,11,7,2] [12] [] t169313 = true := by
  decide +kernel
def t169312 : CertTree := (.conflictDup 6 8 8 11)
theorem t169312_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,11,12,7,2] [] [] t169312 = true := by
  decide +kernel
def t169311 : CertTree := (.conflictDup 1 4 6 8)
theorem t169311_ok : checkTreeNode 12 85 13 [1,3,12,6,8,5,10,11,0,7,2] [] [] t169311 = true := by
  decide +kernel
def t169310 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169310_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,11,0,7,2] [12] [] t169310 = true := by
  decide +kernel
def t169309 : CertTree := (.conflictDup 4 6 8 11)
theorem t169309_ok : checkTreeNode 12 85 13 [1,3,0,6,12,5,9,11,7,8,2] [] [] t169309 = true := by
  decide +kernel
def t169308 : CertTree := (.conflictDup 1 3 8 10)
theorem t169308_ok : checkTreeNode 12 85 13 [1,3,12,6,0,5,9,11,7,8,2] [] [] t169308 = true := by
  decide +kernel
def t169307 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169307_ok : checkTreeNode 12 85 13 [1,3,0,6,0,5,9,11,7,8,2] [12] [] t169307 = true := by
  decide +kernel
def t169306 : CertTree := (.conflictDup 5 7 7 9)
theorem t169306_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,12,10,7,9,2] [] [] t169306 = true := by
  decide +kernel
def t169305 : CertTree := (.conflictDup 2 4 8 11)
theorem t169305_ok : checkTreeNode 12 85 13 [1,3,12,6,8,5,0,10,7,9,2] [] [] t169305 = true := by
  decide +kernel
def t169304 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169304_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,0,10,7,9,2] [12] [] t169304 = true := by
  decide +kernel
def t169303 : CertTree := (.conflictDup 3 6 7 9)
theorem t169303_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,12,7,9,2] [] [] t169303 = true := by
  decide +kernel
def t169302 : CertTree := (.conflictDup 2 4 8 11)
theorem t169302_ok : checkTreeNode 12 85 13 [1,3,12,6,8,5,10,0,7,9,2] [] [] t169302 = true := by
  decide +kernel
def t169301 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169301_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,0,7,9,2] [12] [] t169301 = true := by
  decide +kernel
def t134090 : CertTree := (.advance 5 7 t169358)
theorem t134090_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,7,0,9,8,2] [] [] t134090 = true := by
  dsimp only [t134090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169358_ok]
  decide +kernel
def t134089 : CertTree := (.advance 5 7 t169357)
theorem t134089_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,7,9,0,8,2] [] [] t134089 = true := by
  dsimp only [t134089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169357_ok]
  decide +kernel
def t134088 : CertTree := (.advance 5 7 t169356)
theorem t134088_ok : checkTreeNode 12 85 12 [1,3,0,9,6,5,7,0,0,8,2] [] [] t134088 = true := by
  dsimp only [t134088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169356_ok]
  decide +kernel
def t134087 : CertTree := (.branch false t169352 [(2,t169353),(6,t169354),(7,t169355)])
theorem t134087_ok : checkTreeNode 12 85 12 [1,3,0,7,6,5,0,0,9,8,2] [] [] t134087 = true := by
  dsimp only [t134087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169352_ok,t169353_ok,t169354_ok,t169355_ok]
  decide +kernel
def t134086 : CertTree := (.branch false t169348 [(2,t169349),(6,t169350),(8,t169351)])
theorem t134086_ok : checkTreeNode 12 85 12 [1,3,0,7,6,5,0,9,0,8,2] [] [] t134086 = true := by
  dsimp only [t134086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169348_ok,t169349_ok,t169350_ok,t169351_ok]
  decide +kernel
def t134085 : CertTree := (.branch false t169344 [(2,t169345),(7,t169346),(8,t169347)])
theorem t134085_ok : checkTreeNode 12 85 12 [1,3,0,7,6,5,9,0,0,8,2] [] [] t134085 = true := by
  dsimp only [t134085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169344_ok,t169345_ok,t169346_ok,t169347_ok]
  decide +kernel
def t134084 : CertTree := (.advance 9 11 t169343)
theorem t134084_ok : checkTreeNode 12 85 12 [1,3,0,7,6,5,0,8,9,10,2] [] [] t134084 = true := by
  dsimp only [t134084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169343_ok]
  decide +kernel
def t134083 : CertTree := (.branch false t169340 [(2,t169341),(4,t169342)])
theorem t134083_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,11,10,8,7,2] [] [] t134083 = true := by
  dsimp only [t134083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169340_ok,t169341_ok,t169342_ok]
  decide +kernel
def t134082 : CertTree := (.conflictDup 3 5 8 11)
theorem t134082_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,0,10,8,7,2] [] [] t134082 = true := by
  decide +kernel
def t134081 : CertTree := (.conflictDup 2 4 8 11)
theorem t134081_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,0,10,8,7,2] [] [] t134081 = true := by
  decide +kernel
def t134080 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134080_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,0,10,8,7,2] [11] [] t134080 = true := by
  decide +kernel
def t134079 : CertTree := (.conflictDup 6 8 8 11)
theorem t134079_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,11,8,10,7,2] [] [] t134079 = true := by
  decide +kernel
def t134078 : CertTree := (.conflictDup 3 5 8 10)
theorem t134078_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,0,8,10,7,2] [] [] t134078 = true := by
  decide +kernel
def t134077 : CertTree := (.conflictDup 2 4 8 10)
theorem t134077_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,0,8,10,7,2] [] [] t134077 = true := by
  decide +kernel
def t134076 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134076_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,0,8,10,7,2] [11] [] t134076 = true := by
  decide +kernel
def t134075 : CertTree := (.conflictDup 6 8 8 10)
theorem t134075_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,10,8,11,7,2] [] [] t134075 = true := by
  decide +kernel
def t134074 : CertTree := (.branch false t169337 [(2,t169338),(8,t169339)])
theorem t134074_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,10,8,0,7,2] [] [] t134074 = true := by
  dsimp only [t134074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169337_ok,t169338_ok,t169339_ok]
  decide +kernel
def t134073 : CertTree := (.conflictDup 0 3 5 7)
theorem t134073_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,10,8,0,7,2] [] [] t134073 = true := by
  decide +kernel
def t134072 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134072_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,10,8,0,7,2] [11] [] t134072 = true := by
  decide +kernel
def t134071 : CertTree := (.branch false t169334 [(2,t169335),(6,t169336)])
theorem t134071_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,0,8,11,7,2] [] [] t134071 = true := by
  dsimp only [t134071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169334_ok,t169335_ok,t169336_ok]
  decide +kernel
def t134070 : CertTree := (.conflictDup 3 5 5 7)
theorem t134070_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,11,8,0,7,2] [] [] t134070 = true := by
  decide +kernel
def t134069 : CertTree := (.conflictDup 0 3 4 6)
theorem t134069_ok : checkTreeNode 12 85 12 [1,3,11,6,10,5,0,8,0,7,2] [] [] t134069 = true := by
  decide +kernel
def t134068 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134068_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,0,8,0,7,2] [11] [] t134068 = true := by
  decide +kernel
def t134067 : CertTree := (.conflictDup 6 8 8 11)
theorem t134067_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,11,10,7,2] [] [] t134067 = true := by
  decide +kernel
def t134066 : CertTree := (.conflictDup 3 5 8 10)
theorem t134066_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,8,0,10,7,2] [] [] t134066 = true := by
  decide +kernel
def t134065 : CertTree := (.conflictDup 2 4 8 10)
theorem t134065_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,8,0,10,7,2] [] [] t134065 = true := by
  decide +kernel
def t134064 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134064_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,0,10,7,2] [11] [] t134064 = true := by
  decide +kernel
def t134063 : CertTree := (.conflictDup 6 8 8 10)
theorem t134063_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,10,11,7,2] [] [] t134063 = true := by
  decide +kernel
def t134062 : CertTree := (.branch false t169331 [(2,t169332),(8,t169333)])
theorem t134062_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,8,10,0,7,2] [] [] t134062 = true := by
  dsimp only [t134062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169331_ok,t169332_ok,t169333_ok]
  decide +kernel
def t134061 : CertTree := (.branch false t169328 [(4,t169329),(8,t169330)])
theorem t134061_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,8,10,0,7,2] [] [] t134061 = true := by
  dsimp only [t134061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169328_ok,t169329_ok,t169330_ok]
  decide +kernel
def t134060 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134060_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,10,0,7,2] [11] [] t134060 = true := by
  decide +kernel
def t134059 : CertTree := (.branch false t169325 [(2,t169326),(7,t169327)])
theorem t134059_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,8,0,11,7,2] [] [] t134059 = true := by
  dsimp only [t134059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169325_ok,t169326_ok,t169327_ok]
  decide +kernel
def t134058 : CertTree := (.branch false t169322 [(2,t169323),(8,t169324)])
theorem t134058_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,8,11,0,7,2] [] [] t134058 = true := by
  dsimp only [t134058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169322_ok,t169323_ok,t169324_ok]
  decide +kernel
def t134057 : CertTree := (.conflictDup 0 3 4 6)
theorem t134057_ok : checkTreeNode 12 85 12 [1,3,11,6,10,5,8,0,0,7,2] [] [] t134057 = true := by
  decide +kernel
def t134056 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134056_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,8,0,0,7,2] [11] [] t134056 = true := by
  decide +kernel
def t134055 : CertTree := (.branch false t169319 [(2,t169320),(6,t169321)])
theorem t134055_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,0,10,11,7,2] [] [] t134055 = true := by
  dsimp only [t134055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169319_ok,t169320_ok,t169321_ok]
  decide +kernel
def t134054 : CertTree := (.branch false t169316 [(2,t169317),(8,t169318)])
theorem t134054_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,11,10,0,7,2] [] [] t134054 = true := by
  dsimp only [t134054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169316_ok,t169317_ok,t169318_ok]
  decide +kernel
def t134053 : CertTree := (.conflictDup 1 3 3 5)
theorem t134053_ok : checkTreeNode 12 85 12 [1,3,11,6,8,5,0,10,0,7,2] [] [] t134053 = true := by
  decide +kernel
def t134052 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134052_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,0,10,0,7,2] [11] [] t134052 = true := by
  decide +kernel
def t134051 : CertTree := (.branch false t169313 [(2,t169314),(7,t169315)])
theorem t134051_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,0,11,7,2] [] [] t134051 = true := by
  dsimp only [t134051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169313_ok,t169314_ok,t169315_ok]
  decide +kernel
def t134050 : CertTree := (.branch false t169310 [(2,t169311),(8,t169312)])
theorem t134050_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,11,0,7,2] [] [] t134050 = true := by
  dsimp only [t134050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169310_ok,t169311_ok,t169312_ok]
  decide +kernel
def t134049 : CertTree := (.conflictDup 0 3 5 7)
theorem t134049_ok : checkTreeNode 12 85 12 [1,3,11,6,8,5,10,0,0,7,2] [] [] t134049 = true := by
  decide +kernel
def t134048 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134048_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,0,0,7,2] [11] [] t134048 = true := by
  decide +kernel
def t134047 : CertTree := (.conflictDup 5 7 7 9)
theorem t134047_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,11,9,7,8,2] [] [] t134047 = true := by
  decide +kernel
def t134046 : CertTree := (.conflictDup 3 5 8 11)
theorem t134046_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,0,9,7,8,2] [] [] t134046 = true := by
  decide +kernel
def t134045 : CertTree := (.conflictDup 2 4 8 11)
theorem t134045_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,0,9,7,8,2] [] [] t134045 = true := by
  decide +kernel
def t134044 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134044_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,0,9,7,8,2] [11] [] t134044 = true := by
  decide +kernel
def t134043 : CertTree := (.branch false t169307 [(2,t169308),(4,t169309)])
theorem t134043_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,9,11,7,8,2] [] [] t134043 = true := by
  dsimp only [t134043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169307_ok,t169308_ok,t169309_ok]
  decide +kernel
def t134042 : CertTree := (.conflictDup 3 5 8 11)
theorem t134042_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,9,0,7,8,2] [] [] t134042 = true := by
  decide +kernel
def t134041 : CertTree := (.conflictDup 2 4 8 11)
theorem t134041_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,9,0,7,8,2] [] [] t134041 = true := by
  decide +kernel
def t134040 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134040_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,9,0,7,8,2] [11] [] t134040 = true := by
  decide +kernel
def t134039 : CertTree := (.conflictDup 6 8 8 11)
theorem t134039_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,8,11,7,10,2] [] [] t134039 = true := by
  decide +kernel
def t134038 : CertTree := (.conflictDup 2 4 8 10)
theorem t134038_ok : checkTreeNode 12 85 12 [1,3,11,6,9,5,8,0,7,10,2] [] [] t134038 = true := by
  decide +kernel
def t134037 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t134037_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,8,0,7,10,2] [11] [] t134037 = true := by
  decide +kernel
def t134036 : CertTree := (.branch false t169304 [(2,t169305),(6,t169306)])
theorem t134036_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,0,10,7,9,2] [] [] t134036 = true := by
  dsimp only [t134036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169304_ok,t169305_ok,t169306_ok]
  decide +kernel
def t134035 : CertTree := (.branch false t169301 [(2,t169302),(7,t169303)])
theorem t134035_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,0,7,9,2] [] [] t134035 = true := by
  dsimp only [t134035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169301_ok,t169302_ok,t169303_ok]
  decide +kernel
def t95759 : CertTree := (.advance 4 6 t134090)
theorem t95759_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,7,0,9,8,2] [] [] t95759 = true := by
  dsimp only [t95759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134090_ok]
  decide +kernel
def t95758 : CertTree := (.advance 4 6 t134089)
theorem t95758_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,7,9,0,8,2] [] [] t95758 = true := by
  dsimp only [t95758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134089_ok]
  decide +kernel
def t95757 : CertTree := (.advance 4 6 t134088)
theorem t95757_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,7,0,0,8,2] [] [] t95757 = true := by
  dsimp only [t95757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134088_ok]
  decide +kernel
def t95756 : CertTree := (.conflictDup 5 7 9 11)
theorem t95756_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,7,0,8,10,2] [] [] t95756 = true := by
  decide +kernel
def t95755 : CertTree := (.conflictDup 4 7 7 9)
theorem t95755_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,7,10,8,0,2] [] [] t95755 = true := by
  decide +kernel
def t95754 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t95754_ok : checkTreeNode 12 85 11 [1,3,10,9,6,5,7,0,8,0,2] [] [] t95754 = true := by
  decide +kernel
def t95753 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95753_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,7,0,8,0,2] [10] [] t95753 = true := by
  decide +kernel
def t95752 : CertTree := (.conflictDup 5 7 9 11)
theorem t95752_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,7,0,9,10,2] [] [] t95752 = true := by
  decide +kernel
def t95751 : CertTree := (.conflictDup 3 6 7 9)
theorem t95751_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,7,10,9,0,2] [] [] t95751 = true := by
  decide +kernel
def t95750 : CertTree := (.conflictDup 2 4 4 7)
theorem t95750_ok : checkTreeNode 12 85 11 [1,3,10,8,6,5,7,0,9,0,2] [] [] t95750 = true := by
  decide +kernel
def t95749 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95749_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,7,0,9,0,2] [10] [] t95749 = true := by
  decide +kernel
def t95748 : CertTree := (.advance 4 6 t134087)
theorem t95748_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,0,0,9,8,2] [] [] t95748 = true := by
  dsimp only [t95748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134087_ok]
  decide +kernel
def t95747 : CertTree := (.advance 4 6 t134086)
theorem t95747_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,0,9,0,8,2] [] [] t95747 = true := by
  dsimp only [t95747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134086_ok]
  decide +kernel
def t95746 : CertTree := (.advance 4 6 t134085)
theorem t95746_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,9,0,0,8,2] [] [] t95746 = true := by
  dsimp only [t95746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134085_ok]
  decide +kernel
def t95745 : CertTree := (.conflictDup 3 6 8 10)
theorem t95745_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,0,9,8,10,2] [] [] t95745 = true := by
  decide +kernel
def t95744 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95744_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,10,9,8,0,2] [] [] t95744 = true := by
  decide +kernel
def t95743 : CertTree := (.conflictDup 2 4 7 9)
theorem t95743_ok : checkTreeNode 12 85 11 [1,3,10,7,6,5,0,9,8,0,2] [] [] t95743 = true := by
  decide +kernel
def t95742 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95742_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,0,9,8,0,2] [10] [] t95742 = true := by
  decide +kernel
def t95741 : CertTree := (.conflictDup 4 7 8 11)
theorem t95741_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,9,0,8,10,2] [] [] t95741 = true := by
  decide +kernel
def t95740 : CertTree := (.conflictDup 3 6 7 9)
theorem t95740_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,9,10,8,0,2] [] [] t95740 = true := by
  decide +kernel
def t95739 : CertTree := (.conflictDup 0 3 5 7)
theorem t95739_ok : checkTreeNode 12 85 11 [1,3,10,7,6,5,9,0,8,0,2] [] [] t95739 = true := by
  decide +kernel
def t95738 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95738_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,9,0,8,0,2] [10] [] t95738 = true := by
  decide +kernel
def t95737 : CertTree := (.advance 4 6 t134084)
theorem t95737_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,0,8,9,10,2] [] [] t95737 = true := by
  dsimp only [t95737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134084_ok]
  decide +kernel
def t95736 : CertTree := (.conflictDup 3 6 6 8)
theorem t95736_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,10,8,9,0,2] [] [] t95736 = true := by
  decide +kernel
def t95735 : CertTree := (.conflictDup 2 4 7 9)
theorem t95735_ok : checkTreeNode 12 85 11 [1,3,10,7,6,5,0,8,9,0,2] [] [] t95735 = true := by
  decide +kernel
def t95734 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95734_ok : checkTreeNode 12 85 11 [1,3,0,7,6,5,0,8,9,0,2] [10] [] t95734 = true := by
  decide +kernel
def t95733 : CertTree := (.branch false t134080 [(2,t134081),(4,t134082),(6,t134083)])
theorem t95733_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,10,8,7,2] [] [] t95733 = true := by
  dsimp only [t95733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134080_ok,t134081_ok,t134082_ok,t134083_ok]
  decide +kernel
def t95732 : CertTree := (.conflictDup 5 7 8 10)
theorem t95732_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,10,0,8,7,2] [] [] t95732 = true := by
  decide +kernel
def t95731 : CertTree := (.conflictDup 4 6 8 10)
theorem t95731_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,0,0,8,7,2] [] [] t95731 = true := by
  decide +kernel
def t95730 : CertTree := (.dual 3 [(1,p 0x4d11ce61a2948)] [])
theorem t95730_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,0,0,8,7,2] [] [] t95730 = true := by
  decide +kernel
def t95729 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t95729_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,0,8,7,2] [10] [] t95729 = true := by
  decide +kernel
def t95728 : CertTree := (.branch false t134076 [(2,t134077),(4,t134078),(6,t134079)])
theorem t95728_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,8,10,7,2] [] [] t95728 = true := by
  dsimp only [t95728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134076_ok,t134077_ok,t134078_ok,t134079_ok]
  decide +kernel
def t95727 : CertTree := (.branch false t134072 [(2,t134073),(4,t134074),(8,t134075)])
theorem t95727_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,10,8,0,7,2] [] [] t95727 = true := by
  dsimp only [t95727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134072_ok,t134073_ok,t134074_ok,t134075_ok]
  decide +kernel
def t95726 : CertTree := (.branch false t134068 [(2,t134069),(6,t134070),(8,t134071)])
theorem t95726_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,0,8,0,7,2] [] [] t95726 = true := by
  dsimp only [t95726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134068_ok,t134069_ok,t134070_ok,t134071_ok]
  decide +kernel
def t95725 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t95725_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,0,8,0,7,2] [] [] t95725 = true := by
  decide +kernel
def t95724 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95724_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,8,0,7,2] [10] [] t95724 = true := by
  decide +kernel
def t95723 : CertTree := (.branch false t134064 [(2,t134065),(4,t134066),(7,t134067)])
theorem t95723_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,0,10,7,2] [] [] t95723 = true := by
  dsimp only [t95723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134064_ok,t134065_ok,t134066_ok,t134067_ok]
  decide +kernel
def t95722 : CertTree := (.branch false t134060 [(2,t134061),(4,t134062),(8,t134063)])
theorem t95722_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,10,0,7,2] [] [] t95722 = true := by
  dsimp only [t95722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134060_ok,t134061_ok,t134062_ok,t134063_ok]
  decide +kernel
def t95721 : CertTree := (.branch false t134056 [(2,t134057),(7,t134058),(8,t134059)])
theorem t95721_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,8,0,0,7,2] [] [] t95721 = true := by
  dsimp only [t95721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134056_ok,t134057_ok,t134058_ok,t134059_ok]
  decide +kernel
def t95720 : CertTree := (.conflictDup 1 3 5 7)
theorem t95720_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,8,0,0,7,2] [] [] t95720 = true := by
  decide +kernel
def t95719 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t95719_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,0,0,7,2] [10] [] t95719 = true := by
  decide +kernel
def t95718 : CertTree := (.conflictDup 3 6 8 11)
theorem t95718_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,0,10,7,2] [] [] t95718 = true := by
  decide +kernel
def t95717 : CertTree := (.branch false t134052 [(2,t134053),(6,t134054),(8,t134055)])
theorem t95717_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,10,0,7,2] [] [] t95717 = true := by
  dsimp only [t95717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134052_ok,t134053_ok,t134054_ok,t134055_ok]
  decide +kernel
def t95716 : CertTree := (.branch false t134048 [(2,t134049),(7,t134050),(8,t134051)])
theorem t95716_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,10,0,0,7,2] [] [] t95716 = true := by
  dsimp only [t95716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134048_ok,t134049_ok,t134050_ok,t134051_ok]
  decide +kernel
def t95715 : CertTree := (.conflictDup 1 3 4 6)
theorem t95715_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,0,0,0,7,2] [] [] t95715 = true := by
  decide +kernel
def t95714 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95714_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,0,0,7,2] [10] [] t95714 = true := by
  decide +kernel
def t95713 : CertTree := (.branch false t134044 [(2,t134045),(4,t134046),(6,t134047)])
theorem t95713_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,9,7,8,2] [] [] t95713 = true := by
  dsimp only [t95713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134044_ok,t134045_ok,t134046_ok,t134047_ok]
  decide +kernel
def t95712 : CertTree := (.branch false t134040 [(2,t134041),(4,t134042),(7,t134043)])
theorem t95712_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,9,0,7,8,2] [] [] t95712 = true := by
  dsimp only [t95712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134040_ok,t134041_ok,t134042_ok,t134043_ok]
  decide +kernel
def t95711 : CertTree := (.conflictDup 6 8 8 11)
theorem t95711_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,10,8,7,9,2] [] [] t95711 = true := by
  decide +kernel
def t95710 : CertTree := (.conflictDup 3 5 8 10)
theorem t95710_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,0,8,7,9,2] [] [] t95710 = true := by
  decide +kernel
def t95709 : CertTree := (.conflictDup 2 4 8 10)
theorem t95709_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,0,8,7,9,2] [] [] t95709 = true := by
  decide +kernel
def t95708 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95708_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,8,7,9,2] [10] [] t95708 = true := by
  decide +kernel
def t95707 : CertTree := (.conflictDup 6 8 8 10)
theorem t95707_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,9,8,7,10,2] [] [] t95707 = true := by
  decide +kernel
def t95706 : CertTree := (.conflictDup 4 6 7 9)
theorem t95706_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,9,8,7,0,2] [] [] t95706 = true := by
  decide +kernel
def t95705 : CertTree := (.conflictDup 0 3 5 7)
theorem t95705_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,9,8,7,0,2] [] [] t95705 = true := by
  decide +kernel
def t95704 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95704_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,9,8,7,0,2] [10] [] t95704 = true := by
  decide +kernel
def t95703 : CertTree := (.conflictDup 6 8 8 11)
theorem t95703_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,10,7,9,2] [] [] t95703 = true := by
  decide +kernel
def t95702 : CertTree := (.conflictDup 3 5 8 10)
theorem t95702_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,8,0,7,9,2] [] [] t95702 = true := by
  decide +kernel
def t95701 : CertTree := (.conflictDup 2 4 8 10)
theorem t95701_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,8,0,7,9,2] [] [] t95701 = true := by
  decide +kernel
def t95700 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t95700_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,0,7,9,2] [10] [] t95700 = true := by
  decide +kernel
def t95699 : CertTree := (.conflictDup 6 8 8 10)
theorem t95699_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,9,7,10,2] [] [] t95699 = true := by
  decide +kernel
def t95698 : CertTree := (.conflictDup 3 5 7 9)
theorem t95698_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,8,9,7,0,2] [] [] t95698 = true := by
  decide +kernel
def t95697 : CertTree := (.conflictDup 2 4 7 9)
theorem t95697_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,8,9,7,0,2] [] [] t95697 = true := by
  decide +kernel
def t95696 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95696_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,9,7,0,2] [10] [] t95696 = true := by
  decide +kernel
def t95695 : CertTree := (.branch false t134037 [(2,t134038),(7,t134039)])
theorem t95695_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,8,0,7,10,2] [] [] t95695 = true := by
  dsimp only [t95695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134037_ok,t134038_ok,t134039_ok]
  decide +kernel
def t95694 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t95694_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,8,10,7,0,2] [] [] t95694 = true := by
  decide +kernel
def t95693 : CertTree := (.conflictDup 1 3 5 7)
theorem t95693_ok : checkTreeNode 12 85 11 [1,3,10,6,9,5,8,0,7,0,2] [] [] t95693 = true := by
  decide +kernel
def t95692 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95692_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,8,0,7,0,2] [10] [] t95692 = true := by
  decide +kernel
def t95691 : CertTree := (.advance 9 11 t134036)
theorem t95691_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,10,7,9,2] [] [] t95691 = true := by
  dsimp only [t95691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134036_ok]
  decide +kernel
def t95690 : CertTree := (.advance 9 11 t134035)
theorem t95690_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,10,0,7,9,2] [] [] t95690 = true := by
  dsimp only [t95690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134035_ok]
  decide +kernel
def t95689 : CertTree := (.conflictDup 2 4 8 10)
theorem t95689_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,0,0,7,9,2] [] [] t95689 = true := by
  decide +kernel
def t95688 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95688_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,0,7,9,2] [10] [] t95688 = true := by
  decide +kernel
def t95687 : CertTree := (.conflictDup 3 6 8 11)
theorem t95687_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,9,7,10,2] [] [] t95687 = true := by
  decide +kernel
def t95686 : CertTree := (.conflictDup 3 6 6 8)
theorem t95686_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,10,9,7,0,2] [] [] t95686 = true := by
  decide +kernel
def t95685 : CertTree := (.conflictDup 2 4 7 9)
theorem t95685_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,0,9,7,0,2] [] [] t95685 = true := by
  decide +kernel
def t95684 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95684_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,9,7,0,2] [10] [] t95684 = true := by
  decide +kernel
def t58457 : CertTree := (.advance 9 11 t95759)
theorem t58457_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,0,9,8,2] [] [] t58457 = true := by
  dsimp only [t58457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95759_ok]
  decide +kernel
def t58456 : CertTree := (.advance 9 11 t95758)
theorem t58456_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,9,0,8,2] [] [] t58456 = true := by
  dsimp only [t58456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95758_ok]
  decide +kernel
def t58455 : CertTree := (.advance 9 11 t95757)
theorem t58455_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,7,0,0,8,2] [] [] t58455 = true := by
  dsimp only [t58455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95757_ok]
  decide +kernel
def t58454 : CertTree := (.conflictDup 1 3 5 7)
theorem t58454_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,7,0,0,8,2] [] [] t58454 = true := by
  decide +kernel
def t58453 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t58453_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,0,0,8,2] [9] [] t58453 = true := by
  decide +kernel
def t58452 : CertTree := (.conflictDup 4 6 9 11)
theorem t58452_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,0,8,9,2] [] [] t58452 = true := by
  decide +kernel
def t58451 : CertTree := (.dual 10005 [(455,p 0x5cb5245a902d4716a3113c618830c2),(454,p 0xb96a48d1c318818c2),(909,p 0xb96a48b1c318818c2)] [])
theorem t58451_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,9,8,0,2] [] [] t58451 = true := by
  decide +kernel
def t58450 : CertTree := (.branch false t95753 [(2,t95754),(7,t95755),(9,t95756)])
theorem t58450_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,7,0,8,0,2] [] [] t58450 = true := by
  dsimp only [t58450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95753_ok,t95754_ok,t95755_ok,t95756_ok]
  decide +kernel
def t58449 : CertTree := (.conflictDup 1 3 5 7)
theorem t58449_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,7,0,8,0,2] [] [] t58449 = true := by
  decide +kernel
def t58448 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58448_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,0,8,0,2] [9] [] t58448 = true := by
  decide +kernel
def t58447 : CertTree := (.conflictDup 4 6 9 11)
theorem t58447_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,8,0,9,2] [] [] t58447 = true := by
  decide +kernel
def t58446 : CertTree := (.dual 10000 [(294,p 0x5cb5245a902d4716a3113c618830c2),(1471,p 0xb96a48d1c318818c2),(588,p 0x16a50b1c318818c2)] [])
theorem t58446_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,8,9,0,2] [] [] t58446 = true := by
  decide +kernel
def t58445 : CertTree := (.conflictDup 3 5 6 8)
theorem t58445_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,7,8,0,0,2] [] [] t58445 = true := by
  decide +kernel
def t58444 : CertTree := (.conflictDup 1 3 5 7)
theorem t58444_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,7,8,0,0,2] [] [] t58444 = true := by
  decide +kernel
def t58443 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58443_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,7,8,0,0,2] [9] [] t58443 = true := by
  decide +kernel
def t58442 : CertTree := (.conflictDup 4 6 9 11)
theorem t58442_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,7,0,0,9,2] [] [] t58442 = true := by
  decide +kernel
def t58441 : CertTree := (.branch false t95749 [(2,t95750),(7,t95751),(9,t95752)])
theorem t58441_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,7,0,9,0,2] [] [] t58441 = true := by
  dsimp only [t58441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95749_ok,t95750_ok,t95751_ok,t95752_ok]
  decide +kernel
def t58440 : CertTree := (.dual 10005 [(667,p 0xbae5a502d271693094944a483c718838c2),(666,p 0x2e4a52)] [])
theorem t58440_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,7,9,0,0,2] [] [] t58440 = true := by
  decide +kernel
def t58439 : CertTree := (.conflictDup 1 3 5 7)
theorem t58439_ok : checkTreeNode 12 85 10 [1,3,9,8,6,5,7,0,0,0,2] [] [] t58439 = true := by
  decide +kernel
def t58438 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58438_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,7,0,0,0,2] [9] [] t58438 = true := by
  decide +kernel
def t58437 : CertTree := (.advance 9 11 t95748)
theorem t58437_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,0,9,8,2] [] [] t58437 = true := by
  dsimp only [t58437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95748_ok]
  decide +kernel
def t58436 : CertTree := (.advance 9 11 t95747)
theorem t58436_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,9,0,8,2] [] [] t58436 = true := by
  dsimp only [t58436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95747_ok]
  decide +kernel
def t58435 : CertTree := (.advance 9 11 t95746)
theorem t58435_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,9,0,0,8,2] [] [] t58435 = true := by
  dsimp only [t58435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95746_ok]
  decide +kernel
def t58434 : CertTree := (.conflictDup 0 3 3 5)
theorem t58434_ok : checkTreeNode 12 85 10 [1,3,9,7,6,5,0,0,0,8,2] [] [] t58434 = true := by
  decide +kernel
def t58433 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t58433_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,0,0,8,2] [9] [] t58433 = true := by
  decide +kernel
def t58432 : CertTree := (.conflictDup 4 6 9 11)
theorem t58432_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,0,8,9,2] [] [] t58432 = true := by
  decide +kernel
def t58431 : CertTree := (.branch false t95742 [(2,t95743),(6,t95744),(9,t95745)])
theorem t58431_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,9,8,0,2] [] [] t58431 = true := by
  dsimp only [t58431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95742_ok,t95743_ok,t95744_ok,t95745_ok]
  decide +kernel
def t58430 : CertTree := (.branch false t95738 [(2,t95739),(7,t95740),(9,t95741)])
theorem t58430_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,9,0,8,0,2] [] [] t58430 = true := by
  dsimp only [t58430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95738_ok,t95739_ok,t95740_ok,t95741_ok]
  decide +kernel
def t58429 : CertTree := (.conflictDup 0 3 3 5)
theorem t58429_ok : checkTreeNode 12 85 10 [1,3,9,7,6,5,0,0,8,0,2] [] [] t58429 = true := by
  decide +kernel
def t58428 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58428_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,0,8,0,2] [9] [] t58428 = true := by
  decide +kernel
def t58427 : CertTree := (.conflictDup 4 6 9 11)
theorem t58427_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,8,0,9,2] [] [] t58427 = true := by
  decide +kernel
def t58426 : CertTree := (.branch false t95734 [(2,t95735),(6,t95736),(9,t95737)])
theorem t58426_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,8,9,0,2] [] [] t58426 = true := by
  dsimp only [t58426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95734_ok,t95735_ok,t95736_ok,t95737_ok]
  decide +kernel
def t58425 : CertTree := (.dual 10005 [(667,p 0xbae5a502d271693094944a483c718838c2),(666,p 0x2e4a52)] [])
theorem t58425_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,9,8,0,0,2] [] [] t58425 = true := by
  decide +kernel
def t58424 : CertTree := (.conflictDup 0 3 3 5)
theorem t58424_ok : checkTreeNode 12 85 10 [1,3,9,7,6,5,0,8,0,0,2] [] [] t58424 = true := by
  decide +kernel
def t58423 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58423_ok : checkTreeNode 12 85 10 [1,3,0,7,6,5,0,8,0,0,2] [9] [] t58423 = true := by
  decide +kernel
def t58422 : CertTree := (.branch false t95729 [(2,t95730),(4,t95731),(6,t95732),(7,t95733)])
theorem t58422_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,0,8,7,2] [] [] t58422 = true := by
  dsimp only [t58422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95729_ok,t95730_ok,t95731_ok,t95732_ok,t95733_ok]
  decide +kernel
def t58421 : CertTree := (.branch false t95724 [(2,t95725),(4,t95726),(6,t95727),(8,t95728)])
theorem t58421_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,8,0,7,2] [] [] t58421 = true := by
  dsimp only [t58421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95724_ok,t95725_ok,t95726_ok,t95727_ok,t95728_ok]
  decide +kernel
def t58420 : CertTree := (.branch false t95719 [(2,t95720),(4,t95721),(7,t95722),(8,t95723)])
theorem t58420_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,0,0,7,2] [] [] t58420 = true := by
  dsimp only [t58420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95719_ok,t95720_ok,t95721_ok,t95722_ok,t95723_ok]
  decide +kernel
def t58419 : CertTree := (.branch false t95714 [(2,t95715),(6,t95716),(7,t95717),(8,t95718)])
theorem t58419_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,0,0,7,2] [] [] t58419 = true := by
  dsimp only [t58419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95714_ok,t95715_ok,t95716_ok,t95717_ok,t95718_ok]
  decide +kernel
def t58418 : CertTree := (.advance 9 11 t95713)
theorem t58418_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,9,7,8,2] [] [] t58418 = true := by
  dsimp only [t58418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95713_ok]
  decide +kernel
def t58417 : CertTree := (.advance 9 11 t95712)
theorem t58417_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,9,0,7,8,2] [] [] t58417 = true := by
  dsimp only [t58417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95712_ok]
  decide +kernel
def t58416 : CertTree := (.conflictDup 3 5 8 10)
theorem t58416_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,0,0,7,8,2] [] [] t58416 = true := by
  decide +kernel
def t58415 : CertTree := (.conflictDup 2 4 8 10)
theorem t58415_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,0,0,7,8,2] [] [] t58415 = true := by
  decide +kernel
def t58414 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t58414_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,0,7,8,2] [9] [] t58414 = true := by
  decide +kernel
def t58413 : CertTree := (.branch false t95708 [(2,t95709),(4,t95710),(6,t95711)])
theorem t58413_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,8,7,9,2] [] [] t58413 = true := by
  dsimp only [t58413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95708_ok,t95709_ok,t95710_ok,t95711_ok]
  decide +kernel
def t58412 : CertTree := (.branch false t95704 [(2,t95705),(4,t95706),(9,t95707)])
theorem t58412_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,9,8,7,0,2] [] [] t58412 = true := by
  dsimp only [t58412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95704_ok,t95705_ok,t95706_ok,t95707_ok]
  decide +kernel
def t58411 : CertTree := (.conflictDup 3 5 7 9)
theorem t58411_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,0,8,7,0,2] [] [] t58411 = true := by
  decide +kernel
def t58410 : CertTree := (.conflictDup 2 4 7 9)
theorem t58410_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,0,8,7,0,2] [] [] t58410 = true := by
  decide +kernel
def t58409 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t58409_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,8,7,0,2] [9] [] t58409 = true := by
  decide +kernel
def t58408 : CertTree := (.branch false t95700 [(2,t95701),(4,t95702),(7,t95703)])
theorem t58408_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,0,7,9,2] [] [] t58408 = true := by
  dsimp only [t58408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95700_ok,t95701_ok,t95702_ok,t95703_ok]
  decide +kernel
def t58407 : CertTree := (.branch false t95696 [(2,t95697),(4,t95698),(9,t95699)])
theorem t58407_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,9,7,0,2] [] [] t58407 = true := by
  dsimp only [t58407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95696_ok,t95697_ok,t95698_ok,t95699_ok]
  decide +kernel
def t58406 : CertTree := (.branch false t95692 [(2,t95693),(7,t95694),(9,t95695)])
theorem t58406_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,8,0,7,0,2] [] [] t58406 = true := by
  dsimp only [t58406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95692_ok,t95693_ok,t95694_ok,t95695_ok]
  decide +kernel
def t58405 : CertTree := (.conflictDup 0 3 5 7)
theorem t58405_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,8,0,7,0,2] [] [] t58405 = true := by
  decide +kernel
def t58404 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58404_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,0,7,0,2] [9] [] t58404 = true := by
  decide +kernel
def t58403 : CertTree := (.branch false t95688 [(2,t95689),(6,t95690),(7,t95691)])
theorem t58403_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,0,7,9,2] [] [] t58403 = true := by
  dsimp only [t58403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95688_ok,t95689_ok,t95690_ok,t95691_ok]
  decide +kernel
def t58402 : CertTree := (.branch false t95684 [(2,t95685),(6,t95686),(9,t95687)])
theorem t58402_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,9,7,0,2] [] [] t58402 = true := by
  dsimp only [t58402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95684_ok,t95685_ok,t95686_ok,t95687_ok]
  decide +kernel
def t58401 : CertTree := (.conflictDup 3 5 5 7)
theorem t58401_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,9,0,7,0,2] [] [] t58401 = true := by
  decide +kernel
def t58400 : CertTree := (.conflictDup 0 3 4 6)
theorem t58400_ok : checkTreeNode 12 85 10 [1,3,9,6,8,5,0,0,7,0,2] [] [] t58400 = true := by
  decide +kernel
def t58399 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58399_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,0,7,0,2] [9] [] t58399 = true := by
  decide +kernel
def t31046 : CertTree := (.branch false t58453 [(2,t58454),(3,t58455),(7,t58456),(8,t58457)])
theorem t31046_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,7,0,0,8,2] [] [] t31046 = true := by
  dsimp only [t31046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58453_ok,t58454_ok,t58455_ok,t58456_ok,t58457_ok]
  decide +kernel
def t31045 : CertTree := (.branch false t58448 [(2,t58449),(3,t58450),(7,t58451),(9,t58452)])
theorem t31045_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,7,0,8,0,2] [] [] t31045 = true := by
  dsimp only [t31045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58448_ok,t58449_ok,t58450_ok,t58451_ok,t58452_ok]
  decide +kernel
def t31044 : CertTree := (.branch false t58443 [(2,t58444),(3,t58445),(8,t58446),(9,t58447)])
theorem t31044_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,7,8,0,0,2] [] [] t31044 = true := by
  dsimp only [t31044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58443_ok,t58444_ok,t58445_ok,t58446_ok,t58447_ok]
  decide +kernel
def t31043 : CertTree := (.branch false t58438 [(2,t58439),(7,t58440),(8,t58441),(9,t58442)])
theorem t31043_ok : checkTreeNode 12 85 9 [1,3,0,8,6,5,7,0,0,0,2] [] [] t31043 = true := by
  dsimp only [t31043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58438_ok,t58439_ok,t58440_ok,t58441_ok,t58442_ok]
  decide +kernel
def t31042 : CertTree := (.conflictDup 0 3 5 7)
theorem t31042_ok : checkTreeNode 12 85 9 [1,3,8,0,6,5,7,0,0,0,2] [] [] t31042 = true := by
  decide +kernel
def t31041 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t31041_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,7,0,0,0,2] [8] [] t31041 = true := by
  decide +kernel
def t31040 : CertTree := (.branch false t58433 [(2,t58434),(6,t58435),(7,t58436),(8,t58437)])
theorem t31040_ok : checkTreeNode 12 85 9 [1,3,0,7,6,5,0,0,0,8,2] [] [] t31040 = true := by
  dsimp only [t31040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58433_ok,t58434_ok,t58435_ok,t58436_ok,t58437_ok]
  decide +kernel
def t31039 : CertTree := (.branch false t58428 [(2,t58429),(6,t58430),(7,t58431),(9,t58432)])
theorem t31039_ok : checkTreeNode 12 85 9 [1,3,0,7,6,5,0,0,8,0,2] [] [] t31039 = true := by
  dsimp only [t31039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58428_ok,t58429_ok,t58430_ok,t58431_ok,t58432_ok]
  decide +kernel
def t31038 : CertTree := (.branch false t58423 [(2,t58424),(6,t58425),(8,t58426),(9,t58427)])
theorem t31038_ok : checkTreeNode 12 85 9 [1,3,0,7,6,5,0,8,0,0,2] [] [] t31038 = true := by
  dsimp only [t31038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58423_ok,t58424_ok,t58425_ok,t58426_ok,t58427_ok]
  decide +kernel
def t31037 : CertTree := (.conflictDup 3 5 5 7)
theorem t31037_ok : checkTreeNode 12 85 9 [1,3,0,7,6,5,8,0,0,0,2] [] [] t31037 = true := by
  decide +kernel
def t31036 : CertTree := (.conflictDup 1 3 4 6)
theorem t31036_ok : checkTreeNode 12 85 9 [1,3,8,7,6,5,0,0,0,0,2] [] [] t31036 = true := by
  decide +kernel
def t31035 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t31035_ok : checkTreeNode 12 85 9 [1,3,0,7,6,5,0,0,0,0,2] [8] [] t31035 = true := by
  decide +kernel
def t31034 : CertTree := (.advance 9 11 t58422)
theorem t31034_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,0,8,7,2] [] [] t31034 = true := by
  dsimp only [t31034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58422_ok]
  decide +kernel
def t31033 : CertTree := (.advance 9 11 t58421)
theorem t31033_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,8,0,7,2] [] [] t31033 = true := by
  dsimp only [t31033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58421_ok]
  decide +kernel
def t31032 : CertTree := (.advance 9 11 t58420)
theorem t31032_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,8,0,0,7,2] [] [] t31032 = true := by
  dsimp only [t31032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58420_ok]
  decide +kernel
def t31031 : CertTree := (.advance 9 11 t58419)
theorem t31031_ok : checkTreeNode 12 85 9 [1,3,0,6,8,5,0,0,0,7,2] [] [] t31031 = true := by
  dsimp only [t31031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58419_ok]
  decide +kernel
def t31030 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t31030_ok : checkTreeNode 12 85 9 [1,3,8,6,0,5,0,0,0,7,2] [] [] t31030 = true := by
  decide +kernel
def t31029 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t31029_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,0,0,7,2] [8] [] t31029 = true := by
  decide +kernel
def t31028 : CertTree := (.branch false t58414 [(2,t58415),(4,t58416),(6,t58417),(7,t58418)])
theorem t31028_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,0,7,8,2] [] [] t31028 = true := by
  dsimp only [t31028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58414_ok,t58415_ok,t58416_ok,t58417_ok,t58418_ok]
  decide +kernel
def t31027 : CertTree := (.branch false t58409 [(2,t58410),(4,t58411),(6,t58412),(9,t58413)])
theorem t31027_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,8,7,0,2] [] [] t31027 = true := by
  dsimp only [t31027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58409_ok,t58410_ok,t58411_ok,t58412_ok,t58413_ok]
  decide +kernel
def t31026 : CertTree := (.branch false t58404 [(2,t58405),(4,t58406),(7,t58407),(9,t58408)])
theorem t31026_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,8,0,7,0,2] [] [] t31026 = true := by
  dsimp only [t31026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58404_ok,t58405_ok,t58406_ok,t58407_ok,t58408_ok]
  decide +kernel
def t31025 : CertTree := (.branch false t58399 [(2,t58400),(6,t58401),(7,t58402),(9,t58403)])
theorem t31025_ok : checkTreeNode 12 85 9 [1,3,0,6,8,5,0,0,7,0,2] [] [] t31025 = true := by
  dsimp only [t31025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58399_ok,t58400_ok,t58401_ok,t58402_ok,t58403_ok]
  decide +kernel
def t31024 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31024_ok : checkTreeNode 12 85 9 [1,3,8,6,0,5,0,0,7,0,2] [] [] t31024 = true := by
  decide +kernel
def t31023 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t31023_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,0,7,0,2] [8] [] t31023 = true := by
  decide +kernel
def t15543 : CertTree := (.branch false t31041 [(2,t31042),(3,t31043),(7,t31044),(8,t31045),(9,t31046)])
theorem t15543_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,7,0,0,0,2] [] [] t15543 = true := by
  dsimp only [t15543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31041_ok,t31042_ok,t31043_ok,t31044_ok,t31045_ok,t31046_ok]
  decide +kernel
def t15542 : CertTree := (.branch false t31035 [(2,t31036),(6,t31037),(7,t31038),(8,t31039),(9,t31040)])
theorem t15542_ok : checkTreeNode 12 85 8 [1,3,0,7,6,5,0,0,0,0,2] [] [] t15542 = true := by
  dsimp only [t15542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31035_ok,t31036_ok,t31037_ok,t31038_ok,t31039_ok,t31040_ok]
  decide +kernel
def t15541 : CertTree := (.conflictDup 0 3 4 6)
theorem t15541_ok : checkTreeNode 12 85 8 [1,3,7,0,6,5,0,0,0,0,2] [] [] t15541 = true := by
  decide +kernel
def t15540 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t15540_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,0,0,0,2] [7] [] t15540 = true := by
  decide +kernel
def t15539 : CertTree := (.branch false t31029 [(2,t31030),(4,t31031),(6,t31032),(7,t31033),(8,t31034)])
theorem t15539_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,0,0,7,2] [] [] t15539 = true := by
  dsimp only [t15539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31029_ok,t31030_ok,t31031_ok,t31032_ok,t31033_ok,t31034_ok]
  decide +kernel
def t15538 : CertTree := (.branch false t31023 [(2,t31024),(4,t31025),(6,t31026),(7,t31027),(9,t31028)])
theorem t15538_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,0,7,0,2] [] [] t15538 = true := by
  dsimp only [t15538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31023_ok,t31024_ok,t31025_ok,t31026_ok,t31027_ok,t31028_ok]
  decide +kernel
end Pure12L85
