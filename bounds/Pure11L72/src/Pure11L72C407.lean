import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230347 : CertTree := (.conflictDup 4 6 7 9)
theorem t230347_ok : checkTreeNode 11 72 19 [1,5,9,2,18,3,7,13,8,4] [] [] t230347 = true := by
  decide +kernel
def t230346 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t230346_ok : checkTreeNode 11 72 19 [1,5,9,2,0,3,7,13,8,4] [18] [] t230346 = true := by
  decide +kernel
def t229876 : CertTree := (.branch false t230346 [(4,t230347)])
theorem t229876_ok : checkTreeNode 11 72 18 [1,5,9,2,0,3,7,13,8,4] [] [] t229876 = true := by
  dsimp only [t229876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230346_ok,t230347_ok]
  decide +kernel
def t228562 : CertTree := (.advance 0 4 t229876)
theorem t228562_ok : checkTreeNode 11 72 17 [1,5,9,2,0,3,7,13,8,4] [] [] t228562 = true := by
  dsimp only [t228562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229876_ok]
  decide +kernel
def t225982 : CertTree := (.advance 1 4 t228562)
theorem t225982_ok : checkTreeNode 11 72 16 [1,5,9,2,0,3,7,13,8,4] [] [] t225982 = true := by
  dsimp only [t225982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228562_ok]
  decide +kernel
def t220593 : CertTree := (.conflictDup 3 7 7 10)
theorem t220593_ok : checkTreeNode 11 72 15 [1,10,5,2,14,3,6,13,8,4] [] [] t220593 = true := by
  decide +kernel
def t220592 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t220592_ok : checkTreeNode 11 72 15 [1,10,5,2,0,3,6,13,8,4] [14] [] t220592 = true := by
  decide +kernel
def t220591 : CertTree := (.advance 0 3 t225982)
theorem t220591_ok : checkTreeNode 11 72 15 [1,5,9,2,0,3,7,13,8,4] [] [] t220591 = true := by
  dsimp only [t220591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225982_ok]
  decide +kernel
def t208340 : CertTree := (.conflictDup 1 3 8 10)
theorem t208340_ok : checkTreeNode 11 72 14 [1,7,10,2,0,3,6,5,13,4] [] [] t208340 = true := by
  decide +kernel
def t208339 : CertTree := (.conflictDup 0 3 3 6)
theorem t208339_ok : checkTreeNode 11 72 14 [1,7,10,2,13,3,6,5,0,4] [] [] t208339 = true := by
  decide +kernel
def t208338 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t208338_ok : checkTreeNode 11 72 14 [1,7,10,2,0,3,6,5,0,4] [13] [] t208338 = true := by
  decide +kernel
def t208337 : CertTree := (.conflictDup 0 3 7 9)
theorem t208337_ok : checkTreeNode 11 72 14 [1,11,7,2,0,3,5,13,6,4] [] [] t208337 = true := by
  decide +kernel
def t208336 : CertTree := (.conflictDup 0 4 4 7)
theorem t208336_ok : checkTreeNode 11 72 14 [1,11,7,2,13,3,5,0,6,4] [] [] t208336 = true := by
  decide +kernel
def t208335 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208335_ok : checkTreeNode 11 72 14 [1,11,7,2,0,3,5,0,6,4] [13] [] t208335 = true := by
  decide +kernel
def t208334 : CertTree := (.branch false t220592 [(4,t220593)])
theorem t208334_ok : checkTreeNode 11 72 14 [1,10,5,2,0,3,6,13,8,4] [] [] t208334 = true := by
  dsimp only [t208334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220592_ok,t220593_ok]
  decide +kernel
def t208333 : CertTree := (.conflictDup 0 3 4 6)
theorem t208333_ok : checkTreeNode 11 72 14 [1,10,5,2,13,3,6,0,8,4] [] [] t208333 = true := by
  decide +kernel
def t208332 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208332_ok : checkTreeNode 11 72 14 [1,10,5,2,0,3,6,0,8,4] [13] [] t208332 = true := by
  decide +kernel
def t208331 : CertTree := (.advance 1 3 t220591)
theorem t208331_ok : checkTreeNode 11 72 14 [1,5,9,2,0,3,7,13,8,4] [] [] t208331 = true := by
  dsimp only [t208331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220591_ok]
  decide +kernel
def t208330 : CertTree := (.conflictDup 1 4 4 6)
theorem t208330_ok : checkTreeNode 11 72 14 [1,5,9,2,13,3,7,0,8,4] [] [] t208330 = true := by
  decide +kernel
def t208329 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208329_ok : checkTreeNode 11 72 14 [1,5,9,2,0,3,7,0,8,4] [13] [] t208329 = true := by
  decide +kernel
def t208328 : CertTree := (.conflictDup 4 7 7 10)
theorem t208328_ok : checkTreeNode 11 72 14 [1,5,0,2,7,3,13,8,11,4] [] [] t208328 = true := by
  decide +kernel
def t208327 : CertTree := (.conflictDup 2 4 8 10)
theorem t208327_ok : checkTreeNode 11 72 14 [1,5,13,2,7,3,0,8,11,4] [] [] t208327 = true := by
  decide +kernel
def t208326 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t208326_ok : checkTreeNode 11 72 14 [1,5,0,2,7,3,0,8,11,4] [13] [] t208326 = true := by
  decide +kernel
def t185205 : CertTree := (.branch false t208338 [(4,t208339),(8,t208340)])
theorem t185205_ok : checkTreeNode 11 72 13 [1,7,10,2,0,3,6,5,0,4] [] [] t185205 = true := by
  dsimp only [t185205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208338_ok,t208339_ok,t208340_ok]
  decide +kernel
def t185204 : CertTree := (.branch false t208335 [(4,t208336),(7,t208337)])
theorem t185204_ok : checkTreeNode 11 72 13 [1,11,7,2,0,3,5,0,6,4] [] [] t185204 = true := by
  dsimp only [t185204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208335_ok,t208336_ok,t208337_ok]
  decide +kernel
def t185203 : CertTree := (.conflictDup 1 4 6 8)
theorem t185203_ok : checkTreeNode 11 72 13 [1,6,9,2,0,3,5,12,10,4] [] [] t185203 = true := by
  decide +kernel
def t185202 : CertTree := (.conflictDup 3 5 8 10)
theorem t185202_ok : checkTreeNode 11 72 13 [1,6,9,2,12,3,5,0,10,4] [] [] t185202 = true := by
  decide +kernel
def t185201 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185201_ok : checkTreeNode 11 72 13 [1,6,9,2,0,3,5,0,10,4] [12] [] t185201 = true := by
  decide +kernel
def t185200 : CertTree := (.branch false t208332 [(4,t208333),(7,t208334)])
theorem t185200_ok : checkTreeNode 11 72 13 [1,10,5,2,0,3,6,0,8,4] [] [] t185200 = true := by
  dsimp only [t185200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208332_ok,t208333_ok,t208334_ok]
  decide +kernel
def t185199 : CertTree := (.branch false t208329 [(4,t208330),(7,t208331)])
theorem t185199_ok : checkTreeNode 11 72 13 [1,5,9,2,0,3,7,0,8,4] [] [] t185199 = true := by
  dsimp only [t185199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208329_ok,t208330_ok,t208331_ok]
  decide +kernel
def t185198 : CertTree := (.branch false t208326 [(2,t208327),(6,t208328)])
theorem t185198_ok : checkTreeNode 11 72 13 [1,5,0,2,7,3,0,8,11,4] [] [] t185198 = true := by
  dsimp only [t185198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208326_ok,t208327_ok,t208328_ok]
  decide +kernel
def t153388 : CertTree := (.advance 2 4 t185205)
theorem t153388_ok : checkTreeNode 11 72 12 [1,7,10,2,0,3,6,5,0,4] [] [] t153388 = true := by
  dsimp only [t153388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185205_ok]
  decide +kernel
def t153387 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t153387_ok : checkTreeNode 11 72 12 [1,0,7,2,0,3,5,11,6,4] [] [] t153387 = true := by
  decide +kernel
def t153386 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t153386_ok : checkTreeNode 11 72 12 [1,0,7,2,11,3,5,0,6,4] [] [] t153386 = true := by
  decide +kernel
def t153385 : CertTree := (.advance 0 2 t185204)
theorem t153385_ok : checkTreeNode 11 72 12 [1,11,7,2,0,3,5,0,6,4] [] [] t153385 = true := by
  dsimp only [t153385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185204_ok]
  decide +kernel
def t153384 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153384_ok : checkTreeNode 11 72 12 [1,0,7,2,0,3,5,0,6,4] [11] [] t153384 = true := by
  decide +kernel
def t153383 : CertTree := (.conflictDup 3 5 8 10)
theorem t153383_ok : checkTreeNode 11 72 12 [1,6,0,2,11,3,5,10,9,4] [] [] t153383 = true := by
  decide +kernel
def t153382 : CertTree := (.conflictDup 2 4 8 10)
theorem t153382_ok : checkTreeNode 11 72 12 [1,6,11,2,0,3,5,10,9,4] [] [] t153382 = true := by
  decide +kernel
def t153381 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153381_ok : checkTreeNode 11 72 12 [1,6,0,2,0,3,5,10,9,4] [11] [] t153381 = true := by
  decide +kernel
def t153380 : CertTree := (.conflictDup 1 3 6 8)
theorem t153380_ok : checkTreeNode 11 72 12 [1,6,10,2,0,3,5,11,9,4] [] [] t153380 = true := by
  decide +kernel
def t153379 : CertTree := (.conflictDup 3 5 8 10)
theorem t153379_ok : checkTreeNode 11 72 12 [1,6,10,2,11,3,5,0,9,4] [] [] t153379 = true := by
  decide +kernel
def t153378 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t153378_ok : checkTreeNode 11 72 12 [1,6,10,2,0,3,5,0,9,4] [11] [] t153378 = true := by
  decide +kernel
def t153377 : CertTree := (.branch false t185201 [(4,t185202),(7,t185203)])
theorem t153377_ok : checkTreeNode 11 72 12 [1,6,9,2,0,3,5,0,10,4] [] [] t153377 = true := by
  dsimp only [t153377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185201_ok,t185202_ok,t185203_ok]
  decide +kernel
def t153376 : CertTree := (.advance 8 10 t185200)
theorem t153376_ok : checkTreeNode 11 72 12 [1,10,5,2,0,3,6,0,8,4] [] [] t153376 = true := by
  dsimp only [t153376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185200_ok]
  decide +kernel
def t153375 : CertTree := (.conflictDup 4 7 7 10)
theorem t153375_ok : checkTreeNode 11 72 12 [1,5,0,2,11,3,7,9,8,4] [] [] t153375 = true := by
  decide +kernel
def t153374 : CertTree := (.conflictDup 0 3 7 9)
theorem t153374_ok : checkTreeNode 11 72 12 [1,5,11,2,0,3,7,9,8,4] [] [] t153374 = true := by
  decide +kernel
def t153373 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t153373_ok : checkTreeNode 11 72 12 [1,5,0,2,0,3,7,9,8,4] [11] [] t153373 = true := by
  decide +kernel
def t153372 : CertTree := (.advance 8 10 t185199)
theorem t153372_ok : checkTreeNode 11 72 12 [1,5,9,2,0,3,7,0,8,4] [] [] t153372 = true := by
  dsimp only [t153372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185199_ok]
  decide +kernel
def t153371 : CertTree := (.conflictDup 3 5 8 10)
theorem t153371_ok : checkTreeNode 11 72 12 [1,5,0,2,11,3,7,8,9,4] [] [] t153371 = true := by
  decide +kernel
def t153370 : CertTree := (.conflictDup 2 4 8 10)
theorem t153370_ok : checkTreeNode 11 72 12 [1,5,11,2,0,3,7,8,9,4] [] [] t153370 = true := by
  decide +kernel
def t153369 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153369_ok : checkTreeNode 11 72 12 [1,5,0,2,0,3,7,8,9,4] [11] [] t153369 = true := by
  decide +kernel
def t153368 : CertTree := (.advance 3 6 t185198)
theorem t153368_ok : checkTreeNode 11 72 12 [1,5,0,2,7,3,0,8,11,4] [] [] t153368 = true := by
  dsimp only [t153368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185198_ok]
  decide +kernel
def t153367 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t153367_ok : checkTreeNode 11 72 12 [1,5,0,2,7,3,11,8,0,4] [] [] t153367 = true := by
  decide +kernel
def t153366 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t153366_ok : checkTreeNode 11 72 12 [1,5,11,2,7,3,0,8,0,4] [] [] t153366 = true := by
  decide +kernel
def t153365 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t153365_ok : checkTreeNode 11 72 12 [1,5,0,2,7,3,0,8,0,4] [11] [] t153365 = true := by
  decide +kernel
def t115551 : CertTree := (.conflictDup 5 8 8 10)
theorem t115551_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,6,5,10,4] [] [] t115551 = true := by
  decide +kernel
def t115550 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115550_ok : checkTreeNode 11 72 11 [1,7,0,2,10,3,6,5,0,4] [] [] t115550 = true := by
  decide +kernel
def t115549 : CertTree := (.advance 6 8 t153388)
theorem t115549_ok : checkTreeNode 11 72 11 [1,7,10,2,0,3,6,5,0,4] [] [] t115549 = true := by
  dsimp only [t115549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153388_ok]
  decide +kernel
def t115548 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t115548_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,6,5,0,4] [10] [] t115548 = true := by
  decide +kernel
def t115547 : CertTree := (.branch false t153384 [(1,t153385),(4,t153386),(7,t153387)])
theorem t115547_ok : checkTreeNode 11 72 11 [1,0,7,2,0,3,5,0,6,4] [] [] t115547 = true := by
  dsimp only [t115547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153384_ok,t153385_ok,t153386_ok,t153387_ok]
  decide +kernel
def t115546 : CertTree := (.branch false t153381 [(2,t153382),(4,t153383)])
theorem t115546_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,5,10,9,4] [] [] t115546 = true := by
  dsimp only [t115546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153381_ok,t153382_ok,t153383_ok]
  decide +kernel
def t115545 : CertTree := (.conflictDup 4 6 8 10)
theorem t115545_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,5,0,9,4] [] [] t115545 = true := by
  decide +kernel
def t115544 : CertTree := (.branch false t153378 [(4,t153379),(7,t153380)])
theorem t115544_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,5,0,9,4] [] [] t115544 = true := by
  dsimp only [t115544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153378_ok,t153379_ok,t153380_ok]
  decide +kernel
def t115543 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115543_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,5,0,9,4] [10] [] t115543 = true := by
  decide +kernel
def t115542 : CertTree := (.conflictDup 6 8 8 10)
theorem t115542_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,5,9,10,4] [] [] t115542 = true := by
  decide +kernel
def t115541 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t115541_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,5,9,0,4] [] [] t115541 = true := by
  decide +kernel
def t115540 : CertTree := (.conflictDup 0 3 5 8)
theorem t115540_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,5,9,0,4] [] [] t115540 = true := by
  decide +kernel
def t115539 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t115539_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,5,9,0,4] [10] [] t115539 = true := by
  decide +kernel
def t115538 : CertTree := (.advance 2 4 t153377)
theorem t115538_ok : checkTreeNode 11 72 11 [1,6,9,2,0,3,5,0,10,4] [] [] t115538 = true := by
  dsimp only [t115538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153377_ok]
  decide +kernel
def t115537 : CertTree := (.conflictDup 1 3 6 8)
theorem t115537_ok : checkTreeNode 11 72 11 [1,6,9,2,0,3,5,10,0,4] [] [] t115537 = true := by
  decide +kernel
def t115536 : CertTree := (.conflictDup 0 4 4 7)
theorem t115536_ok : checkTreeNode 11 72 11 [1,6,9,2,10,3,5,0,0,4] [] [] t115536 = true := by
  decide +kernel
def t115535 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t115535_ok : checkTreeNode 11 72 11 [1,6,9,2,0,3,5,0,0,4] [10] [] t115535 = true := by
  decide +kernel
def t115534 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t115534_ok : checkTreeNode 11 72 11 [1,0,5,2,0,3,6,10,8,4] [] [] t115534 = true := by
  decide +kernel
def t115533 : CertTree := (.conflictDup 3 5 8 10)
theorem t115533_ok : checkTreeNode 11 72 11 [1,0,5,2,10,3,6,0,8,4] [] [] t115533 = true := by
  decide +kernel
def t115532 : CertTree := (.advance 0 2 t153376)
theorem t115532_ok : checkTreeNode 11 72 11 [1,10,5,2,0,3,6,0,8,4] [] [] t115532 = true := by
  dsimp only [t115532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153376_ok]
  decide +kernel
def t115531 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115531_ok : checkTreeNode 11 72 11 [1,0,5,2,0,3,6,0,8,4] [10] [] t115531 = true := by
  decide +kernel
def t115530 : CertTree := (.conflictDup 3 6 7 9)
theorem t115530_ok : checkTreeNode 11 72 11 [1,5,0,2,10,3,9,8,7,4] [] [] t115530 = true := by
  decide +kernel
def t115529 : CertTree := (.conflictDup 1 3 7 9)
theorem t115529_ok : checkTreeNode 11 72 11 [1,5,10,2,0,3,9,8,7,4] [] [] t115529 = true := by
  decide +kernel
def t115528 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115528_ok : checkTreeNode 11 72 11 [1,5,0,2,0,3,9,8,7,4] [10] [] t115528 = true := by
  decide +kernel
def t115527 : CertTree := (.conflictDup 4 6 8 10)
theorem t115527_ok : checkTreeNode 11 72 11 [1,5,0,2,10,3,8,7,9,4] [] [] t115527 = true := by
  decide +kernel
def t115526 : CertTree := (.conflictDup 0 3 7 9)
theorem t115526_ok : checkTreeNode 11 72 11 [1,5,10,2,0,3,8,7,9,4] [] [] t115526 = true := by
  decide +kernel
def t115525 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115525_ok : checkTreeNode 11 72 11 [1,5,0,2,0,3,8,7,9,4] [10] [] t115525 = true := by
  decide +kernel
def t115524 : CertTree := (.branch false t153373 [(2,t153374),(4,t153375)])
theorem t115524_ok : checkTreeNode 11 72 11 [1,5,0,2,0,3,7,9,8,4] [] [] t115524 = true := by
  dsimp only [t115524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153373_ok,t153374_ok,t153375_ok]
  decide +kernel
def t115523 : CertTree := (.advance 2 4 t153372)
theorem t115523_ok : checkTreeNode 11 72 11 [1,5,9,2,0,3,7,0,8,4] [] [] t115523 = true := by
  dsimp only [t115523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153372_ok]
  decide +kernel
def t115522 : CertTree := (.branch false t153369 [(2,t153370),(4,t153371)])
theorem t115522_ok : checkTreeNode 11 72 11 [1,5,0,2,0,3,7,8,9,4] [] [] t115522 = true := by
  dsimp only [t115522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153369_ok,t153370_ok,t153371_ok]
  decide +kernel
def t115521 : CertTree := (.branch false t153365 [(2,t153366),(6,t153367),(8,t153368)])
theorem t115521_ok : checkTreeNode 11 72 11 [1,5,0,2,7,3,0,8,0,4] [] [] t115521 = true := by
  dsimp only [t115521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153365_ok,t153366_ok,t153367_ok,t153368_ok]
  decide +kernel
def t77070 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t77070_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,9,5,6,4] [] [] t77070 = true := by
  decide +kernel
def t77069 : CertTree := (.conflictDup 3 5 7 9)
theorem t77069_ok : checkTreeNode 11 72 10 [1,7,0,2,9,3,0,5,6,4] [] [] t77069 = true := by
  decide +kernel
def t77068 : CertTree := (.conflictDup 2 4 7 9)
theorem t77068_ok : checkTreeNode 11 72 10 [1,7,9,2,0,3,0,5,6,4] [] [] t77068 = true := by
  decide +kernel
def t77067 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77067_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,0,5,6,4] [9] [] t77067 = true := by
  decide +kernel
def t77066 : CertTree := (.branch false t115548 [(2,t115549),(4,t115550),(8,t115551)])
theorem t77066_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,6,5,0,4] [] [] t77066 = true := by
  dsimp only [t77066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115548_ok,t115549_ok,t115550_ok,t115551_ok]
  decide +kernel
def t77065 : CertTree := (.conflictDup 5 7 7 9)
theorem t77065_ok : checkTreeNode 11 72 10 [1,0,6,2,0,3,9,5,7,4] [] [] t77065 = true := by
  decide +kernel
def t77064 : CertTree := (.conflictDup 3 5 8 10)
theorem t77064_ok : checkTreeNode 11 72 10 [1,0,6,2,9,3,0,5,7,4] [] [] t77064 = true := by
  decide +kernel
def t77063 : CertTree := (.conflictDup 0 3 7 10)
theorem t77063_ok : checkTreeNode 11 72 10 [1,9,6,2,0,3,0,5,7,4] [] [] t77063 = true := by
  decide +kernel
def t77062 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77062_ok : checkTreeNode 11 72 10 [1,0,6,2,0,3,0,5,7,4] [9] [] t77062 = true := by
  decide +kernel
def t77061 : CertTree := (.conflictDup 5 7 8 10)
theorem t77061_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,9,5,8,4] [] [] t77061 = true := by
  decide +kernel
def t77060 : CertTree := (.conflictDup 4 6 8 10)
theorem t77060_ok : checkTreeNode 11 72 10 [1,6,0,2,9,3,0,5,8,4] [] [] t77060 = true := by
  decide +kernel
def t77059 : CertTree := (.conflictDup 1 4 7 10)
theorem t77059_ok : checkTreeNode 11 72 10 [1,6,9,2,0,3,0,5,8,4] [] [] t77059 = true := by
  decide +kernel
def t77058 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77058_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,0,5,8,4] [9] [] t77058 = true := by
  decide +kernel
def t77057 : CertTree := (.conflictDup 6 8 8 10)
theorem t77057_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,8,5,9,4] [] [] t77057 = true := by
  decide +kernel
def t77056 : CertTree := (.conflictDup 3 5 5 7)
theorem t77056_ok : checkTreeNode 11 72 10 [1,6,0,2,9,3,8,5,0,4] [] [] t77056 = true := by
  decide +kernel
def t77055 : CertTree := (.conflictDup 0 3 5 8)
theorem t77055_ok : checkTreeNode 11 72 10 [1,6,9,2,0,3,8,5,0,4] [] [] t77055 = true := by
  decide +kernel
def t77054 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77054_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,8,5,0,4] [9] [] t77054 = true := by
  decide +kernel
def t77053 : CertTree := (.conflictDup 3 6 8 10)
theorem t77053_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,0,5,9,4] [] [] t77053 = true := by
  decide +kernel
def t77052 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t77052_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,9,5,0,4] [] [] t77052 = true := by
  decide +kernel
def t77051 : CertTree := (.conflictDup 2 4 4 6)
theorem t77051_ok : checkTreeNode 11 72 10 [1,6,9,2,8,3,0,5,0,4] [] [] t77051 = true := by
  decide +kernel
def t77050 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t77050_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,0,5,0,4] [9] [] t77050 = true := by
  decide +kernel
def t77049 : CertTree := (.advance 8 10 t115547)
theorem t77049_ok : checkTreeNode 11 72 10 [1,0,7,2,0,3,5,0,6,4] [] [] t77049 = true := by
  dsimp only [t77049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115547_ok]
  decide +kernel
def t77048 : CertTree := (.branch false t115543 [(2,t115544),(4,t115545),(7,t115546)])
theorem t77048_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,5,0,9,4] [] [] t77048 = true := by
  dsimp only [t77048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115543_ok,t115544_ok,t115545_ok,t115546_ok]
  decide +kernel
def t77047 : CertTree := (.branch false t115539 [(2,t115540),(4,t115541),(8,t115542)])
theorem t77047_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,5,9,0,4] [] [] t77047 = true := by
  dsimp only [t77047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115539_ok,t115540_ok,t115541_ok,t115542_ok]
  decide +kernel
def t77046 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t77046_ok : checkTreeNode 11 72 10 [1,6,0,2,9,3,5,0,0,4] [] [] t77046 = true := by
  decide +kernel
def t77045 : CertTree := (.branch false t115535 [(4,t115536),(7,t115537),(8,t115538)])
theorem t77045_ok : checkTreeNode 11 72 10 [1,6,9,2,0,3,5,0,0,4] [] [] t77045 = true := by
  dsimp only [t77045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115535_ok,t115536_ok,t115537_ok,t115538_ok]
  decide +kernel
def t77044 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t77044_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,5,0,0,4] [9] [] t77044 = true := by
  decide +kernel
def t77043 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t77043_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,9,8,6,4] [] [] t77043 = true := by
  decide +kernel
def t77042 : CertTree := (.conflictDup 3 6 7 9)
theorem t77042_ok : checkTreeNode 11 72 10 [1,0,5,2,9,3,0,8,6,4] [] [] t77042 = true := by
  decide +kernel
def t77041 : CertTree := (.conflictDup 0 2 8 10)
theorem t77041_ok : checkTreeNode 11 72 10 [1,9,5,2,0,3,0,8,6,4] [] [] t77041 = true := by
  decide +kernel
def t77040 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77040_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,0,8,6,4] [9] [] t77040 = true := by
  decide +kernel
def t77039 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t77039_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,8,9,6,4] [] [] t77039 = true := by
  decide +kernel
def t77038 : CertTree := (.conflictDup 3 5 5 7)
theorem t77038_ok : checkTreeNode 11 72 10 [1,0,5,2,9,3,8,0,6,4] [] [] t77038 = true := by
  decide +kernel
def t77037 : CertTree := (.conflictDup 0 2 8 10)
theorem t77037_ok : checkTreeNode 11 72 10 [1,9,5,2,0,3,8,0,6,4] [] [] t77037 = true := by
  decide +kernel
def t77036 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77036_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,8,0,6,4] [9] [] t77036 = true := by
  decide +kernel
def t77035 : CertTree := (.conflictDup 5 7 8 10)
theorem t77035_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,9,6,8,4] [] [] t77035 = true := by
  decide +kernel
def t77034 : CertTree := (.conflictDup 4 6 8 10)
theorem t77034_ok : checkTreeNode 11 72 10 [1,0,5,2,9,3,0,6,8,4] [] [] t77034 = true := by
  decide +kernel
def t77033 : CertTree := (.conflictDup 1 3 7 9)
theorem t77033_ok : checkTreeNode 11 72 10 [1,9,5,2,0,3,0,6,8,4] [] [] t77033 = true := by
  decide +kernel
def t77032 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77032_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,0,6,8,4] [9] [] t77032 = true := by
  decide +kernel
def t77031 : CertTree := (.branch false t115531 [(1,t115532),(4,t115533),(7,t115534)])
theorem t77031_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,6,0,8,4] [] [] t77031 = true := by
  dsimp only [t77031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115531_ok,t115532_ok,t115533_ok,t115534_ok]
  decide +kernel
def t77030 : CertTree := (.branch false t115528 [(2,t115529),(4,t115530)])
theorem t77030_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,9,8,7,4] [] [] t77030 = true := by
  dsimp only [t77030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115528_ok,t115529_ok,t115530_ok]
  decide +kernel
def t77029 : CertTree := (.conflictDup 3 5 8 10)
theorem t77029_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,0,8,7,4] [] [] t77029 = true := by
  decide +kernel
def t77028 : CertTree := (.conflictDup 2 4 8 10)
theorem t77028_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,0,8,7,4] [] [] t77028 = true := by
  decide +kernel
def t77027 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77027_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,0,8,7,4] [9] [] t77027 = true := by
  decide +kernel
def t77026 : CertTree := (.conflictDup 5 7 8 10)
theorem t77026_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,9,7,8,4] [] [] t77026 = true := by
  decide +kernel
def t77025 : CertTree := (.conflictDup 4 6 8 10)
theorem t77025_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,0,7,8,4] [] [] t77025 = true := by
  decide +kernel
def t77024 : CertTree := (.conflictDup 0 3 7 9)
theorem t77024_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,0,7,8,4] [] [] t77024 = true := by
  decide +kernel
def t77023 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77023_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,0,7,8,4] [9] [] t77023 = true := by
  decide +kernel
def t77022 : CertTree := (.branch false t115525 [(2,t115526),(4,t115527)])
theorem t77022_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,8,7,9,4] [] [] t77022 = true := by
  dsimp only [t77022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115525_ok,t115526_ok,t115527_ok]
  decide +kernel
def t77021 : CertTree := (.conflictDup 3 5 5 7)
theorem t77021_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,8,7,0,4] [] [] t77021 = true := by
  decide +kernel
def t77020 : CertTree := (.conflictDup 0 3 6 8)
theorem t77020_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,8,7,0,4] [] [] t77020 = true := by
  decide +kernel
def t77019 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77019_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,8,7,0,4] [9] [] t77019 = true := by
  decide +kernel
def t77018 : CertTree := (.conflictDup 3 6 8 10)
theorem t77018_ok : checkTreeNode 11 72 10 [1,5,0,2,8,3,0,7,9,4] [] [] t77018 = true := by
  decide +kernel
def t77017 : CertTree := (.dual 9997 [(833,p 0x15292814938a4984a4a34618830c2),(2500,p 0x4a52)] [])
theorem t77017_ok : checkTreeNode 11 72 10 [1,5,0,2,8,3,9,7,0,4] [] [] t77017 = true := by
  decide +kernel
def t77016 : CertTree := (.conflictDup 2 4 4 6)
theorem t77016_ok : checkTreeNode 11 72 10 [1,5,9,2,8,3,0,7,0,4] [] [] t77016 = true := by
  decide +kernel
def t77015 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t77015_ok : checkTreeNode 11 72 10 [1,5,0,2,8,3,0,7,0,4] [9] [] t77015 = true := by
  decide +kernel
def t77014 : CertTree := (.advance 5 7 t115524)
theorem t77014_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,7,9,8,4] [] [] t77014 = true := by
  dsimp only [t77014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115524_ok]
  decide +kernel
def t77013 : CertTree := (.conflictDup 4 6 8 10)
theorem t77013_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,7,0,8,4] [] [] t77013 = true := by
  decide +kernel
def t77012 : CertTree := (.advance 5 7 t115523)
theorem t77012_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,7,0,8,4] [] [] t77012 = true := by
  dsimp only [t77012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115523_ok]
  decide +kernel
def t77011 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t77011_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,7,0,8,4] [9] [] t77011 = true := by
  decide +kernel
def t77010 : CertTree := (.advance 5 7 t115522)
theorem t77010_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,7,8,9,4] [] [] t77010 = true := by
  dsimp only [t77010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115522_ok]
  decide +kernel
def t77009 : CertTree := (.dual 9997 [(833,p 0x15292814938a4984a4a34618830c2),(2500,p 0x4a52)] [])
theorem t77009_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,7,8,0,4] [] [] t77009 = true := by
  decide +kernel
def t77008 : CertTree := (.conflictDup 0 3 6 8)
theorem t77008_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,7,8,0,4] [] [] t77008 = true := by
  decide +kernel
def t77007 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77007_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,7,8,0,4] [9] [] t77007 = true := by
  decide +kernel
def t77006 : CertTree := (.advance 4 6 t115521)
theorem t77006_ok : checkTreeNode 11 72 10 [1,5,0,2,7,3,0,8,0,4] [] [] t77006 = true := by
  dsimp only [t77006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115521_ok]
  decide +kernel
def t43951 : CertTree := (.conflictDup 5 7 7 9)
theorem t43951_ok : checkTreeNode 11 72 9 [1,0,7,2,0,3,8,5,6,4] [] [] t43951 = true := by
  decide +kernel
def t43950 : CertTree := (.conflictDup 3 5 8 10)
theorem t43950_ok : checkTreeNode 11 72 9 [1,0,7,2,8,3,0,5,6,4] [] [] t43950 = true := by
  decide +kernel
def t43949 : CertTree := (.conflictDup 1 3 7 10)
theorem t43949_ok : checkTreeNode 11 72 9 [1,8,7,2,0,3,0,5,6,4] [] [] t43949 = true := by
  decide +kernel
def t43948 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43948_ok : checkTreeNode 11 72 9 [1,0,7,2,0,3,0,5,6,4] [8] [] t43948 = true := by
  decide +kernel
def t43947 : CertTree := (.branch false t77067 [(2,t77068),(4,t77069),(6,t77070)])
theorem t43947_ok : checkTreeNode 11 72 9 [1,7,0,2,0,3,0,5,6,4] [] [] t43947 = true := by
  dsimp only [t43947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77067_ok,t77068_ok,t77069_ok,t77070_ok]
  decide +kernel
def t43946 : CertTree := (.advance 5 7 t77066)
theorem t43946_ok : checkTreeNode 11 72 9 [1,7,0,2,0,3,6,5,0,4] [] [] t43946 = true := by
  dsimp only [t43946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77066_ok]
  decide +kernel
def t43945 : CertTree := (.branch false t77062 [(1,t77063),(4,t77064),(6,t77065)])
theorem t43945_ok : checkTreeNode 11 72 9 [1,0,6,2,0,3,0,5,7,4] [] [] t43945 = true := by
  dsimp only [t43945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77062_ok,t77063_ok,t77064_ok,t77065_ok]
  decide +kernel
def t43944 : CertTree := (.branch false t77058 [(2,t77059),(4,t77060),(6,t77061)])
theorem t43944_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,5,8,4] [] [] t43944 = true := by
  dsimp only [t43944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77058_ok,t77059_ok,t77060_ok,t77061_ok]
  decide +kernel
def t43943 : CertTree := (.branch false t77054 [(2,t77055),(4,t77056),(8,t77057)])
theorem t43943_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,8,5,0,4] [] [] t43943 = true := by
  dsimp only [t43943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77054_ok,t77055_ok,t77056_ok,t77057_ok]
  decide +kernel
def t43942 : CertTree := (.branch false t77050 [(2,t77051),(6,t77052),(8,t77053)])
theorem t43942_ok : checkTreeNode 11 72 9 [1,6,0,2,8,3,0,5,0,4] [] [] t43942 = true := by
  dsimp only [t43942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77050_ok,t77051_ok,t77052_ok,t77053_ok]
  decide +kernel
def t43941 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43941_ok : checkTreeNode 11 72 9 [1,6,8,2,0,3,0,5,0,4] [] [] t43941 = true := by
  decide +kernel
def t43940 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t43940_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,5,0,4] [8] [] t43940 = true := by
  decide +kernel
def t43939 : CertTree := (.advance 2 4 t77049)
theorem t43939_ok : checkTreeNode 11 72 9 [1,0,7,2,0,3,5,0,6,4] [] [] t43939 = true := by
  dsimp only [t43939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77049_ok]
  decide +kernel
def t43938 : CertTree := (.branch false t77044 [(2,t77045),(4,t77046),(7,t77047),(8,t77048)])
theorem t43938_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,5,0,0,4] [] [] t43938 = true := by
  dsimp only [t43938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77044_ok,t77045_ok,t77046_ok,t77047_ok,t77048_ok]
  decide +kernel
def t43937 : CertTree := (.branch false t77040 [(1,t77041),(4,t77042),(6,t77043)])
theorem t43937_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,0,8,6,4] [] [] t43937 = true := by
  dsimp only [t43937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77040_ok,t77041_ok,t77042_ok,t77043_ok]
  decide +kernel
def t43936 : CertTree := (.branch false t77036 [(1,t77037),(4,t77038),(7,t77039)])
theorem t43936_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,8,0,6,4] [] [] t43936 = true := by
  dsimp only [t43936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77036_ok,t77037_ok,t77038_ok,t77039_ok]
  decide +kernel
def t43935 : CertTree := (.conflictDup 3 5 8 10)
theorem t43935_ok : checkTreeNode 11 72 9 [1,0,5,2,8,3,0,0,6,4] [] [] t43935 = true := by
  decide +kernel
def t43934 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t43934_ok : checkTreeNode 11 72 9 [1,8,5,2,0,3,0,0,6,4] [] [] t43934 = true := by
  decide +kernel
def t43933 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43933_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,0,0,6,4] [8] [] t43933 = true := by
  decide +kernel
def t43932 : CertTree := (.branch false t77032 [(1,t77033),(4,t77034),(6,t77035)])
theorem t43932_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,0,6,8,4] [] [] t43932 = true := by
  dsimp only [t43932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77032_ok,t77033_ok,t77034_ok,t77035_ok]
  decide +kernel
def t43931 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e29261e394818a3122082),(834,p 0xa94940d18a4122082)] [])
theorem t43931_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,8,6,0,4] [] [] t43931 = true := by
  decide +kernel
def t43930 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t43930_ok : checkTreeNode 11 72 9 [1,0,5,2,8,3,0,6,0,4] [] [] t43930 = true := by
  decide +kernel
def t43929 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43929_ok : checkTreeNode 11 72 9 [1,8,5,2,0,3,0,6,0,4] [] [] t43929 = true := by
  decide +kernel
def t43928 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t43928_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,0,6,0,4] [8] [] t43928 = true := by
  decide +kernel
def t43927 : CertTree := (.advance 5 7 t77031)
theorem t43927_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,6,0,8,4] [] [] t43927 = true := by
  dsimp only [t43927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77031_ok]
  decide +kernel
def t43926 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29261e394818a3122082),(1,p 0xa1082)] [])
theorem t43926_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,6,8,0,4] [] [] t43926 = true := by
  decide +kernel
def t43925 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t43925_ok : checkTreeNode 11 72 9 [1,0,5,2,8,3,6,0,0,4] [] [] t43925 = true := by
  decide +kernel
def t43924 : CertTree := (.conflictDup 0 2 5 7)
theorem t43924_ok : checkTreeNode 11 72 9 [1,8,5,2,0,3,6,0,0,4] [] [] t43924 = true := by
  decide +kernel
def t43923 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43923_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,6,0,0,4] [8] [] t43923 = true := by
  decide +kernel
def t43922 : CertTree := (.branch false t77027 [(2,t77028),(4,t77029),(6,t77030)])
theorem t43922_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,8,7,4] [] [] t43922 = true := by
  dsimp only [t43922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77027_ok,t77028_ok,t77029_ok,t77030_ok]
  decide +kernel
def t43921 : CertTree := (.conflictDup 5 7 8 10)
theorem t43921_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,8,0,7,4] [] [] t43921 = true := by
  decide +kernel
def t43920 : CertTree := (.conflictDup 4 6 8 10)
theorem t43920_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,0,0,7,4] [] [] t43920 = true := by
  decide +kernel
def t43919 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t43919_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,0,0,7,4] [] [] t43919 = true := by
  decide +kernel
def t43918 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t43918_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,0,7,4] [8] [] t43918 = true := by
  decide +kernel
def t43917 : CertTree := (.branch false t77023 [(2,t77024),(4,t77025),(6,t77026)])
theorem t43917_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,7,8,4] [] [] t43917 = true := by
  dsimp only [t43917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77023_ok,t77024_ok,t77025_ok,t77026_ok]
  decide +kernel
def t43916 : CertTree := (.branch false t77019 [(2,t77020),(4,t77021),(8,t77022)])
theorem t43916_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,8,7,0,4] [] [] t43916 = true := by
  dsimp only [t43916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77019_ok,t77020_ok,t77021_ok,t77022_ok]
  decide +kernel
def t43915 : CertTree := (.branch false t77015 [(2,t77016),(6,t77017),(8,t77018)])
theorem t43915_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,0,7,0,4] [] [] t43915 = true := by
  dsimp only [t43915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77015_ok,t77016_ok,t77017_ok,t77018_ok]
  decide +kernel
def t43914 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43914_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,0,7,0,4] [] [] t43914 = true := by
  decide +kernel
def t43913 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t43913_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,7,0,4] [8] [] t43913 = true := by
  decide +kernel
def t43912 : CertTree := (.branch false t77011 [(2,t77012),(4,t77013),(7,t77014)])
theorem t43912_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,7,0,8,4] [] [] t43912 = true := by
  dsimp only [t43912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77011_ok,t77012_ok,t77013_ok,t77014_ok]
  decide +kernel
def t43911 : CertTree := (.branch false t77007 [(2,t77008),(4,t77009),(8,t77010)])
theorem t43911_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,7,8,0,4] [] [] t43911 = true := by
  dsimp only [t43911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77007_ok,t77008_ok,t77009_ok,t77010_ok]
  decide +kernel
def t43910 : CertTree := (.conflictDup 3 5 5 7)
theorem t43910_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,7,0,0,4] [] [] t43910 = true := by
  decide +kernel
def t43909 : CertTree := (.conflictDup 2 4 5 7)
theorem t43909_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,7,0,0,4] [] [] t43909 = true := by
  decide +kernel
def t43908 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t43908_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,7,0,0,4] [8] [] t43908 = true := by
  decide +kernel
def t43907 : CertTree := (.conflictDup 3 6 8 10)
theorem t43907_ok : checkTreeNode 11 72 9 [1,5,0,2,7,3,0,0,8,4] [] [] t43907 = true := by
  decide +kernel
def t43906 : CertTree := (.advance 3 5 t77006)
theorem t43906_ok : checkTreeNode 11 72 9 [1,5,0,2,7,3,0,8,0,4] [] [] t43906 = true := by
  dsimp only [t43906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77006_ok]
  decide +kernel
def t43905 : CertTree := (.dual 9997 [(833,p 0x5552907108308414420834618830c2),(1667,p 0x2a4210),(833,p 0x264210)] [])
theorem t43905_ok : checkTreeNode 11 72 9 [1,5,0,2,7,3,8,0,0,4] [] [] t43905 = true := by
  decide +kernel
def t43904 : CertTree := (.conflictDup 2 4 4 6)
theorem t43904_ok : checkTreeNode 11 72 9 [1,5,8,2,7,3,0,0,0,4] [] [] t43904 = true := by
  decide +kernel
def t43903 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t43903_ok : checkTreeNode 11 72 9 [1,5,0,2,7,3,0,0,0,4] [8] [] t43903 = true := by
  decide +kernel
def t21456 : CertTree := (.conflictDup 5 7 8 10)
theorem t21456_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,7,5,6,4] [] [] t21456 = true := by
  decide +kernel
def t21455 : CertTree := (.conflictDup 4 6 8 10)
theorem t21455_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,0,5,6,4] [] [] t21455 = true := by
  decide +kernel
def t21454 : CertTree := (.branch false t43948 [(1,t43949),(4,t43950),(6,t43951)])
theorem t21454_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,0,5,6,4] [] [] t21454 = true := by
  dsimp only [t21454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43948_ok,t43949_ok,t43950_ok,t43951_ok]
  decide +kernel
def t21453 : CertTree := (.advance 0 2 t43947)
theorem t21453_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,0,5,6,4] [] [] t21453 = true := by
  dsimp only [t21453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43947_ok]
  decide +kernel
def t21452 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21452_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,0,5,6,4] [7] [] t21452 = true := by
  decide +kernel
def t21451 : CertTree := (.conflictDup 6 8 8 10)
theorem t21451_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,6,5,7,4] [] [] t21451 = true := by
  decide +kernel
def t21450 : CertTree := (.conflictDup 3 5 5 7)
theorem t21450_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,6,5,0,4] [] [] t21450 = true := by
  decide +kernel
def t21449 : CertTree := (.conflictDup 2 4 5 7)
theorem t21449_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,6,5,0,4] [] [] t21449 = true := by
  decide +kernel
def t21448 : CertTree := (.advance 0 2 t43946)
theorem t21448_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,6,5,0,4] [] [] t21448 = true := by
  dsimp only [t21448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43946_ok]
  decide +kernel
def t21447 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21447_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,6,5,0,4] [7] [] t21447 = true := by
  decide +kernel
def t21446 : CertTree := (.advance 2 4 t43945)
theorem t21446_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,0,5,7,4] [] [] t21446 = true := by
  dsimp only [t21446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43945_ok]
  decide +kernel
def t21445 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29261e394818a3122082),(1,p 0xa1082)] [])
theorem t21445_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,7,5,0,4] [] [] t21445 = true := by
  decide +kernel
def t21444 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t21444_ok : checkTreeNode 11 72 8 [1,0,6,2,7,3,0,5,0,4] [] [] t21444 = true := by
  decide +kernel
def t21443 : CertTree := (.conflictDup 0 2 2 4)
theorem t21443_ok : checkTreeNode 11 72 8 [1,7,6,2,0,3,0,5,0,4] [] [] t21443 = true := by
  decide +kernel
def t21442 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21442_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,0,5,0,4] [7] [] t21442 = true := by
  decide +kernel
def t21441 : CertTree := (.branch false t43940 [(2,t43941),(4,t43942),(6,t43943),(8,t43944)])
theorem t21441_ok : checkTreeNode 11 72 8 [1,6,0,2,0,3,0,5,0,4] [] [] t21441 = true := by
  dsimp only [t21441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43940_ok,t43941_ok,t43942_ok,t43943_ok,t43944_ok]
  decide +kernel
def t21440 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t21440_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,5,7,6,4] [] [] t21440 = true := by
  decide +kernel
def t21439 : CertTree := (.conflictDup 4 6 8 10)
theorem t21439_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,5,0,6,4] [] [] t21439 = true := by
  decide +kernel
def t21438 : CertTree := (.advance 5 7 t43939)
theorem t21438_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,5,0,6,4] [] [] t21438 = true := by
  dsimp only [t21438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43939_ok]
  decide +kernel
def t21437 : CertTree := (.conflictDup 0 2 5 7)
theorem t21437_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,5,0,6,4] [] [] t21437 = true := by
  decide +kernel
def t21436 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t21436_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,5,0,6,4] [7] [] t21436 = true := by
  decide +kernel
def t21435 : CertTree := (.advance 5 7 t43938)
theorem t21435_ok : checkTreeNode 11 72 8 [1,6,0,2,0,3,5,0,0,4] [] [] t21435 = true := by
  dsimp only [t21435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43938_ok]
  decide +kernel
def t21434 : CertTree := (.branch false t43933 [(1,t43934),(4,t43935),(6,t43936),(7,t43937)])
theorem t21434_ok : checkTreeNode 11 72 8 [1,0,5,2,0,3,0,0,6,4] [] [] t21434 = true := by
  dsimp only [t21434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43933_ok,t43934_ok,t43935_ok,t43936_ok,t43937_ok]
  decide +kernel
def t21433 : CertTree := (.branch false t43928 [(1,t43929),(4,t43930),(6,t43931),(8,t43932)])
theorem t21433_ok : checkTreeNode 11 72 8 [1,0,5,2,0,3,0,6,0,4] [] [] t21433 = true := by
  dsimp only [t21433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43928_ok,t43929_ok,t43930_ok,t43931_ok,t43932_ok]
  decide +kernel
def t21432 : CertTree := (.branch false t43923 [(1,t43924),(4,t43925),(7,t43926),(8,t43927)])
theorem t21432_ok : checkTreeNode 11 72 8 [1,0,5,2,0,3,6,0,0,4] [] [] t21432 = true := by
  dsimp only [t21432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43923_ok,t43924_ok,t43925_ok,t43926_ok,t43927_ok]
  decide +kernel
def t21431 : CertTree := (.branch false t43918 [(2,t43919),(4,t43920),(6,t43921),(7,t43922)])
theorem t21431_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,0,7,4] [] [] t21431 = true := by
  dsimp only [t21431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43918_ok,t43919_ok,t43920_ok,t43921_ok,t43922_ok]
  decide +kernel
def t21430 : CertTree := (.branch false t43913 [(2,t43914),(4,t43915),(6,t43916),(8,t43917)])
theorem t21430_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,7,0,4] [] [] t21430 = true := by
  dsimp only [t21430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43913_ok,t43914_ok,t43915_ok,t43916_ok,t43917_ok]
  decide +kernel
def t21429 : CertTree := (.branch false t43908 [(2,t43909),(4,t43910),(7,t43911),(8,t43912)])
theorem t21429_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,7,0,0,4] [] [] t21429 = true := by
  dsimp only [t21429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43908_ok,t43909_ok,t43910_ok,t43911_ok,t43912_ok]
  decide +kernel
def t21428 : CertTree := (.branch false t43903 [(2,t43904),(6,t43905),(7,t43906),(8,t43907)])
theorem t21428_ok : checkTreeNode 11 72 8 [1,5,0,2,7,3,0,0,0,4] [] [] t21428 = true := by
  dsimp only [t21428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43903_ok,t43904_ok,t43905_ok,t43906_ok,t43907_ok]
  decide +kernel
def t21427 : CertTree := (.dual 4 [(1,p 0x154d120e61a3148)] [])
theorem t21427_ok : checkTreeNode 11 72 8 [1,5,7,2,0,3,0,0,0,4] [] [] t21427 = true := by
  decide +kernel
def t21426 : CertTree := (.dual 10000 [(526,p 0x1555528e622394834518828c2),(527,p 0x1555520e61e31482c418820c2),(175,p 0x155511ce61a314824418820c2),(351,p 0x4c8420294a)] [])
theorem t21426_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,0,0,4] [7] [] t21426 = true := by
  decide +kernel
def t7982 : CertTree := (.branch false t21452 [(1,t21453),(2,t21454),(4,t21455),(6,t21456)])
theorem t7982_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,5,6,4] [] [] t7982 = true := by
  dsimp only [t7982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21452_ok,t21453_ok,t21454_ok,t21455_ok,t21456_ok]
  decide +kernel
def t7981 : CertTree := (.branch false t21447 [(1,t21448),(2,t21449),(4,t21450),(8,t21451)])
theorem t7981_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,6,5,0,4] [] [] t7981 = true := by
  dsimp only [t7981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21447_ok,t21448_ok,t21449_ok,t21450_ok,t21451_ok]
  decide +kernel
def t7980 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t7980_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,0,5,0,4] [] [] t7980 = true := by
  decide +kernel
def t7979 : CertTree := (.branch false t21442 [(1,t21443),(4,t21444),(6,t21445),(8,t21446)])
theorem t7979_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,0,5,0,4] [] [] t7979 = true := by
  dsimp only [t7979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21442_ok,t21443_ok,t21444_ok,t21445_ok,t21446_ok]
  decide +kernel
def t7978 : CertTree := (.advance 0 2 t21441)
theorem t7978_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,0,5,0,4] [] [] t7978 = true := by
  dsimp only [t7978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21441_ok]
  decide +kernel
def t7977 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t7977_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,5,0,4] [6] [] t7977 = true := by
  decide +kernel
def t7976 : CertTree := (.branch false t21436 [(1,t21437),(2,t21438),(4,t21439),(7,t21440)])
theorem t7976_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,5,0,6,4] [] [] t7976 = true := by
  dsimp only [t7976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21436_ok,t21437_ok,t21438_ok,t21439_ok,t21440_ok]
  decide +kernel
def t7975 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t7975_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,5,6,0,4] [] [] t7975 = true := by
  decide +kernel
def t7974 : CertTree := (.conflictDup 3 5 5 7)
theorem t7974_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,5,0,0,4] [] [] t7974 = true := by
  decide +kernel
def t7973 : CertTree := (.conflictDup 2 4 5 7)
theorem t7973_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,5,0,0,4] [] [] t7973 = true := by
  decide +kernel
def t7972 : CertTree := (.advance 0 2 t21435)
theorem t7972_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,5,0,0,4] [] [] t7972 = true := by
  dsimp only [t7972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21435_ok]
  decide +kernel
def t7971 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t7971_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,5,0,0,4] [6] [] t7971 = true := by
  decide +kernel
def t7970 : CertTree := (.advance 2 4 t21434)
theorem t7970_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,0,0,6,4] [] [] t7970 = true := by
  dsimp only [t7970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21434_ok]
  decide +kernel
def t7969 : CertTree := (.advance 2 4 t21433)
theorem t7969_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,0,6,0,4] [] [] t7969 = true := by
  dsimp only [t7969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21433_ok]
  decide +kernel
def t7968 : CertTree := (.advance 2 4 t21432)
theorem t7968_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,6,0,0,4] [] [] t7968 = true := by
  dsimp only [t7968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21432_ok]
  decide +kernel
def t7967 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t7967_ok : checkTreeNode 11 72 7 [1,0,5,2,6,3,0,0,0,4] [] [] t7967 = true := by
  decide +kernel
def t7966 : CertTree := (.conflictDup 0 2 2 4)
theorem t7966_ok : checkTreeNode 11 72 7 [1,6,5,2,0,3,0,0,0,4] [] [] t7966 = true := by
  decide +kernel
def t7965 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t7965_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,0,0,0,4] [6] [] t7965 = true := by
  decide +kernel
def t7964 : CertTree := (.branch false t21426 [(2,t21427),(4,t21428),(6,t21429),(7,t21430),(8,t21431)])
theorem t7964_ok : checkTreeNode 11 72 7 [1,5,0,2,0,3,0,0,0,4] [] [] t7964 = true := by
  dsimp only [t7964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21426_ok,t21427_ok,t21428_ok,t21429_ok,t21430_ok,t21431_ok]
  decide +kernel
def t2302 : CertTree := (.branch false t7977 [(1,t7978),(2,t7979),(4,t7980),(6,t7981),(8,t7982)])
theorem t2302_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,5,0,4] [] [] t2302 = true := by
  dsimp only [t2302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7977_ok,t7978_ok,t7979_ok,t7980_ok,t7981_ok,t7982_ok]
  decide +kernel
def t2301 : CertTree := (.branch false t7971 [(1,t7972),(2,t7973),(4,t7974),(7,t7975),(8,t7976)])
theorem t2301_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,5,0,0,4] [] [] t2301 = true := by
  dsimp only [t2301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7971_ok,t7972_ok,t7973_ok,t7974_ok,t7975_ok,t7976_ok]
  decide +kernel
def t2300 : CertTree := (.dual 10001 [(250,p 0x1555528e612728939079a3082),(375,p 0x1555524e610728839069a3082),(1063,p 0x5533c739848a1082),(62,p 0x54942048a1082),(750,p 0x1521080a1082)] [])
theorem t2300_ok : checkTreeNode 11 72 6 [1,0,0,2,5,3,0,0,0,4] [] [] t2300 = true := by
  decide +kernel
def t2299 : CertTree := (.branch false t7965 [(1,t7966),(4,t7967),(6,t7968),(7,t7969),(8,t7970)])
theorem t2299_ok : checkTreeNode 11 72 6 [1,0,5,2,0,3,0,0,0,4] [] [] t2299 = true := by
  dsimp only [t2299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7965_ok,t7966_ok,t7967_ok,t7968_ok,t7969_ok,t7970_ok]
  decide +kernel
def t2298 : CertTree := (.advance 0 2 t7964)
theorem t2298_ok : checkTreeNode 11 72 6 [1,5,0,2,0,3,0,0,0,4] [] [] t2298 = true := by
  dsimp only [t2298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7964_ok]
  decide +kernel
def t2297 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t2297_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,0,0,4] [5] [] t2297 = true := by
  decide +kernel
end Pure11L72
