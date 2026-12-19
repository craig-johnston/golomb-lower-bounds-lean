import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t125392 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t125392_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,10,2,11,3,6] [] [] t125392 = true := by
  decide +kernel
def t125391 : CertTree := (.conflictDup 3 5 5 8)
theorem t125391_ok : checkTreeNode 12 85 12 [1,4,0,11,8,7,10,2,0,3,6] [] [] t125391 = true := by
  decide +kernel
def t125390 : CertTree := (.conflictDup 1 3 4 6)
theorem t125390_ok : checkTreeNode 12 85 12 [1,4,11,0,8,7,10,2,0,3,6] [] [] t125390 = true := by
  decide +kernel
def t125389 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125389_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,10,2,0,3,6] [11] [] t125389 = true := by
  decide +kernel
def t125388 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t125388_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,2,11,3,6] [] [] t125388 = true := by
  decide +kernel
def t125387 : CertTree := (.conflictDup 3 5 5 7)
theorem t125387_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,11,2,0,3,6] [] [] t125387 = true := by
  decide +kernel
def t125386 : CertTree := (.conflictDup 1 3 4 6)
theorem t125386_ok : checkTreeNode 12 85 12 [1,4,11,10,8,7,0,2,0,3,6] [] [] t125386 = true := by
  decide +kernel
def t125385 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125385_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,2,0,3,6] [11] [] t125385 = true := by
  decide +kernel
def t125384 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125384_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,10,2,11,3,6] [] [] t125384 = true := by
  decide +kernel
def t125383 : CertTree := (.conflictDup 3 5 5 8)
theorem t125383_ok : checkTreeNode 12 85 12 [1,4,0,8,11,7,10,2,0,3,6] [] [] t125383 = true := by
  decide +kernel
def t125382 : CertTree := (.conflictDup 2 4 5 8)
theorem t125382_ok : checkTreeNode 12 85 12 [1,4,11,8,0,7,10,2,0,3,6] [] [] t125382 = true := by
  decide +kernel
def t125381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125381_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,10,2,0,3,6] [11] [] t125381 = true := by
  decide +kernel
def t125380 : CertTree := (.dual 10003 [(357,p 0x5c939841ca2c418820c2),(1072,p 0x4c839839ca2c418820c2)] [])
theorem t125380_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,2,11,3,6] [] [] t125380 = true := by
  decide +kernel
def t125379 : CertTree := (.conflictDup 3 5 5 7)
theorem t125379_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,11,2,0,3,6] [] [] t125379 = true := by
  decide +kernel
def t125378 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t125378_ok : checkTreeNode 12 85 12 [1,4,11,8,10,7,0,2,0,3,6] [] [] t125378 = true := by
  decide +kernel
def t125377 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125377_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,2,0,3,6] [11] [] t125377 = true := by
  decide +kernel
def t125376 : CertTree := (.conflictDup 0 3 7 9)
theorem t125376_ok : checkTreeNode 12 85 12 [1,4,8,0,10,7,0,2,11,3,6] [] [] t125376 = true := by
  decide +kernel
def t125375 : CertTree := (.conflictDup 0 3 6 8)
theorem t125375_ok : checkTreeNode 12 85 12 [1,4,8,0,10,7,11,2,0,3,6] [] [] t125375 = true := by
  decide +kernel
def t125374 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t125374_ok : checkTreeNode 12 85 12 [1,4,8,11,10,7,0,2,0,3,6] [] [] t125374 = true := by
  decide +kernel
def t125373 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125373_ok : checkTreeNode 12 85 12 [1,4,8,0,10,7,0,2,0,3,6] [11] [] t125373 = true := by
  decide +kernel
def t125372 : CertTree := (.conflictDup 5 8 8 11)
theorem t125372_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,10,2,11,3,6] [] [] t125372 = true := by
  decide +kernel
def t125371 : CertTree := (.conflictDup 3 5 5 7)
theorem t125371_ok : checkTreeNode 12 85 12 [1,4,0,11,7,8,10,2,0,3,6] [] [] t125371 = true := by
  decide +kernel
def t125370 : CertTree := (.conflictDup 1 3 4 6)
theorem t125370_ok : checkTreeNode 12 85 12 [1,4,11,0,7,8,10,2,0,3,6] [] [] t125370 = true := by
  decide +kernel
def t125369 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125369_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,10,2,0,3,6] [11] [] t125369 = true := by
  decide +kernel
def t125368 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t125368_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,2,11,3,6] [] [] t125368 = true := by
  decide +kernel
def t125367 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t125367_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,11,2,0,3,6] [] [] t125367 = true := by
  decide +kernel
def t125366 : CertTree := (.conflictDup 1 3 4 6)
theorem t125366_ok : checkTreeNode 12 85 12 [1,4,11,10,7,8,0,2,0,3,6] [] [] t125366 = true := by
  decide +kernel
def t125365 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125365_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,2,0,3,6] [11] [] t125365 = true := by
  decide +kernel
def t125364 : CertTree := (.conflictDup 5 8 8 11)
theorem t125364_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,10,2,11,3,6] [] [] t125364 = true := by
  decide +kernel
def t125363 : CertTree := (.conflictDup 3 5 5 7)
theorem t125363_ok : checkTreeNode 12 85 12 [1,4,0,7,11,8,10,2,0,3,6] [] [] t125363 = true := by
  decide +kernel
def t125362 : CertTree := (.conflictDup 2 4 5 7)
theorem t125362_ok : checkTreeNode 12 85 12 [1,4,11,7,0,8,10,2,0,3,6] [] [] t125362 = true := by
  decide +kernel
def t125361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125361_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,10,2,0,3,6] [11] [] t125361 = true := by
  decide +kernel
def t125360 : CertTree := (.dual 10003 [(357,p 0x5c939841ca2c418820c2),(1072,p 0x4c839839ca2c418820c2)] [])
theorem t125360_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,2,11,3,6] [] [] t125360 = true := by
  decide +kernel
def t125359 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t125359_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,11,2,0,3,6] [] [] t125359 = true := by
  decide +kernel
def t125358 : CertTree := (.conflictDup 2 4 4 6)
theorem t125358_ok : checkTreeNode 12 85 12 [1,4,11,7,10,8,0,2,0,3,6] [] [] t125358 = true := by
  decide +kernel
def t125357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125357_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,2,0,3,6] [11] [] t125357 = true := by
  decide +kernel
def t88550 : CertTree := (.conflictDup 4 6 7 10)
theorem t88550_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,2,10,3,6] [] [] t88550 = true := by
  decide +kernel
def t88549 : CertTree := (.branch false t125389 [(2,t125390),(3,t125391),(8,t125392)])
theorem t88549_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,10,2,0,3,6] [] [] t88549 = true := by
  dsimp only [t88549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125389_ok,t125390_ok,t125391_ok,t125392_ok]
  decide +kernel
def t88548 : CertTree := (.branch false t125385 [(2,t125386),(6,t125387),(8,t125388)])
theorem t88548_ok : checkTreeNode 12 85 11 [1,4,0,10,8,7,0,2,0,3,6] [] [] t88548 = true := by
  dsimp only [t88548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125385_ok,t125386_ok,t125387_ok,t125388_ok]
  decide +kernel
def t88547 : CertTree := (.conflictDup 0 3 4 6)
theorem t88547_ok : checkTreeNode 12 85 11 [1,4,10,0,8,7,0,2,0,3,6] [] [] t88547 = true := by
  decide +kernel
def t88546 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88546_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,2,0,3,6] [10] [] t88546 = true := by
  decide +kernel
def t88545 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t88545_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,2,10,3,6] [] [] t88545 = true := by
  decide +kernel
def t88544 : CertTree := (.branch false t125381 [(2,t125382),(4,t125383),(8,t125384)])
theorem t88544_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,10,2,0,3,6] [] [] t88544 = true := by
  dsimp only [t88544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125381_ok,t125382_ok,t125383_ok,t125384_ok]
  decide +kernel
def t88543 : CertTree := (.branch false t125377 [(2,t125378),(6,t125379),(8,t125380)])
theorem t88543_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,0,2,0,3,6] [] [] t88543 = true := by
  dsimp only [t88543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125377_ok,t125378_ok,t125379_ok,t125380_ok]
  decide +kernel
def t88542 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t88542_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,0,2,0,3,6] [] [] t88542 = true := by
  decide +kernel
def t88541 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88541_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,2,0,3,6] [10] [] t88541 = true := by
  decide +kernel
def t88540 : CertTree := (.conflictDup 0 3 8 10)
theorem t88540_ok : checkTreeNode 12 85 11 [1,4,8,0,0,7,0,2,10,3,6] [] [] t88540 = true := by
  decide +kernel
def t88539 : CertTree := (.conflictDup 1 3 6 8)
theorem t88539_ok : checkTreeNode 12 85 11 [1,4,8,0,0,7,10,2,0,3,6] [] [] t88539 = true := by
  decide +kernel
def t88538 : CertTree := (.branch false t125373 [(3,t125374),(6,t125375),(8,t125376)])
theorem t88538_ok : checkTreeNode 12 85 11 [1,4,8,0,10,7,0,2,0,3,6] [] [] t88538 = true := by
  dsimp only [t88538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125373_ok,t125374_ok,t125375_ok,t125376_ok]
  decide +kernel
def t88537 : CertTree := (.dual 10000 [(714,p 0x172d282241cc4462903146),(1429,p 0xa94941120e61a2948)] [])
theorem t88537_ok : checkTreeNode 12 85 11 [1,4,8,10,0,7,0,2,0,3,6] [] [] t88537 = true := by
  decide +kernel
def t88536 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88536_ok : checkTreeNode 12 85 11 [1,4,8,0,0,7,0,2,0,3,6] [10] [] t88536 = true := by
  decide +kernel
def t88535 : CertTree := (.conflictDup 4 6 7 10)
theorem t88535_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,2,10,3,6] [] [] t88535 = true := by
  decide +kernel
def t88534 : CertTree := (.branch false t125369 [(2,t125370),(3,t125371),(8,t125372)])
theorem t88534_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,10,2,0,3,6] [] [] t88534 = true := by
  dsimp only [t88534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125369_ok,t125370_ok,t125371_ok,t125372_ok]
  decide +kernel
def t88533 : CertTree := (.branch false t125365 [(2,t125366),(6,t125367),(8,t125368)])
theorem t88533_ok : checkTreeNode 12 85 11 [1,4,0,10,7,8,0,2,0,3,6] [] [] t88533 = true := by
  dsimp only [t88533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125365_ok,t125366_ok,t125367_ok,t125368_ok]
  decide +kernel
def t88532 : CertTree := (.conflictDup 0 3 4 6)
theorem t88532_ok : checkTreeNode 12 85 11 [1,4,10,0,7,8,0,2,0,3,6] [] [] t88532 = true := by
  decide +kernel
def t88531 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88531_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,2,0,3,6] [10] [] t88531 = true := by
  decide +kernel
def t88530 : CertTree := (.dual 10003 [(357,p 0x1724e62231482c418820c2),(1072,p 0x1320e61e31482c418820c2),(357,p 0x314a),(357,p 0x294a)] [])
theorem t88530_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,2,10,3,6] [] [] t88530 = true := by
  decide +kernel
def t88529 : CertTree := (.branch false t125361 [(2,t125362),(4,t125363),(8,t125364)])
theorem t88529_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,10,2,0,3,6] [] [] t88529 = true := by
  dsimp only [t88529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125361_ok,t125362_ok,t125363_ok,t125364_ok]
  decide +kernel
def t88528 : CertTree := (.branch false t125357 [(2,t125358),(6,t125359),(8,t125360)])
theorem t88528_ok : checkTreeNode 12 85 11 [1,4,0,7,10,8,0,2,0,3,6] [] [] t88528 = true := by
  dsimp only [t88528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125357_ok,t125358_ok,t125359_ok,t125360_ok]
  decide +kernel
def t88527 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t88527_ok : checkTreeNode 12 85 11 [1,4,10,7,0,8,0,2,0,3,6] [] [] t88527 = true := by
  decide +kernel
def t88526 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88526_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,2,0,3,6] [10] [] t88526 = true := by
  decide +kernel
def t52580 : CertTree := (.branch false t88546 [(2,t88547),(3,t88548),(6,t88549),(8,t88550)])
theorem t52580_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,0,2,0,3,6] [] [] t52580 = true := by
  dsimp only [t52580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88546_ok,t88547_ok,t88548_ok,t88549_ok,t88550_ok]
  decide +kernel
def t52579 : CertTree := (.branch false t88541 [(2,t88542),(4,t88543),(6,t88544),(8,t88545)])
theorem t52579_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,0,2,0,3,6] [] [] t52579 = true := by
  dsimp only [t52579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88541_ok,t88542_ok,t88543_ok,t88544_ok,t88545_ok]
  decide +kernel
def t52578 : CertTree := (.branch false t88536 [(3,t88537),(4,t88538),(6,t88539),(8,t88540)])
theorem t52578_ok : checkTreeNode 12 85 10 [1,4,8,0,0,7,0,2,0,3,6] [] [] t52578 = true := by
  dsimp only [t52578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88536_ok,t88537_ok,t88538_ok,t88539_ok,t88540_ok]
  decide +kernel
def t52577 : CertTree := (.branch false t88531 [(2,t88532),(3,t88533),(6,t88534),(8,t88535)])
theorem t52577_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,0,2,0,3,6] [] [] t52577 = true := by
  dsimp only [t52577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88531_ok,t88532_ok,t88533_ok,t88534_ok,t88535_ok]
  decide +kernel
def t52576 : CertTree := (.branch false t88526 [(2,t88527),(4,t88528),(6,t88529),(8,t88530)])
theorem t52576_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,0,2,0,3,6] [] [] t52576 = true := by
  dsimp only [t52576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88526_ok,t88527_ok,t88528_ok,t88529_ok,t88530_ok]
  decide +kernel
def t27783 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27783_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,2,8,3,6] [] [] t27783 = true := by
  decide +kernel
def t27782 : CertTree := (.dual 9 [(1,p 0xb96940a49c4a4c44d2c418820c2),(2,p 0x59218c6)] [])
theorem t27782_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,8,2,0,3,6] [] [] t27782 = true := by
  decide +kernel
def t27781 : CertTree := (.advance 9 11 t52580)
theorem t27781_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,0,2,0,3,6] [] [] t27781 = true := by
  dsimp only [t27781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52580_ok]
  decide +kernel
def t27780 : CertTree := (.advance 9 11 t52579)
theorem t27780_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,0,2,0,3,6] [] [] t27780 = true := by
  dsimp only [t27780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52579_ok]
  decide +kernel
def t27779 : CertTree := (.advance 9 11 t52578)
theorem t27779_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,0,2,0,3,6] [] [] t27779 = true := by
  dsimp only [t27779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52578_ok]
  decide +kernel
def t27778 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27778_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,2,0,3,6] [8] [] t27778 = true := by
  decide +kernel
def t27777 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27777_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,2,8,3,6] [] [] t27777 = true := by
  decide +kernel
def t27776 : CertTree := (.dual 20 [(1,p 0xb96940b49c99062912c518828c2),(1,p 0xb96940b49c990628d2c518828c2),(2,p 0x631818c6)] [])
theorem t27776_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,8,2,0,3,6] [] [] t27776 = true := by
  decide +kernel
def t27775 : CertTree := (.advance 9 11 t52577)
theorem t27775_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,0,2,0,3,6] [] [] t27775 = true := by
  dsimp only [t27775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52577_ok]
  decide +kernel
def t27774 : CertTree := (.dual 16 [(1,p 0xb96941544831431882c518828c2),(1,p 0xb96941544831431882c418820c2),(2,p 0x318c)] [])
theorem t27774_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,0,2,0,3,6] [] [] t27774 = true := by
  decide +kernel
def t27773 : CertTree := (.dual 16 [(1,p 0xb96941544831468a41852082902),(1,p 0xb96941544831468a41842082102),(2,p 0x318c)] [])
theorem t27773_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,0,2,0,3,6] [] [] t27773 = true := by
  decide +kernel
def t27772 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27772_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,2,0,3,6] [8] [] t27772 = true := by
  decide +kernel
def t27771 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27771_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,2,8,3,6] [] [] t27771 = true := by
  decide +kernel
def t27770 : CertTree := (.dual 5001 [(470,p 0xb96940b49c9a239482c518828c2),(43,p 0xb96940949c89a294824418820c2),(171,p 0x1a294a1c318818c2),(427,p 0x318c)] [])
theorem t27770_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,8,2,0,3,6] [] [] t27770 = true := by
  decide +kernel
def t27769 : CertTree := (.advance 9 11 t52576)
theorem t27769_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,0,2,0,3,6] [] [] t27769 = true := by
  dsimp only [t27769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52576_ok]
  decide +kernel
def t27768 : CertTree := (.dual 16 [(1,p 0xb96941544831431882c518828c2),(1,p 0xb96941544831431882c418820c2),(2,p 0x318c)] [])
theorem t27768_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,0,2,0,3,6] [] [] t27768 = true := by
  decide +kernel
def t27767 : CertTree := (.dual 9997 [(333,p 0xb9694174d11ca40c51852882942),(667,p 0x2e5a504d13c62902946),(333,p 0x172d282289e3148),(667,p 0x79a294a)] [])
theorem t27767_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,0,2,0,3,6] [] [] t27767 = true := by
  decide +kernel
def t27766 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27766_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,2,0,3,6] [8] [] t27766 = true := by
  decide +kernel
def t14017 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14017_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,2,7,3,5] [] [] t14017 = true := by
  decide +kernel
def t14016 : CertTree := (.dual 10002 [(268,p 0xb96940b49c5a4c4d120831a3082),(357,p 0xb96940b49c524c44d1883122082),(1295,p 0x264a5034910830e1882)] [])
theorem t14016_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,7,2,0,3,5] [] [] t14016 = true := by
  decide +kernel
def t14015 : CertTree := (.dual 9998 [(667,p 0xb96941520e610728d1883122082),(666,p 0xb96941320e610728d1483122082),(1000,p 0xa1082)] [])
theorem t14015_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,0,2,0,3,5] [] [] t14015 = true := by
  decide +kernel
def t14014 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t14014_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,0,2,0,3,5] [] [] t14014 = true := by
  decide +kernel
def t14013 : CertTree := (.conflictDup 0 2 9 11)
theorem t14013_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,0,2,0,3,5] [] [] t14013 = true := by
  decide +kernel
def t14012 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14012_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,2,0,3,5] [7] [] t14012 = true := by
  decide +kernel
def t14011 : CertTree := (.conflictDup 7 9 9 11)
theorem t14011_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,2,7,3,6] [] [] t14011 = true := by
  decide +kernel
def t14010 : CertTree := (.conflictDup 6 8 9 11)
theorem t14010_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,7,2,0,3,6] [] [] t14010 = true := by
  decide +kernel
def t14009 : CertTree := (.branch false t27778 [(2,t27779),(3,t27780),(4,t27781),(6,t27782),(8,t27783)])
theorem t14009_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,0,2,0,3,6] [] [] t14009 = true := by
  dsimp only [t14009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27778_ok,t27779_ok,t27780_ok,t27781_ok,t27782_ok,t27783_ok]
  decide +kernel
def t14008 : CertTree := (.branch false t27772 [(2,t27773),(3,t27774),(5,t27775),(6,t27776),(8,t27777)])
theorem t14008_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,0,2,0,3,6] [] [] t14008 = true := by
  dsimp only [t14008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27772_ok,t27773_ok,t27774_ok,t27775_ok,t27776_ok,t27777_ok]
  decide +kernel
def t14007 : CertTree := (.branch false t27766 [(2,t27767),(4,t27768),(5,t27769),(6,t27770),(8,t27771)])
theorem t14007_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,0,2,0,3,6] [] [] t14007 = true := by
  dsimp only [t14007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27766_ok,t27767_ok,t27768_ok,t27769_ok,t27770_ok,t27771_ok]
  decide +kernel
def t14006 : CertTree := (.dual 40 [(2,p 0x172d282a8a268a41852082902),(4,p 0x172d282289a58841842082102),(2,p 0x226962108),(1,p 0x89a294a),(2,p 0x79a294a),(5,p 0x1a294a)] [])
theorem t14006_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,0,2,0,3,6] [] [] t14006 = true := by
  decide +kernel
def t14005 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t14005_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,2,0,3,6] [7] [] t14005 = true := by
  decide +kernel
def t6395 : CertTree := (.conflictDup 7 9 9 11)
theorem t6395_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,2,6,3,5] [] [] t6395 = true := by
  decide +kernel
def t6394 : CertTree := (.conflictDup 6 8 9 11)
theorem t6394_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,2,0,3,5] [] [] t6394 = true := by
  decide +kernel
def t6393 : CertTree := (.branch false t14012 [(1,t14013),(3,t14014),(4,t14015),(6,t14016),(8,t14017)])
theorem t6393_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,2,0,3,5] [] [] t6393 = true := by
  dsimp only [t6393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14012_ok,t14013_ok,t14014_ok,t14015_ok,t14016_ok,t14017_ok]
  decide +kernel
def t6392 : CertTree := (.dual 10001 [(417,p 0x172d282a890628d1883162882),(833,p 0x172d282a890628d1483122082),(833,p 0x18c60a1082)] [])
theorem t6392_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,2,0,3,5] [] [] t6392 = true := by
  decide +kernel
def t6391 : CertTree := (.dual 9998 [(333,p 0x172d282e9a2394818a3162882),(667,p 0x172d282689e314814a3122082),(333,p 0xb96941144f18a4122082),(667,p 0x3cd14a50a1082)] [])
theorem t6391_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,2,0,3,5] [] [] t6391 = true := by
  decide +kernel
def t6390 : CertTree := (.dual 10002 [(1667,p 0x172d282289a58a41842082102),(3333,p 0x79a294a)] [])
theorem t6390_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,2,0,3,5] [] [] t6390 = true := by
  decide +kernel
def t6389 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6389_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,2,0,3,5] [6] [] t6389 = true := by
  decide +kernel
def t6388 : CertTree := (.branch false t14005 [(2,t14006),(3,t14007),(4,t14008),(5,t14009),(6,t14010),(8,t14011)])
theorem t6388_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,2,0,3,6] [] [] t6388 = true := by
  dsimp only [t6388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14005_ok,t14006_ok,t14007_ok,t14008_ok,t14009_ok,t14010_ok,t14011_ok]
  decide +kernel
def t6387 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t6387_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,2,6,3,0] [] [] t6387 = true := by
  decide +kernel
def t6386 : CertTree := (.dual 10003 [(455,p 0xb96b5172d2814939144d2c518820c2),(454,p 0xb96b5172d2812939144d2c518820c2),(455,p 0xb96b5172d2812939144d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t6386_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,6,2,0,3,0] [] [] t6386 = true := by
  decide +kernel
def t6385 : CertTree := (.dual 17 [(1,p 0xb96b5172d282a49cc44d34518828c2),(1,p 0xb96b5172d282a41cc44d2c418820c2)] [])
theorem t6385_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,0,2,0,3,0] [] [] t6385 = true := by
  decide +kernel
def t6384 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a890628d2c518820c2),(454,p 0xb96b5172d2826890628d2c518820c2),(455,p 0xb96b5172d2826890628d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t6384_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,0,2,0,3,0] [] [] t6384 = true := by
  decide +kernel
def t6383 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a8a231482c518820c2),(454,p 0xb96b5172d28268a231482c518820c2),(455,p 0xb96b5172d28268a2314824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t6383_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,0,2,0,3,0] [] [] t6383 = true := by
  decide +kernel
def t6382 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a8a268a41852082102),(454,p 0xb96b5172d28268a268a41852082102),(455,p 0xb96b5172d28268a268841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t6382_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,0,2,0,3,0] [] [] t6382 = true := by
  decide +kernel
def t6381 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t6381_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,2,0,3,0] [6] [] t6381 = true := by
  decide +kernel
def t2398 : CertTree := (.branch false t6389 [(1,t6390),(3,t6391),(4,t6392),(5,t6393),(6,t6394),(8,t6395)])
theorem t2398_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,2,0,3,5] [] [] t2398 = true := by
  dsimp only [t2398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6389_ok,t6390_ok,t6391_ok,t6392_ok,t6393_ok,t6394_ok,t6395_ok]
  decide +kernel
def t2397 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f1883162882),(1,p 0xb96b50b5a45ad04d13cd1483122082),(2,p 0xb96b50b5a45ad04513cd1083122082),(3,p 0x172d6a16b4913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t2397_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,2,5,3,0] [] [] t2397 = true := by
  decide +kernel
def t2396 : CertTree := (.dual 9999 [(165,p 0xb96b5172d281693954511883162882),(331,p 0xb96b5172d2816939144f1483162882),(578,p 0xb96b5172d2816939144d1483122082),(83,p 0x2e5ad43cb10840e1082),(579,p 0x2e5ad434b10840a1082),(578,p 0x2e5ad418c60a1082)] [])
theorem t2396_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,5,2,0,3,0] [] [] t2396 = true := by
  decide +kernel
def t2395 : CertTree := (.dual 20 [(2,p 0xb96b5172d282241cc44d1883122082),(1,p 0xb96b51729282241cc34910830e1882),(1,p 0xb96b51525282241cc34910830e1882)] [])
theorem t2395_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,0,2,0,3,0] [] [] t2395 = true := by
  decide +kernel
def t2394 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d2826890628d1483122082),(104,p 0xb96b5172d2826890628b1483122082),(208,p 0xb96b5172d282288e628b1483122082),(105,p 0x172d6a22318c10840e1882),(208,p 0x2e5ad418c60e1882)] [])
theorem t2394_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,0,2,0,3,0] [] [] t2394 = true := by
  decide +kernel
def t2393 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d28268a2314814a3122082),(104,p 0xb96b5172d28268a2294814a3122082),(208,p 0xb96b5172d282289e294814a3122082),(105,p 0x2e5ad444d14a50e1882),(208,p 0xb96b50d14a50e1882)] [])
theorem t2393_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,0,2,0,3,0] [] [] t2393 = true := by
  decide +kernel
def t2392 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d28268a268a41842082102),(104,p 0xb96b5172d28268a258a41842082102),(208,p 0xb96b5172d282289e58a41842082102),(105,p 0x172d6a226962108),(208,p 0x172d6a1a294a)] [])
theorem t2392_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,0,2,0,3,0] [] [] t2392 = true := by
  decide +kernel
def t2391 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f1883162882),(1,p 0x172d6a2e5a504d13cd1483122082),(2,p 0x172d6a2e5a504513cd1083122082),(3,p 0x172d6a1694913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t2391_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,2,0,3,0] [5] [] t2391 = true := by
  decide +kernel
def t2390 : CertTree := (.branch false t6381 [(2,t6382),(3,t6383),(4,t6384),(5,t6385),(6,t6386),(8,t6387),(10,t6388)])
theorem t2390_ok : checkTreeNode 12 85 6 [1,4,0,0,0,0,0,2,0,3,0] [] [] t2390 = true := by
  dsimp only [t2390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6381_ok,t6382_ok,t6383_ok,t6384_ok,t6385_ok,t6386_ok,t6387_ok,t6388_ok]
  decide +kernel
def t722 : CertTree := (.dual 9998 [(588,p 0x172d6a2e5a505d34482906962882),(588,p 0x172d6a2e5a504d13462905922082),(589,p 0x2e5ad418c60a1082),(294,p 0x2d6b0a1082)] [])
theorem t722_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,0,2,0,3,0] [] [] t722 = true := by
  decide +kernel
def t721 : CertTree := (.branch false t2391 [(1,t2392),(3,t2393),(4,t2394),(5,t2395),(6,t2396),(8,t2397),(10,t2398)])
theorem t721_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,0,2,0,3,0] [] [] t721 = true := by
  dsimp only [t721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2391_ok,t2392_ok,t2393_ok,t2394_ok,t2395_ok,t2396_ok,t2397_ok,t2398_ok]
  decide +kernel
def t720 : CertTree := (.advance 0 2 t2390)
theorem t720_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,2,0,3,0] [] [] t720 = true := by
  dsimp only [t720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2390_ok]
  decide +kernel
end Pure12L85
