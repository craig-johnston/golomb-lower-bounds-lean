import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208986 : CertTree := (.conflictDup 3 6 8 11)
theorem t208986_ok : checkTreeNode 12 85 16 [1,3,0,11,9,5,7,6,15,8,2] [] [] t208986 = true := by
  decide +kernel
def t208985 : CertTree := (.conflictDup 1 3 5 8)
theorem t208985_ok : checkTreeNode 12 85 16 [1,3,15,11,9,5,7,6,0,8,2] [] [] t208985 = true := by
  decide +kernel
def t208984 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208984_ok : checkTreeNode 12 85 16 [1,3,0,11,9,5,7,6,0,8,2] [15] [] t208984 = true := by
  decide +kernel
def t208983 : CertTree := (.conflictDup 4 8 8 11)
theorem t208983_ok : checkTreeNode 12 85 16 [1,3,0,10,7,5,8,6,15,9,2] [] [] t208983 = true := by
  decide +kernel
def t208982 : CertTree := (.conflictDup 0 3 5 8)
theorem t208982_ok : checkTreeNode 12 85 16 [1,3,15,10,7,5,8,6,0,9,2] [] [] t208982 = true := by
  decide +kernel
def t208981 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208981_ok : checkTreeNode 12 85 16 [1,3,0,10,7,5,8,6,0,9,2] [15] [] t208981 = true := by
  decide +kernel
def t204278 : CertTree := (.branch false t208984 [(2,t208985),(8,t208986)])
theorem t204278_ok : checkTreeNode 12 85 15 [1,3,0,11,9,5,7,6,0,8,2] [] [] t204278 = true := by
  dsimp only [t204278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208984_ok,t208985_ok,t208986_ok]
  decide +kernel
def t204277 : CertTree := (.conflictDup 3 5 7 9)
theorem t204277_ok : checkTreeNode 12 85 15 [1,3,0,9,11,5,7,6,14,8,2] [] [] t204277 = true := by
  decide +kernel
def t204276 : CertTree := (.conflictDup 0 3 5 8)
theorem t204276_ok : checkTreeNode 12 85 15 [1,3,14,9,11,5,7,6,0,8,2] [] [] t204276 = true := by
  decide +kernel
def t204275 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204275_ok : checkTreeNode 12 85 15 [1,3,0,9,11,5,7,6,0,8,2] [14] [] t204275 = true := by
  decide +kernel
def t204274 : CertTree := (.branch false t208981 [(2,t208982),(8,t208983)])
theorem t204274_ok : checkTreeNode 12 85 15 [1,3,0,10,7,5,8,6,0,9,2] [] [] t204274 = true := by
  dsimp only [t204274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208981_ok,t208982_ok,t208983_ok]
  decide +kernel
def t192877 : CertTree := (.conflictDup 0 4 8 11)
theorem t192877_ok : checkTreeNode 12 85 14 [1,3,8,10,0,5,0,6,13,7,2] [] [] t192877 = true := by
  decide +kernel
def t192876 : CertTree := (.conflictDup 2 4 5 7)
theorem t192876_ok : checkTreeNode 12 85 14 [1,3,8,10,0,5,13,6,0,7,2] [] [] t192876 = true := by
  decide +kernel
def t192875 : CertTree := (.conflictDup 2 4 4 6)
theorem t192875_ok : checkTreeNode 12 85 14 [1,3,8,10,13,5,0,6,0,7,2] [] [] t192875 = true := by
  decide +kernel
def t192874 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t192874_ok : checkTreeNode 12 85 14 [1,3,8,10,0,5,0,6,0,7,2] [13] [] t192874 = true := by
  decide +kernel
def t192873 : CertTree := (.advance 4 6 t204278)
theorem t192873_ok : checkTreeNode 12 85 14 [1,3,0,11,9,5,7,6,0,8,2] [] [] t192873 = true := by
  dsimp only [t192873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204278_ok]
  decide +kernel
def t192872 : CertTree := (.branch false t204275 [(2,t204276),(8,t204277)])
theorem t192872_ok : checkTreeNode 12 85 14 [1,3,0,9,11,5,7,6,0,8,2] [] [] t192872 = true := by
  dsimp only [t192872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204275_ok,t204276_ok,t204277_ok]
  decide +kernel
def t192871 : CertTree := (.conflictDup 3 6 8 11)
theorem t192871_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,9,6,13,8,2] [] [] t192871 = true := by
  decide +kernel
def t192870 : CertTree := (.conflictDup 1 4 4 8)
theorem t192870_ok : checkTreeNode 12 85 14 [1,3,13,11,7,5,9,6,0,8,2] [] [] t192870 = true := by
  decide +kernel
def t192869 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192869_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,9,6,0,8,2] [13] [] t192869 = true := by
  decide +kernel
def t192868 : CertTree := (.advance 6 8 t204274)
theorem t192868_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,8,6,0,9,2] [] [] t192868 = true := by
  dsimp only [t192868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204274_ok]
  decide +kernel
def t192867 : CertTree := (.conflictDup 6 8 8 10)
theorem t192867_ok : checkTreeNode 12 85 14 [1,3,0,8,7,5,13,6,10,9,2] [] [] t192867 = true := by
  decide +kernel
def t192866 : CertTree := (.conflictDup 2 4 8 11)
theorem t192866_ok : checkTreeNode 12 85 14 [1,3,13,8,7,5,0,6,10,9,2] [] [] t192866 = true := by
  decide +kernel
def t192865 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192865_ok : checkTreeNode 12 85 14 [1,3,0,8,7,5,0,6,10,9,2] [13] [] t192865 = true := by
  decide +kernel
def t169542 : CertTree := (.conflictDup 3 5 8 11)
theorem t169542_ok : checkTreeNode 12 85 13 [1,3,0,11,10,5,8,6,12,7,2] [] [] t169542 = true := by
  decide +kernel
def t169541 : CertTree := (.conflictDup 2 4 4 7)
theorem t169541_ok : checkTreeNode 12 85 13 [1,3,12,11,10,5,8,6,0,7,2] [] [] t169541 = true := by
  decide +kernel
def t169540 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169540_ok : checkTreeNode 12 85 13 [1,3,0,11,10,5,8,6,0,7,2] [12] [] t169540 = true := by
  decide +kernel
def t169539 : CertTree := (.conflictDup 4 6 7 9)
theorem t169539_ok : checkTreeNode 12 85 13 [1,3,0,10,12,5,8,6,11,7,2] [] [] t169539 = true := by
  decide +kernel
def t169538 : CertTree := (.conflictDup 0 4 7 11)
theorem t169538_ok : checkTreeNode 12 85 13 [1,3,12,10,0,5,8,6,11,7,2] [] [] t169538 = true := by
  decide +kernel
def t169537 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169537_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,8,6,11,7,2] [12] [] t169537 = true := by
  decide +kernel
def t169536 : CertTree := (.conflictDup 3 5 8 11)
theorem t169536_ok : checkTreeNode 12 85 13 [1,3,0,10,11,5,8,6,12,7,2] [] [] t169536 = true := by
  decide +kernel
def t169535 : CertTree := (.conflictDup 0 3 4 6)
theorem t169535_ok : checkTreeNode 12 85 13 [1,3,12,10,11,5,8,6,0,7,2] [] [] t169535 = true := by
  decide +kernel
def t169534 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169534_ok : checkTreeNode 12 85 13 [1,3,0,10,11,5,8,6,0,7,2] [12] [] t169534 = true := by
  decide +kernel
def t169533 : CertTree := (.conflictDup 5 7 8 10)
theorem t169533_ok : checkTreeNode 12 85 13 [1,3,11,0,8,5,12,6,10,7,2] [] [] t169533 = true := by
  decide +kernel
def t169532 : CertTree := (.conflictDup 3 6 7 11)
theorem t169532_ok : checkTreeNode 12 85 13 [1,3,11,12,8,5,0,6,10,7,2] [] [] t169532 = true := by
  decide +kernel
def t169531 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t169531_ok : checkTreeNode 12 85 13 [1,3,11,0,8,5,0,6,10,7,2] [12] [] t169531 = true := by
  decide +kernel
def t169530 : CertTree := (.conflictDup 3 5 8 11)
theorem t169530_ok : checkTreeNode 12 85 13 [1,3,0,12,8,5,10,6,11,7,2] [] [] t169530 = true := by
  decide +kernel
def t169529 : CertTree := (.conflictDup 0 3 6 8)
theorem t169529_ok : checkTreeNode 12 85 13 [1,3,12,0,8,5,10,6,11,7,2] [] [] t169529 = true := by
  decide +kernel
def t169528 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169528_ok : checkTreeNode 12 85 13 [1,3,0,0,8,5,10,6,11,7,2] [12] [] t169528 = true := by
  decide +kernel
def t169527 : CertTree := (.conflictDup 5 8 8 11)
theorem t169527_ok : checkTreeNode 12 85 13 [1,3,0,11,8,5,10,6,12,7,2] [] [] t169527 = true := by
  decide +kernel
def t169526 : CertTree := (.conflictDup 0 3 6 8)
theorem t169526_ok : checkTreeNode 12 85 13 [1,3,12,11,8,5,10,6,0,7,2] [] [] t169526 = true := by
  decide +kernel
def t169525 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169525_ok : checkTreeNode 12 85 13 [1,3,0,11,8,5,10,6,0,7,2] [12] [] t169525 = true := by
  decide +kernel
def t169524 : CertTree := (.conflictDup 3 5 7 9)
theorem t169524_ok : checkTreeNode 12 85 13 [1,3,0,10,8,5,11,6,12,7,2] [] [] t169524 = true := by
  decide +kernel
def t169523 : CertTree := (.conflictDup 2 4 5 8)
theorem t169523_ok : checkTreeNode 12 85 13 [1,3,12,10,8,5,11,6,0,7,2] [] [] t169523 = true := by
  decide +kernel
def t169522 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169522_ok : checkTreeNode 12 85 13 [1,3,0,10,8,5,11,6,0,7,2] [12] [] t169522 = true := by
  decide +kernel
def t169521 : CertTree := (.conflictDup 2 4 8 11)
theorem t169521_ok : checkTreeNode 12 85 13 [1,3,11,10,8,5,0,6,12,7,2] [] [] t169521 = true := by
  decide +kernel
def t169520 : CertTree := (.conflictDup 3 5 6 8)
theorem t169520_ok : checkTreeNode 12 85 13 [1,3,11,10,8,5,12,6,0,7,2] [] [] t169520 = true := by
  decide +kernel
def t169519 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t169519_ok : checkTreeNode 12 85 13 [1,3,11,10,8,5,0,6,0,7,2] [12] [] t169519 = true := by
  decide +kernel
def t169518 : CertTree := (.conflictDup 3 5 8 11)
theorem t169518_ok : checkTreeNode 12 85 13 [1,3,0,8,12,5,10,6,11,7,2] [] [] t169518 = true := by
  decide +kernel
def t169517 : CertTree := (.conflictDup 2 4 8 11)
theorem t169517_ok : checkTreeNode 12 85 13 [1,3,12,8,0,5,10,6,11,7,2] [] [] t169517 = true := by
  decide +kernel
def t169516 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169516_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,10,6,11,7,2] [12] [] t169516 = true := by
  decide +kernel
def t169515 : CertTree := (.conflictDup 3 5 7 9)
theorem t169515_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,11,6,12,7,2] [] [] t169515 = true := by
  decide +kernel
def t169514 : CertTree := (.conflictDup 0 3 5 7)
theorem t169514_ok : checkTreeNode 12 85 13 [1,3,12,8,10,5,11,6,0,7,2] [] [] t169514 = true := by
  decide +kernel
def t169513 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169513_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,11,6,0,7,2] [12] [] t169513 = true := by
  decide +kernel
def t169512 : CertTree := (.conflictDup 1 4 8 11)
theorem t169512_ok : checkTreeNode 12 85 13 [1,3,10,8,11,5,0,6,12,7,2] [] [] t169512 = true := by
  decide +kernel
def t169511 : CertTree := (.conflictDup 2 4 6 8)
theorem t169511_ok : checkTreeNode 12 85 13 [1,3,10,8,11,5,12,6,0,7,2] [] [] t169511 = true := by
  decide +kernel
def t169510 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t169510_ok : checkTreeNode 12 85 13 [1,3,10,8,11,5,0,6,0,7,2] [12] [] t169510 = true := by
  decide +kernel
def t169509 : CertTree := (.branch false t192874 [(4,t192875),(6,t192876),(8,t192877)])
theorem t169509_ok : checkTreeNode 12 85 13 [1,3,8,10,0,5,0,6,0,7,2] [] [] t169509 = true := by
  dsimp only [t169509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192874_ok,t192875_ok,t192876_ok,t192877_ok]
  decide +kernel
def t169508 : CertTree := (.conflictDup 5 7 8 11)
theorem t169508_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,12,6,7,8,2] [] [] t169508 = true := by
  decide +kernel
def t169507 : CertTree := (.conflictDup 1 3 8 10)
theorem t169507_ok : checkTreeNode 12 85 13 [1,3,12,11,9,5,0,6,7,8,2] [] [] t169507 = true := by
  decide +kernel
def t169506 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169506_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,0,6,7,8,2] [12] [] t169506 = true := by
  decide +kernel
def t169505 : CertTree := (.conflictDup 5 7 8 11)
theorem t169505_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,12,6,7,8,2] [] [] t169505 = true := by
  decide +kernel
def t169504 : CertTree := (.conflictDup 1 3 8 10)
theorem t169504_ok : checkTreeNode 12 85 13 [1,3,12,9,11,5,0,6,7,8,2] [] [] t169504 = true := by
  decide +kernel
def t169503 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169503_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,0,6,7,8,2] [12] [] t169503 = true := by
  decide +kernel
def t169502 : CertTree := (.advance 6 8 t192873)
theorem t169502_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,7,6,0,8,2] [] [] t169502 = true := by
  dsimp only [t169502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192873_ok]
  decide +kernel
def t169501 : CertTree := (.advance 6 8 t192872)
theorem t169501_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,7,6,0,8,2] [] [] t169501 = true := by
  dsimp only [t169501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192872_ok]
  decide +kernel
def t169500 : CertTree := (.branch false t192869 [(2,t192870),(8,t192871)])
theorem t169500_ok : checkTreeNode 12 85 13 [1,3,0,11,7,5,9,6,0,8,2] [] [] t169500 = true := by
  dsimp only [t169500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192869_ok,t192870_ok,t192871_ok]
  decide +kernel
def t169499 : CertTree := (.advance 5 7 t192868)
theorem t169499_ok : checkTreeNode 12 85 13 [1,3,0,10,7,5,8,6,0,9,2] [] [] t169499 = true := by
  dsimp only [t169499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192868_ok]
  decide +kernel
def t169498 : CertTree := (.branch false t192865 [(2,t192866),(6,t192867)])
theorem t169498_ok : checkTreeNode 12 85 13 [1,3,0,8,7,5,0,6,10,9,2] [] [] t169498 = true := by
  dsimp only [t169498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192865_ok,t192866_ok,t192867_ok]
  decide +kernel
def t134209 : CertTree := (.conflictDup 6 8 8 11)
theorem t134209_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,11,6,8,7,2] [] [] t134209 = true := by
  decide +kernel
def t134208 : CertTree := (.conflictDup 3 5 7 10)
theorem t134208_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,0,6,8,7,2] [] [] t134208 = true := by
  decide +kernel
def t134207 : CertTree := (.conflictDup 0 3 8 10)
theorem t134207_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,0,6,8,7,2] [] [] t134207 = true := by
  decide +kernel
def t134206 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134206_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,0,6,8,7,2] [11] [] t134206 = true := by
  decide +kernel
def t134205 : CertTree := (.dual 4 [(1,p 0xd24318818c2)] [])
theorem t134205_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,8,6,11,7,2] [] [] t134205 = true := by
  decide +kernel
def t134204 : CertTree := (.branch false t169540 [(2,t169541),(8,t169542)])
theorem t134204_ok : checkTreeNode 12 85 12 [1,3,0,11,10,5,8,6,0,7,2] [] [] t134204 = true := by
  dsimp only [t134204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169540_ok,t169541_ok,t169542_ok]
  decide +kernel
def t134203 : CertTree := (.conflictDup 1 3 6 8)
theorem t134203_ok : checkTreeNode 12 85 12 [1,3,11,0,10,5,8,6,0,7,2] [] [] t134203 = true := by
  decide +kernel
def t134202 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134202_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,8,6,0,7,2] [11] [] t134202 = true := by
  decide +kernel
def t134201 : CertTree := (.branch false t169537 [(2,t169538),(4,t169539)])
theorem t134201_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,8,6,11,7,2] [] [] t134201 = true := by
  dsimp only [t134201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169537_ok,t169538_ok,t169539_ok]
  decide +kernel
def t134200 : CertTree := (.branch false t169534 [(2,t169535),(8,t169536)])
theorem t134200_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,8,6,0,7,2] [] [] t134200 = true := by
  dsimp only [t134200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169534_ok,t169535_ok,t169536_ok]
  decide +kernel
def t134199 : CertTree := (.conflictDup 1 3 6 8)
theorem t134199_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,8,6,0,7,2] [] [] t134199 = true := by
  decide +kernel
def t134198 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134198_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,8,6,0,7,2] [11] [] t134198 = true := by
  decide +kernel
def t134197 : CertTree := (.conflictDup 6 8 8 10)
theorem t134197_ok : checkTreeNode 12 85 12 [1,3,0,0,8,5,11,6,10,7,2] [] [] t134197 = true := by
  decide +kernel
def t134196 : CertTree := (.conflictDup 3 5 8 11)
theorem t134196_ok : checkTreeNode 12 85 12 [1,3,0,11,8,5,0,6,10,7,2] [] [] t134196 = true := by
  decide +kernel
def t134195 : CertTree := (.branch false t169531 [(3,t169532),(6,t169533)])
theorem t134195_ok : checkTreeNode 12 85 12 [1,3,11,0,8,5,0,6,10,7,2] [] [] t134195 = true := by
  dsimp only [t134195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169531_ok,t169532_ok,t169533_ok]
  decide +kernel
def t134194 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134194_ok : checkTreeNode 12 85 12 [1,3,0,0,8,5,0,6,10,7,2] [11] [] t134194 = true := by
  decide +kernel
def t134193 : CertTree := (.branch false t169528 [(2,t169529),(3,t169530)])
theorem t134193_ok : checkTreeNode 12 85 12 [1,3,0,0,8,5,10,6,11,7,2] [] [] t134193 = true := by
  dsimp only [t134193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169528_ok,t169529_ok,t169530_ok]
  decide +kernel
def t134192 : CertTree := (.branch false t169525 [(2,t169526),(8,t169527)])
theorem t134192_ok : checkTreeNode 12 85 12 [1,3,0,11,8,5,10,6,0,7,2] [] [] t134192 = true := by
  dsimp only [t134192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169525_ok,t169526_ok,t169527_ok]
  decide +kernel
def t134191 : CertTree := (.conflictDup 0 3 5 7)
theorem t134191_ok : checkTreeNode 12 85 12 [1,3,11,0,8,5,10,6,0,7,2] [] [] t134191 = true := by
  decide +kernel
def t134190 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134190_ok : checkTreeNode 12 85 12 [1,3,0,0,8,5,10,6,0,7,2] [11] [] t134190 = true := by
  decide +kernel
def t134189 : CertTree := (.conflictDup 3 5 8 10)
theorem t134189_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,0,6,11,7,2] [] [] t134189 = true := by
  decide +kernel
def t134188 : CertTree := (.branch false t169522 [(2,t169523),(8,t169524)])
theorem t134188_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,11,6,0,7,2] [] [] t134188 = true := by
  dsimp only [t134188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169522_ok,t169523_ok,t169524_ok]
  decide +kernel
def t134187 : CertTree := (.branch false t169519 [(6,t169520),(8,t169521)])
theorem t134187_ok : checkTreeNode 12 85 12 [1,3,11,10,8,5,0,6,0,7,2] [] [] t134187 = true := by
  dsimp only [t134187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169519_ok,t169520_ok,t169521_ok]
  decide +kernel
def t134186 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134186_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,0,6,0,7,2] [11] [] t134186 = true := by
  decide +kernel
def t134185 : CertTree := (.conflictDup 6 8 8 10)
theorem t134185_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,11,6,10,7,2] [] [] t134185 = true := by
  decide +kernel
def t134184 : CertTree := (.conflictDup 3 5 8 11)
theorem t134184_ok : checkTreeNode 12 85 12 [1,3,0,8,11,5,0,6,10,7,2] [] [] t134184 = true := by
  decide +kernel
def t134183 : CertTree := (.conflictDup 2 4 8 11)
theorem t134183_ok : checkTreeNode 12 85 12 [1,3,11,8,0,5,0,6,10,7,2] [] [] t134183 = true := by
  decide +kernel
def t134182 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134182_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,0,6,10,7,2] [11] [] t134182 = true := by
  decide +kernel
def t134181 : CertTree := (.branch false t169516 [(2,t169517),(4,t169518)])
theorem t134181_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,10,6,11,7,2] [] [] t134181 = true := by
  dsimp only [t134181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169516_ok,t169517_ok,t169518_ok]
  decide +kernel
def t134180 : CertTree := (.conflictDup 4 6 6 8)
theorem t134180_ok : checkTreeNode 12 85 12 [1,3,0,8,11,5,10,6,0,7,2] [] [] t134180 = true := by
  decide +kernel
def t134179 : CertTree := (.conflictDup 0 3 5 7)
theorem t134179_ok : checkTreeNode 12 85 12 [1,3,11,8,0,5,10,6,0,7,2] [] [] t134179 = true := by
  decide +kernel
def t134178 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134178_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,10,6,0,7,2] [11] [] t134178 = true := by
  decide +kernel
def t134177 : CertTree := (.conflictDup 3 5 8 10)
theorem t134177_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,0,6,11,7,2] [] [] t134177 = true := by
  decide +kernel
def t134176 : CertTree := (.branch false t169513 [(2,t169514),(8,t169515)])
theorem t134176_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,11,6,0,7,2] [] [] t134176 = true := by
  dsimp only [t134176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169513_ok,t169514_ok,t169515_ok]
  decide +kernel
def t134175 : CertTree := (.conflictDup 0 3 4 6)
theorem t134175_ok : checkTreeNode 12 85 12 [1,3,11,8,10,5,0,6,0,7,2] [] [] t134175 = true := by
  decide +kernel
def t134174 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134174_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,0,6,0,7,2] [11] [] t134174 = true := by
  decide +kernel
def t134173 : CertTree := (.conflictDup 2 4 8 10)
theorem t134173_ok : checkTreeNode 12 85 12 [1,3,10,8,0,5,0,6,11,7,2] [] [] t134173 = true := by
  decide +kernel
def t134172 : CertTree := (.conflictDup 0 4 5 8)
theorem t134172_ok : checkTreeNode 12 85 12 [1,3,10,8,0,5,11,6,0,7,2] [] [] t134172 = true := by
  decide +kernel
def t134171 : CertTree := (.branch false t169510 [(6,t169511),(8,t169512)])
theorem t134171_ok : checkTreeNode 12 85 12 [1,3,10,8,11,5,0,6,0,7,2] [] [] t134171 = true := by
  dsimp only [t134171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169510_ok,t169511_ok,t169512_ok]
  decide +kernel
def t134170 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t134170_ok : checkTreeNode 12 85 12 [1,3,10,8,0,5,0,6,0,7,2] [11] [] t134170 = true := by
  decide +kernel
def t134169 : CertTree := (.advance 0 3 t169509)
theorem t134169_ok : checkTreeNode 12 85 12 [1,3,8,10,0,5,0,6,0,7,2] [] [] t134169 = true := by
  dsimp only [t134169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169509_ok]
  decide +kernel
def t134168 : CertTree := (.conflictDup 6 8 8 11)
theorem t134168_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,11,6,7,8,2] [] [] t134168 = true := by
  decide +kernel
def t134167 : CertTree := (.branch false t169506 [(2,t169507),(6,t169508)])
theorem t134167_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,0,6,7,8,2] [] [] t134167 = true := by
  dsimp only [t134167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169506_ok,t169507_ok,t169508_ok]
  decide +kernel
def t134166 : CertTree := (.conflictDup 0 3 8 10)
theorem t134166_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,0,6,7,8,2] [] [] t134166 = true := by
  decide +kernel
def t134165 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134165_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,0,6,7,8,2] [11] [] t134165 = true := by
  decide +kernel
def t134164 : CertTree := (.conflictDup 6 8 8 11)
theorem t134164_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,11,6,7,8,2] [] [] t134164 = true := by
  decide +kernel
def t134163 : CertTree := (.branch false t169503 [(2,t169504),(6,t169505)])
theorem t134163_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,0,6,7,8,2] [] [] t134163 = true := by
  dsimp only [t134163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169503_ok,t169504_ok,t169505_ok]
  decide +kernel
def t134162 : CertTree := (.conflictDup 0 3 8 10)
theorem t134162_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,0,6,7,8,2] [] [] t134162 = true := by
  decide +kernel
def t134161 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134161_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,0,6,7,8,2] [11] [] t134161 = true := by
  decide +kernel
def t134160 : CertTree := (.conflictDup 4 7 8 11)
theorem t134160_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,6,11,8,2] [] [] t134160 = true := by
  decide +kernel
def t134159 : CertTree := (.advance 5 7 t169502)
theorem t134159_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,7,6,0,8,2] [] [] t134159 = true := by
  dsimp only [t134159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169502_ok]
  decide +kernel
def t134158 : CertTree := (.conflictDup 1 3 4 6)
theorem t134158_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,7,6,0,8,2] [] [] t134158 = true := by
  decide +kernel
def t134157 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134157_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,6,0,8,2] [11] [] t134157 = true := by
  decide +kernel
def t134156 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t134156_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,6,11,8,2] [] [] t134156 = true := by
  decide +kernel
def t134155 : CertTree := (.advance 5 7 t169501)
theorem t134155_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,7,6,0,8,2] [] [] t134155 = true := by
  dsimp only [t134155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169501_ok]
  decide +kernel
def t134154 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t134154_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,7,6,0,8,2] [] [] t134154 = true := by
  decide +kernel
def t134153 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134153_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,6,0,8,2] [11] [] t134153 = true := by
  decide +kernel
def t134152 : CertTree := (.conflictDup 6 8 8 10)
theorem t134152_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,11,6,9,8,2] [] [] t134152 = true := by
  decide +kernel
def t134151 : CertTree := (.conflictDup 3 6 7 10)
theorem t134151_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,0,6,9,8,2] [] [] t134151 = true := by
  decide +kernel
def t134150 : CertTree := (.conflictDup 0 3 7 9)
theorem t134150_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,0,6,9,8,2] [] [] t134150 = true := by
  decide +kernel
def t134149 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134149_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,0,6,9,8,2] [11] [] t134149 = true := by
  decide +kernel
def t134148 : CertTree := (.conflictDup 4 7 8 11)
theorem t134148_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,6,11,8,2] [] [] t134148 = true := by
  decide +kernel
def t134147 : CertTree := (.advance 4 6 t169500)
theorem t134147_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,9,6,0,8,2] [] [] t134147 = true := by
  dsimp only [t134147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169500_ok]
  decide +kernel
def t134146 : CertTree := (.conflictDup 0 3 6 8)
theorem t134146_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,9,6,0,8,2] [] [] t134146 = true := by
  decide +kernel
def t134145 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134145_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,6,0,8,2] [11] [] t134145 = true := by
  decide +kernel
def t134144 : CertTree := (.conflictDup 3 6 8 11)
theorem t134144_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,0,6,11,8,2] [] [] t134144 = true := by
  decide +kernel
def t134143 : CertTree := (.conflictDup 3 5 5 7)
theorem t134143_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,11,6,0,8,2] [] [] t134143 = true := by
  decide +kernel
def t134142 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t134142_ok : checkTreeNode 12 85 12 [1,3,11,9,7,5,0,6,0,8,2] [] [] t134142 = true := by
  decide +kernel
def t134141 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134141_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,0,6,0,8,2] [11] [] t134141 = true := by
  decide +kernel
def t134140 : CertTree := (.advance 4 6 t169499)
theorem t134140_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,8,6,0,9,2] [] [] t134140 = true := by
  dsimp only [t134140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169499_ok]
  decide +kernel
def t134139 : CertTree := (.advance 4 6 t169498)
theorem t134139_ok : checkTreeNode 12 85 12 [1,3,0,8,7,5,0,6,10,9,2] [] [] t134139 = true := by
  dsimp only [t134139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169498_ok]
  decide +kernel
def t95962 : CertTree := (.conflictDup 5 7 8 10)
theorem t95962_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,10,6,8,7,2] [] [] t95962 = true := by
  decide +kernel
def t95961 : CertTree := (.conflictDup 4 6 8 10)
theorem t95961_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,0,6,8,7,2] [] [] t95961 = true := by
  decide +kernel
def t95960 : CertTree := (.branch false t134206 [(2,t134207),(4,t134208),(6,t134209)])
theorem t95960_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,0,6,8,7,2] [] [] t95960 = true := by
  dsimp only [t95960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134206_ok,t134207_ok,t134208_ok,t134209_ok]
  decide +kernel
def t95959 : CertTree := (.conflictDup 0 3 7 9)
theorem t95959_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,0,6,8,7,2] [] [] t95959 = true := by
  decide +kernel
def t95958 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t95958_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,0,6,8,7,2] [10] [] t95958 = true := by
  decide +kernel
def t95957 : CertTree := (.conflictDup 5 8 8 11)
theorem t95957_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,8,6,10,7,2] [] [] t95957 = true := by
  decide +kernel
def t95956 : CertTree := (.branch false t134202 [(2,t134203),(3,t134204),(8,t134205)])
theorem t95956_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,8,6,0,7,2] [] [] t95956 = true := by
  dsimp only [t95956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134202_ok,t134203_ok,t134204_ok,t134205_ok]
  decide +kernel
def t95955 : CertTree := (.branch false t134198 [(2,t134199),(4,t134200),(8,t134201)])
theorem t95955_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,8,6,0,7,2] [] [] t95955 = true := by
  dsimp only [t95955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134198_ok,t134199_ok,t134200_ok,t134201_ok]
  decide +kernel
def t95954 : CertTree := (.conflictDup 0 3 6 8)
theorem t95954_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,8,6,0,7,2] [] [] t95954 = true := by
  decide +kernel
def t95953 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t95953_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,8,6,0,7,2] [10] [] t95953 = true := by
  decide +kernel
def t95952 : CertTree := (.branch false t134194 [(2,t134195),(3,t134196),(6,t134197)])
theorem t95952_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,0,6,10,7,2] [] [] t95952 = true := by
  dsimp only [t95952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134194_ok,t134195_ok,t134196_ok,t134197_ok]
  decide +kernel
def t95951 : CertTree := (.branch false t134190 [(2,t134191),(3,t134192),(8,t134193)])
theorem t95951_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,10,6,0,7,2] [] [] t95951 = true := by
  dsimp only [t95951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134190_ok,t134191_ok,t134192_ok,t134193_ok]
  decide +kernel
def t95950 : CertTree := (.branch false t134186 [(2,t134187),(6,t134188),(8,t134189)])
theorem t95950_ok : checkTreeNode 12 85 11 [1,3,0,10,8,5,0,6,0,7,2] [] [] t95950 = true := by
  dsimp only [t95950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134186_ok,t134187_ok,t134188_ok,t134189_ok]
  decide +kernel
def t95949 : CertTree := (.conflictDup 1 3 4 6)
theorem t95949_ok : checkTreeNode 12 85 11 [1,3,10,0,8,5,0,6,0,7,2] [] [] t95949 = true := by
  decide +kernel
def t95948 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95948_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,0,6,0,7,2] [10] [] t95948 = true := by
  decide +kernel
def t95947 : CertTree := (.branch false t134182 [(2,t134183),(4,t134184),(6,t134185)])
theorem t95947_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,6,10,7,2] [] [] t95947 = true := by
  dsimp only [t95947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134182_ok,t134183_ok,t134184_ok,t134185_ok]
  decide +kernel
def t95946 : CertTree := (.branch false t134178 [(2,t134179),(4,t134180),(8,t134181)])
theorem t95946_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,10,6,0,7,2] [] [] t95946 = true := by
  dsimp only [t95946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134178_ok,t134179_ok,t134180_ok,t134181_ok]
  decide +kernel
def t95945 : CertTree := (.branch false t134174 [(2,t134175),(6,t134176),(8,t134177)])
theorem t95945_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,0,6,0,7,2] [] [] t95945 = true := by
  dsimp only [t95945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134174_ok,t134175_ok,t134176_ok,t134177_ok]
  decide +kernel
def t95944 : CertTree := (.branch false t134170 [(4,t134171),(6,t134172),(8,t134173)])
theorem t95944_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,0,6,0,7,2] [] [] t95944 = true := by
  dsimp only [t95944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134170_ok,t134171_ok,t134172_ok,t134173_ok]
  decide +kernel
def t95943 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95943_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,6,0,7,2] [10] [] t95943 = true := by
  decide +kernel
def t95942 : CertTree := (.dual 10000 [(1818,p 0x1120e61a58841842082102),(909,p 0x111ce61a2108),(2728,p 0x294a)] [])
theorem t95942_ok : checkTreeNode 12 85 11 [1,3,8,0,0,5,0,6,10,7,2] [] [] t95942 = true := by
  decide +kernel
def t95941 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t95941_ok : checkTreeNode 12 85 11 [1,3,8,0,0,5,10,6,0,7,2] [] [] t95941 = true := by
  decide +kernel
def t95940 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t95940_ok : checkTreeNode 12 85 11 [1,3,8,0,10,5,0,6,0,7,2] [] [] t95940 = true := by
  decide +kernel
def t95939 : CertTree := (.advance 1 3 t134169)
theorem t95939_ok : checkTreeNode 12 85 11 [1,3,8,10,0,5,0,6,0,7,2] [] [] t95939 = true := by
  dsimp only [t95939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134169_ok]
  decide +kernel
def t95938 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t95938_ok : checkTreeNode 12 85 11 [1,3,8,0,0,5,0,6,0,7,2] [10] [] t95938 = true := by
  decide +kernel
def t95937 : CertTree := (.branch false t134165 [(2,t134166),(3,t134167),(6,t134168)])
theorem t95937_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,0,6,7,8,2] [] [] t95937 = true := by
  dsimp only [t95937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134165_ok,t134166_ok,t134167_ok,t134168_ok]
  decide +kernel
def t95936 : CertTree := (.branch false t134161 [(2,t134162),(4,t134163),(6,t134164)])
theorem t95936_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,6,7,8,2] [] [] t95936 = true := by
  dsimp only [t95936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134161_ok,t134162_ok,t134163_ok,t134164_ok]
  decide +kernel
def t95935 : CertTree := (.conflictDup 6 8 8 10)
theorem t95935_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,10,6,7,9,2] [] [] t95935 = true := by
  decide +kernel
def t95934 : CertTree := (.conflictDup 3 5 8 11)
theorem t95934_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,0,6,7,9,2] [] [] t95934 = true := by
  decide +kernel
def t95933 : CertTree := (.conflictDup 2 4 8 11)
theorem t95933_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,0,6,7,9,2] [] [] t95933 = true := by
  decide +kernel
def t95932 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95932_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,6,7,9,2] [10] [] t95932 = true := by
  decide +kernel
def t95931 : CertTree := (.conflictDup 3 5 8 10)
theorem t95931_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,0,6,7,10,2] [] [] t95931 = true := by
  decide +kernel
def t95930 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95930_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,10,6,7,0,2] [] [] t95930 = true := by
  decide +kernel
def t95929 : CertTree := (.conflictDup 1 3 7 9)
theorem t95929_ok : checkTreeNode 12 85 11 [1,3,10,8,9,5,0,6,7,0,2] [] [] t95929 = true := by
  decide +kernel
def t95928 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95928_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,0,6,7,0,2] [10] [] t95928 = true := by
  decide +kernel
def t95927 : CertTree := (.conflictDup 0 3 9 11)
theorem t95927_ok : checkTreeNode 12 85 11 [1,3,8,0,9,5,0,6,7,10,2] [] [] t95927 = true := by
  decide +kernel
def t95926 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t95926_ok : checkTreeNode 12 85 11 [1,3,8,0,9,5,10,6,7,0,2] [] [] t95926 = true := by
  decide +kernel
def t95925 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t95925_ok : checkTreeNode 12 85 11 [1,3,8,10,9,5,0,6,7,0,2] [] [] t95925 = true := by
  decide +kernel
def t95924 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t95924_ok : checkTreeNode 12 85 11 [1,3,8,0,9,5,0,6,7,0,2] [10] [] t95924 = true := by
  decide +kernel
def t95923 : CertTree := (.branch false t134157 [(2,t134158),(3,t134159),(8,t134160)])
theorem t95923_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,7,6,0,8,2] [] [] t95923 = true := by
  dsimp only [t95923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134157_ok,t134158_ok,t134159_ok,t134160_ok]
  decide +kernel
def t95922 : CertTree := (.branch false t134153 [(2,t134154),(4,t134155),(8,t134156)])
theorem t95922_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,6,0,8,2] [] [] t95922 = true := by
  dsimp only [t95922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134153_ok,t134154_ok,t134155_ok,t134156_ok]
  decide +kernel
def t95921 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t95921_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,7,6,10,9,2] [] [] t95921 = true := by
  decide +kernel
def t95920 : CertTree := (.conflictDup 3 5 5 8)
theorem t95920_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,7,6,0,9,2] [] [] t95920 = true := by
  decide +kernel
def t95919 : CertTree := (.conflictDup 1 3 6 8)
theorem t95919_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,7,6,0,9,2] [] [] t95919 = true := by
  decide +kernel
def t95918 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t95918_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,7,6,0,9,2] [10] [] t95918 = true := by
  decide +kernel
def t95917 : CertTree := (.conflictDup 5 7 9 11)
theorem t95917_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,7,6,0,10,2] [] [] t95917 = true := by
  decide +kernel
def t95916 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t95916_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,7,6,10,0,2] [] [] t95916 = true := by
  decide +kernel
def t95915 : CertTree := (.conflictDup 1 3 6 8)
theorem t95915_ok : checkTreeNode 12 85 11 [1,3,10,8,9,5,7,6,0,0,2] [] [] t95915 = true := by
  decide +kernel
def t95914 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t95914_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,7,6,0,0,2] [10] [] t95914 = true := by
  decide +kernel
def t95913 : CertTree := (.branch false t134149 [(2,t134150),(3,t134151),(6,t134152)])
theorem t95913_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,6,9,8,2] [] [] t95913 = true := by
  dsimp only [t95913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134149_ok,t134150_ok,t134151_ok,t134152_ok]
  decide +kernel
def t95912 : CertTree := (.branch false t134145 [(2,t134146),(3,t134147),(8,t134148)])
theorem t95912_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,9,6,0,8,2] [] [] t95912 = true := by
  dsimp only [t95912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134145_ok,t134146_ok,t134147_ok,t134148_ok]
  decide +kernel
def t95911 : CertTree := (.branch false t134141 [(2,t134142),(6,t134143),(8,t134144)])
theorem t95911_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,6,0,8,2] [] [] t95911 = true := by
  dsimp only [t95911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134141_ok,t134142_ok,t134143_ok,t134144_ok]
  decide +kernel
def t95910 : CertTree := (.dual 16 [(1,p 0xf2c518828c2),(2,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t95910_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,10,6,8,9,2] [] [] t95910 = true := by
  decide +kernel
def t95909 : CertTree := (.conflictDup 3 5 8 10)
theorem t95909_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,0,6,8,9,2] [] [] t95909 = true := by
  decide +kernel
def t95908 : CertTree := (.conflictDup 0 3 7 9)
theorem t95908_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,0,6,8,9,2] [] [] t95908 = true := by
  decide +kernel
def t95907 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95907_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,6,8,9,2] [10] [] t95907 = true := by
  decide +kernel
def t95906 : CertTree := (.conflictDup 4 6 9 11)
theorem t95906_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,6,8,10,2] [] [] t95906 = true := by
  decide +kernel
def t95905 : CertTree := (.conflictDup 3 5 6 8)
theorem t95905_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,10,6,8,0,2] [] [] t95905 = true := by
  decide +kernel
def t95904 : CertTree := (.conflictDup 0 3 7 9)
theorem t95904_ok : checkTreeNode 12 85 11 [1,3,10,9,7,5,0,6,8,0,2] [] [] t95904 = true := by
  decide +kernel
def t95903 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95903_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,6,8,0,2] [10] [] t95903 = true := by
  decide +kernel
def t95902 : CertTree := (.conflictDup 5 8 8 10)
theorem t95902_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,8,6,10,9,2] [] [] t95902 = true := by
  decide +kernel
def t95901 : CertTree := (.advance 9 11 t134140)
theorem t95901_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,8,6,0,9,2] [] [] t95901 = true := by
  dsimp only [t95901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134140_ok]
  decide +kernel
def t95900 : CertTree := (.conflictDup 0 3 6 8)
theorem t95900_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,8,6,0,9,2] [] [] t95900 = true := by
  decide +kernel
def t95899 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t95899_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,8,6,0,9,2] [10] [] t95899 = true := by
  decide +kernel
def t95898 : CertTree := (.advance 9 11 t134139)
theorem t95898_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,0,6,10,9,2] [] [] t95898 = true := by
  dsimp only [t95898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134139_ok]
  decide +kernel
def t95897 : CertTree := (.conflictDup 3 5 5 7)
theorem t95897_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,10,6,0,9,2] [] [] t95897 = true := by
  decide +kernel
def t95896 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t95896_ok : checkTreeNode 12 85 11 [1,3,10,8,7,5,0,6,0,9,2] [] [] t95896 = true := by
  decide +kernel
def t95895 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t95895_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,0,6,0,9,2] [10] [] t95895 = true := by
  decide +kernel
def t58650 : CertTree := (.branch false t95958 [(2,t95959),(3,t95960),(4,t95961),(6,t95962)])
theorem t58650_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,6,8,7,2] [] [] t58650 = true := by
  dsimp only [t58650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95958_ok,t95959_ok,t95960_ok,t95961_ok,t95962_ok]
  decide +kernel
def t58649 : CertTree := (.branch false t95953 [(2,t95954),(3,t95955),(4,t95956),(8,t95957)])
theorem t58649_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,8,6,0,7,2] [] [] t58649 = true := by
  dsimp only [t58649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95953_ok,t95954_ok,t95955_ok,t95956_ok,t95957_ok]
  decide +kernel
def t58648 : CertTree := (.branch false t95948 [(2,t95949),(3,t95950),(6,t95951),(8,t95952)])
theorem t58648_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,0,6,0,7,2] [] [] t58648 = true := by
  dsimp only [t58648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95948_ok,t95949_ok,t95950_ok,t95951_ok,t95952_ok]
  decide +kernel
def t58647 : CertTree := (.branch false t95943 [(2,t95944),(4,t95945),(6,t95946),(8,t95947)])
theorem t58647_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,6,0,7,2] [] [] t58647 = true := by
  dsimp only [t58647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95943_ok,t95944_ok,t95945_ok,t95946_ok,t95947_ok]
  decide +kernel
def t58646 : CertTree := (.branch false t95938 [(3,t95939),(4,t95940),(6,t95941),(8,t95942)])
theorem t58646_ok : checkTreeNode 12 85 10 [1,3,8,0,0,5,0,6,0,7,2] [] [] t58646 = true := by
  dsimp only [t58646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95938_ok,t95939_ok,t95940_ok,t95941_ok,t95942_ok]
  decide +kernel
def t58645 : CertTree := (.conflictDup 6 8 8 10)
theorem t58645_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,9,6,7,8,2] [] [] t58645 = true := by
  decide +kernel
def t58644 : CertTree := (.advance 9 11 t95937)
theorem t58644_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,0,6,7,8,2] [] [] t58644 = true := by
  dsimp only [t58644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95937_ok]
  decide +kernel
def t58643 : CertTree := (.advance 9 11 t95936)
theorem t58643_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,0,6,7,8,2] [] [] t58643 = true := by
  dsimp only [t58643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95936_ok]
  decide +kernel
def t58642 : CertTree := (.conflictDup 0 3 7 9)
theorem t58642_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,0,6,7,8,2] [] [] t58642 = true := by
  decide +kernel
def t58641 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58641_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,6,7,8,2] [9] [] t58641 = true := by
  decide +kernel
def t58640 : CertTree := (.branch false t95932 [(2,t95933),(4,t95934),(6,t95935)])
theorem t58640_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,6,7,9,2] [] [] t58640 = true := by
  dsimp only [t58640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95932_ok,t95933_ok,t95934_ok,t95935_ok]
  decide +kernel
def t58639 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t58639_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,9,6,7,0,2] [] [] t58639 = true := by
  decide +kernel
def t58638 : CertTree := (.branch false t95928 [(2,t95929),(6,t95930),(9,t95931)])
theorem t58638_ok : checkTreeNode 12 85 10 [1,3,0,8,9,5,0,6,7,0,2] [] [] t58638 = true := by
  dsimp only [t58638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95928_ok,t95929_ok,t95930_ok,t95931_ok]
  decide +kernel
def t58637 : CertTree := (.conflictDup 0 3 7 9)
theorem t58637_ok : checkTreeNode 12 85 10 [1,3,9,8,0,5,0,6,7,0,2] [] [] t58637 = true := by
  decide +kernel
def t58636 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t58636_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,6,7,0,2] [9] [] t58636 = true := by
  decide +kernel
def t58635 : CertTree := (.conflictDup 1 3 9 11)
theorem t58635_ok : checkTreeNode 12 85 10 [1,3,8,0,0,5,0,6,7,9,2] [] [] t58635 = true := by
  decide +kernel
def t58634 : CertTree := (.dual 10002 [(1429,p 0x2e5a922d481e68841842082102),(1428,p 0x294a1a2108)] [])
theorem t58634_ok : checkTreeNode 12 85 10 [1,3,8,0,0,5,9,6,7,0,2] [] [] t58634 = true := by
  decide +kernel
def t58633 : CertTree := (.branch false t95924 [(3,t95925),(6,t95926),(9,t95927)])
theorem t58633_ok : checkTreeNode 12 85 10 [1,3,8,0,9,5,0,6,7,0,2] [] [] t58633 = true := by
  dsimp only [t58633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95924_ok,t95925_ok,t95926_ok,t95927_ok]
  decide +kernel
def t58632 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t58632_ok : checkTreeNode 12 85 10 [1,3,8,9,0,5,0,6,7,0,2] [] [] t58632 = true := by
  decide +kernel
def t58631 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t58631_ok : checkTreeNode 12 85 10 [1,3,8,0,0,5,0,6,7,0,2] [9] [] t58631 = true := by
  decide +kernel
def t58630 : CertTree := (.dual 10002 [(909,p 0x44d2c518820c2),(455,p 0x44d24418820c2)] [])
theorem t58630_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,6,9,8,2] [] [] t58630 = true := by
  decide +kernel
def t58629 : CertTree := (.advance 9 11 t95923)
theorem t58629_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,7,6,0,8,2] [] [] t58629 = true := by
  dsimp only [t58629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95923_ok]
  decide +kernel
def t58628 : CertTree := (.advance 9 11 t95922)
theorem t58628_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,7,6,0,8,2] [] [] t58628 = true := by
  dsimp only [t58628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95922_ok]
  decide +kernel
def t58627 : CertTree := (.conflictDup 0 3 6 8)
theorem t58627_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,7,6,0,8,2] [] [] t58627 = true := by
  decide +kernel
def t58626 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t58626_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,6,0,8,2] [9] [] t58626 = true := by
  decide +kernel
def t58625 : CertTree := (.branch false t95918 [(2,t95919),(4,t95920),(8,t95921)])
theorem t58625_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,7,6,0,9,2] [] [] t58625 = true := by
  dsimp only [t58625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95918_ok,t95919_ok,t95920_ok,t95921_ok]
  decide +kernel
def t58624 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t58624_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,7,6,9,0,2] [] [] t58624 = true := by
  decide +kernel
def t58623 : CertTree := (.branch false t95914 [(2,t95915),(8,t95916),(9,t95917)])
theorem t58623_ok : checkTreeNode 12 85 10 [1,3,0,8,9,5,7,6,0,0,2] [] [] t58623 = true := by
  dsimp only [t58623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95914_ok,t95915_ok,t95916_ok,t95917_ok]
  decide +kernel
def t58622 : CertTree := (.conflictDup 0 3 6 8)
theorem t58622_ok : checkTreeNode 12 85 10 [1,3,9,8,0,5,7,6,0,0,2] [] [] t58622 = true := by
  decide +kernel
def t58621 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58621_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,7,6,0,0,2] [9] [] t58621 = true := by
  decide +kernel
def t58620 : CertTree := (.advance 9 11 t95913)
theorem t58620_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,6,9,8,2] [] [] t58620 = true := by
  dsimp only [t58620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95913_ok]
  decide +kernel
def t58619 : CertTree := (.advance 9 11 t95912)
theorem t58619_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,9,6,0,8,2] [] [] t58619 = true := by
  dsimp only [t58619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95912_ok]
  decide +kernel
def t58618 : CertTree := (.advance 9 11 t95911)
theorem t58618_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,0,6,0,8,2] [] [] t58618 = true := by
  dsimp only [t58618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95911_ok]
  decide +kernel
def t58617 : CertTree := (.conflictDup 1 3 4 6)
theorem t58617_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,0,6,0,8,2] [] [] t58617 = true := by
  decide +kernel
def t58616 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58616_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,6,0,8,2] [9] [] t58616 = true := by
  decide +kernel
def t58615 : CertTree := (.branch false t95907 [(2,t95908),(3,t95909),(6,t95910)])
theorem t58615_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,6,8,9,2] [] [] t58615 = true := by
  dsimp only [t58615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95907_ok,t95908_ok,t95909_ok,t95910_ok]
  decide +kernel
def t58614 : CertTree := (.conflictDup 5 7 7 9)
theorem t58614_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,9,6,8,0,2] [] [] t58614 = true := by
  decide +kernel
def t58613 : CertTree := (.branch false t95903 [(2,t95904),(6,t95905),(9,t95906)])
theorem t58613_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,0,6,8,0,2] [] [] t58613 = true := by
  dsimp only [t58613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95903_ok,t95904_ok,t95905_ok,t95906_ok]
  decide +kernel
def t58612 : CertTree := (.conflictDup 1 3 4 6)
theorem t58612_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,0,6,8,0,2] [] [] t58612 = true := by
  decide +kernel
def t58611 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t58611_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,6,8,0,2] [9] [] t58611 = true := by
  decide +kernel
def t58610 : CertTree := (.branch false t95899 [(2,t95900),(3,t95901),(8,t95902)])
theorem t58610_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,8,6,0,9,2] [] [] t58610 = true := by
  dsimp only [t58610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95899_ok,t95900_ok,t95901_ok,t95902_ok]
  decide +kernel
def t58609 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58609_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,8,6,9,0,2] [] [] t58609 = true := by
  decide +kernel
def t58608 : CertTree := (.dual 13 [(1,p 0x5d72d2816938b4984a4a3c618830c2)] [])
theorem t58608_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,8,6,0,0,2] [] [] t58608 = true := by
  decide +kernel
def t58607 : CertTree := (.conflictDup 0 3 5 7)
theorem t58607_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,8,6,0,0,2] [] [] t58607 = true := by
  decide +kernel
def t58606 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58606_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,8,6,0,0,2] [9] [] t58606 = true := by
  decide +kernel
def t58605 : CertTree := (.branch false t95895 [(2,t95896),(6,t95897),(8,t95898)])
theorem t58605_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,0,6,0,9,2] [] [] t58605 = true := by
  dsimp only [t58605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95895_ok,t95896_ok,t95897_ok,t95898_ok]
  decide +kernel
def t58604 : CertTree := (.conflictDup 3 5 7 9)
theorem t58604_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,0,6,9,0,2] [] [] t58604 = true := by
  decide +kernel
def t58603 : CertTree := (.conflictDup 3 5 6 8)
theorem t58603_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,9,6,0,0,2] [] [] t58603 = true := by
  decide +kernel
def t58602 : CertTree := (.conflictDup 1 3 4 6)
theorem t58602_ok : checkTreeNode 12 85 10 [1,3,9,8,7,5,0,6,0,0,2] [] [] t58602 = true := by
  decide +kernel
def t58601 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58601_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,0,6,0,0,2] [9] [] t58601 = true := by
  decide +kernel
def t31130 : CertTree := (.advance 9 11 t58650)
theorem t31130_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,6,8,7,2] [] [] t31130 = true := by
  dsimp only [t31130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58650_ok]
  decide +kernel
def t31129 : CertTree := (.advance 9 11 t58649)
theorem t31129_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,8,6,0,7,2] [] [] t31129 = true := by
  dsimp only [t31129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58649_ok]
  decide +kernel
def t31128 : CertTree := (.advance 9 11 t58648)
theorem t31128_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,0,6,0,7,2] [] [] t31128 = true := by
  dsimp only [t31128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58648_ok]
  decide +kernel
def t31127 : CertTree := (.advance 9 11 t58647)
theorem t31127_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,0,6,0,7,2] [] [] t31127 = true := by
  dsimp only [t31127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58647_ok]
  decide +kernel
def t31126 : CertTree := (.advance 9 11 t58646)
theorem t31126_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,0,6,0,7,2] [] [] t31126 = true := by
  dsimp only [t31126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58646_ok]
  decide +kernel
def t31125 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t31125_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,6,0,7,2] [8] [] t31125 = true := by
  decide +kernel
def t31124 : CertTree := (.branch false t58641 [(2,t58642),(3,t58643),(4,t58644),(6,t58645)])
theorem t31124_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,6,7,8,2] [] [] t31124 = true := by
  dsimp only [t31124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58641_ok,t58642_ok,t58643_ok,t58644_ok,t58645_ok]
  decide +kernel
def t31123 : CertTree := (.conflictDup 5 7 7 9)
theorem t31123_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,8,6,7,0,2] [] [] t31123 = true := by
  decide +kernel
def t31122 : CertTree := (.conflictDup 4 6 7 9)
theorem t31122_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,0,6,7,0,2] [] [] t31122 = true := by
  decide +kernel
def t31121 : CertTree := (.branch false t58636 [(2,t58637),(4,t58638),(6,t58639),(9,t58640)])
theorem t31121_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,0,6,7,0,2] [] [] t31121 = true := by
  dsimp only [t31121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58636_ok,t58637_ok,t58638_ok,t58639_ok,t58640_ok]
  decide +kernel
def t31120 : CertTree := (.branch false t58631 [(3,t58632),(4,t58633),(6,t58634),(9,t58635)])
theorem t31120_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,0,6,7,0,2] [] [] t31120 = true := by
  dsimp only [t31120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58631_ok,t58632_ok,t58633_ok,t58634_ok,t58635_ok]
  decide +kernel
def t31119 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t31119_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,6,7,0,2] [8] [] t31119 = true := by
  decide +kernel
def t31118 : CertTree := (.branch false t58626 [(2,t58627),(3,t58628),(4,t58629),(8,t58630)])
theorem t31118_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,6,0,8,2] [] [] t31118 = true := by
  dsimp only [t31118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58626_ok,t58627_ok,t58628_ok,t58629_ok,t58630_ok]
  decide +kernel
def t31117 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31117_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,6,8,0,2] [] [] t31117 = true := by
  decide +kernel
def t31116 : CertTree := (.conflictDup 4 6 6 8)
theorem t31116_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,7,6,0,0,2] [] [] t31116 = true := by
  decide +kernel
def t31115 : CertTree := (.branch false t58621 [(2,t58622),(4,t58623),(8,t58624),(9,t58625)])
theorem t31115_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,7,6,0,0,2] [] [] t31115 = true := by
  dsimp only [t31115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58621_ok,t58622_ok,t58623_ok,t58624_ok,t58625_ok]
  decide +kernel
def t31114 : CertTree := (.conflictDup 0 3 5 7)
theorem t31114_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,7,6,0,0,2] [] [] t31114 = true := by
  decide +kernel
def t31113 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t31113_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,6,0,0,2] [8] [] t31113 = true := by
  decide +kernel
def t31112 : CertTree := (.branch false t58616 [(2,t58617),(3,t58618),(6,t58619),(8,t58620)])
theorem t31112_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,6,0,8,2] [] [] t31112 = true := by
  dsimp only [t31112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58616_ok,t58617_ok,t58618_ok,t58619_ok,t58620_ok]
  decide +kernel
def t31111 : CertTree := (.branch false t58611 [(2,t58612),(3,t58613),(6,t58614),(9,t58615)])
theorem t31111_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,6,8,0,2] [] [] t31111 = true := by
  dsimp only [t31111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58611_ok,t58612_ok,t58613_ok,t58614_ok,t58615_ok]
  decide +kernel
def t31110 : CertTree := (.branch false t58606 [(2,t58607),(3,t58608),(8,t58609),(9,t58610)])
theorem t31110_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,8,6,0,0,2] [] [] t31110 = true := by
  dsimp only [t31110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58606_ok,t58607_ok,t58608_ok,t58609_ok,t58610_ok]
  decide +kernel
def t31109 : CertTree := (.branch false t58601 [(2,t58602),(6,t58603),(8,t58604),(9,t58605)])
theorem t31109_ok : checkTreeNode 12 85 9 [1,3,0,8,7,5,0,6,0,0,2] [] [] t31109 = true := by
  dsimp only [t31109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58601_ok,t58602_ok,t58603_ok,t58604_ok,t58605_ok]
  decide +kernel
def t31108 : CertTree := (.conflictDup 0 3 4 6)
theorem t31108_ok : checkTreeNode 12 85 9 [1,3,8,0,7,5,0,6,0,0,2] [] [] t31108 = true := by
  decide +kernel
def t31107 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t31107_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,6,0,0,2] [8] [] t31107 = true := by
  decide +kernel
def t15569 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t15569_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,0,0,0,6,2] [] [] t15569 = true := by
  decide +kernel
def t15568 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t15568_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,0,6,2] [7] [] t15568 = true := by
  decide +kernel
def t15560 : CertTree := (.branch false t31125 [(2,t31126),(3,t31127),(4,t31128),(6,t31129),(8,t31130)])
theorem t15560_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,6,0,7,2] [] [] t15560 = true := by
  dsimp only [t15560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31125_ok,t31126_ok,t31127_ok,t31128_ok,t31129_ok,t31130_ok]
  decide +kernel
def t15559 : CertTree := (.branch false t31119 [(2,t31120),(3,t31121),(4,t31122),(6,t31123),(9,t31124)])
theorem t15559_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,6,7,0,2] [] [] t15559 = true := by
  dsimp only [t15559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31119_ok,t31120_ok,t31121_ok,t31122_ok,t31123_ok,t31124_ok]
  decide +kernel
def t15558 : CertTree := (.branch false t31113 [(2,t31114),(3,t31115),(4,t31116),(8,t31117),(9,t31118)])
theorem t15558_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,7,6,0,0,2] [] [] t15558 = true := by
  dsimp only [t15558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31113_ok,t31114_ok,t31115_ok,t31116_ok,t31117_ok,t31118_ok]
  decide +kernel
def t15557 : CertTree := (.branch false t31107 [(2,t31108),(3,t31109),(6,t31110),(8,t31111),(9,t31112)])
theorem t15557_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,0,6,0,0,2] [] [] t15557 = true := by
  dsimp only [t15557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31107_ok,t31108_ok,t31109_ok,t31110_ok,t31111_ok,t31112_ok]
  decide +kernel
end Pure12L85
