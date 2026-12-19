import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210702 : CertTree := (.conflictDup 4 7 8 11)
theorem t210702_ok : checkTreeNode 12 85 17 [1,5,14,10,13,4,8,3,16,7,2] [] [] t210702 = true := by
  decide +kernel
def t210701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210701_ok : checkTreeNode 12 85 17 [1,5,14,10,13,4,8,3,0,7,2] [16] [] t210701 = true := by
  decide +kernel
def t210700 : CertTree := (.conflictDup 4 8 8 11)
theorem t210700_ok : checkTreeNode 12 85 17 [1,5,15,11,8,4,10,3,16,7,2] [] [] t210700 = true := by
  decide +kernel
def t210699 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210699_ok : checkTreeNode 12 85 17 [1,5,15,11,8,4,10,3,0,7,2] [16] [] t210699 = true := by
  decide +kernel
def t209659 : CertTree := (.branch false t210701 [(8,t210702)])
theorem t209659_ok : checkTreeNode 12 85 16 [1,5,14,10,13,4,8,3,0,7,2] [] [] t209659 = true := by
  dsimp only [t209659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210701_ok,t210702_ok]
  decide +kernel
def t209658 : CertTree := (.conflictDup 4 7 8 10)
theorem t209658_ok : checkTreeNode 12 85 16 [1,5,0,11,8,4,10,3,15,7,2] [] [] t209658 = true := by
  decide +kernel
def t209657 : CertTree := (.branch false t210699 [(8,t210700)])
theorem t209657_ok : checkTreeNode 12 85 16 [1,5,15,11,8,4,10,3,0,7,2] [] [] t209657 = true := by
  dsimp only [t209657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210699_ok,t210700_ok]
  decide +kernel
def t209656 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209656_ok : checkTreeNode 12 85 16 [1,5,0,11,8,4,10,3,0,7,2] [15] [] t209656 = true := by
  decide +kernel
def t206101 : CertTree := (.conflictDup 4 6 8 10)
theorem t206101_ok : checkTreeNode 12 85 15 [1,8,0,5,7,11,10,3,14,4,2] [] [] t206101 = true := by
  decide +kernel
def t206100 : CertTree := (.conflictDup 0 4 4 7)
theorem t206100_ok : checkTreeNode 12 85 15 [1,8,14,5,7,11,10,3,0,4,2] [] [] t206100 = true := by
  decide +kernel
def t206099 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206099_ok : checkTreeNode 12 85 15 [1,8,0,5,7,11,10,3,0,4,2] [14] [] t206099 = true := by
  decide +kernel
def t206098 : CertTree := (.conflictDup 0 3 8 11)
theorem t206098_ok : checkTreeNode 12 85 15 [1,8,11,5,7,0,10,3,14,4,2] [] [] t206098 = true := by
  decide +kernel
def t206097 : CertTree := (.conflictDup 1 4 5 7)
theorem t206097_ok : checkTreeNode 12 85 15 [1,8,11,5,7,14,10,3,0,4,2] [] [] t206097 = true := by
  decide +kernel
def t206096 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206096_ok : checkTreeNode 12 85 15 [1,8,11,5,7,0,10,3,0,4,2] [14] [] t206096 = true := by
  decide +kernel
def t206069 : CertTree := (.conflictDup 3 5 8 11)
theorem t206069_ok : checkTreeNode 12 85 15 [1,5,0,10,13,4,8,3,14,7,2] [] [] t206069 = true := by
  decide +kernel
def t206068 : CertTree := (.advance 5 8 t209659)
theorem t206068_ok : checkTreeNode 12 85 15 [1,5,14,10,13,4,8,3,0,7,2] [] [] t206068 = true := by
  dsimp only [t206068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209659_ok]
  decide +kernel
def t206067 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206067_ok : checkTreeNode 12 85 15 [1,5,0,10,13,4,8,3,0,7,2] [14] [] t206067 = true := by
  decide +kernel
def t206066 : CertTree := (.conflictDup 2 4 8 11)
theorem t206066_ok : checkTreeNode 12 85 15 [1,5,13,10,0,4,8,3,14,7,2] [] [] t206066 = true := by
  decide +kernel
def t206065 : CertTree := (.conflictDup 0 4 4 8)
theorem t206065_ok : checkTreeNode 12 85 15 [1,5,13,10,14,4,8,3,0,7,2] [] [] t206065 = true := by
  decide +kernel
def t206064 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206064_ok : checkTreeNode 12 85 15 [1,5,13,10,0,4,8,3,0,7,2] [14] [] t206064 = true := by
  decide +kernel
def t206063 : CertTree := (.branch false t209656 [(2,t209657),(8,t209658)])
theorem t206063_ok : checkTreeNode 12 85 15 [1,5,0,11,8,4,10,3,0,7,2] [] [] t206063 = true := by
  dsimp only [t206063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209656_ok,t209657_ok,t209658_ok]
  decide +kernel
def t196556 : CertTree := (.branch false t206099 [(2,t206100),(8,t206101)])
theorem t196556_ok : checkTreeNode 12 85 14 [1,8,0,5,7,11,10,3,0,4,2] [] [] t196556 = true := by
  dsimp only [t196556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206099_ok,t206100_ok,t206101_ok]
  decide +kernel
def t196555 : CertTree := (.branch false t206096 [(5,t206097),(8,t206098)])
theorem t196555_ok : checkTreeNode 12 85 14 [1,8,11,5,7,0,10,3,0,4,2] [] [] t196555 = true := by
  dsimp only [t196555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206096_ok,t206097_ok,t206098_ok]
  decide +kernel
def t196554 : CertTree := (.conflictDup 4 6 8 10)
theorem t196554_ok : checkTreeNode 12 85 14 [1,8,0,5,7,10,11,3,13,4,2] [] [] t196554 = true := by
  decide +kernel
def t196553 : CertTree := (.conflictDup 1 3 5 7)
theorem t196553_ok : checkTreeNode 12 85 14 [1,8,13,5,7,10,11,3,0,4,2] [] [] t196553 = true := by
  decide +kernel
def t196552 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196552_ok : checkTreeNode 12 85 14 [1,8,0,5,7,10,11,3,0,4,2] [13] [] t196552 = true := by
  decide +kernel
def t196551 : CertTree := (.conflictDup 1 3 8 11)
theorem t196551_ok : checkTreeNode 12 85 14 [1,8,11,5,7,10,0,3,13,4,2] [] [] t196551 = true := by
  decide +kernel
def t196550 : CertTree := (.conflictDup 2 4 6 8)
theorem t196550_ok : checkTreeNode 12 85 14 [1,8,11,5,7,10,13,3,0,4,2] [] [] t196550 = true := by
  decide +kernel
def t196549 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196549_ok : checkTreeNode 12 85 14 [1,8,11,5,7,10,0,3,0,4,2] [13] [] t196549 = true := by
  decide +kernel
def t196548 : CertTree := (.conflictDup 0 3 8 11)
theorem t196548_ok : checkTreeNode 12 85 14 [1,8,10,5,7,0,11,3,13,4,2] [] [] t196548 = true := by
  decide +kernel
def t196547 : CertTree := (.conflictDup 0 4 5 7)
theorem t196547_ok : checkTreeNode 12 85 14 [1,8,10,5,7,13,11,3,0,4,2] [] [] t196547 = true := by
  decide +kernel
def t196546 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196546_ok : checkTreeNode 12 85 14 [1,8,10,5,7,0,11,3,0,4,2] [13] [] t196546 = true := by
  decide +kernel
def t196545 : CertTree := (.conflictDup 5 7 8 11)
theorem t196545_ok : checkTreeNode 12 85 14 [1,7,0,5,11,10,9,3,13,4,2] [] [] t196545 = true := by
  decide +kernel
def t196544 : CertTree := (.conflictDup 0 3 4 6)
theorem t196544_ok : checkTreeNode 12 85 14 [1,7,13,5,11,10,9,3,0,4,2] [] [] t196544 = true := by
  decide +kernel
def t196543 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196543_ok : checkTreeNode 12 85 14 [1,7,0,5,11,10,9,3,0,4,2] [13] [] t196543 = true := by
  decide +kernel
def t196542 : CertTree := (.conflictDup 5 7 7 10)
theorem t196542_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,9,3,13,4,2] [] [] t196542 = true := by
  decide +kernel
def t196541 : CertTree := (.conflictDup 1 3 5 7)
theorem t196541_ok : checkTreeNode 12 85 14 [1,7,13,5,10,11,9,3,0,4,2] [] [] t196541 = true := by
  decide +kernel
def t196540 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196540_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,9,3,0,4,2] [13] [] t196540 = true := by
  decide +kernel
def t196539 : CertTree := (.conflictDup 0 3 8 11)
theorem t196539_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,9,3,13,4,2] [] [] t196539 = true := by
  decide +kernel
def t196538 : CertTree := (.conflictDup 1 4 4 6)
theorem t196538_ok : checkTreeNode 12 85 14 [1,7,11,5,10,13,9,3,0,4,2] [] [] t196538 = true := by
  decide +kernel
def t196537 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196537_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,9,3,0,4,2] [13] [] t196537 = true := by
  decide +kernel
def t196536 : CertTree := (.conflictDup 1 3 8 10)
theorem t196536_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,9,3,13,4,2] [] [] t196536 = true := by
  decide +kernel
def t196535 : CertTree := (.conflictDup 1 4 5 7)
theorem t196535_ok : checkTreeNode 12 85 14 [1,7,10,5,11,13,9,3,0,4,2] [] [] t196535 = true := by
  decide +kernel
def t196534 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196534_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,9,3,0,4,2] [13] [] t196534 = true := by
  decide +kernel
def t196430 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t196430_ok : checkTreeNode 12 85 14 [1,5,0,10,0,4,8,3,13,7,2] [] [] t196430 = true := by
  decide +kernel
def t196429 : CertTree := (.branch false t206067 [(2,t206068),(8,t206069)])
theorem t196429_ok : checkTreeNode 12 85 14 [1,5,0,10,13,4,8,3,0,7,2] [] [] t196429 = true := by
  dsimp only [t196429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206067_ok,t206068_ok,t206069_ok]
  decide +kernel
def t196428 : CertTree := (.branch false t206064 [(4,t206065),(8,t206066)])
theorem t196428_ok : checkTreeNode 12 85 14 [1,5,13,10,0,4,8,3,0,7,2] [] [] t196428 = true := by
  dsimp only [t196428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206064_ok,t206065_ok,t206066_ok]
  decide +kernel
def t196427 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t196427_ok : checkTreeNode 12 85 14 [1,5,0,10,0,4,8,3,0,7,2] [13] [] t196427 = true := by
  decide +kernel
def t196426 : CertTree := (.advance 5 7 t206063)
theorem t196426_ok : checkTreeNode 12 85 14 [1,5,0,11,8,4,10,3,0,7,2] [] [] t196426 = true := by
  dsimp only [t196426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206063_ok]
  decide +kernel
def t196425 : CertTree := (.conflictDup 3 6 8 11)
theorem t196425_ok : checkTreeNode 12 85 14 [1,5,11,10,8,4,0,3,13,7,2] [] [] t196425 = true := by
  decide +kernel
def t196424 : CertTree := (.conflictDup 1 3 6 8)
theorem t196424_ok : checkTreeNode 12 85 14 [1,5,11,10,8,4,13,3,0,7,2] [] [] t196424 = true := by
  decide +kernel
def t196423 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196423_ok : checkTreeNode 12 85 14 [1,5,11,10,8,4,0,3,0,7,2] [13] [] t196423 = true := by
  decide +kernel
def t196422 : CertTree := (.conflictDup 5 8 8 11)
theorem t196422_ok : checkTreeNode 12 85 14 [1,5,10,0,8,4,13,3,11,7,2] [] [] t196422 = true := by
  decide +kernel
def t196421 : CertTree := (.conflictDup 2 4 7 11)
theorem t196421_ok : checkTreeNode 12 85 14 [1,5,10,13,8,4,0,3,11,7,2] [] [] t196421 = true := by
  decide +kernel
def t196420 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t196420_ok : checkTreeNode 12 85 14 [1,5,10,0,8,4,0,3,11,7,2] [13] [] t196420 = true := by
  decide +kernel
def t196419 : CertTree := (.conflictDup 3 6 7 10)
theorem t196419_ok : checkTreeNode 12 85 14 [1,5,10,11,8,4,0,3,13,7,2] [] [] t196419 = true := by
  decide +kernel
def t196418 : CertTree := (.conflictDup 0 3 6 8)
theorem t196418_ok : checkTreeNode 12 85 14 [1,5,10,11,8,4,13,3,0,7,2] [] [] t196418 = true := by
  decide +kernel
def t196417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196417_ok : checkTreeNode 12 85 14 [1,5,10,11,8,4,0,3,0,7,2] [13] [] t196417 = true := by
  decide +kernel
def t176438 : CertTree := (.advance 6 8 t196556)
theorem t176438_ok : checkTreeNode 12 85 13 [1,8,0,5,7,11,10,3,0,4,2] [] [] t176438 = true := by
  dsimp only [t176438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196556_ok]
  decide +kernel
def t176437 : CertTree := (.advance 6 8 t196555)
theorem t176437_ok : checkTreeNode 12 85 13 [1,8,11,5,7,0,10,3,0,4,2] [] [] t176437 = true := by
  dsimp only [t176437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196555_ok]
  decide +kernel
def t176436 : CertTree := (.branch false t196552 [(2,t196553),(8,t196554)])
theorem t176436_ok : checkTreeNode 12 85 13 [1,8,0,5,7,10,11,3,0,4,2] [] [] t176436 = true := by
  dsimp only [t176436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196552_ok,t196553_ok,t196554_ok]
  decide +kernel
def t176435 : CertTree := (.branch false t196549 [(6,t196550),(8,t196551)])
theorem t176435_ok : checkTreeNode 12 85 13 [1,8,11,5,7,10,0,3,0,4,2] [] [] t176435 = true := by
  dsimp only [t176435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196549_ok,t196550_ok,t196551_ok]
  decide +kernel
def t176434 : CertTree := (.branch false t196546 [(5,t196547),(8,t196548)])
theorem t176434_ok : checkTreeNode 12 85 13 [1,8,10,5,7,0,11,3,0,4,2] [] [] t176434 = true := by
  dsimp only [t176434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196546_ok,t196547_ok,t196548_ok]
  decide +kernel
def t176433 : CertTree := (.branch false t196543 [(2,t196544),(8,t196545)])
theorem t176433_ok : checkTreeNode 12 85 13 [1,7,0,5,11,10,9,3,0,4,2] [] [] t176433 = true := by
  dsimp only [t176433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196543_ok,t196544_ok,t196545_ok]
  decide +kernel
def t176432 : CertTree := (.branch false t196540 [(2,t196541),(8,t196542)])
theorem t176432_ok : checkTreeNode 12 85 13 [1,7,0,5,10,11,9,3,0,4,2] [] [] t176432 = true := by
  dsimp only [t176432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196540_ok,t196541_ok,t196542_ok]
  decide +kernel
def t176431 : CertTree := (.branch false t196537 [(5,t196538),(8,t196539)])
theorem t176431_ok : checkTreeNode 12 85 13 [1,7,11,5,10,0,9,3,0,4,2] [] [] t176431 = true := by
  dsimp only [t176431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196537_ok,t196538_ok,t196539_ok]
  decide +kernel
def t176430 : CertTree := (.branch false t196534 [(5,t196535),(8,t196536)])
theorem t176430_ok : checkTreeNode 12 85 13 [1,7,10,5,11,0,9,3,0,4,2] [] [] t176430 = true := by
  dsimp only [t176430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196534_ok,t196535_ok,t196536_ok]
  decide +kernel
def t176429 : CertTree := (.conflictDup 3 5 8 10)
theorem t176429_ok : checkTreeNode 12 85 13 [1,7,0,5,11,9,10,3,12,4,2] [] [] t176429 = true := by
  decide +kernel
def t176428 : CertTree := (.conflictDup 1 3 5 7)
theorem t176428_ok : checkTreeNode 12 85 13 [1,7,12,5,11,9,10,3,0,4,2] [] [] t176428 = true := by
  decide +kernel
def t176427 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176427_ok : checkTreeNode 12 85 13 [1,7,0,5,11,9,10,3,0,4,2] [12] [] t176427 = true := by
  decide +kernel
def t176426 : CertTree := (.conflictDup 4 6 7 10)
theorem t176426_ok : checkTreeNode 12 85 13 [1,7,0,5,10,9,11,3,12,4,2] [] [] t176426 = true := by
  decide +kernel
def t176425 : CertTree := (.conflictDup 0 3 5 7)
theorem t176425_ok : checkTreeNode 12 85 13 [1,7,12,5,10,9,11,3,0,4,2] [] [] t176425 = true := by
  decide +kernel
def t176424 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176424_ok : checkTreeNode 12 85 13 [1,7,0,5,10,9,11,3,0,4,2] [12] [] t176424 = true := by
  decide +kernel
def t176423 : CertTree := (.conflictDup 0 3 8 11)
theorem t176423_ok : checkTreeNode 12 85 13 [1,7,10,5,11,9,0,3,12,4,2] [] [] t176423 = true := by
  decide +kernel
def t176422 : CertTree := (.conflictDup 2 4 6 8)
theorem t176422_ok : checkTreeNode 12 85 13 [1,7,10,5,11,9,12,3,0,4,2] [] [] t176422 = true := by
  decide +kernel
def t176421 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176421_ok : checkTreeNode 12 85 13 [1,7,10,5,11,9,0,3,0,4,2] [12] [] t176421 = true := by
  decide +kernel
def t176420 : CertTree := (.conflictDup 5 7 7 11)
theorem t176420_ok : checkTreeNode 12 85 13 [1,7,0,5,9,11,10,3,12,4,2] [] [] t176420 = true := by
  decide +kernel
def t176419 : CertTree := (.conflictDup 1 4 5 8)
theorem t176419_ok : checkTreeNode 12 85 13 [1,7,12,5,9,11,10,3,0,4,2] [] [] t176419 = true := by
  decide +kernel
def t176418 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176418_ok : checkTreeNode 12 85 13 [1,7,0,5,9,11,10,3,0,4,2] [12] [] t176418 = true := by
  decide +kernel
def t176417 : CertTree := (.conflictDup 1 3 8 11)
theorem t176417_ok : checkTreeNode 12 85 13 [1,7,11,5,9,0,10,3,12,4,2] [] [] t176417 = true := by
  decide +kernel
def t176416 : CertTree := (.conflictDup 2 5 5 8)
theorem t176416_ok : checkTreeNode 12 85 13 [1,7,11,5,9,12,10,3,0,4,2] [] [] t176416 = true := by
  decide +kernel
def t176415 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t176415_ok : checkTreeNode 12 85 13 [1,7,11,5,9,0,10,3,0,4,2] [12] [] t176415 = true := by
  decide +kernel
def t176414 : CertTree := (.conflictDup 0 3 8 11)
theorem t176414_ok : checkTreeNode 12 85 13 [1,7,10,5,9,11,0,3,12,4,2] [] [] t176414 = true := by
  decide +kernel
def t176413 : CertTree := (.conflictDup 2 4 6 8)
theorem t176413_ok : checkTreeNode 12 85 13 [1,7,10,5,9,11,12,3,0,4,2] [] [] t176413 = true := by
  decide +kernel
def t176412 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176412_ok : checkTreeNode 12 85 13 [1,7,10,5,9,11,0,3,0,4,2] [12] [] t176412 = true := by
  decide +kernel
def t176274 : CertTree := (.branch false t196427 [(2,t196428),(4,t196429),(8,t196430)])
theorem t176274_ok : checkTreeNode 12 85 13 [1,5,0,10,0,4,8,3,0,7,2] [] [] t176274 = true := by
  dsimp only [t176274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196427_ok,t196428_ok,t196429_ok,t196430_ok]
  decide +kernel
def t176273 : CertTree := (.advance 6 8 t196426)
theorem t176273_ok : checkTreeNode 12 85 13 [1,5,0,11,8,4,10,3,0,7,2] [] [] t176273 = true := by
  dsimp only [t176273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196426_ok]
  decide +kernel
def t176272 : CertTree := (.branch false t196423 [(6,t196424),(8,t196425)])
theorem t176272_ok : checkTreeNode 12 85 13 [1,5,11,10,8,4,0,3,0,7,2] [] [] t176272 = true := by
  dsimp only [t176272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196423_ok,t196424_ok,t196425_ok]
  decide +kernel
def t176271 : CertTree := (.branch false t196420 [(3,t196421),(6,t196422)])
theorem t176271_ok : checkTreeNode 12 85 13 [1,5,10,0,8,4,0,3,11,7,2] [] [] t176271 = true := by
  dsimp only [t176271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196420_ok,t196421_ok,t196422_ok]
  decide +kernel
def t176270 : CertTree := (.branch false t196417 [(6,t196418),(8,t196419)])
theorem t176270_ok : checkTreeNode 12 85 13 [1,5,10,11,8,4,0,3,0,7,2] [] [] t176270 = true := by
  dsimp only [t176270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196417_ok,t196418_ok,t196419_ok]
  decide +kernel
def t176269 : CertTree := (.conflictDup 3 5 8 10)
theorem t176269_ok : checkTreeNode 12 85 13 [1,5,0,8,11,4,10,3,12,7,2] [] [] t176269 = true := by
  decide +kernel
def t176268 : CertTree := (.conflictDup 1 3 5 8)
theorem t176268_ok : checkTreeNode 12 85 13 [1,5,12,8,11,4,10,3,0,7,2] [] [] t176268 = true := by
  decide +kernel
def t176267 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176267_ok : checkTreeNode 12 85 13 [1,5,0,8,11,4,10,3,0,7,2] [12] [] t176267 = true := by
  decide +kernel
def t176266 : CertTree := (.conflictDup 2 4 8 10)
theorem t176266_ok : checkTreeNode 12 85 13 [1,5,11,8,10,4,0,3,12,7,2] [] [] t176266 = true := by
  decide +kernel
def t176265 : CertTree := (.conflictDup 2 4 5 8)
theorem t176265_ok : checkTreeNode 12 85 13 [1,5,11,8,10,4,12,3,0,7,2] [] [] t176265 = true := by
  decide +kernel
def t176264 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176264_ok : checkTreeNode 12 85 13 [1,5,11,8,10,4,0,3,0,7,2] [12] [] t176264 = true := by
  decide +kernel
def t176263 : CertTree := (.conflictDup 3 5 8 11)
theorem t176263_ok : checkTreeNode 12 85 13 [1,5,8,10,11,4,0,3,12,7,2] [] [] t176263 = true := by
  decide +kernel
def t176262 : CertTree := (.conflictDup 4 6 6 8)
theorem t176262_ok : checkTreeNode 12 85 13 [1,5,8,10,11,4,12,3,0,7,2] [] [] t176262 = true := by
  decide +kernel
def t176261 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176261_ok : checkTreeNode 12 85 13 [1,5,8,10,11,4,0,3,0,7,2] [12] [] t176261 = true := by
  decide +kernel
def t143105 : CertTree := (.conflictDup 4 6 8 10)
theorem t143105_ok : checkTreeNode 12 85 12 [1,9,0,5,7,8,0,3,11,4,2] [] [] t143105 = true := by
  decide +kernel
def t143104 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t143104_ok : checkTreeNode 12 85 12 [1,9,0,5,7,8,11,3,0,4,2] [] [] t143104 = true := by
  decide +kernel
def t143103 : CertTree := (.conflictDup 1 3 3 6)
theorem t143103_ok : checkTreeNode 12 85 12 [1,9,11,5,7,8,0,3,0,4,2] [] [] t143103 = true := by
  decide +kernel
def t143102 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143102_ok : checkTreeNode 12 85 12 [1,9,0,5,7,8,0,3,0,4,2] [11] [] t143102 = true := by
  decide +kernel
def t143101 : CertTree := (.dual 10003 [(714,p 0x4c831431882c418820c2),(715,p 0x44731431882c418820c2)] [])
theorem t143101_ok : checkTreeNode 12 85 12 [1,8,0,5,7,0,10,3,11,4,2] [] [] t143101 = true := by
  decide +kernel
def t143100 : CertTree := (.advance 3 5 t176438)
theorem t143100_ok : checkTreeNode 12 85 12 [1,8,0,5,7,11,10,3,0,4,2] [] [] t143100 = true := by
  dsimp only [t143100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176438_ok]
  decide +kernel
def t143099 : CertTree := (.advance 3 5 t176437)
theorem t143099_ok : checkTreeNode 12 85 12 [1,8,11,5,7,0,10,3,0,4,2] [] [] t143099 = true := by
  dsimp only [t143099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176437_ok]
  decide +kernel
def t143098 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t143098_ok : checkTreeNode 12 85 12 [1,8,0,5,7,0,10,3,0,4,2] [11] [] t143098 = true := by
  decide +kernel
def t143097 : CertTree := (.conflictDup 4 6 8 11)
theorem t143097_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,0,3,11,4,2] [] [] t143097 = true := by
  decide +kernel
def t143096 : CertTree := (.advance 3 5 t176436)
theorem t143096_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,11,3,0,4,2] [] [] t143096 = true := by
  dsimp only [t143096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176436_ok]
  decide +kernel
def t143095 : CertTree := (.advance 3 5 t176435)
theorem t143095_ok : checkTreeNode 12 85 12 [1,8,11,5,7,10,0,3,0,4,2] [] [] t143095 = true := by
  dsimp only [t143095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176435_ok]
  decide +kernel
def t143094 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143094_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,0,3,0,4,2] [11] [] t143094 = true := by
  decide +kernel
def t143093 : CertTree := (.conflictDup 2 4 8 10)
theorem t143093_ok : checkTreeNode 12 85 12 [1,8,10,5,7,0,0,3,11,4,2] [] [] t143093 = true := by
  decide +kernel
def t143092 : CertTree := (.advance 3 5 t176434)
theorem t143092_ok : checkTreeNode 12 85 12 [1,8,10,5,7,0,11,3,0,4,2] [] [] t143092 = true := by
  dsimp only [t143092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176434_ok]
  decide +kernel
def t143091 : CertTree := (.conflictDup 1 3 4 6)
theorem t143091_ok : checkTreeNode 12 85 12 [1,8,10,5,7,11,0,3,0,4,2] [] [] t143091 = true := by
  decide +kernel
def t143090 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t143090_ok : checkTreeNode 12 85 12 [1,8,10,5,7,0,0,3,0,4,2] [11] [] t143090 = true := by
  decide +kernel
def t143089 : CertTree := (.conflictDup 0 3 8 11)
theorem t143089_ok : checkTreeNode 12 85 12 [1,9,7,5,0,8,0,3,11,4,2] [] [] t143089 = true := by
  decide +kernel
def t143088 : CertTree := (.conflictDup 0 4 5 8)
theorem t143088_ok : checkTreeNode 12 85 12 [1,9,7,5,0,8,11,3,0,4,2] [] [] t143088 = true := by
  decide +kernel
def t143087 : CertTree := (.conflictDup 1 3 3 5)
theorem t143087_ok : checkTreeNode 12 85 12 [1,9,7,5,11,8,0,3,0,4,2] [] [] t143087 = true := by
  decide +kernel
def t143086 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143086_ok : checkTreeNode 12 85 12 [1,9,7,5,0,8,0,3,0,4,2] [11] [] t143086 = true := by
  decide +kernel
def t143085 : CertTree := (.conflictDup 1 3 8 10)
theorem t143085_ok : checkTreeNode 12 85 12 [1,8,7,5,0,0,10,3,11,4,2] [] [] t143085 = true := by
  decide +kernel
def t143084 : CertTree := (.conflictDup 0 4 5 7)
theorem t143084_ok : checkTreeNode 12 85 12 [1,8,7,5,0,11,10,3,0,4,2] [] [] t143084 = true := by
  decide +kernel
def t143083 : CertTree := (.conflictDup 0 3 3 5)
theorem t143083_ok : checkTreeNode 12 85 12 [1,8,7,5,11,0,10,3,0,4,2] [] [] t143083 = true := by
  decide +kernel
def t143082 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t143082_ok : checkTreeNode 12 85 12 [1,8,7,5,0,0,10,3,0,4,2] [11] [] t143082 = true := by
  decide +kernel
def t143081 : CertTree := (.conflictDup 1 3 8 10)
theorem t143081_ok : checkTreeNode 12 85 12 [1,8,7,5,0,10,0,3,11,4,2] [] [] t143081 = true := by
  decide +kernel
def t143080 : CertTree := (.conflictDup 0 4 5 7)
theorem t143080_ok : checkTreeNode 12 85 12 [1,8,7,5,0,10,11,3,0,4,2] [] [] t143080 = true := by
  decide +kernel
def t143079 : CertTree := (.conflictDup 0 4 4 6)
theorem t143079_ok : checkTreeNode 12 85 12 [1,8,7,5,11,10,0,3,0,4,2] [] [] t143079 = true := by
  decide +kernel
def t143078 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143078_ok : checkTreeNode 12 85 12 [1,8,7,5,0,10,0,3,0,4,2] [11] [] t143078 = true := by
  decide +kernel
def t143077 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t143077_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,9,3,11,4,2] [] [] t143077 = true := by
  decide +kernel
def t143076 : CertTree := (.advance 6 8 t176433)
theorem t143076_ok : checkTreeNode 12 85 12 [1,7,0,5,11,10,9,3,0,4,2] [] [] t143076 = true := by
  dsimp only [t143076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176433_ok]
  decide +kernel
def t143075 : CertTree := (.conflictDup 0 3 5 7)
theorem t143075_ok : checkTreeNode 12 85 12 [1,7,11,5,0,10,9,3,0,4,2] [] [] t143075 = true := by
  decide +kernel
def t143074 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t143074_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,9,3,0,4,2] [11] [] t143074 = true := by
  decide +kernel
def t143073 : CertTree := (.conflictDup 3 5 8 10)
theorem t143073_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,9,3,11,4,2] [] [] t143073 = true := by
  decide +kernel
def t143072 : CertTree := (.advance 6 8 t176432)
theorem t143072_ok : checkTreeNode 12 85 12 [1,7,0,5,10,11,9,3,0,4,2] [] [] t143072 = true := by
  dsimp only [t143072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176432_ok]
  decide +kernel
def t143071 : CertTree := (.advance 6 8 t176431)
theorem t143071_ok : checkTreeNode 12 85 12 [1,7,11,5,10,0,9,3,0,4,2] [] [] t143071 = true := by
  dsimp only [t143071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176431_ok]
  decide +kernel
def t143070 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t143070_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,9,3,0,4,2] [11] [] t143070 = true := by
  decide +kernel
def t143069 : CertTree := (.conflictDup 1 3 8 11)
theorem t143069_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,9,3,11,4,2] [] [] t143069 = true := by
  decide +kernel
def t143068 : CertTree := (.conflictDup 0 4 5 8)
theorem t143068_ok : checkTreeNode 12 85 12 [1,7,10,5,0,11,9,3,0,4,2] [] [] t143068 = true := by
  decide +kernel
def t143067 : CertTree := (.advance 6 8 t176430)
theorem t143067_ok : checkTreeNode 12 85 12 [1,7,10,5,11,0,9,3,0,4,2] [] [] t143067 = true := by
  dsimp only [t143067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176430_ok]
  decide +kernel
def t143066 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t143066_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,9,3,0,4,2] [11] [] t143066 = true := by
  decide +kernel
def t143065 : CertTree := (.conflictDup 6 8 8 10)
theorem t143065_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,11,3,10,4,2] [] [] t143065 = true := by
  decide +kernel
def t143064 : CertTree := (.conflictDup 3 5 8 11)
theorem t143064_ok : checkTreeNode 12 85 12 [1,7,0,5,11,9,0,3,10,4,2] [] [] t143064 = true := by
  decide +kernel
def t143063 : CertTree := (.conflictDup 2 4 8 11)
theorem t143063_ok : checkTreeNode 12 85 12 [1,7,11,5,0,9,0,3,10,4,2] [] [] t143063 = true := by
  decide +kernel
def t143062 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t143062_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,0,3,10,4,2] [11] [] t143062 = true := by
  decide +kernel
def t143061 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t143061_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,10,3,11,4,2] [] [] t143061 = true := by
  decide +kernel
def t143060 : CertTree := (.branch false t176427 [(2,t176428),(8,t176429)])
theorem t143060_ok : checkTreeNode 12 85 12 [1,7,0,5,11,9,10,3,0,4,2] [] [] t143060 = true := by
  dsimp only [t143060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176427_ok,t176428_ok,t176429_ok]
  decide +kernel
def t143059 : CertTree := (.conflictDup 0 3 5 7)
theorem t143059_ok : checkTreeNode 12 85 12 [1,7,11,5,0,9,10,3,0,4,2] [] [] t143059 = true := by
  decide +kernel
def t143058 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t143058_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,10,3,0,4,2] [11] [] t143058 = true := by
  decide +kernel
def t143057 : CertTree := (.conflictDup 3 5 8 10)
theorem t143057_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,0,3,11,4,2] [] [] t143057 = true := by
  decide +kernel
def t143056 : CertTree := (.branch false t176424 [(2,t176425),(8,t176426)])
theorem t143056_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,11,3,0,4,2] [] [] t143056 = true := by
  dsimp only [t143056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176424_ok,t176425_ok,t176426_ok]
  decide +kernel
def t143055 : CertTree := (.conflictDup 0 3 4 6)
theorem t143055_ok : checkTreeNode 12 85 12 [1,7,11,5,10,9,0,3,0,4,2] [] [] t143055 = true := by
  decide +kernel
def t143054 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143054_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,0,3,0,4,2] [11] [] t143054 = true := by
  decide +kernel
def t143053 : CertTree := (.conflictDup 1 3 8 11)
theorem t143053_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,0,3,11,4,2] [] [] t143053 = true := by
  decide +kernel
def t143052 : CertTree := (.conflictDup 0 4 5 8)
theorem t143052_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,11,3,0,4,2] [] [] t143052 = true := by
  decide +kernel
def t143051 : CertTree := (.branch false t176421 [(6,t176422),(8,t176423)])
theorem t143051_ok : checkTreeNode 12 85 12 [1,7,10,5,11,9,0,3,0,4,2] [] [] t143051 = true := by
  dsimp only [t143051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176421_ok,t176422_ok,t176423_ok]
  decide +kernel
def t143050 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143050_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,0,3,0,4,2] [11] [] t143050 = true := by
  decide +kernel
def t143049 : CertTree := (.conflictDup 3 5 7 9)
theorem t143049_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,10,3,11,4,2] [] [] t143049 = true := by
  decide +kernel
def t143048 : CertTree := (.branch false t176418 [(2,t176419),(8,t176420)])
theorem t143048_ok : checkTreeNode 12 85 12 [1,7,0,5,9,11,10,3,0,4,2] [] [] t143048 = true := by
  dsimp only [t143048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176418_ok,t176419_ok,t176420_ok]
  decide +kernel
def t143047 : CertTree := (.branch false t176415 [(5,t176416),(8,t176417)])
theorem t143047_ok : checkTreeNode 12 85 12 [1,7,11,5,9,0,10,3,0,4,2] [] [] t143047 = true := by
  dsimp only [t143047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176415_ok,t176416_ok,t176417_ok]
  decide +kernel
def t143046 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t143046_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,10,3,0,4,2] [11] [] t143046 = true := by
  decide +kernel
def t143045 : CertTree := (.conflictDup 3 5 7 9)
theorem t143045_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,0,3,11,4,2] [] [] t143045 = true := by
  decide +kernel
def t143044 : CertTree := (.conflictDup 3 5 6 8)
theorem t143044_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,11,3,0,4,2] [] [] t143044 = true := by
  decide +kernel
def t143043 : CertTree := (.conflictDup 0 3 4 6)
theorem t143043_ok : checkTreeNode 12 85 12 [1,7,11,5,9,10,0,3,0,4,2] [] [] t143043 = true := by
  decide +kernel
def t143042 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143042_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,0,3,0,4,2] [11] [] t143042 = true := by
  decide +kernel
def t143041 : CertTree := (.conflictDup 1 3 8 11)
theorem t143041_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,0,3,11,4,2] [] [] t143041 = true := by
  decide +kernel
def t143040 : CertTree := (.conflictDup 3 5 6 8)
theorem t143040_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,11,3,0,4,2] [] [] t143040 = true := by
  decide +kernel
def t143039 : CertTree := (.branch false t176412 [(6,t176413),(8,t176414)])
theorem t143039_ok : checkTreeNode 12 85 12 [1,7,10,5,9,11,0,3,0,4,2] [] [] t143039 = true := by
  dsimp only [t143039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176412_ok,t176413_ok,t176414_ok]
  decide +kernel
def t143038 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t143038_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,0,3,0,4,2] [11] [] t143038 = true := by
  decide +kernel
def t143037 : CertTree := (.conflictDup 0 3 8 11)
theorem t143037_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,10,3,11,4,2] [] [] t143037 = true := by
  decide +kernel
def t143036 : CertTree := (.conflictDup 1 4 5 7)
theorem t143036_ok : checkTreeNode 12 85 12 [1,7,9,5,0,11,10,3,0,4,2] [] [] t143036 = true := by
  decide +kernel
def t143035 : CertTree := (.conflictDup 1 3 3 5)
theorem t143035_ok : checkTreeNode 12 85 12 [1,7,9,5,11,0,10,3,0,4,2] [] [] t143035 = true := by
  decide +kernel
def t143034 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t143034_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,10,3,0,4,2] [11] [] t143034 = true := by
  decide +kernel
def t143033 : CertTree := (.conflictDup 0 3 8 11)
theorem t143033_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,0,3,11,4,2] [] [] t143033 = true := by
  decide +kernel
def t143032 : CertTree := (.conflictDup 2 4 6 8)
theorem t143032_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,11,3,0,4,2] [] [] t143032 = true := by
  decide +kernel
def t143031 : CertTree := (.conflictDup 1 4 4 6)
theorem t143031_ok : checkTreeNode 12 85 12 [1,7,9,5,11,10,0,3,0,4,2] [] [] t143031 = true := by
  decide +kernel
def t143030 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143030_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,0,3,0,4,2] [11] [] t143030 = true := by
  decide +kernel
def t143029 : CertTree := (.conflictDup 0 3 8 11)
theorem t143029_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,0,3,11,4,2] [] [] t143029 = true := by
  decide +kernel
def t143028 : CertTree := (.conflictDup 2 4 6 8)
theorem t143028_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,11,3,0,4,2] [] [] t143028 = true := by
  decide +kernel
def t143027 : CertTree := (.conflictDup 1 4 4 6)
theorem t143027_ok : checkTreeNode 12 85 12 [1,7,9,5,10,11,0,3,0,4,2] [] [] t143027 = true := by
  decide +kernel
def t143026 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t143026_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,0,3,0,4,2] [11] [] t143026 = true := by
  decide +kernel
def t142835 : CertTree := (.advance 5 7 t176274)
theorem t142835_ok : checkTreeNode 12 85 12 [1,5,0,10,0,4,8,3,0,7,2] [] [] t142835 = true := by
  dsimp only [t142835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176274_ok]
  decide +kernel
def t142834 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t142834_ok : checkTreeNode 12 85 12 [1,5,0,0,8,4,11,3,10,7,2] [] [] t142834 = true := by
  decide +kernel
def t142833 : CertTree := (.conflictDup 3 5 8 11)
theorem t142833_ok : checkTreeNode 12 85 12 [1,5,0,11,8,4,0,3,10,7,2] [] [] t142833 = true := by
  decide +kernel
def t142832 : CertTree := (.conflictDup 0 3 8 10)
theorem t142832_ok : checkTreeNode 12 85 12 [1,5,11,0,8,4,0,3,10,7,2] [] [] t142832 = true := by
  decide +kernel
def t142831 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142831_ok : checkTreeNode 12 85 12 [1,5,0,0,8,4,0,3,10,7,2] [11] [] t142831 = true := by
  decide +kernel
def t142830 : CertTree := (.conflictDup 5 7 7 9)
theorem t142830_ok : checkTreeNode 12 85 12 [1,5,0,0,8,4,10,3,11,7,2] [] [] t142830 = true := by
  decide +kernel
def t142829 : CertTree := (.advance 4 6 t176273)
theorem t142829_ok : checkTreeNode 12 85 12 [1,5,0,11,8,4,10,3,0,7,2] [] [] t142829 = true := by
  dsimp only [t142829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176273_ok]
  decide +kernel
def t142828 : CertTree := (.conflictDup 0 3 5 8)
theorem t142828_ok : checkTreeNode 12 85 12 [1,5,11,0,8,4,10,3,0,7,2] [] [] t142828 = true := by
  decide +kernel
def t142827 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142827_ok : checkTreeNode 12 85 12 [1,5,0,0,8,4,10,3,0,7,2] [11] [] t142827 = true := by
  decide +kernel
def t142826 : CertTree := (.conflictDup 3 5 8 10)
theorem t142826_ok : checkTreeNode 12 85 12 [1,5,0,10,8,4,0,3,11,7,2] [] [] t142826 = true := by
  decide +kernel
def t142825 : CertTree := (.conflictDup 3 5 5 8)
theorem t142825_ok : checkTreeNode 12 85 12 [1,5,0,10,8,4,11,3,0,7,2] [] [] t142825 = true := by
  decide +kernel
def t142824 : CertTree := (.advance 4 6 t176272)
theorem t142824_ok : checkTreeNode 12 85 12 [1,5,11,10,8,4,0,3,0,7,2] [] [] t142824 = true := by
  dsimp only [t142824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176272_ok]
  decide +kernel
def t142823 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142823_ok : checkTreeNode 12 85 12 [1,5,0,10,8,4,0,3,0,7,2] [11] [] t142823 = true := by
  decide +kernel
def t142822 : CertTree := (.advance 4 6 t176271)
theorem t142822_ok : checkTreeNode 12 85 12 [1,5,10,0,8,4,0,3,11,7,2] [] [] t142822 = true := by
  dsimp only [t142822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176271_ok]
  decide +kernel
def t142821 : CertTree := (.conflictDup 1 3 5 7)
theorem t142821_ok : checkTreeNode 12 85 12 [1,5,10,0,8,4,11,3,0,7,2] [] [] t142821 = true := by
  decide +kernel
def t142820 : CertTree := (.advance 4 6 t176270)
theorem t142820_ok : checkTreeNode 12 85 12 [1,5,10,11,8,4,0,3,0,7,2] [] [] t142820 = true := by
  dsimp only [t142820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176270_ok]
  decide +kernel
def t142819 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142819_ok : checkTreeNode 12 85 12 [1,5,10,0,8,4,0,3,0,7,2] [11] [] t142819 = true := by
  decide +kernel
def t142818 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t142818_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,11,3,10,7,2] [] [] t142818 = true := by
  decide +kernel
def t142817 : CertTree := (.conflictDup 3 5 8 11)
theorem t142817_ok : checkTreeNode 12 85 12 [1,5,0,8,11,4,0,3,10,7,2] [] [] t142817 = true := by
  decide +kernel
def t142816 : CertTree := (.conflictDup 2 4 8 11)
theorem t142816_ok : checkTreeNode 12 85 12 [1,5,11,8,0,4,0,3,10,7,2] [] [] t142816 = true := by
  decide +kernel
def t142815 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142815_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,0,3,10,7,2] [11] [] t142815 = true := by
  decide +kernel
def t142814 : CertTree := (.conflictDup 5 7 7 9)
theorem t142814_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,10,3,11,7,2] [] [] t142814 = true := by
  decide +kernel
def t142813 : CertTree := (.branch false t176267 [(2,t176268),(8,t176269)])
theorem t142813_ok : checkTreeNode 12 85 12 [1,5,0,8,11,4,10,3,0,7,2] [] [] t142813 = true := by
  dsimp only [t142813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176267_ok,t176268_ok,t176269_ok]
  decide +kernel
def t142812 : CertTree := (.conflictDup 0 3 5 8)
theorem t142812_ok : checkTreeNode 12 85 12 [1,5,11,8,0,4,10,3,0,7,2] [] [] t142812 = true := by
  decide +kernel
def t142811 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142811_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,10,3,0,7,2] [11] [] t142811 = true := by
  decide +kernel
def t142810 : CertTree := (.conflictDup 3 5 8 10)
theorem t142810_ok : checkTreeNode 12 85 12 [1,5,0,8,10,4,0,3,11,7,2] [] [] t142810 = true := by
  decide +kernel
def t142809 : CertTree := (.conflictDup 4 6 6 8)
theorem t142809_ok : checkTreeNode 12 85 12 [1,5,0,8,10,4,11,3,0,7,2] [] [] t142809 = true := by
  decide +kernel
def t142808 : CertTree := (.branch false t176264 [(6,t176265),(8,t176266)])
theorem t142808_ok : checkTreeNode 12 85 12 [1,5,11,8,10,4,0,3,0,7,2] [] [] t142808 = true := by
  dsimp only [t142808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176264_ok,t176265_ok,t176266_ok]
  decide +kernel
def t142807 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142807_ok : checkTreeNode 12 85 12 [1,5,0,8,10,4,0,3,0,7,2] [11] [] t142807 = true := by
  decide +kernel
def t142806 : CertTree := (.conflictDup 2 4 8 10)
theorem t142806_ok : checkTreeNode 12 85 12 [1,5,10,8,0,4,0,3,11,7,2] [] [] t142806 = true := by
  decide +kernel
def t142805 : CertTree := (.conflictDup 2 4 5 8)
theorem t142805_ok : checkTreeNode 12 85 12 [1,5,10,8,0,4,11,3,0,7,2] [] [] t142805 = true := by
  decide +kernel
def t142804 : CertTree := (.conflictDup 1 3 4 6)
theorem t142804_ok : checkTreeNode 12 85 12 [1,5,10,8,11,4,0,3,0,7,2] [] [] t142804 = true := by
  decide +kernel
def t142803 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142803_ok : checkTreeNode 12 85 12 [1,5,10,8,0,4,0,3,0,7,2] [11] [] t142803 = true := by
  decide +kernel
def t142802 : CertTree := (.conflictDup 2 4 8 10)
theorem t142802_ok : checkTreeNode 12 85 12 [1,5,8,10,0,4,0,3,11,7,2] [] [] t142802 = true := by
  decide +kernel
def t142801 : CertTree := (.conflictDup 0 3 6 8)
theorem t142801_ok : checkTreeNode 12 85 12 [1,5,8,10,0,4,11,3,0,7,2] [] [] t142801 = true := by
  decide +kernel
def t142800 : CertTree := (.branch false t176261 [(6,t176262),(8,t176263)])
theorem t142800_ok : checkTreeNode 12 85 12 [1,5,8,10,11,4,0,3,0,7,2] [] [] t142800 = true := by
  dsimp only [t142800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176261_ok,t176262_ok,t176263_ok]
  decide +kernel
def t142799 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142799_ok : checkTreeNode 12 85 12 [1,5,8,10,0,4,0,3,0,7,2] [11] [] t142799 = true := by
  decide +kernel
def t103909 : CertTree := (.branch false t143102 [(2,t143103),(6,t143104),(8,t143105)])
theorem t103909_ok : checkTreeNode 12 85 11 [1,9,0,5,7,8,0,3,0,4,2] [] [] t103909 = true := by
  dsimp only [t103909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143102_ok,t143103_ok,t143104_ok,t143105_ok]
  decide +kernel
def t103908 : CertTree := (.dual 5 [(1,p 0x13346314318824318818c2),(1,p 0x1134631418c6)] [])
theorem t103908_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,0,3,10,4,2] [] [] t103908 = true := by
  decide +kernel
def t103907 : CertTree := (.branch false t143098 [(2,t143099),(5,t143100),(8,t143101)])
theorem t103907_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,10,3,0,4,2] [] [] t103907 = true := by
  dsimp only [t103907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143098_ok,t143099_ok,t143100_ok,t143101_ok]
  decide +kernel
def t103906 : CertTree := (.branch false t143094 [(2,t143095),(6,t143096),(8,t143097)])
theorem t103906_ok : checkTreeNode 12 85 11 [1,8,0,5,7,10,0,3,0,4,2] [] [] t103906 = true := by
  dsimp only [t103906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143094_ok,t143095_ok,t143096_ok,t143097_ok]
  decide +kernel
def t103905 : CertTree := (.branch false t143090 [(5,t143091),(6,t143092),(8,t143093)])
theorem t103905_ok : checkTreeNode 12 85 11 [1,8,10,5,7,0,0,3,0,4,2] [] [] t103905 = true := by
  dsimp only [t103905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143090_ok,t143091_ok,t143092_ok,t143093_ok]
  decide +kernel
def t103904 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103904_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,0,3,0,4,2] [10] [] t103904 = true := by
  decide +kernel
def t103903 : CertTree := (.conflictDup 5 7 7 10)
theorem t103903_ok : checkTreeNode 12 85 11 [1,0,7,5,0,9,8,3,10,4,2] [] [] t103903 = true := by
  decide +kernel
def t103902 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e2526162882),(527,p 0x2e5a502d27162082)] [])
theorem t103902_ok : checkTreeNode 12 85 11 [1,0,7,5,10,9,8,3,0,4,2] [] [] t103902 = true := by
  decide +kernel
def t103901 : CertTree := (.conflictDup 0 2 6 8)
theorem t103901_ok : checkTreeNode 12 85 11 [1,10,7,5,0,9,8,3,0,4,2] [] [] t103901 = true := by
  decide +kernel
def t103900 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103900_ok : checkTreeNode 12 85 11 [1,0,7,5,0,9,8,3,0,4,2] [10] [] t103900 = true := by
  decide +kernel
def t103899 : CertTree := (.branch false t143086 [(4,t143087),(6,t143088),(8,t143089)])
theorem t103899_ok : checkTreeNode 12 85 11 [1,9,7,5,0,8,0,3,0,4,2] [] [] t103899 = true := by
  dsimp only [t103899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143086_ok,t143087_ok,t143088_ok,t143089_ok]
  decide +kernel
def t103898 : CertTree := (.conflictDup 0 3 8 11)
theorem t103898_ok : checkTreeNode 12 85 11 [1,8,7,5,0,0,0,3,10,4,2] [] [] t103898 = true := by
  decide +kernel
def t103897 : CertTree := (.branch false t143082 [(4,t143083),(5,t143084),(8,t143085)])
theorem t103897_ok : checkTreeNode 12 85 11 [1,8,7,5,0,0,10,3,0,4,2] [] [] t103897 = true := by
  dsimp only [t103897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143082_ok,t143083_ok,t143084_ok,t143085_ok]
  decide +kernel
def t103896 : CertTree := (.branch false t143078 [(4,t143079),(6,t143080),(8,t143081)])
theorem t103896_ok : checkTreeNode 12 85 11 [1,8,7,5,0,10,0,3,0,4,2] [] [] t103896 = true := by
  dsimp only [t103896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143078_ok,t143079_ok,t143080_ok,t143081_ok]
  decide +kernel
def t103895 : CertTree := (.conflictDup 1 3 3 5)
theorem t103895_ok : checkTreeNode 12 85 11 [1,8,7,5,10,0,0,3,0,4,2] [] [] t103895 = true := by
  decide +kernel
def t103894 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t103894_ok : checkTreeNode 12 85 11 [1,8,7,5,0,0,0,3,0,4,2] [10] [] t103894 = true := by
  decide +kernel
def t103893 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t103893_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,9,3,10,4,2] [] [] t103893 = true := by
  decide +kernel
def t103892 : CertTree := (.branch false t143074 [(2,t143075),(4,t143076),(8,t143077)])
theorem t103892_ok : checkTreeNode 12 85 11 [1,7,0,5,0,10,9,3,0,4,2] [] [] t103892 = true := by
  dsimp only [t103892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143074_ok,t143075_ok,t143076_ok,t143077_ok]
  decide +kernel
def t103891 : CertTree := (.branch false t143070 [(2,t143071),(5,t143072),(8,t143073)])
theorem t103891_ok : checkTreeNode 12 85 11 [1,7,0,5,10,0,9,3,0,4,2] [] [] t103891 = true := by
  dsimp only [t103891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143070_ok,t143071_ok,t143072_ok,t143073_ok]
  decide +kernel
def t103890 : CertTree := (.branch false t143066 [(4,t143067),(5,t143068),(8,t143069)])
theorem t103890_ok : checkTreeNode 12 85 11 [1,7,10,5,0,0,9,3,0,4,2] [] [] t103890 = true := by
  dsimp only [t103890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143066_ok,t143067_ok,t143068_ok,t143069_ok]
  decide +kernel
def t103889 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103889_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,9,3,0,4,2] [10] [] t103889 = true := by
  decide +kernel
def t103888 : CertTree := (.branch false t143062 [(2,t143063),(4,t143064),(6,t143065)])
theorem t103888_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,0,3,10,4,2] [] [] t103888 = true := by
  dsimp only [t103888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143062_ok,t143063_ok,t143064_ok,t143065_ok]
  decide +kernel
def t103887 : CertTree := (.branch false t143058 [(2,t143059),(4,t143060),(8,t143061)])
theorem t103887_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,10,3,0,4,2] [] [] t103887 = true := by
  dsimp only [t103887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143058_ok,t143059_ok,t143060_ok,t143061_ok]
  decide +kernel
def t103886 : CertTree := (.branch false t143054 [(2,t143055),(6,t143056),(8,t143057)])
theorem t103886_ok : checkTreeNode 12 85 11 [1,7,0,5,10,9,0,3,0,4,2] [] [] t103886 = true := by
  dsimp only [t103886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143054_ok,t143055_ok,t143056_ok,t143057_ok]
  decide +kernel
def t103885 : CertTree := (.branch false t143050 [(4,t143051),(6,t143052),(8,t143053)])
theorem t103885_ok : checkTreeNode 12 85 11 [1,7,10,5,0,9,0,3,0,4,2] [] [] t103885 = true := by
  dsimp only [t103885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143050_ok,t143051_ok,t143052_ok,t143053_ok]
  decide +kernel
def t103884 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103884_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,0,3,0,4,2] [10] [] t103884 = true := by
  decide +kernel
def t103883 : CertTree := (.conflictDup 3 5 8 10)
theorem t103883_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,0,3,10,4,2] [] [] t103883 = true := by
  decide +kernel
def t103882 : CertTree := (.branch false t143046 [(2,t143047),(5,t143048),(8,t143049)])
theorem t103882_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,10,3,0,4,2] [] [] t103882 = true := by
  dsimp only [t103882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143046_ok,t143047_ok,t143048_ok,t143049_ok]
  decide +kernel
def t103881 : CertTree := (.branch false t143042 [(2,t143043),(6,t143044),(8,t143045)])
theorem t103881_ok : checkTreeNode 12 85 11 [1,7,0,5,9,10,0,3,0,4,2] [] [] t103881 = true := by
  dsimp only [t103881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143042_ok,t143043_ok,t143044_ok,t143045_ok]
  decide +kernel
def t103880 : CertTree := (.branch false t143038 [(5,t143039),(6,t143040),(8,t143041)])
theorem t103880_ok : checkTreeNode 12 85 11 [1,7,10,5,9,0,0,3,0,4,2] [] [] t103880 = true := by
  dsimp only [t103880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143038_ok,t143039_ok,t143040_ok,t143041_ok]
  decide +kernel
def t103879 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103879_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,0,3,0,4,2] [10] [] t103879 = true := by
  decide +kernel
def t103878 : CertTree := (.conflictDup 1 3 8 11)
theorem t103878_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,0,3,10,4,2] [] [] t103878 = true := by
  decide +kernel
def t103877 : CertTree := (.branch false t143034 [(4,t143035),(5,t143036),(8,t143037)])
theorem t103877_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,10,3,0,4,2] [] [] t103877 = true := by
  dsimp only [t103877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143034_ok,t143035_ok,t143036_ok,t143037_ok]
  decide +kernel
def t103876 : CertTree := (.branch false t143030 [(4,t143031),(6,t143032),(8,t143033)])
theorem t103876_ok : checkTreeNode 12 85 11 [1,7,9,5,0,10,0,3,0,4,2] [] [] t103876 = true := by
  dsimp only [t103876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143030_ok,t143031_ok,t143032_ok,t143033_ok]
  decide +kernel
def t103875 : CertTree := (.branch false t143026 [(5,t143027),(6,t143028),(8,t143029)])
theorem t103875_ok : checkTreeNode 12 85 11 [1,7,9,5,10,0,0,3,0,4,2] [] [] t103875 = true := by
  dsimp only [t103875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143026_ok,t143027_ok,t143028_ok,t143029_ok]
  decide +kernel
def t103874 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t103874_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,0,3,0,4,2] [10] [] t103874 = true := by
  decide +kernel
def t103702 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t103702_ok : checkTreeNode 12 85 11 [1,5,0,0,0,4,8,3,10,7,2] [] [] t103702 = true := by
  decide +kernel
def t103701 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t103701_ok : checkTreeNode 12 85 11 [1,5,0,0,10,4,8,3,0,7,2] [] [] t103701 = true := by
  decide +kernel
def t103700 : CertTree := (.advance 6 8 t142835)
theorem t103700_ok : checkTreeNode 12 85 11 [1,5,0,10,0,4,8,3,0,7,2] [] [] t103700 = true := by
  dsimp only [t103700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142835_ok]
  decide +kernel
def t103699 : CertTree := (.conflictDup 1 3 5 8)
theorem t103699_ok : checkTreeNode 12 85 11 [1,5,10,0,0,4,8,3,0,7,2] [] [] t103699 = true := by
  decide +kernel
def t103698 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t103698_ok : checkTreeNode 12 85 11 [1,5,0,0,0,4,8,3,0,7,2] [10] [] t103698 = true := by
  decide +kernel
def t103697 : CertTree := (.branch false t142831 [(2,t142832),(3,t142833),(6,t142834)])
theorem t103697_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,0,3,10,7,2] [] [] t103697 = true := by
  dsimp only [t103697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142831_ok,t142832_ok,t142833_ok,t142834_ok]
  decide +kernel
def t103696 : CertTree := (.branch false t142827 [(2,t142828),(3,t142829),(8,t142830)])
theorem t103696_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,10,3,0,7,2] [] [] t103696 = true := by
  dsimp only [t103696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142827_ok,t142828_ok,t142829_ok,t142830_ok]
  decide +kernel
def t103695 : CertTree := (.branch false t142823 [(2,t142824),(6,t142825),(8,t142826)])
theorem t103695_ok : checkTreeNode 12 85 11 [1,5,0,10,8,4,0,3,0,7,2] [] [] t103695 = true := by
  dsimp only [t103695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142823_ok,t142824_ok,t142825_ok,t142826_ok]
  decide +kernel
def t103694 : CertTree := (.branch false t142819 [(3,t142820),(6,t142821),(8,t142822)])
theorem t103694_ok : checkTreeNode 12 85 11 [1,5,10,0,8,4,0,3,0,7,2] [] [] t103694 = true := by
  dsimp only [t103694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142819_ok,t142820_ok,t142821_ok,t142822_ok]
  decide +kernel
def t103693 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103693_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,0,3,0,7,2] [10] [] t103693 = true := by
  decide +kernel
def t103692 : CertTree := (.branch false t142815 [(2,t142816),(4,t142817),(6,t142818)])
theorem t103692_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,0,3,10,7,2] [] [] t103692 = true := by
  dsimp only [t103692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142815_ok,t142816_ok,t142817_ok,t142818_ok]
  decide +kernel
def t103691 : CertTree := (.branch false t142811 [(2,t142812),(4,t142813),(8,t142814)])
theorem t103691_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,10,3,0,7,2] [] [] t103691 = true := by
  dsimp only [t103691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142811_ok,t142812_ok,t142813_ok,t142814_ok]
  decide +kernel
def t103690 : CertTree := (.branch false t142807 [(2,t142808),(6,t142809),(8,t142810)])
theorem t103690_ok : checkTreeNode 12 85 11 [1,5,0,8,10,4,0,3,0,7,2] [] [] t103690 = true := by
  dsimp only [t103690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142807_ok,t142808_ok,t142809_ok,t142810_ok]
  decide +kernel
def t103689 : CertTree := (.branch false t142803 [(4,t142804),(6,t142805),(8,t142806)])
theorem t103689_ok : checkTreeNode 12 85 11 [1,5,10,8,0,4,0,3,0,7,2] [] [] t103689 = true := by
  dsimp only [t103689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142803_ok,t142804_ok,t142805_ok,t142806_ok]
  decide +kernel
def t103688 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103688_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,0,3,0,7,2] [10] [] t103688 = true := by
  decide +kernel
def t103687 : CertTree := (.conflictDup 1 3 7 9)
theorem t103687_ok : checkTreeNode 12 85 11 [1,5,8,0,0,4,0,3,10,7,2] [] [] t103687 = true := by
  decide +kernel
def t103686 : CertTree := (.conflictDup 1 3 6 8)
theorem t103686_ok : checkTreeNode 12 85 11 [1,5,8,0,0,4,10,3,0,7,2] [] [] t103686 = true := by
  decide +kernel
def t103685 : CertTree := (.conflictDup 0 3 4 6)
theorem t103685_ok : checkTreeNode 12 85 11 [1,5,8,0,10,4,0,3,0,7,2] [] [] t103685 = true := by
  decide +kernel
def t103684 : CertTree := (.branch false t142799 [(4,t142800),(6,t142801),(8,t142802)])
theorem t103684_ok : checkTreeNode 12 85 11 [1,5,8,10,0,4,0,3,0,7,2] [] [] t103684 = true := by
  dsimp only [t103684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142799_ok,t142800_ok,t142801_ok,t142802_ok]
  decide +kernel
def t103683 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103683_ok : checkTreeNode 12 85 11 [1,5,8,0,0,4,0,3,0,7,2] [10] [] t103683 = true := by
  decide +kernel
def t65993 : CertTree := (.conflictDup 4 6 8 11)
theorem t65993_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,0,3,9,4,2] [] [] t65993 = true := by
  decide +kernel
def t65992 : CertTree := (.conflictDup 3 5 6 8)
theorem t65992_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,9,3,0,4,2] [] [] t65992 = true := by
  decide +kernel
def t65991 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t65991_ok : checkTreeNode 12 85 10 [1,0,9,5,7,8,0,3,0,4,2] [] [] t65991 = true := by
  decide +kernel
def t65990 : CertTree := (.advance 0 2 t103909)
theorem t65990_ok : checkTreeNode 12 85 10 [1,9,0,5,7,8,0,3,0,4,2] [] [] t65990 = true := by
  dsimp only [t65990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103909_ok]
  decide +kernel
def t65989 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65989_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,0,3,0,4,2] [9] [] t65989 = true := by
  decide +kernel
def t65988 : CertTree := (.branch false t103904 [(2,t103905),(5,t103906),(6,t103907),(8,t103908)])
theorem t65988_ok : checkTreeNode 12 85 10 [1,8,0,5,7,0,0,3,0,4,2] [] [] t65988 = true := by
  dsimp only [t65988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103904_ok,t103905_ok,t103906_ok,t103907_ok,t103908_ok]
  decide +kernel
def t65987 : CertTree := (.conflictDup 2 4 7 9)
theorem t65987_ok : checkTreeNode 12 85 10 [1,0,7,5,0,0,8,3,9,4,2] [] [] t65987 = true := by
  decide +kernel
def t65986 : CertTree := (.branch false t103900 [(1,t103901),(4,t103902),(8,t103903)])
theorem t65986_ok : checkTreeNode 12 85 10 [1,0,7,5,0,9,8,3,0,4,2] [] [] t65986 = true := by
  dsimp only [t65986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103900_ok,t103901_ok,t103902_ok,t103903_ok]
  decide +kernel
def t65985 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x5cb4a05a4e448314318818c3162882),(556,p 0xa1082)] [])
theorem t65985_ok : checkTreeNode 12 85 10 [1,0,7,5,9,0,8,3,0,4,2] [] [] t65985 = true := by
  decide +kernel
def t65984 : CertTree := (.dual 10003 [(1429,p 0x172d281293913452902946),(4285,p 0x1a294a)] [])
theorem t65984_ok : checkTreeNode 12 85 10 [1,9,7,5,0,0,8,3,0,4,2] [] [] t65984 = true := by
  decide +kernel
def t65983 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65983_ok : checkTreeNode 12 85 10 [1,0,7,5,0,0,8,3,0,4,2] [9] [] t65983 = true := by
  decide +kernel
def t65982 : CertTree := (.conflictDup 2 4 7 9)
theorem t65982_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,0,3,9,4,2] [] [] t65982 = true := by
  decide +kernel
def t65981 : CertTree := (.conflictDup 2 4 6 8)
theorem t65981_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,9,3,0,4,2] [] [] t65981 = true := by
  decide +kernel
def t65980 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t65980_ok : checkTreeNode 12 85 10 [1,0,7,5,9,8,0,3,0,4,2] [] [] t65980 = true := by
  decide +kernel
def t65979 : CertTree := (.advance 0 2 t103899)
theorem t65979_ok : checkTreeNode 12 85 10 [1,9,7,5,0,8,0,3,0,4,2] [] [] t65979 = true := by
  dsimp only [t65979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103899_ok]
  decide +kernel
def t65978 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65978_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,0,3,0,4,2] [9] [] t65978 = true := by
  decide +kernel
def t65977 : CertTree := (.branch false t103894 [(4,t103895),(5,t103896),(6,t103897),(8,t103898)])
theorem t65977_ok : checkTreeNode 12 85 10 [1,8,7,5,0,0,0,3,0,4,2] [] [] t65977 = true := by
  dsimp only [t65977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103894_ok,t103895_ok,t103896_ok,t103897_ok,t103898_ok]
  decide +kernel
def t65976 : CertTree := (.dual 9999 [(526,p 0x2e89a31482c418820c2),(1053,p 0x2269a294824318818c2),(2105,p 0x44d2c529018c6)] [])
theorem t65976_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,0,3,9,4,2] [] [] t65976 = true := by
  decide +kernel
def t65975 : CertTree := (.branch false t103889 [(2,t103890),(4,t103891),(5,t103892),(8,t103893)])
theorem t65975_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,9,3,0,4,2] [] [] t65975 = true := by
  dsimp only [t65975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103889_ok,t103890_ok,t103891_ok,t103892_ok,t103893_ok]
  decide +kernel
def t65974 : CertTree := (.branch false t103884 [(2,t103885),(4,t103886),(6,t103887),(8,t103888)])
theorem t65974_ok : checkTreeNode 12 85 10 [1,7,0,5,0,9,0,3,0,4,2] [] [] t65974 = true := by
  dsimp only [t65974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103884_ok,t103885_ok,t103886_ok,t103887_ok,t103888_ok]
  decide +kernel
def t65973 : CertTree := (.branch false t103879 [(2,t103880),(5,t103881),(6,t103882),(8,t103883)])
theorem t65973_ok : checkTreeNode 12 85 10 [1,7,0,5,9,0,0,3,0,4,2] [] [] t65973 = true := by
  dsimp only [t65973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103879_ok,t103880_ok,t103881_ok,t103882_ok,t103883_ok]
  decide +kernel
def t65972 : CertTree := (.branch false t103874 [(4,t103875),(5,t103876),(6,t103877),(8,t103878)])
theorem t65972_ok : checkTreeNode 12 85 10 [1,7,9,5,0,0,0,3,0,4,2] [] [] t65972 = true := by
  dsimp only [t65972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103874_ok,t103875_ok,t103876_ok,t103877_ok,t103878_ok]
  decide +kernel
def t65971 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t65971_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,0,3,0,4,2] [9] [] t65971 = true := by
  decide +kernel
def t65788 : CertTree := (.branch false t103698 [(2,t103699),(3,t103700),(4,t103701),(8,t103702)])
theorem t65788_ok : checkTreeNode 12 85 10 [1,5,0,0,0,4,8,3,0,7,2] [] [] t65788 = true := by
  dsimp only [t65788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103698_ok,t103699_ok,t103700_ok,t103701_ok,t103702_ok]
  decide +kernel
def t65787 : CertTree := (.branch false t103693 [(2,t103694),(3,t103695),(6,t103696),(8,t103697)])
theorem t65787_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,3,0,7,2] [] [] t65787 = true := by
  dsimp only [t65787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103693_ok,t103694_ok,t103695_ok,t103696_ok,t103697_ok]
  decide +kernel
def t65786 : CertTree := (.branch false t103688 [(2,t103689),(4,t103690),(6,t103691),(8,t103692)])
theorem t65786_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,3,0,7,2] [] [] t65786 = true := by
  dsimp only [t65786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103688_ok,t103689_ok,t103690_ok,t103691_ok,t103692_ok]
  decide +kernel
def t65785 : CertTree := (.branch false t103683 [(3,t103684),(4,t103685),(6,t103686),(8,t103687)])
theorem t65785_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,0,3,0,7,2] [] [] t65785 = true := by
  dsimp only [t65785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103683_ok,t103684_ok,t103685_ok,t103686_ok,t103687_ok]
  decide +kernel
def t35430 : CertTree := (.conflictDup 3 5 8 10)
theorem t35430_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,0,3,8,4,2] [] [] t35430 = true := by
  decide +kernel
def t35429 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t35429_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,8,3,0,4,2] [] [] t35429 = true := by
  decide +kernel
def t35428 : CertTree := (.branch false t65989 [(1,t65990),(2,t65991),(6,t65992),(8,t65993)])
theorem t35428_ok : checkTreeNode 12 85 9 [1,0,0,5,7,8,0,3,0,4,2] [] [] t35428 = true := by
  dsimp only [t35428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65989_ok,t65990_ok,t65991_ok,t65992_ok,t65993_ok]
  decide +kernel
def t35427 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35427_ok : checkTreeNode 12 85 9 [1,0,8,5,7,0,0,3,0,4,2] [] [] t35427 = true := by
  decide +kernel
def t35426 : CertTree := (.advance 0 2 t65988)
theorem t35426_ok : checkTreeNode 12 85 9 [1,8,0,5,7,0,0,3,0,4,2] [] [] t35426 = true := by
  dsimp only [t35426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65988_ok]
  decide +kernel
def t35425 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t35425_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,0,3,0,4,2] [8] [] t35425 = true := by
  decide +kernel
def t35424 : CertTree := (.conflictDup 2 4 8 10)
theorem t35424_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,0,3,8,4,2] [] [] t35424 = true := by
  decide +kernel
def t35423 : CertTree := (.branch false t65983 [(1,t65984),(4,t65985),(5,t65986),(8,t65987)])
theorem t35423_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,8,3,0,4,2] [] [] t35423 = true := by
  dsimp only [t35423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65983_ok,t65984_ok,t65985_ok,t65986_ok,t65987_ok]
  decide +kernel
def t35422 : CertTree := (.branch false t65978 [(1,t65979),(4,t65980),(6,t65981),(8,t65982)])
theorem t35422_ok : checkTreeNode 12 85 9 [1,0,7,5,0,8,0,3,0,4,2] [] [] t35422 = true := by
  dsimp only [t35422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65978_ok,t65979_ok,t65980_ok,t65981_ok,t65982_ok]
  decide +kernel
def t35421 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35421_ok : checkTreeNode 12 85 9 [1,0,7,5,8,0,0,3,0,4,2] [] [] t35421 = true := by
  decide +kernel
def t35420 : CertTree := (.advance 0 2 t65977)
theorem t35420_ok : checkTreeNode 12 85 9 [1,8,7,5,0,0,0,3,0,4,2] [] [] t35420 = true := by
  dsimp only [t35420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65977_ok]
  decide +kernel
def t35419 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35419_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,0,3,0,4,2] [8] [] t35419 = true := by
  decide +kernel
def t35418 : CertTree := (.branch false t65971 [(2,t65972),(4,t65973),(5,t65974),(6,t65975),(8,t65976)])
theorem t35418_ok : checkTreeNode 12 85 9 [1,7,0,5,0,0,0,3,0,4,2] [] [] t35418 = true := by
  dsimp only [t35418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65971_ok,t65972_ok,t65973_ok,t65974_ok,t65975_ok,t65976_ok]
  decide +kernel
def t35319 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t35319_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,3,8,7,2] [] [] t35319 = true := by
  decide +kernel
def t35318 : CertTree := (.advance 9 11 t65788)
theorem t35318_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,8,3,0,7,2] [] [] t35318 = true := by
  dsimp only [t35318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65788_ok]
  decide +kernel
def t35317 : CertTree := (.advance 9 11 t65787)
theorem t35317_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,0,3,0,7,2] [] [] t35317 = true := by
  dsimp only [t35317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65787_ok]
  decide +kernel
def t35316 : CertTree := (.advance 9 11 t65786)
theorem t35316_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,0,3,0,7,2] [] [] t35316 = true := by
  dsimp only [t35316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65786_ok]
  decide +kernel
def t35315 : CertTree := (.advance 9 11 t65785)
theorem t35315_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,0,3,0,7,2] [] [] t35315 = true := by
  dsimp only [t35315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65785_ok]
  decide +kernel
def t35314 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t35314_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,3,0,7,2] [8] [] t35314 = true := by
  decide +kernel
def t17936 : CertTree := (.branch false t35425 [(1,t35426),(2,t35427),(5,t35428),(6,t35429),(8,t35430)])
theorem t17936_ok : checkTreeNode 12 85 8 [1,0,0,5,7,0,0,3,0,4,2] [] [] t17936 = true := by
  dsimp only [t17936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35425_ok,t35426_ok,t35427_ok,t35428_ok,t35429_ok,t35430_ok]
  decide +kernel
def t17935 : CertTree := (.branch false t35419 [(1,t35420),(4,t35421),(5,t35422),(6,t35423),(8,t35424)])
theorem t17935_ok : checkTreeNode 12 85 8 [1,0,7,5,0,0,0,3,0,4,2] [] [] t17935 = true := by
  dsimp only [t17935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35419_ok,t35420_ok,t35421_ok,t35422_ok,t35423_ok,t35424_ok]
  decide +kernel
def t17934 : CertTree := (.advance 0 2 t35418)
theorem t17934_ok : checkTreeNode 12 85 8 [1,7,0,5,0,0,0,3,0,4,2] [] [] t17934 = true := by
  dsimp only [t17934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35418_ok]
  decide +kernel
def t17933 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t17933_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,0,3,0,4,2] [7] [] t17933 = true := by
  decide +kernel
def t17874 : CertTree := (.branch false t35314 [(2,t35315),(3,t35316),(4,t35317),(6,t35318),(8,t35319)])
theorem t17874_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,3,0,7,2] [] [] t17874 = true := by
  dsimp only [t17874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35314_ok,t35315_ok,t35316_ok,t35317_ok,t35318_ok,t35319_ok]
  decide +kernel
end Pure12L85
