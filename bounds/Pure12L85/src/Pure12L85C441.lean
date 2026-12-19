import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186690 : CertTree := (.conflictDup 3 6 6 9)
theorem t186690_ok : checkTreeNode 12 85 14 [1,2,0,10,9,6,8,13,4,7,5] [] [] t186690 = true := by
  decide +kernel
def t186689 : CertTree := (.conflictDup 0 3 8 11)
theorem t186689_ok : checkTreeNode 12 85 14 [1,2,13,10,9,6,8,0,4,7,5] [] [] t186689 = true := by
  decide +kernel
def t186688 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186688_ok : checkTreeNode 12 85 14 [1,2,0,10,9,6,8,0,4,7,5] [13] [] t186688 = true := by
  decide +kernel
def t186687 : CertTree := (.conflictDup 3 6 7 10)
theorem t186687_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,9,13,4,7,5] [] [] t186687 = true := by
  decide +kernel
def t186686 : CertTree := (.conflictDup 0 3 8 11)
theorem t186686_ok : checkTreeNode 12 85 14 [1,2,13,10,8,6,9,0,4,7,5] [] [] t186686 = true := by
  decide +kernel
def t186685 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186685_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,9,0,4,7,5] [13] [] t186685 = true := by
  decide +kernel
def t186684 : CertTree := (.conflictDup 3 6 6 8)
theorem t186684_ok : checkTreeNode 12 85 14 [1,2,0,8,9,6,13,10,4,7,5] [] [] t186684 = true := by
  decide +kernel
def t186683 : CertTree := (.conflictDup 0 3 8 11)
theorem t186683_ok : checkTreeNode 12 85 14 [1,2,13,8,9,6,0,10,4,7,5] [] [] t186683 = true := by
  decide +kernel
def t186682 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186682_ok : checkTreeNode 12 85 14 [1,2,0,8,9,6,0,10,4,7,5] [13] [] t186682 = true := by
  decide +kernel
def t157891 : CertTree := (.branch false t186688 [(2,t186689),(7,t186690)])
theorem t157891_ok : checkTreeNode 12 85 13 [1,2,0,10,9,6,8,0,4,7,5] [] [] t157891 = true := by
  dsimp only [t157891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186688_ok,t186689_ok,t186690_ok]
  decide +kernel
def t157890 : CertTree := (.branch false t186685 [(2,t186686),(7,t186687)])
theorem t157890_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,9,0,4,7,5] [] [] t157890 = true := by
  dsimp only [t157890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186685_ok,t186686_ok,t186687_ok]
  decide +kernel
def t157889 : CertTree := (.branch false t186682 [(2,t186683),(6,t186684)])
theorem t157889_ok : checkTreeNode 12 85 13 [1,2,0,8,9,6,0,10,4,7,5] [] [] t157889 = true := by
  dsimp only [t157889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186682_ok,t186683_ok,t186684_ok]
  decide +kernel
def t118052 : CertTree := (.advance 9 11 t157891)
theorem t118052_ok : checkTreeNode 12 85 12 [1,2,0,10,9,6,8,0,4,7,5] [] [] t118052 = true := by
  dsimp only [t118052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157891_ok]
  decide +kernel
def t118051 : CertTree := (.advance 9 11 t157890)
theorem t118051_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,9,0,4,7,5] [] [] t118051 = true := by
  dsimp only [t118051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157890_ok]
  decide +kernel
def t118050 : CertTree := (.advance 9 11 t157889)
theorem t118050_ok : checkTreeNode 12 85 12 [1,2,0,8,9,6,0,10,4,7,5] [] [] t118050 = true := by
  dsimp only [t118050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157889_ok]
  decide +kernel
def t80561 : CertTree := (.conflictDup 5 7 7 9)
theorem t80561_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,8,10,4,7,5] [] [] t80561 = true := by
  decide +kernel
def t80560 : CertTree := (.advance 8 10 t118052)
theorem t80560_ok : checkTreeNode 12 85 11 [1,2,0,10,9,6,8,0,4,7,5] [] [] t80560 = true := by
  dsimp only [t80560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118052_ok]
  decide +kernel
def t80559 : CertTree := (.conflictDup 1 3 9 11)
theorem t80559_ok : checkTreeNode 12 85 11 [1,2,10,0,9,6,8,0,4,7,5] [] [] t80559 = true := by
  decide +kernel
def t80558 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80558_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,8,0,4,7,5] [10] [] t80558 = true := by
  decide +kernel
def t80557 : CertTree := (.conflictDup 5 7 7 9)
theorem t80557_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,8,10,4,7,5] [] [] t80557 = true := by
  decide +kernel
def t80556 : CertTree := (.conflictDup 4 6 8 11)
theorem t80556_ok : checkTreeNode 12 85 11 [1,2,0,9,10,6,8,0,4,7,5] [] [] t80556 = true := by
  decide +kernel
def t80555 : CertTree := (.conflictDup 1 3 9 11)
theorem t80555_ok : checkTreeNode 12 85 11 [1,2,10,9,0,6,8,0,4,7,5] [] [] t80555 = true := by
  decide +kernel
def t80554 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80554_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,8,0,4,7,5] [10] [] t80554 = true := by
  decide +kernel
def t80553 : CertTree := (.conflictDup 4 6 7 9)
theorem t80553_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,9,10,4,7,5] [] [] t80553 = true := by
  decide +kernel
def t80552 : CertTree := (.advance 8 10 t118051)
theorem t80552_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,9,0,4,7,5] [] [] t80552 = true := by
  dsimp only [t80552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118051_ok]
  decide +kernel
def t80551 : CertTree := (.conflictDup 1 3 9 11)
theorem t80551_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,9,0,4,7,5] [] [] t80551 = true := by
  decide +kernel
def t80550 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80550_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,9,0,4,7,5] [10] [] t80550 = true := by
  decide +kernel
def t80549 : CertTree := (.conflictDup 4 6 7 9)
theorem t80549_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,10,4,7,5] [] [] t80549 = true := by
  decide +kernel
def t80548 : CertTree := (.conflictDup 5 7 8 11)
theorem t80548_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,10,0,4,7,5] [] [] t80548 = true := by
  decide +kernel
def t80547 : CertTree := (.conflictDup 1 3 9 11)
theorem t80547_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,0,0,4,7,5] [] [] t80547 = true := by
  decide +kernel
def t80546 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80546_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,0,4,7,5] [10] [] t80546 = true := by
  decide +kernel
def t80545 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80545_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,10,4,7,5] [] [] t80545 = true := by
  decide +kernel
def t80544 : CertTree := (.conflictDup 4 6 8 11)
theorem t80544_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,9,0,4,7,5] [] [] t80544 = true := by
  decide +kernel
def t80543 : CertTree := (.conflictDup 1 3 9 11)
theorem t80543_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,9,0,4,7,5] [] [] t80543 = true := by
  decide +kernel
def t80542 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80542_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,0,4,7,5] [10] [] t80542 = true := by
  decide +kernel
def t80541 : CertTree := (.advance 8 10 t118050)
theorem t80541_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,10,4,7,5] [] [] t80541 = true := by
  dsimp only [t80541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118050_ok]
  decide +kernel
def t80540 : CertTree := (.conflictDup 5 7 8 11)
theorem t80540_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,10,0,4,7,5] [] [] t80540 = true := by
  decide +kernel
def t80539 : CertTree := (.conflictDup 1 3 9 11)
theorem t80539_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,0,0,4,7,5] [] [] t80539 = true := by
  decide +kernel
def t80538 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80538_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,0,4,7,5] [10] [] t80538 = true := by
  decide +kernel
def t80537 : CertTree := (.conflictDup 4 6 8 10)
theorem t80537_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,7,0,4,10,5] [] [] t80537 = true := by
  decide +kernel
def t80536 : CertTree := (.conflictDup 4 6 7 9)
theorem t80536_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,7,10,4,0,5] [] [] t80536 = true := by
  decide +kernel
def t80535 : CertTree := (.conflictDup 0 3 5 7)
theorem t80535_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,7,0,4,0,5] [] [] t80535 = true := by
  decide +kernel
def t80534 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80534_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,7,0,4,0,5] [10] [] t80534 = true := by
  decide +kernel
def t80533 : CertTree := (.conflictDup 4 6 9 11)
theorem t80533_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,7,0,4,10,5] [] [] t80533 = true := by
  decide +kernel
def t80532 : CertTree := (.conflictDup 3 5 6 8)
theorem t80532_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,7,10,4,0,5] [] [] t80532 = true := by
  decide +kernel
def t80531 : CertTree := (.conflictDup 0 3 5 7)
theorem t80531_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,7,0,4,0,5] [] [] t80531 = true := by
  decide +kernel
def t80530 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80530_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,7,0,4,0,5] [10] [] t80530 = true := by
  decide +kernel
def t80529 : CertTree := (.conflictDup 3 6 7 10)
theorem t80529_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,0,8,4,10,5] [] [] t80529 = true := by
  decide +kernel
def t80528 : CertTree := (.conflictDup 3 6 6 9)
theorem t80528_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,10,8,4,0,5] [] [] t80528 = true := by
  decide +kernel
def t80527 : CertTree := (.conflictDup 1 3 7 9)
theorem t80527_ok : checkTreeNode 12 85 11 [1,2,10,9,7,6,0,8,4,0,5] [] [] t80527 = true := by
  decide +kernel
def t80526 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t80526_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,0,8,4,0,5] [10] [] t80526 = true := by
  decide +kernel
def t80525 : CertTree := (.conflictDup 5 7 8 10)
theorem t80525_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,8,0,4,10,5] [] [] t80525 = true := by
  decide +kernel
def t80524 : CertTree := (.conflictDup 5 7 7 9)
theorem t80524_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,8,10,4,0,5] [] [] t80524 = true := by
  decide +kernel
def t80523 : CertTree := (.conflictDup 1 4 4 7)
theorem t80523_ok : checkTreeNode 12 85 11 [1,2,10,9,7,6,8,0,4,0,5] [] [] t80523 = true := by
  decide +kernel
def t80522 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80522_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,8,0,4,0,5] [10] [] t80522 = true := by
  decide +kernel
def t80521 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t80521_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,9,10,4,8,5] [] [] t80521 = true := by
  decide +kernel
def t80520 : CertTree := (.conflictDup 3 5 8 11)
theorem t80520_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,9,0,4,8,5] [] [] t80520 = true := by
  decide +kernel
def t80519 : CertTree := (.conflictDup 0 3 9 11)
theorem t80519_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,9,0,4,8,5] [] [] t80519 = true := by
  decide +kernel
def t80518 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80518_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,9,0,4,8,5] [10] [] t80518 = true := by
  decide +kernel
def t80517 : CertTree := (.conflictDup 3 6 7 10)
theorem t80517_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,10,4,8,5] [] [] t80517 = true := by
  decide +kernel
def t80516 : CertTree := (.conflictDup 3 5 5 7)
theorem t80516_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,10,0,4,8,5] [] [] t80516 = true := by
  decide +kernel
def t80515 : CertTree := (.conflictDup 0 3 9 11)
theorem t80515_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,0,0,4,8,5] [] [] t80515 = true := by
  decide +kernel
def t80514 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80514_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,0,4,8,5] [10] [] t80514 = true := by
  decide +kernel
def t80513 : CertTree := (.conflictDup 4 6 9 11)
theorem t80513_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,8,0,4,10,5] [] [] t80513 = true := by
  decide +kernel
def t80512 : CertTree := (.conflictDup 5 7 7 9)
theorem t80512_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,8,10,4,0,5] [] [] t80512 = true := by
  decide +kernel
def t80511 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t80511_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,8,0,4,0,5] [] [] t80511 = true := by
  decide +kernel
def t80510 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80510_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,8,0,4,0,5] [10] [] t80510 = true := by
  decide +kernel
def t80509 : CertTree := (.conflictDup 3 5 9 11)
theorem t80509_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,9,4,10,5] [] [] t80509 = true := by
  decide +kernel
def t80508 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t80508_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,10,9,4,0,5] [] [] t80508 = true := by
  decide +kernel
def t80507 : CertTree := (.conflictDup 0 3 7 9)
theorem t80507_ok : checkTreeNode 12 85 11 [1,2,10,7,8,6,0,9,4,0,5] [] [] t80507 = true := by
  decide +kernel
def t80506 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t80506_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,9,4,0,5] [10] [] t80506 = true := by
  decide +kernel
def t44747 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t44747_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,9,4,7,5] [] [] t44747 = true := by
  decide +kernel
def t44746 : CertTree := (.branch false t80558 [(2,t80559),(3,t80560),(7,t80561)])
theorem t44746_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,8,0,4,7,5] [] [] t44746 = true := by
  dsimp only [t44746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80558_ok,t80559_ok,t80560_ok,t80561_ok]
  decide +kernel
def t44745 : CertTree := (.branch false t80554 [(2,t80555),(4,t80556),(7,t80557)])
theorem t44745_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,8,0,4,7,5] [] [] t44745 = true := by
  dsimp only [t44745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80554_ok,t80555_ok,t80556_ok,t80557_ok]
  decide +kernel
def t44744 : CertTree := (.conflictDup 0 3 9 11)
theorem t44744_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,8,0,4,7,5] [] [] t44744 = true := by
  decide +kernel
def t44743 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t44743_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,0,4,7,5] [9] [] t44743 = true := by
  decide +kernel
def t44742 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t44742_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,9,4,7,5] [] [] t44742 = true := by
  decide +kernel
def t44741 : CertTree := (.branch false t80550 [(2,t80551),(3,t80552),(7,t80553)])
theorem t44741_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,0,4,7,5] [] [] t44741 = true := by
  dsimp only [t44741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80550_ok,t80551_ok,t80552_ok,t80553_ok]
  decide +kernel
def t44740 : CertTree := (.branch false t80546 [(2,t80547),(6,t80548),(7,t80549)])
theorem t44740_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,0,4,7,5] [] [] t44740 = true := by
  dsimp only [t44740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80546_ok,t80547_ok,t80548_ok,t80549_ok]
  decide +kernel
def t44739 : CertTree := (.conflictDup 0 3 9 11)
theorem t44739_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,0,4,7,5] [] [] t44739 = true := by
  decide +kernel
def t44738 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t44738_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,0,4,7,5] [9] [] t44738 = true := by
  decide +kernel
def t44737 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44737_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,9,4,7,5] [] [] t44737 = true := by
  decide +kernel
def t44736 : CertTree := (.branch false t80542 [(2,t80543),(4,t80544),(7,t80545)])
theorem t44736_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,9,0,4,7,5] [] [] t44736 = true := by
  dsimp only [t44736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80542_ok,t80543_ok,t80544_ok,t80545_ok]
  decide +kernel
def t44735 : CertTree := (.branch false t80538 [(2,t80539),(6,t80540),(7,t80541)])
theorem t44735_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,0,0,4,7,5] [] [] t44735 = true := by
  dsimp only [t44735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80538_ok,t80539_ok,t80540_ok,t80541_ok]
  decide +kernel
def t44734 : CertTree := (.conflictDup 0 3 9 11)
theorem t44734_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,0,0,4,7,5] [] [] t44734 = true := by
  decide +kernel
def t44733 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44733_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,0,4,7,5] [9] [] t44733 = true := by
  decide +kernel
def t44732 : CertTree := (.conflictDup 4 6 9 11)
theorem t44732_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,0,4,9,5] [] [] t44732 = true := by
  decide +kernel
def t44731 : CertTree := (.conflictDup 5 7 7 9)
theorem t44731_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,9,4,0,5] [] [] t44731 = true := by
  decide +kernel
def t44730 : CertTree := (.branch false t80534 [(2,t80535),(7,t80536),(9,t80537)])
theorem t44730_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,7,0,4,0,5] [] [] t44730 = true := by
  dsimp only [t44730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80534_ok,t80535_ok,t80536_ok,t80537_ok]
  decide +kernel
def t44729 : CertTree := (.dual 16 [(1,p 0xb96a497290712830941478c41862083102),(2,p 0xb94a4894202108),(1,p 0xb94a4884202108)] [])
theorem t44729_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,7,0,4,0,5] [] [] t44729 = true := by
  decide +kernel
def t44728 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44728_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,0,4,0,5] [9] [] t44728 = true := by
  decide +kernel
def t44727 : CertTree := (.conflictDup 5 7 8 10)
theorem t44727_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,0,4,9,5] [] [] t44727 = true := by
  decide +kernel
def t44726 : CertTree := (.conflictDup 5 7 7 9)
theorem t44726_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,9,4,0,5] [] [] t44726 = true := by
  decide +kernel
def t44725 : CertTree := (.branch false t80530 [(2,t80531),(7,t80532),(9,t80533)])
theorem t44725_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,7,0,4,0,5] [] [] t44725 = true := by
  dsimp only [t44725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80530_ok,t80531_ok,t80532_ok,t80533_ok]
  decide +kernel
def t44724 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t44724_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,7,0,4,0,5] [] [] t44724 = true := by
  decide +kernel
def t44723 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44723_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,0,4,0,5] [9] [] t44723 = true := by
  decide +kernel
def t44722 : CertTree := (.conflictDup 4 6 8 10)
theorem t44722_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,8,4,9,5] [] [] t44722 = true := by
  decide +kernel
def t44721 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44721_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,9,8,4,0,5] [] [] t44721 = true := by
  decide +kernel
def t44720 : CertTree := (.branch false t80526 [(2,t80527),(6,t80528),(9,t80529)])
theorem t44720_ok : checkTreeNode 12 85 10 [1,2,0,9,7,6,0,8,4,0,5] [] [] t44720 = true := by
  dsimp only [t44720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80526_ok,t80527_ok,t80528_ok,t80529_ok]
  decide +kernel
def t44719 : CertTree := (.conflictDup 0 3 7 9)
theorem t44719_ok : checkTreeNode 12 85 10 [1,2,9,0,7,6,0,8,4,0,5] [] [] t44719 = true := by
  decide +kernel
def t44718 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t44718_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,8,4,0,5] [9] [] t44718 = true := by
  decide +kernel
def t44717 : CertTree := (.conflictDup 5 7 9 11)
theorem t44717_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,0,4,9,5] [] [] t44717 = true := by
  decide +kernel
def t44716 : CertTree := (.conflictDup 4 6 7 9)
theorem t44716_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,9,4,0,5] [] [] t44716 = true := by
  decide +kernel
def t44715 : CertTree := (.branch false t80522 [(2,t80523),(7,t80524),(9,t80525)])
theorem t44715_ok : checkTreeNode 12 85 10 [1,2,0,9,7,6,8,0,4,0,5] [] [] t44715 = true := by
  dsimp only [t44715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80522_ok,t80523_ok,t80524_ok,t80525_ok]
  decide +kernel
def t44714 : CertTree := (.dual 16 [(1,p 0xb96a497290712830941478c41862083102),(2,p 0xb94a4894202108),(1,p 0xb94a4884202108)] [])
theorem t44714_ok : checkTreeNode 12 85 10 [1,2,9,0,7,6,8,0,4,0,5] [] [] t44714 = true := by
  decide +kernel
def t44713 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44713_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,0,4,0,5] [9] [] t44713 = true := by
  decide +kernel
def t44712 : CertTree := (.conflictDup 4 6 8 10)
theorem t44712_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,0,4,9,5] [] [] t44712 = true := by
  decide +kernel
def t44711 : CertTree := (.conflictDup 4 6 7 9)
theorem t44711_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,9,4,0,5] [] [] t44711 = true := by
  decide +kernel
def t44710 : CertTree := (.conflictDup 3 5 5 7)
theorem t44710_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,9,0,4,0,5] [] [] t44710 = true := by
  decide +kernel
def t44709 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t44709_ok : checkTreeNode 12 85 10 [1,2,9,8,7,6,0,0,4,0,5] [] [] t44709 = true := by
  decide +kernel
def t44708 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t44708_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,0,4,0,5] [9] [] t44708 = true := by
  decide +kernel
def t44707 : CertTree := (.conflictDup 7 9 9 11)
theorem t44707_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,9,4,8,5] [] [] t44707 = true := by
  decide +kernel
def t44706 : CertTree := (.branch false t80518 [(2,t80519),(4,t80520),(7,t80521)])
theorem t44706_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,9,0,4,8,5] [] [] t44706 = true := by
  dsimp only [t44706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80518_ok,t80519_ok,t80520_ok,t80521_ok]
  decide +kernel
def t44705 : CertTree := (.branch false t80514 [(2,t80515),(6,t80516),(7,t80517)])
theorem t44705_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,0,0,4,8,5] [] [] t44705 = true := by
  dsimp only [t44705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80514_ok,t80515_ok,t80516_ok,t80517_ok]
  decide +kernel
def t44704 : CertTree := (.conflictDup 0 3 8 10)
theorem t44704_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,0,0,4,8,5] [] [] t44704 = true := by
  decide +kernel
def t44703 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44703_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,0,4,8,5] [9] [] t44703 = true := by
  decide +kernel
def t44702 : CertTree := (.conflictDup 5 7 9 11)
theorem t44702_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,0,4,9,5] [] [] t44702 = true := by
  decide +kernel
def t44701 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t44701_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,9,4,0,5] [] [] t44701 = true := by
  decide +kernel
def t44700 : CertTree := (.branch false t80510 [(2,t80511),(7,t80512),(9,t80513)])
theorem t44700_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,8,0,4,0,5] [] [] t44700 = true := by
  dsimp only [t44700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80510_ok,t80511_ok,t80512_ok,t80513_ok]
  decide +kernel
def t44699 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t44699_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,8,0,4,0,5] [] [] t44699 = true := by
  decide +kernel
def t44698 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44698_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,0,4,0,5] [9] [] t44698 = true := by
  decide +kernel
def t44697 : CertTree := (.conflictDup 4 6 9 11)
theorem t44697_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,0,4,9,5] [] [] t44697 = true := by
  decide +kernel
def t44696 : CertTree := (.branch false t80506 [(2,t80507),(6,t80508),(9,t80509)])
theorem t44696_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,9,4,0,5] [] [] t44696 = true := by
  dsimp only [t44696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80506_ok,t80507_ok,t80508_ok,t80509_ok]
  decide +kernel
def t44695 : CertTree := (.conflictDup 3 5 5 7)
theorem t44695_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,9,0,4,0,5] [] [] t44695 = true := by
  decide +kernel
def t44694 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t44694_ok : checkTreeNode 12 85 10 [1,2,9,7,8,6,0,0,4,0,5] [] [] t44694 = true := by
  decide +kernel
def t44693 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t44693_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,0,4,0,5] [9] [] t44693 = true := by
  decide +kernel
def t22700 : CertTree := (.conflictDup 7 9 9 11)
theorem t22700_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,8,4,7,5] [] [] t22700 = true := by
  decide +kernel
def t22699 : CertTree := (.branch false t44743 [(2,t44744),(3,t44745),(4,t44746),(7,t44747)])
theorem t22699_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,0,4,7,5] [] [] t22699 = true := by
  dsimp only [t22699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44743_ok,t44744_ok,t44745_ok,t44746_ok,t44747_ok]
  decide +kernel
def t22698 : CertTree := (.branch false t44738 [(2,t44739),(3,t44740),(6,t44741),(7,t44742)])
theorem t22698_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,0,4,7,5] [] [] t22698 = true := by
  dsimp only [t22698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44738_ok,t44739_ok,t44740_ok,t44741_ok,t44742_ok]
  decide +kernel
def t22697 : CertTree := (.branch false t44733 [(2,t44734),(4,t44735),(6,t44736),(7,t44737)])
theorem t22697_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,0,4,7,5] [] [] t22697 = true := by
  dsimp only [t22697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44733_ok,t44734_ok,t44735_ok,t44736_ok,t44737_ok]
  decide +kernel
def t22696 : CertTree := (.conflictDup 0 3 8 10)
theorem t22696_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,0,4,7,5] [] [] t22696 = true := by
  decide +kernel
def t22695 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22695_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,0,4,7,5] [8] [] t22695 = true := by
  decide +kernel
def t22694 : CertTree := (.conflictDup 5 7 9 11)
theorem t22694_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,4,8,5] [] [] t22694 = true := by
  decide +kernel
def t22693 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22693_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,8,4,0,5] [] [] t22693 = true := by
  decide +kernel
def t22692 : CertTree := (.branch false t44728 [(2,t44729),(3,t44730),(7,t44731),(9,t44732)])
theorem t22692_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,7,0,4,0,5] [] [] t22692 = true := by
  dsimp only [t22692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44728_ok,t44729_ok,t44730_ok,t44731_ok,t44732_ok]
  decide +kernel
def t22691 : CertTree := (.branch false t44723 [(2,t44724),(4,t44725),(7,t44726),(9,t44727)])
theorem t22691_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,7,0,4,0,5] [] [] t22691 = true := by
  dsimp only [t22691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44723_ok,t44724_ok,t44725_ok,t44726_ok,t44727_ok]
  decide +kernel
def t22690 : CertTree := (.dual 11 [(2,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e529221081a2108)] [])
theorem t22690_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,7,0,4,0,5] [] [] t22690 = true := by
  decide +kernel
def t22689 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22689_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,4,0,5] [8] [] t22689 = true := by
  decide +kernel
def t22688 : CertTree := (.conflictDup 4 6 9 11)
theorem t22688_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,4,8,5] [] [] t22688 = true := by
  decide +kernel
def t22687 : CertTree := (.branch false t44718 [(2,t44719),(3,t44720),(6,t44721),(9,t44722)])
theorem t22687_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,8,4,0,5] [] [] t22687 = true := by
  dsimp only [t22687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44718_ok,t44719_ok,t44720_ok,t44721_ok,t44722_ok]
  decide +kernel
def t22686 : CertTree := (.branch false t44713 [(2,t44714),(3,t44715),(7,t44716),(9,t44717)])
theorem t22686_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,8,0,4,0,5] [] [] t22686 = true := by
  dsimp only [t22686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44713_ok,t44714_ok,t44715_ok,t44716_ok,t44717_ok]
  decide +kernel
def t22685 : CertTree := (.branch false t44708 [(2,t44709),(6,t44710),(7,t44711),(9,t44712)])
theorem t22685_ok : checkTreeNode 12 85 9 [1,2,0,8,7,6,0,0,4,0,5] [] [] t22685 = true := by
  dsimp only [t22685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44708_ok,t44709_ok,t44710_ok,t44711_ok,t44712_ok]
  decide +kernel
def t22684 : CertTree := (.dual 16 [(1,p 0x172d492ea92730839478c41862083102),(3,p 0xb94a4933c73982108)] [])
theorem t22684_ok : checkTreeNode 12 85 9 [1,2,8,0,7,6,0,0,4,0,5] [] [] t22684 = true := by
  decide +kernel
def t22683 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t22683_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,4,0,5] [8] [] t22683 = true := by
  decide +kernel
def t22682 : CertTree := (.branch false t44703 [(2,t44704),(4,t44705),(6,t44706),(7,t44707)])
theorem t22682_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,4,8,5] [] [] t22682 = true := by
  dsimp only [t22682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44703_ok,t44704_ok,t44705_ok,t44706_ok,t44707_ok]
  decide +kernel
def t22681 : CertTree := (.dual 4999 [(52,p 0x172d4916a41728e626414834618830c2),(52,p 0x172d4916a41524e622394834618830c2),(625,p 0x172d4916a41320e61e314824418820c2),(417,p 0xa528294a)] [])
theorem t22681_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,8,4,0,5] [] [] t22681 = true := by
  decide +kernel
def t22680 : CertTree := (.branch false t44698 [(2,t44699),(4,t44700),(7,t44701),(9,t44702)])
theorem t22680_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,8,0,4,0,5] [] [] t22680 = true := by
  dsimp only [t22680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44698_ok,t44699_ok,t44700_ok,t44701_ok,t44702_ok]
  decide +kernel
def t22679 : CertTree := (.branch false t44693 [(2,t44694),(6,t44695),(7,t44696),(9,t44697)])
theorem t22679_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,0,0,4,0,5] [] [] t22679 = true := by
  dsimp only [t22679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44693_ok,t44694_ok,t44695_ok,t44696_ok,t44697_ok]
  decide +kernel
def t22678 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t22678_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,0,0,4,0,5] [] [] t22678 = true := by
  decide +kernel
def t22677 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t22677_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,4,0,5] [8] [] t22677 = true := by
  decide +kernel
def t10972 : CertTree := (.branch false t22695 [(2,t22696),(3,t22697),(4,t22698),(6,t22699),(7,t22700)])
theorem t10972_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,4,7,5] [] [] t10972 = true := by
  dsimp only [t10972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22695_ok,t22696_ok,t22697_ok,t22698_ok,t22699_ok,t22700_ok]
  decide +kernel
def t10971 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3cd24418820c2)] [])
theorem t10971_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,7,4,0,5] [] [] t10971 = true := by
  decide +kernel
def t10970 : CertTree := (.branch false t22689 [(2,t22690),(3,t22691),(4,t22692),(7,t22693),(9,t22694)])
theorem t10970_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,0,4,0,5] [] [] t10970 = true := by
  dsimp only [t10970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22689_ok,t22690_ok,t22691_ok,t22692_ok,t22693_ok,t22694_ok]
  decide +kernel
def t10969 : CertTree := (.branch false t22683 [(2,t22684),(3,t22685),(6,t22686),(7,t22687),(9,t22688)])
theorem t10969_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,0,4,0,5] [] [] t10969 = true := by
  dsimp only [t10969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22683_ok,t22684_ok,t22685_ok,t22686_ok,t22687_ok,t22688_ok]
  decide +kernel
def t10968 : CertTree := (.branch false t22677 [(2,t22678),(4,t22679),(6,t22680),(7,t22681),(9,t22682)])
theorem t10968_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,0,4,0,5] [] [] t10968 = true := by
  dsimp only [t10968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22677_ok,t22678_ok,t22679_ok,t22680_ok,t22681_ok,t22682_ok]
  decide +kernel
def t10967 : CertTree := (.dual 10003 [(244,p 0x2e5a925d524e62278c41862083102),(732,p 0x2e5a9255320e61e68841842082102),(244,p 0x2e5a924d11ce61a58841842082102),(1219,p 0x2e52924cf1ce61a2108)] [])
theorem t10967_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,0,4,0,5] [] [] t10967 = true := by
  decide +kernel
def t10966 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10966_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,4,0,5] [7] [] t10966 = true := by
  decide +kernel
def t4488 : CertTree := (.branch false t10966 [(2,t10967),(3,t10968),(4,t10969),(6,t10970),(7,t10971),(9,t10972)])
theorem t4488_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,0,4,0,5] [] [] t4488 = true := by
  dsimp only [t4488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10966_ok,t10967_ok,t10968_ok,t10969_ok,t10970_ok,t10971_ok,t10972_ok]
  decide +kernel
end Pure12L85
