import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205556 : CertTree := (.conflictDup 0 4 7 11)
theorem t205556_ok : checkTreeNode 12 85 15 [1,6,12,10,0,3,5,14,4,9,2] [] [] t205556 = true := by
  decide +kernel
def t205555 : CertTree := (.conflictDup 2 4 4 7)
theorem t205555_ok : checkTreeNode 12 85 15 [1,6,12,10,14,3,5,0,4,9,2] [] [] t205555 = true := by
  decide +kernel
def t205554 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205554_ok : checkTreeNode 12 85 15 [1,6,12,10,0,3,5,0,4,9,2] [14] [] t205554 = true := by
  decide +kernel
def t205553 : CertTree := (.conflictDup 0 4 7 11)
theorem t205553_ok : checkTreeNode 12 85 15 [1,6,10,12,0,3,5,14,4,9,2] [] [] t205553 = true := by
  decide +kernel
def t205552 : CertTree := (.conflictDup 2 4 4 7)
theorem t205552_ok : checkTreeNode 12 85 15 [1,6,10,12,14,3,5,0,4,9,2] [] [] t205552 = true := by
  decide +kernel
def t205551 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205551_ok : checkTreeNode 12 85 15 [1,6,10,12,0,3,5,0,4,9,2] [14] [] t205551 = true := by
  decide +kernel
def t195318 : CertTree := (.branch false t205554 [(4,t205555),(7,t205556)])
theorem t195318_ok : checkTreeNode 12 85 14 [1,6,12,10,0,3,5,0,4,9,2] [] [] t195318 = true := by
  dsimp only [t195318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205554_ok,t205555_ok,t205556_ok]
  decide +kernel
def t195317 : CertTree := (.branch false t205551 [(4,t205552),(7,t205553)])
theorem t195317_ok : checkTreeNode 12 85 14 [1,6,10,12,0,3,5,0,4,9,2] [] [] t195317 = true := by
  dsimp only [t195317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205551_ok,t205552_ok,t205553_ok]
  decide +kernel
def t195316 : CertTree := (.conflictDup 0 4 7 10)
theorem t195316_ok : checkTreeNode 12 85 14 [1,6,11,9,0,3,5,13,4,10,2] [] [] t195316 = true := by
  decide +kernel
def t195315 : CertTree := (.conflictDup 4 6 8 11)
theorem t195315_ok : checkTreeNode 12 85 14 [1,6,11,9,13,3,5,0,4,10,2] [] [] t195315 = true := by
  decide +kernel
def t195314 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195314_ok : checkTreeNode 12 85 14 [1,6,11,9,0,3,5,0,4,10,2] [13] [] t195314 = true := by
  decide +kernel
def t174451 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t174451_ok : checkTreeNode 12 85 13 [1,0,8,6,0,3,10,12,4,5,2] [] [] t174451 = true := by
  decide +kernel
def t174450 : CertTree := (.dual 8 [(1,p 0x2e4a0e2106122082),(1,p 0x21080a1082)] [])
theorem t174450_ok : checkTreeNode 12 85 13 [1,0,8,6,12,3,10,0,4,5,2] [] [] t174450 = true := by
  decide +kernel
def t174449 : CertTree := (.conflictDup 0 2 5 7)
theorem t174449_ok : checkTreeNode 12 85 13 [1,12,8,6,0,3,10,0,4,5,2] [] [] t174449 = true := by
  decide +kernel
def t174448 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174448_ok : checkTreeNode 12 85 13 [1,0,8,6,0,3,10,0,4,5,2] [12] [] t174448 = true := by
  decide +kernel
def t174447 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t174447_ok : checkTreeNode 12 85 13 [1,0,6,8,0,3,10,12,4,5,2] [] [] t174447 = true := by
  decide +kernel
def t174446 : CertTree := (.dual 8 [(1,p 0x2e4a0e2106122082),(1,p 0x21080a1082)] [])
theorem t174446_ok : checkTreeNode 12 85 13 [1,0,6,8,12,3,10,0,4,5,2] [] [] t174446 = true := by
  decide +kernel
def t174445 : CertTree := (.conflictDup 0 2 5 7)
theorem t174445_ok : checkTreeNode 12 85 13 [1,12,6,8,0,3,10,0,4,5,2] [] [] t174445 = true := by
  decide +kernel
def t174444 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174444_ok : checkTreeNode 12 85 13 [1,0,6,8,0,3,10,0,4,5,2] [12] [] t174444 = true := by
  decide +kernel
def t174443 : CertTree := (.conflictDup 3 5 8 11)
theorem t174443_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,5,4,12,2] [] [] t174443 = true := by
  decide +kernel
def t174442 : CertTree := (.conflictDup 3 6 6 9)
theorem t174442_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,12,5,4,0,2] [] [] t174442 = true := by
  decide +kernel
def t174441 : CertTree := (.conflictDup 1 3 3 5)
theorem t174441_ok : checkTreeNode 12 85 13 [1,6,12,10,8,3,0,5,4,0,2] [] [] t174441 = true := by
  decide +kernel
def t174440 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t174440_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,5,4,0,2] [12] [] t174440 = true := by
  decide +kernel
def t174439 : CertTree := (.conflictDup 1 3 8 10)
theorem t174439_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,5,4,12,2] [] [] t174439 = true := by
  decide +kernel
def t174438 : CertTree := (.conflictDup 0 3 6 8)
theorem t174438_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,12,5,4,0,2] [] [] t174438 = true := by
  decide +kernel
def t174437 : CertTree := (.dual 7 [(1,p 0x5cb5245a904c939839ca)] [])
theorem t174437_ok : checkTreeNode 12 85 13 [1,6,10,12,8,3,0,5,4,0,2] [] [] t174437 = true := by
  decide +kernel
def t174436 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t174436_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,5,4,0,2] [12] [] t174436 = true := by
  decide +kernel
def t174435 : CertTree := (.conflictDup 2 4 7 9)
theorem t174435_ok : checkTreeNode 12 85 13 [1,0,6,10,0,3,5,12,4,7,2] [] [] t174435 = true := by
  decide +kernel
def t174434 : CertTree := (.dual 10000 [(769,p 0x5cb41c5a0c2105122082),(2693,p 0xa1082)] [])
theorem t174434_ok : checkTreeNode 12 85 13 [1,0,6,10,12,3,5,0,4,7,2] [] [] t174434 = true := by
  decide +kernel
def t174433 : CertTree := (.conflictDup 0 2 8 11)
theorem t174433_ok : checkTreeNode 12 85 13 [1,12,6,10,0,3,5,0,4,7,2] [] [] t174433 = true := by
  decide +kernel
def t174432 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174432_ok : checkTreeNode 12 85 13 [1,0,6,10,0,3,5,0,4,7,2] [12] [] t174432 = true := by
  decide +kernel
def t174431 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174431_ok : checkTreeNode 12 85 13 [1,6,0,10,0,3,5,12,4,9,2] [] [] t174431 = true := by
  decide +kernel
def t174430 : CertTree := (.conflictDup 4 6 8 11)
theorem t174430_ok : checkTreeNode 12 85 13 [1,6,0,10,12,3,5,0,4,9,2] [] [] t174430 = true := by
  decide +kernel
def t174429 : CertTree := (.advance 8 10 t195318)
theorem t174429_ok : checkTreeNode 12 85 13 [1,6,12,10,0,3,5,0,4,9,2] [] [] t174429 = true := by
  dsimp only [t174429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195318_ok]
  decide +kernel
def t174428 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174428_ok : checkTreeNode 12 85 13 [1,6,0,10,0,3,5,0,4,9,2] [12] [] t174428 = true := by
  decide +kernel
def t174427 : CertTree := (.conflictDup 1 3 7 9)
theorem t174427_ok : checkTreeNode 12 85 13 [1,6,10,0,0,3,5,12,4,9,2] [] [] t174427 = true := by
  decide +kernel
def t174426 : CertTree := (.conflictDup 4 6 8 11)
theorem t174426_ok : checkTreeNode 12 85 13 [1,6,10,0,12,3,5,0,4,9,2] [] [] t174426 = true := by
  decide +kernel
def t174425 : CertTree := (.advance 8 10 t195317)
theorem t174425_ok : checkTreeNode 12 85 13 [1,6,10,12,0,3,5,0,4,9,2] [] [] t174425 = true := by
  dsimp only [t174425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195317_ok]
  decide +kernel
def t174424 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t174424_ok : checkTreeNode 12 85 13 [1,6,10,0,0,3,5,0,4,9,2] [12] [] t174424 = true := by
  decide +kernel
def t174423 : CertTree := (.branch false t195314 [(4,t195315),(7,t195316)])
theorem t174423_ok : checkTreeNode 12 85 13 [1,6,11,9,0,3,5,0,4,10,2] [] [] t174423 = true := by
  dsimp only [t174423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195314_ok,t195315_ok,t195316_ok]
  decide +kernel
def t140624 : CertTree := (.branch false t174448 [(1,t174449),(4,t174450),(7,t174451)])
theorem t140624_ok : checkTreeNode 12 85 12 [1,0,8,6,0,3,10,0,4,5,2] [] [] t140624 = true := by
  dsimp only [t140624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174448_ok,t174449_ok,t174450_ok,t174451_ok]
  decide +kernel
def t140623 : CertTree := (.branch false t174444 [(1,t174445),(4,t174446),(7,t174447)])
theorem t140623_ok : checkTreeNode 12 85 12 [1,0,6,8,0,3,10,0,4,5,2] [] [] t140623 = true := by
  dsimp only [t140623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174444_ok,t174445_ok,t174446_ok,t174447_ok]
  decide +kernel
def t140622 : CertTree := (.branch false t174440 [(2,t174441),(6,t174442),(9,t174443)])
theorem t140622_ok : checkTreeNode 12 85 12 [1,6,0,10,8,3,0,5,4,0,2] [] [] t140622 = true := by
  dsimp only [t140622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174440_ok,t174441_ok,t174442_ok,t174443_ok]
  decide +kernel
def t140621 : CertTree := (.branch false t174436 [(3,t174437),(6,t174438),(9,t174439)])
theorem t140621_ok : checkTreeNode 12 85 12 [1,6,10,0,8,3,0,5,4,0,2] [] [] t140621 = true := by
  dsimp only [t140621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174436_ok,t174437_ok,t174438_ok,t174439_ok]
  decide +kernel
def t140620 : CertTree := (.conflictDup 4 6 9 11)
theorem t140620_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,5,4,11,2] [] [] t140620 = true := by
  decide +kernel
def t140619 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t140619_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,11,5,4,0,2] [] [] t140619 = true := by
  decide +kernel
def t140618 : CertTree := (.conflictDup 0 3 3 5)
theorem t140618_ok : checkTreeNode 12 85 12 [1,6,11,8,10,3,0,5,4,0,2] [] [] t140618 = true := by
  decide +kernel
def t140617 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140617_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,5,4,0,2] [11] [] t140617 = true := by
  decide +kernel
def t140616 : CertTree := (.branch false t174432 [(1,t174433),(4,t174434),(7,t174435)])
theorem t140616_ok : checkTreeNode 12 85 12 [1,0,6,10,0,3,5,0,4,7,2] [] [] t140616 = true := by
  dsimp only [t140616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174432_ok,t174433_ok,t174434_ok,t174435_ok]
  decide +kernel
def t140615 : CertTree := (.branch false t174428 [(2,t174429),(4,t174430),(7,t174431)])
theorem t140615_ok : checkTreeNode 12 85 12 [1,6,0,10,0,3,5,0,4,9,2] [] [] t140615 = true := by
  dsimp only [t140615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174428_ok,t174429_ok,t174430_ok,t174431_ok]
  decide +kernel
def t140614 : CertTree := (.branch false t174424 [(3,t174425),(4,t174426),(7,t174427)])
theorem t140614_ok : checkTreeNode 12 85 12 [1,6,10,0,0,3,5,0,4,9,2] [] [] t140614 = true := by
  dsimp only [t140614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174424_ok,t174425_ok,t174426_ok,t174427_ok]
  decide +kernel
def t140613 : CertTree := (.conflictDup 4 7 8 11)
theorem t140613_ok : checkTreeNode 12 85 12 [1,6,0,10,9,3,5,0,4,11,2] [] [] t140613 = true := by
  decide +kernel
def t140612 : CertTree := (.conflictDup 3 5 5 8)
theorem t140612_ok : checkTreeNode 12 85 12 [1,6,0,10,9,3,5,11,4,0,2] [] [] t140612 = true := by
  decide +kernel
def t140611 : CertTree := (.conflictDup 1 3 4 7)
theorem t140611_ok : checkTreeNode 12 85 12 [1,6,11,10,9,3,5,0,4,0,2] [] [] t140611 = true := by
  decide +kernel
def t140610 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t140610_ok : checkTreeNode 12 85 12 [1,6,0,10,9,3,5,0,4,0,2] [11] [] t140610 = true := by
  decide +kernel
def t140609 : CertTree := (.conflictDup 6 8 8 11)
theorem t140609_ok : checkTreeNode 12 85 12 [1,6,0,9,0,3,5,11,4,10,2] [] [] t140609 = true := by
  decide +kernel
def t140608 : CertTree := (.conflictDup 4 6 8 10)
theorem t140608_ok : checkTreeNode 12 85 12 [1,6,0,9,11,3,5,0,4,10,2] [] [] t140608 = true := by
  decide +kernel
def t140607 : CertTree := (.advance 9 11 t174423)
theorem t140607_ok : checkTreeNode 12 85 12 [1,6,11,9,0,3,5,0,4,10,2] [] [] t140607 = true := by
  dsimp only [t140607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174423_ok]
  decide +kernel
def t140606 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140606_ok : checkTreeNode 12 85 12 [1,6,0,9,0,3,5,0,4,10,2] [11] [] t140606 = true := by
  decide +kernel
def t140605 : CertTree := (.conflictDup 4 6 9 11)
theorem t140605_ok : checkTreeNode 12 85 12 [1,6,0,9,10,3,5,0,4,11,2] [] [] t140605 = true := by
  decide +kernel
def t140604 : CertTree := (.conflictDup 3 5 5 8)
theorem t140604_ok : checkTreeNode 12 85 12 [1,6,0,9,10,3,5,11,4,0,2] [] [] t140604 = true := by
  decide +kernel
def t140603 : CertTree := (.conflictDup 0 3 4 7)
theorem t140603_ok : checkTreeNode 12 85 12 [1,6,11,9,10,3,5,0,4,0,2] [] [] t140603 = true := by
  decide +kernel
def t140602 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t140602_ok : checkTreeNode 12 85 12 [1,6,0,9,10,3,5,0,4,0,2] [11] [] t140602 = true := by
  decide +kernel
def t140601 : CertTree := (.conflictDup 0 3 8 11)
theorem t140601_ok : checkTreeNode 12 85 12 [1,6,10,9,0,3,5,0,4,11,2] [] [] t140601 = true := by
  decide +kernel
def t140600 : CertTree := (.conflictDup 1 3 6 8)
theorem t140600_ok : checkTreeNode 12 85 12 [1,6,10,9,0,3,5,11,4,0,2] [] [] t140600 = true := by
  decide +kernel
def t140599 : CertTree := (.conflictDup 2 4 4 7)
theorem t140599_ok : checkTreeNode 12 85 12 [1,6,10,9,11,3,5,0,4,0,2] [] [] t140599 = true := by
  decide +kernel
def t140598 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140598_ok : checkTreeNode 12 85 12 [1,6,10,9,0,3,5,0,4,0,2] [11] [] t140598 = true := by
  decide +kernel
def t140597 : CertTree := (.conflictDup 4 6 9 11)
theorem t140597_ok : checkTreeNode 12 85 12 [1,6,9,0,10,3,5,0,4,11,2] [] [] t140597 = true := by
  decide +kernel
def t140596 : CertTree := (.conflictDup 1 3 7 9)
theorem t140596_ok : checkTreeNode 12 85 12 [1,6,9,0,10,3,5,11,4,0,2] [] [] t140596 = true := by
  decide +kernel
def t140595 : CertTree := (.dual 5000 [(326,p 0x5cb524b96838b4184a0a),(435,p 0x5cb5244210)] [])
theorem t140595_ok : checkTreeNode 12 85 12 [1,6,9,11,10,3,5,0,4,0,2] [] [] t140595 = true := by
  decide +kernel
def t140594 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t140594_ok : checkTreeNode 12 85 12 [1,6,9,0,10,3,5,0,4,0,2] [11] [] t140594 = true := by
  decide +kernel
def t140593 : CertTree := (.conflictDup 1 3 8 10)
theorem t140593_ok : checkTreeNode 12 85 12 [1,6,9,10,0,3,5,0,4,11,2] [] [] t140593 = true := by
  decide +kernel
def t140592 : CertTree := (.conflictDup 1 3 7 9)
theorem t140592_ok : checkTreeNode 12 85 12 [1,6,9,10,0,3,5,11,4,0,2] [] [] t140592 = true := by
  decide +kernel
def t140591 : CertTree := (.conflictDup 2 4 4 7)
theorem t140591_ok : checkTreeNode 12 85 12 [1,6,9,10,11,3,5,0,4,0,2] [] [] t140591 = true := by
  decide +kernel
def t140590 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140590_ok : checkTreeNode 12 85 12 [1,6,9,10,0,3,5,0,4,0,2] [11] [] t140590 = true := by
  decide +kernel
def t101780 : CertTree := (.conflictDup 2 4 7 9)
theorem t101780_ok : checkTreeNode 12 85 11 [1,0,8,6,0,3,0,10,4,5,2] [] [] t101780 = true := by
  decide +kernel
def t101779 : CertTree := (.advance 8 11 t140624)
theorem t101779_ok : checkTreeNode 12 85 11 [1,0,8,6,0,3,10,0,4,5,2] [] [] t101779 = true := by
  dsimp only [t101779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140624_ok]
  decide +kernel
def t101778 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t101778_ok : checkTreeNode 12 85 11 [1,0,8,6,10,3,0,0,4,5,2] [] [] t101778 = true := by
  decide +kernel
def t101777 : CertTree := (.conflictDup 0 2 8 11)
theorem t101777_ok : checkTreeNode 12 85 11 [1,10,8,6,0,3,0,0,4,5,2] [] [] t101777 = true := by
  decide +kernel
def t101776 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t101776_ok : checkTreeNode 12 85 11 [1,0,8,6,0,3,0,0,4,5,2] [10] [] t101776 = true := by
  decide +kernel
def t101775 : CertTree := (.conflictDup 2 4 7 9)
theorem t101775_ok : checkTreeNode 12 85 11 [1,0,6,8,0,3,0,10,4,5,2] [] [] t101775 = true := by
  decide +kernel
def t101774 : CertTree := (.advance 8 11 t140623)
theorem t101774_ok : checkTreeNode 12 85 11 [1,0,6,8,0,3,10,0,4,5,2] [] [] t101774 = true := by
  dsimp only [t101774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140623_ok]
  decide +kernel
def t101773 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t101773_ok : checkTreeNode 12 85 11 [1,0,6,8,10,3,0,0,4,5,2] [] [] t101773 = true := by
  decide +kernel
def t101772 : CertTree := (.conflictDup 0 2 8 11)
theorem t101772_ok : checkTreeNode 12 85 11 [1,10,6,8,0,3,0,0,4,5,2] [] [] t101772 = true := by
  decide +kernel
def t101771 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t101771_ok : checkTreeNode 12 85 11 [1,0,6,8,0,3,0,0,4,5,2] [10] [] t101771 = true := by
  decide +kernel
def t101770 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t101770_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,5,4,10,2] [] [] t101770 = true := by
  decide +kernel
def t101769 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t101769_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,10,5,4,0,2] [] [] t101769 = true := by
  decide +kernel
def t101768 : CertTree := (.advance 4 6 t140622)
theorem t101768_ok : checkTreeNode 12 85 11 [1,6,0,10,8,3,0,5,4,0,2] [] [] t101768 = true := by
  dsimp only [t101768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140622_ok]
  decide +kernel
def t101767 : CertTree := (.advance 4 6 t140621)
theorem t101767_ok : checkTreeNode 12 85 11 [1,6,10,0,8,3,0,5,4,0,2] [] [] t101767 = true := by
  dsimp only [t101767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140621_ok]
  decide +kernel
def t101766 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101766_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,5,4,0,2] [10] [] t101766 = true := by
  decide +kernel
def t101765 : CertTree := (.dual 6 [(1,p 0x1324e61a314824418820c2)] [])
theorem t101765_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,5,4,10,2] [] [] t101765 = true := by
  decide +kernel
def t101764 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t101764_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,10,5,4,0,2] [] [] t101764 = true := by
  decide +kernel
def t101763 : CertTree := (.branch false t140617 [(2,t140618),(6,t140619),(9,t140620)])
theorem t101763_ok : checkTreeNode 12 85 11 [1,6,0,8,10,3,0,5,4,0,2] [] [] t101763 = true := by
  dsimp only [t101763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140617_ok,t140618_ok,t140619_ok,t140620_ok]
  decide +kernel
def t101762 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t101762_ok : checkTreeNode 12 85 11 [1,6,10,8,0,3,0,5,4,0,2] [] [] t101762 = true := by
  decide +kernel
def t101761 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t101761_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,5,4,0,2] [10] [] t101761 = true := by
  decide +kernel
def t101760 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t101760_ok : checkTreeNode 12 85 11 [1,0,6,0,0,3,5,10,4,7,2] [] [] t101760 = true := by
  decide +kernel
def t101759 : CertTree := (.conflictDup 4 6 8 11)
theorem t101759_ok : checkTreeNode 12 85 11 [1,0,6,0,10,3,5,0,4,7,2] [] [] t101759 = true := by
  decide +kernel
def t101758 : CertTree := (.advance 8 10 t140616)
theorem t101758_ok : checkTreeNode 12 85 11 [1,0,6,10,0,3,5,0,4,7,2] [] [] t101758 = true := by
  dsimp only [t101758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140616_ok]
  decide +kernel
def t101757 : CertTree := (.conflictDup 0 2 8 10)
theorem t101757_ok : checkTreeNode 12 85 11 [1,10,6,0,0,3,5,0,4,7,2] [] [] t101757 = true := by
  decide +kernel
def t101756 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t101756_ok : checkTreeNode 12 85 11 [1,0,6,0,0,3,5,0,4,7,2] [10] [] t101756 = true := by
  decide +kernel
def t101755 : CertTree := (.conflictDup 6 8 8 11)
theorem t101755_ok : checkTreeNode 12 85 11 [1,6,0,0,0,3,5,10,4,9,2] [] [] t101755 = true := by
  decide +kernel
def t101754 : CertTree := (.conflictDup 4 6 8 10)
theorem t101754_ok : checkTreeNode 12 85 11 [1,6,0,0,10,3,5,0,4,9,2] [] [] t101754 = true := by
  decide +kernel
def t101753 : CertTree := (.advance 9 11 t140615)
theorem t101753_ok : checkTreeNode 12 85 11 [1,6,0,10,0,3,5,0,4,9,2] [] [] t101753 = true := by
  dsimp only [t101753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140615_ok]
  decide +kernel
def t101752 : CertTree := (.advance 9 11 t140614)
theorem t101752_ok : checkTreeNode 12 85 11 [1,6,10,0,0,3,5,0,4,9,2] [] [] t101752 = true := by
  dsimp only [t101752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140614_ok]
  decide +kernel
def t101751 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t101751_ok : checkTreeNode 12 85 11 [1,6,0,0,0,3,5,0,4,9,2] [10] [] t101751 = true := by
  decide +kernel
def t101750 : CertTree := (.conflictDup 4 6 9 11)
theorem t101750_ok : checkTreeNode 12 85 11 [1,6,0,0,9,3,5,0,4,10,2] [] [] t101750 = true := by
  decide +kernel
def t101749 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t101749_ok : checkTreeNode 12 85 11 [1,6,0,0,9,3,5,10,4,0,2] [] [] t101749 = true := by
  decide +kernel
def t101748 : CertTree := (.branch false t140610 [(2,t140611),(7,t140612),(9,t140613)])
theorem t101748_ok : checkTreeNode 12 85 11 [1,6,0,10,9,3,5,0,4,0,2] [] [] t101748 = true := by
  dsimp only [t101748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140610_ok,t140611_ok,t140612_ok,t140613_ok]
  decide +kernel
def t101747 : CertTree := (.conflictDup 0 3 4 7)
theorem t101747_ok : checkTreeNode 12 85 11 [1,6,10,0,9,3,5,0,4,0,2] [] [] t101747 = true := by
  decide +kernel
def t101746 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t101746_ok : checkTreeNode 12 85 11 [1,6,0,0,9,3,5,0,4,0,2] [10] [] t101746 = true := by
  decide +kernel
def t101745 : CertTree := (.branch false t140606 [(2,t140607),(4,t140608),(7,t140609)])
theorem t101745_ok : checkTreeNode 12 85 11 [1,6,0,9,0,3,5,0,4,10,2] [] [] t101745 = true := by
  dsimp only [t101745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140606_ok,t140607_ok,t140608_ok,t140609_ok]
  decide +kernel
def t101744 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t101744_ok : checkTreeNode 12 85 11 [1,6,0,9,0,3,5,10,4,0,2] [] [] t101744 = true := by
  decide +kernel
def t101743 : CertTree := (.branch false t140602 [(2,t140603),(7,t140604),(9,t140605)])
theorem t101743_ok : checkTreeNode 12 85 11 [1,6,0,9,10,3,5,0,4,0,2] [] [] t101743 = true := by
  dsimp only [t101743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140602_ok,t140603_ok,t140604_ok,t140605_ok]
  decide +kernel
def t101742 : CertTree := (.branch false t140598 [(4,t140599),(7,t140600),(9,t140601)])
theorem t101742_ok : checkTreeNode 12 85 11 [1,6,10,9,0,3,5,0,4,0,2] [] [] t101742 = true := by
  dsimp only [t101742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140598_ok,t140599_ok,t140600_ok,t140601_ok]
  decide +kernel
def t101741 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t101741_ok : checkTreeNode 12 85 11 [1,6,0,9,0,3,5,0,4,0,2] [10] [] t101741 = true := by
  decide +kernel
def t101740 : CertTree := (.conflictDup 0 3 8 11)
theorem t101740_ok : checkTreeNode 12 85 11 [1,6,9,0,0,3,5,0,4,10,2] [] [] t101740 = true := by
  decide +kernel
def t101739 : CertTree := (.conflictDup 1 3 6 8)
theorem t101739_ok : checkTreeNode 12 85 11 [1,6,9,0,0,3,5,10,4,0,2] [] [] t101739 = true := by
  decide +kernel
def t101738 : CertTree := (.branch false t140594 [(3,t140595),(7,t140596),(9,t140597)])
theorem t101738_ok : checkTreeNode 12 85 11 [1,6,9,0,10,3,5,0,4,0,2] [] [] t101738 = true := by
  dsimp only [t101738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140594_ok,t140595_ok,t140596_ok,t140597_ok]
  decide +kernel
def t101737 : CertTree := (.branch false t140590 [(4,t140591),(7,t140592),(9,t140593)])
theorem t101737_ok : checkTreeNode 12 85 11 [1,6,9,10,0,3,5,0,4,0,2] [] [] t101737 = true := by
  dsimp only [t101737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140590_ok,t140591_ok,t140592_ok,t140593_ok]
  decide +kernel
def t101736 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t101736_ok : checkTreeNode 12 85 11 [1,6,9,0,0,3,5,0,4,0,2] [10] [] t101736 = true := by
  decide +kernel
def t63806 : CertTree := (.branch false t101776 [(1,t101777),(4,t101778),(6,t101779),(7,t101780)])
theorem t63806_ok : checkTreeNode 12 85 10 [1,0,8,6,0,3,0,0,4,5,2] [] [] t63806 = true := by
  dsimp only [t63806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101776_ok,t101777_ok,t101778_ok,t101779_ok,t101780_ok]
  decide +kernel
def t63805 : CertTree := (.branch false t101771 [(1,t101772),(4,t101773),(6,t101774),(7,t101775)])
theorem t63805_ok : checkTreeNode 12 85 10 [1,0,6,8,0,3,0,0,4,5,2] [] [] t63805 = true := by
  dsimp only [t63805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101771_ok,t101772_ok,t101773_ok,t101774_ok,t101775_ok]
  decide +kernel
def t63804 : CertTree := (.branch false t101766 [(2,t101767),(3,t101768),(6,t101769),(9,t101770)])
theorem t63804_ok : checkTreeNode 12 85 10 [1,6,0,0,8,3,0,5,4,0,2] [] [] t63804 = true := by
  dsimp only [t63804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101766_ok,t101767_ok,t101768_ok,t101769_ok,t101770_ok]
  decide +kernel
def t63803 : CertTree := (.branch false t101761 [(2,t101762),(4,t101763),(6,t101764),(9,t101765)])
theorem t63803_ok : checkTreeNode 12 85 10 [1,6,0,8,0,3,0,5,4,0,2] [] [] t63803 = true := by
  dsimp only [t63803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101761_ok,t101762_ok,t101763_ok,t101764_ok,t101765_ok]
  decide +kernel
def t63802 : CertTree := (.conflictDup 2 4 8 10)
theorem t63802_ok : checkTreeNode 12 85 10 [1,0,7,6,0,3,5,0,4,9,2] [] [] t63802 = true := by
  decide +kernel
def t63801 : CertTree := (.conflictDup 2 4 7 9)
theorem t63801_ok : checkTreeNode 12 85 10 [1,0,7,6,0,3,5,9,4,0,2] [] [] t63801 = true := by
  decide +kernel
def t63800 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t63800_ok : checkTreeNode 12 85 10 [1,0,7,6,9,3,5,0,4,0,2] [] [] t63800 = true := by
  decide +kernel
def t63799 : CertTree := (.dual 10003 [(556,p 0x2e5a924c941c4a0c3c72903146),(1111,p 0x172d49264a0e25061e3148),(3333,p 0x5294)] [])
theorem t63799_ok : checkTreeNode 12 85 10 [1,9,7,6,0,3,5,0,4,0,2] [] [] t63799 = true := by
  decide +kernel
def t63798 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t63798_ok : checkTreeNode 12 85 10 [1,0,7,6,0,3,5,0,4,0,2] [9] [] t63798 = true := by
  decide +kernel
def t63797 : CertTree := (.branch false t101756 [(1,t101757),(3,t101758),(4,t101759),(7,t101760)])
theorem t63797_ok : checkTreeNode 12 85 10 [1,0,6,0,0,3,5,0,4,7,2] [] [] t63797 = true := by
  dsimp only [t63797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101756_ok,t101757_ok,t101758_ok,t101759_ok,t101760_ok]
  decide +kernel
def t63796 : CertTree := (.conflictDup 2 4 8 10)
theorem t63796_ok : checkTreeNode 12 85 10 [1,0,6,7,0,3,5,0,4,9,2] [] [] t63796 = true := by
  decide +kernel
def t63795 : CertTree := (.conflictDup 2 4 7 9)
theorem t63795_ok : checkTreeNode 12 85 10 [1,0,6,7,0,3,5,9,4,0,2] [] [] t63795 = true := by
  decide +kernel
def t63794 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t63794_ok : checkTreeNode 12 85 10 [1,0,6,7,9,3,5,0,4,0,2] [] [] t63794 = true := by
  decide +kernel
def t63793 : CertTree := (.dual 10003 [(556,p 0x2e5a924c941c4a0c3c72903146),(1111,p 0x172d49264a0e25061e3148),(3333,p 0x5294)] [])
theorem t63793_ok : checkTreeNode 12 85 10 [1,9,6,7,0,3,5,0,4,0,2] [] [] t63793 = true := by
  decide +kernel
def t63792 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t63792_ok : checkTreeNode 12 85 10 [1,0,6,7,0,3,5,0,4,0,2] [9] [] t63792 = true := by
  decide +kernel
def t63791 : CertTree := (.branch false t101751 [(2,t101752),(3,t101753),(4,t101754),(7,t101755)])
theorem t63791_ok : checkTreeNode 12 85 10 [1,6,0,0,0,3,5,0,4,9,2] [] [] t63791 = true := by
  dsimp only [t63791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101751_ok,t101752_ok,t101753_ok,t101754_ok,t101755_ok]
  decide +kernel
def t63790 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t63790_ok : checkTreeNode 12 85 10 [1,6,0,0,0,3,5,9,4,0,2] [] [] t63790 = true := by
  decide +kernel
def t63789 : CertTree := (.branch false t101746 [(2,t101747),(3,t101748),(7,t101749),(9,t101750)])
theorem t63789_ok : checkTreeNode 12 85 10 [1,6,0,0,9,3,5,0,4,0,2] [] [] t63789 = true := by
  dsimp only [t63789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101746_ok,t101747_ok,t101748_ok,t101749_ok,t101750_ok]
  decide +kernel
def t63788 : CertTree := (.branch false t101741 [(2,t101742),(4,t101743),(7,t101744),(9,t101745)])
theorem t63788_ok : checkTreeNode 12 85 10 [1,6,0,9,0,3,5,0,4,0,2] [] [] t63788 = true := by
  dsimp only [t63788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101741_ok,t101742_ok,t101743_ok,t101744_ok,t101745_ok]
  decide +kernel
def t63787 : CertTree := (.branch false t101736 [(3,t101737),(4,t101738),(7,t101739),(9,t101740)])
theorem t63787_ok : checkTreeNode 12 85 10 [1,6,9,0,0,3,5,0,4,0,2] [] [] t63787 = true := by
  dsimp only [t63787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101736_ok,t101737_ok,t101738_ok,t101739_ok,t101740_ok]
  decide +kernel
def t63786 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t63786_ok : checkTreeNode 12 85 10 [1,6,0,0,0,3,5,0,4,0,2] [9] [] t63786 = true := by
  decide +kernel
def t34066 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t34066_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,0,8,4,5,2] [] [] t34066 = true := by
  decide +kernel
def t34065 : CertTree := (.conflictDup 5 7 8 11)
theorem t34065_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,8,0,4,5,2] [] [] t34065 = true := by
  decide +kernel
def t34064 : CertTree := (.conflictDup 4 6 8 11)
theorem t34064_ok : checkTreeNode 12 85 9 [1,0,0,6,8,3,0,0,4,5,2] [] [] t34064 = true := by
  decide +kernel
def t34063 : CertTree := (.advance 8 10 t63806)
theorem t34063_ok : checkTreeNode 12 85 9 [1,0,8,6,0,3,0,0,4,5,2] [] [] t34063 = true := by
  dsimp only [t34063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63806_ok]
  decide +kernel
def t34062 : CertTree := (.conflictDup 0 2 8 10)
theorem t34062_ok : checkTreeNode 12 85 9 [1,8,0,6,0,3,0,0,4,5,2] [] [] t34062 = true := by
  decide +kernel
def t34061 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t34061_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,0,0,4,5,2] [8] [] t34061 = true := by
  decide +kernel
def t34060 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t34060_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,0,8,4,5,2] [] [] t34060 = true := by
  decide +kernel
def t34059 : CertTree := (.conflictDup 5 7 8 11)
theorem t34059_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,8,0,4,5,2] [] [] t34059 = true := by
  decide +kernel
def t34058 : CertTree := (.conflictDup 4 6 8 11)
theorem t34058_ok : checkTreeNode 12 85 9 [1,0,6,0,8,3,0,0,4,5,2] [] [] t34058 = true := by
  decide +kernel
def t34057 : CertTree := (.advance 8 10 t63805)
theorem t34057_ok : checkTreeNode 12 85 9 [1,0,6,8,0,3,0,0,4,5,2] [] [] t34057 = true := by
  dsimp only [t34057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63805_ok]
  decide +kernel
def t34056 : CertTree := (.conflictDup 0 2 8 10)
theorem t34056_ok : checkTreeNode 12 85 9 [1,8,6,0,0,3,0,0,4,5,2] [] [] t34056 = true := by
  decide +kernel
def t34055 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t34055_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,0,0,4,5,2] [8] [] t34055 = true := by
  decide +kernel
def t34054 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t34054_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,5,4,8,2] [] [] t34054 = true := by
  decide +kernel
def t34053 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34053_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,8,5,4,0,2] [] [] t34053 = true := by
  decide +kernel
def t34052 : CertTree := (.advance 7 9 t63804)
theorem t34052_ok : checkTreeNode 12 85 9 [1,6,0,0,8,3,0,5,4,0,2] [] [] t34052 = true := by
  dsimp only [t34052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63804_ok]
  decide +kernel
def t34051 : CertTree := (.advance 7 9 t63803)
theorem t34051_ok : checkTreeNode 12 85 9 [1,6,0,8,0,3,0,5,4,0,2] [] [] t34051 = true := by
  dsimp only [t34051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63803_ok]
  decide +kernel
def t34050 : CertTree := (.dual 10002 [(1250,p 0x172d4916a41324e61e68a41842082102),(417,p 0x5cb5245a904473986962106),(1250,p 0x294a)] [])
theorem t34050_ok : checkTreeNode 12 85 9 [1,6,8,0,0,3,0,5,4,0,2] [] [] t34050 = true := by
  decide +kernel
def t34049 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t34049_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,5,4,0,2] [8] [] t34049 = true := by
  decide +kernel
def t34048 : CertTree := (.branch false t63798 [(1,t63799),(4,t63800),(7,t63801),(9,t63802)])
theorem t34048_ok : checkTreeNode 12 85 9 [1,0,7,6,0,3,5,0,4,0,2] [] [] t34048 = true := by
  dsimp only [t34048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63798_ok,t63799_ok,t63800_ok,t63801_ok,t63802_ok]
  decide +kernel
def t34047 : CertTree := (.advance 9 11 t63797)
theorem t34047_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,5,0,4,7,2] [] [] t34047 = true := by
  dsimp only [t34047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63797_ok]
  decide +kernel
def t34046 : CertTree := (.branch false t63792 [(1,t63793),(4,t63794),(7,t63795),(9,t63796)])
theorem t34046_ok : checkTreeNode 12 85 9 [1,0,6,7,0,3,5,0,4,0,2] [] [] t34046 = true := by
  dsimp only [t34046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63792_ok,t63793_ok,t63794_ok,t63795_ok,t63796_ok]
  decide +kernel
def t34045 : CertTree := (.branch false t63786 [(2,t63787),(3,t63788),(4,t63789),(7,t63790),(9,t63791)])
theorem t34045_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,5,0,4,0,2] [] [] t34045 = true := by
  dsimp only [t34045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63786_ok,t63787_ok,t63788_ok,t63789_ok,t63790_ok,t63791_ok]
  decide +kernel
def t17199 : CertTree := (.branch false t34061 [(1,t34062),(2,t34063),(4,t34064),(6,t34065),(7,t34066)])
theorem t17199_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,0,0,4,5,2] [] [] t17199 = true := by
  dsimp only [t17199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34061_ok,t34062_ok,t34063_ok,t34064_ok,t34065_ok,t34066_ok]
  decide +kernel
def t17198 : CertTree := (.branch false t34055 [(1,t34056),(3,t34057),(4,t34058),(6,t34059),(7,t34060)])
theorem t17198_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,0,0,4,5,2] [] [] t17198 = true := by
  dsimp only [t17198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34055_ok,t34056_ok,t34057_ok,t34058_ok,t34059_ok,t34060_ok]
  decide +kernel
def t17197 : CertTree := (.branch false t34049 [(2,t34050),(3,t34051),(4,t34052),(6,t34053),(9,t34054)])
theorem t17197_ok : checkTreeNode 12 85 8 [1,6,0,0,0,3,0,5,4,0,2] [] [] t17197 = true := by
  dsimp only [t17197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34049_ok,t34050_ok,t34051_ok,t34052_ok,t34053_ok,t34054_ok]
  decide +kernel
def t17196 : CertTree := (.dual 10000 [(455,p 0x5cb41c520c3c72907922082),(454,p 0x5cb41c520c3c72906922082),(2273,p 0x529438a1082)] [])
theorem t17196_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,5,0,4,7,2] [] [] t17196 = true := by
  decide +kernel
def t17195 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17195_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,5,7,4,0,2] [] [] t17195 = true := by
  decide +kernel
def t17194 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17194_ok : checkTreeNode 12 85 8 [1,0,0,6,7,3,5,0,4,0,2] [] [] t17194 = true := by
  decide +kernel
def t17193 : CertTree := (.advance 5 7 t34048)
theorem t17193_ok : checkTreeNode 12 85 8 [1,0,7,6,0,3,5,0,4,0,2] [] [] t17193 = true := by
  dsimp only [t17193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34048_ok]
  decide +kernel
def t17192 : CertTree := (.conflictDup 0 2 5 7)
theorem t17192_ok : checkTreeNode 12 85 8 [1,7,0,6,0,3,5,0,4,0,2] [] [] t17192 = true := by
  decide +kernel
def t17191 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17191_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,5,0,4,0,2] [7] [] t17191 = true := by
  decide +kernel
def t17190 : CertTree := (.advance 5 7 t34047)
theorem t17190_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,5,0,4,7,2] [] [] t17190 = true := by
  dsimp only [t17190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34047_ok]
  decide +kernel
def t17189 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t17189_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,5,7,4,0,2] [] [] t17189 = true := by
  decide +kernel
def t17188 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17188_ok : checkTreeNode 12 85 8 [1,0,6,0,7,3,5,0,4,0,2] [] [] t17188 = true := by
  decide +kernel
def t17187 : CertTree := (.advance 5 7 t34046)
theorem t17187_ok : checkTreeNode 12 85 8 [1,0,6,7,0,3,5,0,4,0,2] [] [] t17187 = true := by
  dsimp only [t17187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34046_ok]
  decide +kernel
def t17186 : CertTree := (.conflictDup 0 2 5 7)
theorem t17186_ok : checkTreeNode 12 85 8 [1,7,6,0,0,3,5,0,4,0,2] [] [] t17186 = true := by
  decide +kernel
def t17185 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t17185_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,5,0,4,0,2] [7] [] t17185 = true := by
  decide +kernel
def t17184 : CertTree := (.advance 5 7 t34045)
theorem t17184_ok : checkTreeNode 12 85 8 [1,6,0,0,0,3,5,0,4,0,2] [] [] t17184 = true := by
  dsimp only [t17184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34045_ok]
  decide +kernel
def t8028 : CertTree := (.dual 10002 [(76,p 0x5cb3989a26922082),(833,p 0x4c839879a5922082),(303,p 0x44739869a48e1882),(682,p 0x44739869638e1882),(303,p 0x44739869638a1082)] [])
theorem t8028_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,6,4,5,2] [] [] t8028 = true := by
  decide +kernel
def t8027 : CertTree := (.conflictDup 5 7 8 10)
theorem t8027_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,6,0,4,5,2] [] [] t8027 = true := by
  decide +kernel
def t8026 : CertTree := (.conflictDup 4 6 8 10)
theorem t8026_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,0,0,4,5,2] [] [] t8026 = true := by
  decide +kernel
def t8025 : CertTree := (.advance 9 11 t17199)
theorem t8025_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,0,0,4,5,2] [] [] t8025 = true := by
  dsimp only [t8025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17199_ok]
  decide +kernel
def t8024 : CertTree := (.advance 9 11 t17198)
theorem t8024_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,0,0,4,5,2] [] [] t8024 = true := by
  dsimp only [t8024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17198_ok]
  decide +kernel
def t8023 : CertTree := (.conflictDup 0 2 9 11)
theorem t8023_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,0,0,4,5,2] [] [] t8023 = true := by
  decide +kernel
def t8022 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t8022_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,0,4,5,2] [6] [] t8022 = true := by
  decide +kernel
def t8021 : CertTree := (.dual 10002 [(76,p 0x5cb3989a26922082),(833,p 0x4c839879a5922082),(303,p 0x44739869a48e1882),(682,p 0x44739869638e1882),(303,p 0x44739869638a1082)] [])
theorem t8021_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,5,4,6,2] [] [] t8021 = true := by
  decide +kernel
def t8020 : CertTree := (.conflictDup 5 7 7 9)
theorem t8020_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,6,5,4,0,2] [] [] t8020 = true := by
  decide +kernel
def t8019 : CertTree := (.conflictDup 4 6 7 9)
theorem t8019_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,0,5,4,0,2] [] [] t8019 = true := by
  decide +kernel
def t8018 : CertTree := (.dual 10003 [(1429,p 0x2e5a922d482649cc3c62905922082),(714,p 0x5a9418a50a1082)] [])
theorem t8018_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,0,5,4,0,2] [] [] t8018 = true := by
  decide +kernel
def t8017 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t8017_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,0,5,4,0,2] [] [] t8017 = true := by
  decide +kernel
def t8016 : CertTree := (.advance 0 2 t17197)
theorem t8016_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,0,5,4,0,2] [] [] t8016 = true := by
  dsimp only [t8016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17197_ok]
  decide +kernel
def t8015 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939889e6962882),(1,p 0x5cb5245a904c839879a5922082),(2,p 0x5cb5245a9044839879a4922082),(3,p 0x2e5a9244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t8015_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,5,4,0,2] [6] [] t8015 = true := by
  decide +kernel
def t8014 : CertTree := (.conflictDup 5 7 9 11)
theorem t8014_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,0,4,6,2] [] [] t8014 = true := by
  decide +kernel
def t8013 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t8013_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,6,4,0,2] [] [] t8013 = true := by
  decide +kernel
def t8012 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8012_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,5,0,4,0,2] [] [] t8012 = true := by
  decide +kernel
def t8011 : CertTree := (.branch false t17191 [(1,t17192),(2,t17193),(4,t17194),(7,t17195),(9,t17196)])
theorem t8011_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,5,0,4,0,2] [] [] t8011 = true := by
  dsimp only [t8011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17191_ok,t17192_ok,t17193_ok,t17194_ok,t17195_ok,t17196_ok]
  decide +kernel
def t8010 : CertTree := (.branch false t17185 [(1,t17186),(3,t17187),(4,t17188),(7,t17189),(9,t17190)])
theorem t8010_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,5,0,4,0,2] [] [] t8010 = true := by
  dsimp only [t8010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17185_ok,t17186_ok,t17187_ok,t17188_ok,t17189_ok,t17190_ok]
  decide +kernel
def t8009 : CertTree := (.advance 0 2 t17184)
theorem t8009_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,5,0,4,0,2] [] [] t8009 = true := by
  dsimp only [t8009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17184_ok]
  decide +kernel
def t8008 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t8008_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,0,4,0,2] [6] [] t8008 = true := by
  decide +kernel
def t3060 : CertTree := (.conflictDup 0 2 9 11)
theorem t3060_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,0,0,4,2] [] [] t3060 = true := by
  decide +kernel
def t3059 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t3059_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,0,4,2] [5] [] t3059 = true := by
  decide +kernel
def t3058 : CertTree := (.branch false t8022 [(1,t8023),(2,t8024),(3,t8025),(4,t8026),(6,t8027),(7,t8028)])
theorem t3058_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,4,5,2] [] [] t3058 = true := by
  dsimp only [t3058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8022_ok,t8023_ok,t8024_ok,t8025_ok,t8026_ok,t8027_ok,t8028_ok]
  decide +kernel
def t3057 : CertTree := (.branch false t8015 [(1,t8016),(2,t8017),(3,t8018),(4,t8019),(6,t8020),(9,t8021)])
theorem t3057_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,5,4,0,2] [] [] t3057 = true := by
  dsimp only [t3057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8015_ok,t8016_ok,t8017_ok,t8018_ok,t8019_ok,t8020_ok,t8021_ok]
  decide +kernel
def t3056 : CertTree := (.branch false t8008 [(1,t8009),(2,t8010),(3,t8011),(4,t8012),(7,t8013),(9,t8014)])
theorem t3056_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,0,4,0,2] [] [] t3056 = true := by
  dsimp only [t3056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8008_ok,t8009_ok,t8010_ok,t8011_ok,t8012_ok,t8013_ok,t8014_ok]
  decide +kernel
end Pure12L85
