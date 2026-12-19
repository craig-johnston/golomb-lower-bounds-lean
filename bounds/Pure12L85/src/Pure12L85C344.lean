import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t195824 : CertTree := (.conflictDup 6 8 8 10)
theorem t195824_ok : checkTreeNode 12 85 14 [1,11,9,5,0,4,3,13,10,6,2] [] [] t195824 = true := by
  decide +kernel
def t195823 : CertTree := (.conflictDup 3 5 8 11)
theorem t195823_ok : checkTreeNode 12 85 14 [1,11,9,5,13,4,3,0,10,6,2] [] [] t195823 = true := by
  decide +kernel
def t195822 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195822_ok : checkTreeNode 12 85 14 [1,11,9,5,0,4,3,0,10,6,2] [13] [] t195822 = true := by
  decide +kernel
def t195821 : CertTree := (.conflictDup 1 3 8 11)
theorem t195821_ok : checkTreeNode 12 85 14 [1,9,12,5,0,4,3,11,13,6,2] [] [] t195821 = true := by
  decide +kernel
def t195820 : CertTree := (.conflictDup 3 5 5 8)
theorem t195820_ok : checkTreeNode 12 85 14 [1,9,12,5,13,4,3,11,0,6,2] [] [] t195820 = true := by
  decide +kernel
def t195819 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195819_ok : checkTreeNode 12 85 14 [1,9,12,5,0,4,3,11,0,6,2] [13] [] t195819 = true := by
  decide +kernel
def t195818 : CertTree := (.conflictDup 0 3 8 11)
theorem t195818_ok : checkTreeNode 12 85 14 [1,9,11,5,0,4,3,12,13,6,2] [] [] t195818 = true := by
  decide +kernel
def t195817 : CertTree := (.conflictDup 1 3 4 7)
theorem t195817_ok : checkTreeNode 12 85 14 [1,9,11,5,13,4,3,12,0,6,2] [] [] t195817 = true := by
  decide +kernel
def t195816 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195816_ok : checkTreeNode 12 85 14 [1,9,11,5,0,4,3,12,0,6,2] [13] [] t195816 = true := by
  decide +kernel
def t195815 : CertTree := (.conflictDup 5 8 8 11)
theorem t195815_ok : checkTreeNode 12 85 14 [1,10,5,9,0,4,3,13,12,6,2] [] [] t195815 = true := by
  decide +kernel
def t195814 : CertTree := (.conflictDup 4 7 8 11)
theorem t195814_ok : checkTreeNode 12 85 14 [1,10,5,9,13,4,3,0,12,6,2] [] [] t195814 = true := by
  decide +kernel
def t195813 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195813_ok : checkTreeNode 12 85 14 [1,10,5,9,0,4,3,0,12,6,2] [13] [] t195813 = true := by
  decide +kernel
def t175352 : CertTree := (.conflictDup 6 8 8 10)
theorem t175352_ok : checkTreeNode 12 85 13 [1,10,0,5,0,4,3,12,9,6,2] [] [] t175352 = true := by
  decide +kernel
def t175351 : CertTree := (.conflictDup 3 5 8 11)
theorem t175351_ok : checkTreeNode 12 85 13 [1,10,0,5,12,4,3,0,9,6,2] [] [] t175351 = true := by
  decide +kernel
def t175350 : CertTree := (.conflictDup 2 4 8 11)
theorem t175350_ok : checkTreeNode 12 85 13 [1,10,12,5,0,4,3,0,9,6,2] [] [] t175350 = true := by
  decide +kernel
def t175349 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175349_ok : checkTreeNode 12 85 13 [1,10,0,5,0,4,3,0,9,6,2] [12] [] t175349 = true := by
  decide +kernel
def t175348 : CertTree := (.branch false t195822 [(4,t195823),(7,t195824)])
theorem t175348_ok : checkTreeNode 12 85 13 [1,11,9,5,0,4,3,0,10,6,2] [] [] t175348 = true := by
  dsimp only [t175348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195822_ok,t195823_ok,t195824_ok]
  decide +kernel
def t175347 : CertTree := (.conflictDup 0 3 8 11)
theorem t175347_ok : checkTreeNode 12 85 13 [1,10,9,5,0,4,3,0,12,6,2] [] [] t175347 = true := by
  decide +kernel
def t175346 : CertTree := (.conflictDup 1 3 5 8)
theorem t175346_ok : checkTreeNode 12 85 13 [1,10,9,5,0,4,3,12,0,6,2] [] [] t175346 = true := by
  decide +kernel
def t175345 : CertTree := (.conflictDup 1 3 4 7)
theorem t175345_ok : checkTreeNode 12 85 13 [1,10,9,5,12,4,3,0,0,6,2] [] [] t175345 = true := by
  decide +kernel
def t175344 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175344_ok : checkTreeNode 12 85 13 [1,10,9,5,0,4,3,0,0,6,2] [12] [] t175344 = true := by
  decide +kernel
def t175343 : CertTree := (.conflictDup 5 8 8 11)
theorem t175343_ok : checkTreeNode 12 85 13 [1,9,0,5,0,4,3,12,11,6,2] [] [] t175343 = true := by
  decide +kernel
def t175342 : CertTree := (.conflictDup 4 7 8 11)
theorem t175342_ok : checkTreeNode 12 85 13 [1,9,0,5,12,4,3,0,11,6,2] [] [] t175342 = true := by
  decide +kernel
def t175341 : CertTree := (.conflictDup 2 4 8 10)
theorem t175341_ok : checkTreeNode 12 85 13 [1,9,12,5,0,4,3,0,11,6,2] [] [] t175341 = true := by
  decide +kernel
def t175340 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175340_ok : checkTreeNode 12 85 13 [1,9,0,5,0,4,3,0,11,6,2] [12] [] t175340 = true := by
  decide +kernel
def t175339 : CertTree := (.conflictDup 5 8 8 10)
theorem t175339_ok : checkTreeNode 12 85 13 [1,9,0,5,0,4,3,11,12,6,2] [] [] t175339 = true := by
  decide +kernel
def t175338 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t175338_ok : checkTreeNode 12 85 13 [1,9,0,5,12,4,3,11,0,6,2] [] [] t175338 = true := by
  decide +kernel
def t175337 : CertTree := (.branch false t195819 [(4,t195820),(8,t195821)])
theorem t175337_ok : checkTreeNode 12 85 13 [1,9,12,5,0,4,3,11,0,6,2] [] [] t175337 = true := by
  dsimp only [t175337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195819_ok,t195820_ok,t195821_ok]
  decide +kernel
def t175336 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175336_ok : checkTreeNode 12 85 13 [1,9,0,5,0,4,3,11,0,6,2] [12] [] t175336 = true := by
  decide +kernel
def t175335 : CertTree := (.conflictDup 1 3 8 11)
theorem t175335_ok : checkTreeNode 12 85 13 [1,9,11,5,0,4,3,0,12,6,2] [] [] t175335 = true := by
  decide +kernel
def t175334 : CertTree := (.branch false t195816 [(4,t195817),(8,t195818)])
theorem t175334_ok : checkTreeNode 12 85 13 [1,9,11,5,0,4,3,12,0,6,2] [] [] t175334 = true := by
  dsimp only [t175334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195816_ok,t195817_ok,t195818_ok]
  decide +kernel
def t175333 : CertTree := (.conflictDup 2 4 4 6)
theorem t175333_ok : checkTreeNode 12 85 13 [1,9,11,5,12,4,3,0,0,6,2] [] [] t175333 = true := by
  decide +kernel
def t175332 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175332_ok : checkTreeNode 12 85 13 [1,9,11,5,0,4,3,0,0,6,2] [12] [] t175332 = true := by
  decide +kernel
def t175331 : CertTree := (.branch false t195813 [(4,t195814),(7,t195815)])
theorem t175331_ok : checkTreeNode 12 85 13 [1,10,5,9,0,4,3,0,12,6,2] [] [] t175331 = true := by
  dsimp only [t175331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195813_ok,t195814_ok,t195815_ok]
  decide +kernel
def t175330 : CertTree := (.conflictDup 1 3 6 8)
theorem t175330_ok : checkTreeNode 12 85 13 [1,10,5,9,0,4,3,12,0,6,2] [] [] t175330 = true := by
  decide +kernel
def t175329 : CertTree := (.conflictDup 0 3 4 6)
theorem t175329_ok : checkTreeNode 12 85 13 [1,10,5,9,12,4,3,0,0,6,2] [] [] t175329 = true := by
  decide +kernel
def t175328 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175328_ok : checkTreeNode 12 85 13 [1,10,5,9,0,4,3,0,0,6,2] [12] [] t175328 = true := by
  decide +kernel
def t141629 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t141629_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,3,11,5,10,2] [] [] t141629 = true := by
  decide +kernel
def t141628 : CertTree := (.conflictDup 3 5 8 11)
theorem t141628_ok : checkTreeNode 12 85 12 [1,8,0,6,11,4,3,0,5,10,2] [] [] t141628 = true := by
  decide +kernel
def t141627 : CertTree := (.conflictDup 2 4 8 11)
theorem t141627_ok : checkTreeNode 12 85 12 [1,8,11,6,0,4,3,0,5,10,2] [] [] t141627 = true := by
  decide +kernel
def t141626 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141626_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,3,0,5,10,2] [11] [] t141626 = true := by
  decide +kernel
def t141625 : CertTree := (.conflictDup 2 4 8 10)
theorem t141625_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,3,0,5,11,2] [] [] t141625 = true := by
  decide +kernel
def t141624 : CertTree := (.conflictDup 2 4 7 9)
theorem t141624_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,3,11,5,0,2] [] [] t141624 = true := by
  decide +kernel
def t141623 : CertTree := (.conflictDup 0 3 4 6)
theorem t141623_ok : checkTreeNode 12 85 12 [1,8,6,10,11,4,3,0,5,0,2] [] [] t141623 = true := by
  decide +kernel
def t141622 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t141622_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,3,0,5,0,2] [11] [] t141622 = true := by
  decide +kernel
def t141621 : CertTree := (.branch false t175349 [(2,t175350),(4,t175351),(7,t175352)])
theorem t141621_ok : checkTreeNode 12 85 12 [1,10,0,5,0,4,3,0,9,6,2] [] [] t141621 = true := by
  dsimp only [t141621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175349_ok,t175350_ok,t175351_ok,t175352_ok]
  decide +kernel
def t141620 : CertTree := (.conflictDup 5 8 8 11)
theorem t141620_ok : checkTreeNode 12 85 12 [1,0,9,5,0,4,3,11,10,6,2] [] [] t141620 = true := by
  decide +kernel
def t141619 : CertTree := (.conflictDup 4 7 8 11)
theorem t141619_ok : checkTreeNode 12 85 12 [1,0,9,5,11,4,3,0,10,6,2] [] [] t141619 = true := by
  decide +kernel
def t141618 : CertTree := (.advance 0 2 t175348)
theorem t141618_ok : checkTreeNode 12 85 12 [1,11,9,5,0,4,3,0,10,6,2] [] [] t141618 = true := by
  dsimp only [t141618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175348_ok]
  decide +kernel
def t141617 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141617_ok : checkTreeNode 12 85 12 [1,0,9,5,0,4,3,0,10,6,2] [11] [] t141617 = true := by
  decide +kernel
def t141616 : CertTree := (.branch false t175344 [(4,t175345),(7,t175346),(8,t175347)])
theorem t141616_ok : checkTreeNode 12 85 12 [1,10,9,5,0,4,3,0,0,6,2] [] [] t141616 = true := by
  dsimp only [t141616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175344_ok,t175345_ok,t175346_ok,t175347_ok]
  decide +kernel
def t141615 : CertTree := (.branch false t175340 [(2,t175341),(4,t175342),(7,t175343)])
theorem t141615_ok : checkTreeNode 12 85 12 [1,9,0,5,0,4,3,0,11,6,2] [] [] t141615 = true := by
  dsimp only [t141615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175340_ok,t175341_ok,t175342_ok,t175343_ok]
  decide +kernel
def t141614 : CertTree := (.branch false t175336 [(2,t175337),(4,t175338),(8,t175339)])
theorem t141614_ok : checkTreeNode 12 85 12 [1,9,0,5,0,4,3,11,0,6,2] [] [] t141614 = true := by
  dsimp only [t141614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175336_ok,t175337_ok,t175338_ok,t175339_ok]
  decide +kernel
def t141613 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2)] [])
theorem t141613_ok : checkTreeNode 12 85 12 [1,9,0,5,11,4,3,0,0,6,2] [] [] t141613 = true := by
  decide +kernel
def t141612 : CertTree := (.branch false t175332 [(4,t175333),(7,t175334),(8,t175335)])
theorem t141612_ok : checkTreeNode 12 85 12 [1,9,11,5,0,4,3,0,0,6,2] [] [] t141612 = true := by
  dsimp only [t141612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175332_ok,t175333_ok,t175334_ok,t175335_ok]
  decide +kernel
def t141611 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141611_ok : checkTreeNode 12 85 12 [1,9,0,5,0,4,3,0,0,6,2] [11] [] t141611 = true := by
  decide +kernel
def t141610 : CertTree := (.conflictDup 5 8 8 11)
theorem t141610_ok : checkTreeNode 12 85 12 [1,0,5,9,0,4,3,11,10,6,2] [] [] t141610 = true := by
  decide +kernel
def t141609 : CertTree := (.conflictDup 4 7 8 11)
theorem t141609_ok : checkTreeNode 12 85 12 [1,0,5,9,11,4,3,0,10,6,2] [] [] t141609 = true := by
  decide +kernel
def t141608 : CertTree := (.conflictDup 1 3 8 10)
theorem t141608_ok : checkTreeNode 12 85 12 [1,11,5,9,0,4,3,0,10,6,2] [] [] t141608 = true := by
  decide +kernel
def t141607 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141607_ok : checkTreeNode 12 85 12 [1,0,5,9,0,4,3,0,10,6,2] [11] [] t141607 = true := by
  decide +kernel
def t141606 : CertTree := (.branch false t175328 [(4,t175329),(7,t175330),(8,t175331)])
theorem t141606_ok : checkTreeNode 12 85 12 [1,10,5,9,0,4,3,0,0,6,2] [] [] t141606 = true := by
  dsimp only [t141606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175328_ok,t175329_ok,t175330_ok,t175331_ok]
  decide +kernel
def t102702 : CertTree := (.branch false t141626 [(2,t141627),(4,t141628),(7,t141629)])
theorem t102702_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,3,0,5,10,2] [] [] t102702 = true := by
  dsimp only [t102702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141626_ok,t141627_ok,t141628_ok,t141629_ok]
  decide +kernel
def t102701 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t102701_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,3,10,5,0,2] [] [] t102701 = true := by
  decide +kernel
def t102700 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102700_ok : checkTreeNode 12 85 11 [1,8,0,6,10,4,3,0,5,0,2] [] [] t102700 = true := by
  decide +kernel
def t102699 : CertTree := (.dual 6 [(1,p 0x172d49264a0e25061e3948)] [])
theorem t102699_ok : checkTreeNode 12 85 11 [1,8,10,6,0,4,3,0,5,0,2] [] [] t102699 = true := by
  decide +kernel
def t102698 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102698_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,3,0,5,0,2] [10] [] t102698 = true := by
  decide +kernel
def t102697 : CertTree := (.conflictDup 0 3 8 10)
theorem t102697_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,3,0,5,10,2] [] [] t102697 = true := by
  decide +kernel
def t102696 : CertTree := (.conflictDup 0 3 7 9)
theorem t102696_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,3,10,5,0,2] [] [] t102696 = true := by
  decide +kernel
def t102695 : CertTree := (.conflictDup 1 3 4 6)
theorem t102695_ok : checkTreeNode 12 85 11 [1,8,6,0,10,4,3,0,5,0,2] [] [] t102695 = true := by
  decide +kernel
def t102694 : CertTree := (.branch false t141622 [(4,t141623),(7,t141624),(9,t141625)])
theorem t102694_ok : checkTreeNode 12 85 11 [1,8,6,10,0,4,3,0,5,0,2] [] [] t102694 = true := by
  dsimp only [t102694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141622_ok,t141623_ok,t141624_ok,t141625_ok]
  decide +kernel
def t102693 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t102693_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,3,0,5,0,2] [10] [] t102693 = true := by
  decide +kernel
def t102692 : CertTree := (.conflictDup 5 8 8 11)
theorem t102692_ok : checkTreeNode 12 85 11 [1,0,0,5,0,4,3,10,9,6,2] [] [] t102692 = true := by
  decide +kernel
def t102691 : CertTree := (.conflictDup 4 7 8 11)
theorem t102691_ok : checkTreeNode 12 85 11 [1,0,0,5,10,4,3,0,9,6,2] [] [] t102691 = true := by
  decide +kernel
def t102690 : CertTree := (.conflictDup 2 4 8 10)
theorem t102690_ok : checkTreeNode 12 85 11 [1,0,10,5,0,4,3,0,9,6,2] [] [] t102690 = true := by
  decide +kernel
def t102689 : CertTree := (.advance 0 2 t141621)
theorem t102689_ok : checkTreeNode 12 85 11 [1,10,0,5,0,4,3,0,9,6,2] [] [] t102689 = true := by
  dsimp only [t102689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141621_ok]
  decide +kernel
def t102688 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t102688_ok : checkTreeNode 12 85 11 [1,0,0,5,0,4,3,0,9,6,2] [10] [] t102688 = true := by
  decide +kernel
def t102687 : CertTree := (.branch false t141617 [(1,t141618),(4,t141619),(7,t141620)])
theorem t102687_ok : checkTreeNode 12 85 11 [1,0,9,5,0,4,3,0,10,6,2] [] [] t102687 = true := by
  dsimp only [t102687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141617_ok,t141618_ok,t141619_ok,t141620_ok]
  decide +kernel
def t102686 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d262241481ca3162882),(1,p 0x25290a1082)] [])
theorem t102686_ok : checkTreeNode 12 85 11 [1,0,9,5,0,4,3,10,0,6,2] [] [] t102686 = true := by
  decide +kernel
def t102685 : CertTree := (.conflictDup 2 4 4 6)
theorem t102685_ok : checkTreeNode 12 85 11 [1,0,9,5,10,4,3,0,0,6,2] [] [] t102685 = true := by
  decide +kernel
def t102684 : CertTree := (.advance 0 2 t141616)
theorem t102684_ok : checkTreeNode 12 85 11 [1,10,9,5,0,4,3,0,0,6,2] [] [] t102684 = true := by
  dsimp only [t102684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141616_ok]
  decide +kernel
def t102683 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t102683_ok : checkTreeNode 12 85 11 [1,0,9,5,0,4,3,0,0,6,2] [10] [] t102683 = true := by
  decide +kernel
def t102682 : CertTree := (.branch false t141611 [(2,t141612),(4,t141613),(7,t141614),(8,t141615)])
theorem t102682_ok : checkTreeNode 12 85 11 [1,9,0,5,0,4,3,0,0,6,2] [] [] t102682 = true := by
  dsimp only [t102682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141611_ok,t141612_ok,t141613_ok,t141614_ok,t141615_ok]
  decide +kernel
def t102681 : CertTree := (.conflictDup 5 8 8 11)
theorem t102681_ok : checkTreeNode 12 85 11 [1,0,5,0,0,4,3,10,9,6,2] [] [] t102681 = true := by
  decide +kernel
def t102680 : CertTree := (.conflictDup 4 7 8 11)
theorem t102680_ok : checkTreeNode 12 85 11 [1,0,5,0,10,4,3,0,9,6,2] [] [] t102680 = true := by
  decide +kernel
def t102679 : CertTree := (.conflictDup 2 4 8 10)
theorem t102679_ok : checkTreeNode 12 85 11 [1,0,5,10,0,4,3,0,9,6,2] [] [] t102679 = true := by
  decide +kernel
def t102678 : CertTree := (.conflictDup 1 3 8 10)
theorem t102678_ok : checkTreeNode 12 85 11 [1,10,5,0,0,4,3,0,9,6,2] [] [] t102678 = true := by
  decide +kernel
def t102677 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t102677_ok : checkTreeNode 12 85 11 [1,0,5,0,0,4,3,0,9,6,2] [10] [] t102677 = true := by
  decide +kernel
def t102676 : CertTree := (.branch false t141607 [(1,t141608),(4,t141609),(7,t141610)])
theorem t102676_ok : checkTreeNode 12 85 11 [1,0,5,9,0,4,3,0,10,6,2] [] [] t102676 = true := by
  dsimp only [t102676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141607_ok,t141608_ok,t141609_ok,t141610_ok]
  decide +kernel
def t102675 : CertTree := (.dual 10003 [(366,p 0x5cb4a05a4e2d2622414820a3162882),(366,p 0x5cb4a05a4e2d262239481ca3122082),(1219,p 0x4a5214a50e1882)] [])
theorem t102675_ok : checkTreeNode 12 85 11 [1,0,5,9,0,4,3,10,0,6,2] [] [] t102675 = true := by
  decide +kernel
def t102674 : CertTree := (.conflictDup 2 4 4 6)
theorem t102674_ok : checkTreeNode 12 85 11 [1,0,5,9,10,4,3,0,0,6,2] [] [] t102674 = true := by
  decide +kernel
def t102673 : CertTree := (.advance 0 2 t141606)
theorem t102673_ok : checkTreeNode 12 85 11 [1,10,5,9,0,4,3,0,0,6,2] [] [] t102673 = true := by
  dsimp only [t102673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141606_ok]
  decide +kernel
def t102672 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t102672_ok : checkTreeNode 12 85 11 [1,0,5,9,0,4,3,0,0,6,2] [10] [] t102672 = true := by
  decide +kernel
def t102671 : CertTree := (.conflictDup 5 8 8 11)
theorem t102671_ok : checkTreeNode 12 85 11 [1,0,5,8,0,4,3,10,6,9,2] [] [] t102671 = true := by
  decide +kernel
def t102670 : CertTree := (.conflictDup 4 7 8 11)
theorem t102670_ok : checkTreeNode 12 85 11 [1,0,5,8,10,4,3,0,6,9,2] [] [] t102670 = true := by
  decide +kernel
def t102669 : CertTree := (.conflictDup 0 2 9 11)
theorem t102669_ok : checkTreeNode 12 85 11 [1,10,5,8,0,4,3,0,6,9,2] [] [] t102669 = true := by
  decide +kernel
def t102668 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t102668_ok : checkTreeNode 12 85 11 [1,0,5,8,0,4,3,0,6,9,2] [10] [] t102668 = true := by
  decide +kernel
def t102667 : CertTree := (.dual 2 [(1,p 0x44841c6922106)] [])
theorem t102667_ok : checkTreeNode 12 85 11 [1,8,5,0,0,4,3,0,6,10,2] [] [] t102667 = true := by
  decide +kernel
def t102666 : CertTree := (.conflictDup 1 3 6 8)
theorem t102666_ok : checkTreeNode 12 85 11 [1,8,5,0,0,4,3,10,6,0,2] [] [] t102666 = true := by
  decide +kernel
def t102665 : CertTree := (.conflictDup 0 3 4 6)
theorem t102665_ok : checkTreeNode 12 85 11 [1,8,5,0,10,4,3,0,6,0,2] [] [] t102665 = true := by
  decide +kernel
def t102664 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t102664_ok : checkTreeNode 12 85 11 [1,8,5,10,0,4,3,0,6,0,2] [] [] t102664 = true := by
  decide +kernel
def t102663 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t102663_ok : checkTreeNode 12 85 11 [1,8,5,0,0,4,3,0,6,0,2] [10] [] t102663 = true := by
  decide +kernel
def t64725 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t64725_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,3,9,5,8,2] [] [] t64725 = true := by
  decide +kernel
def t64724 : CertTree := (.conflictDup 3 5 8 11)
theorem t64724_ok : checkTreeNode 12 85 10 [1,0,0,6,9,4,3,0,5,8,2] [] [] t64724 = true := by
  decide +kernel
def t64723 : CertTree := (.conflictDup 2 4 8 11)
theorem t64723_ok : checkTreeNode 12 85 10 [1,0,9,6,0,4,3,0,5,8,2] [] [] t64723 = true := by
  decide +kernel
def t64722 : CertTree := (.conflictDup 0 2 9 11)
theorem t64722_ok : checkTreeNode 12 85 10 [1,9,0,6,0,4,3,0,5,8,2] [] [] t64722 = true := by
  decide +kernel
def t64721 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t64721_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,3,0,5,8,2] [9] [] t64721 = true := by
  decide +kernel
def t64720 : CertTree := (.conflictDup 2 4 8 10)
theorem t64720_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,3,0,5,9,2] [] [] t64720 = true := by
  decide +kernel
def t64719 : CertTree := (.conflictDup 2 4 7 9)
theorem t64719_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,3,9,5,0,2] [] [] t64719 = true := by
  decide +kernel
def t64718 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t64718_ok : checkTreeNode 12 85 10 [1,0,8,6,9,4,3,0,5,0,2] [] [] t64718 = true := by
  decide +kernel
def t64717 : CertTree := (.dual 10003 [(556,p 0x2e5a924c941c4a0c3c72903146),(1111,p 0x172d49264a0e25061e3148),(3333,p 0x5294)] [])
theorem t64717_ok : checkTreeNode 12 85 10 [1,9,8,6,0,4,3,0,5,0,2] [] [] t64717 = true := by
  decide +kernel
def t64716 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t64716_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,3,0,5,0,2] [9] [] t64716 = true := by
  decide +kernel
def t64715 : CertTree := (.branch false t102698 [(2,t102699),(4,t102700),(7,t102701),(9,t102702)])
theorem t64715_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,3,0,5,0,2] [] [] t64715 = true := by
  dsimp only [t64715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102698_ok,t102699_ok,t102700_ok,t102701_ok,t102702_ok]
  decide +kernel
def t64714 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64714_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,3,9,5,8,2] [] [] t64714 = true := by
  decide +kernel
def t64713 : CertTree := (.conflictDup 4 6 8 10)
theorem t64713_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,3,0,5,8,2] [] [] t64713 = true := by
  decide +kernel
def t64712 : CertTree := (.conflictDup 2 4 8 11)
theorem t64712_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,3,0,5,8,2] [] [] t64712 = true := by
  decide +kernel
def t64711 : CertTree := (.conflictDup 0 2 9 11)
theorem t64711_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,3,0,5,8,2] [] [] t64711 = true := by
  decide +kernel
def t64710 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t64710_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,3,0,5,8,2] [9] [] t64710 = true := by
  decide +kernel
def t64709 : CertTree := (.conflictDup 2 4 8 10)
theorem t64709_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,3,0,5,9,2] [] [] t64709 = true := by
  decide +kernel
def t64708 : CertTree := (.conflictDup 2 4 7 9)
theorem t64708_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,3,9,5,0,2] [] [] t64708 = true := by
  decide +kernel
def t64707 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t64707_ok : checkTreeNode 12 85 10 [1,0,6,8,9,4,3,0,5,0,2] [] [] t64707 = true := by
  decide +kernel
def t64706 : CertTree := (.dual 10003 [(556,p 0x2e5a924c941c4a0c3c72903146),(1111,p 0x172d49264a0e25061e3148),(3333,p 0x5294)] [])
theorem t64706_ok : checkTreeNode 12 85 10 [1,9,6,8,0,4,3,0,5,0,2] [] [] t64706 = true := by
  decide +kernel
def t64705 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t64705_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,3,0,5,0,2] [9] [] t64705 = true := by
  decide +kernel
def t64704 : CertTree := (.branch false t102693 [(3,t102694),(4,t102695),(7,t102696),(9,t102697)])
theorem t64704_ok : checkTreeNode 12 85 10 [1,8,6,0,0,4,3,0,5,0,2] [] [] t64704 = true := by
  dsimp only [t64704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102693_ok,t102694_ok,t102695_ok,t102696_ok,t102697_ok]
  decide +kernel
def t64703 : CertTree := (.branch false t102688 [(1,t102689),(2,t102690),(4,t102691),(7,t102692)])
theorem t64703_ok : checkTreeNode 12 85 10 [1,0,0,5,0,4,3,0,9,6,2] [] [] t64703 = true := by
  dsimp only [t64703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102688_ok,t102689_ok,t102690_ok,t102691_ok,t102692_ok]
  decide +kernel
def t64702 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829079a3082),(625,p 0xb96940b49c5a4c4482907922082),(1667,p 0x38a1082)] [])
theorem t64702_ok : checkTreeNode 12 85 10 [1,0,0,5,0,4,3,9,0,6,2] [] [] t64702 = true := by
  decide +kernel
def t64701 : CertTree := (.dual 10001 [(250,p 0xbae5a0e2d0616828941079e3882),(1417,p 0x2e890838841848e1882),(583,p 0x1744841c38a1082),(83,p 0x21080a1082)] [])
theorem t64701_ok : checkTreeNode 12 85 10 [1,0,0,5,9,4,3,0,0,6,2] [] [] t64701 = true := by
  decide +kernel
def t64700 : CertTree := (.branch false t102683 [(1,t102684),(4,t102685),(7,t102686),(8,t102687)])
theorem t64700_ok : checkTreeNode 12 85 10 [1,0,9,5,0,4,3,0,0,6,2] [] [] t64700 = true := by
  dsimp only [t64700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102683_ok,t102684_ok,t102685_ok,t102686_ok,t102687_ok]
  decide +kernel
def t64699 : CertTree := (.advance 0 2 t102682)
theorem t64699_ok : checkTreeNode 12 85 10 [1,9,0,5,0,4,3,0,0,6,2] [] [] t64699 = true := by
  dsimp only [t64699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102682_ok]
  decide +kernel
def t64698 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t64698_ok : checkTreeNode 12 85 10 [1,0,0,5,0,4,3,0,0,6,2] [9] [] t64698 = true := by
  decide +kernel
def t64697 : CertTree := (.conflictDup 5 8 8 11)
theorem t64697_ok : checkTreeNode 12 85 10 [1,0,0,5,0,4,3,9,6,8,2] [] [] t64697 = true := by
  decide +kernel
def t64696 : CertTree := (.conflictDup 4 7 8 11)
theorem t64696_ok : checkTreeNode 12 85 10 [1,0,0,5,9,4,3,0,6,8,2] [] [] t64696 = true := by
  decide +kernel
def t64695 : CertTree := (.conflictDup 2 4 8 10)
theorem t64695_ok : checkTreeNode 12 85 10 [1,0,9,5,0,4,3,0,6,8,2] [] [] t64695 = true := by
  decide +kernel
def t64694 : CertTree := (.conflictDup 0 2 9 11)
theorem t64694_ok : checkTreeNode 12 85 10 [1,9,0,5,0,4,3,0,6,8,2] [] [] t64694 = true := by
  decide +kernel
def t64693 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t64693_ok : checkTreeNode 12 85 10 [1,0,0,5,0,4,3,0,6,8,2] [9] [] t64693 = true := by
  decide +kernel
def t64692 : CertTree := (.dual 10000 [(1111,p 0x2e520e25061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t64692_ok : checkTreeNode 12 85 10 [1,0,6,5,0,4,3,0,9,8,2] [] [] t64692 = true := by
  decide +kernel
def t64691 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca3162882),(294,p 0x5cb4a05a4e25261e394818a3122082),(1765,p 0xa1082)] [])
theorem t64691_ok : checkTreeNode 12 85 10 [1,0,6,5,0,4,3,9,0,8,2] [] [] t64691 = true := by
  decide +kernel
def t64690 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64690_ok : checkTreeNode 12 85 10 [1,0,6,5,9,4,3,0,0,8,2] [] [] t64690 = true := by
  decide +kernel
def t64689 : CertTree := (.conflictDup 0 2 9 11)
theorem t64689_ok : checkTreeNode 12 85 10 [1,9,6,5,0,4,3,0,0,8,2] [] [] t64689 = true := by
  decide +kernel
def t64688 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t64688_ok : checkTreeNode 12 85 10 [1,0,6,5,0,4,3,0,0,8,2] [9] [] t64688 = true := by
  decide +kernel
def t64687 : CertTree := (.branch false t102677 [(1,t102678),(3,t102679),(4,t102680),(7,t102681)])
theorem t64687_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,3,0,9,6,2] [] [] t64687 = true := by
  dsimp only [t64687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102677_ok,t102678_ok,t102679_ok,t102680_ok,t102681_ok]
  decide +kernel
def t64686 : CertTree := (.dual 10000 [(714,p 0xb96940b49c5a4c44f1c83122082),(715,p 0x4a523c910830e1882),(714,p 0x4a522c910830e1882)] [])
theorem t64686_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,3,9,0,6,2] [] [] t64686 = true := by
  decide +kernel
def t64685 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061682911c831e3882),(416,p 0x5d1210710830b10830e1882),(417,p 0x5d1210710830910830e1882),(417,p 0xb90840910830e1882)] [])
theorem t64685_ok : checkTreeNode 12 85 10 [1,0,5,0,9,4,3,0,0,6,2] [] [] t64685 = true := by
  decide +kernel
def t64684 : CertTree := (.branch false t102672 [(1,t102673),(4,t102674),(7,t102675),(8,t102676)])
theorem t64684_ok : checkTreeNode 12 85 10 [1,0,5,9,0,4,3,0,0,6,2] [] [] t64684 = true := by
  dsimp only [t64684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102672_ok,t102673_ok,t102674_ok,t102675_ok,t102676_ok]
  decide +kernel
def t64683 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t64683_ok : checkTreeNode 12 85 10 [1,9,5,0,0,4,3,0,0,6,2] [] [] t64683 = true := by
  decide +kernel
def t64682 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t64682_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,3,0,0,6,2] [9] [] t64682 = true := by
  decide +kernel
def t64681 : CertTree := (.conflictDup 5 8 8 11)
theorem t64681_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,3,9,6,8,2] [] [] t64681 = true := by
  decide +kernel
def t64680 : CertTree := (.conflictDup 4 7 8 11)
theorem t64680_ok : checkTreeNode 12 85 10 [1,0,5,0,9,4,3,0,6,8,2] [] [] t64680 = true := by
  decide +kernel
def t64679 : CertTree := (.conflictDup 2 4 8 10)
theorem t64679_ok : checkTreeNode 12 85 10 [1,0,5,9,0,4,3,0,6,8,2] [] [] t64679 = true := by
  decide +kernel
def t64678 : CertTree := (.conflictDup 0 2 9 11)
theorem t64678_ok : checkTreeNode 12 85 10 [1,9,5,0,0,4,3,0,6,8,2] [] [] t64678 = true := by
  decide +kernel
def t64677 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t64677_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,3,0,6,8,2] [9] [] t64677 = true := by
  decide +kernel
def t64676 : CertTree := (.branch false t102668 [(1,t102669),(4,t102670),(7,t102671)])
theorem t64676_ok : checkTreeNode 12 85 10 [1,0,5,8,0,4,3,0,6,9,2] [] [] t64676 = true := by
  dsimp only [t64676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102668_ok,t102669_ok,t102670_ok,t102671_ok]
  decide +kernel
def t64675 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394818a3162882),(1,p 0x2e5a922d481e314814a3122082),(2,p 0x172d4916a40f18a4122082),(3,p 0xb96a48d14a40e1882),(1,p 0x5a9414a50a1082)] [])
theorem t64675_ok : checkTreeNode 12 85 10 [1,0,5,8,0,4,3,9,6,0,2] [] [] t64675 = true := by
  decide +kernel
def t64674 : CertTree := (.conflictDup 2 4 4 6)
theorem t64674_ok : checkTreeNode 12 85 10 [1,0,5,8,9,4,3,0,6,0,2] [] [] t64674 = true := by
  decide +kernel
def t64673 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64673_ok : checkTreeNode 12 85 10 [1,9,5,8,0,4,3,0,6,0,2] [] [] t64673 = true := by
  decide +kernel
def t64672 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t64672_ok : checkTreeNode 12 85 10 [1,0,5,8,0,4,3,0,6,0,2] [9] [] t64672 = true := by
  decide +kernel
def t64671 : CertTree := (.branch false t102663 [(3,t102664),(4,t102665),(7,t102666),(9,t102667)])
theorem t64671_ok : checkTreeNode 12 85 10 [1,8,5,0,0,4,3,0,6,0,2] [] [] t64671 = true := by
  dsimp only [t64671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102663_ok,t102664_ok,t102665_ok,t102666_ok,t102667_ok]
  decide +kernel
def t64670 : CertTree := (.dual 10000 [(1111,p 0x2e520e25061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t64670_ok : checkTreeNode 12 85 10 [1,0,5,6,0,4,3,0,9,8,2] [] [] t64670 = true := by
  decide +kernel
def t64669 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca3162882),(294,p 0x5cb4a05a4e25261e394818a3122082),(1765,p 0xa1082)] [])
theorem t64669_ok : checkTreeNode 12 85 10 [1,0,5,6,0,4,3,9,0,8,2] [] [] t64669 = true := by
  decide +kernel
def t64668 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64668_ok : checkTreeNode 12 85 10 [1,0,5,6,9,4,3,0,0,8,2] [] [] t64668 = true := by
  decide +kernel
def t64667 : CertTree := (.conflictDup 0 2 9 11)
theorem t64667_ok : checkTreeNode 12 85 10 [1,9,5,6,0,4,3,0,0,8,2] [] [] t64667 = true := by
  decide +kernel
def t64666 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t64666_ok : checkTreeNode 12 85 10 [1,0,5,6,0,4,3,0,0,8,2] [9] [] t64666 = true := by
  decide +kernel
def t34650 : CertTree := (.branch false t64721 [(1,t64722),(2,t64723),(4,t64724),(7,t64725)])
theorem t34650_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,3,0,5,8,2] [] [] t34650 = true := by
  dsimp only [t34650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64721_ok,t64722_ok,t64723_ok,t64724_ok,t64725_ok]
  decide +kernel
def t34649 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t34649_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,3,8,5,0,2] [] [] t34649 = true := by
  decide +kernel
def t34648 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t34648_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,3,0,5,0,2] [] [] t34648 = true := by
  decide +kernel
def t34647 : CertTree := (.branch false t64716 [(1,t64717),(4,t64718),(7,t64719),(9,t64720)])
theorem t34647_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,3,0,5,0,2] [] [] t34647 = true := by
  dsimp only [t34647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64716_ok,t64717_ok,t64718_ok,t64719_ok,t64720_ok]
  decide +kernel
def t34646 : CertTree := (.advance 0 2 t64715)
theorem t34646_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,3,0,5,0,2] [] [] t34646 = true := by
  dsimp only [t34646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64715_ok]
  decide +kernel
def t34645 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34645_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,3,0,5,0,2] [8] [] t34645 = true := by
  decide +kernel
def t34644 : CertTree := (.branch false t64710 [(1,t64711),(3,t64712),(4,t64713),(7,t64714)])
theorem t34644_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,3,0,5,8,2] [] [] t34644 = true := by
  dsimp only [t34644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64710_ok,t64711_ok,t64712_ok,t64713_ok,t64714_ok]
  decide +kernel
def t34643 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t34643_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,3,8,5,0,2] [] [] t34643 = true := by
  decide +kernel
def t34642 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e2d0612828f1c831a3082),(1111,p 0x172d4922420e14840e1882)] [])
theorem t34642_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,3,0,5,0,2] [] [] t34642 = true := by
  decide +kernel
def t34641 : CertTree := (.branch false t64705 [(1,t64706),(4,t64707),(7,t64708),(9,t64709)])
theorem t34641_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,3,0,5,0,2] [] [] t34641 = true := by
  dsimp only [t34641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64705_ok,t64706_ok,t64707_ok,t64708_ok,t64709_ok]
  decide +kernel
def t34640 : CertTree := (.advance 0 2 t64704)
theorem t34640_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,3,0,5,0,2] [] [] t34640 = true := by
  dsimp only [t34640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64704_ok]
  decide +kernel
def t34639 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t34639_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,3,0,5,0,2] [8] [] t34639 = true := by
  decide +kernel
def t34638 : CertTree := (.branch false t64698 [(1,t64699),(2,t64700),(4,t64701),(7,t64702),(8,t64703)])
theorem t34638_ok : checkTreeNode 12 85 9 [1,0,0,5,0,4,3,0,0,6,2] [] [] t34638 = true := by
  dsimp only [t34638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64698_ok,t64699_ok,t64700_ok,t64701_ok,t64702_ok,t64703_ok]
  decide +kernel
def t34637 : CertTree := (.branch false t64693 [(1,t64694),(2,t64695),(4,t64696),(7,t64697)])
theorem t34637_ok : checkTreeNode 12 85 9 [1,0,0,5,0,4,3,0,6,8,2] [] [] t34637 = true := by
  dsimp only [t34637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64693_ok,t64694_ok,t64695_ok,t64696_ok,t64697_ok]
  decide +kernel
def t34636 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t34636_ok : checkTreeNode 12 85 9 [1,0,0,5,0,4,3,8,6,0,2] [] [] t34636 = true := by
  decide +kernel
def t34635 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t34635_ok : checkTreeNode 12 85 9 [1,0,0,5,8,4,3,0,6,0,2] [] [] t34635 = true := by
  decide +kernel
def t34634 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e394814a3122082),(714,p 0x2d4a0a1082)] [])
theorem t34634_ok : checkTreeNode 12 85 9 [1,0,8,5,0,4,3,0,6,0,2] [] [] t34634 = true := by
  decide +kernel
def t34633 : CertTree := (.dual 10002 [(1667,p 0x172d49264a0e25061e394824418820c2),(3333,p 0x5294)] [])
theorem t34633_ok : checkTreeNode 12 85 9 [1,8,0,5,0,4,3,0,6,0,2] [] [] t34633 = true := by
  decide +kernel
def t34632 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34632_ok : checkTreeNode 12 85 9 [1,0,0,5,0,4,3,0,6,0,2] [8] [] t34632 = true := by
  decide +kernel
def t34631 : CertTree := (.branch false t64688 [(1,t64689),(4,t64690),(7,t64691),(8,t64692)])
theorem t34631_ok : checkTreeNode 12 85 9 [1,0,6,5,0,4,3,0,0,8,2] [] [] t34631 = true := by
  dsimp only [t34631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64688_ok,t64689_ok,t64690_ok,t64691_ok,t64692_ok]
  decide +kernel
def t34630 : CertTree := (.dual 10002 [(857,p 0x172d492e520e25061e394818a3122082),(143,p 0x172d49264a0e25061e394818a3122082),(143,p 0x172d49264a0e21061e394818a3122082),(143,p 0x172d49264a0e21061e314814a3122082),(1143,p 0x2d4a0a1082)] [])
theorem t34630_ok : checkTreeNode 12 85 9 [1,0,6,5,0,4,3,0,8,0,2] [] [] t34630 = true := by
  decide +kernel
def t34629 : CertTree := (.conflictDup 2 4 6 8)
theorem t34629_ok : checkTreeNode 12 85 9 [1,0,6,5,0,4,3,8,0,0,2] [] [] t34629 = true := by
  decide +kernel
def t34628 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c2105162882),(1,p 0x2ebae4a0e2106122082),(2,p 0x2ebae420e2106122082),(3,p 0x175d121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t34628_ok : checkTreeNode 12 85 9 [1,0,6,5,8,4,3,0,0,0,2] [] [] t34628 = true := by
  decide +kernel
def t34627 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t34627_ok : checkTreeNode 12 85 9 [1,8,6,5,0,4,3,0,0,0,2] [] [] t34627 = true := by
  decide +kernel
def t34626 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34626_ok : checkTreeNode 12 85 9 [1,0,6,5,0,4,3,0,0,0,2] [8] [] t34626 = true := by
  decide +kernel
def t34625 : CertTree := (.branch false t64682 [(1,t64683),(3,t64684),(4,t64685),(7,t64686),(8,t64687)])
theorem t34625_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,3,0,0,6,2] [] [] t34625 = true := by
  dsimp only [t34625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64682_ok,t64683_ok,t64684_ok,t64685_ok,t64686_ok,t64687_ok]
  decide +kernel
def t34624 : CertTree := (.branch false t64677 [(1,t64678),(3,t64679),(4,t64680),(7,t64681)])
theorem t34624_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,3,0,6,8,2] [] [] t34624 = true := by
  dsimp only [t34624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64677_ok,t64678_ok,t64679_ok,t64680_ok,t64681_ok]
  decide +kernel
def t34623 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t34623_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,3,8,6,0,2] [] [] t34623 = true := by
  decide +kernel
def t34622 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e2d0612828f1c831a3082),(1111,p 0x172d4922420e14840e1882)] [])
theorem t34622_ok : checkTreeNode 12 85 9 [1,0,5,0,8,4,3,0,6,0,2] [] [] t34622 = true := by
  decide +kernel
def t34621 : CertTree := (.branch false t64672 [(1,t64673),(4,t64674),(7,t64675),(9,t64676)])
theorem t34621_ok : checkTreeNode 12 85 9 [1,0,5,8,0,4,3,0,6,0,2] [] [] t34621 = true := by
  dsimp only [t34621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64672_ok,t64673_ok,t64674_ok,t64675_ok,t64676_ok]
  decide +kernel
def t34620 : CertTree := (.advance 0 2 t64671)
theorem t34620_ok : checkTreeNode 12 85 9 [1,8,5,0,0,4,3,0,6,0,2] [] [] t34620 = true := by
  dsimp only [t34620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64671_ok]
  decide +kernel
def t34619 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t34619_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,3,0,6,0,2] [8] [] t34619 = true := by
  decide +kernel
def t34618 : CertTree := (.branch false t64666 [(1,t64667),(4,t64668),(7,t64669),(8,t64670)])
theorem t34618_ok : checkTreeNode 12 85 9 [1,0,5,6,0,4,3,0,0,8,2] [] [] t34618 = true := by
  dsimp only [t34618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64666_ok,t64667_ok,t64668_ok,t64669_ok,t64670_ok]
  decide +kernel
def t34617 : CertTree := (.dual 10002 [(857,p 0x172d492e520e25061e394818a3122082),(143,p 0x172d49264a0e25061e394818a3122082),(143,p 0x172d49264a0e21061e394818a3122082),(143,p 0x172d49264a0e21061e314814a3122082),(1143,p 0x2d4a0a1082)] [])
theorem t34617_ok : checkTreeNode 12 85 9 [1,0,5,6,0,4,3,0,8,0,2] [] [] t34617 = true := by
  decide +kernel
def t34616 : CertTree := (.conflictDup 2 4 6 8)
theorem t34616_ok : checkTreeNode 12 85 9 [1,0,5,6,0,4,3,8,0,0,2] [] [] t34616 = true := by
  decide +kernel
def t34615 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c2105162882),(1,p 0x2ebae4a0e2106122082),(2,p 0x2ebae420e2106122082),(3,p 0x175d121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t34615_ok : checkTreeNode 12 85 9 [1,0,5,6,8,4,3,0,0,0,2] [] [] t34615 = true := by
  decide +kernel
def t34614 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t34614_ok : checkTreeNode 12 85 9 [1,8,5,6,0,4,3,0,0,0,2] [] [] t34614 = true := by
  decide +kernel
def t34613 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34613_ok : checkTreeNode 12 85 9 [1,0,5,6,0,4,3,0,0,0,2] [8] [] t34613 = true := by
  decide +kernel
def t17518 : CertTree := (.branch false t34645 [(1,t34646),(2,t34647),(4,t34648),(7,t34649),(9,t34650)])
theorem t17518_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,3,0,5,0,2] [] [] t17518 = true := by
  dsimp only [t17518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34645_ok,t34646_ok,t34647_ok,t34648_ok,t34649_ok,t34650_ok]
  decide +kernel
def t17517 : CertTree := (.branch false t34639 [(1,t34640),(3,t34641),(4,t34642),(7,t34643),(9,t34644)])
theorem t17517_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,3,0,5,0,2] [] [] t17517 = true := by
  dsimp only [t17517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34639_ok,t34640_ok,t34641_ok,t34642_ok,t34643_ok,t34644_ok]
  decide +kernel
def t17516 : CertTree := (.advance 9 11 t34638)
theorem t17516_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,3,0,0,6,2] [] [] t17516 = true := by
  dsimp only [t17516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34638_ok]
  decide +kernel
def t17515 : CertTree := (.branch false t34632 [(1,t34633),(2,t34634),(4,t34635),(7,t34636),(9,t34637)])
theorem t17515_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,3,0,6,0,2] [] [] t17515 = true := by
  dsimp only [t17515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34632_ok,t34633_ok,t34634_ok,t34635_ok,t34636_ok,t34637_ok]
  decide +kernel
def t17514 : CertTree := (.branch false t34626 [(1,t34627),(4,t34628),(7,t34629),(8,t34630),(9,t34631)])
theorem t17514_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,3,0,0,0,2] [] [] t17514 = true := by
  dsimp only [t17514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34626_ok,t34627_ok,t34628_ok,t34629_ok,t34630_ok,t34631_ok]
  decide +kernel
def t17513 : CertTree := (.advance 9 11 t34625)
theorem t17513_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,3,0,0,6,2] [] [] t17513 = true := by
  dsimp only [t17513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34625_ok]
  decide +kernel
def t17512 : CertTree := (.branch false t34619 [(1,t34620),(3,t34621),(4,t34622),(7,t34623),(9,t34624)])
theorem t17512_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,3,0,6,0,2] [] [] t17512 = true := by
  dsimp only [t17512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34619_ok,t34620_ok,t34621_ok,t34622_ok,t34623_ok,t34624_ok]
  decide +kernel
def t17511 : CertTree := (.branch false t34613 [(1,t34614),(4,t34615),(7,t34616),(8,t34617),(9,t34618)])
theorem t17511_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,3,0,0,0,2] [] [] t17511 = true := by
  dsimp only [t17511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34613_ok,t34614_ok,t34615_ok,t34616_ok,t34617_ok,t34618_ok]
  decide +kernel
def t8186 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(715,p 0x842059238a1082),(2142,p 0x59238a1082),(715,p 0x18c6)] [])
theorem t8186_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,3,0,5,6,2] [] [] t8186 = true := by
  decide +kernel
def t8185 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t8185_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,3,6,5,0,2] [] [] t8185 = true := by
  decide +kernel
def t8184 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8184_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,3,0,5,0,2] [] [] t8184 = true := by
  decide +kernel
def t8183 : CertTree := (.advance 5 7 t17518)
theorem t8183_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,3,0,5,0,2] [] [] t8183 = true := by
  dsimp only [t8183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17518_ok]
  decide +kernel
def t8182 : CertTree := (.advance 5 7 t17517)
theorem t8182_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,3,0,5,0,2] [] [] t8182 = true := by
  dsimp only [t8182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17517_ok]
  decide +kernel
def t8181 : CertTree := (.conflictDup 0 2 5 7)
theorem t8181_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,3,0,5,0,2] [] [] t8181 = true := by
  decide +kernel
def t8180 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t8180_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,3,0,5,0,2] [6] [] t8180 = true := by
  decide +kernel
def t8179 : CertTree := (.advance 5 7 t17516)
theorem t8179_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,3,0,0,6,2] [] [] t8179 = true := by
  dsimp only [t8179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17516_ok]
  decide +kernel
def t8178 : CertTree := (.advance 5 7 t17515)
theorem t8178_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,3,0,6,0,2] [] [] t8178 = true := by
  dsimp only [t8178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17515_ok]
  decide +kernel
def t8177 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t8177_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,3,6,0,0,2] [] [] t8177 = true := by
  decide +kernel
def t8176 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e290614828841079a3082),(294,p 0x175d7290712830941469a3082),(294,p 0x5d74c841c38e1882),(294,p 0x175c942038e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t8176_ok : checkTreeNode 12 85 7 [1,0,0,5,6,4,3,0,0,0,2] [] [] t8176 = true := by
  decide +kernel
def t8175 : CertTree := (.advance 5 7 t17514)
theorem t8175_ok : checkTreeNode 12 85 7 [1,0,6,5,0,4,3,0,0,0,2] [] [] t8175 = true := by
  dsimp only [t8175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17514_ok]
  decide +kernel
def t8174 : CertTree := (.conflictDup 0 2 5 7)
theorem t8174_ok : checkTreeNode 12 85 7 [1,6,0,5,0,4,3,0,0,0,2] [] [] t8174 = true := by
  decide +kernel
def t8173 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t8173_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,3,0,0,0,2] [6] [] t8173 = true := by
  decide +kernel
def t8172 : CertTree := (.advance 5 7 t17513)
theorem t8172_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,3,0,0,6,2] [] [] t8172 = true := by
  dsimp only [t8172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17513_ok]
  decide +kernel
def t8171 : CertTree := (.advance 5 7 t17512)
theorem t8171_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,3,0,6,0,2] [] [] t8171 = true := by
  dsimp only [t8171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17512_ok]
  decide +kernel
def t8170 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8170_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,3,6,0,0,2] [] [] t8170 = true := by
  decide +kernel
def t8169 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t8169_ok : checkTreeNode 12 85 7 [1,0,5,0,6,4,3,0,0,0,2] [] [] t8169 = true := by
  decide +kernel
def t8168 : CertTree := (.advance 5 7 t17511)
theorem t8168_ok : checkTreeNode 12 85 7 [1,0,5,6,0,4,3,0,0,0,2] [] [] t8168 = true := by
  dsimp only [t8168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17511_ok]
  decide +kernel
def t8167 : CertTree := (.conflictDup 0 2 5 7)
theorem t8167_ok : checkTreeNode 12 85 7 [1,6,5,0,0,4,3,0,0,0,2] [] [] t8167 = true := by
  decide +kernel
def t8166 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t8166_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,3,0,0,0,2] [6] [] t8166 = true := by
  decide +kernel
def t3100 : CertTree := (.dual 48 [(2,p 0xbae5a502d272689e6962882),(1,p 0xbae5a5025272279a5922082),(2,p 0x5d72d282279a4922082),(3,p 0x172d291e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3100_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,4,0,0,2] [5] [] t3100 = true := by
  decide +kernel
def t3099 : CertTree := (.conflictDup 5 7 9 11)
theorem t3099_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,0,0,5,2] [] [] t3099 = true := by
  decide +kernel
def t3098 : CertTree := (.branch false t8180 [(1,t8181),(2,t8182),(3,t8183),(4,t8184),(7,t8185),(9,t8186)])
theorem t3098_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,0,5,0,2] [] [] t3098 = true := by
  dsimp only [t3098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8180_ok,t8181_ok,t8182_ok,t8183_ok,t8184_ok,t8185_ok,t8186_ok]
  decide +kernel
def t3097 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t3097_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,5,0,0,2] [] [] t3097 = true := by
  decide +kernel
def t3096 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t3096_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,3,0,0,0,2] [] [] t3096 = true := by
  decide +kernel
def t3095 : CertTree := (.branch false t8173 [(1,t8174),(2,t8175),(4,t8176),(7,t8177),(8,t8178),(9,t8179)])
theorem t3095_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,3,0,0,0,2] [] [] t3095 = true := by
  dsimp only [t3095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8173_ok,t8174_ok,t8175_ok,t8176_ok,t8177_ok,t8178_ok,t8179_ok]
  decide +kernel
def t3094 : CertTree := (.branch false t8166 [(1,t8167),(3,t8168),(4,t8169),(7,t8170),(8,t8171),(9,t8172)])
theorem t3094_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,3,0,0,0,2] [] [] t3094 = true := by
  dsimp only [t3094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8166_ok,t8167_ok,t8168_ok,t8169_ok,t8170_ok,t8171_ok,t8172_ok]
  decide +kernel
end Pure12L85
