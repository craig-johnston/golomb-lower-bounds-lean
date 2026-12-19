import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209407 : CertTree := (.conflictDup 0 4 7 9)
theorem t209407_ok : checkTreeNode 11 72 14 [1,3,8,10,0,2,5,13,9,6] [] [] t209407 = true := by
  decide +kernel
def t209406 : CertTree := (.conflictDup 4 6 8 10)
theorem t209406_ok : checkTreeNode 11 72 14 [1,3,8,10,13,2,5,0,9,6] [] [] t209406 = true := by
  decide +kernel
def t209405 : CertTree := (.dual 1 [] [])
theorem t209405_ok : checkTreeNode 11 72 14 [1,3,8,10,0,2,5,0,9,6] [13] [] t209405 = true := by
  decide +kernel
def t209404 : CertTree := (.conflictDup 1 4 5 8)
theorem t209404_ok : checkTreeNode 11 72 14 [1,3,8,9,0,2,5,13,10,6] [] [] t209404 = true := by
  decide +kernel
def t209403 : CertTree := (.conflictDup 1 4 4 7)
theorem t209403_ok : checkTreeNode 11 72 14 [1,3,8,9,13,2,5,0,10,6] [] [] t209403 = true := by
  decide +kernel
def t209402 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209402_ok : checkTreeNode 11 72 14 [1,3,8,9,0,2,5,0,10,6] [13] [] t209402 = true := by
  decide +kernel
def t187038 : CertTree := (.conflictDup 3 6 6 9)
theorem t187038_ok : checkTreeNode 11 72 13 [1,3,0,12,9,2,5,10,8,6] [] [] t187038 = true := by
  decide +kernel
def t187037 : CertTree := (.conflictDup 1 3 6 8)
theorem t187037_ok : checkTreeNode 11 72 13 [1,3,12,0,9,2,5,10,8,6] [] [] t187037 = true := by
  decide +kernel
def t187036 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187036_ok : checkTreeNode 11 72 13 [1,3,0,0,9,2,5,10,8,6] [12] [] t187036 = true := by
  decide +kernel
def t187035 : CertTree := (.conflictDup 3 7 7 10)
theorem t187035_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,5,12,8,6] [] [] t187035 = true := by
  decide +kernel
def t187034 : CertTree := (.conflictDup 0 3 4 7)
theorem t187034_ok : checkTreeNode 11 72 13 [1,3,12,10,9,2,5,0,8,6] [] [] t187034 = true := by
  decide +kernel
def t187033 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187033_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,5,0,8,6] [12] [] t187033 = true := by
  decide +kernel
def t187032 : CertTree := (.branch false t209405 [(4,t209406),(7,t209407)])
theorem t187032_ok : checkTreeNode 11 72 13 [1,3,8,10,0,2,5,0,9,6] [] [] t187032 = true := by
  dsimp only [t187032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209405_ok,t209406_ok,t209407_ok]
  decide +kernel
def t187031 : CertTree := (.branch false t209402 [(4,t209403),(7,t209404)])
theorem t187031_ok : checkTreeNode 11 72 13 [1,3,8,9,0,2,5,0,10,6] [] [] t187031 = true := by
  dsimp only [t187031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209402_ok,t209403_ok,t209404_ok]
  decide +kernel
def t187030 : CertTree := (.conflictDup 3 7 7 10)
theorem t187030_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,5,12,6,8] [] [] t187030 = true := by
  decide +kernel
def t187029 : CertTree := (.conflictDup 0 3 4 7)
theorem t187029_ok : checkTreeNode 11 72 13 [1,3,12,10,9,2,5,0,6,8] [] [] t187029 = true := by
  decide +kernel
def t187028 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187028_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,5,0,6,8] [12] [] t187028 = true := by
  decide +kernel
def t155901 : CertTree := (.branch false t187036 [(2,t187037),(3,t187038)])
theorem t155901_ok : checkTreeNode 11 72 12 [1,3,0,0,9,2,5,10,8,6] [] [] t155901 = true := by
  dsimp only [t155901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187036_ok,t187037_ok,t187038_ok]
  decide +kernel
def t155900 : CertTree := (.branch false t187033 [(2,t187034),(7,t187035)])
theorem t155900_ok : checkTreeNode 11 72 12 [1,3,0,10,9,2,5,0,8,6] [] [] t155900 = true := by
  dsimp only [t155900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187033_ok,t187034_ok,t187035_ok]
  decide +kernel
def t155899 : CertTree := (.conflictDup 4 7 7 9)
theorem t155899_ok : checkTreeNode 11 72 12 [1,3,0,9,11,2,5,10,8,6] [] [] t155899 = true := by
  decide +kernel
def t155898 : CertTree := (.conflictDup 1 3 8 10)
theorem t155898_ok : checkTreeNode 11 72 12 [1,3,11,9,0,2,5,10,8,6] [] [] t155898 = true := by
  decide +kernel
def t155897 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155897_ok : checkTreeNode 11 72 12 [1,3,0,9,0,2,5,10,8,6] [11] [] t155897 = true := by
  decide +kernel
def t155896 : CertTree := (.conflictDup 3 5 7 9)
theorem t155896_ok : checkTreeNode 11 72 12 [1,3,0,9,10,2,5,11,8,6] [] [] t155896 = true := by
  decide +kernel
def t155895 : CertTree := (.conflictDup 1 3 8 10)
theorem t155895_ok : checkTreeNode 11 72 12 [1,3,11,9,10,2,5,0,8,6] [] [] t155895 = true := by
  decide +kernel
def t155894 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t155894_ok : checkTreeNode 11 72 12 [1,3,0,9,10,2,5,0,8,6] [11] [] t155894 = true := by
  decide +kernel
def t155893 : CertTree := (.conflictDup 2 4 7 9)
theorem t155893_ok : checkTreeNode 11 72 12 [1,3,9,10,0,2,5,11,8,6] [] [] t155893 = true := by
  decide +kernel
def t155892 : CertTree := (.conflictDup 0 3 4 6)
theorem t155892_ok : checkTreeNode 11 72 12 [1,3,9,10,11,2,5,0,8,6] [] [] t155892 = true := by
  decide +kernel
def t155891 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t155891_ok : checkTreeNode 11 72 12 [1,3,9,10,0,2,5,0,8,6] [11] [] t155891 = true := by
  decide +kernel
def t155890 : CertTree := (.conflictDup 3 6 7 9)
theorem t155890_ok : checkTreeNode 11 72 12 [1,3,0,8,10,2,5,11,9,6] [] [] t155890 = true := by
  decide +kernel
def t155889 : CertTree := (.conflictDup 0 3 8 10)
theorem t155889_ok : checkTreeNode 11 72 12 [1,3,11,8,10,2,5,0,9,6] [] [] t155889 = true := by
  decide +kernel
def t155888 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t155888_ok : checkTreeNode 11 72 12 [1,3,0,8,10,2,5,0,9,6] [11] [] t155888 = true := by
  decide +kernel
def t155887 : CertTree := (.conflictDup 2 4 5 8)
theorem t155887_ok : checkTreeNode 11 72 12 [1,3,10,8,0,2,5,11,9,6] [] [] t155887 = true := by
  decide +kernel
def t155886 : CertTree := (.conflictDup 2 4 4 7)
theorem t155886_ok : checkTreeNode 11 72 12 [1,3,10,8,11,2,5,0,9,6] [] [] t155886 = true := by
  decide +kernel
def t155885 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t155885_ok : checkTreeNode 11 72 12 [1,3,10,8,0,2,5,0,9,6] [11] [] t155885 = true := by
  decide +kernel
def t155884 : CertTree := (.conflictDup 6 8 8 10)
theorem t155884_ok : checkTreeNode 11 72 12 [1,3,9,8,0,2,5,11,10,6] [] [] t155884 = true := by
  decide +kernel
def t155883 : CertTree := (.conflictDup 0 3 4 6)
theorem t155883_ok : checkTreeNode 11 72 12 [1,3,9,8,11,2,5,0,10,6] [] [] t155883 = true := by
  decide +kernel
def t155882 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t155882_ok : checkTreeNode 11 72 12 [1,3,9,8,0,2,5,0,10,6] [11] [] t155882 = true := by
  decide +kernel
def t155881 : CertTree := (.advance 0 3 t187032)
theorem t155881_ok : checkTreeNode 11 72 12 [1,3,8,10,0,2,5,0,9,6] [] [] t155881 = true := by
  dsimp only [t155881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187032_ok]
  decide +kernel
def t155880 : CertTree := (.advance 0 3 t187031)
theorem t155880_ok : checkTreeNode 11 72 12 [1,3,8,9,0,2,5,0,10,6] [] [] t155880 = true := by
  dsimp only [t155880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187031_ok]
  decide +kernel
def t155879 : CertTree := (.branch false t187028 [(2,t187029),(7,t187030)])
theorem t155879_ok : checkTreeNode 11 72 12 [1,3,0,10,9,2,5,0,6,8] [] [] t155879 = true := by
  dsimp only [t155879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187028_ok,t187029_ok,t187030_ok]
  decide +kernel
def t155878 : CertTree := (.conflictDup 4 7 7 9)
theorem t155878_ok : checkTreeNode 11 72 12 [1,3,0,9,10,2,5,11,6,8] [] [] t155878 = true := by
  decide +kernel
def t155877 : CertTree := (.conflictDup 1 3 8 10)
theorem t155877_ok : checkTreeNode 11 72 12 [1,3,11,9,10,2,5,0,6,8] [] [] t155877 = true := by
  decide +kernel
def t155876 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t155876_ok : checkTreeNode 11 72 12 [1,3,0,9,10,2,5,0,6,8] [11] [] t155876 = true := by
  decide +kernel
def t155875 : CertTree := (.conflictDup 1 4 6 9)
theorem t155875_ok : checkTreeNode 11 72 12 [1,3,9,10,0,2,5,11,6,8] [] [] t155875 = true := by
  decide +kernel
def t155874 : CertTree := (.conflictDup 0 3 4 6)
theorem t155874_ok : checkTreeNode 11 72 12 [1,3,9,10,11,2,5,0,6,8] [] [] t155874 = true := by
  decide +kernel
def t155873 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t155873_ok : checkTreeNode 11 72 12 [1,3,9,10,0,2,5,0,6,8] [11] [] t155873 = true := by
  decide +kernel
def t118565 : CertTree := (.advance 4 6 t155901)
theorem t118565_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,5,10,8,6] [] [] t118565 = true := by
  dsimp only [t118565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155901_ok]
  decide +kernel
def t118564 : CertTree := (.advance 4 6 t155900)
theorem t118564_ok : checkTreeNode 11 72 11 [1,3,0,10,9,2,5,0,8,6] [] [] t118564 = true := by
  dsimp only [t118564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155900_ok]
  decide +kernel
def t118563 : CertTree := (.conflictDup 0 3 8 10)
theorem t118563_ok : checkTreeNode 11 72 11 [1,3,10,0,9,2,5,0,8,6] [] [] t118563 = true := by
  decide +kernel
def t118562 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t118562_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,5,0,8,6] [10] [] t118562 = true := by
  decide +kernel
def t118561 : CertTree := (.branch false t155897 [(2,t155898),(4,t155899)])
theorem t118561_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,5,10,8,6] [] [] t118561 = true := by
  dsimp only [t118561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155897_ok,t155898_ok,t155899_ok]
  decide +kernel
def t118560 : CertTree := (.branch false t155894 [(2,t155895),(7,t155896)])
theorem t118560_ok : checkTreeNode 11 72 11 [1,3,0,9,10,2,5,0,8,6] [] [] t118560 = true := by
  dsimp only [t118560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155894_ok,t155895_ok,t155896_ok]
  decide +kernel
def t118559 : CertTree := (.conflictDup 0 3 8 10)
theorem t118559_ok : checkTreeNode 11 72 11 [1,3,10,9,0,2,5,0,8,6] [] [] t118559 = true := by
  decide +kernel
def t118558 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118558_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,5,0,8,6] [10] [] t118558 = true := by
  decide +kernel
def t118557 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t118557_ok : checkTreeNode 11 72 11 [1,3,9,0,0,2,5,10,8,6] [] [] t118557 = true := by
  decide +kernel
def t118556 : CertTree := (.conflictDup 1 3 4 6)
theorem t118556_ok : checkTreeNode 11 72 11 [1,3,9,0,10,2,5,0,8,6] [] [] t118556 = true := by
  decide +kernel
def t118555 : CertTree := (.branch false t155891 [(4,t155892),(7,t155893)])
theorem t118555_ok : checkTreeNode 11 72 11 [1,3,9,10,0,2,5,0,8,6] [] [] t118555 = true := by
  dsimp only [t118555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155891_ok,t155892_ok,t155893_ok]
  decide +kernel
def t118554 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t118554_ok : checkTreeNode 11 72 11 [1,3,9,0,0,2,5,0,8,6] [10] [] t118554 = true := by
  decide +kernel
def t118553 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t118553_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,5,8,10,6] [] [] t118553 = true := by
  decide +kernel
def t118552 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c24418820c2)] [])
theorem t118552_ok : checkTreeNode 11 72 11 [1,3,0,9,10,2,5,8,0,6] [] [] t118552 = true := by
  decide +kernel
def t118551 : CertTree := (.conflictDup 1 3 6 8)
theorem t118551_ok : checkTreeNode 11 72 11 [1,3,10,9,0,2,5,8,0,6] [] [] t118551 = true := by
  decide +kernel
def t118550 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118550_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,5,8,0,6] [10] [] t118550 = true := by
  decide +kernel
def t118549 : CertTree := (.conflictDup 6 8 8 10)
theorem t118549_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,5,10,9,6] [] [] t118549 = true := by
  decide +kernel
def t118548 : CertTree := (.branch false t155888 [(2,t155889),(7,t155890)])
theorem t118548_ok : checkTreeNode 11 72 11 [1,3,0,8,10,2,5,0,9,6] [] [] t118548 = true := by
  dsimp only [t118548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155888_ok,t155889_ok,t155890_ok]
  decide +kernel
def t118547 : CertTree := (.branch false t155885 [(4,t155886),(7,t155887)])
theorem t118547_ok : checkTreeNode 11 72 11 [1,3,10,8,0,2,5,0,9,6] [] [] t118547 = true := by
  dsimp only [t118547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155885_ok,t155886_ok,t155887_ok]
  decide +kernel
def t118546 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118546_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,5,0,9,6] [10] [] t118546 = true := by
  decide +kernel
def t118545 : CertTree := (.conflictDup 5 8 8 10)
theorem t118545_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,5,9,10,6] [] [] t118545 = true := by
  decide +kernel
def t118544 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c24418820c2)] [])
theorem t118544_ok : checkTreeNode 11 72 11 [1,3,0,8,10,2,5,9,0,6] [] [] t118544 = true := by
  decide +kernel
def t118543 : CertTree := (.conflictDup 0 3 6 8)
theorem t118543_ok : checkTreeNode 11 72 11 [1,3,10,8,0,2,5,9,0,6] [] [] t118543 = true := by
  decide +kernel
def t118542 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118542_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,5,9,0,6] [10] [] t118542 = true := by
  decide +kernel
def t118541 : CertTree := (.conflictDup 4 7 8 10)
theorem t118541_ok : checkTreeNode 11 72 11 [1,3,0,8,9,2,5,0,10,6] [] [] t118541 = true := by
  decide +kernel
def t118540 : CertTree := (.conflictDup 3 5 5 8)
theorem t118540_ok : checkTreeNode 11 72 11 [1,3,0,8,9,2,5,10,0,6] [] [] t118540 = true := by
  decide +kernel
def t118539 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t118539_ok : checkTreeNode 11 72 11 [1,3,10,8,9,2,5,0,0,6] [] [] t118539 = true := by
  decide +kernel
def t118538 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t118538_ok : checkTreeNode 11 72 11 [1,3,0,8,9,2,5,0,0,6] [10] [] t118538 = true := by
  decide +kernel
def t118537 : CertTree := (.branch false t155882 [(4,t155883),(7,t155884)])
theorem t118537_ok : checkTreeNode 11 72 11 [1,3,9,8,0,2,5,0,10,6] [] [] t118537 = true := by
  dsimp only [t118537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155882_ok,t155883_ok,t155884_ok]
  decide +kernel
def t118536 : CertTree := (.conflictDup 2 4 5 8)
theorem t118536_ok : checkTreeNode 11 72 11 [1,3,9,8,0,2,5,10,0,6] [] [] t118536 = true := by
  decide +kernel
def t118535 : CertTree := (.conflictDup 2 4 4 7)
theorem t118535_ok : checkTreeNode 11 72 11 [1,3,9,8,10,2,5,0,0,6] [] [] t118535 = true := by
  decide +kernel
def t118534 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t118534_ok : checkTreeNode 11 72 11 [1,3,9,8,0,2,5,0,0,6] [10] [] t118534 = true := by
  decide +kernel
def t118533 : CertTree := (.conflictDup 6 8 8 10)
theorem t118533_ok : checkTreeNode 11 72 11 [1,3,8,0,0,2,5,10,9,6] [] [] t118533 = true := by
  decide +kernel
def t118532 : CertTree := (.conflictDup 0 3 4 6)
theorem t118532_ok : checkTreeNode 11 72 11 [1,3,8,0,10,2,5,0,9,6] [] [] t118532 = true := by
  decide +kernel
def t118531 : CertTree := (.advance 1 3 t155881)
theorem t118531_ok : checkTreeNode 11 72 11 [1,3,8,10,0,2,5,0,9,6] [] [] t118531 = true := by
  dsimp only [t118531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155881_ok]
  decide +kernel
def t118530 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t118530_ok : checkTreeNode 11 72 11 [1,3,8,0,0,2,5,0,9,6] [10] [] t118530 = true := by
  decide +kernel
def t118529 : CertTree := (.advance 1 3 t155880)
theorem t118529_ok : checkTreeNode 11 72 11 [1,3,8,9,0,2,5,0,10,6] [] [] t118529 = true := by
  dsimp only [t118529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155880_ok]
  decide +kernel
def t118528 : CertTree := (.conflictDup 2 4 5 8)
theorem t118528_ok : checkTreeNode 11 72 11 [1,3,8,9,0,2,5,10,0,6] [] [] t118528 = true := by
  decide +kernel
def t118527 : CertTree := (.conflictDup 2 4 4 7)
theorem t118527_ok : checkTreeNode 11 72 11 [1,3,8,9,10,2,5,0,0,6] [] [] t118527 = true := by
  decide +kernel
def t118526 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t118526_ok : checkTreeNode 11 72 11 [1,3,8,9,0,2,5,0,0,6] [10] [] t118526 = true := by
  decide +kernel
def t118525 : CertTree := (.conflictDup 4 7 7 9)
theorem t118525_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,5,10,6,8] [] [] t118525 = true := by
  decide +kernel
def t118524 : CertTree := (.advance 4 6 t155879)
theorem t118524_ok : checkTreeNode 11 72 11 [1,3,0,10,9,2,5,0,6,8] [] [] t118524 = true := by
  dsimp only [t118524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155879_ok]
  decide +kernel
def t118523 : CertTree := (.conflictDup 0 3 8 10)
theorem t118523_ok : checkTreeNode 11 72 11 [1,3,10,0,9,2,5,0,6,8] [] [] t118523 = true := by
  decide +kernel
def t118522 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t118522_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,5,0,6,8] [10] [] t118522 = true := by
  decide +kernel
def t118521 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t118521_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,5,10,6,8] [] [] t118521 = true := by
  decide +kernel
def t118520 : CertTree := (.branch false t155876 [(2,t155877),(7,t155878)])
theorem t118520_ok : checkTreeNode 11 72 11 [1,3,0,9,10,2,5,0,6,8] [] [] t118520 = true := by
  dsimp only [t118520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155876_ok,t155877_ok,t155878_ok]
  decide +kernel
def t118519 : CertTree := (.conflictDup 0 3 8 10)
theorem t118519_ok : checkTreeNode 11 72 11 [1,3,10,9,0,2,5,0,6,8] [] [] t118519 = true := by
  decide +kernel
def t118518 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t118518_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,5,0,6,8] [10] [] t118518 = true := by
  decide +kernel
def t118517 : CertTree := (.dual 10001 [(1667,p 0x1a48841842082102),(3333,p 0x1a2108)] [])
theorem t118517_ok : checkTreeNode 11 72 11 [1,3,9,0,0,2,5,10,6,8] [] [] t118517 = true := by
  decide +kernel
def t118516 : CertTree := (.conflictDup 1 3 4 6)
theorem t118516_ok : checkTreeNode 11 72 11 [1,3,9,0,10,2,5,0,6,8] [] [] t118516 = true := by
  decide +kernel
def t118515 : CertTree := (.branch false t155873 [(4,t155874),(7,t155875)])
theorem t118515_ok : checkTreeNode 11 72 11 [1,3,9,10,0,2,5,0,6,8] [] [] t118515 = true := by
  dsimp only [t118515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155873_ok,t155874_ok,t155875_ok]
  decide +kernel
def t118514 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t118514_ok : checkTreeNode 11 72 11 [1,3,9,0,0,2,5,0,6,8] [10] [] t118514 = true := by
  decide +kernel
def t79971 : CertTree := (.conflictDup 6 8 8 10)
theorem t79971_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,5,9,8,6] [] [] t79971 = true := by
  decide +kernel
def t79970 : CertTree := (.branch false t118562 [(2,t118563),(3,t118564),(7,t118565)])
theorem t79970_ok : checkTreeNode 11 72 10 [1,3,0,0,9,2,5,0,8,6] [] [] t79970 = true := by
  dsimp only [t79970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118562_ok,t118563_ok,t118564_ok,t118565_ok]
  decide +kernel
def t79969 : CertTree := (.branch false t118558 [(2,t118559),(4,t118560),(7,t118561)])
theorem t79969_ok : checkTreeNode 11 72 10 [1,3,0,9,0,2,5,0,8,6] [] [] t79969 = true := by
  dsimp only [t79969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118558_ok,t118559_ok,t118560_ok,t118561_ok]
  decide +kernel
def t79968 : CertTree := (.branch false t118554 [(3,t118555),(4,t118556),(7,t118557)])
theorem t79968_ok : checkTreeNode 11 72 10 [1,3,9,0,0,2,5,0,8,6] [] [] t79968 = true := by
  dsimp only [t79968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118554_ok,t118555_ok,t118556_ok,t118557_ok]
  decide +kernel
def t79967 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t79967_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,5,0,8,6] [9] [] t79967 = true := by
  decide +kernel
def t79966 : CertTree := (.conflictDup 5 8 8 10)
theorem t79966_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,5,8,9,6] [] [] t79966 = true := by
  decide +kernel
def t79965 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t79965_ok : checkTreeNode 11 72 10 [1,3,0,0,9,2,5,8,0,6] [] [] t79965 = true := by
  decide +kernel
def t79964 : CertTree := (.branch false t118550 [(2,t118551),(4,t118552),(8,t118553)])
theorem t79964_ok : checkTreeNode 11 72 10 [1,3,0,9,0,2,5,8,0,6] [] [] t79964 = true := by
  dsimp only [t79964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118550_ok,t118551_ok,t118552_ok,t118553_ok]
  decide +kernel
def t79963 : CertTree := (.conflictDup 0 3 6 8)
theorem t79963_ok : checkTreeNode 11 72 10 [1,3,9,0,0,2,5,8,0,6] [] [] t79963 = true := by
  decide +kernel
def t79962 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t79962_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,5,8,0,6] [9] [] t79962 = true := by
  decide +kernel
def t79961 : CertTree := (.conflictDup 4 7 8 10)
theorem t79961_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,5,0,9,6] [] [] t79961 = true := by
  decide +kernel
def t79960 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t79960_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,5,9,0,6] [] [] t79960 = true := by
  decide +kernel
def t79959 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210)] [])
theorem t79959_ok : checkTreeNode 11 72 10 [1,3,0,9,8,2,5,0,0,6] [] [] t79959 = true := by
  decide +kernel
def t79958 : CertTree := (.dual 3335 [(139,p 0x555290714830a41488e41872083902),(509,p 0x2a89083884182108),(463,p 0xa4a42108)] [])
theorem t79958_ok : checkTreeNode 11 72 10 [1,3,9,0,8,2,5,0,0,6] [] [] t79958 = true := by
  decide +kernel
def t79957 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t79957_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,5,0,0,6] [9] [] t79957 = true := by
  decide +kernel
def t79956 : CertTree := (.branch false t118546 [(2,t118547),(4,t118548),(7,t118549)])
theorem t79956_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,5,0,9,6] [] [] t79956 = true := by
  dsimp only [t79956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118546_ok,t118547_ok,t118548_ok,t118549_ok]
  decide +kernel
def t79955 : CertTree := (.branch false t118542 [(2,t118543),(4,t118544),(8,t118545)])
theorem t79955_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,5,9,0,6] [] [] t79955 = true := by
  dsimp only [t79955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118542_ok,t118543_ok,t118544_ok,t118545_ok]
  decide +kernel
def t79954 : CertTree := (.branch false t118538 [(2,t118539),(7,t118540),(8,t118541)])
theorem t79954_ok : checkTreeNode 11 72 10 [1,3,0,8,9,2,5,0,0,6] [] [] t79954 = true := by
  dsimp only [t79954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118538_ok,t118539_ok,t118540_ok,t118541_ok]
  decide +kernel
def t79953 : CertTree := (.branch false t118534 [(4,t118535),(7,t118536),(8,t118537)])
theorem t79953_ok : checkTreeNode 11 72 10 [1,3,9,8,0,2,5,0,0,6] [] [] t79953 = true := by
  dsimp only [t79953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118534_ok,t118535_ok,t118536_ok,t118537_ok]
  decide +kernel
def t79952 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t79952_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,5,0,0,6] [9] [] t79952 = true := by
  decide +kernel
def t79951 : CertTree := (.branch false t118530 [(3,t118531),(4,t118532),(7,t118533)])
theorem t79951_ok : checkTreeNode 11 72 10 [1,3,8,0,0,2,5,0,9,6] [] [] t79951 = true := by
  dsimp only [t79951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118530_ok,t118531_ok,t118532_ok,t118533_ok]
  decide +kernel
def t79950 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t79950_ok : checkTreeNode 11 72 10 [1,3,8,0,0,2,5,9,0,6] [] [] t79950 = true := by
  decide +kernel
def t79949 : CertTree := (.conflictDup 1 3 4 6)
theorem t79949_ok : checkTreeNode 11 72 10 [1,3,8,0,9,2,5,0,0,6] [] [] t79949 = true := by
  decide +kernel
def t79948 : CertTree := (.branch false t118526 [(4,t118527),(7,t118528),(8,t118529)])
theorem t79948_ok : checkTreeNode 11 72 10 [1,3,8,9,0,2,5,0,0,6] [] [] t79948 = true := by
  dsimp only [t79948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118526_ok,t118527_ok,t118528_ok,t118529_ok]
  decide +kernel
def t79947 : CertTree := (.dual 30 [(1,p 0xaaa520e29062278c41852082902),(2,p 0xaaa520e21061e68a41842082102),(2,p 0x1529081a2908),(1,p 0x2929162108)] [])
theorem t79947_ok : checkTreeNode 11 72 10 [1,3,8,0,0,2,5,0,0,6] [9] [] t79947 = true := by
  decide +kernel
def t79946 : CertTree := (.conflictDup 6 8 8 10)
theorem t79946_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,5,9,6,8] [] [] t79946 = true := by
  decide +kernel
def t79945 : CertTree := (.branch false t118522 [(2,t118523),(3,t118524),(7,t118525)])
theorem t79945_ok : checkTreeNode 11 72 10 [1,3,0,0,9,2,5,0,6,8] [] [] t79945 = true := by
  dsimp only [t79945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118522_ok,t118523_ok,t118524_ok,t118525_ok]
  decide +kernel
def t79944 : CertTree := (.branch false t118518 [(2,t118519),(4,t118520),(7,t118521)])
theorem t79944_ok : checkTreeNode 11 72 10 [1,3,0,9,0,2,5,0,6,8] [] [] t79944 = true := by
  dsimp only [t79944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118518_ok,t118519_ok,t118520_ok,t118521_ok]
  decide +kernel
def t79943 : CertTree := (.branch false t118514 [(3,t118515),(4,t118516),(7,t118517)])
theorem t79943_ok : checkTreeNode 11 72 10 [1,3,9,0,0,2,5,0,6,8] [] [] t79943 = true := by
  dsimp only [t79943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118514_ok,t118515_ok,t118516_ok,t118517_ok]
  decide +kernel
def t79942 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t79942_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,5,0,6,8] [9] [] t79942 = true := by
  decide +kernel
def t46379 : CertTree := (.branch false t79967 [(2,t79968),(3,t79969),(4,t79970),(7,t79971)])
theorem t46379_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,5,0,8,6] [] [] t46379 = true := by
  dsimp only [t46379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79967_ok,t79968_ok,t79969_ok,t79970_ok,t79971_ok]
  decide +kernel
def t46378 : CertTree := (.branch false t79962 [(2,t79963),(3,t79964),(4,t79965),(8,t79966)])
theorem t46378_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,5,8,0,6] [] [] t46378 = true := by
  dsimp only [t46378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79962_ok,t79963_ok,t79964_ok,t79965_ok,t79966_ok]
  decide +kernel
def t46377 : CertTree := (.branch false t79957 [(2,t79958),(3,t79959),(7,t79960),(8,t79961)])
theorem t46377_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,5,0,0,6] [] [] t46377 = true := by
  dsimp only [t46377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79957_ok,t79958_ok,t79959_ok,t79960_ok,t79961_ok]
  decide +kernel
def t46376 : CertTree := (.branch false t79952 [(2,t79953),(4,t79954),(7,t79955),(8,t79956)])
theorem t46376_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,5,0,0,6] [] [] t46376 = true := by
  dsimp only [t46376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79952_ok,t79953_ok,t79954_ok,t79955_ok,t79956_ok]
  decide +kernel
def t46375 : CertTree := (.branch false t79947 [(3,t79948),(4,t79949),(7,t79950),(8,t79951)])
theorem t46375_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,5,0,0,6] [] [] t46375 = true := by
  dsimp only [t46375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79947_ok,t79948_ok,t79949_ok,t79950_ok,t79951_ok]
  decide +kernel
def t46374 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t46374_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,5,0,0,6] [8] [] t46374 = true := by
  decide +kernel
def t46373 : CertTree := (.branch false t79942 [(2,t79943),(3,t79944),(4,t79945),(7,t79946)])
theorem t46373_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,5,0,6,8] [] [] t46373 = true := by
  dsimp only [t46373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79942_ok,t79943_ok,t79944_ok,t79945_ok,t79946_ok]
  decide +kernel
def t46372 : CertTree := (.dual 9999 [(256,p 0xa94a48a520528e4cf2c518820c2),(1026,p 0xa94a48a520528e3cd2c418820c2),(256,p 0xa94a48a520528e3cb1c318818c2),(257,p 0xa528294a),(3590,p 0x5294)] [])
theorem t46372_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,5,8,6,0] [] [] t46372 = true := by
  decide +kernel
def t46371 : CertTree := (.dual 10007 [(556,p 0x1529492a520e29061482913c718838c2),(555,p 0xa94a49325071083091c318818c2)] [])
theorem t46371_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,5,0,6,0] [] [] t46371 = true := by
  decide +kernel
def t46370 : CertTree := (.dual 33 [(1,p 0x1529492a520e29062641483c718838c2),(3,p 0x1529492a4a0e25061e314824418820c2)] [])
theorem t46370_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,5,0,6,0] [] [] t46370 = true := by
  decide +kernel
def t46369 : CertTree := (.dual 10002 [(1429,p 0x152949264a0e25061e68841842082102),(1428,p 0x2a529221081a2108)] [])
theorem t46369_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,5,0,6,0] [] [] t46369 = true := by
  decide +kernel
def t46368 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t46368_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,5,0,6,0] [8] [] t46368 = true := by
  decide +kernel
def t23045 : CertTree := (.branch false t46374 [(2,t46375),(3,t46376),(4,t46377),(7,t46378),(8,t46379)])
theorem t23045_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,5,0,0,6] [] [] t23045 = true := by
  dsimp only [t23045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46374_ok,t46375_ok,t46376_ok,t46377_ok,t46378_ok,t46379_ok]
  decide +kernel
def t23044 : CertTree := (.branch false t46368 [(2,t46369),(3,t46370),(4,t46371),(7,t46372),(9,t46373)])
theorem t23044_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,5,0,6,0] [] [] t23044 = true := by
  dsimp only [t23044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46368_ok,t46369_ok,t46370_ok,t46371_ok,t46372_ok,t46373_ok]
  decide +kernel
def t8918 : CertTree := (.advance 5 7 t23045)
theorem t8918_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,5,0,0,6] [] [] t8918 = true := by
  dsimp only [t8918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23045_ok]
  decide +kernel
def t8917 : CertTree := (.advance 5 7 t23044)
theorem t8917_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,5,0,6,0] [] [] t8917 = true := by
  dsimp only [t8917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23044_ok]
  decide +kernel
def t8916 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t8916_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,5,6,0,0] [] [] t8916 = true := by
  decide +kernel
def t8915 : CertTree := (.dual 9998 [(526,p 0x2aaaa520e29061482913c618830c2),(1053,p 0xaaa990838b1c318818c2),(1579,p 0x2a4a52)] [])
theorem t8915_ok : checkTreeNode 11 72 7 [1,3,0,0,6,2,5,0,0,0] [] [] t8915 = true := by
  decide +kernel
def t8914 : CertTree := (.dual 10005 [(159,p 0x2aaaa520e29062239483c718838c2),(1111,p 0x2aaaa4a0e25061e394824418820c2),(159,p 0x2aaa6420e21061e314824418820c2),(1587,p 0x2a4a52),(3968,p 0x5294)] [])
theorem t8914_ok : checkTreeNode 11 72 7 [1,3,0,6,0,2,5,0,0,0] [] [] t8914 = true := by
  decide +kernel
def t8913 : CertTree := (.dual 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] [])
theorem t8913_ok : checkTreeNode 11 72 7 [1,3,6,0,0,2,5,0,0,0] [] [] t8913 = true := by
  decide +kernel
def t8912 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t8912_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,5,0,0,0] [6] [] t8912 = true := by
  decide +kernel
def t2688 : CertTree := (.branch false t8912 [(2,t8913),(3,t8914),(4,t8915),(7,t8916),(8,t8917),(9,t8918)])
theorem t2688_ok : checkTreeNode 11 72 6 [1,3,0,0,0,2,5,0,0,0] [] [] t2688 = true := by
  dsimp only [t2688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8912_ok,t8913_ok,t8914_ok,t8915_ok,t8916_ok,t8917_ok,t8918_ok]
  decide +kernel
end Pure11L72
