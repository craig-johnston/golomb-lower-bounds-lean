import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190053 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t190053_ok : checkTreeNode 12 85 14 [1,0,4,0,10,7,5,13,2,6,3] [] [] t190053 = true := by
  decide +kernel
def t190052 : CertTree := (.conflictDup 2 4 4 6)
theorem t190052_ok : checkTreeNode 12 85 14 [1,0,4,13,10,7,5,0,2,6,3] [] [] t190052 = true := by
  decide +kernel
def t190051 : CertTree := (.conflictDup 1 3 4 6)
theorem t190051_ok : checkTreeNode 12 85 14 [1,13,4,0,10,7,5,0,2,6,3] [] [] t190051 = true := by
  decide +kernel
def t190050 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t190050_ok : checkTreeNode 12 85 14 [1,0,4,0,10,7,5,0,2,6,3] [13] [] t190050 = true := by
  decide +kernel
def t164069 : CertTree := (.branch false t190050 [(1,t190051),(3,t190052),(7,t190053)])
theorem t164069_ok : checkTreeNode 12 85 13 [1,0,4,0,10,7,5,0,2,6,3] [] [] t164069 = true := by
  dsimp only [t164069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190050_ok,t190051_ok,t190052_ok,t190053_ok]
  decide +kernel
def t164068 : CertTree := (.conflictDup 5 7 8 11)
theorem t164068_ok : checkTreeNode 12 85 13 [1,6,4,0,5,9,8,0,2,12,3] [] [] t164068 = true := by
  decide +kernel
def t164067 : CertTree := (.conflictDup 4 6 7 9)
theorem t164067_ok : checkTreeNode 12 85 13 [1,6,4,0,5,9,8,12,2,0,3] [] [] t164067 = true := by
  decide +kernel
def t164066 : CertTree := (.conflictDup 3 5 5 7)
theorem t164066_ok : checkTreeNode 12 85 13 [1,6,4,12,5,9,8,0,2,0,3] [] [] t164066 = true := by
  decide +kernel
def t164065 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t164065_ok : checkTreeNode 12 85 13 [1,6,4,0,5,9,8,0,2,0,3] [12] [] t164065 = true := by
  decide +kernel
def t164064 : CertTree := (.conflictDup 5 7 8 11)
theorem t164064_ok : checkTreeNode 12 85 13 [1,6,4,0,5,8,9,0,2,12,3] [] [] t164064 = true := by
  decide +kernel
def t164063 : CertTree := (.dual 9999 [(588,p 0x172d4916a40b51c78c41852082902),(294,p 0x172d4916a40a51c68c41852082902),(147,p 0x172d49162906),(368,p 0x2e5a92),(221,p 0x5a94),(735,p 0x5294)] [])
theorem t164063_ok : checkTreeNode 12 85 13 [1,6,4,0,5,8,9,12,2,0,3] [] [] t164063 = true := by
  decide +kernel
def t164062 : CertTree := (.conflictDup 3 5 5 7)
theorem t164062_ok : checkTreeNode 12 85 13 [1,6,4,12,5,8,9,0,2,0,3] [] [] t164062 = true := by
  decide +kernel
def t164061 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t164061_ok : checkTreeNode 12 85 13 [1,6,4,0,5,8,9,0,2,0,3] [12] [] t164061 = true := by
  decide +kernel
def t126621 : CertTree := (.advance 5 7 t164069)
theorem t126621_ok : checkTreeNode 12 85 12 [1,0,4,0,10,7,5,0,2,6,3] [] [] t126621 = true := by
  dsimp only [t126621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164069_ok]
  decide +kernel
def t126620 : CertTree := (.branch false t164065 [(3,t164066),(7,t164067),(9,t164068)])
theorem t126620_ok : checkTreeNode 12 85 12 [1,6,4,0,5,9,8,0,2,0,3] [] [] t126620 = true := by
  dsimp only [t126620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164065_ok,t164066_ok,t164067_ok,t164068_ok]
  decide +kernel
def t126619 : CertTree := (.branch false t164061 [(3,t164062),(7,t164063),(9,t164064)])
theorem t126619_ok : checkTreeNode 12 85 12 [1,6,4,0,5,8,9,0,2,0,3] [] [] t126619 = true := by
  dsimp only [t126619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164061_ok,t164062_ok,t164063_ok,t164064_ok]
  decide +kernel
def t89723 : CertTree := (.conflictDup 5 7 7 9)
theorem t89723_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,5,10,2,6,3] [] [] t89723 = true := by
  decide +kernel
def t89722 : CertTree := (.advance 8 11 t126621)
theorem t89722_ok : checkTreeNode 12 85 11 [1,0,4,0,10,7,5,0,2,6,3] [] [] t89722 = true := by
  dsimp only [t89722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126621_ok]
  decide +kernel
def t89721 : CertTree := (.dual 9998 [(833,p 0x2e5a0e25061e39481ca3122082),(1667,p 0x421014a50a1082),(833,p 0x14a50a1082)] [])
theorem t89721_ok : checkTreeNode 12 85 11 [1,0,4,10,0,7,5,0,2,6,3] [] [] t89721 = true := by
  decide +kernel
def t89720 : CertTree := (.conflictDup 0 2 8 11)
theorem t89720_ok : checkTreeNode 12 85 11 [1,10,4,0,0,7,5,0,2,6,3] [] [] t89720 = true := by
  decide +kernel
def t89719 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t89719_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,5,0,2,6,3] [10] [] t89719 = true := by
  decide +kernel
def t89718 : CertTree := (.advance 0 3 t126620)
theorem t89718_ok : checkTreeNode 12 85 11 [1,6,4,0,5,9,8,0,2,0,3] [] [] t89718 = true := by
  dsimp only [t89718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126620_ok]
  decide +kernel
def t89717 : CertTree := (.advance 0 3 t126619)
theorem t89717_ok : checkTreeNode 12 85 11 [1,6,4,0,5,8,9,0,2,0,3] [] [] t89717 = true := by
  dsimp only [t89717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126619_ok]
  decide +kernel
def t53884 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t53884_ok : checkTreeNode 12 85 10 [1,0,4,0,0,0,6,9,2,5,3] [] [] t53884 = true := by
  decide +kernel
def t53883 : CertTree := (.dual 10000 [(714,p 0x5cb41c4a0c3cd1483122082),(1429,p 0x4a1034910830e1882),(2143,p 0x162108)] [])
theorem t53883_ok : checkTreeNode 12 85 10 [1,0,4,0,0,9,6,0,2,5,3] [] [] t53883 = true := by
  decide +kernel
def t53882 : CertTree := (.dual 8 [(1,p 0x5c941c78e628b14830e1882),(1,p 0x942078c628b10830e1882),(1,p 0x63182108)] [])
theorem t53882_ok : checkTreeNode 12 85 10 [1,0,4,0,9,0,6,0,2,5,3] [] [] t53882 = true := by
  decide +kernel
def t53881 : CertTree := (.dual 6 [(1,p 0x5c941c79e314814a3122082)] [])
theorem t53881_ok : checkTreeNode 12 85 10 [1,0,4,9,0,0,6,0,2,5,3] [] [] t53881 = true := by
  decide +kernel
def t53880 : CertTree := (.conflictDup 0 2 8 11)
theorem t53880_ok : checkTreeNode 12 85 10 [1,9,4,0,0,0,6,0,2,5,3] [] [] t53880 = true := by
  decide +kernel
def t53879 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t53879_ok : checkTreeNode 12 85 10 [1,0,4,0,0,0,6,0,2,5,3] [9] [] t53879 = true := by
  decide +kernel
def t53878 : CertTree := (.branch false t89719 [(1,t89720),(3,t89721),(4,t89722),(7,t89723)])
theorem t53878_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,5,0,2,6,3] [] [] t53878 = true := by
  dsimp only [t53878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89719_ok,t89720_ok,t89721_ok,t89722_ok,t89723_ok]
  decide +kernel
def t53877 : CertTree := (.conflictDup 0 3 8 10)
theorem t53877_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,8,0,2,9,3] [] [] t53877 = true := by
  decide +kernel
def t53876 : CertTree := (.conflictDup 0 3 7 9)
theorem t53876_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,8,9,2,0,3] [] [] t53876 = true := by
  decide +kernel
def t53875 : CertTree := (.advance 1 3 t89718)
theorem t53875_ok : checkTreeNode 12 85 10 [1,6,4,0,5,9,8,0,2,0,3] [] [] t53875 = true := by
  dsimp only [t53875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89718_ok]
  decide +kernel
def t53874 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53874_ok : checkTreeNode 12 85 10 [1,6,4,9,5,0,8,0,2,0,3] [] [] t53874 = true := by
  decide +kernel
def t53873 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53873_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,8,0,2,0,3] [9] [] t53873 = true := by
  decide +kernel
def t53872 : CertTree := (.conflictDup 0 3 8 10)
theorem t53872_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,0,0,2,9,3] [] [] t53872 = true := by
  decide +kernel
def t53871 : CertTree := (.conflictDup 0 3 7 9)
theorem t53871_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,0,9,2,0,3] [] [] t53871 = true := by
  decide +kernel
def t53870 : CertTree := (.advance 1 3 t89717)
theorem t53870_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,9,0,2,0,3] [] [] t53870 = true := by
  dsimp only [t53870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89717_ok]
  decide +kernel
def t53869 : CertTree := (.conflictDup 2 4 4 6)
theorem t53869_ok : checkTreeNode 12 85 10 [1,6,4,9,5,8,0,0,2,0,3] [] [] t53869 = true := by
  decide +kernel
def t53868 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t53868_ok : checkTreeNode 12 85 10 [1,6,4,0,5,8,0,0,2,0,3] [9] [] t53868 = true := by
  decide +kernel
def t28698 : CertTree := (.branch false t53879 [(1,t53880),(3,t53881),(4,t53882),(5,t53883),(7,t53884)])
theorem t28698_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,0,2,5,3] [] [] t28698 = true := by
  dsimp only [t28698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53879_ok,t53880_ok,t53881_ok,t53882_ok,t53883_ok,t53884_ok]
  decide +kernel
def t28697 : CertTree := (.advance 9 11 t53878)
theorem t28697_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,5,0,2,6,3] [] [] t28697 = true := by
  dsimp only [t28697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53878_ok]
  decide +kernel
def t28696 : CertTree := (.conflictDup 0 3 9 11)
theorem t28696_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,0,2,8,3] [] [] t28696 = true := by
  decide +kernel
def t28695 : CertTree := (.conflictDup 1 3 7 9)
theorem t28695_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,8,2,0,3] [] [] t28695 = true := by
  decide +kernel
def t28694 : CertTree := (.dual 10002 [(308,p 0x172d492e5a0e29062678e41862083102),(461,p 0x172d492a4a0e25061e68a41842082102),(154,p 0x2e5a924c941c7922106),(1077,p 0xb96a4894206922106)] [])
theorem t28694_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,8,0,2,0,3] [] [] t28694 = true := by
  decide +kernel
def t28693 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t28693_ok : checkTreeNode 12 85 9 [1,6,4,0,8,5,0,0,2,0,3] [] [] t28693 = true := by
  decide +kernel
def t28692 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28692_ok : checkTreeNode 12 85 9 [1,6,4,8,0,5,0,0,2,0,3] [] [] t28692 = true := by
  decide +kernel
def t28691 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t28691_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,0,2,0,3] [8] [] t28691 = true := by
  decide +kernel
def t28690 : CertTree := (.conflictDup 0 3 9 11)
theorem t28690_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,0,2,8,3] [] [] t28690 = true := by
  decide +kernel
def t28689 : CertTree := (.conflictDup 1 3 7 9)
theorem t28689_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,8,2,0,3] [] [] t28689 = true := by
  decide +kernel
def t28688 : CertTree := (.branch false t53873 [(3,t53874),(5,t53875),(7,t53876),(9,t53877)])
theorem t28688_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,8,0,2,0,3] [] [] t28688 = true := by
  dsimp only [t28688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53873_ok,t53874_ok,t53875_ok,t53876_ok,t53877_ok]
  decide +kernel
def t28687 : CertTree := (.branch false t53868 [(3,t53869),(6,t53870),(7,t53871),(9,t53872)])
theorem t28687_ok : checkTreeNode 12 85 9 [1,6,4,0,5,8,0,0,2,0,3] [] [] t28687 = true := by
  dsimp only [t28687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53868_ok,t53869_ok,t53870_ok,t53871_ok,t53872_ok]
  decide +kernel
def t28686 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28686_ok : checkTreeNode 12 85 9 [1,6,4,8,5,0,0,0,2,0,3] [] [] t28686 = true := by
  decide +kernel
def t28685 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28685_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,0,2,0,3] [8] [] t28685 = true := by
  decide +kernel
def t28684 : CertTree := (.conflictDup 0 3 8 10)
theorem t28684_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,0,2,8,3] [] [] t28684 = true := by
  decide +kernel
def t28683 : CertTree := (.conflictDup 0 3 7 9)
theorem t28683_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,8,2,0,3] [] [] t28683 = true := by
  decide +kernel
def t28682 : CertTree := (.dual 10000 [(333,p 0x172d492e4a0e25061e58a41842082102),(1334,p 0xb96a49325071e58841842082102),(666,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t28682_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,8,0,2,0,3] [] [] t28682 = true := by
  decide +kernel
def t28681 : CertTree := (.dual 10000 [(714,p 0x172d492e992730739468c41852082902),(1429,p 0x2e5a924cf1ce6122106),(1428,p 0x2239ce),(715,p 0x39ce)] [])
theorem t28681_ok : checkTreeNode 12 85 9 [1,5,4,0,8,7,0,0,2,0,3] [] [] t28681 = true := by
  decide +kernel
def t28680 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28680_ok : checkTreeNode 12 85 9 [1,5,4,8,0,7,0,0,2,0,3] [] [] t28680 = true := by
  decide +kernel
def t28679 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t28679_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,0,2,0,3] [8] [] t28679 = true := by
  decide +kernel
def t28678 : CertTree := (.conflictDup 0 3 8 10)
theorem t28678_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,0,2,8,3] [] [] t28678 = true := by
  decide +kernel
def t28677 : CertTree := (.conflictDup 0 3 7 9)
theorem t28677_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,8,2,0,3] [] [] t28677 = true := by
  decide +kernel
def t28676 : CertTree := (.dual 9 [(1,p 0x172d492a4a0e3c731458a41842082102),(1,p 0x5cb524992838f18c5162106),(2,p 0x318c)] [])
theorem t28676_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,8,0,2,0,3] [] [] t28676 = true := by
  decide +kernel
def t28675 : CertTree := (.dual 10000 [(714,p 0x172d492e992730739468c41852082902),(1429,p 0x2e5a924cf1ce6122106),(1428,p 0x2239ce),(715,p 0x39ce)] [])
theorem t28675_ok : checkTreeNode 12 85 9 [1,5,4,0,7,8,0,0,2,0,3] [] [] t28675 = true := by
  decide +kernel
def t28674 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28674_ok : checkTreeNode 12 85 9 [1,5,4,8,7,0,0,0,2,0,3] [] [] t28674 = true := by
  decide +kernel
def t28673 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28673_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,0,2,0,3] [8] [] t28673 = true := by
  decide +kernel
def t14465 : CertTree := (.advance 9 11 t28698)
theorem t14465_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,0,2,5,3] [] [] t14465 = true := by
  dsimp only [t14465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28698_ok]
  decide +kernel
def t14464 : CertTree := (.conflictDup 7 9 9 11)
theorem t14464_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,5,7,2,6,3] [] [] t14464 = true := by
  decide +kernel
def t14463 : CertTree := (.advance 8 10 t28697)
theorem t14463_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,5,0,2,6,3] [] [] t14463 = true := by
  dsimp only [t14463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28697_ok]
  decide +kernel
def t14462 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14462_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,5,0,2,6,3] [] [] t14462 = true := by
  decide +kernel
def t14461 : CertTree := (.conflictDup 2 4 8 11)
theorem t14461_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,5,0,2,6,3] [] [] t14461 = true := by
  decide +kernel
def t14460 : CertTree := (.conflictDup 1 3 8 11)
theorem t14460_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,5,0,2,6,3] [] [] t14460 = true := by
  decide +kernel
def t14459 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t14459_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,5,0,2,6,3] [7] [] t14459 = true := by
  decide +kernel
def t14458 : CertTree := (.dual 9998 [(357,p 0x5cb41c5a0c4cf1c83162882),(357,p 0x5ca41c4a0c3cf1883122082),(536,p 0x4a1034910830e1882),(714,p 0x421034910830e1882)] [])
theorem t14458_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,5,0,2,7,3] [] [] t14458 = true := by
  decide +kernel
def t14457 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t14457_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,5,7,2,0,3] [] [] t14457 = true := by
  decide +kernel
def t14456 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14456_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,5,0,2,0,3] [] [] t14456 = true := by
  decide +kernel
def t14455 : CertTree := (.conflictDup 2 4 5 7)
theorem t14455_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,5,0,2,0,3] [] [] t14455 = true := by
  decide +kernel
def t14454 : CertTree := (.conflictDup 1 3 5 7)
theorem t14454_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,5,0,2,0,3] [] [] t14454 = true := by
  decide +kernel
def t14453 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t14453_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,5,0,2,0,3] [7] [] t14453 = true := by
  decide +kernel
def t14452 : CertTree := (.dual 9998 [(357,p 0x5cb41c5a0c4cf1c83162882),(357,p 0x5ca41c4a0c3cf1883122082),(536,p 0x4a1034910830e1882),(714,p 0x421034910830e1882)] [])
theorem t14452_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,6,0,2,7,3] [] [] t14452 = true := by
  decide +kernel
def t14451 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t14451_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,6,7,2,0,3] [] [] t14451 = true := by
  decide +kernel
def t14450 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14450_ok : checkTreeNode 12 85 8 [1,0,4,0,7,5,6,0,2,0,3] [] [] t14450 = true := by
  decide +kernel
def t14449 : CertTree := (.conflictDup 2 4 5 7)
theorem t14449_ok : checkTreeNode 12 85 8 [1,0,4,7,0,5,6,0,2,0,3] [] [] t14449 = true := by
  decide +kernel
def t14448 : CertTree := (.conflictDup 1 3 5 7)
theorem t14448_ok : checkTreeNode 12 85 8 [1,7,4,0,0,5,6,0,2,0,3] [] [] t14448 = true := by
  decide +kernel
def t14447 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t14447_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,6,0,2,0,3] [7] [] t14447 = true := by
  decide +kernel
def t14446 : CertTree := (.dual 8 [(1,p 0x5d31ce60e728d14830e1882),(1,p 0x4cf1ce60e728b10830e1882)] [])
theorem t14446_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,0,2,7,3] [] [] t14446 = true := by
  decide +kernel
def t14445 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14445_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,7,2,0,3] [] [] t14445 = true := by
  decide +kernel
def t14444 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14444_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,7,0,2,0,3] [] [] t14444 = true := by
  decide +kernel
def t14443 : CertTree := (.conflictDup 2 4 4 6)
theorem t14443_ok : checkTreeNode 12 85 8 [1,0,4,7,6,5,0,0,2,0,3] [] [] t14443 = true := by
  decide +kernel
def t14442 : CertTree := (.conflictDup 1 3 4 6)
theorem t14442_ok : checkTreeNode 12 85 8 [1,7,4,0,6,5,0,0,2,0,3] [] [] t14442 = true := by
  decide +kernel
def t14441 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t14441_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,0,2,0,3] [7] [] t14441 = true := by
  decide +kernel
def t14440 : CertTree := (.branch false t28691 [(3,t28692),(4,t28693),(6,t28694),(7,t28695),(9,t28696)])
theorem t14440_ok : checkTreeNode 12 85 8 [1,6,4,0,0,5,0,0,2,0,3] [] [] t14440 = true := by
  dsimp only [t14440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28691_ok,t28692_ok,t28693_ok,t28694_ok,t28695_ok,t28696_ok]
  decide +kernel
def t14439 : CertTree := (.dual 8 [(1,p 0x5d31ce60e728d14830e1882),(1,p 0x4cf1ce60e728b10830e1882)] [])
theorem t14439_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,0,2,7,3] [] [] t14439 = true := by
  decide +kernel
def t14438 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14438_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,7,2,0,3] [] [] t14438 = true := by
  decide +kernel
def t14437 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14437_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,7,0,2,0,3] [] [] t14437 = true := by
  decide +kernel
def t14436 : CertTree := (.conflictDup 2 4 4 6)
theorem t14436_ok : checkTreeNode 12 85 8 [1,0,4,7,5,6,0,0,2,0,3] [] [] t14436 = true := by
  decide +kernel
def t14435 : CertTree := (.conflictDup 1 3 4 6)
theorem t14435_ok : checkTreeNode 12 85 8 [1,7,4,0,5,6,0,0,2,0,3] [] [] t14435 = true := by
  decide +kernel
def t14434 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t14434_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,0,2,0,3] [7] [] t14434 = true := by
  decide +kernel
def t14433 : CertTree := (.branch false t28685 [(3,t28686),(5,t28687),(6,t28688),(7,t28689),(9,t28690)])
theorem t14433_ok : checkTreeNode 12 85 8 [1,6,4,0,5,0,0,0,2,0,3] [] [] t14433 = true := by
  dsimp only [t14433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28685_ok,t28686_ok,t28687_ok,t28688_ok,t28689_ok,t28690_ok]
  decide +kernel
def t14432 : CertTree := (.conflictDup 0 3 9 11)
theorem t14432_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,0,2,7,3] [] [] t14432 = true := by
  decide +kernel
def t14431 : CertTree := (.conflictDup 1 3 7 9)
theorem t14431_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,7,2,0,3] [] [] t14431 = true := by
  decide +kernel
def t14430 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58841842082102),(1,p 0xb96a49325071e7962106)] [])
theorem t14430_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,7,0,2,0,3] [] [] t14430 = true := by
  decide +kernel
def t14429 : CertTree := (.branch false t28679 [(3,t28680),(4,t28681),(6,t28682),(7,t28683),(9,t28684)])
theorem t14429_ok : checkTreeNode 12 85 8 [1,5,4,0,0,7,0,0,2,0,3] [] [] t14429 = true := by
  dsimp only [t14429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28679_ok,t28680_ok,t28681_ok,t28682_ok,t28683_ok,t28684_ok]
  decide +kernel
def t14428 : CertTree := (.branch false t28673 [(3,t28674),(5,t28675),(6,t28676),(7,t28677),(9,t28678)])
theorem t14428_ok : checkTreeNode 12 85 8 [1,5,4,0,7,0,0,0,2,0,3] [] [] t14428 = true := by
  dsimp only [t14428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28673_ok,t28674_ok,t28675_ok,t28676_ok,t28677_ok,t28678_ok]
  decide +kernel
def t14427 : CertTree := (.dual 10001 [(263,p 0x2e5a925d74d11ca40c51852882942),(790,p 0xb96a4974d13c62902946),(789,p 0x5cb5248a279a2948)] [])
theorem t14427_ok : checkTreeNode 12 85 8 [1,5,4,7,0,0,0,0,2,0,3] [] [] t14427 = true := by
  decide +kernel
def t14426 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a278c41852082902),(1,p 0x5cb524ba689e68a41842082102),(2,p 0x5cb524ba289e68841842082102),(3,p 0x5cb5248a279a2908),(1,p 0xb52889e6962108)] [])
theorem t14426_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,0,2,0,3] [7] [] t14426 = true := by
  decide +kernel
def t6720 : CertTree := (.conflictDup 7 9 9 11)
theorem t6720_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,6,2,5,3] [] [] t6720 = true := by
  decide +kernel
def t6719 : CertTree := (.advance 8 10 t14465)
theorem t6719_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,0,2,5,3] [] [] t6719 = true := by
  dsimp only [t6719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14465_ok]
  decide +kernel
def t6718 : CertTree := (.dual 10003 [(313,p 0xbae59cc4cf1c83162882),(312,p 0xbaa49cc3cd1883122082),(938,p 0x99e39cc34b10830e1882),(468,p 0x99e39cc34910830e1882)] [])
theorem t6718_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,0,2,5,3] [] [] t6718 = true := by
  decide +kernel
def t6717 : CertTree := (.dual 10000 [(526,p 0xba678e628d14830e1882),(658,p 0xba678e628b14830e1882),(263,p 0xa9e78e628b14830e1882),(527,p 0x99e78e628b14830e1882),(263,p 0x99e78c628b14830e1882),(263,p 0x2679e318a14840e1882)] [])
theorem t6717_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,0,2,5,3] [] [] t6717 = true := by
  decide +kernel
def t6716 : CertTree := (.conflictDup 2 4 8 11)
theorem t6716_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,0,2,5,3] [] [] t6716 = true := by
  decide +kernel
def t6715 : CertTree := (.conflictDup 1 3 8 11)
theorem t6715_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,0,2,5,3] [] [] t6715 = true := by
  decide +kernel
def t6714 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t6714_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,0,2,5,3] [6] [] t6714 = true := by
  decide +kernel
def t6713 : CertTree := (.branch false t14459 [(1,t14460),(3,t14461),(4,t14462),(5,t14463),(7,t14464)])
theorem t6713_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,0,2,6,3] [] [] t6713 = true := by
  dsimp only [t6713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14459_ok,t14460_ok,t14461_ok,t14462_ok,t14463_ok,t14464_ok]
  decide +kernel
def t6712 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t6712_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,6,2,0,3] [] [] t6712 = true := by
  decide +kernel
def t6711 : CertTree := (.branch false t14453 [(1,t14454),(3,t14455),(4,t14456),(7,t14457),(9,t14458)])
theorem t6711_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,5,0,2,0,3] [] [] t6711 = true := by
  dsimp only [t6711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14453_ok,t14454_ok,t14455_ok,t14456_ok,t14457_ok,t14458_ok]
  decide +kernel
def t6710 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6710_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,5,0,2,0,3] [] [] t6710 = true := by
  decide +kernel
def t6709 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6709_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,5,0,2,0,3] [] [] t6709 = true := by
  decide +kernel
def t6708 : CertTree := (.dual 10001 [(68,p 0x2e5a925cb41c99e58a41842082102),(405,p 0x2e5a924c941c89e58a41842082102),(608,p 0x2e5a924c941c79e58a41842082102),(811,p 0xb96a49325071e7962106),(405,p 0xb96a49325071e7922106),(135,p 0x172d491e5922106)] [])
theorem t6708_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,5,0,2,0,3] [] [] t6708 = true := by
  decide +kernel
def t6707 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t6707_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,0,2,0,3] [6] [] t6707 = true := by
  decide +kernel
def t6706 : CertTree := (.dual 10003 [(313,p 0xbae59cc4cf1c83162882),(312,p 0xbaa49cc3cd1883122082),(938,p 0x99e39cc34b10830e1882),(468,p 0x99e39cc34910830e1882)] [])
theorem t6706_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,0,2,6,3] [] [] t6706 = true := by
  decide +kernel
def t6705 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t6705_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,6,2,0,3] [] [] t6705 = true := by
  decide +kernel
def t6704 : CertTree := (.branch false t14447 [(1,t14448),(3,t14449),(4,t14450),(7,t14451),(9,t14452)])
theorem t6704_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,6,0,2,0,3] [] [] t6704 = true := by
  dsimp only [t6704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14447_ok,t14448_ok,t14449_ok,t14450_ok,t14451_ok,t14452_ok]
  decide +kernel
def t6703 : CertTree := (.branch false t14441 [(1,t14442),(3,t14443),(6,t14444),(7,t14445),(9,t14446)])
theorem t6703_ok : checkTreeNode 12 85 7 [1,0,4,0,6,5,0,0,2,0,3] [] [] t6703 = true := by
  dsimp only [t6703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14441_ok,t14442_ok,t14443_ok,t14444_ok,t14445_ok,t14446_ok]
  decide +kernel
def t6702 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t6702_ok : checkTreeNode 12 85 7 [1,0,4,6,0,5,0,0,2,0,3] [] [] t6702 = true := by
  decide +kernel
def t6701 : CertTree := (.advance 0 2 t14440)
theorem t6701_ok : checkTreeNode 12 85 7 [1,6,4,0,0,5,0,0,2,0,3] [] [] t6701 = true := by
  dsimp only [t6701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14440_ok]
  decide +kernel
def t6700 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t6700_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,0,2,0,3] [6] [] t6700 = true := by
  decide +kernel
def t6699 : CertTree := (.dual 10000 [(526,p 0xba678e628d14830e1882),(658,p 0xba678e628b14830e1882),(263,p 0xa9e78e628b14830e1882),(527,p 0x99e78e628b14830e1882),(263,p 0x99e78c628b14830e1882),(263,p 0x2679e318a14840e1882)] [])
theorem t6699_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,0,2,6,3] [] [] t6699 = true := by
  decide +kernel
def t6698 : CertTree := (.dual 10002 [(347,p 0x2e5a922d482e992628d1883162882),(925,p 0x2e5a922d482688e628d1483122082),(57,p 0xb96a48a52099e318a10840e1882),(87,p 0x5cb52452903cd18c50e1882),(231,p 0x2e52923cd18c50e1882),(87,p 0x2e52923cd18c50a1082)] [])
theorem t6698_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,6,2,0,3] [] [] t6698 = true := by
  decide +kernel
def t6697 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6697_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,6,0,2,0,3] [] [] t6697 = true := by
  decide +kernel
def t6696 : CertTree := (.branch false t14434 [(1,t14435),(3,t14436),(6,t14437),(7,t14438),(9,t14439)])
theorem t6696_ok : checkTreeNode 12 85 7 [1,0,4,0,5,6,0,0,2,0,3] [] [] t6696 = true := by
  dsimp only [t6696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14434_ok,t14435_ok,t14436_ok,t14437_ok,t14438_ok,t14439_ok]
  decide +kernel
def t6695 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t6695_ok : checkTreeNode 12 85 7 [1,0,4,6,5,0,0,0,2,0,3] [] [] t6695 = true := by
  decide +kernel
def t6694 : CertTree := (.advance 0 2 t14433)
theorem t6694_ok : checkTreeNode 12 85 7 [1,6,4,0,5,0,0,0,2,0,3] [] [] t6694 = true := by
  dsimp only [t6694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14433_ok]
  decide +kernel
def t6693 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t6693_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,0,2,0,3] [6] [] t6693 = true := by
  decide +kernel
def t6692 : CertTree := (.branch false t14426 [(3,t14427),(4,t14428),(5,t14429),(6,t14430),(7,t14431),(9,t14432)])
theorem t6692_ok : checkTreeNode 12 85 7 [1,5,4,0,0,0,0,0,2,0,3] [] [] t6692 = true := by
  dsimp only [t6692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14426_ok,t14427_ok,t14428_ok,t14429_ok,t14430_ok,t14431_ok,t14432_ok]
  decide +kernel
def t2570 : CertTree := (.conflictDup 7 9 9 11)
theorem t2570_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,5,2,4,3] [] [] t2570 = true := by
  decide +kernel
def t2569 : CertTree := (.dual 10001 [(167,p 0x172d072679e6962882),(500,p 0x172d072679e5922082),(666,p 0x1525071e79658e1882),(334,p 0x1e59238a1082),(1166,p 0x1a59238a1082)] [])
theorem t2569_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,0,2,4,3] [] [] t2569 = true := by
  decide +kernel
def t2568 : CertTree := (.dual 2 [(1,p 0x133c739869248a1082)] [])
theorem t2568_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,0,2,4,3] [] [] t2568 = true := by
  decide +kernel
def t2567 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51a58e1882),(833,p 0x3cd18c51238a1082),(833,p 0x1ce71238a1082)] [])
theorem t2567_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,0,2,4,3] [] [] t2567 = true := by
  decide +kernel
def t2566 : CertTree := (.dual 2 [(1,p 0x133cf2c529048a1082)] [])
theorem t2566_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,0,2,4,3] [] [] t2566 = true := by
  decide +kernel
def t2565 : CertTree := (.dual 10000 [(357,p 0x175d33cf1883122082),(357,p 0x1754f3cb1483122082),(1072,p 0x153cf34b10830e1882),(714,p 0x44f34b10840a1082),(714,p 0x1e6962108),(715,p 0x79a294a)] [])
theorem t2565_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,0,2,4,3] [] [] t2565 = true := by
  decide +kernel
def t2564 : CertTree := (.conflictDup 0 2 8 10)
theorem t2564_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,0,2,4,3] [] [] t2564 = true := by
  decide +kernel
def t2563 : CertTree := (.dual 48 [(2,p 0x2eba689e6962882),(1,p 0x2e9a279a5922082),(2,p 0x2e8a279a4922082),(3,p 0x2289e69638e1882),(1,p 0x44f34b10840a1082)] [])
theorem t2563_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,0,2,4,3] [5] [] t2563 = true := by
  decide +kernel
def t2530 : CertTree := (.branch false t6714 [(1,t6715),(3,t6716),(4,t6717),(5,t6718),(6,t6719),(7,t6720)])
theorem t2530_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,0,2,5,3] [] [] t2530 = true := by
  dsimp only [t2530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6714_ok,t6715_ok,t6716_ok,t6717_ok,t6718_ok,t6719_ok,t6720_ok]
  decide +kernel
def t2529 : CertTree := (.dual 10002 [(121,p 0x5cb5245a905d54cd1883162882),(1243,p 0x5cb5245a904d13cd1483122082),(91,p 0x172d4916a4113cd10840e1882),(212,p 0x2e529244f18a50e1882),(91,p 0x2e529244d18a50e1882)] [])
theorem t2529_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,5,2,0,3] [] [] t2529 = true := by
  decide +kernel
def t2528 : CertTree := (.branch false t6707 [(1,t6708),(3,t6709),(4,t6710),(5,t6711),(7,t6712),(9,t6713)])
theorem t2528_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,5,0,2,0,3] [] [] t2528 = true := by
  dsimp only [t2528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6707_ok,t6708_ok,t6709_ok,t6710_ok,t6711_ok,t6712_ok,t6713_ok]
  decide +kernel
def t2527 : CertTree := (.branch false t6700 [(1,t6701),(3,t6702),(4,t6703),(6,t6704),(7,t6705),(9,t6706)])
theorem t2527_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,0,0,2,0,3] [] [] t2527 = true := by
  dsimp only [t2527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6700_ok,t6701_ok,t6702_ok,t6703_ok,t6704_ok,t6705_ok,t6706_ok]
  decide +kernel
def t2526 : CertTree := (.branch false t6693 [(1,t6694),(3,t6695),(5,t6696),(6,t6697),(7,t6698),(9,t6699)])
theorem t2526_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,0,0,2,0,3] [] [] t2526 = true := by
  dsimp only [t2526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6693_ok,t6694_ok,t6695_ok,t6696_ok,t6697_ok,t6698_ok,t6699_ok]
  decide +kernel
def t2525 : CertTree := (.dual 10002 [(140,p 0x5cb524baa99e39481ca3162882),(1224,p 0x5cb524ba689e314814a3122082),(174,p 0x5cb52489e79a314814a3122082),(245,p 0x2e5a923cf14a50a1082)] [])
theorem t2525_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,0,0,2,0,3] [] [] t2525 = true := by
  decide +kernel
def t2524 : CertTree := (.advance 0 2 t6692)
theorem t2524_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,0,0,2,0,3] [] [] t2524 = true := by
  dsimp only [t2524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6692_ok]
  decide +kernel
def t2523 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t2523_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,0,2,0,3] [5] [] t2523 = true := by
  decide +kernel
def t795 : CertTree := (.dual 10001 [(60,p 0x172d6a2eba689e39481ca3162882),(181,p 0x172d6a2eba689e39481ca3122082),(964,p 0x172d6a2eba689e314814a3122082),(60,p 0x172d6a2eaa689e314814a3122082),(181,p 0x172d6a2e9a289e314814a3122082),(120,p 0xb96b5174513cd14a4122082),(121,p 0x2e5ad44d144f14a50e1882)] [])
theorem t795_ok : checkTreeNode 12 85 5 [1,0,3,4,0,0,0,0,0,2,0] [] [] t795 = true := by
  decide +kernel
def t794 : CertTree := (.dual 10 [(1,p 0x172d6a2eba689e68a41842082102),(1,p 0x172d6a2e8a279a2908),(1,p 0x5cb5a889e6962108),(1,p 0x5ad6)] [])
theorem t794_ok : checkTreeNode 12 85 5 [1,4,3,0,0,0,0,0,0,2,0] [] [] t794 = true := by
  decide +kernel
def t793 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f1883162882),(1,p 0x2e5ad45d74d13cd1483122082),(2,p 0x2e5ad45d74513cd1083122082),(3,p 0xb96b5174513cd14840e1882),(1,p 0x2e5ad444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t793_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,0,0,2,0] [4] [] t793 = true := by
  decide +kernel
def t791 : CertTree := (.branch false t2563 [(1,t2564),(2,t2565),(3,t2566),(4,t2567),(5,t2568),(6,t2569),(7,t2570)])
theorem t791_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,2,4,3] [] [] t791 = true := by
  dsimp only [t791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2563_ok,t2564_ok,t2565_ok,t2566_ok,t2567_ok,t2568_ok,t2569_ok,t2570_ok]
  decide +kernel
def t790 : CertTree := (.dual 9998 [(31,p 0xb96a48b520baeba269a3082),(32,p 0xb96a48b520ba699e6962882),(126,p 0xb96a48b520ba699a5922082),(31,p 0xb96a48b520ba689a5922082),(1069,p 0xb96a48b5209a279a5922082),(63,p 0xb96a48b5209a269a38e1882),(157,p 0xb96a48b52099a69638e1882),(63,p 0xb96a48b52099a69638a1082),(535,p 0xd14a50a1082)] [])
theorem t790_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,4,2,0,3] [] [] t790 = true := by
  decide +kernel
def t785 : CertTree := (.branch false t2523 [(1,t2524),(3,t2525),(4,t2526),(5,t2527),(6,t2528),(7,t2529),(9,t2530)])
theorem t785_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,0,0,2,0,3] [] [] t785 = true := by
  dsimp only [t785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2523_ok,t2524_ok,t2525_ok,t2526_ok,t2527_ok,t2528_ok,t2529_ok,t2530_ok]
  decide +kernel
end Pure12L85
