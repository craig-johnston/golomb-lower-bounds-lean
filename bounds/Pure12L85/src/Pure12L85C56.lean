import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188204 : CertTree := (.conflictDup 4 7 8 11)
theorem t188204_ok : checkTreeNode 12 85 14 [1,9,12,0,2,4,13,7,11,5,3] [] [] t188204 = true := by
  decide +kernel
def t188203 : CertTree := (.conflictDup 3 6 8 11)
theorem t188203_ok : checkTreeNode 12 85 14 [1,9,12,13,2,4,0,7,11,5,3] [] [] t188203 = true := by
  decide +kernel
def t188202 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188202_ok : checkTreeNode 12 85 14 [1,9,12,0,2,4,0,7,11,5,3] [13] [] t188202 = true := by
  decide +kernel
def t161037 : CertTree := (.conflictDup 6 8 8 11)
theorem t161037_ok : checkTreeNode 12 85 13 [1,9,0,0,2,4,12,7,11,5,3] [] [] t161037 = true := by
  decide +kernel
def t161036 : CertTree := (.conflictDup 3 6 7 9)
theorem t161036_ok : checkTreeNode 12 85 13 [1,9,0,12,2,4,0,7,11,5,3] [] [] t161036 = true := by
  decide +kernel
def t161035 : CertTree := (.branch false t188202 [(3,t188203),(6,t188204)])
theorem t161035_ok : checkTreeNode 12 85 13 [1,9,12,0,2,4,0,7,11,5,3] [] [] t161035 = true := by
  dsimp only [t161035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188202_ok,t188203_ok,t188204_ok]
  decide +kernel
def t161034 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161034_ok : checkTreeNode 12 85 13 [1,9,0,0,2,4,0,7,11,5,3] [12] [] t161034 = true := by
  decide +kernel
def t161033 : CertTree := (.conflictDup 1 3 8 11)
theorem t161033_ok : checkTreeNode 12 85 13 [1,9,11,0,2,4,0,7,12,5,3] [] [] t161033 = true := by
  decide +kernel
def t161032 : CertTree := (.dual 33 [(2,p 0x2e5a502d2714930a49488c41862083102),(1,p 0x2e5a5025271a2906)] [])
theorem t161032_ok : checkTreeNode 12 85 13 [1,9,11,0,2,4,12,7,0,5,3] [] [] t161032 = true := by
  decide +kernel
def t161031 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161031_ok : checkTreeNode 12 85 13 [1,9,11,12,2,4,0,7,0,5,3] [] [] t161031 = true := by
  decide +kernel
def t161030 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161030_ok : checkTreeNode 12 85 13 [1,9,11,0,2,4,0,7,0,5,3] [12] [] t161030 = true := by
  decide +kernel
def t161029 : CertTree := (.conflictDup 1 3 8 10)
theorem t161029_ok : checkTreeNode 12 85 13 [1,10,7,0,2,4,0,9,12,5,3] [] [] t161029 = true := by
  decide +kernel
def t161028 : CertTree := (.conflictDup 0 3 4 7)
theorem t161028_ok : checkTreeNode 12 85 13 [1,10,7,0,2,4,12,9,0,5,3] [] [] t161028 = true := by
  decide +kernel
def t161027 : CertTree := (.conflictDup 0 3 3 6)
theorem t161027_ok : checkTreeNode 12 85 13 [1,10,7,12,2,4,0,9,0,5,3] [] [] t161027 = true := by
  decide +kernel
def t161026 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161026_ok : checkTreeNode 12 85 13 [1,10,7,0,2,4,0,9,0,5,3] [12] [] t161026 = true := by
  decide +kernel
def t161025 : CertTree := (.conflictDup 0 3 8 10)
theorem t161025_ok : checkTreeNode 12 85 13 [1,9,7,0,2,4,0,11,12,5,3] [] [] t161025 = true := by
  decide +kernel
def t161024 : CertTree := (.conflictDup 1 3 5 7)
theorem t161024_ok : checkTreeNode 12 85 13 [1,9,7,0,2,4,12,11,0,5,3] [] [] t161024 = true := by
  decide +kernel
def t161023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161023_ok : checkTreeNode 12 85 13 [1,9,7,12,2,4,0,11,0,5,3] [] [] t161023 = true := by
  decide +kernel
def t161022 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161022_ok : checkTreeNode 12 85 13 [1,9,7,0,2,4,0,11,0,5,3] [12] [] t161022 = true := by
  decide +kernel
def t122774 : CertTree := (.branch false t161034 [(2,t161035),(3,t161036),(6,t161037)])
theorem t122774_ok : checkTreeNode 12 85 12 [1,9,0,0,2,4,0,7,11,5,3] [] [] t122774 = true := by
  dsimp only [t122774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161034_ok,t161035_ok,t161036_ok,t161037_ok]
  decide +kernel
def t122773 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t122773_ok : checkTreeNode 12 85 12 [1,9,0,0,2,4,11,7,0,5,3] [] [] t122773 = true := by
  decide +kernel
def t122772 : CertTree := (.dual 9997 [(714,p 0x5cb4a0b94730939441c834618830c2),(1429,p 0x94a418c6)] [])
theorem t122772_ok : checkTreeNode 12 85 12 [1,9,0,11,2,4,0,7,0,5,3] [] [] t122772 = true := by
  decide +kernel
def t122771 : CertTree := (.branch false t161030 [(3,t161031),(6,t161032),(8,t161033)])
theorem t122771_ok : checkTreeNode 12 85 12 [1,9,11,0,2,4,0,7,0,5,3] [] [] t122771 = true := by
  dsimp only [t122771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161030_ok,t161031_ok,t161032_ok,t161033_ok]
  decide +kernel
def t122770 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122770_ok : checkTreeNode 12 85 12 [1,9,0,0,2,4,0,7,0,5,3] [11] [] t122770 = true := by
  decide +kernel
def t122769 : CertTree := (.branch false t161026 [(3,t161027),(6,t161028),(8,t161029)])
theorem t122769_ok : checkTreeNode 12 85 12 [1,10,7,0,2,4,0,9,0,5,3] [] [] t122769 = true := by
  dsimp only [t122769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161026_ok,t161027_ok,t161028_ok,t161029_ok]
  decide +kernel
def t122768 : CertTree := (.conflictDup 1 3 8 10)
theorem t122768_ok : checkTreeNode 12 85 12 [1,9,7,0,2,4,0,0,11,5,3] [] [] t122768 = true := by
  decide +kernel
def t122767 : CertTree := (.branch false t161022 [(3,t161023),(6,t161024),(8,t161025)])
theorem t122767_ok : checkTreeNode 12 85 12 [1,9,7,0,2,4,0,11,0,5,3] [] [] t122767 = true := by
  dsimp only [t122767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161022_ok,t161023_ok,t161024_ok,t161025_ok]
  decide +kernel
def t122766 : CertTree := (.conflictDup 0 3 4 7)
theorem t122766_ok : checkTreeNode 12 85 12 [1,9,7,0,2,4,11,0,0,5,3] [] [] t122766 = true := by
  decide +kernel
def t122765 : CertTree := (.conflictDup 0 3 3 6)
theorem t122765_ok : checkTreeNode 12 85 12 [1,9,7,11,2,4,0,0,0,5,3] [] [] t122765 = true := by
  decide +kernel
def t122764 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t122764_ok : checkTreeNode 12 85 12 [1,9,7,0,2,4,0,0,0,5,3] [11] [] t122764 = true := by
  decide +kernel
def t122763 : CertTree := (.conflictDup 5 7 8 10)
theorem t122763_ok : checkTreeNode 12 85 12 [1,7,0,0,2,4,11,9,5,10,3] [] [] t122763 = true := by
  decide +kernel
def t122762 : CertTree := (.conflictDup 3 5 9 11)
theorem t122762_ok : checkTreeNode 12 85 12 [1,7,0,11,2,4,0,9,5,10,3] [] [] t122762 = true := by
  decide +kernel
def t122761 : CertTree := (.conflictDup 1 3 8 11)
theorem t122761_ok : checkTreeNode 12 85 12 [1,7,11,0,2,4,0,9,5,10,3] [] [] t122761 = true := by
  decide +kernel
def t122760 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122760_ok : checkTreeNode 12 85 12 [1,7,0,0,2,4,0,9,5,10,3] [11] [] t122760 = true := by
  decide +kernel
def t85746 : CertTree := (.branch false t122770 [(2,t122771),(3,t122772),(6,t122773),(8,t122774)])
theorem t85746_ok : checkTreeNode 12 85 11 [1,9,0,0,2,4,0,7,0,5,3] [] [] t85746 = true := by
  dsimp only [t85746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122770_ok,t122771_ok,t122772_ok,t122773_ok,t122774_ok]
  decide +kernel
def t85745 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t85745_ok : checkTreeNode 12 85 11 [1,0,7,0,2,4,0,10,9,5,3] [] [] t85745 = true := by
  decide +kernel
def t85744 : CertTree := (.conflictDup 5 7 8 10)
theorem t85744_ok : checkTreeNode 12 85 11 [1,0,7,0,2,4,10,0,9,5,3] [] [] t85744 = true := by
  decide +kernel
def t85743 : CertTree := (.conflictDup 2 4 8 11)
theorem t85743_ok : checkTreeNode 12 85 11 [1,0,7,10,2,4,0,0,9,5,3] [] [] t85743 = true := by
  decide +kernel
def t85742 : CertTree := (.conflictDup 1 3 8 11)
theorem t85742_ok : checkTreeNode 12 85 11 [1,10,7,0,2,4,0,0,9,5,3] [] [] t85742 = true := by
  decide +kernel
def t85741 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t85741_ok : checkTreeNode 12 85 11 [1,0,7,0,2,4,0,0,9,5,3] [10] [] t85741 = true := by
  decide +kernel
def t85740 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t85740_ok : checkTreeNode 12 85 11 [1,0,7,0,2,4,0,9,10,5,3] [] [] t85740 = true := by
  decide +kernel
def t85739 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t85739_ok : checkTreeNode 12 85 11 [1,0,7,0,2,4,10,9,0,5,3] [] [] t85739 = true := by
  decide +kernel
def t85738 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85738_ok : checkTreeNode 12 85 11 [1,0,7,10,2,4,0,9,0,5,3] [] [] t85738 = true := by
  decide +kernel
def t85737 : CertTree := (.advance 0 2 t122769)
theorem t85737_ok : checkTreeNode 12 85 11 [1,10,7,0,2,4,0,9,0,5,3] [] [] t85737 = true := by
  dsimp only [t85737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122769_ok]
  decide +kernel
def t85736 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85736_ok : checkTreeNode 12 85 11 [1,0,7,0,2,4,0,9,0,5,3] [10] [] t85736 = true := by
  decide +kernel
def t85735 : CertTree := (.branch false t122764 [(3,t122765),(6,t122766),(7,t122767),(8,t122768)])
theorem t85735_ok : checkTreeNode 12 85 11 [1,9,7,0,2,4,0,0,0,5,3] [] [] t85735 = true := by
  dsimp only [t85735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122764_ok,t122765_ok,t122766_ok,t122767_ok,t122768_ok]
  decide +kernel
def t85734 : CertTree := (.branch false t122760 [(2,t122761),(3,t122762),(6,t122763)])
theorem t85734_ok : checkTreeNode 12 85 11 [1,7,0,0,2,4,0,9,5,10,3] [] [] t85734 = true := by
  dsimp only [t85734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122760_ok,t122761_ok,t122762_ok,t122763_ok]
  decide +kernel
def t85733 : CertTree := (.conflictDup 5 7 7 9)
theorem t85733_ok : checkTreeNode 12 85 11 [1,7,0,0,2,4,10,9,5,0,3] [] [] t85733 = true := by
  decide +kernel
def t85732 : CertTree := (.dual 9997 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2)] [])
theorem t85732_ok : checkTreeNode 12 85 11 [1,7,0,10,2,4,0,9,5,0,3] [] [] t85732 = true := by
  decide +kernel
def t85731 : CertTree := (.dual 10003 [(370,p 0xb96a48b520b96730939488c41862083102),(371,p 0xb96a48b520a94730939478c41862083102),(1111,p 0x5294)] [])
theorem t85731_ok : checkTreeNode 12 85 11 [1,7,10,0,2,4,0,9,5,0,3] [] [] t85731 = true := by
  decide +kernel
def t85730 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t85730_ok : checkTreeNode 12 85 11 [1,7,0,0,2,4,0,9,5,0,3] [10] [] t85730 = true := by
  decide +kernel
def t49833 : CertTree := (.dual 10002 [(1667,p 0x2241cc20e51a58e1882),(833,p 0x1638a1082),(833,p 0x38a1082)] [])
theorem t49833_ok : checkTreeNode 12 85 10 [1,0,0,0,2,4,0,7,9,5,3] [] [] t49833 = true := by
  decide +kernel
def t49832 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082)] [])
theorem t49832_ok : checkTreeNode 12 85 10 [1,0,0,0,2,4,9,7,0,5,3] [] [] t49832 = true := by
  decide +kernel
def t49831 : CertTree := (.dual 5001 [(285,p 0xb96941728e612728839069a3082),(63,p 0x5cb4a099073083946962882),(190,p 0x2e5a5044739858e1882)] [])
theorem t49831_ok : checkTreeNode 12 85 10 [1,0,0,9,2,4,0,7,0,5,3] [] [] t49831 = true := by
  decide +kernel
def t49830 : CertTree := (.dual 6 [(1,p 0xb96941120e610728d18830e1882)] [])
theorem t49830_ok : checkTreeNode 12 85 10 [1,0,9,0,2,4,0,7,0,5,3] [] [] t49830 = true := by
  decide +kernel
def t49829 : CertTree := (.advance 0 2 t85746)
theorem t49829_ok : checkTreeNode 12 85 10 [1,9,0,0,2,4,0,7,0,5,3] [] [] t49829 = true := by
  dsimp only [t49829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85746_ok]
  decide +kernel
def t49828 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t49828_ok : checkTreeNode 12 85 10 [1,0,0,0,2,4,0,7,0,5,3] [9] [] t49828 = true := by
  decide +kernel
def t49827 : CertTree := (.branch false t85741 [(1,t85742),(3,t85743),(6,t85744),(7,t85745)])
theorem t49827_ok : checkTreeNode 12 85 10 [1,0,7,0,2,4,0,0,9,5,3] [] [] t49827 = true := by
  dsimp only [t49827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85741_ok,t85742_ok,t85743_ok,t85744_ok,t85745_ok]
  decide +kernel
def t49826 : CertTree := (.branch false t85736 [(1,t85737),(3,t85738),(6,t85739),(8,t85740)])
theorem t49826_ok : checkTreeNode 12 85 10 [1,0,7,0,2,4,0,9,0,5,3] [] [] t49826 = true := by
  dsimp only [t49826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85736_ok,t85737_ok,t85738_ok,t85739_ok,t85740_ok]
  decide +kernel
def t49825 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t49825_ok : checkTreeNode 12 85 10 [1,0,7,0,2,4,9,0,0,5,3] [] [] t49825 = true := by
  decide +kernel
def t49824 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t49824_ok : checkTreeNode 12 85 10 [1,0,7,9,2,4,0,0,0,5,3] [] [] t49824 = true := by
  decide +kernel
def t49823 : CertTree := (.advance 0 2 t85735)
theorem t49823_ok : checkTreeNode 12 85 10 [1,9,7,0,2,4,0,0,0,5,3] [] [] t49823 = true := by
  dsimp only [t49823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85735_ok]
  decide +kernel
def t49822 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t49822_ok : checkTreeNode 12 85 10 [1,0,7,0,2,4,0,0,0,5,3] [9] [] t49822 = true := by
  decide +kernel
def t49821 : CertTree := (.dual 3 [(1,p 0x4cf1ce60e728d1c318818c2)] [])
theorem t49821_ok : checkTreeNode 12 85 10 [1,7,0,0,2,4,0,0,5,9,3] [] [] t49821 = true := by
  decide +kernel
def t49820 : CertTree := (.branch false t85730 [(2,t85731),(3,t85732),(6,t85733),(9,t85734)])
theorem t49820_ok : checkTreeNode 12 85 10 [1,7,0,0,2,4,0,9,5,0,3] [] [] t49820 = true := by
  dsimp only [t49820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85730_ok,t85731_ok,t85732_ok,t85733_ok,t85734_ok]
  decide +kernel
def t49819 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e29061482913c618830c2),(294,p 0x172d492e520e250612828f34618830c2),(294,p 0x5cb524990838d1c318818c2),(294,p 0x172d4912840d1c318818c2),(883,p 0x16a50842018c6),(882,p 0x5294)] [])
theorem t49819_ok : checkTreeNode 12 85 10 [1,7,0,0,2,4,9,0,5,0,3] [] [] t49819 = true := by
  decide +kernel
def t49818 : CertTree := (.dual 9998 [(294,p 0x172d492eb94730a39441c83c618830c2),(294,p 0x172d492ea92730939439c834618830c2),(294,p 0xb96a49344739839ca1c318818c2),(294,p 0xb96a4933c739839ca1c318818c2),(883,p 0x16a50842018c6),(882,p 0x5294)] [])
theorem t49818_ok : checkTreeNode 12 85 10 [1,7,0,9,2,4,0,0,5,0,3] [] [] t49818 = true := by
  decide +kernel
def t49817 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908),(1176,p 0xa5284210)] [])
theorem t49817_ok : checkTreeNode 12 85 10 [1,7,9,0,2,4,0,0,5,0,3] [] [] t49817 = true := by
  decide +kernel
def t49816 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t49816_ok : checkTreeNode 12 85 10 [1,7,0,0,2,4,0,0,5,0,3] [9] [] t49816 = true := by
  decide +kernel
def t49815 : CertTree := (.dual 10002 [(1111,p 0x1320e610728d18830e1882),(556,p 0x111ce60e728d18830e1882),(1666,p 0xa1082)] [])
theorem t49815_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,0,9,8,7,3] [] [] t49815 = true := by
  decide +kernel
def t49814 : CertTree := (.conflictDup 4 7 8 10)
theorem t49814_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,9,0,8,7,3] [] [] t49814 = true := by
  decide +kernel
def t49813 : CertTree := (.conflictDup 3 6 8 10)
theorem t49813_ok : checkTreeNode 12 85 10 [1,0,5,9,2,4,0,0,8,7,3] [] [] t49813 = true := by
  decide +kernel
def t49812 : CertTree := (.conflictDup 0 2 9 11)
theorem t49812_ok : checkTreeNode 12 85 10 [1,9,5,0,2,4,0,0,8,7,3] [] [] t49812 = true := by
  decide +kernel
def t49811 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t49811_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,0,0,8,7,3] [9] [] t49811 = true := by
  decide +kernel
def t49810 : CertTree := (.dual 10002 [(1111,p 0x1320e610728d18830e1882),(556,p 0x111ce60e728d18830e1882),(1666,p 0xa1082)] [])
theorem t49810_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,0,8,9,7,3] [] [] t49810 = true := by
  decide +kernel
def t49809 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1333,p 0xa1082)] [])
theorem t49809_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,9,8,0,7,3] [] [] t49809 = true := by
  decide +kernel
def t49808 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t49808_ok : checkTreeNode 12 85 10 [1,0,5,9,2,4,0,8,0,7,3] [] [] t49808 = true := by
  decide +kernel
def t49807 : CertTree := (.conflictDup 0 2 9 11)
theorem t49807_ok : checkTreeNode 12 85 10 [1,9,5,0,2,4,0,8,0,7,3] [] [] t49807 = true := by
  decide +kernel
def t49806 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t49806_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,0,8,0,7,3] [9] [] t49806 = true := by
  decide +kernel
def t49805 : CertTree := (.dual 10002 [(1111,p 0x1320e610728d18830e1882),(556,p 0x111ce60e728d18830e1882),(1666,p 0xa1082)] [])
theorem t49805_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,0,9,7,8,3] [] [] t49805 = true := by
  decide +kernel
def t49804 : CertTree := (.conflictDup 4 7 8 10)
theorem t49804_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,9,0,7,8,3] [] [] t49804 = true := by
  decide +kernel
def t49803 : CertTree := (.conflictDup 3 5 9 11)
theorem t49803_ok : checkTreeNode 12 85 10 [1,0,5,9,2,4,0,0,7,8,3] [] [] t49803 = true := by
  decide +kernel
def t49802 : CertTree := (.conflictDup 0 3 8 10)
theorem t49802_ok : checkTreeNode 12 85 10 [1,9,5,0,2,4,0,0,7,8,3] [] [] t49802 = true := by
  decide +kernel
def t49801 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t49801_ok : checkTreeNode 12 85 10 [1,0,5,0,2,4,0,0,7,8,3] [9] [] t49801 = true := by
  decide +kernel
def t25834 : CertTree := (.branch false t49828 [(1,t49829),(2,t49830),(3,t49831),(6,t49832),(8,t49833)])
theorem t25834_ok : checkTreeNode 12 85 9 [1,0,0,0,2,4,0,7,0,5,3] [] [] t25834 = true := by
  dsimp only [t25834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49828_ok,t49829_ok,t49830_ok,t49831_ok,t49832_ok,t49833_ok]
  decide +kernel
def t25833 : CertTree := (.branch false t49822 [(1,t49823),(3,t49824),(6,t49825),(7,t49826),(8,t49827)])
theorem t25833_ok : checkTreeNode 12 85 9 [1,0,7,0,2,4,0,0,0,5,3] [] [] t25833 = true := by
  dsimp only [t25833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49822_ok,t49823_ok,t49824_ok,t49825_ok,t49826_ok,t49827_ok]
  decide +kernel
def t25832 : CertTree := (.dual 9998 [(161,p 0x5d72ce614728f1c831a3082),(1129,p 0x5d11ce60e728d14830e1882),(54,p 0x4cf1ce60e728d14830e1882),(914,p 0x133c739839ca14840e1882)] [])
theorem t25832_ok : checkTreeNode 12 85 9 [1,0,7,0,2,4,0,0,5,8,3] [] [] t25832 = true := by
  decide +kernel
def t25831 : CertTree := (.dual 10002 [(403,p 0x172d4916a41324e612728d1883162882),(726,p 0x172d4916a41320e610728d18830e1882),(323,p 0x172d4916a4111ce60e728d14830e1882),(1290,p 0x294a0a1082)] [])
theorem t25831_ok : checkTreeNode 12 85 9 [1,0,7,0,2,4,0,8,5,0,3] [] [] t25831 = true := by
  decide +kernel
def t25830 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061482911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t25830_ok : checkTreeNode 12 85 9 [1,0,7,0,2,4,8,0,5,0,3] [] [] t25830 = true := by
  decide +kernel
def t25829 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t25829_ok : checkTreeNode 12 85 9 [1,0,7,8,2,4,0,0,5,0,3] [] [] t25829 = true := by
  decide +kernel
def t25828 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908),(1176,p 0xa5284210)] [])
theorem t25828_ok : checkTreeNode 12 85 9 [1,8,7,0,2,4,0,0,5,0,3] [] [] t25828 = true := by
  decide +kernel
def t25827 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t25827_ok : checkTreeNode 12 85 9 [1,0,7,0,2,4,0,0,5,0,3] [8] [] t25827 = true := by
  decide +kernel
def t25826 : CertTree := (.branch false t49816 [(2,t49817),(3,t49818),(6,t49819),(7,t49820),(9,t49821)])
theorem t25826_ok : checkTreeNode 12 85 9 [1,7,0,0,2,4,0,0,5,0,3] [] [] t25826 = true := by
  dsimp only [t25826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49816_ok,t49817_ok,t49818_ok,t49819_ok,t49820_ok,t49821_ok]
  decide +kernel
def t25825 : CertTree := (.branch false t49811 [(1,t49812),(3,t49813),(6,t49814),(7,t49815)])
theorem t25825_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,0,0,8,7,3] [] [] t25825 = true := by
  dsimp only [t25825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49811_ok,t49812_ok,t49813_ok,t49814_ok,t49815_ok]
  decide +kernel
def t25824 : CertTree := (.branch false t49806 [(1,t49807),(3,t49808),(6,t49809),(8,t49810)])
theorem t25824_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,0,8,0,7,3] [] [] t25824 = true := by
  dsimp only [t25824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49806_ok,t49807_ok,t49808_ok,t49809_ok,t49810_ok]
  decide +kernel
def t25823 : CertTree := (.dual 10009 [(125,p 0xbae5a0e2d0616829120831e3882),(188,p 0xbae5a0e2d0614829120831e3882),(125,p 0xbae5a0e2d061482911c831a3082),(1250,p 0xba2420e14840e1882)] [])
theorem t25823_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,8,0,0,7,3] [] [] t25823 = true := by
  decide +kernel
def t25822 : CertTree := (.conflictDup 3 5 9 11)
theorem t25822_ok : checkTreeNode 12 85 9 [1,0,5,8,2,4,0,0,0,7,3] [] [] t25822 = true := by
  decide +kernel
def t25821 : CertTree := (.dual 10001 [(185,p 0xbae992730839478e41862083102),(556,p 0xbae990730839468c41852082902),(370,p 0x2e99e39cc1ce51a2906),(3148,p 0x9a239ce)] [])
theorem t25821_ok : checkTreeNode 12 85 9 [1,8,5,0,2,4,0,0,0,7,3] [] [] t25821 = true := by
  decide +kernel
def t25820 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t25820_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,0,0,0,7,3] [8] [] t25820 = true := by
  decide +kernel
def t25819 : CertTree := (.branch false t49801 [(1,t49802),(3,t49803),(6,t49804),(7,t49805)])
theorem t25819_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,0,0,7,8,3] [] [] t25819 = true := by
  dsimp only [t25819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49801_ok,t49802_ok,t49803_ok,t49804_ok,t49805_ok]
  decide +kernel
def t25818 : CertTree := (.dual 10005 [(290,p 0x172d4916a4172ce61672911c831a3082),(435,p 0x172d4916a41524e612728f18831a3082),(1376,p 0x294a0a1082)] [])
theorem t25818_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,0,8,7,0,3] [] [] t25818 = true := by
  decide +kernel
def t25817 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061482911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t25817_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,8,0,7,0,3] [] [] t25817 = true := by
  decide +kernel
def t25816 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t25816_ok : checkTreeNode 12 85 9 [1,0,5,8,2,4,0,0,7,0,3] [] [] t25816 = true := by
  decide +kernel
def t25815 : CertTree := (.dual 10000 [(769,p 0x172d492ea92730939478c41862083102),(1539,p 0x1729492239ce)] [])
theorem t25815_ok : checkTreeNode 12 85 9 [1,8,5,0,2,4,0,0,7,0,3] [] [] t25815 = true := by
  decide +kernel
def t25814 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t25814_ok : checkTreeNode 12 85 9 [1,0,5,0,2,4,0,0,7,0,3] [8] [] t25814 = true := by
  decide +kernel
def t12710 : CertTree := (.dual 9998 [(205,p 0xbae59cc2ce52279a3082),(137,p 0xba239cc1ce51a58e1882),(206,p 0xba239cc1ce51a48e1882),(753,p 0xb9e39cc1ce51a48e1882),(137,p 0x99e39cc1ce51a48e1882),(343,p 0x99e39cc1ce51a38e1882),(411,p 0x99e39cc1ce51638e1882)] [])
theorem t12710_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,0,7,5,3] [] [] t12710 = true := by
  decide +kernel
def t12709 : CertTree := (.advance 9 11 t25834)
theorem t12709_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,7,0,5,3] [] [] t12709 = true := by
  dsimp only [t12709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25834_ok]
  decide +kernel
def t12708 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t12708_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,7,0,0,5,3] [] [] t12708 = true := by
  decide +kernel
def t12707 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t12707_ok : checkTreeNode 12 85 8 [1,0,0,7,2,4,0,0,0,5,3] [] [] t12707 = true := by
  decide +kernel
def t12706 : CertTree := (.advance 9 11 t25833)
theorem t12706_ok : checkTreeNode 12 85 8 [1,0,7,0,2,4,0,0,0,5,3] [] [] t12706 = true := by
  dsimp only [t12706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25833_ok]
  decide +kernel
def t12705 : CertTree := (.conflictDup 0 2 9 11)
theorem t12705_ok : checkTreeNode 12 85 8 [1,7,0,0,2,4,0,0,0,5,3] [] [] t12705 = true := by
  decide +kernel
def t12704 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t12704_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,0,0,5,3] [7] [] t12704 = true := by
  decide +kernel
def t12703 : CertTree := (.dual 9998 [(205,p 0xbae59cc2ce52279a3082),(137,p 0xba239cc1ce51a58e1882),(206,p 0xba239cc1ce51a48e1882),(753,p 0xb9e39cc1ce51a48e1882),(137,p 0x99e39cc1ce51a48e1882),(343,p 0x99e39cc1ce51a38e1882),(411,p 0x99e39cc1ce51638e1882)] [])
theorem t12703_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,0,5,7,3] [] [] t12703 = true := by
  decide +kernel
def t12702 : CertTree := (.dual 9998 [(588,p 0x2e5a922d482e51cc24e51e69a3082),(588,p 0x2e5a922d482239cc1ce51a48e1882),(589,p 0xb52838a1082)] [])
theorem t12702_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,7,5,0,3] [] [] t12702 = true := by
  decide +kernel
def t12701 : CertTree := (.dual 9998 [(294,p 0x2e5a925cb41c520c29052279a3082),(294,p 0x2e5a925ca41c4a0c25051e69a3082),(294,p 0xb96a49321071a38e1882),(294,p 0x2e5a9225081a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t12701_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,7,0,5,0,3] [] [] t12701 = true := by
  decide +kernel
def t12700 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t12700_ok : checkTreeNode 12 85 8 [1,0,0,7,2,4,0,0,5,0,3] [] [] t12700 = true := by
  decide +kernel
def t12699 : CertTree := (.branch false t25827 [(1,t25828),(3,t25829),(6,t25830),(7,t25831),(9,t25832)])
theorem t12699_ok : checkTreeNode 12 85 8 [1,0,7,0,2,4,0,0,5,0,3] [] [] t12699 = true := by
  dsimp only [t12699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25827_ok,t25828_ok,t25829_ok,t25830_ok,t25831_ok,t25832_ok]
  decide +kernel
def t12698 : CertTree := (.advance 0 2 t25826)
theorem t12698_ok : checkTreeNode 12 85 8 [1,7,0,0,2,4,0,0,5,0,3] [] [] t12698 = true := by
  dsimp only [t12698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25826_ok]
  decide +kernel
def t12697 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t12697_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,0,5,0,3] [7] [] t12697 = true := by
  decide +kernel
def t12696 : CertTree := (.branch false t25820 [(1,t25821),(3,t25822),(6,t25823),(7,t25824),(8,t25825)])
theorem t12696_ok : checkTreeNode 12 85 8 [1,0,5,0,2,4,0,0,0,7,3] [] [] t12696 = true := by
  dsimp only [t12696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25820_ok,t25821_ok,t25822_ok,t25823_ok,t25824_ok,t25825_ok]
  decide +kernel
def t12695 : CertTree := (.branch false t25814 [(1,t25815),(3,t25816),(6,t25817),(7,t25818),(9,t25819)])
theorem t12695_ok : checkTreeNode 12 85 8 [1,0,5,0,2,4,0,0,7,0,3] [] [] t12695 = true := by
  dsimp only [t12695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25814_ok,t25815_ok,t25816_ok,t25817_ok,t25818_ok,t25819_ok]
  decide +kernel
def t12694 : CertTree := (.dual 9998 [(357,p 0x2eb9694172ce61472911c831a3082),(357,p 0x2eb96941524e612728f18831a3082),(1429,p 0x1725290a1082)] [])
theorem t12694_ok : checkTreeNode 12 85 8 [1,0,5,0,2,4,0,7,0,0,3] [] [] t12694 = true := by
  decide +kernel
def t12693 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t12693_ok : checkTreeNode 12 85 8 [1,0,5,0,2,4,7,0,0,0,3] [] [] t12693 = true := by
  decide +kernel
def t12692 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t12692_ok : checkTreeNode 12 85 8 [1,0,5,7,2,4,0,0,0,0,3] [] [] t12692 = true := by
  decide +kernel
def t12691 : CertTree := (.dual 9998 [(714,p 0x2ebae992730839478e41862083102),(2857,p 0x2e9a239ce)] [])
theorem t12691_ok : checkTreeNode 12 85 8 [1,7,5,0,2,4,0,0,0,0,3] [] [] t12691 = true := by
  decide +kernel
def t12690 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t12690_ok : checkTreeNode 12 85 8 [1,0,5,0,2,4,0,0,0,0,3] [7] [] t12690 = true := by
  decide +kernel
def t5470 : CertTree := (.branch false t12704 [(1,t12705),(2,t12706),(3,t12707),(6,t12708),(7,t12709),(8,t12710)])
theorem t5470_ok : checkTreeNode 12 85 7 [1,0,0,0,2,4,0,0,0,5,3] [] [] t5470 = true := by
  dsimp only [t5470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12704_ok,t12705_ok,t12706_ok,t12707_ok,t12708_ok,t12709_ok,t12710_ok]
  decide +kernel
def t5469 : CertTree := (.branch false t12697 [(1,t12698),(2,t12699),(3,t12700),(6,t12701),(7,t12702),(9,t12703)])
theorem t5469_ok : checkTreeNode 12 85 7 [1,0,0,0,2,4,0,0,5,0,3] [] [] t5469 = true := by
  dsimp only [t5469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12697_ok,t12698_ok,t12699_ok,t12700_ok,t12701_ok,t12702_ok,t12703_ok]
  decide +kernel
def t5468 : CertTree := (.branch false t12690 [(1,t12691),(3,t12692),(6,t12693),(7,t12694),(8,t12695),(9,t12696)])
theorem t5468_ok : checkTreeNode 12 85 7 [1,0,5,0,2,4,0,0,0,0,3] [] [] t5468 = true := by
  dsimp only [t5468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12690_ok,t12691_ok,t12692_ok,t12693_ok,t12694_ok,t12695_ok,t12696_ok]
  decide +kernel
def t1979 : CertTree := (.advance 4 6 t5470)
theorem t1979_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,0,0,5,3] [] [] t1979 = true := by
  dsimp only [t1979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5470_ok]
  decide +kernel
def t1978 : CertTree := (.advance 4 6 t5469)
theorem t1978_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,0,5,0,3] [] [] t1978 = true := by
  dsimp only [t1978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5469_ok]
  decide +kernel
def t1977 : CertTree := (.dual 9998 [(714,p 0x5d72d282e51cc24e52269a3082),(1429,p 0x5c94a438a1082),(714,p 0x5294)] [])
theorem t1977_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,5,0,0,3] [] [] t1977 = true := by
  decide +kernel
def t1976 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t1976_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,5,0,0,0,3] [] [] t1976 = true := by
  decide +kernel
def t1975 : CertTree := (.dual 10004 [(365,p 0x5d75d72ce614728839079a3082),(208,p 0x5d75d324e610728739069a3082),(104,p 0x2eba6890730739448e1882),(469,p 0x2eba678e730739438e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t1975_ok : checkTreeNode 12 85 6 [1,0,0,5,2,4,0,0,0,0,3] [] [] t1975 = true := by
  decide +kernel
def t1974 : CertTree := (.advance 4 6 t5468)
theorem t1974_ok : checkTreeNode 12 85 6 [1,0,5,0,2,4,0,0,0,0,3] [] [] t1974 = true := by
  dsimp only [t1974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5468_ok]
  decide +kernel
def t1973 : CertTree := (.conflictDup 0 2 4 6)
theorem t1973_ok : checkTreeNode 12 85 6 [1,5,0,0,2,4,0,0,0,0,3] [] [] t1973 = true := by
  decide +kernel
def t1972 : CertTree := (.dual 48 [(2,p 0xbaebae49cc20e51e6962882),(1,p 0xbaeba641cc1ce51a5922082),(2,p 0xbaeba241cc1ce51a4922082),(3,p 0x5d74511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t1972_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,0,0,0,3] [5] [] t1972 = true := by
  decide +kernel
def t570 : CertTree := (.dual 10003 [(1429,p 0x175cb524ba641cc3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t570_ok : checkTreeNode 12 85 5 [1,0,0,3,0,2,0,0,4,0,0] [] [] t570 = true := by
  decide +kernel
def t569 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t569_ok : checkTreeNode 12 85 5 [1,0,0,3,0,2,0,4,0,0,0] [] [] t569 = true := by
  decide +kernel
def t568 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c420c3c72905922082),(477,p 0x175d74c941c420c3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t568_ok : checkTreeNode 12 85 5 [1,0,0,3,0,2,4,0,0,0,0] [] [] t568 = true := by
  decide +kernel
def t567 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e60e72873905922082),(1428,p 0x5ca5281084)] [])
theorem t567_ok : checkTreeNode 12 85 5 [1,0,0,3,4,2,0,0,0,0,0] [] [] t567 = true := by
  decide +kernel
def t566 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t566_ok : checkTreeNode 12 85 5 [1,0,4,3,0,2,0,0,0,0,0] [] [] t566 = true := by
  decide +kernel
def t565 : CertTree := (.dual 10003 [(233,p 0x175d75d72ce62641483c618830c2),(465,p 0x175d75d120e61e394824418820c2),(232,p 0x175d75d120e61e314824418820c2),(465,p 0x175d755120e61e314824418820c2),(465,p 0xbaa4a52),(3954,p 0x5ad6)] [])
theorem t565_ok : checkTreeNode 12 85 5 [1,4,0,3,0,2,0,0,0,0,0] [] [] t565 = true := by
  decide +kernel
def t564 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc4472906962882),(1,p 0x2ebaeba641cc3c62905922082),(2,p 0x2ebaeba241cc3c62904922082),(3,p 0x2ebae8a239cc34529038e1882),(1,p 0x172d4a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t564_ok : checkTreeNode 12 85 5 [1,0,0,3,0,2,0,0,0,0,0] [4] [] t564 = true := by
  decide +kernel
def t549 : CertTree := (.branch false t1972 [(1,t1973),(2,t1974),(3,t1975),(6,t1976),(7,t1977),(8,t1978),(9,t1979)])
theorem t549_ok : checkTreeNode 12 85 5 [1,0,0,0,2,4,0,0,0,0,3] [] [] t549 = true := by
  dsimp only [t549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1972_ok,t1973_ok,t1974_ok,t1975_ok,t1976_ok,t1977_ok,t1978_ok,t1979_ok]
  decide +kernel
end Pure12L85
