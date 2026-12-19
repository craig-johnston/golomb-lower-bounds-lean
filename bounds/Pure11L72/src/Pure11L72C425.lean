import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229910 : CertTree := (.conflictDup 3 6 6 8)
theorem t229910_ok : checkTreeNode 11 72 18 [1,11,8,14,2,5,17,4,6,3] [15] [] t229910 = true := by
  decide +kernel
def t229909 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229909_ok : checkTreeNode 11 72 18 [1,11,8,14,2,5,0,4,6,3] [17,15] [] t229909 = true := by
  decide +kernel
def t228665 : CertTree := (.branch false t229909 [(6,t229910)])
theorem t228665_ok : checkTreeNode 11 72 17 [1,11,8,14,2,5,0,4,6,3] [15] [] t228665 = true := by
  dsimp only [t228665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229909_ok,t229910_ok]
  decide +kernel
def t228664 : CertTree := (.conflictDup 1 6 6 10)
theorem t228664_ok : checkTreeNode 11 72 17 [1,9,12,5,2,6,16,4,11,3] [] [] t228664 = true := by
  decide +kernel
def t228663 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228663_ok : checkTreeNode 11 72 17 [1,9,12,5,2,6,0,4,11,3] [16] [] t228663 = true := by
  decide +kernel
def t226159 : CertTree := (.conflictDup 1 3 6 8)
theorem t226159_ok : checkTreeNode 11 72 16 [1,11,8,14,2,5,15,4,6,3] [] [] t226159 = true := by
  decide +kernel
def t226158 : CertTree := (.advance 3 5 t228665)
theorem t226158_ok : checkTreeNode 11 72 16 [1,11,8,14,2,5,0,4,6,3] [15] [] t226158 = true := by
  dsimp only [t226158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228665_ok]
  decide +kernel
def t226157 : CertTree := (.branch false t228663 [(6,t228664)])
theorem t226157_ok : checkTreeNode 11 72 16 [1,9,12,5,2,6,0,4,11,3] [] [] t226157 = true := by
  dsimp only [t226157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228663_ok,t228664_ok]
  decide +kernel
def t221067 : CertTree := (.conflictDup 1 3 5 7)
theorem t221067_ok : checkTreeNode 11 72 15 [1,11,8,0,2,5,14,4,6,3] [] [] t221067 = true := by
  decide +kernel
def t221066 : CertTree := (.branch false t226158 [(6,t226159)])
theorem t221066_ok : checkTreeNode 11 72 15 [1,11,8,14,2,5,0,4,6,3] [] [] t221066 = true := by
  dsimp only [t221066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226158_ok,t226159_ok]
  decide +kernel
def t221065 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t221065_ok : checkTreeNode 11 72 15 [1,11,8,0,2,5,0,4,6,3] [14] [] t221065 = true := by
  decide +kernel
def t221064 : CertTree := (.advance 7 9 t226157)
theorem t221064_ok : checkTreeNode 11 72 15 [1,9,12,5,2,6,0,4,11,3] [] [] t221064 = true := by
  dsimp only [t221064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226157_ok]
  decide +kernel
def t221063 : CertTree := (.conflictDup 4 7 8 10)
theorem t221063_ok : checkTreeNode 11 72 15 [1,7,5,0,2,9,6,4,14,3] [] [] t221063 = true := by
  decide +kernel
def t221062 : CertTree := (.conflictDup 2 4 5 8)
theorem t221062_ok : checkTreeNode 11 72 15 [1,7,5,14,2,9,6,4,0,3] [] [] t221062 = true := by
  decide +kernel
def t221061 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221061_ok : checkTreeNode 11 72 15 [1,7,5,0,2,9,6,4,0,3] [14] [] t221061 = true := by
  decide +kernel
def t221060 : CertTree := (.conflictDup 5 7 8 10)
theorem t221060_ok : checkTreeNode 11 72 15 [1,6,5,0,2,8,9,4,14,3] [] [] t221060 = true := by
  decide +kernel
def t221059 : CertTree := (.conflictDup 2 5 5 8)
theorem t221059_ok : checkTreeNode 11 72 15 [1,6,5,14,2,8,9,4,0,3] [] [] t221059 = true := by
  decide +kernel
def t221058 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221058_ok : checkTreeNode 11 72 15 [1,6,5,0,2,8,9,4,0,3] [14] [] t221058 = true := by
  decide +kernel
def t221057 : CertTree := (.conflictDup 4 6 7 10)
theorem t221057_ok : checkTreeNode 11 72 15 [1,5,0,8,2,14,7,4,9,3] [] [] t221057 = true := by
  decide +kernel
def t221056 : CertTree := (.conflictDup 0 3 6 9)
theorem t221056_ok : checkTreeNode 11 72 15 [1,5,14,8,2,0,7,4,9,3] [] [] t221056 = true := by
  decide +kernel
def t221055 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t221055_ok : checkTreeNode 11 72 15 [1,5,0,8,2,0,7,4,9,3] [14] [] t221055 = true := by
  decide +kernel
def t209335 : CertTree := (.branch false t221065 [(3,t221066),(6,t221067)])
theorem t209335_ok : checkTreeNode 11 72 14 [1,11,8,0,2,5,0,4,6,3] [] [] t209335 = true := by
  dsimp only [t209335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221065_ok,t221066_ok,t221067_ok]
  decide +kernel
def t209334 : CertTree := (.conflictDup 4 6 7 10)
theorem t209334_ok : checkTreeNode 11 72 14 [1,0,9,5,2,13,6,4,8,3] [] [] t209334 = true := by
  decide +kernel
def t209333 : CertTree := (.conflictDup 0 2 2 4)
theorem t209333_ok : checkTreeNode 11 72 14 [1,13,9,5,2,0,6,4,8,3] [] [] t209333 = true := by
  decide +kernel
def t209332 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t209332_ok : checkTreeNode 11 72 14 [1,0,9,5,2,0,6,4,8,3] [13] [] t209332 = true := by
  decide +kernel
def t209331 : CertTree := (.advance 8 10 t221064)
theorem t209331_ok : checkTreeNode 11 72 14 [1,9,12,5,2,6,0,4,11,3] [] [] t209331 = true := by
  dsimp only [t209331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221064_ok]
  decide +kernel
def t209330 : CertTree := (.branch false t221061 [(3,t221062),(8,t221063)])
theorem t209330_ok : checkTreeNode 11 72 14 [1,7,5,0,2,9,6,4,0,3] [] [] t209330 = true := by
  dsimp only [t209330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221061_ok,t221062_ok,t221063_ok]
  decide +kernel
def t209329 : CertTree := (.branch false t221058 [(3,t221059),(8,t221060)])
theorem t209329_ok : checkTreeNode 11 72 14 [1,6,5,0,2,8,9,4,0,3] [] [] t209329 = true := by
  dsimp only [t209329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221058_ok,t221059_ok,t221060_ok]
  decide +kernel
def t209328 : CertTree := (.branch false t221055 [(2,t221056),(5,t221057)])
theorem t209328_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,7,4,9,3] [] [] t209328 = true := by
  dsimp only [t209328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221055_ok,t221056_ok,t221057_ok]
  decide +kernel
def t209327 : CertTree := (.conflictDup 1 3 7 10)
theorem t209327_ok : checkTreeNode 11 72 14 [1,5,13,8,2,7,12,4,11,3] [] [] t209327 = true := by
  decide +kernel
def t209326 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209326_ok : checkTreeNode 11 72 14 [1,5,0,8,2,7,12,4,11,3] [13] [] t209326 = true := by
  decide +kernel
def t209325 : CertTree := (.conflictDup 4 6 7 10)
theorem t209325_ok : checkTreeNode 11 72 14 [1,5,0,7,2,13,10,4,8,3] [] [] t209325 = true := by
  decide +kernel
def t209324 : CertTree := (.conflictDup 1 4 6 10)
theorem t209324_ok : checkTreeNode 11 72 14 [1,5,13,7,2,0,10,4,8,3] [] [] t209324 = true := by
  decide +kernel
def t209323 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t209323_ok : checkTreeNode 11 72 14 [1,5,0,7,2,0,10,4,8,3] [13] [] t209323 = true := by
  decide +kernel
def t209322 : CertTree := (.conflictDup 1 3 7 10)
theorem t209322_ok : checkTreeNode 11 72 14 [1,5,13,7,2,8,12,4,11,3] [] [] t209322 = true := by
  decide +kernel
def t209321 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209321_ok : checkTreeNode 11 72 14 [1,5,0,7,2,8,12,4,11,3] [13] [] t209321 = true := by
  decide +kernel
def t186889 : CertTree := (.advance 7 10 t209335)
theorem t186889_ok : checkTreeNode 11 72 13 [1,11,8,0,2,5,0,4,6,3] [] [] t186889 = true := by
  dsimp only [t186889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209335_ok]
  decide +kernel
def t186888 : CertTree := (.dual 9998 [(769,p 0x2c518828c2),(3077,p 0x18c6)] [])
theorem t186888_ok : checkTreeNode 11 72 13 [1,9,0,6,2,5,12,4,11,3] [] [] t186888 = true := by
  decide +kernel
def t186887 : CertTree := (.conflictDup 2 4 7 10)
theorem t186887_ok : checkTreeNode 11 72 13 [1,9,12,6,2,5,0,4,11,3] [] [] t186887 = true := by
  decide +kernel
def t186886 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186886_ok : checkTreeNode 11 72 13 [1,9,0,6,2,5,0,4,11,3] [12] [] t186886 = true := by
  decide +kernel
def t186885 : CertTree := (.branch false t209332 [(1,t209333),(5,t209334)])
theorem t186885_ok : checkTreeNode 11 72 13 [1,0,9,5,2,0,6,4,8,3] [] [] t186885 = true := by
  dsimp only [t186885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209332_ok,t209333_ok,t209334_ok]
  decide +kernel
def t186884 : CertTree := (.conflictDup 4 6 8 10)
theorem t186884_ok : checkTreeNode 11 72 13 [1,8,0,5,2,12,6,4,11,3] [] [] t186884 = true := by
  decide +kernel
def t186883 : CertTree := (.conflictDup 0 3 6 9)
theorem t186883_ok : checkTreeNode 11 72 13 [1,8,12,5,2,0,6,4,11,3] [] [] t186883 = true := by
  decide +kernel
def t186882 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t186882_ok : checkTreeNode 11 72 13 [1,8,0,5,2,0,6,4,11,3] [12] [] t186882 = true := by
  decide +kernel
def t186881 : CertTree := (.conflictDup 5 7 7 10)
theorem t186881_ok : checkTreeNode 11 72 13 [1,9,0,5,2,6,12,4,11,3] [] [] t186881 = true := by
  decide +kernel
def t186880 : CertTree := (.advance 3 6 t209331)
theorem t186880_ok : checkTreeNode 11 72 13 [1,9,12,5,2,6,0,4,11,3] [] [] t186880 = true := by
  dsimp only [t186880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209331_ok]
  decide +kernel
def t186879 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186879_ok : checkTreeNode 11 72 13 [1,9,0,5,2,6,0,4,11,3] [12] [] t186879 = true := by
  decide +kernel
def t186878 : CertTree := (.advance 0 3 t209330)
theorem t186878_ok : checkTreeNode 11 72 13 [1,7,5,0,2,9,6,4,0,3] [] [] t186878 = true := by
  dsimp only [t186878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209330_ok]
  decide +kernel
def t186877 : CertTree := (.advance 6 8 t209329)
theorem t186877_ok : checkTreeNode 11 72 13 [1,6,5,0,2,8,9,4,0,3] [] [] t186877 = true := by
  dsimp only [t186877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209329_ok]
  decide +kernel
def t186876 : CertTree := (.advance 7 9 t209328)
theorem t186876_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,7,4,9,3] [] [] t186876 = true := by
  dsimp only [t186876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209328_ok]
  decide +kernel
def t186875 : CertTree := (.branch false t209326 [(2,t209327)])
theorem t186875_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,12,4,11,3] [] [] t186875 = true := by
  dsimp only [t186875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209326_ok,t209327_ok]
  decide +kernel
def t186874 : CertTree := (.conflictDup 0 3 7 10)
theorem t186874_ok : checkTreeNode 11 72 13 [1,5,12,8,2,7,0,4,11,3] [] [] t186874 = true := by
  decide +kernel
def t186873 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186873_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,0,4,11,3] [12] [] t186873 = true := by
  decide +kernel
def t186872 : CertTree := (.conflictDup 6 8 8 10)
theorem t186872_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,11,4,12,3] [] [] t186872 = true := by
  decide +kernel
def t186871 : CertTree := (.conflictDup 2 5 5 8)
theorem t186871_ok : checkTreeNode 11 72 13 [1,5,12,8,2,7,11,4,0,3] [] [] t186871 = true := by
  decide +kernel
def t186870 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186870_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,11,4,0,3] [12] [] t186870 = true := by
  decide +kernel
def t186869 : CertTree := (.branch false t209323 [(2,t209324),(5,t209325)])
theorem t186869_ok : checkTreeNode 11 72 13 [1,5,0,7,2,0,10,4,8,3] [] [] t186869 = true := by
  dsimp only [t186869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209323_ok,t209324_ok,t209325_ok]
  decide +kernel
def t186868 : CertTree := (.branch false t209321 [(2,t209322)])
theorem t186868_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,12,4,11,3] [] [] t186868 = true := by
  dsimp only [t186868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209321_ok,t209322_ok]
  decide +kernel
def t186867 : CertTree := (.conflictDup 0 3 7 10)
theorem t186867_ok : checkTreeNode 11 72 13 [1,5,12,7,2,8,0,4,11,3] [] [] t186867 = true := by
  decide +kernel
def t186866 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186866_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,0,4,11,3] [12] [] t186866 = true := by
  decide +kernel
def t186865 : CertTree := (.conflictDup 6 8 8 10)
theorem t186865_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,11,4,12,3] [] [] t186865 = true := by
  decide +kernel
def t186864 : CertTree := (.conflictDup 2 4 5 7)
theorem t186864_ok : checkTreeNode 11 72 13 [1,5,12,7,2,8,11,4,0,3] [] [] t186864 = true := by
  decide +kernel
def t186863 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186863_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,11,4,0,3] [12] [] t186863 = true := by
  decide +kernel
def t155714 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t155714_ok : checkTreeNode 11 72 12 [1,0,8,0,2,5,11,4,6,3] [] [] t155714 = true := by
  decide +kernel
def t155713 : CertTree := (.conflictDup 3 5 7 10)
theorem t155713_ok : checkTreeNode 11 72 12 [1,0,8,11,2,5,0,4,6,3] [] [] t155713 = true := by
  decide +kernel
def t155712 : CertTree := (.advance 0 2 t186889)
theorem t155712_ok : checkTreeNode 11 72 12 [1,11,8,0,2,5,0,4,6,3] [] [] t155712 = true := by
  dsimp only [t155712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186889_ok]
  decide +kernel
def t155711 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t155711_ok : checkTreeNode 11 72 12 [1,0,8,0,2,5,0,4,6,3] [11] [] t155711 = true := by
  decide +kernel
def t155710 : CertTree := (.branch false t186886 [(2,t186887),(6,t186888)])
theorem t155710_ok : checkTreeNode 11 72 12 [1,9,0,6,2,5,0,4,11,3] [] [] t155710 = true := by
  dsimp only [t155710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186886_ok,t186887_ok,t186888_ok]
  decide +kernel
def t155709 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t155709_ok : checkTreeNode 11 72 12 [1,9,0,6,2,5,11,4,0,3] [] [] t155709 = true := by
  decide +kernel
def t155708 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c8)] [])
theorem t155708_ok : checkTreeNode 11 72 12 [1,9,11,6,2,5,0,4,0,3] [] [] t155708 = true := by
  decide +kernel
def t155707 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t155707_ok : checkTreeNode 11 72 12 [1,9,0,6,2,5,0,4,0,3] [11] [] t155707 = true := by
  decide +kernel
def t155706 : CertTree := (.conflictDup 4 6 7 10)
theorem t155706_ok : checkTreeNode 11 72 12 [1,0,0,5,2,11,8,4,6,3] [] [] t155706 = true := by
  decide +kernel
def t155705 : CertTree := (.conflictDup 2 5 6 9)
theorem t155705_ok : checkTreeNode 11 72 12 [1,0,11,5,2,0,8,4,6,3] [] [] t155705 = true := by
  decide +kernel
def t155704 : CertTree := (.conflictDup 0 2 6 8)
theorem t155704_ok : checkTreeNode 11 72 12 [1,11,0,5,2,0,8,4,6,3] [] [] t155704 = true := by
  decide +kernel
def t155703 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t155703_ok : checkTreeNode 11 72 12 [1,0,0,5,2,0,8,4,6,3] [11] [] t155703 = true := by
  decide +kernel
def t155702 : CertTree := (.advance 7 9 t186885)
theorem t155702_ok : checkTreeNode 11 72 12 [1,0,9,5,2,0,6,4,8,3] [] [] t155702 = true := by
  dsimp only [t155702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186885_ok]
  decide +kernel
def t155701 : CertTree := (.branch false t186882 [(2,t186883),(5,t186884)])
theorem t155701_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,6,4,11,3] [] [] t155701 = true := by
  dsimp only [t155701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186882_ok,t186883_ok,t186884_ok]
  decide +kernel
def t155700 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t155700_ok : checkTreeNode 11 72 12 [1,8,0,5,2,11,6,4,0,3] [] [] t155700 = true := by
  decide +kernel
def t155699 : CertTree := (.dual 8 [(1,p 0x54a4a0524e4483143988)] [])
theorem t155699_ok : checkTreeNode 11 72 12 [1,8,11,5,2,0,6,4,0,3] [] [] t155699 = true := by
  decide +kernel
def t155698 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t155698_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,6,4,0,3] [11] [] t155698 = true := by
  decide +kernel
def t155697 : CertTree := (.branch false t186879 [(2,t186880),(6,t186881)])
theorem t155697_ok : checkTreeNode 11 72 12 [1,9,0,5,2,6,0,4,11,3] [] [] t155697 = true := by
  dsimp only [t155697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186879_ok,t186880_ok,t186881_ok]
  decide +kernel
def t155696 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t155696_ok : checkTreeNode 11 72 12 [1,9,0,5,2,6,11,4,0,3] [] [] t155696 = true := by
  decide +kernel
def t155695 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t155695_ok : checkTreeNode 11 72 12 [1,9,11,5,2,6,0,4,0,3] [] [] t155695 = true := by
  decide +kernel
def t155694 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t155694_ok : checkTreeNode 11 72 12 [1,9,0,5,2,6,0,4,0,3] [11] [] t155694 = true := by
  decide +kernel
def t155693 : CertTree := (.advance 1 3 t186878)
theorem t155693_ok : checkTreeNode 11 72 12 [1,7,5,0,2,9,6,4,0,3] [] [] t155693 = true := by
  dsimp only [t155693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186878_ok]
  decide +kernel
def t155692 : CertTree := (.advance 0 3 t186877)
theorem t155692_ok : checkTreeNode 11 72 12 [1,6,5,0,2,8,9,4,0,3] [] [] t155692 = true := by
  dsimp only [t155692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186877_ok]
  decide +kernel
def t155691 : CertTree := (.advance 8 10 t186876)
theorem t155691_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,7,4,9,3] [] [] t155691 = true := by
  dsimp only [t155691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186876_ok]
  decide +kernel
def t155690 : CertTree := (.branch false t186873 [(2,t186874),(6,t186875)])
theorem t155690_ok : checkTreeNode 11 72 12 [1,5,0,8,2,7,0,4,11,3] [] [] t155690 = true := by
  dsimp only [t155690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186873_ok,t186874_ok,t186875_ok]
  decide +kernel
def t155689 : CertTree := (.branch false t186870 [(2,t186871),(8,t186872)])
theorem t155689_ok : checkTreeNode 11 72 12 [1,5,0,8,2,7,11,4,0,3] [] [] t155689 = true := by
  dsimp only [t155689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186870_ok,t186871_ok,t186872_ok]
  decide +kernel
def t155688 : CertTree := (.conflictDup 0 3 3 6)
theorem t155688_ok : checkTreeNode 11 72 12 [1,5,11,8,2,7,0,4,0,3] [] [] t155688 = true := by
  decide +kernel
def t155687 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t155687_ok : checkTreeNode 11 72 12 [1,5,0,8,2,7,0,4,0,3] [11] [] t155687 = true := by
  decide +kernel
def t155686 : CertTree := (.advance 7 9 t186869)
theorem t155686_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,10,4,8,3] [] [] t155686 = true := by
  dsimp only [t155686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186869_ok]
  decide +kernel
def t155685 : CertTree := (.conflictDup 4 6 8 10)
theorem t155685_ok : checkTreeNode 11 72 12 [1,5,0,7,2,11,8,4,10,3] [] [] t155685 = true := by
  decide +kernel
def t155684 : CertTree := (.conflictDup 0 3 7 10)
theorem t155684_ok : checkTreeNode 11 72 12 [1,5,11,7,2,0,8,4,10,3] [] [] t155684 = true := by
  decide +kernel
def t155683 : CertTree := (.dual 9998 [(833,p 0x3c731439882c518828c2),(2500,p 0x34631418c6)] [])
theorem t155683_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,8,4,10,3] [11] [] t155683 = true := by
  decide +kernel
def t155682 : CertTree := (.conflictDup 1 3 7 9)
theorem t155682_ok : checkTreeNode 11 72 12 [1,5,10,7,2,0,8,4,11,3] [] [] t155682 = true := by
  decide +kernel
def t155681 : CertTree := (.conflictDup 0 4 5 8)
theorem t155681_ok : checkTreeNode 11 72 12 [1,5,10,7,2,11,8,4,0,3] [] [] t155681 = true := by
  decide +kernel
def t155680 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t155680_ok : checkTreeNode 11 72 12 [1,5,10,7,2,0,8,4,0,3] [11] [] t155680 = true := by
  decide +kernel
def t155679 : CertTree := (.branch false t186866 [(2,t186867),(6,t186868)])
theorem t155679_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,0,4,11,3] [] [] t155679 = true := by
  dsimp only [t155679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186866_ok,t186867_ok,t186868_ok]
  decide +kernel
def t155678 : CertTree := (.branch false t186863 [(2,t186864),(8,t186865)])
theorem t155678_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,11,4,0,3] [] [] t155678 = true := by
  dsimp only [t155678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186863_ok,t186864_ok,t186865_ok]
  decide +kernel
def t155677 : CertTree := (.conflictDup 0 3 3 6)
theorem t155677_ok : checkTreeNode 11 72 12 [1,5,11,7,2,8,0,4,0,3] [] [] t155677 = true := by
  decide +kernel
def t155676 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t155676_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,0,4,0,3] [11] [] t155676 = true := by
  decide +kernel
def t118281 : CertTree := (.branch false t155711 [(1,t155712),(3,t155713),(6,t155714)])
theorem t118281_ok : checkTreeNode 11 72 11 [1,0,8,0,2,5,0,4,6,3] [] [] t118281 = true := by
  dsimp only [t118281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155711_ok,t155712_ok,t155713_ok,t155714_ok]
  decide +kernel
def t118280 : CertTree := (.branch false t155707 [(2,t155708),(6,t155709),(8,t155710)])
theorem t118280_ok : checkTreeNode 11 72 11 [1,9,0,6,2,5,0,4,0,3] [] [] t118280 = true := by
  dsimp only [t118280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155707_ok,t155708_ok,t155709_ok,t155710_ok]
  decide +kernel
def t118279 : CertTree := (.conflictDup 1 3 7 9)
theorem t118279_ok : checkTreeNode 11 72 11 [1,8,6,0,2,5,0,4,10,3] [] [] t118279 = true := by
  decide +kernel
def t118278 : CertTree := (.conflictDup 1 3 6 8)
theorem t118278_ok : checkTreeNode 11 72 11 [1,8,6,0,2,5,10,4,0,3] [] [] t118278 = true := by
  decide +kernel
def t118277 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118277_ok : checkTreeNode 11 72 11 [1,8,6,10,2,5,0,4,0,3] [] [] t118277 = true := by
  decide +kernel
def t118276 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t118276_ok : checkTreeNode 11 72 11 [1,8,6,0,2,5,0,4,0,3] [10] [] t118276 = true := by
  decide +kernel
def t118275 : CertTree := (.branch false t155703 [(1,t155704),(2,t155705),(5,t155706)])
theorem t118275_ok : checkTreeNode 11 72 11 [1,0,0,5,2,0,8,4,6,3] [] [] t118275 = true := by
  dsimp only [t118275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155703_ok,t155704_ok,t155705_ok,t155706_ok]
  decide +kernel
def t118274 : CertTree := (.advance 8 10 t155702)
theorem t118274_ok : checkTreeNode 11 72 11 [1,0,9,5,2,0,6,4,8,3] [] [] t118274 = true := by
  dsimp only [t118274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155702_ok]
  decide +kernel
def t118273 : CertTree := (.branch false t155698 [(2,t155699),(5,t155700),(8,t155701)])
theorem t118273_ok : checkTreeNode 11 72 11 [1,8,0,5,2,0,6,4,0,3] [] [] t118273 = true := by
  dsimp only [t118273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155698_ok,t155699_ok,t155700_ok,t155701_ok]
  decide +kernel
def t118272 : CertTree := (.branch false t155694 [(2,t155695),(6,t155696),(8,t155697)])
theorem t118272_ok : checkTreeNode 11 72 11 [1,9,0,5,2,6,0,4,0,3] [] [] t118272 = true := by
  dsimp only [t118272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155694_ok,t155695_ok,t155696_ok,t155697_ok]
  decide +kernel
def t118271 : CertTree := (.advance 4 6 t155693)
theorem t118271_ok : checkTreeNode 11 72 11 [1,7,5,0,2,9,6,4,0,3] [] [] t118271 = true := by
  dsimp only [t118271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155693_ok]
  decide +kernel
def t118270 : CertTree := (.advance 1 3 t155692)
theorem t118270_ok : checkTreeNode 11 72 11 [1,6,5,0,2,8,9,4,0,3] [] [] t118270 = true := by
  dsimp only [t118270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155692_ok]
  decide +kernel
def t118269 : CertTree := (.advance 6 8 t155691)
theorem t118269_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,7,4,9,3] [] [] t118269 = true := by
  dsimp only [t118269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155691_ok]
  decide +kernel
def t118268 : CertTree := (.dual 10001 [(1429,p 0xd1c318818c2),(1428,p 0xb1c318818c2),(1429,p 0x1618c6)] [])
theorem t118268_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,10,4,8,3] [] [] t118268 = true := by
  decide +kernel
def t118267 : CertTree := (.conflictDup 3 5 7 9)
theorem t118267_ok : checkTreeNode 11 72 11 [1,5,0,10,2,7,0,4,8,3] [] [] t118267 = true := by
  decide +kernel
def t118266 : CertTree := (.conflictDup 1 3 7 10)
theorem t118266_ok : checkTreeNode 11 72 11 [1,5,10,0,2,7,0,4,8,3] [] [] t118266 = true := by
  decide +kernel
def t118265 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t118265_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,0,4,8,3] [10] [] t118265 = true := by
  decide +kernel
def t118264 : CertTree := (.conflictDup 4 7 7 10)
theorem t118264_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,8,4,10,3] [] [] t118264 = true := by
  decide +kernel
def t118263 : CertTree := (.conflictDup 3 5 6 8)
theorem t118263_ok : checkTreeNode 11 72 11 [1,5,0,10,2,7,8,4,0,3] [] [] t118263 = true := by
  decide +kernel
def t118262 : CertTree := (.conflictDup 1 3 5 7)
theorem t118262_ok : checkTreeNode 11 72 11 [1,5,10,0,2,7,8,4,0,3] [] [] t118262 = true := by
  decide +kernel
def t118261 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t118261_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,8,4,0,3] [10] [] t118261 = true := by
  decide +kernel
def t118260 : CertTree := (.branch false t155687 [(2,t155688),(6,t155689),(8,t155690)])
theorem t118260_ok : checkTreeNode 11 72 11 [1,5,0,8,2,7,0,4,0,3] [] [] t118260 = true := by
  dsimp only [t118260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155687_ok,t155688_ok,t155689_ok,t155690_ok]
  decide +kernel
def t118259 : CertTree := (.conflictDup 1 3 8 10)
theorem t118259_ok : checkTreeNode 11 72 11 [1,5,8,0,2,7,0,4,10,3] [] [] t118259 = true := by
  decide +kernel
def t118258 : CertTree := (.conflictDup 0 3 6 8)
theorem t118258_ok : checkTreeNode 11 72 11 [1,5,8,0,2,7,10,4,0,3] [] [] t118258 = true := by
  decide +kernel
def t118257 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118257_ok : checkTreeNode 11 72 11 [1,5,8,10,2,7,0,4,0,3] [] [] t118257 = true := by
  decide +kernel
def t118256 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t118256_ok : checkTreeNode 11 72 11 [1,5,8,0,2,7,0,4,0,3] [10] [] t118256 = true := by
  decide +kernel
def t118255 : CertTree := (.advance 8 10 t155686)
theorem t118255_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,10,4,8,3] [] [] t118255 = true := by
  dsimp only [t118255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155686_ok]
  decide +kernel
def t118254 : CertTree := (.conflictDup 4 6 7 9)
theorem t118254_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,0,4,8,3] [] [] t118254 = true := by
  decide +kernel
def t118253 : CertTree := (.conflictDup 1 3 7 10)
theorem t118253_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,0,4,8,3] [] [] t118253 = true := by
  decide +kernel
def t118252 : CertTree := (.dual 2 [(1,p 0xf34631418c6),(1,p 0x739c18c6)] [])
theorem t118252_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,0,4,8,3] [10] [] t118252 = true := by
  decide +kernel
def t118251 : CertTree := (.branch false t155683 [(2,t155684),(5,t155685)])
theorem t118251_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,8,4,10,3] [] [] t118251 = true := by
  dsimp only [t118251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155683_ok,t155684_ok,t155685_ok]
  decide +kernel
def t118250 : CertTree := (.conflictDup 4 6 6 8)
theorem t118250_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,8,4,0,3] [] [] t118250 = true := by
  decide +kernel
def t118249 : CertTree := (.branch false t155680 [(5,t155681),(8,t155682)])
theorem t118249_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,8,4,0,3] [] [] t118249 = true := by
  dsimp only [t118249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155680_ok,t155681_ok,t155682_ok]
  decide +kernel
def t118248 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t118248_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,8,4,0,3] [10] [] t118248 = true := by
  decide +kernel
def t118247 : CertTree := (.branch false t155676 [(2,t155677),(6,t155678),(8,t155679)])
theorem t118247_ok : checkTreeNode 11 72 11 [1,5,0,7,2,8,0,4,0,3] [] [] t118247 = true := by
  dsimp only [t118247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155676_ok,t155677_ok,t155678_ok,t155679_ok]
  decide +kernel
def t79764 : CertTree := (.advance 7 9 t118281)
theorem t79764_ok : checkTreeNode 11 72 10 [1,0,8,0,2,5,0,4,6,3] [] [] t79764 = true := by
  dsimp only [t79764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118281_ok]
  decide +kernel
def t79763 : CertTree := (.conflictDup 3 6 7 9)
theorem t79763_ok : checkTreeNode 11 72 10 [1,0,0,6,2,5,0,4,9,3] [] [] t79763 = true := by
  decide +kernel
def t79762 : CertTree := (.conflictDup 3 6 6 8)
theorem t79762_ok : checkTreeNode 11 72 10 [1,0,0,6,2,5,9,4,0,3] [] [] t79762 = true := by
  decide +kernel
def t79761 : CertTree := (.dual 10000 [(98,p 0x54a4a0a94730939441c81ce31a3082),(686,p 0x2a525054939841ca20e41a3082),(1079,p 0x2a52501ce70a1082)] [])
theorem t79761_ok : checkTreeNode 11 72 10 [1,0,9,6,2,5,0,4,0,3] [] [] t79761 = true := by
  decide +kernel
def t79760 : CertTree := (.advance 0 2 t118280)
theorem t79760_ok : checkTreeNode 11 72 10 [1,9,0,6,2,5,0,4,0,3] [] [] t79760 = true := by
  dsimp only [t79760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118280_ok]
  decide +kernel
def t79759 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t79759_ok : checkTreeNode 11 72 10 [1,0,0,6,2,5,0,4,0,3] [9] [] t79759 = true := by
  decide +kernel
def t79758 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t79758_ok : checkTreeNode 11 72 10 [1,0,6,0,2,5,9,4,8,3] [] [] t79758 = true := by
  decide +kernel
def t79757 : CertTree := (.conflictDup 3 5 8 10)
theorem t79757_ok : checkTreeNode 11 72 10 [1,0,6,9,2,5,0,4,8,3] [] [] t79757 = true := by
  decide +kernel
def t79756 : CertTree := (.conflictDup 1 3 7 10)
theorem t79756_ok : checkTreeNode 11 72 10 [1,9,6,0,2,5,0,4,8,3] [] [] t79756 = true := by
  decide +kernel
def t79755 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79755_ok : checkTreeNode 11 72 10 [1,0,6,0,2,5,0,4,8,3] [9] [] t79755 = true := by
  decide +kernel
def t79754 : CertTree := (.branch false t118276 [(3,t118277),(6,t118278),(8,t118279)])
theorem t79754_ok : checkTreeNode 11 72 10 [1,8,6,0,2,5,0,4,0,3] [] [] t79754 = true := by
  dsimp only [t79754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118276_ok,t118277_ok,t118278_ok,t118279_ok]
  decide +kernel
def t79753 : CertTree := (.advance 7 9 t118275)
theorem t79753_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,8,4,6,3] [] [] t79753 = true := by
  dsimp only [t79753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118275_ok]
  decide +kernel
def t79752 : CertTree := (.conflictDup 4 6 8 10)
theorem t79752_ok : checkTreeNode 11 72 10 [1,0,0,5,2,9,6,4,8,3] [] [] t79752 = true := by
  decide +kernel
def t79751 : CertTree := (.advance 6 8 t118274)
theorem t79751_ok : checkTreeNode 11 72 10 [1,0,9,5,2,0,6,4,8,3] [] [] t79751 = true := by
  dsimp only [t79751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118274_ok]
  decide +kernel
def t79750 : CertTree := (.conflictDup 0 2 6 8)
theorem t79750_ok : checkTreeNode 11 72 10 [1,9,0,5,2,0,6,4,8,3] [] [] t79750 = true := by
  decide +kernel
def t79749 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79749_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,6,4,8,3] [9] [] t79749 = true := by
  decide +kernel
def t79748 : CertTree := (.conflictDup 2 4 7 9)
theorem t79748_ok : checkTreeNode 11 72 10 [1,0,8,5,2,0,6,4,9,3] [] [] t79748 = true := by
  decide +kernel
def t79747 : CertTree := (.conflictDup 2 5 5 7)
theorem t79747_ok : checkTreeNode 11 72 10 [1,0,8,5,2,9,6,4,0,3] [] [] t79747 = true := by
  decide +kernel
def t79746 : CertTree := (.conflictDup 0 2 6 8)
theorem t79746_ok : checkTreeNode 11 72 10 [1,9,8,5,2,0,6,4,0,3] [] [] t79746 = true := by
  decide +kernel
def t79745 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t79745_ok : checkTreeNode 11 72 10 [1,0,8,5,2,0,6,4,0,3] [9] [] t79745 = true := by
  decide +kernel
def t79744 : CertTree := (.advance 6 8 t118273)
theorem t79744_ok : checkTreeNode 11 72 10 [1,8,0,5,2,0,6,4,0,3] [] [] t79744 = true := by
  dsimp only [t79744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118273_ok]
  decide +kernel
def t79743 : CertTree := (.conflictDup 3 6 7 9)
theorem t79743_ok : checkTreeNode 11 72 10 [1,0,0,5,2,6,0,4,9,3] [] [] t79743 = true := by
  decide +kernel
def t79742 : CertTree := (.conflictDup 3 6 6 8)
theorem t79742_ok : checkTreeNode 11 72 10 [1,0,0,5,2,6,9,4,0,3] [] [] t79742 = true := by
  decide +kernel
def t79741 : CertTree := (.dual 10000 [(98,p 0x54a4a0a94730939441c81ce31a3082),(686,p 0x2a525054939841ca20e41a3082),(1079,p 0x2a52501ce70a1082)] [])
theorem t79741_ok : checkTreeNode 11 72 10 [1,0,9,5,2,6,0,4,0,3] [] [] t79741 = true := by
  decide +kernel
def t79740 : CertTree := (.advance 0 2 t118272)
theorem t79740_ok : checkTreeNode 11 72 10 [1,9,0,5,2,6,0,4,0,3] [] [] t79740 = true := by
  dsimp only [t79740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118272_ok]
  decide +kernel
def t79739 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t79739_ok : checkTreeNode 11 72 10 [1,0,0,5,2,6,0,4,0,3] [9] [] t79739 = true := by
  decide +kernel
def t79738 : CertTree := (.conflictDup 1 3 8 10)
theorem t79738_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,6,4,9,3] [] [] t79738 = true := by
  decide +kernel
def t79737 : CertTree := (.advance 6 8 t118271)
theorem t79737_ok : checkTreeNode 11 72 10 [1,7,5,0,2,9,6,4,0,3] [] [] t79737 = true := by
  dsimp only [t79737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118271_ok]
  decide +kernel
def t79736 : CertTree := (.dual 9999 [(278,p 0xa94940a49c88e62863103186),(833,p 0x54a4a0524e4473143188),(278,p 0x2a52503c73143188),(555,p 0x1529281e318a)] [])
theorem t79736_ok : checkTreeNode 11 72 10 [1,7,5,9,2,0,6,4,0,3] [] [] t79736 = true := by
  decide +kernel
def t79735 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79735_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,6,4,0,3] [9] [] t79735 = true := by
  decide +kernel
def t79734 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t79734_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,9,4,7,3] [] [] t79734 = true := by
  decide +kernel
def t79733 : CertTree := (.conflictDup 2 4 7 10)
theorem t79733_ok : checkTreeNode 11 72 10 [1,0,5,9,2,6,0,4,7,3] [] [] t79733 = true := by
  decide +kernel
def t79732 : CertTree := (.conflictDup 0 2 8 10)
theorem t79732_ok : checkTreeNode 11 72 10 [1,9,5,0,2,6,0,4,7,3] [] [] t79732 = true := by
  decide +kernel
def t79731 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79731_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,0,4,7,3] [9] [] t79731 = true := by
  decide +kernel
def t79730 : CertTree := (.conflictDup 0 3 8 10)
theorem t79730_ok : checkTreeNode 11 72 10 [1,6,5,0,2,8,0,4,9,3] [] [] t79730 = true := by
  decide +kernel
def t79729 : CertTree := (.advance 4 6 t118270)
theorem t79729_ok : checkTreeNode 11 72 10 [1,6,5,0,2,8,9,4,0,3] [] [] t79729 = true := by
  dsimp only [t79729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118270_ok]
  decide +kernel
def t79728 : CertTree := (.conflictDup 1 3 3 5)
theorem t79728_ok : checkTreeNode 11 72 10 [1,6,5,9,2,8,0,4,0,3] [] [] t79728 = true := by
  decide +kernel
def t79727 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2906),(833,p 0xa94940839c2908)] [])
theorem t79727_ok : checkTreeNode 11 72 10 [1,6,5,0,2,8,0,4,0,3] [9] [] t79727 = true := by
  decide +kernel
def t79726 : CertTree := (.conflictDup 4 6 7 9)
theorem t79726_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,8,4,7,3] [] [] t79726 = true := by
  decide +kernel
def t79725 : CertTree := (.conflictDup 3 5 7 9)
theorem t79725_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,8,4,7,3] [] [] t79725 = true := by
  decide +kernel
def t79724 : CertTree := (.conflictDup 1 3 7 10)
theorem t79724_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,8,4,7,3] [] [] t79724 = true := by
  decide +kernel
def t79723 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79723_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,8,4,7,3] [9] [] t79723 = true := by
  decide +kernel
def t79722 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t79722_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,7,4,9,3] [] [] t79722 = true := by
  decide +kernel
def t79721 : CertTree := (.conflictDup 3 5 6 8)
theorem t79721_ok : checkTreeNode 11 72 10 [1,5,0,9,2,8,7,4,0,3] [] [] t79721 = true := by
  decide +kernel
def t79720 : CertTree := (.conflictDup 0 3 5 7)
theorem t79720_ok : checkTreeNode 11 72 10 [1,5,9,0,2,8,7,4,0,3] [] [] t79720 = true := by
  decide +kernel
def t79719 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t79719_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,7,4,0,3] [9] [] t79719 = true := by
  decide +kernel
def t79718 : CertTree := (.advance 3 5 t118269)
theorem t79718_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,7,4,9,3] [] [] t79718 = true := by
  dsimp only [t79718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118269_ok]
  decide +kernel
def t79717 : CertTree := (.conflictDup 4 6 6 8)
theorem t79717_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,7,4,0,3] [] [] t79717 = true := by
  decide +kernel
def t79716 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t79716_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,7,4,0,3] [] [] t79716 = true := by
  decide +kernel
def t79715 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t79715_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,7,4,0,3] [9] [] t79715 = true := by
  decide +kernel
def t79714 : CertTree := (.conflictDup 1 3 7 9)
theorem t79714_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,7,4,9,3] [] [] t79714 = true := by
  decide +kernel
def t79713 : CertTree := (.conflictDup 4 6 6 8)
theorem t79713_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,7,4,0,3] [] [] t79713 = true := by
  decide +kernel
def t79712 : CertTree := (.conflictDup 3 5 6 8)
theorem t79712_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,7,4,0,3] [] [] t79712 = true := by
  decide +kernel
def t79711 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79711_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,7,4,0,3] [9] [] t79711 = true := by
  decide +kernel
def t79710 : CertTree := (.branch false t118265 [(2,t118266),(3,t118267),(6,t118268)])
theorem t79710_ok : checkTreeNode 11 72 10 [1,5,0,0,2,7,0,4,8,3] [] [] t79710 = true := by
  dsimp only [t79710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118265_ok,t118266_ok,t118267_ok,t118268_ok]
  decide +kernel
def t79709 : CertTree := (.branch false t118261 [(2,t118262),(3,t118263),(8,t118264)])
theorem t79709_ok : checkTreeNode 11 72 10 [1,5,0,0,2,7,8,4,0,3] [] [] t79709 = true := by
  dsimp only [t79709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118261_ok,t118262_ok,t118263_ok,t118264_ok]
  decide +kernel
def t79708 : CertTree := (.advance 3 5 t118260)
theorem t79708_ok : checkTreeNode 11 72 10 [1,5,0,8,2,7,0,4,0,3] [] [] t79708 = true := by
  dsimp only [t79708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118260_ok]
  decide +kernel
def t79707 : CertTree := (.branch false t118256 [(3,t118257),(6,t118258),(8,t118259)])
theorem t79707_ok : checkTreeNode 11 72 10 [1,5,8,0,2,7,0,4,0,3] [] [] t79707 = true := by
  dsimp only [t79707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118256_ok,t118257_ok,t118258_ok,t118259_ok]
  decide +kernel
def t79706 : CertTree := (.branch false t118252 [(2,t118253),(5,t118254),(6,t118255)])
theorem t79706_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,0,4,8,3] [] [] t79706 = true := by
  dsimp only [t79706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118252_ok,t118253_ok,t118254_ok,t118255_ok]
  decide +kernel
def t79705 : CertTree := (.branch false t118248 [(2,t118249),(5,t118250),(8,t118251)])
theorem t79705_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,8,4,0,3] [] [] t79705 = true := by
  dsimp only [t79705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118248_ok,t118249_ok,t118250_ok,t118251_ok]
  decide +kernel
def t79704 : CertTree := (.advance 4 6 t118247)
theorem t79704_ok : checkTreeNode 11 72 10 [1,5,0,7,2,8,0,4,0,3] [] [] t79704 = true := by
  dsimp only [t79704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118247_ok]
  decide +kernel
def t79703 : CertTree := (.conflictDup 1 3 8 10)
theorem t79703_ok : checkTreeNode 11 72 10 [1,5,7,0,2,8,0,4,9,3] [] [] t79703 = true := by
  decide +kernel
def t79702 : CertTree := (.conflictDup 0 3 6 8)
theorem t79702_ok : checkTreeNode 11 72 10 [1,5,7,0,2,8,9,4,0,3] [] [] t79702 = true := by
  decide +kernel
def t79701 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x54a4a041ce)] [])
theorem t79701_ok : checkTreeNode 11 72 10 [1,5,7,9,2,8,0,4,0,3] [] [] t79701 = true := by
  decide +kernel
def t79700 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2906),(833,p 0xa94940839c2908)] [])
theorem t79700_ok : checkTreeNode 11 72 10 [1,5,7,0,2,8,0,4,0,3] [9] [] t79700 = true := by
  decide +kernel
def t46255 : CertTree := (.conflictDup 5 7 7 10)
theorem t46255_ok : checkTreeNode 11 72 9 [1,0,0,0,2,5,8,4,6,3] [] [] t46255 = true := by
  decide +kernel
def t46254 : CertTree := (.conflictDup 3 5 7 9)
theorem t46254_ok : checkTreeNode 11 72 9 [1,0,0,8,2,5,0,4,6,3] [] [] t46254 = true := by
  decide +kernel
def t46253 : CertTree := (.advance 8 10 t79764)
theorem t46253_ok : checkTreeNode 11 72 9 [1,0,8,0,2,5,0,4,6,3] [] [] t46253 = true := by
  dsimp only [t46253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79764_ok]
  decide +kernel
def t46252 : CertTree := (.conflictDup 0 2 8 10)
theorem t46252_ok : checkTreeNode 11 72 9 [1,8,0,0,2,5,0,4,6,3] [] [] t46252 = true := by
  decide +kernel
def t46251 : CertTree := (.dual 16 [(1,p 0x2a49cc24e51a6962882),(2,p 0x24e71638e1082),(1,p 0x1638a1082),(1,p 0x18c6)] [])
theorem t46251_ok : checkTreeNode 11 72 9 [1,0,0,0,2,5,0,4,6,3] [8] [] t46251 = true := by
  decide +kernel
def t46250 : CertTree := (.branch false t79759 [(1,t79760),(2,t79761),(6,t79762),(8,t79763)])
theorem t46250_ok : checkTreeNode 11 72 9 [1,0,0,6,2,5,0,4,0,3] [] [] t46250 = true := by
  dsimp only [t46250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79759_ok,t79760_ok,t79761_ok,t79762_ok,t79763_ok]
  decide +kernel
def t46249 : CertTree := (.branch false t79755 [(1,t79756),(3,t79757),(6,t79758)])
theorem t46249_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,0,4,8,3] [] [] t46249 = true := by
  dsimp only [t46249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79755_ok,t79756_ok,t79757_ok,t79758_ok]
  decide +kernel
def t46248 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46248_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,8,4,0,3] [] [] t46248 = true := by
  decide +kernel
def t46247 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46247_ok : checkTreeNode 11 72 9 [1,0,6,8,2,5,0,4,0,3] [] [] t46247 = true := by
  decide +kernel
def t46246 : CertTree := (.advance 0 2 t79754)
theorem t46246_ok : checkTreeNode 11 72 9 [1,8,6,0,2,5,0,4,0,3] [] [] t46246 = true := by
  dsimp only [t46246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79754_ok]
  decide +kernel
def t46245 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t46245_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,0,4,0,3] [8] [] t46245 = true := by
  decide +kernel
def t46244 : CertTree := (.advance 8 10 t79753)
theorem t46244_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,8,4,6,3] [] [] t46244 = true := by
  dsimp only [t46244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79753_ok]
  decide +kernel
def t46243 : CertTree := (.conflictDup 4 6 7 9)
theorem t46243_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,0,4,6,3] [] [] t46243 = true := by
  decide +kernel
def t46242 : CertTree := (.conflictDup 2 4 7 10)
theorem t46242_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,0,4,6,3] [] [] t46242 = true := by
  decide +kernel
def t46241 : CertTree := (.conflictDup 0 2 8 10)
theorem t46241_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,0,4,6,3] [] [] t46241 = true := by
  decide +kernel
def t46240 : CertTree := (.dual 16 [(1,p 0x2a99262863106962882),(2,p 0x1334631438e1082),(1,p 0x34631438a1082),(1,p 0x18c6)] [])
theorem t46240_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,0,4,6,3] [8] [] t46240 = true := by
  decide +kernel
def t46239 : CertTree := (.branch false t79749 [(1,t79750),(2,t79751),(5,t79752)])
theorem t46239_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,6,4,8,3] [] [] t46239 = true := by
  dsimp only [t46239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79749_ok,t79750_ok,t79751_ok,t79752_ok]
  decide +kernel
def t46238 : CertTree := (.conflictDup 4 6 6 8)
theorem t46238_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,6,4,0,3] [] [] t46238 = true := by
  decide +kernel
def t46237 : CertTree := (.branch false t79745 [(1,t79746),(5,t79747),(8,t79748)])
theorem t46237_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,6,4,0,3] [] [] t46237 = true := by
  dsimp only [t46237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79745_ok,t79746_ok,t79747_ok,t79748_ok]
  decide +kernel
def t46236 : CertTree := (.advance 0 2 t79744)
theorem t46236_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,6,4,0,3] [] [] t46236 = true := by
  dsimp only [t46236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79744_ok]
  decide +kernel
def t46235 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t46235_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,6,4,0,3] [8] [] t46235 = true := by
  decide +kernel
def t46234 : CertTree := (.branch false t79739 [(1,t79740),(2,t79741),(6,t79742),(8,t79743)])
theorem t46234_ok : checkTreeNode 11 72 9 [1,0,0,5,2,6,0,4,0,3] [] [] t46234 = true := by
  dsimp only [t46234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79739_ok,t79740_ok,t79741_ok,t79742_ok,t79743_ok]
  decide +kernel
def t46233 : CertTree := (.conflictDup 2 4 8 10)
theorem t46233_ok : checkTreeNode 11 72 9 [1,0,6,5,2,0,0,4,8,3] [] [] t46233 = true := by
  decide +kernel
def t46232 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314398818c3162882),(1,p 0x2a525018c60a1082)] [])
theorem t46232_ok : checkTreeNode 11 72 9 [1,0,6,5,2,0,8,4,0,3] [] [] t46232 = true := by
  decide +kernel
def t46231 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46231_ok : checkTreeNode 11 72 9 [1,0,6,5,2,8,0,4,0,3] [] [] t46231 = true := by
  decide +kernel
def t46230 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t46230_ok : checkTreeNode 11 72 9 [1,8,6,5,2,0,0,4,0,3] [] [] t46230 = true := by
  decide +kernel
def t46229 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t46229_ok : checkTreeNode 11 72 9 [1,0,6,5,2,0,0,4,0,3] [8] [] t46229 = true := by
  decide +kernel
def t46228 : CertTree := (.conflictDup 2 4 7 9)
theorem t46228_ok : checkTreeNode 11 72 9 [1,0,5,7,2,0,6,4,8,3] [] [] t46228 = true := by
  decide +kernel
def t46227 : CertTree := (.conflictDup 4 6 6 8)
theorem t46227_ok : checkTreeNode 11 72 9 [1,0,5,7,2,8,6,4,0,3] [] [] t46227 = true := by
  decide +kernel
def t46226 : CertTree := (.conflictDup 0 2 3 5)
theorem t46226_ok : checkTreeNode 11 72 9 [1,8,5,7,2,0,6,4,0,3] [] [] t46226 = true := by
  decide +kernel
def t46225 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t46225_ok : checkTreeNode 11 72 9 [1,0,5,7,2,0,6,4,0,3] [8] [] t46225 = true := by
  decide +kernel
def t46224 : CertTree := (.branch false t79735 [(3,t79736),(5,t79737),(8,t79738)])
theorem t46224_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,6,4,0,3] [] [] t46224 = true := by
  dsimp only [t46224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79735_ok,t79736_ok,t79737_ok,t79738_ok]
  decide +kernel
def t46223 : CertTree := (.branch false t79731 [(1,t79732),(3,t79733),(6,t79734)])
theorem t46223_ok : checkTreeNode 11 72 9 [1,0,5,0,2,6,0,4,7,3] [] [] t46223 = true := by
  dsimp only [t46223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79731_ok,t79732_ok,t79733_ok,t79734_ok]
  decide +kernel
def t46222 : CertTree := (.conflictDup 1 3 8 10)
theorem t46222_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,0,4,8,3] [] [] t46222 = true := by
  decide +kernel
def t46221 : CertTree := (.conflictDup 0 3 6 8)
theorem t46221_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,8,4,0,3] [] [] t46221 = true := by
  decide +kernel
def t46220 : CertTree := (.branch false t79727 [(3,t79728),(6,t79729),(8,t79730)])
theorem t46220_ok : checkTreeNode 11 72 9 [1,6,5,0,2,8,0,4,0,3] [] [] t46220 = true := by
  dsimp only [t46220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79727_ok,t79728_ok,t79729_ok,t79730_ok]
  decide +kernel
def t46219 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t46219_ok : checkTreeNode 11 72 9 [1,6,5,8,2,0,0,4,0,3] [] [] t46219 = true := by
  decide +kernel
def t46218 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t46218_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,0,4,0,3] [8] [] t46218 = true := by
  decide +kernel
def t46217 : CertTree := (.branch false t79723 [(2,t79724),(3,t79725),(5,t79726)])
theorem t46217_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,8,4,7,3] [] [] t46217 = true := by
  dsimp only [t46217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79723_ok,t79724_ok,t79725_ok,t79726_ok]
  decide +kernel
def t46216 : CertTree := (.conflictDup 4 6 8 10)
theorem t46216_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,0,4,7,3] [] [] t46216 = true := by
  decide +kernel
def t46215 : CertTree := (.conflictDup 3 5 8 10)
theorem t46215_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,0,4,7,3] [] [] t46215 = true := by
  decide +kernel
def t46214 : CertTree := (.conflictDup 0 3 7 10)
theorem t46214_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,0,4,7,3] [] [] t46214 = true := by
  decide +kernel
def t46213 : CertTree := (.dual 9999 [(588,p 0x2a890628d2c518828c2),(1177,p 0x2278c628b1c318818c2),(1176,p 0x3cd18c51618c6)] [])
theorem t46213_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,4,7,3] [8] [] t46213 = true := by
  decide +kernel
def t46212 : CertTree := (.conflictDup 6 8 8 10)
theorem t46212_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,7,4,8,3] [] [] t46212 = true := by
  decide +kernel
def t46211 : CertTree := (.branch false t79719 [(2,t79720),(3,t79721),(8,t79722)])
theorem t46211_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,7,4,0,3] [] [] t46211 = true := by
  dsimp only [t46211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79719_ok,t79720_ok,t79721_ok,t79722_ok]
  decide +kernel
def t46210 : CertTree := (.branch false t79715 [(2,t79716),(5,t79717),(8,t79718)])
theorem t46210_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,7,4,0,3] [] [] t46210 = true := by
  dsimp only [t46210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79715_ok,t79716_ok,t79717_ok,t79718_ok]
  decide +kernel
def t46209 : CertTree := (.branch false t79711 [(3,t79712),(5,t79713),(8,t79714)])
theorem t46209_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,7,4,0,3] [] [] t46209 = true := by
  dsimp only [t46209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79711_ok,t79712_ok,t79713_ok,t79714_ok]
  decide +kernel
def t46208 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t46208_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,7,4,0,3] [8] [] t46208 = true := by
  decide +kernel
def t46207 : CertTree := (.advance 4 6 t79710)
theorem t46207_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,0,4,8,3] [] [] t46207 = true := by
  dsimp only [t46207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79710_ok]
  decide +kernel
def t46206 : CertTree := (.advance 4 6 t79709)
theorem t46206_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,8,4,0,3] [] [] t46206 = true := by
  dsimp only [t46206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79709_ok]
  decide +kernel
def t46205 : CertTree := (.advance 4 6 t79708)
theorem t46205_ok : checkTreeNode 11 72 9 [1,5,0,8,2,7,0,4,0,3] [] [] t46205 = true := by
  dsimp only [t46205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79708_ok]
  decide +kernel
def t46204 : CertTree := (.advance 4 6 t79707)
theorem t46204_ok : checkTreeNode 11 72 9 [1,5,8,0,2,7,0,4,0,3] [] [] t46204 = true := by
  dsimp only [t46204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79707_ok]
  decide +kernel
def t46203 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t46203_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,0,4,0,3] [8] [] t46203 = true := by
  decide +kernel
def t46202 : CertTree := (.advance 3 5 t79706)
theorem t46202_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,0,4,8,3] [] [] t46202 = true := by
  dsimp only [t46202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79706_ok]
  decide +kernel
def t46201 : CertTree := (.advance 3 5 t79705)
theorem t46201_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,8,4,0,3] [] [] t46201 = true := by
  dsimp only [t46201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79705_ok]
  decide +kernel
def t46200 : CertTree := (.advance 3 5 t79704)
theorem t46200_ok : checkTreeNode 11 72 9 [1,5,0,7,2,8,0,4,0,3] [] [] t46200 = true := by
  dsimp only [t46200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79704_ok]
  decide +kernel
def t46199 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t46199_ok : checkTreeNode 11 72 9 [1,5,8,7,2,0,0,4,0,3] [] [] t46199 = true := by
  decide +kernel
def t46198 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t46198_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,0,4,0,3] [8] [] t46198 = true := by
  decide +kernel
def t46197 : CertTree := (.conflictDup 1 3 7 9)
theorem t46197_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,0,4,8,3] [] [] t46197 = true := by
  decide +kernel
def t46196 : CertTree := (.conflictDup 1 3 6 8)
theorem t46196_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,8,4,0,3] [] [] t46196 = true := by
  decide +kernel
def t46195 : CertTree := (.branch false t79700 [(3,t79701),(6,t79702),(8,t79703)])
theorem t46195_ok : checkTreeNode 11 72 9 [1,5,7,0,2,8,0,4,0,3] [] [] t46195 = true := by
  dsimp only [t46195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79700_ok,t79701_ok,t79702_ok,t79703_ok]
  decide +kernel
def t46194 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t46194_ok : checkTreeNode 11 72 9 [1,5,7,8,2,0,0,4,0,3] [] [] t46194 = true := by
  decide +kernel
def t46193 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t46193_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,0,4,0,3] [8] [] t46193 = true := by
  decide +kernel
def t22975 : CertTree := (.branch false t46251 [(1,t46252),(2,t46253),(3,t46254),(6,t46255)])
theorem t22975_ok : checkTreeNode 11 72 8 [1,0,0,0,2,5,0,4,6,3] [] [] t22975 = true := by
  dsimp only [t22975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46251_ok,t46252_ok,t46253_ok,t46254_ok,t46255_ok]
  decide +kernel
def t22974 : CertTree := (.advance 3 5 t46250)
theorem t22974_ok : checkTreeNode 11 72 8 [1,0,0,6,2,5,0,4,0,3] [] [] t22974 = true := by
  dsimp only [t22974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46250_ok]
  decide +kernel
def t22973 : CertTree := (.branch false t46245 [(1,t46246),(3,t46247),(6,t46248),(8,t46249)])
theorem t22973_ok : checkTreeNode 11 72 8 [1,0,6,0,2,5,0,4,0,3] [] [] t22973 = true := by
  dsimp only [t22973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46245_ok,t46246_ok,t46247_ok,t46248_ok,t46249_ok]
  decide +kernel
def t22972 : CertTree := (.branch false t46240 [(1,t46241),(2,t46242),(5,t46243),(6,t46244)])
theorem t22972_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,0,4,6,3] [] [] t22972 = true := by
  dsimp only [t22972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46240_ok,t46241_ok,t46242_ok,t46243_ok,t46244_ok]
  decide +kernel
def t22971 : CertTree := (.branch false t46235 [(1,t46236),(2,t46237),(5,t46238),(8,t46239)])
theorem t22971_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,6,4,0,3] [] [] t22971 = true := by
  dsimp only [t22971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46235_ok,t46236_ok,t46237_ok,t46238_ok,t46239_ok]
  decide +kernel
def t22970 : CertTree := (.advance 4 6 t46234)
theorem t22970_ok : checkTreeNode 11 72 8 [1,0,0,5,2,6,0,4,0,3] [] [] t22970 = true := by
  dsimp only [t22970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46234_ok]
  decide +kernel
def t22969 : CertTree := (.branch false t46229 [(1,t46230),(5,t46231),(6,t46232),(8,t46233)])
theorem t22969_ok : checkTreeNode 11 72 8 [1,0,6,5,2,0,0,4,0,3] [] [] t22969 = true := by
  dsimp only [t22969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46229_ok,t46230_ok,t46231_ok,t46232_ok,t46233_ok]
  decide +kernel
def t22968 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22968_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,7,4,6,3] [] [] t22968 = true := by
  decide +kernel
def t22967 : CertTree := (.conflictDup 4 6 8 10)
theorem t22967_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,0,4,6,3] [] [] t22967 = true := by
  decide +kernel
def t22966 : CertTree := (.conflictDup 3 5 8 10)
theorem t22966_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,0,4,6,3] [] [] t22966 = true := by
  decide +kernel
def t22965 : CertTree := (.conflictDup 0 3 7 10)
theorem t22965_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,0,4,6,3] [] [] t22965 = true := by
  decide +kernel
def t22964 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22964_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,0,4,6,3] [7] [] t22964 = true := by
  decide +kernel
def t22963 : CertTree := (.conflictDup 6 8 8 10)
theorem t22963_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,6,4,7,3] [] [] t22963 = true := by
  decide +kernel
def t22962 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t22962_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,6,4,0,3] [] [] t22962 = true := by
  decide +kernel
def t22961 : CertTree := (.branch false t46225 [(1,t46226),(5,t46227),(8,t46228)])
theorem t22961_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,6,4,0,3] [] [] t22961 = true := by
  dsimp only [t22961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46225_ok,t46226_ok,t46227_ok,t46228_ok]
  decide +kernel
def t22960 : CertTree := (.advance 0 2 t46224)
theorem t22960_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,6,4,0,3] [] [] t22960 = true := by
  dsimp only [t22960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46224_ok]
  decide +kernel
def t22959 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22959_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,6,4,0,3] [7] [] t22959 = true := by
  decide +kernel
def t22958 : CertTree := (.advance 4 6 t46223)
theorem t22958_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,0,4,7,3] [] [] t22958 = true := by
  dsimp only [t22958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46223_ok]
  decide +kernel
def t22957 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t22957_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,7,4,0,3] [] [] t22957 = true := by
  decide +kernel
def t22956 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t22956_ok : checkTreeNode 11 72 8 [1,0,5,7,2,6,0,4,0,3] [] [] t22956 = true := by
  decide +kernel
def t22955 : CertTree := (.conflictDup 0 2 4 6)
theorem t22955_ok : checkTreeNode 11 72 8 [1,7,5,0,2,6,0,4,0,3] [] [] t22955 = true := by
  decide +kernel
def t22954 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22954_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,0,4,0,3] [7] [] t22954 = true := by
  decide +kernel
def t22953 : CertTree := (.conflictDup 2 4 7 9)
theorem t22953_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,0,4,7,3] [] [] t22953 = true := by
  decide +kernel
def t22952 : CertTree := (.conflictDup 2 4 6 8)
theorem t22952_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,7,4,0,3] [] [] t22952 = true := by
  decide +kernel
def t22951 : CertTree := (.dual 9998 [(219,p 0x54a4a0a94730a39451c81ce31a3082),(474,p 0x2a525054839841ca20e41a3082),(1460,p 0x2a4a501ce70a1082),(73,p 0x52521ce70a1082)] [])
theorem t22951_ok : checkTreeNode 11 72 8 [1,0,5,6,2,7,0,4,0,3] [] [] t22951 = true := by
  decide +kernel
def t22950 : CertTree := (.conflictDup 0 2 3 5)
theorem t22950_ok : checkTreeNode 11 72 8 [1,7,5,6,2,0,0,4,0,3] [] [] t22950 = true := by
  decide +kernel
def t22949 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t22949_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,0,4,0,3] [7] [] t22949 = true := by
  decide +kernel
def t22948 : CertTree := (.branch false t46218 [(3,t46219),(5,t46220),(6,t46221),(8,t46222)])
theorem t22948_ok : checkTreeNode 11 72 8 [1,6,5,0,2,0,0,4,0,3] [] [] t22948 = true := by
  dsimp only [t22948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46218_ok,t46219_ok,t46220_ok,t46221_ok,t46222_ok]
  decide +kernel
def t22947 : CertTree := (.branch false t46213 [(2,t46214),(3,t46215),(5,t46216),(6,t46217)])
theorem t22947_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,4,7,3] [] [] t22947 = true := by
  dsimp only [t22947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46213_ok,t46214_ok,t46215_ok,t46216_ok,t46217_ok]
  decide +kernel
def t22946 : CertTree := (.branch false t46208 [(2,t46209),(3,t46210),(5,t46211),(8,t46212)])
theorem t22946_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,7,4,0,3] [] [] t22946 = true := by
  dsimp only [t22946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46208_ok,t46209_ok,t46210_ok,t46211_ok,t46212_ok]
  decide +kernel
def t22945 : CertTree := (.branch false t46203 [(2,t46204),(3,t46205),(6,t46206),(8,t46207)])
theorem t22945_ok : checkTreeNode 11 72 8 [1,5,0,0,2,7,0,4,0,3] [] [] t22945 = true := by
  dsimp only [t22945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46203_ok,t46204_ok,t46205_ok,t46206_ok,t46207_ok]
  decide +kernel
def t22944 : CertTree := (.branch false t46198 [(2,t46199),(5,t46200),(6,t46201),(8,t46202)])
theorem t22944_ok : checkTreeNode 11 72 8 [1,5,0,7,2,0,0,4,0,3] [] [] t22944 = true := by
  dsimp only [t22944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46198_ok,t46199_ok,t46200_ok,t46201_ok,t46202_ok]
  decide +kernel
def t22943 : CertTree := (.branch false t46193 [(3,t46194),(5,t46195),(6,t46196),(8,t46197)])
theorem t22943_ok : checkTreeNode 11 72 8 [1,5,7,0,2,0,0,4,0,3] [] [] t22943 = true := by
  dsimp only [t22943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46193_ok,t46194_ok,t46195_ok,t46196_ok,t46197_ok]
  decide +kernel
def t22942 : CertTree := (.dual 10001 [(695,p 0x1529282a890628f2c518828c2),(193,p 0x1529282a890628d1c318818c2),(965,p 0x1529282268c628b1c318818c2),(271,p 0x2a4a503cd18c51618c6)] [])
theorem t22942_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,4,0,3] [7] [] t22942 = true := by
  decide +kernel
def t8859 : CertTree := (.advance 4 6 t22975)
theorem t8859_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,0,4,6,3] [] [] t8859 = true := by
  dsimp only [t8859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22975_ok]
  decide +kernel
def t8858 : CertTree := (.dual 9996 [(581,p 0xa94940a49c524c29252279a3082),(407,p 0x1529281a38e1882),(59,p 0x29291238a1082),(1162,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8858_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,6,4,0,3] [] [] t8858 = true := by
  decide +kernel
def t8857 : CertTree := (.advance 4 6 t22974)
theorem t8857_ok : checkTreeNode 11 72 7 [1,0,0,6,2,5,0,4,0,3] [] [] t8857 = true := by
  dsimp only [t8857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22974_ok]
  decide +kernel
def t8856 : CertTree := (.advance 4 6 t22973)
theorem t8856_ok : checkTreeNode 11 72 7 [1,0,6,0,2,5,0,4,0,3] [] [] t8856 = true := by
  dsimp only [t8856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22973_ok]
  decide +kernel
def t8855 : CertTree := (.conflictDup 0 2 4 6)
theorem t8855_ok : checkTreeNode 11 72 7 [1,6,0,0,2,5,0,4,0,3] [] [] t8855 = true := by
  decide +kernel
def t8854 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t8854_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,0,4,0,3] [6] [] t8854 = true := by
  decide +kernel
def t8853 : CertTree := (.advance 3 5 t22972)
theorem t8853_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,0,4,6,3] [] [] t8853 = true := by
  dsimp only [t8853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22972_ok]
  decide +kernel
def t8852 : CertTree := (.advance 3 5 t22971)
theorem t8852_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,6,4,0,3] [] [] t8852 = true := by
  dsimp only [t8852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22971_ok]
  decide +kernel
def t8851 : CertTree := (.advance 3 5 t22970)
theorem t8851_ok : checkTreeNode 11 72 7 [1,0,0,5,2,6,0,4,0,3] [] [] t8851 = true := by
  dsimp only [t8851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22970_ok]
  decide +kernel
def t8850 : CertTree := (.advance 3 5 t22969)
theorem t8850_ok : checkTreeNode 11 72 7 [1,0,6,5,2,0,0,4,0,3] [] [] t8850 = true := by
  dsimp only [t8850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22969_ok]
  decide +kernel
def t8849 : CertTree := (.conflictDup 0 2 3 5)
theorem t8849_ok : checkTreeNode 11 72 7 [1,6,0,5,2,0,0,4,0,3] [] [] t8849 = true := by
  decide +kernel
def t8848 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t8848_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,0,4,0,3] [6] [] t8848 = true := by
  decide +kernel
def t8847 : CertTree := (.branch false t22964 [(1,t22965),(3,t22966),(5,t22967),(6,t22968)])
theorem t8847_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,4,6,3] [] [] t8847 = true := by
  dsimp only [t8847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22964_ok,t22965_ok,t22966_ok,t22967_ok,t22968_ok]
  decide +kernel
def t8846 : CertTree := (.branch false t22959 [(1,t22960),(3,t22961),(5,t22962),(8,t22963)])
theorem t8846_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,6,4,0,3] [] [] t8846 = true := by
  dsimp only [t8846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22959_ok,t22960_ok,t22961_ok,t22962_ok,t22963_ok]
  decide +kernel
def t8845 : CertTree := (.branch false t22954 [(1,t22955),(3,t22956),(6,t22957),(8,t22958)])
theorem t8845_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,0,4,0,3] [] [] t8845 = true := by
  dsimp only [t8845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22954_ok,t22955_ok,t22956_ok,t22957_ok,t22958_ok]
  decide +kernel
def t8844 : CertTree := (.branch false t22949 [(1,t22950),(5,t22951),(6,t22952),(8,t22953)])
theorem t8844_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,0,4,0,3] [] [] t8844 = true := by
  dsimp only [t8844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22949_ok,t22950_ok,t22951_ok,t22952_ok,t22953_ok]
  decide +kernel
def t8843 : CertTree := (.advance 0 2 t22948)
theorem t8843_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,0,4,0,3] [] [] t8843 = true := by
  dsimp only [t8843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22948_ok]
  decide +kernel
def t8842 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t8842_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,4,0,3] [6] [] t8842 = true := by
  decide +kernel
def t8841 : CertTree := (.branch false t22942 [(2,t22943),(3,t22944),(5,t22945),(6,t22946),(8,t22947)])
theorem t8841_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,0,4,0,3] [] [] t8841 = true := by
  dsimp only [t8841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22942_ok,t22943_ok,t22944_ok,t22945_ok,t22946_ok,t22947_ok]
  decide +kernel
def t2674 : CertTree := (.branch false t8854 [(1,t8855),(2,t8856),(3,t8857),(6,t8858),(8,t8859)])
theorem t2674_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,0,4,0,3] [] [] t2674 = true := by
  dsimp only [t2674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8854_ok,t8855_ok,t8856_ok,t8857_ok,t8858_ok,t8859_ok]
  decide +kernel
def t2673 : CertTree := (.branch false t8848 [(1,t8849),(2,t8850),(5,t8851),(6,t8852),(8,t8853)])
theorem t2673_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,0,4,0,3] [] [] t2673 = true := by
  dsimp only [t2673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8848_ok,t8849_ok,t8850_ok,t8851_ok,t8852_ok,t8853_ok]
  decide +kernel
def t2672 : CertTree := (.branch false t8842 [(1,t8843),(3,t8844),(5,t8845),(6,t8846),(8,t8847)])
theorem t2672_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,0,4,0,3] [] [] t2672 = true := by
  dsimp only [t2672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8842_ok,t8843_ok,t8844_ok,t8845_ok,t8846_ok,t8847_ok]
  decide +kernel
def t2671 : CertTree := (.advance 0 2 t8841)
theorem t2671_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,0,4,0,3] [] [] t2671 = true := by
  dsimp only [t2671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8841_ok]
  decide +kernel
end Pure11L72
