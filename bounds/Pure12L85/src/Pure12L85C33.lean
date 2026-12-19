import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185493 : CertTree := (.conflictDup 4 7 8 11)
theorem t185493_ok : checkTreeNode 12 85 13 [2,5,0,0,1,8,12,3,11,6,4] [] [] t185493 = true := by
  decide +kernel
def t185492 : CertTree := (.conflictDup 3 6 8 11)
theorem t185492_ok : checkTreeNode 12 85 13 [2,5,0,12,1,8,0,3,11,6,4] [] [] t185492 = true := by
  decide +kernel
def t185491 : CertTree := (.conflictDup 1 3 8 10)
theorem t185491_ok : checkTreeNode 12 85 13 [2,5,12,0,1,8,0,3,11,6,4] [] [] t185491 = true := by
  decide +kernel
def t185490 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185490_ok : checkTreeNode 12 85 13 [2,5,0,0,1,8,0,3,11,6,4] [12] [] t185490 = true := by
  decide +kernel
def t185489 : CertTree := (.conflictDup 0 3 8 10)
theorem t185489_ok : checkTreeNode 12 85 13 [2,5,11,0,1,8,0,3,12,6,4] [] [] t185489 = true := by
  decide +kernel
def t185488 : CertTree := (.dual 10004 [(556,p 0x2e5a502d2716930b49489041862083102),(277,p 0x172d281a2106)] [])
theorem t185488_ok : checkTreeNode 12 85 13 [2,5,11,0,1,8,12,3,0,6,4] [] [] t185488 = true := by
  decide +kernel
def t185487 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185487_ok : checkTreeNode 12 85 13 [2,5,11,12,1,8,0,3,0,6,4] [] [] t185487 = true := by
  decide +kernel
def t185486 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185486_ok : checkTreeNode 12 85 13 [2,5,11,0,1,8,0,3,0,6,4] [12] [] t185486 = true := by
  decide +kernel
def t156714 : CertTree := (.branch false t185490 [(2,t185491),(3,t185492),(6,t185493)])
theorem t156714_ok : checkTreeNode 12 85 12 [2,5,0,0,1,8,0,3,11,6,4] [] [] t156714 = true := by
  dsimp only [t156714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185490_ok,t185491_ok,t185492_ok,t185493_ok]
  decide +kernel
def t156713 : CertTree := (.dual 25 [(1,p 0x5cb4a05a4e2d2616929134618830c2),(1,p 0x2e5a502d2712930f34518828c2)] [])
theorem t156713_ok : checkTreeNode 12 85 12 [2,5,0,0,1,8,11,3,0,6,4] [] [] t156713 = true := by
  decide +kernel
def t156712 : CertTree := (.dual 9999 [(667,p 0x5cb4a0b92730939441c834618830c2),(166,p 0x5cb4a0990730839439c834618830c2)] [])
theorem t156712_ok : checkTreeNode 12 85 12 [2,5,0,11,1,8,0,3,0,6,4] [] [] t156712 = true := by
  decide +kernel
def t156711 : CertTree := (.branch false t185486 [(3,t185487),(6,t185488),(8,t185489)])
theorem t156711_ok : checkTreeNode 12 85 12 [2,5,11,0,1,8,0,3,0,6,4] [] [] t156711 = true := by
  dsimp only [t156711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185486_ok,t185487_ok,t185488_ok,t185489_ok]
  decide +kernel
def t156710 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156710_ok : checkTreeNode 12 85 12 [2,5,0,0,1,8,0,3,0,6,4] [11] [] t156710 = true := by
  decide +kernel
def t116689 : CertTree := (.branch false t156710 [(2,t156711),(3,t156712),(6,t156713),(8,t156714)])
theorem t116689_ok : checkTreeNode 12 85 11 [2,5,0,0,1,8,0,3,0,6,4] [] [] t116689 = true := by
  dsimp only [t116689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156710_ok,t156711_ok,t156712_ok,t156713_ok,t156714_ok]
  decide +kernel
def t77610 : CertTree := (.conflictDup 7 9 9 11)
theorem t77610_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,6,9,3,8,4] [] [] t77610 = true := by
  decide +kernel
def t77609 : CertTree := (.conflictDup 5 7 8 11)
theorem t77609_ok : checkTreeNode 12 85 10 [2,5,0,0,1,9,6,0,3,8,4] [] [] t77609 = true := by
  decide +kernel
def t77608 : CertTree := (.dual 9999 [(833,p 0x2e520e44831439882c518828c2),(278,p 0x2e4a0e3c731439882c518828c2),(833,p 0x21081a318a)] [])
theorem t77608_ok : checkTreeNode 12 85 10 [2,5,0,9,1,0,6,0,3,8,4] [] [] t77608 = true := by
  decide +kernel
def t77607 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t77607_ok : checkTreeNode 12 85 10 [2,5,9,0,1,0,6,0,3,8,4] [] [] t77607 = true := by
  decide +kernel
def t77606 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77606_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,6,0,3,8,4] [9] [] t77606 = true := by
  decide +kernel
def t77605 : CertTree := (.advance 9 11 t116689)
theorem t77605_ok : checkTreeNode 12 85 10 [2,5,0,0,1,8,0,3,0,6,4] [] [] t77605 = true := by
  dsimp only [t77605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116689_ok]
  decide +kernel
def t42060 : CertTree := (.branch false t77606 [(2,t77607),(3,t77608),(5,t77609),(7,t77610)])
theorem t42060_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,6,0,3,8,4] [] [] t42060 = true := by
  dsimp only [t42060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77606_ok,t77607_ok,t77608_ok,t77609_ok,t77610_ok]
  decide +kernel
def t42059 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t42059_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,6,8,3,0,4] [] [] t42059 = true := by
  decide +kernel
def t42058 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42058_ok : checkTreeNode 12 85 9 [2,5,0,0,1,8,6,0,3,0,4] [] [] t42058 = true := by
  decide +kernel
def t42057 : CertTree := (.dual 10002 [(123,p 0x172d492e5a0e4c931441883c718838c2),(741,p 0x172d492e5a0e4c8314398834518828c2),(83,p 0x172d4926420e3c731439882c518828c2)] [])
theorem t42057_ok : checkTreeNode 12 85 9 [2,5,0,8,1,0,6,0,3,0,4] [] [] t42057 = true := by
  decide +kernel
def t42056 : CertTree := (.dual 9999 [(571,p 0x172d492e520e44831468a41852082902),(286,p 0x172d492a4a0e3c731468a41852082902),(1143,p 0x172d4926420e3c73142908)] [])
theorem t42056_ok : checkTreeNode 12 85 9 [2,5,8,0,1,0,6,0,3,0,4] [] [] t42056 = true := by
  decide +kernel
def t42055 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42055_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,6,0,3,0,4] [8] [] t42055 = true := by
  decide +kernel
def t42054 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42054_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,0,3,8,6,4] [] [] t42054 = true := by
  decide +kernel
def t42053 : CertTree := (.dual 20 [(2,p 0xb96940b49c990628f2c518828c2),(1,p 0xd18c50e18c4)] [])
theorem t42053_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,8,3,0,6,4] [] [] t42053 = true := by
  decide +kernel
def t42052 : CertTree := (.advance 4 6 t77605)
theorem t42052_ok : checkTreeNode 12 85 9 [2,5,0,0,1,8,0,3,0,6,4] [] [] t42052 = true := by
  dsimp only [t42052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77605_ok]
  decide +kernel
def t42051 : CertTree := (.dual 10000 [(1111,p 0xb96941544831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t42051_ok : checkTreeNode 12 85 9 [2,5,0,8,1,0,0,3,0,6,4] [] [] t42051 = true := by
  decide +kernel
def t42050 : CertTree := (.dual 10000 [(870,p 0xb96941544831468a41852082902),(434,p 0x2e5a504d120c51a2906),(435,p 0x1a318a)] [])
theorem t42050_ok : checkTreeNode 12 85 9 [2,5,8,0,1,0,0,3,0,6,4] [] [] t42050 = true := by
  decide +kernel
def t42049 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42049_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,0,3,0,6,4] [8] [] t42049 = true := by
  decide +kernel
def t20912 : CertTree := (.branch false t42055 [(2,t42056),(3,t42057),(5,t42058),(7,t42059),(9,t42060)])
theorem t20912_ok : checkTreeNode 12 85 8 [2,5,0,0,1,0,6,0,3,0,4] [] [] t20912 = true := by
  dsimp only [t20912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42055_ok,t42056_ok,t42057_ok,t42058_ok,t42059_ok,t42060_ok]
  decide +kernel
def t20911 : CertTree := (.branch false t42049 [(2,t42050),(3,t42051),(5,t42052),(6,t42053),(8,t42054)])
theorem t20911_ok : checkTreeNode 12 85 8 [2,5,0,0,1,0,0,3,0,6,4] [] [] t20911 = true := by
  dsimp only [t20911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42049_ok,t42050_ok,t42051_ok,t42052_ok,t42053_ok,t42054_ok]
  decide +kernel
def t9858 : CertTree := (.dual 10000 [(1111,p 0xba678e628d2c318818c2),(1111,p 0x99e68c628b1c318818c2),(1111,p 0x113cd18c51618c6),(2223,p 0x39ce)] [])
theorem t9858_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,0,3,6,4] [] [] t9858 = true := by
  decide +kernel
def t9857 : CertTree := (.dual 10002 [(714,p 0x2e5a922d482e992628d34518828c2),(179,p 0x2e5a922d482688e628d2c418820c2),(536,p 0x2e5a922d482268c628d1c318818c2)] [])
theorem t9857_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,6,3,0,4] [] [] t9857 = true := by
  decide +kernel
def t9856 : CertTree := (.advance 0 2 t20912)
theorem t9856_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,6,0,3,0,4] [] [] t9856 = true := by
  dsimp only [t9856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20912_ok]
  decide +kernel
def t9855 : CertTree := (.conflictDup 0 2 4 6)
theorem t9855_ok : checkTreeNode 12 85 7 [2,5,0,0,1,6,0,0,3,0,4] [] [] t9855 = true := by
  decide +kernel
def t9854 : CertTree := (.conflictDup 0 2 3 5)
theorem t9854_ok : checkTreeNode 12 85 7 [2,5,0,6,1,0,0,0,3,0,4] [] [] t9854 = true := by
  decide +kernel
def t9853 : CertTree := (.dual 10001 [(196,p 0x2e5a925d74c931478c41862083102),(196,p 0x2e5a925d54c931468c41852082902),(981,p 0xb96a4934cf1cc5162906),(784,p 0x2e5a924cf3463142908)] [])
theorem t9853_ok : checkTreeNode 12 85 7 [2,5,6,0,1,0,0,0,3,0,4] [] [] t9853 = true := by
  decide +kernel
def t9852 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t9852_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,0,3,0,4] [6] [] t9852 = true := by
  decide +kernel
def t9851 : CertTree := (.advance 0 2 t20911)
theorem t9851_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,3,0,6,4] [] [] t9851 = true := by
  dsimp only [t9851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20911_ok]
  decide +kernel
def t9850 : CertTree := (.dual 10002 [(714,p 0x2e5a922d482e992628d34518828c2),(179,p 0x2e5a922d482688e628d2c418820c2),(536,p 0x2e5a922d482268c628d1c318818c2)] [])
theorem t9850_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,3,6,0,4] [] [] t9850 = true := by
  decide +kernel
def t9849 : CertTree := (.dual 10001 [(455,p 0x2eb96940b49ca90628f34518828c2),(454,p 0x2eb96940b49c990628f2c518828c2),(455,p 0x1725290e63091c318818c2)] [])
theorem t9849_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,6,3,0,0,4] [] [] t9849 = true := by
  decide +kernel
def t9848 : CertTree := (.conflictDup 0 2 4 6)
theorem t9848_ok : checkTreeNode 12 85 7 [2,5,0,0,1,6,0,3,0,0,4] [] [] t9848 = true := by
  decide +kernel
def t9847 : CertTree := (.conflictDup 0 2 3 5)
theorem t9847_ok : checkTreeNode 12 85 7 [2,5,0,6,1,0,0,3,0,0,4] [] [] t9847 = true := by
  decide +kernel
def t9846 : CertTree := (.dual 10000 [(556,p 0x2eb96941744831468c41852082902),(555,p 0x2eb96941344831458a41852082902),(1111,p 0x5c94a479a318a)] [])
theorem t9846_ok : checkTreeNode 12 85 7 [2,5,6,0,1,0,0,3,0,0,4] [] [] t9846 = true := by
  decide +kernel
def t9845 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t9845_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,3,0,0,4] [6] [] t9845 = true := by
  decide +kernel
def t9844 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9844_ok : checkTreeNode 12 85 7 [2,0,3,0,1,0,0,0,6,5,4] [] [] t9844 = true := by
  decide +kernel
def t9843 : CertTree := (.dual 10003 [(526,p 0x172d282e990628d1883162882),(527,p 0x172d282a890628d1883162082),(526,p 0x4a523cd18c50e1882)] [])
theorem t9843_ok : checkTreeNode 12 85 7 [2,0,3,0,1,0,0,6,0,5,4] [] [] t9843 = true := by
  decide +kernel
def t9842 : CertTree := (.dual 10004 [(556,p 0x175cb41c890628d1883162882),(92,p 0x175c941c890628b14830e1882),(93,p 0x174c841c88e628b14830e1882),(926,p 0x174c841c78e628b14830e1882),(277,p 0x26890838f18c50e1882)] [])
theorem t9842_ok : checkTreeNode 12 85 7 [2,0,3,0,1,0,6,0,0,5,4] [] [] t9842 = true := by
  decide +kernel
def t9841 : CertTree := (.dual 10002 [(217,p 0x175d320e610728d1883162082),(653,p 0x175d320e610728d1883121882),(869,p 0x174d11ce60e728b14830e1882),(435,p 0x4d11ce70e1882)] [])
theorem t9841_ok : checkTreeNode 12 85 7 [2,0,3,0,1,6,0,0,0,5,4] [] [] t9841 = true := by
  decide +kernel
def t9840 : CertTree := (.conflictDup 2 4 9 11)
theorem t9840_ok : checkTreeNode 12 85 7 [2,0,3,6,1,0,0,0,0,5,4] [] [] t9840 = true := by
  decide +kernel
def t9839 : CertTree := (.conflictDup 1 3 9 11)
theorem t9839_ok : checkTreeNode 12 85 7 [2,6,3,0,1,0,0,0,0,5,4] [] [] t9839 = true := by
  decide +kernel
def t9838 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9838_ok : checkTreeNode 12 85 7 [2,0,3,0,1,0,0,0,0,5,4] [6] [] t9838 = true := by
  decide +kernel
def t3955 : CertTree := (.dual 10001 [(1429,p 0x154cf1cc51a58e1882),(1428,p 0x133cd18c51638e1082)] [])
theorem t3955_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,3,5,4] [] [] t3955 = true := by
  decide +kernel
def t3954 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t3954_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,5,3,0,4] [] [] t3954 = true := by
  decide +kernel
def t3953 : CertTree := (.dual 10002 [(333,p 0x5cb524b96839324c51e6962882),(334,p 0x5cb524b94838f1cc51e5962882),(333,p 0x5cb524a92838f1cc51a58e1882),(667,p 0x5cb524990838f1cc51638e1882),(666,p 0xa5281084)] [])
theorem t3953_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,5,0,3,0,4] [] [] t3953 = true := by
  decide +kernel
def t3952 : CertTree := (.dual 9998 [(294,p 0x5cb524bae51cc28e52279a3082),(294,p 0x5cb524baa49cc24e51e69a3082),(294,p 0x5cb5249a239cc1ce51a38e1882),(294,p 0x5cb52499e39cc1ce51a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t3952_ok : checkTreeNode 12 85 6 [2,0,0,0,1,5,0,0,3,0,4] [] [] t3952 = true := by
  decide +kernel
def t3951 : CertTree := (.dual 10002 [(531,p 0x5cb524bae99062873106962882),(439,p 0x5cb524ba688e62873106962882),(151,p 0x5cb524a9e68c628631048a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t3951_ok : checkTreeNode 12 85 6 [2,0,0,5,1,0,0,0,3,0,4] [] [] t3951 = true := by
  decide +kernel
def t3950 : CertTree := (.dual 80 [(4,p 0x5cb524baa990628d1883162882),(1,p 0x5cb524ba678e628b14830e1882),(1,p 0x5cb524aa678e628b14830e1882),(1,p 0x5cb524aa278e628b14830e1882),(7,p 0x5cb5249a278e628b14830e1882),(2,p 0xb96a4933cd18c50e1882)] [])
theorem t3950_ok : checkTreeNode 12 85 6 [2,0,5,0,1,0,0,0,3,0,4] [] [] t3950 = true := by
  decide +kernel
def t3949 : CertTree := (.branch false t9852 [(2,t9853),(3,t9854),(5,t9855),(6,t9856),(7,t9857),(9,t9858)])
theorem t3949_ok : checkTreeNode 12 85 6 [2,5,0,0,1,0,0,0,3,0,4] [] [] t3949 = true := by
  dsimp only [t3949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9852_ok,t9853_ok,t9854_ok,t9855_ok,t9856_ok,t9857_ok,t9858_ok]
  decide +kernel
def t3948 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3948_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,3,0,4] [5] [] t3948 = true := by
  decide +kernel
def t3947 : CertTree := (.dual 10000 [(667,p 0x2e5a5055120c51a6962882),(666,p 0x2e5a504d120c51a58e1882)] [])
theorem t3947_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,3,0,5,4] [] [] t3947 = true := by
  decide +kernel
def t3946 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t3946_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,3,5,0,4] [] [] t3946 = true := by
  decide +kernel
def t3945 : CertTree := (.dual 10000 [(345,p 0x5d72d2816939120c51a6962882),(345,p 0x5d72d2814939120c51a5962882),(689,p 0x2eb96941120c51a58e1882),(690,p 0xa5281084),(1034,p 0x1084)] [])
theorem t3945_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,5,3,0,0,4] [] [] t3945 = true := by
  decide +kernel
def t3944 : CertTree := (.dual 9998 [(294,p 0x5d72d282e51cc28e52279a3082),(294,p 0x5d72d282a49cc24e51e69a3082),(294,p 0x5d725282239cc1ce51a38e1882),(294,p 0x5d725281e39cc1ce51a38e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t3944_ok : checkTreeNode 12 85 6 [2,0,0,0,1,5,0,3,0,0,4] [] [] t3944 = true := by
  decide +kernel
def t3943 : CertTree := (.dual 10 [(1,p 0x5d72d282e89062873106962882),(1,p 0x2e4a5218c60a1082)] [])
theorem t3943_ok : checkTreeNode 12 85 6 [2,0,0,5,1,0,0,3,0,0,4] [] [] t3943 = true := by
  decide +kernel
def t3942 : CertTree := (.dual 10002 [(278,p 0x5d72d282e890628d1883162882),(278,p 0x5d72d2826890628d1883162882),(277,p 0x5d72d2826890628b1483162882),(556,p 0x5d72d2822890628b14830e1882),(278,p 0x2e4a523cd18c50e1882)] [])
theorem t3942_ok : checkTreeNode 12 85 6 [2,0,5,0,1,0,0,3,0,0,4] [] [] t3942 = true := by
  decide +kernel
def t3941 : CertTree := (.branch false t9845 [(2,t9846),(3,t9847),(5,t9848),(6,t9849),(8,t9850),(9,t9851)])
theorem t3941_ok : checkTreeNode 12 85 6 [2,5,0,0,1,0,0,3,0,0,4] [] [] t3941 = true := by
  dsimp only [t3941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9845_ok,t9846_ok,t9847_ok,t9848_ok,t9849_ok,t9850_ok,t9851_ok]
  decide +kernel
def t3940 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t3940_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,3,0,0,4] [5] [] t3940 = true := by
  decide +kernel
def t3939 : CertTree := (.branch false t9838 [(1,t9839),(3,t9840),(5,t9841),(6,t9842),(7,t9843),(8,t9844)])
theorem t3939_ok : checkTreeNode 12 85 6 [2,0,3,0,1,0,0,0,0,5,4] [] [] t3939 = true := by
  dsimp only [t3939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9838_ok,t9839_ok,t9840_ok,t9841_ok,t9842_ok,t9843_ok,t9844_ok]
  decide +kernel
def t3938 : CertTree := (.dual 16 [(1,p 0x5cb524bae990628d1883162882),(1,p 0x5cb5249a278e628b14830e1882),(1,p 0x5cb52499e78c628910830e1882)] [])
theorem t3938_ok : checkTreeNode 12 85 6 [2,0,3,0,1,0,0,0,5,0,4] [] [] t3938 = true := by
  decide +kernel
def t3937 : CertTree := (.dual 10002 [(278,p 0x5d72d282e890628d1883162882),(278,p 0x5d72d2826890628d1883162882),(277,p 0x5d72d2826890628b1483162882),(556,p 0x5d72d2822890628b14830e1882),(278,p 0x2e4a523cd18c50e1882)] [])
theorem t3937_ok : checkTreeNode 12 85 6 [2,0,3,0,1,0,0,5,0,0,4] [] [] t3937 = true := by
  decide +kernel
def t3936 : CertTree := (.dual 10002 [(682,p 0x5d75cb41c990628f1883162882),(625,p 0x5d74c841c78e628b14830e1882),(57,p 0xbae990838f1cc50e1882),(454,p 0xba6421018c60e1882)] [])
theorem t3936_ok : checkTreeNode 12 85 6 [2,0,3,0,1,0,5,0,0,0,4] [] [] t3936 = true := by
  decide +kernel
def t3935 : CertTree := (.dual 9998 [(317,p 0x5d75d72ce612728f1c831a3082),(794,p 0x5d75d120e60e728d1883121882),(159,p 0x5d744f1ce60e1882),(476,p 0x5d344f1ce60e1882),(159,p 0x174c84201884)] [])
theorem t3935_ok : checkTreeNode 12 85 6 [2,0,3,0,1,5,0,0,0,0,4] [] [] t3935 = true := by
  decide +kernel
def t3934 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t3934_ok : checkTreeNode 12 85 6 [2,0,3,5,1,0,0,0,0,0,4] [] [] t3934 = true := by
  decide +kernel
def t3933 : CertTree := (.dual 10001 [(556,p 0x5d75d344831468c41852082902),(555,p 0x5d74d33c731458a41852082902),(1111,p 0xba689e318c),(2222,p 0xaa689e318c)] [])
theorem t3933_ok : checkTreeNode 12 85 6 [2,5,3,0,1,0,0,0,0,0,4] [] [] t3933 = true := by
  decide +kernel
def t3932 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3932_ok : checkTreeNode 12 85 6 [2,0,3,0,1,0,0,0,0,0,4] [5] [] t3932 = true := by
  decide +kernel
def t1321 : CertTree := (.branch false t3948 [(1,t3949),(2,t3950),(3,t3951),(5,t3952),(6,t3953),(7,t3954),(9,t3955)])
theorem t1321_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,3,0,4] [] [] t1321 = true := by
  dsimp only [t1321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3948_ok,t3949_ok,t3950_ok,t3951_ok,t3952_ok,t3953_ok,t3954_ok,t3955_ok]
  decide +kernel
def t1320 : CertTree := (.dual 10001 [(1045,p 0x172d6a16b49754f1cc51a58e1882),(298,p 0x172d6a16b49544f1cc51658e1882),(150,p 0x172d6a16b4933cf1cc51658e1882),(298,p 0x172d6a16b4933cf1cc51638e1882),(224,p 0x172d6a16b4913cd18c51638e1882),(373,p 0x172d6a16b4913cd18c51638a1082),(597,p 0x172d6a16b48f18c61638a1082)] [])
theorem t1320_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,3,4,0] [] [] t1320 = true := by
  decide +kernel
def t1319 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d320c51a5922082),(1072,p 0x175cb5245a904d11cc51a5922082),(357,p 0xb94a50d18c50a1082),(357,p 0x17294a0a1082)] [])
theorem t1319_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,4,3,0,0] [] [] t1319 = true := by
  decide +kernel
def t1318 : CertTree := (.dual 10000 [(288,p 0x175cb524b96839320c51e6962882),(385,p 0x175cb524b9683931cc51e5962882),(385,p 0x175cb524992838f1cc51648e1882),(480,p 0x175cb524990838f1cc51648e1882),(193,p 0x2eb96a48f18c51638a1082),(384,p 0x17294a0a1082)] [])
theorem t1318_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,4,0,3,0,0] [] [] t1318 = true := by
  decide +kernel
def t1317 : CertTree := (.dual 10006 [(167,p 0x175cb524bae59cc2ce51e69a3082),(389,p 0x175cb524baa49cc24e51e69a3082),(833,p 0x175cb524a9e39cc1ce51a38e1882),(278,p 0xbae5a924cf1ce61238e1882)] [])
theorem t1317_ok : checkTreeNode 12 85 5 [2,0,0,0,1,4,0,0,3,0,0] [] [] t1317 = true := by
  decide +kernel
def t1316 : CertTree := (.dual 10000 [(526,p 0x175cb524baa98e62873105922082),(790,p 0x175cb524ba678e62873105922082),(131,p 0x175cb524aa278c62863104922082),(132,p 0x2eb96a48f18c60a1082),(395,p 0x2e529418c60a1082)] [])
theorem t1316_ok : checkTreeNode 12 85 5 [2,0,0,4,1,0,0,0,3,0,0] [] [] t1316 = true := by
  decide +kernel
def t1315 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t1315_ok : checkTreeNode 12 85 5 [2,0,4,0,1,0,0,0,3,0,0] [] [] t1315 = true := by
  decide +kernel
def t1314 : CertTree := (.dual 10000 [(588,p 0x175cb524bae992628f34518828c2),(196,p 0x175cb524baa78e628f2c518828c2),(785,p 0x175cb52499e78c628b1c318818c2),(784,p 0x2e5294),(3137,p 0x5ad6)] [])
theorem t1314_ok : checkTreeNode 12 85 5 [2,4,0,0,1,0,0,0,3,0,0] [] [] t1314 = true := by
  decide +kernel
def t1313 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d320c51e6962882),(1,p 0x2eb96a4974d11cc51a5922082),(2,p 0x2eb96a4974511cc51a4922082),(3,p 0x2eb96a49144f18c51638e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1313_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,3,0,0] [4] [] t1313 = true := by
  decide +kernel
def t1312 : CertTree := (.branch false t3940 [(1,t3941),(2,t3942),(3,t3943),(5,t3944),(6,t3945),(8,t3946),(9,t3947)])
theorem t1312_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,3,0,0,4] [] [] t1312 = true := by
  dsimp only [t1312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3940_ok,t3941_ok,t3942_ok,t3943_ok,t3944_ok,t3945_ok,t3946_ok,t3947_ok]
  decide +kernel
def t1311 : CertTree := (.dual 10000 [(345,p 0x172d6a2e5a505d120c51a6962882),(345,p 0x172d6a2e5a5055120c51a5962882),(689,p 0x172d6a2e5a5045120c51a58e1882),(1724,p 0xb5ac1084),(2414,p 0x5ad6)] [])
theorem t1311_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,3,0,4,0] [] [] t1311 = true := by
  decide +kernel
def t1310 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d320c51a5922082),(1072,p 0x175cb5245a904d11cc51a5922082),(357,p 0xb94a50d18c50a1082),(357,p 0x17294a0a1082)] [])
theorem t1310_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,3,4,0,0] [] [] t1310 = true := by
  decide +kernel
def t1309 : CertTree := (.dual 10002 [(881,p 0x175d72d2816939320c51e6962882),(103,p 0x175d72d2816939120c51648e1882),(95,p 0xbae4a5244831438e1882),(165,p 0x175c94a438e1882)] [])
theorem t1309_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,4,3,0,0,0] [] [] t1309 = true := by
  decide +kernel
def t1308 : CertTree := (.dual 10001 [(326,p 0x175d72d282e51cc24e52269a3082),(217,p 0x175d72d282641cc20e51a6962882),(653,p 0x175d72d282241cc20e51a58e1882),(326,p 0x5d74c94a038a1082),(326,p 0x5cb52838a1082),(543,p 0x17294a0a1082)] [])
theorem t1308_ok : checkTreeNode 12 85 5 [2,0,0,0,1,4,0,3,0,0,0] [] [] t1308 = true := by
  decide +kernel
def t1307 : CertTree := (.dual 25 [(1,p 0x175d72d282ea90628831069a2882),(2,p 0x175d72d282688e62863105922082),(2,p 0x17294a0a1082)] [])
theorem t1307_ok : checkTreeNode 12 85 5 [2,0,0,4,1,0,0,3,0,0,0] [] [] t1307 = true := by
  decide +kernel
def t1306 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t1306_ok : checkTreeNode 12 85 5 [2,0,4,0,1,0,0,3,0,0,0] [] [] t1306 = true := by
  decide +kernel
def t1305 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t1305_ok : checkTreeNode 12 85 5 [2,4,0,0,1,0,0,3,0,0,0] [] [] t1305 = true := by
  decide +kernel
def t1304 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d320c51e6962882),(1,p 0x2ebae5a504d11cc51a5922082),(2,p 0x2ebae5a504511cc51a4922082),(3,p 0xbae5a5244f18c51638e1882),(1,p 0x172d4a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1304_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,3,0,0,0] [4] [] t1304 = true := by
  decide +kernel
def t1303 : CertTree := (.branch false t3932 [(1,t3933),(3,t3934),(5,t3935),(6,t3936),(7,t3937),(8,t3938),(9,t3939)])
theorem t1303_ok : checkTreeNode 12 85 5 [2,0,3,0,1,0,0,0,0,0,4] [] [] t1303 = true := by
  dsimp only [t1303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3932_ok,t3933_ok,t3934_ok,t3935_ok,t3936_ok,t3937_ok,t3938_ok,t3939_ok]
  decide +kernel
def t1302 : CertTree := (.dual 10000 [(323,p 0x172d6a2ebae890628d1883162882),(322,p 0x172d6a2ebaa890628d1883162082),(323,p 0x172d6a2eaa288e628b14830e1882),(645,p 0x172d6a2e9a278e628b14830e1882),(161,p 0x2e5ad45513cd18c50e1882),(161,p 0xb96b5113cd18c50e1882)] [])
theorem t1302_ok : checkTreeNode 12 85 5 [2,0,3,0,1,0,0,0,0,4,0] [] [] t1302 = true := by
  decide +kernel
def t1301 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t1301_ok : checkTreeNode 12 85 5 [2,0,3,0,1,0,0,0,4,0,0] [] [] t1301 = true := by
  decide +kernel
def t1300 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t1300_ok : checkTreeNode 12 85 5 [2,0,3,0,1,0,0,4,0,0,0] [] [] t1300 = true := by
  decide +kernel
def t1299 : CertTree := (.dual 10003 [(667,p 0x175d75cb41c990628f1883162882),(500,p 0x175d74c941c78e628b14830e1882),(166,p 0x175d744841c78e628b14830e1882),(167,p 0x2ebaa890838f1cc50e1882),(667,p 0x17294a0a1082),(833,p 0x2e5294)] [])
theorem t1299_ok : checkTreeNode 12 85 5 [2,0,3,0,1,0,4,0,0,0,0] [] [] t1299 = true := by
  decide +kernel
def t1298 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t1298_ok : checkTreeNode 12 85 5 [2,0,3,0,1,4,0,0,0,0,0] [] [] t1298 = true := by
  decide +kernel
def t1297 : CertTree := (.dual 48 [(2,p 0x175d75d74c8314398818c3162882),(1,p 0xbaebae9a2398a18c4122082),(2,p 0xbaebae8a2398a18c4122082),(3,p 0x5d75d144f18c50e1882),(1,p 0x2e5a9444f18c60a1082),(15,p 0x5ad6)] [])
theorem t1297_ok : checkTreeNode 12 85 5 [2,0,3,4,1,0,0,0,0,0,0] [] [] t1297 = true := by
  decide +kernel
def t1296 : CertTree := (.dual 9999 [(588,p 0x175d75d74c831478c41852082902),(294,p 0x175d75d544831468c41852082902),(147,p 0x5d75d144f1cc5162906),(368,p 0xbaeba279a318a),(221,p 0xbae9a279a318a),(735,p 0x2e5294),(2647,p 0x5ad6)] [])
theorem t1296_ok : checkTreeNode 12 85 5 [2,4,3,0,1,0,0,0,0,0,0] [] [] t1296 = true := by
  decide +kernel
def t1295 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f1883162882),(1,p 0x2ebaeba688e628d1483122082),(2,p 0x2ebaeba288e628d1083122082),(3,p 0xbaeba289e318a14840e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1295_ok : checkTreeNode 12 85 5 [2,0,3,0,1,0,0,0,0,0,0] [4] [] t1295 = true := by
  decide +kernel
def t321 : CertTree := (.dual 48 [(2,p 0x5d75d75d320c51e68a310b),(1,p 0x5d75d74d11cc51a5883109),(2,p 0x5d75d74511cc51a4883109),(3,p 0x5d75d144f18c5163863107),(1,p 0x2e5a9444f18c6084205),(15,p 0x16b583)] [])
theorem t321_ok : checkTreeNode 12 85 4 [0,2,0,0,1,0,0,0,0,0,0] [3] [] t321 = true := by
  decide +kernel
def t318 : CertTree := (.branch false t1313 [(1,t1314),(2,t1315),(3,t1316),(5,t1317),(6,t1318),(7,t1319),(9,t1320),(10,t1321)])
theorem t318_ok : checkTreeNode 12 85 4 [2,0,0,0,1,0,0,0,3,0,0] [] [] t318 = true := by
  dsimp only [t318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1313_ok,t1314_ok,t1315_ok,t1316_ok,t1317_ok,t1318_ok,t1319_ok,t1320_ok,t1321_ok]
  decide +kernel
def t317 : CertTree := (.branch false t1304 [(1,t1305),(2,t1306),(3,t1307),(5,t1308),(6,t1309),(8,t1310),(9,t1311),(10,t1312)])
theorem t317_ok : checkTreeNode 12 85 4 [2,0,0,0,1,0,0,3,0,0,0] [] [] t317 = true := by
  dsimp only [t317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1304_ok,t1305_ok,t1306_ok,t1307_ok,t1308_ok,t1309_ok,t1310_ok,t1311_ok,t1312_ok]
  decide +kernel
def t316 : CertTree := (.dual 10000 [(833,p 0x2ebaeb96839120c51e5962882),(834,p 0x2ebae890838f1cc51638e1882)] [])
theorem t316_ok : checkTreeNode 12 85 4 [2,0,0,0,1,0,3,0,0,0,0] [] [] t316 = true := by
  decide +kernel
def t315 : CertTree := (.dual 9998 [(294,p 0x2ebaebae51cc28e52279a3082),(294,p 0x2ebaebaa49cc24e51e69a3082),(294,p 0x2ebae9a239cc1ce51a38e1882),(294,p 0x2ebae99e39cc1ce51a38e1882),(883,p 0x5d74c842038a1082),(882,p 0x2e5294)] [])
theorem t315_ok : checkTreeNode 12 85 4 [2,0,0,0,1,3,0,0,0,0,0] [] [] t315 = true := by
  decide +kernel
def t314 : CertTree := (.dual 10002 [(531,p 0x2ebaebae99062873106962882),(439,p 0x2ebaeba688e62873106962882),(151,p 0x2ebaea9e68c628631048a1082),(19,p 0xbaeba679a318a18c40a1082),(15,p 0xbaeaa679a318a18c40a1082),(19,p 0xbaeaa279a318a18c40a1082),(351,p 0x175d544f18c60a1082),(195,p 0x2e5a9444f18c60a1082),(20,p 0xb96a50f18c60a1082),(317,p 0x2e5a941ce70a1082),(34,p 0x172d4a0a1082)] [])
theorem t314_ok : checkTreeNode 12 85 4 [2,0,0,3,1,0,0,0,0,0,0] [] [] t314 = true := by
  decide +kernel
def t313 : CertTree := (.branch false t1295 [(1,t1296),(3,t1297),(5,t1298),(6,t1299),(7,t1300),(8,t1301),(9,t1302),(10,t1303)])
theorem t313_ok : checkTreeNode 12 85 4 [2,0,3,0,1,0,0,0,0,0,0] [] [] t313 = true := by
  dsimp only [t313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1295_ok,t1296_ok,t1297_ok,t1298_ok,t1299_ok,t1300_ok,t1301_ok,t1302_ok,t1303_ok]
  decide +kernel
end Pure12L85
