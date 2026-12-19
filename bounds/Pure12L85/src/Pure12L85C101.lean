import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184581 : CertTree := (.conflictDup 6 8 8 10)
theorem t184581_ok : checkTreeNode 12 85 13 [5,1,10,0,4,0,3,12,8,7,2] [] [] t184581 = true := by
  decide +kernel
def t184580 : CertTree := (.conflictDup 5 7 8 10)
theorem t184580_ok : checkTreeNode 12 85 13 [5,1,10,0,4,12,3,0,8,7,2] [] [] t184580 = true := by
  decide +kernel
def t184579 : CertTree := (.conflictDup 0 3 3 5)
theorem t184579_ok : checkTreeNode 12 85 13 [5,1,10,12,4,0,3,0,8,7,2] [] [] t184579 = true := by
  decide +kernel
def t184578 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t184578_ok : checkTreeNode 12 85 13 [5,1,10,0,4,0,3,0,8,7,2] [12] [] t184578 = true := by
  decide +kernel
def t184577 : CertTree := (.dual 10003 [(146,p 0x2241483c718830c2),(631,p 0x1e39482c518820c2),(485,p 0x1e314824418820c2),(97,p 0x162948)] [])
theorem t184577_ok : checkTreeNode 12 85 13 [5,1,0,4,0,8,3,12,10,7,2] [] [] t184577 = true := by
  decide +kernel
def t184576 : CertTree := (.dual 10000 [(385,p 0xb968389418420a2c518820c2),(1153,p 0x4c941c420c24418820c2)] [])
theorem t184576_ok : checkTreeNode 12 85 13 [5,1,0,4,12,8,3,0,10,7,2] [] [] t184576 = true := by
  decide +kernel
def t184575 : CertTree := (.conflictDup 1 4 8 10)
theorem t184575_ok : checkTreeNode 12 85 13 [5,1,12,4,0,8,3,0,10,7,2] [] [] t184575 = true := by
  decide +kernel
def t184574 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184574_ok : checkTreeNode 12 85 13 [5,1,0,4,0,8,3,0,10,7,2] [12] [] t184574 = true := by
  decide +kernel
def t155125 : CertTree := (.conflictDup 3 5 6 8)
theorem t155125_ok : checkTreeNode 12 85 12 [5,1,0,10,4,0,3,11,8,7,2] [] [] t155125 = true := by
  decide +kernel
def t155124 : CertTree := (.conflictDup 4 6 8 10)
theorem t155124_ok : checkTreeNode 12 85 12 [5,1,0,10,4,11,3,0,8,7,2] [] [] t155124 = true := by
  decide +kernel
def t155123 : CertTree := (.conflictDup 0 3 8 11)
theorem t155123_ok : checkTreeNode 12 85 12 [5,1,11,10,4,0,3,0,8,7,2] [] [] t155123 = true := by
  decide +kernel
def t155122 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155122_ok : checkTreeNode 12 85 12 [5,1,0,10,4,0,3,0,8,7,2] [11] [] t155122 = true := by
  decide +kernel
def t155121 : CertTree := (.branch false t184578 [(3,t184579),(5,t184580),(7,t184581)])
theorem t155121_ok : checkTreeNode 12 85 12 [5,1,10,0,4,0,3,0,8,7,2] [] [] t155121 = true := by
  dsimp only [t155121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184578_ok,t184579_ok,t184580_ok,t184581_ok]
  decide +kernel
def t155120 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155120_ok : checkTreeNode 12 85 12 [5,1,0,9,4,0,3,11,7,8,2] [] [] t155120 = true := by
  decide +kernel
def t155119 : CertTree := (.conflictDup 4 6 8 10)
theorem t155119_ok : checkTreeNode 12 85 12 [5,1,0,9,4,11,3,0,7,8,2] [] [] t155119 = true := by
  decide +kernel
def t155118 : CertTree := (.conflictDup 0 3 8 11)
theorem t155118_ok : checkTreeNode 12 85 12 [5,1,11,9,4,0,3,0,7,8,2] [] [] t155118 = true := by
  decide +kernel
def t155117 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155117_ok : checkTreeNode 12 85 12 [5,1,0,9,4,0,3,0,7,8,2] [11] [] t155117 = true := by
  decide +kernel
def t155116 : CertTree := (.dual 10 [(1,p 0x2239482c518820c2),(1,p 0x14a50e18c4)] [])
theorem t155116_ok : checkTreeNode 12 85 12 [5,1,0,4,0,10,3,11,8,7,2] [] [] t155116 = true := by
  decide +kernel
def t155115 : CertTree := (.conflictDup 3 5 8 10)
theorem t155115_ok : checkTreeNode 12 85 12 [5,1,0,4,11,10,3,0,8,7,2] [] [] t155115 = true := by
  decide +kernel
def t155114 : CertTree := (.conflictDup 0 3 8 11)
theorem t155114_ok : checkTreeNode 12 85 12 [5,1,11,4,0,10,3,0,8,7,2] [] [] t155114 = true := by
  decide +kernel
def t155113 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155113_ok : checkTreeNode 12 85 12 [5,1,0,4,0,10,3,0,8,7,2] [11] [] t155113 = true := by
  decide +kernel
def t155112 : CertTree := (.branch false t184574 [(2,t184575),(4,t184576),(7,t184577)])
theorem t155112_ok : checkTreeNode 12 85 12 [5,1,0,4,0,8,3,0,10,7,2] [] [] t155112 = true := by
  dsimp only [t155112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184574_ok,t184575_ok,t184576_ok,t184577_ok]
  decide +kernel
def t115077 : CertTree := (.dual 10002 [(714,p 0x990628f2c518820c2),(715,p 0x88e628b24418820c2)] [])
theorem t115077_ok : checkTreeNode 12 85 11 [5,1,0,0,4,0,3,10,8,7,2] [] [] t115077 = true := by
  decide +kernel
def t115076 : CertTree := (.conflictDup 4 7 8 11)
theorem t115076_ok : checkTreeNode 12 85 11 [5,1,0,0,4,10,3,0,8,7,2] [] [] t115076 = true := by
  decide +kernel
def t115075 : CertTree := (.branch false t155122 [(2,t155123),(5,t155124),(7,t155125)])
theorem t115075_ok : checkTreeNode 12 85 11 [5,1,0,10,4,0,3,0,8,7,2] [] [] t115075 = true := by
  dsimp only [t115075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155122_ok,t155123_ok,t155124_ok,t155125_ok]
  decide +kernel
def t115074 : CertTree := (.advance 1 3 t155121)
theorem t115074_ok : checkTreeNode 12 85 11 [5,1,10,0,4,0,3,0,8,7,2] [] [] t115074 = true := by
  dsimp only [t115074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155121_ok]
  decide +kernel
def t115073 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t115073_ok : checkTreeNode 12 85 11 [5,1,0,0,4,0,3,0,8,7,2] [10] [] t115073 = true := by
  decide +kernel
def t115072 : CertTree := (.branch false t155117 [(2,t155118),(5,t155119),(7,t155120)])
theorem t115072_ok : checkTreeNode 12 85 11 [5,1,0,9,4,0,3,0,7,8,2] [] [] t115072 = true := by
  dsimp only [t115072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155117_ok,t155118_ok,t155119_ok,t155120_ok]
  decide +kernel
def t115071 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t115071_ok : checkTreeNode 12 85 11 [5,1,0,4,0,0,3,10,8,7,2] [] [] t115071 = true := by
  decide +kernel
def t115070 : CertTree := (.branch false t155113 [(2,t155114),(4,t155115),(7,t155116)])
theorem t115070_ok : checkTreeNode 12 85 11 [5,1,0,4,0,10,3,0,8,7,2] [] [] t115070 = true := by
  dsimp only [t115070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155113_ok,t155114_ok,t155115_ok,t155116_ok]
  decide +kernel
def t115069 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t115069_ok : checkTreeNode 12 85 11 [5,1,0,4,10,0,3,0,8,7,2] [] [] t115069 = true := by
  decide +kernel
def t115068 : CertTree := (.conflictDup 1 4 8 10)
theorem t115068_ok : checkTreeNode 12 85 11 [5,1,10,4,0,0,3,0,8,7,2] [] [] t115068 = true := by
  decide +kernel
def t115067 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t115067_ok : checkTreeNode 12 85 11 [5,1,0,4,0,0,3,0,8,7,2] [10] [] t115067 = true := by
  decide +kernel
def t115066 : CertTree := (.advance 5 7 t155112)
theorem t115066_ok : checkTreeNode 12 85 11 [5,1,0,4,0,8,3,0,10,7,2] [] [] t115066 = true := by
  dsimp only [t115066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155112_ok]
  decide +kernel
def t115065 : CertTree := (.dual 9998 [(149,p 0x5cb4a05a4e2d262241483c718828c2),(448,p 0x5cb4a05a4e25262239482c518820c2),(746,p 0x2e4a5025271e314824418820c2)] [])
theorem t115065_ok : checkTreeNode 12 85 11 [5,1,0,4,0,8,3,10,0,7,2] [] [] t115065 = true := by
  decide +kernel
def t115064 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t115064_ok : checkTreeNode 12 85 11 [5,1,0,4,10,8,3,0,0,7,2] [] [] t115064 = true := by
  decide +kernel
def t115063 : CertTree := (.conflictDup 1 3 5 7)
theorem t115063_ok : checkTreeNode 12 85 11 [5,1,10,4,0,8,3,0,0,7,2] [] [] t115063 = true := by
  decide +kernel
def t115062 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115062_ok : checkTreeNode 12 85 11 [5,1,0,4,0,8,3,0,0,7,2] [10] [] t115062 = true := by
  decide +kernel
def t75844 : CertTree := (.branch false t115073 [(2,t115074),(3,t115075),(5,t115076),(7,t115077)])
theorem t75844_ok : checkTreeNode 12 85 10 [5,1,0,0,4,0,3,0,8,7,2] [] [] t75844 = true := by
  dsimp only [t75844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115073_ok,t115074_ok,t115075_ok,t115076_ok,t115077_ok]
  decide +kernel
def t75843 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75843_ok : checkTreeNode 12 85 10 [5,1,0,0,4,0,3,9,7,8,2] [] [] t75843 = true := by
  decide +kernel
def t75842 : CertTree := (.dual 9999 [(769,p 0x172d0710830f2c518820c2),(769,p 0x890838b1c318818c2),(770,p 0x44841c58e18c4)] [])
theorem t75842_ok : checkTreeNode 12 85 10 [5,1,0,0,4,9,3,0,7,8,2] [] [] t75842 = true := by
  decide +kernel
def t75841 : CertTree := (.advance 9 11 t115072)
theorem t75841_ok : checkTreeNode 12 85 10 [5,1,0,9,4,0,3,0,7,8,2] [] [] t75841 = true := by
  dsimp only [t75841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115072_ok]
  decide +kernel
def t75840 : CertTree := (.conflictDup 1 3 9 11)
theorem t75840_ok : checkTreeNode 12 85 10 [5,1,9,0,4,0,3,0,7,8,2] [] [] t75840 = true := by
  decide +kernel
def t75839 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75839_ok : checkTreeNode 12 85 10 [5,1,0,0,4,0,3,0,7,8,2] [9] [] t75839 = true := by
  decide +kernel
def t75838 : CertTree := (.branch false t115067 [(2,t115068),(4,t115069),(5,t115070),(7,t115071)])
theorem t75838_ok : checkTreeNode 12 85 10 [5,1,0,4,0,0,3,0,8,7,2] [] [] t75838 = true := by
  dsimp only [t75838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115067_ok,t115068_ok,t115069_ok,t115070_ok,t115071_ok]
  decide +kernel
def t75837 : CertTree := (.branch false t115062 [(2,t115063),(4,t115064),(7,t115065),(8,t115066)])
theorem t75837_ok : checkTreeNode 12 85 10 [5,1,0,4,0,8,3,0,0,7,2] [] [] t75837 = true := by
  dsimp only [t75837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115062_ok,t115063_ok,t115064_ok,t115065_ok,t115066_ok]
  decide +kernel
def t40889 : CertTree := (.advance 9 11 t75844)
theorem t40889_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,3,0,8,7,2] [] [] t40889 = true := by
  dsimp only [t40889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75844_ok]
  decide +kernel
def t40888 : CertTree := (.dual 20 [(2,p 0xb96940b49c990628f2c518828c2),(1,p 0xd18c50e18c4)] [])
theorem t40888_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,3,8,0,7,2] [] [] t40888 = true := by
  decide +kernel
def t40887 : CertTree := (.dual 10000 [(106,p 0xbae5a0e2d0616829144718838c2),(639,p 0xbae5a0e210610828f2c518828c2),(851,p 0x2e890838b1c318818c2),(106,p 0x4a52)] [])
theorem t40887_ok : checkTreeNode 12 85 9 [5,1,0,0,4,8,3,0,0,7,2] [] [] t40887 = true := by
  decide +kernel
def t40886 : CertTree := (.dual 20 [(2,p 0xbae520e44831439882c518828c2),(1,p 0x2e890838f1cc50e18c4),(1,p 0x4a52)] [])
theorem t40886_ok : checkTreeNode 12 85 9 [5,1,0,8,4,0,3,0,0,7,2] [] [] t40886 = true := by
  decide +kernel
def t40885 : CertTree := (.conflictDup 1 3 9 11)
theorem t40885_ok : checkTreeNode 12 85 9 [5,1,8,0,4,0,3,0,0,7,2] [] [] t40885 = true := by
  decide +kernel
def t40884 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t40884_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,3,0,0,7,2] [8] [] t40884 = true := by
  decide +kernel
def t40883 : CertTree := (.branch false t75839 [(2,t75840),(3,t75841),(5,t75842),(7,t75843)])
theorem t40883_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,3,0,7,8,2] [] [] t40883 = true := by
  dsimp only [t40883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75839_ok,t75840_ok,t75841_ok,t75842_ok,t75843_ok]
  decide +kernel
def t40882 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40882_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,3,8,7,0,2] [] [] t40882 = true := by
  decide +kernel
def t40881 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t40881_ok : checkTreeNode 12 85 9 [5,1,0,0,4,8,3,0,7,0,2] [] [] t40881 = true := by
  decide +kernel
def t40880 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t40880_ok : checkTreeNode 12 85 9 [5,1,0,8,4,0,3,0,7,0,2] [] [] t40880 = true := by
  decide +kernel
def t40879 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t40879_ok : checkTreeNode 12 85 9 [5,1,8,0,4,0,3,0,7,0,2] [] [] t40879 = true := by
  decide +kernel
def t40878 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40878_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,3,0,7,0,2] [8] [] t40878 = true := by
  decide +kernel
def t40877 : CertTree := (.advance 9 11 t75838)
theorem t40877_ok : checkTreeNode 12 85 9 [5,1,0,4,0,0,3,0,8,7,2] [] [] t40877 = true := by
  dsimp only [t40877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75838_ok]
  decide +kernel
def t40876 : CertTree := (.dual 10001 [(333,p 0xb96940b49c9a239482c518828c2),(334,p 0xb96940b49c9a239482c518820c2),(333,p 0xb96940b49c8a239482c518820c2),(333,p 0x25291e294a1c318818c2),(334,p 0xf14a50e18c4)] [])
theorem t40876_ok : checkTreeNode 12 85 9 [5,1,0,4,0,0,3,8,0,7,2] [] [] t40876 = true := by
  decide +kernel
def t40875 : CertTree := (.advance 9 11 t75837)
theorem t40875_ok : checkTreeNode 12 85 9 [5,1,0,4,0,8,3,0,0,7,2] [] [] t40875 = true := by
  dsimp only [t40875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75837_ok]
  decide +kernel
def t40874 : CertTree := (.dual 9997 [(588,p 0xbae5a0e4c831439882c518828c2),(588,p 0xbaa4a0e44731439882c518820c2),(589,p 0x94a4318c)] [])
theorem t40874_ok : checkTreeNode 12 85 9 [5,1,0,4,8,0,3,0,0,7,2] [] [] t40874 = true := by
  decide +kernel
def t40873 : CertTree := (.conflictDup 1 3 9 11)
theorem t40873_ok : checkTreeNode 12 85 9 [5,1,8,4,0,0,3,0,0,7,2] [] [] t40873 = true := by
  decide +kernel
def t40872 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t40872_ok : checkTreeNode 12 85 9 [5,1,0,4,0,0,3,0,0,7,2] [8] [] t40872 = true := by
  decide +kernel
def t20089 : CertTree := (.branch false t40884 [(2,t40885),(3,t40886),(5,t40887),(7,t40888),(8,t40889)])
theorem t20089_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,3,0,0,7,2] [] [] t20089 = true := by
  dsimp only [t20089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40884_ok,t40885_ok,t40886_ok,t40887_ok,t40888_ok,t40889_ok]
  decide +kernel
def t20088 : CertTree := (.branch false t40878 [(2,t40879),(3,t40880),(5,t40881),(7,t40882),(9,t40883)])
theorem t20088_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,3,0,7,0,2] [] [] t20088 = true := by
  dsimp only [t20088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40878_ok,t40879_ok,t40880_ok,t40881_ok,t40882_ok,t40883_ok]
  decide +kernel
def t20087 : CertTree := (.dual 9999 [(952,p 0x2eb96940b49c990628f2c518828c2),(159,p 0x5c94a488e62891c318818c2),(318,p 0x1725290e63091c318818c2)] [])
theorem t20087_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,3,7,0,0,2] [] [] t20087 = true := by
  decide +kernel
def t20086 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t20086_ok : checkTreeNode 12 85 8 [5,1,0,0,4,7,3,0,0,0,2] [] [] t20086 = true := by
  decide +kernel
def t20085 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t20085_ok : checkTreeNode 12 85 8 [5,1,0,7,4,0,3,0,0,0,2] [] [] t20085 = true := by
  decide +kernel
def t20084 : CertTree := (.dual 9999 [(526,p 0x2ebae5a0e44831478a41852082902),(527,p 0x175d325071e398a2c420c2104),(526,p 0x175d321071e398a2c420c2104),(526,p 0x2e9a2420e3c63142108),(527,p 0x5294)] [])
theorem t20084_ok : checkTreeNode 12 85 8 [5,1,7,0,4,0,3,0,0,0,2] [] [] t20084 = true := by
  decide +kernel
def t20083 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t20083_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,3,0,0,0,2] [7] [] t20083 = true := by
  decide +kernel
def t20082 : CertTree := (.branch false t40872 [(2,t40873),(4,t40874),(5,t40875),(7,t40876),(8,t40877)])
theorem t20082_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,3,0,0,7,2] [] [] t20082 = true := by
  dsimp only [t20082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40872_ok,t40873_ok,t40874_ok,t40875_ok,t40876_ok,t40877_ok]
  decide +kernel
def t20081 : CertTree := (.dual 10000 [(667,p 0x2e5a925cb41c99e39482c518828c2),(666,p 0x2e5a924c941c89e394824418820c2)] [])
theorem t20081_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,3,0,7,0,2] [] [] t20081 = true := by
  decide +kernel
def t20080 : CertTree := (.dual 20 [(2,p 0x2eb96940b49c9a239482c518828c2),(1,p 0x5a941cc60e18c4)] [])
theorem t20080_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,3,7,0,0,2] [] [] t20080 = true := by
  decide +kernel
def t20079 : CertTree := (.dual 10002 [(333,p 0x2ebae5a0e25061e394824418820c2),(1334,p 0x2eba64a0e21061e394824418820c2)] [])
theorem t20079_ok : checkTreeNode 12 85 8 [5,1,0,4,0,7,3,0,0,0,2] [] [] t20079 = true := by
  decide +kernel
def t20078 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t20078_ok : checkTreeNode 12 85 8 [5,1,0,4,7,0,3,0,0,0,2] [] [] t20078 = true := by
  decide +kernel
def t20077 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t20077_ok : checkTreeNode 12 85 8 [5,1,7,4,0,0,3,0,0,0,2] [] [] t20077 = true := by
  decide +kernel
def t20076 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20076_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,3,0,0,0,2] [7] [] t20076 = true := by
  decide +kernel
def t9147 : CertTree := (.branch false t20083 [(2,t20084),(3,t20085),(5,t20086),(7,t20087),(8,t20088),(9,t20089)])
theorem t9147_ok : checkTreeNode 12 85 7 [5,1,0,0,4,0,3,0,0,0,2] [] [] t9147 = true := by
  dsimp only [t9147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20083_ok,t20084_ok,t20085_ok,t20086_ok,t20087_ok,t20088_ok,t20089_ok]
  decide +kernel
def t9146 : CertTree := (.branch false t20076 [(2,t20077),(4,t20078),(5,t20079),(7,t20080),(8,t20081),(9,t20082)])
theorem t9146_ok : checkTreeNode 12 85 7 [5,1,0,4,0,0,3,0,0,0,2] [] [] t9146 = true := by
  dsimp only [t9146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20076_ok,t20077_ok,t20078_ok,t20079_ok,t20080_ok,t20081_ok,t20082_ok]
  decide +kernel
def t3542 : CertTree := (.dual 10000 [(286,p 0x2eb96839320c51e58a310b),(285,p 0x2eb94839120c51e58a310b),(286,p 0x2eb94839120c51e58a3109),(286,p 0x2e890838f1cc5163863107),(571,p 0x2e890838f18c5163863107),(1715,p 0x5)] [])
theorem t3542_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,3,0,0,5,2] [] [] t3542 = true := by
  decide +kernel
def t3541 : CertTree := (.dual 10003 [(252,p 0x5cb524b96839320c51e68a310b),(503,p 0x5cb524b9683911cc51e58a310b),(31,p 0x5cb524b92838f1cc51e58a310b),(786,p 0x5cb524990838f1cc5163863107),(158,p 0x172d4910840f1cc5163863105)] [])
theorem t3541_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,3,0,5,0,2] [] [] t3541 = true := by
  decide +kernel
def t3540 : CertTree := (.dual 10001 [(789,p 0x5d72d2816939320c51e68a310b),(220,p 0x5d72d2816939120c51658a3107),(131,p 0x2e4a524483143863107)] [])
theorem t3540_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,3,5,0,0,2] [] [] t3540 = true := by
  decide +kernel
def t3539 : CertTree := (.dual 10006 [(148,p 0x5d75cb41c5a0c29052678e310f),(25,p 0x5d75cb41c5a0c21052278e310f),(378,p 0x5d75cb41c5a0c21051e68c3109),(238,p 0x2eba2420e2106164883107),(345,p 0x2eaa2420e2106124883107),(238,p 0x175512107123863107),(534,p 0x172929084205),(3747,p 0x3)] [])
theorem t3539_ok : checkTreeNode 12 85 6 [0,1,0,0,4,5,3,0,0,0,2] [] [] t3539 = true := by
  decide +kernel
def t3538 : CertTree := (.dual 10002 [(213,p 0x5d75cb41c98e628731058a310b),(425,p 0x5d75cb41c88e628731058a310b),(213,p 0x5d75cb41c88e628731058a3109),(426,p 0x5d74c941c88e62873104883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3538_ok : checkTreeNode 12 85 6 [0,1,0,5,4,0,3,0,0,0,2] [] [] t3538 = true := by
  decide +kernel
def t3537 : CertTree := (.dual 10000 [(106,p 0x5d75cb41cb96629120830e410f),(639,p 0x5d75cb41c890628f14830a410b),(851,p 0xbae890838f18c50a4207),(106,p 0xb929485),(3298,p 0x3)] [])
theorem t3537_ok : checkTreeNode 12 85 6 [0,1,5,0,4,0,3,0,0,0,2] [] [] t3537 = true := by
  decide +kernel
def t3536 : CertTree := (.advance 0 2 t9147)
theorem t3536_ok : checkTreeNode 12 85 6 [5,1,0,0,4,0,3,0,0,0,2] [] [] t3536 = true := by
  dsimp only [t3536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9147_ok]
  decide +kernel
def t3535 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e68a310b),(1,p 0xbaeb9283911cc51a5883109),(2,p 0xbaeb9083911cc51a4883109),(3,p 0xbae890838f18c5163863107),(1,p 0xb528421018c6084205),(15,p 0x3)] [])
theorem t3535_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,3,0,0,0,2] [5] [] t3535 = true := by
  decide +kernel
def t3534 : CertTree := (.dual 10000 [(577,p 0x2eb9683933c729058a3109),(385,p 0x2ea9283913c729058a3109),(384,p 0x2e99283913c72904883109),(2308,p 0x5)] [])
theorem t3534_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,3,0,0,5,2] [] [] t3534 = true := by
  decide +kernel
def t3533 : CertTree := (.dual 10002 [(213,p 0x5cb524b9683933c729058a310b),(425,p 0x5cb524b9683913c729058a310b),(213,p 0x5cb524b9683913c729058a3109),(426,p 0x5cb52499283913c72904883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3533_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,3,0,5,0,2] [] [] t3533 = true := by
  decide +kernel
def t3532 : CertTree := (.dual 9999 [(109,p 0x5d72d2816939544729068a310b),(656,p 0x5d72d2816939344729068a310b),(109,p 0x5d72d281693934462905883109),(55,p 0x5d72d281293913c62905883109),(109,p 0x175cb4a04a4e4472944883109),(164,p 0x5a944452943863107),(4590,p 0x3)] [])
theorem t3532_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,3,5,0,0,2] [] [] t3532 = true := by
  decide +kernel
def t3531 : CertTree := (.dual 10001 [(247,p 0x5d75cb41c5a0c44829078e310f),(185,p 0x5d75cb41c4a0c44729068a310b),(741,p 0x5d75c841c420c3c62904883109),(62,p 0x5d321080a5285),(679,p 0xb929485),(61,p 0x16a505)] [])
theorem t3531_ok : checkTreeNode 12 85 6 [0,1,0,4,0,5,3,0,0,0,2] [] [] t3531 = true := by
  decide +kernel
def t3530 : CertTree := (.dual 10002 [(213,p 0x5d75cb41c98e628731058a310b),(425,p 0x5d75cb41c88e628731058a310b),(213,p 0x5d75cb41c88e628731058a3109),(426,p 0x5d74c941c88e62873104883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3530_ok : checkTreeNode 12 85 6 [0,1,0,4,5,0,3,0,0,0,2] [] [] t3530 = true := by
  decide +kernel
def t3529 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394818a30a510b),(1,p 0x2ebae4a0e44f18a40a5189),(2,p 0x175d721072278c5209),(3,p 0x175d121071e68a5207),(1,p 0x16a50842068a5285),(15,p 0x3)] [])
theorem t3529_ok : checkTreeNode 12 85 6 [0,1,5,4,0,0,3,0,0,0,2] [] [] t3529 = true := by
  decide +kernel
def t3528 : CertTree := (.advance 0 2 t9146)
theorem t3528_ok : checkTreeNode 12 85 6 [5,1,0,4,0,0,3,0,0,0,2] [] [] t3528 = true := by
  dsimp only [t3528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9146_ok]
  decide +kernel
def t3527 : CertTree := (.dual 48 [(2,p 0xbaeb96839344729068a310b),(1,p 0xbaeb9283913c62905883109),(2,p 0xbaeb9083913c62904883109),(3,p 0xbae890838f3452903863107),(1,p 0x16a50842068a5285),(15,p 0x3)] [])
theorem t3527_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,3,0,0,0,2] [5] [] t3527 = true := by
  decide +kernel
def t1076 : CertTree := (.dual 10001 [(412,p 0xbae5a502d272689e68a310b),(588,p 0xbae5a502d272689a58a3109),(59,p 0x2d4a225923863107),(176,p 0x2d4a1e5923863107),(59,p 0x2d4a1e5923863105),(177,p 0x2d4a1a5923863105),(294,p 0x2d4a1a5884205),(59,p 0x2d4a0c6305),(176,p 0x16a505)] [])
theorem t1076_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,4,0,0,2] [] [] t1076 = true := by
  decide +kernel
def t1075 : CertTree := (.dual 10001 [(1786,p 0xbae992838841879a4883107),(357,p 0xbae89083884187923863107),(714,p 0x2d4a084205)] [])
theorem t1075_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,3,0,0,0,2] [] [] t1075 = true := by
  decide +kernel
def t1074 : CertTree := (.branch false t3535 [(0,t3536),(2,t3537),(3,t3538),(5,t3539),(7,t3540),(8,t3541),(9,t3542)])
theorem t1074_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,3,0,0,0,2] [] [] t1074 = true := by
  dsimp only [t1074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3535_ok,t3536_ok,t3537_ok,t3538_ok,t3539_ok,t3540_ok,t3541_ok,t3542_ok]
  decide +kernel
def t1073 : CertTree := (.branch false t3527 [(0,t3528),(2,t3529),(4,t3530),(5,t3531),(7,t3532),(8,t3533),(9,t3534)])
theorem t1073_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,3,0,0,0,2] [] [] t1073 = true := by
  dsimp only [t1073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3527_ok,t3528_ok,t3529_ok,t3530_ok,t3531_ok,t3532_ok,t3533_ok,t3534_ok]
  decide +kernel
end Pure12L85
