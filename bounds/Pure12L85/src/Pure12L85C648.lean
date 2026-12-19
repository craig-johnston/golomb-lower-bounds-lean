import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198760 : CertTree := (.conflictDup 5 7 8 11)
theorem t198760_ok : checkTreeNode 12 85 14 [2,1,8,0,5,13,7,12,6,10,4] [] [] t198760 = true := by
  decide +kernel
def t198759 : CertTree := (.conflictDup 3 5 7 9)
theorem t198759_ok : checkTreeNode 12 85 14 [2,1,8,13,5,0,7,12,6,10,4] [] [] t198759 = true := by
  decide +kernel
def t198758 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198758_ok : checkTreeNode 12 85 14 [2,1,8,0,5,0,7,12,6,10,4] [13] [] t198758 = true := by
  decide +kernel
def t198757 : CertTree := (.conflictDup 6 8 8 11)
theorem t198757_ok : checkTreeNode 12 85 14 [2,1,8,0,5,12,7,13,6,10,4] [] [] t198757 = true := by
  decide +kernel
def t198756 : CertTree := (.conflictDup 0 4 4 7)
theorem t198756_ok : checkTreeNode 12 85 14 [2,1,8,13,5,12,7,0,6,10,4] [] [] t198756 = true := by
  decide +kernel
def t198755 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t198755_ok : checkTreeNode 12 85 14 [2,1,8,0,5,12,7,0,6,10,4] [13] [] t198755 = true := by
  decide +kernel
def t180265 : CertTree := (.conflictDup 4 6 8 11)
theorem t180265_ok : checkTreeNode 12 85 13 [2,1,0,9,5,12,8,10,6,7,4] [] [] t180265 = true := by
  decide +kernel
def t180264 : CertTree := (.conflictDup 1 3 8 10)
theorem t180264_ok : checkTreeNode 12 85 13 [2,1,12,9,5,0,8,10,6,7,4] [] [] t180264 = true := by
  decide +kernel
def t180263 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180263_ok : checkTreeNode 12 85 13 [2,1,0,9,5,0,8,10,6,7,4] [12] [] t180263 = true := by
  decide +kernel
def t180262 : CertTree := (.conflictDup 5 7 7 9)
theorem t180262_ok : checkTreeNode 12 85 13 [2,1,0,9,5,10,8,12,6,7,4] [] [] t180262 = true := by
  decide +kernel
def t180261 : CertTree := (.conflictDup 1 3 8 10)
theorem t180261_ok : checkTreeNode 12 85 13 [2,1,12,9,5,10,8,0,6,7,4] [] [] t180261 = true := by
  decide +kernel
def t180260 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180260_ok : checkTreeNode 12 85 13 [2,1,0,9,5,10,8,0,6,7,4] [12] [] t180260 = true := by
  decide +kernel
def t180259 : CertTree := (.branch false t198758 [(3,t198759),(5,t198760)])
theorem t180259_ok : checkTreeNode 12 85 13 [2,1,8,0,5,0,7,12,6,10,4] [] [] t180259 = true := by
  dsimp only [t180259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198758_ok,t198759_ok,t198760_ok]
  decide +kernel
def t180258 : CertTree := (.branch false t198755 [(3,t198756),(7,t198757)])
theorem t180258_ok : checkTreeNode 12 85 13 [2,1,8,0,5,12,7,0,6,10,4] [] [] t180258 = true := by
  dsimp only [t180258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198755_ok,t198756_ok,t198757_ok]
  decide +kernel
def t180257 : CertTree := (.conflictDup 2 4 8 11)
theorem t180257_ok : checkTreeNode 12 85 13 [2,1,8,12,5,0,7,0,6,10,4] [] [] t180257 = true := by
  decide +kernel
def t180256 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t180256_ok : checkTreeNode 12 85 13 [2,1,8,0,5,0,7,0,6,10,4] [12] [] t180256 = true := by
  decide +kernel
def t180255 : CertTree := (.conflictDup 4 7 8 11)
theorem t180255_ok : checkTreeNode 12 85 13 [2,1,8,0,5,10,7,0,6,12,4] [] [] t180255 = true := by
  decide +kernel
def t180254 : CertTree := (.dual 9999 [(769,p 0x172d4916a40a51c78c41862083102),(4616,p 0x5294)] [])
theorem t180254_ok : checkTreeNode 12 85 13 [2,1,8,0,5,10,7,12,6,0,4] [] [] t180254 = true := by
  decide +kernel
def t180253 : CertTree := (.conflictDup 3 5 5 7)
theorem t180253_ok : checkTreeNode 12 85 13 [2,1,8,12,5,10,7,0,6,0,4] [] [] t180253 = true := by
  decide +kernel
def t180252 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t180252_ok : checkTreeNode 12 85 13 [2,1,8,0,5,10,7,0,6,0,4] [12] [] t180252 = true := by
  decide +kernel
def t148549 : CertTree := (.branch false t180263 [(2,t180264),(5,t180265)])
theorem t148549_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,8,10,6,7,4] [] [] t148549 = true := by
  dsimp only [t148549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180263_ok,t180264_ok,t180265_ok]
  decide +kernel
def t148548 : CertTree := (.branch false t180260 [(2,t180261),(7,t180262)])
theorem t148548_ok : checkTreeNode 12 85 12 [2,1,0,9,5,10,8,0,6,7,4] [] [] t148548 = true := by
  dsimp only [t148548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180260_ok,t180261_ok,t180262_ok]
  decide +kernel
def t148547 : CertTree := (.branch false t180256 [(3,t180257),(5,t180258),(7,t180259)])
theorem t148547_ok : checkTreeNode 12 85 12 [2,1,8,0,5,0,7,0,6,10,4] [] [] t148547 = true := by
  dsimp only [t148547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180256_ok,t180257_ok,t180258_ok,t180259_ok]
  decide +kernel
def t148546 : CertTree := (.branch false t180252 [(3,t180253),(7,t180254),(9,t180255)])
theorem t148546_ok : checkTreeNode 12 85 12 [2,1,8,0,5,10,7,0,6,0,4] [] [] t148546 = true := by
  dsimp only [t148546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180252_ok,t180253_ok,t180254_ok,t180255_ok]
  decide +kernel
def t109055 : CertTree := (.advance 9 11 t148549)
theorem t109055_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,8,10,6,7,4] [] [] t109055 = true := by
  dsimp only [t109055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148549_ok]
  decide +kernel
def t109054 : CertTree := (.advance 9 11 t148548)
theorem t109054_ok : checkTreeNode 12 85 11 [2,1,0,9,5,10,8,0,6,7,4] [] [] t109054 = true := by
  dsimp only [t109054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148548_ok]
  decide +kernel
def t109053 : CertTree := (.conflictDup 1 3 9 11)
theorem t109053_ok : checkTreeNode 12 85 11 [2,1,10,9,5,0,8,0,6,7,4] [] [] t109053 = true := by
  decide +kernel
def t109052 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109052_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,8,0,6,7,4] [10] [] t109052 = true := by
  decide +kernel
def t109051 : CertTree := (.conflictDup 3 5 9 11)
theorem t109051_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,7,0,6,10,4] [] [] t109051 = true := by
  decide +kernel
def t109050 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109050_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,7,10,6,0,4] [] [] t109050 = true := by
  decide +kernel
def t109049 : CertTree := (.conflictDup 1 4 4 7)
theorem t109049_ok : checkTreeNode 12 85 11 [2,1,10,9,5,8,7,0,6,0,4] [] [] t109049 = true := by
  decide +kernel
def t109048 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109048_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,7,0,6,0,4] [10] [] t109048 = true := by
  decide +kernel
def t109047 : CertTree := (.conflictDup 4 6 9 11)
theorem t109047_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,7,0,6,10,4] [] [] t109047 = true := by
  decide +kernel
def t109046 : CertTree := (.conflictDup 5 7 7 9)
theorem t109046_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,7,10,6,0,4] [] [] t109046 = true := by
  decide +kernel
def t109045 : CertTree := (.conflictDup 0 4 4 7)
theorem t109045_ok : checkTreeNode 12 85 11 [2,1,10,8,5,9,7,0,6,0,4] [] [] t109045 = true := by
  decide +kernel
def t109044 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109044_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,7,0,6,0,4] [10] [] t109044 = true := by
  decide +kernel
def t109043 : CertTree := (.advance 0 3 t148547)
theorem t109043_ok : checkTreeNode 12 85 11 [2,1,8,0,5,0,7,0,6,10,4] [] [] t109043 = true := by
  dsimp only [t109043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148547_ok]
  decide +kernel
def t109042 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t109042_ok : checkTreeNode 12 85 11 [2,1,8,0,5,0,7,10,6,0,4] [] [] t109042 = true := by
  decide +kernel
def t109041 : CertTree := (.advance 0 3 t148546)
theorem t109041_ok : checkTreeNode 12 85 11 [2,1,8,0,5,10,7,0,6,0,4] [] [] t109041 = true := by
  dsimp only [t109041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148546_ok]
  decide +kernel
def t109040 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t109040_ok : checkTreeNode 12 85 11 [2,1,8,10,5,0,7,0,6,0,4] [] [] t109040 = true := by
  decide +kernel
def t109039 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t109039_ok : checkTreeNode 12 85 11 [2,1,8,0,5,0,7,0,6,0,4] [10] [] t109039 = true := by
  decide +kernel
def t109038 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t109038_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,10,8,6,9,4] [] [] t109038 = true := by
  decide +kernel
def t109037 : CertTree := (.conflictDup 3 5 8 10)
theorem t109037_ok : checkTreeNode 12 85 11 [2,1,0,10,5,7,0,8,6,9,4] [] [] t109037 = true := by
  decide +kernel
def t109036 : CertTree := (.conflictDup 0 3 9 11)
theorem t109036_ok : checkTreeNode 12 85 11 [2,1,10,0,5,7,0,8,6,9,4] [] [] t109036 = true := by
  decide +kernel
def t109035 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109035_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,0,8,6,9,4] [10] [] t109035 = true := by
  decide +kernel
def t109034 : CertTree := (.conflictDup 3 5 9 11)
theorem t109034_ok : checkTreeNode 12 85 11 [2,1,0,9,5,7,8,0,6,10,4] [] [] t109034 = true := by
  decide +kernel
def t109033 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109033_ok : checkTreeNode 12 85 11 [2,1,0,9,5,7,8,10,6,0,4] [] [] t109033 = true := by
  decide +kernel
def t109032 : CertTree := (.conflictDup 1 4 4 7)
theorem t109032_ok : checkTreeNode 12 85 11 [2,1,10,9,5,7,8,0,6,0,4] [] [] t109032 = true := by
  decide +kernel
def t109031 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109031_ok : checkTreeNode 12 85 11 [2,1,0,9,5,7,8,0,6,0,4] [10] [] t109031 = true := by
  decide +kernel
def t109030 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t109030_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,10,8,6,9,4] [] [] t109030 = true := by
  decide +kernel
def t109029 : CertTree := (.conflictDup 4 6 8 10)
theorem t109029_ok : checkTreeNode 12 85 11 [2,1,0,7,5,10,0,8,6,9,4] [] [] t109029 = true := by
  decide +kernel
def t109028 : CertTree := (.conflictDup 0 3 9 11)
theorem t109028_ok : checkTreeNode 12 85 11 [2,1,10,7,5,0,0,8,6,9,4] [] [] t109028 = true := by
  decide +kernel
def t109027 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109027_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,0,8,6,9,4] [10] [] t109027 = true := by
  decide +kernel
def t109026 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t109026_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,8,10,6,9,4] [] [] t109026 = true := by
  decide +kernel
def t109025 : CertTree := (.conflictDup 4 6 8 10)
theorem t109025_ok : checkTreeNode 12 85 11 [2,1,0,7,5,10,8,0,6,9,4] [] [] t109025 = true := by
  decide +kernel
def t109024 : CertTree := (.conflictDup 0 3 9 11)
theorem t109024_ok : checkTreeNode 12 85 11 [2,1,10,7,5,0,8,0,6,9,4] [] [] t109024 = true := by
  decide +kernel
def t109023 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109023_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,8,0,6,9,4] [10] [] t109023 = true := by
  decide +kernel
def t71108 : CertTree := (.conflictDup 6 8 8 11)
theorem t71108_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,9,8,6,7,4] [] [] t71108 = true := by
  decide +kernel
def t71107 : CertTree := (.conflictDup 4 6 7 9)
theorem t71107_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,0,8,6,7,4] [] [] t71107 = true := by
  decide +kernel
def t71106 : CertTree := (.conflictDup 3 5 7 9)
theorem t71106_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,0,8,6,7,4] [] [] t71106 = true := by
  decide +kernel
def t71105 : CertTree := (.dual 10000 [(64,p 0x1344731468c41852082902),(1082,p 0x1344731468a41842082102),(128,p 0x1144731458841842082102),(382,p 0x113c63142908),(382,p 0xf3463142108),(64,p 0x79a318a),(382,p 0x1e318c)] [])
theorem t71105_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,0,8,6,7,4] [] [] t71105 = true := by
  decide +kernel
def t71104 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t71104_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,0,8,6,7,4] [9] [] t71104 = true := by
  decide +kernel
def t71103 : CertTree := (.conflictDup 6 8 8 11)
theorem t71103_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,9,6,7,4] [] [] t71103 = true := by
  decide +kernel
def t71102 : CertTree := (.conflictDup 5 7 8 11)
theorem t71102_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,8,0,6,7,4] [] [] t71102 = true := by
  decide +kernel
def t71101 : CertTree := (.branch false t109052 [(2,t109053),(5,t109054),(7,t109055)])
theorem t71101_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,8,0,6,7,4] [] [] t71101 = true := by
  dsimp only [t71101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109052_ok,t109053_ok,t109054_ok,t109055_ok]
  decide +kernel
def t71100 : CertTree := (.dual 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] [])
theorem t71100_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,8,0,6,7,4] [] [] t71100 = true := by
  decide +kernel
def t71099 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71099_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,0,6,7,4] [9] [] t71099 = true := by
  decide +kernel
def t71098 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71098_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,9,7,6,8,4] [] [] t71098 = true := by
  decide +kernel
def t71097 : CertTree := (.conflictDup 4 6 8 10)
theorem t71097_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,0,7,6,8,4] [] [] t71097 = true := by
  decide +kernel
def t71096 : CertTree := (.conflictDup 3 5 8 10)
theorem t71096_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,0,7,6,8,4] [] [] t71096 = true := by
  decide +kernel
def t71095 : CertTree := (.conflictDup 0 3 9 11)
theorem t71095_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,0,7,6,8,4] [] [] t71095 = true := by
  decide +kernel
def t71094 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t71094_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,0,7,6,8,4] [9] [] t71094 = true := by
  decide +kernel
def t71093 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t71093_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,9,6,8,4] [] [] t71093 = true := by
  decide +kernel
def t71092 : CertTree := (.conflictDup 4 6 8 10)
theorem t71092_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,7,0,6,8,4] [] [] t71092 = true := by
  decide +kernel
def t71091 : CertTree := (.conflictDup 3 5 8 10)
theorem t71091_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,7,0,6,8,4] [] [] t71091 = true := by
  decide +kernel
def t71090 : CertTree := (.conflictDup 0 3 9 11)
theorem t71090_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,7,0,6,8,4] [] [] t71090 = true := by
  decide +kernel
def t71089 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71089_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,0,6,8,4] [9] [] t71089 = true := by
  decide +kernel
def t71088 : CertTree := (.conflictDup 4 6 9 11)
theorem t71088_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,0,6,9,4] [] [] t71088 = true := by
  decide +kernel
def t71087 : CertTree := (.conflictDup 5 7 7 9)
theorem t71087_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,9,6,0,4] [] [] t71087 = true := by
  decide +kernel
def t71086 : CertTree := (.branch false t109048 [(2,t109049),(7,t109050),(9,t109051)])
theorem t71086_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,7,0,6,0,4] [] [] t71086 = true := by
  dsimp only [t71086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109048_ok,t109049_ok,t109050_ok,t109051_ok]
  decide +kernel
def t71085 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t71085_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,7,0,6,0,4] [] [] t71085 = true := by
  decide +kernel
def t71084 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71084_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,0,6,0,4] [9] [] t71084 = true := by
  decide +kernel
def t71083 : CertTree := (.conflictDup 3 5 9 11)
theorem t71083_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,7,0,6,9,4] [] [] t71083 = true := by
  decide +kernel
def t71082 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t71082_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,7,9,6,0,4] [] [] t71082 = true := by
  decide +kernel
def t71081 : CertTree := (.branch false t109044 [(2,t109045),(7,t109046),(9,t109047)])
theorem t71081_ok : checkTreeNode 12 85 10 [2,1,0,8,5,9,7,0,6,0,4] [] [] t71081 = true := by
  dsimp only [t71081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109044_ok,t109045_ok,t109046_ok,t109047_ok]
  decide +kernel
def t71080 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t71080_ok : checkTreeNode 12 85 10 [2,1,9,8,5,0,7,0,6,0,4] [] [] t71080 = true := by
  decide +kernel
def t71079 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71079_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,7,0,6,0,4] [9] [] t71079 = true := by
  decide +kernel
def t71078 : CertTree := (.branch false t109039 [(3,t109040),(5,t109041),(7,t109042),(9,t109043)])
theorem t71078_ok : checkTreeNode 12 85 10 [2,1,8,0,5,0,7,0,6,0,4] [] [] t71078 = true := by
  dsimp only [t71078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109039_ok,t109040_ok,t109041_ok,t109042_ok,t109043_ok]
  decide +kernel
def t71077 : CertTree := (.branch false t109035 [(2,t109036),(3,t109037),(6,t109038)])
theorem t71077_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,8,6,9,4] [] [] t71077 = true := by
  dsimp only [t71077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109035_ok,t109036_ok,t109037_ok,t109038_ok]
  decide +kernel
def t71076 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71076_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,9,8,6,0,4] [] [] t71076 = true := by
  decide +kernel
def t71075 : CertTree := (.conflictDup 3 5 7 9)
theorem t71075_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,0,8,6,0,4] [] [] t71075 = true := by
  decide +kernel
def t71074 : CertTree := (.conflictDup 0 3 4 6)
theorem t71074_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,0,8,6,0,4] [] [] t71074 = true := by
  decide +kernel
def t71073 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71073_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,8,6,0,4] [9] [] t71073 = true := by
  decide +kernel
def t71072 : CertTree := (.conflictDup 5 7 8 10)
theorem t71072_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,0,6,9,4] [] [] t71072 = true := by
  decide +kernel
def t71071 : CertTree := (.conflictDup 5 7 7 9)
theorem t71071_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,9,6,0,4] [] [] t71071 = true := by
  decide +kernel
def t71070 : CertTree := (.branch false t109031 [(2,t109032),(7,t109033),(9,t109034)])
theorem t71070_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,8,0,6,0,4] [] [] t71070 = true := by
  dsimp only [t71070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109031_ok,t109032_ok,t109033_ok,t109034_ok]
  decide +kernel
def t71069 : CertTree := (.conflictDup 0 3 4 6)
theorem t71069_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,8,0,6,0,4] [] [] t71069 = true := by
  decide +kernel
def t71068 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71068_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,0,6,0,4] [9] [] t71068 = true := by
  decide +kernel
def t71067 : CertTree := (.conflictDup 3 5 9 11)
theorem t71067_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,0,0,6,9,4] [] [] t71067 = true := by
  decide +kernel
def t71066 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t71066_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,0,9,6,0,4] [] [] t71066 = true := by
  decide +kernel
def t71065 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t71065_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,9,0,6,0,4] [] [] t71065 = true := by
  decide +kernel
def t71064 : CertTree := (.conflictDup 0 3 4 6)
theorem t71064_ok : checkTreeNode 12 85 10 [2,1,9,8,5,7,0,0,6,0,4] [] [] t71064 = true := by
  decide +kernel
def t71063 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t71063_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,0,0,6,0,4] [9] [] t71063 = true := by
  decide +kernel
def t71062 : CertTree := (.branch false t109027 [(2,t109028),(5,t109029),(6,t109030)])
theorem t71062_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,8,6,9,4] [] [] t71062 = true := by
  dsimp only [t71062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109027_ok,t109028_ok,t109029_ok,t109030_ok]
  decide +kernel
def t71061 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t71061_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,9,8,6,0,4] [] [] t71061 = true := by
  decide +kernel
def t71060 : CertTree := (.conflictDup 4 6 7 9)
theorem t71060_ok : checkTreeNode 12 85 10 [2,1,0,7,5,9,0,8,6,0,4] [] [] t71060 = true := by
  decide +kernel
def t71059 : CertTree := (.conflictDup 0 3 3 5)
theorem t71059_ok : checkTreeNode 12 85 10 [2,1,9,7,5,0,0,8,6,0,4] [] [] t71059 = true := by
  decide +kernel
def t71058 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t71058_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,8,6,0,4] [9] [] t71058 = true := by
  decide +kernel
def t71057 : CertTree := (.branch false t109023 [(2,t109024),(5,t109025),(7,t109026)])
theorem t71057_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,8,0,6,9,4] [] [] t71057 = true := by
  dsimp only [t71057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109023_ok,t109024_ok,t109025_ok,t109026_ok]
  decide +kernel
def t71056 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t71056_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,8,9,6,0,4] [] [] t71056 = true := by
  decide +kernel
def t71055 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t71055_ok : checkTreeNode 12 85 10 [2,1,0,7,5,9,8,0,6,0,4] [] [] t71055 = true := by
  decide +kernel
def t71054 : CertTree := (.conflictDup 0 3 3 5)
theorem t71054_ok : checkTreeNode 12 85 10 [2,1,9,7,5,0,8,0,6,0,4] [] [] t71054 = true := by
  decide +kernel
def t71053 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71053_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,8,0,6,0,4] [9] [] t71053 = true := by
  decide +kernel
def t71052 : CertTree := (.conflictDup 4 6 9 11)
theorem t71052_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,0,0,6,9,4] [] [] t71052 = true := by
  decide +kernel
def t71051 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t71051_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,0,9,6,0,4] [] [] t71051 = true := by
  decide +kernel
def t71050 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t71050_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,9,0,6,0,4] [] [] t71050 = true := by
  decide +kernel
def t71049 : CertTree := (.conflictDup 0 3 3 5)
theorem t71049_ok : checkTreeNode 12 85 10 [2,1,9,7,5,8,0,0,6,0,4] [] [] t71049 = true := by
  decide +kernel
def t71048 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t71048_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,0,0,6,0,4] [9] [] t71048 = true := by
  decide +kernel
def t38211 : CertTree := (.branch false t71104 [(2,t71105),(3,t71106),(5,t71107),(6,t71108)])
theorem t38211_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,8,6,7,4] [] [] t38211 = true := by
  dsimp only [t38211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71104_ok,t71105_ok,t71106_ok,t71107_ok,t71108_ok]
  decide +kernel
def t38210 : CertTree := (.branch false t71099 [(2,t71100),(3,t71101),(5,t71102),(7,t71103)])
theorem t38210_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,0,6,7,4] [] [] t38210 = true := by
  dsimp only [t38210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71099_ok,t71100_ok,t71101_ok,t71102_ok,t71103_ok]
  decide +kernel
def t38209 : CertTree := (.conflictDup 4 6 8 10)
theorem t38209_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,0,6,7,4] [] [] t38209 = true := by
  decide +kernel
def t38208 : CertTree := (.conflictDup 3 5 8 10)
theorem t38208_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,0,6,7,4] [] [] t38208 = true := by
  decide +kernel
def t38207 : CertTree := (.conflictDup 0 3 9 11)
theorem t38207_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,0,6,7,4] [] [] t38207 = true := by
  decide +kernel
def t38206 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t38206_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,0,6,7,4] [8] [] t38206 = true := by
  decide +kernel
def t38205 : CertTree := (.branch false t71094 [(2,t71095),(3,t71096),(5,t71097),(6,t71098)])
theorem t38205_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,7,6,8,4] [] [] t38205 = true := by
  dsimp only [t38205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71094_ok,t71095_ok,t71096_ok,t71097_ok,t71098_ok]
  decide +kernel
def t38204 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38204_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,7,6,0,4] [] [] t38204 = true := by
  decide +kernel
def t38203 : CertTree := (.conflictDup 4 6 7 9)
theorem t38203_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,7,6,0,4] [] [] t38203 = true := by
  decide +kernel
def t38202 : CertTree := (.conflictDup 3 5 7 9)
theorem t38202_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,7,6,0,4] [] [] t38202 = true := by
  decide +kernel
def t38201 : CertTree := (.dual 10003 [(870,p 0x172d4916a4134c831468a41852082902),(434,p 0x16a50f3463142108),(1739,p 0x5a943c63182108),(435,p 0x294a1e318c)] [])
theorem t38201_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,7,6,0,4] [] [] t38201 = true := by
  decide +kernel
def t38200 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t38200_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,7,6,0,4] [8] [] t38200 = true := by
  decide +kernel
def t38199 : CertTree := (.branch false t71089 [(2,t71090),(3,t71091),(5,t71092),(7,t71093)])
theorem t38199_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,0,6,8,4] [] [] t38199 = true := by
  dsimp only [t38199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71089_ok,t71090_ok,t71091_ok,t71092_ok,t71093_ok]
  decide +kernel
def t38198 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38198_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,8,6,0,4] [] [] t38198 = true := by
  decide +kernel
def t38197 : CertTree := (.branch false t71084 [(2,t71085),(3,t71086),(7,t71087),(9,t71088)])
theorem t38197_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,7,0,6,0,4] [] [] t38197 = true := by
  dsimp only [t38197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71084_ok,t71085_ok,t71086_ok,t71087_ok,t71088_ok]
  decide +kernel
def t38196 : CertTree := (.branch false t71079 [(2,t71080),(5,t71081),(7,t71082),(9,t71083)])
theorem t38196_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,7,0,6,0,4] [] [] t38196 = true := by
  dsimp only [t38196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71079_ok,t71080_ok,t71081_ok,t71082_ok,t71083_ok]
  decide +kernel
def t38195 : CertTree := (.advance 1 3 t71078)
theorem t38195_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,7,0,6,0,4] [] [] t38195 = true := by
  dsimp only [t38195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71078_ok]
  decide +kernel
def t38194 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t38194_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,0,6,0,4] [8] [] t38194 = true := by
  decide +kernel
def t38193 : CertTree := (.conflictDup 4 6 9 11)
theorem t38193_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,0,6,8,4] [] [] t38193 = true := by
  decide +kernel
def t38192 : CertTree := (.branch false t71073 [(2,t71074),(3,t71075),(6,t71076),(9,t71077)])
theorem t38192_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,8,6,0,4] [] [] t38192 = true := by
  dsimp only [t38192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71073_ok,t71074_ok,t71075_ok,t71076_ok,t71077_ok]
  decide +kernel
def t38191 : CertTree := (.branch false t71068 [(2,t71069),(3,t71070),(7,t71071),(9,t71072)])
theorem t38191_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,8,0,6,0,4] [] [] t38191 = true := by
  dsimp only [t38191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71068_ok,t71069_ok,t71070_ok,t71071_ok,t71072_ok]
  decide +kernel
def t38190 : CertTree := (.branch false t71063 [(2,t71064),(6,t71065),(7,t71066),(9,t71067)])
theorem t38190_ok : checkTreeNode 12 85 9 [2,1,0,8,5,7,0,0,6,0,4] [] [] t38190 = true := by
  dsimp only [t38190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71063_ok,t71064_ok,t71065_ok,t71066_ok,t71067_ok]
  decide +kernel
def t38189 : CertTree := (.dual 10001 [(370,p 0x172d492ea92730939478c41862083102),(371,p 0x172d492a990730739468a41852082902),(1852,p 0xb94a4933c73982108)] [])
theorem t38189_ok : checkTreeNode 12 85 9 [2,1,8,0,5,7,0,0,6,0,4] [] [] t38189 = true := by
  decide +kernel
def t38188 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t38188_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,0,6,0,4] [8] [] t38188 = true := by
  decide +kernel
def t38187 : CertTree := (.conflictDup 3 5 9 11)
theorem t38187_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,0,6,8,4] [] [] t38187 = true := by
  decide +kernel
def t38186 : CertTree := (.branch false t71058 [(2,t71059),(5,t71060),(6,t71061),(9,t71062)])
theorem t38186_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,8,6,0,4] [] [] t38186 = true := by
  dsimp only [t38186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71058_ok,t71059_ok,t71060_ok,t71061_ok,t71062_ok]
  decide +kernel
def t38185 : CertTree := (.branch false t71053 [(2,t71054),(5,t71055),(7,t71056),(9,t71057)])
theorem t38185_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,8,0,6,0,4] [] [] t38185 = true := by
  dsimp only [t38185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71053_ok,t71054_ok,t71055_ok,t71056_ok,t71057_ok]
  decide +kernel
def t38184 : CertTree := (.branch false t71048 [(2,t71049),(6,t71050),(7,t71051),(9,t71052)])
theorem t38184_ok : checkTreeNode 12 85 9 [2,1,0,7,5,8,0,0,6,0,4] [] [] t38184 = true := by
  dsimp only [t38184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71048_ok,t71049_ok,t71050_ok,t71051_ok,t71052_ok]
  decide +kernel
def t38183 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t38183_ok : checkTreeNode 12 85 9 [2,1,8,7,5,0,0,0,6,0,4] [] [] t38183 = true := by
  decide +kernel
def t38182 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t38182_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,0,6,0,4] [8] [] t38182 = true := by
  decide +kernel
def t19119 : CertTree := (.branch false t38206 [(2,t38207),(3,t38208),(5,t38209),(6,t38210),(7,t38211)])
theorem t19119_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,6,7,4] [] [] t19119 = true := by
  dsimp only [t19119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38206_ok,t38207_ok,t38208_ok,t38209_ok,t38210_ok,t38211_ok]
  decide +kernel
def t19118 : CertTree := (.branch false t38200 [(2,t38201),(3,t38202),(5,t38203),(6,t38204),(9,t38205)])
theorem t19118_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,7,6,0,4] [] [] t19118 = true := by
  dsimp only [t19118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38200_ok,t38201_ok,t38202_ok,t38203_ok,t38204_ok,t38205_ok]
  decide +kernel
def t19117 : CertTree := (.branch false t38194 [(2,t38195),(3,t38196),(5,t38197),(7,t38198),(9,t38199)])
theorem t19117_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,7,0,6,0,4] [] [] t19117 = true := by
  dsimp only [t19117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38194_ok,t38195_ok,t38196_ok,t38197_ok,t38198_ok,t38199_ok]
  decide +kernel
def t19116 : CertTree := (.branch false t38188 [(2,t38189),(3,t38190),(6,t38191),(7,t38192),(9,t38193)])
theorem t19116_ok : checkTreeNode 12 85 8 [2,1,0,0,5,7,0,0,6,0,4] [] [] t19116 = true := by
  dsimp only [t19116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38188_ok,t38189_ok,t38190_ok,t38191_ok,t38192_ok,t38193_ok]
  decide +kernel
def t19115 : CertTree := (.branch false t38182 [(2,t38183),(5,t38184),(6,t38185),(7,t38186),(9,t38187)])
theorem t19115_ok : checkTreeNode 12 85 8 [2,1,0,7,5,0,0,0,6,0,4] [] [] t19115 = true := by
  dsimp only [t19115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38182_ok,t38183_ok,t38184_ok,t38185_ok,t38186_ok,t38187_ok]
  decide +kernel
def t19114 : CertTree := (.dual 10 [(1,p 0x2e5a9255344731468a41852082902),(1,p 0x16a5113c63182108),(3,p 0xa52889e318c)] [])
theorem t19114_ok : checkTreeNode 12 85 8 [2,1,7,0,5,0,0,0,6,0,4] [] [] t19114 = true := by
  decide +kernel
def t19113 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19113_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,6,0,4] [7] [] t19113 = true := by
  decide +kernel
def t8861 : CertTree := (.dual 10000 [(333,p 0x5d75d324e62268c41862082902),(334,p 0x5d74d11ce61a48841842082102),(666,p 0x5d54d11ce61a48841842082102),(334,p 0x5d344f1ce61a2108),(2000,p 0x174d11ce7162108),(1666,p 0x1344739c294a)] [])
theorem t8861_ok : checkTreeNode 12 85 7 [2,1,6,0,0,5,0,0,0,0,4] [] [] t8861 = true := by
  decide +kernel
def t8860 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t8860_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,0,0,4] [6] [] t8860 = true := by
  decide +kernel
def t8858 : CertTree := (.branch false t19113 [(2,t19114),(3,t19115),(5,t19116),(6,t19117),(7,t19118),(9,t19119)])
theorem t8858_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,6,0,4] [] [] t8858 = true := by
  dsimp only [t8858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19113_ok,t19114_ok,t19115_ok,t19116_ok,t19117_ok,t19118_ok,t19119_ok]
  decide +kernel
end Pure12L85
