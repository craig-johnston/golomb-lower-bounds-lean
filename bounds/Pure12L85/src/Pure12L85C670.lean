import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209981 : CertTree := (.conflictDup 3 7 7 11)
theorem t209981_ok : checkTreeNode 12 85 16 [4,1,0,8,12,2,9,15,6,7,3] [] [] t209981 = true := by
  decide +kernel
def t209980 : CertTree := (.conflictDup 1 3 8 11)
theorem t209980_ok : checkTreeNode 12 85 16 [4,1,15,8,12,2,9,0,6,7,3] [] [] t209980 = true := by
  decide +kernel
def t209979 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209979_ok : checkTreeNode 12 85 16 [4,1,0,8,12,2,9,0,6,7,3] [15] [] t209979 = true := by
  decide +kernel
def t209978 : CertTree := (.conflictDup 3 5 8 11)
theorem t209978_ok : checkTreeNode 12 85 16 [4,1,12,15,6,2,14,9,11,7,3] [] [] t209978 = true := by
  decide +kernel
def t209977 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209977_ok : checkTreeNode 12 85 16 [4,1,12,0,6,2,14,9,11,7,3] [15] [] t209977 = true := by
  decide +kernel
def t207136 : CertTree := (.branch false t209979 [(2,t209980),(7,t209981)])
theorem t207136_ok : checkTreeNode 12 85 15 [4,1,0,8,12,2,9,0,6,7,3] [] [] t207136 = true := by
  dsimp only [t207136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209979_ok,t209980_ok,t209981_ok]
  decide +kernel
def t207135 : CertTree := (.conflictDup 5 7 7 9)
theorem t207135_ok : checkTreeNode 12 85 15 [4,1,12,0,7,2,14,6,10,8,3] [] [] t207135 = true := by
  decide +kernel
def t207134 : CertTree := (.conflictDup 3 5 8 11)
theorem t207134_ok : checkTreeNode 12 85 15 [4,1,12,14,7,2,0,6,10,8,3] [] [] t207134 = true := by
  decide +kernel
def t207133 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207133_ok : checkTreeNode 12 85 15 [4,1,12,0,7,2,0,6,10,8,3] [14] [] t207133 = true := by
  decide +kernel
def t207132 : CertTree := (.branch false t209977 [(3,t209978)])
theorem t207132_ok : checkTreeNode 12 85 15 [4,1,12,0,6,2,14,9,11,7,3] [] [] t207132 = true := by
  dsimp only [t207132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209977_ok,t209978_ok]
  decide +kernel
def t207131 : CertTree := (.conflictDup 1 4 7 10)
theorem t207131_ok : checkTreeNode 12 85 15 [4,1,12,14,6,2,0,9,11,7,3] [] [] t207131 = true := by
  decide +kernel
def t207130 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207130_ok : checkTreeNode 12 85 15 [4,1,12,0,6,2,0,9,11,7,3] [14] [] t207130 = true := by
  decide +kernel
def t199109 : CertTree := (.advance 4 6 t207136)
theorem t199109_ok : checkTreeNode 12 85 14 [4,1,0,8,12,2,9,0,6,7,3] [] [] t199109 = true := by
  dsimp only [t199109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207136_ok]
  decide +kernel
def t199108 : CertTree := (.branch false t207133 [(3,t207134),(6,t207135)])
theorem t199108_ok : checkTreeNode 12 85 14 [4,1,12,0,7,2,0,6,10,8,3] [] [] t199108 = true := by
  dsimp only [t199108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207133_ok,t207134_ok,t207135_ok]
  decide +kernel
def t199107 : CertTree := (.conflictDup 6 8 8 11)
theorem t199107_ok : checkTreeNode 12 85 14 [4,1,0,11,12,2,6,13,9,7,3] [] [] t199107 = true := by
  decide +kernel
def t199106 : CertTree := (.conflictDup 1 3 4 6)
theorem t199106_ok : checkTreeNode 12 85 14 [4,1,13,11,12,2,6,0,9,7,3] [] [] t199106 = true := by
  decide +kernel
def t199105 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199105_ok : checkTreeNode 12 85 14 [4,1,0,11,12,2,6,0,9,7,3] [13] [] t199105 = true := by
  decide +kernel
def t199104 : CertTree := (.branch false t207130 [(3,t207131),(6,t207132)])
theorem t199104_ok : checkTreeNode 12 85 14 [4,1,12,0,6,2,0,9,11,7,3] [] [] t199104 = true := by
  dsimp only [t199104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207130_ok,t207131_ok,t207132_ok]
  decide +kernel
def t181107 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t181107_ok : checkTreeNode 12 85 13 [4,1,0,8,0,2,9,12,6,7,3] [] [] t181107 = true := by
  decide +kernel
def t181106 : CertTree := (.advance 8 10 t199109)
theorem t181106_ok : checkTreeNode 12 85 13 [4,1,0,8,12,2,9,0,6,7,3] [] [] t181106 = true := by
  dsimp only [t181106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199109_ok]
  decide +kernel
def t181105 : CertTree := (.conflictDup 1 3 8 10)
theorem t181105_ok : checkTreeNode 12 85 13 [4,1,12,8,0,2,9,0,6,7,3] [] [] t181105 = true := by
  decide +kernel
def t181104 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181104_ok : checkTreeNode 12 85 13 [4,1,0,8,0,2,9,0,6,7,3] [12] [] t181104 = true := by
  decide +kernel
def t181103 : CertTree := (.conflictDup 4 7 8 11)
theorem t181103_ok : checkTreeNode 12 85 13 [4,1,0,0,7,2,12,6,10,8,3] [] [] t181103 = true := by
  decide +kernel
def t181102 : CertTree := (.conflictDup 3 6 8 11)
theorem t181102_ok : checkTreeNode 12 85 13 [4,1,0,12,7,2,0,6,10,8,3] [] [] t181102 = true := by
  decide +kernel
def t181101 : CertTree := (.advance 1 3 t199108)
theorem t181101_ok : checkTreeNode 12 85 13 [4,1,12,0,7,2,0,6,10,8,3] [] [] t181101 = true := by
  dsimp only [t181101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199108_ok]
  decide +kernel
def t181100 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181100_ok : checkTreeNode 12 85 13 [4,1,0,0,7,2,0,6,10,8,3] [12] [] t181100 = true := by
  decide +kernel
def t181099 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t181099_ok : checkTreeNode 12 85 13 [4,1,0,11,0,2,6,12,9,7,3] [] [] t181099 = true := by
  decide +kernel
def t181098 : CertTree := (.branch false t199105 [(2,t199106),(7,t199107)])
theorem t181098_ok : checkTreeNode 12 85 13 [4,1,0,11,12,2,6,0,9,7,3] [] [] t181098 = true := by
  dsimp only [t181098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199105_ok,t199106_ok,t199107_ok]
  decide +kernel
def t181097 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e3148),(1428,p 0x8420314a)] [])
theorem t181097_ok : checkTreeNode 12 85 13 [4,1,12,11,0,2,6,0,9,7,3] [] [] t181097 = true := by
  decide +kernel
def t181096 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181096_ok : checkTreeNode 12 85 13 [4,1,0,11,0,2,6,0,9,7,3] [12] [] t181096 = true := by
  decide +kernel
def t181095 : CertTree := (.conflictDup 6 8 8 10)
theorem t181095_ok : checkTreeNode 12 85 13 [4,1,0,9,0,2,6,12,11,7,3] [] [] t181095 = true := by
  decide +kernel
def t181094 : CertTree := (.conflictDup 3 5 8 11)
theorem t181094_ok : checkTreeNode 12 85 13 [4,1,0,9,12,2,6,0,11,7,3] [] [] t181094 = true := by
  decide +kernel
def t181093 : CertTree := (.conflictDup 2 4 8 11)
theorem t181093_ok : checkTreeNode 12 85 13 [4,1,12,9,0,2,6,0,11,7,3] [] [] t181093 = true := by
  decide +kernel
def t181092 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181092_ok : checkTreeNode 12 85 13 [4,1,0,9,0,2,6,0,11,7,3] [12] [] t181092 = true := by
  decide +kernel
def t181091 : CertTree := (.conflictDup 5 8 8 10)
theorem t181091_ok : checkTreeNode 12 85 13 [4,1,0,9,0,2,6,11,12,7,3] [] [] t181091 = true := by
  decide +kernel
def t181090 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t181090_ok : checkTreeNode 12 85 13 [4,1,0,9,12,2,6,11,0,7,3] [] [] t181090 = true := by
  decide +kernel
def t181089 : CertTree := (.conflictDup 0 3 6 8)
theorem t181089_ok : checkTreeNode 12 85 13 [4,1,12,9,0,2,6,11,0,7,3] [] [] t181089 = true := by
  decide +kernel
def t181088 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t181088_ok : checkTreeNode 12 85 13 [4,1,0,9,0,2,6,11,0,7,3] [12] [] t181088 = true := by
  decide +kernel
def t181087 : CertTree := (.conflictDup 6 8 8 11)
theorem t181087_ok : checkTreeNode 12 85 13 [4,1,0,0,6,2,12,9,11,7,3] [] [] t181087 = true := by
  decide +kernel
def t181086 : CertTree := (.conflictDup 3 5 8 10)
theorem t181086_ok : checkTreeNode 12 85 13 [4,1,0,12,6,2,0,9,11,7,3] [] [] t181086 = true := by
  decide +kernel
def t181085 : CertTree := (.advance 1 3 t199104)
theorem t181085_ok : checkTreeNode 12 85 13 [4,1,12,0,6,2,0,9,11,7,3] [] [] t181085 = true := by
  dsimp only [t181085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199104_ok]
  decide +kernel
def t181084 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181084_ok : checkTreeNode 12 85 13 [4,1,0,0,6,2,0,9,11,7,3] [12] [] t181084 = true := by
  decide +kernel
def t181083 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t181083_ok : checkTreeNode 12 85 13 [4,1,0,6,0,2,9,12,8,7,3] [] [] t181083 = true := by
  decide +kernel
def t181082 : CertTree := (.conflictDup 3 5 8 11)
theorem t181082_ok : checkTreeNode 12 85 13 [4,1,0,6,12,2,9,0,8,7,3] [] [] t181082 = true := by
  decide +kernel
def t181081 : CertTree := (.conflictDup 2 4 8 11)
theorem t181081_ok : checkTreeNode 12 85 13 [4,1,12,6,0,2,9,0,8,7,3] [] [] t181081 = true := by
  decide +kernel
def t181080 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181080_ok : checkTreeNode 12 85 13 [4,1,0,6,0,2,9,0,8,7,3] [12] [] t181080 = true := by
  decide +kernel
def t150082 : CertTree := (.branch false t181104 [(2,t181105),(4,t181106),(7,t181107)])
theorem t150082_ok : checkTreeNode 12 85 12 [4,1,0,8,0,2,9,0,6,7,3] [] [] t150082 = true := by
  dsimp only [t150082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181104_ok,t181105_ok,t181106_ok,t181107_ok]
  decide +kernel
def t150081 : CertTree := (.branch false t181100 [(2,t181101),(3,t181102),(6,t181103)])
theorem t150081_ok : checkTreeNode 12 85 12 [4,1,0,0,7,2,0,6,10,8,3] [] [] t150081 = true := by
  dsimp only [t150081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181100_ok,t181101_ok,t181102_ok,t181103_ok]
  decide +kernel
def t150080 : CertTree := (.conflictDup 5 8 8 11)
theorem t150080_ok : checkTreeNode 12 85 12 [4,1,0,0,0,2,6,11,9,7,3] [] [] t150080 = true := by
  decide +kernel
def t150079 : CertTree := (.conflictDup 4 7 8 11)
theorem t150079_ok : checkTreeNode 12 85 12 [4,1,0,0,11,2,6,0,9,7,3] [] [] t150079 = true := by
  decide +kernel
def t150078 : CertTree := (.branch false t181096 [(2,t181097),(4,t181098),(7,t181099)])
theorem t150078_ok : checkTreeNode 12 85 12 [4,1,0,11,0,2,6,0,9,7,3] [] [] t150078 = true := by
  dsimp only [t150078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181096_ok,t181097_ok,t181098_ok,t181099_ok]
  decide +kernel
def t150077 : CertTree := (.conflictDup 0 3 8 10)
theorem t150077_ok : checkTreeNode 12 85 12 [4,1,11,0,0,2,6,0,9,7,3] [] [] t150077 = true := by
  decide +kernel
def t150076 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t150076_ok : checkTreeNode 12 85 12 [4,1,0,0,0,2,6,0,9,7,3] [11] [] t150076 = true := by
  decide +kernel
def t150075 : CertTree := (.branch false t181092 [(2,t181093),(4,t181094),(7,t181095)])
theorem t150075_ok : checkTreeNode 12 85 12 [4,1,0,9,0,2,6,0,11,7,3] [] [] t150075 = true := by
  dsimp only [t150075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181092_ok,t181093_ok,t181094_ok,t181095_ok]
  decide +kernel
def t150074 : CertTree := (.branch false t181088 [(2,t181089),(4,t181090),(8,t181091)])
theorem t150074_ok : checkTreeNode 12 85 12 [4,1,0,9,0,2,6,11,0,7,3] [] [] t150074 = true := by
  dsimp only [t150074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181088_ok,t181089_ok,t181090_ok,t181091_ok]
  decide +kernel
def t150073 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2)] [])
theorem t150073_ok : checkTreeNode 12 85 12 [4,1,0,9,11,2,6,0,0,7,3] [] [] t150073 = true := by
  decide +kernel
def t150072 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c3c62902946),(3333,p 0x264210)] [])
theorem t150072_ok : checkTreeNode 12 85 12 [4,1,11,9,0,2,6,0,0,7,3] [] [] t150072 = true := by
  decide +kernel
def t150071 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150071_ok : checkTreeNode 12 85 12 [4,1,0,9,0,2,6,0,0,7,3] [11] [] t150071 = true := by
  decide +kernel
def t150070 : CertTree := (.branch false t181084 [(2,t181085),(3,t181086),(6,t181087)])
theorem t150070_ok : checkTreeNode 12 85 12 [4,1,0,0,6,2,0,9,11,7,3] [] [] t150070 = true := by
  dsimp only [t150070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181084_ok,t181085_ok,t181086_ok,t181087_ok]
  decide +kernel
def t150069 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e252612929134618830c2),(2,p 0xb92940d1c318818c2),(1,p 0x25290e18c4)] [])
theorem t150069_ok : checkTreeNode 12 85 12 [4,1,0,0,6,2,11,9,0,7,3] [] [] t150069 = true := by
  decide +kernel
def t150068 : CertTree := (.dual 9997 [(500,p 0x5cb4a0b94730939441c834618830c2),(333,p 0x5cb4a0992730839439c834618830c2)] [])
theorem t150068_ok : checkTreeNode 12 85 12 [4,1,0,11,6,2,0,9,0,7,3] [] [] t150068 = true := by
  decide +kernel
def t150067 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t150067_ok : checkTreeNode 12 85 12 [4,1,11,0,6,2,0,9,0,7,3] [] [] t150067 = true := by
  decide +kernel
def t150066 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t150066_ok : checkTreeNode 12 85 12 [4,1,0,0,6,2,0,9,0,7,3] [11] [] t150066 = true := by
  decide +kernel
def t150065 : CertTree := (.branch false t181080 [(2,t181081),(4,t181082),(7,t181083)])
theorem t150065_ok : checkTreeNode 12 85 12 [4,1,0,6,0,2,9,0,8,7,3] [] [] t150065 = true := by
  dsimp only [t150065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181080_ok,t181081_ok,t181082_ok,t181083_ok]
  decide +kernel
def t110668 : CertTree := (.advance 5 7 t150082)
theorem t110668_ok : checkTreeNode 12 85 11 [4,1,0,8,0,2,9,0,6,7,3] [] [] t110668 = true := by
  dsimp only [t110668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150082_ok]
  decide +kernel
def t110667 : CertTree := (.advance 9 11 t150081)
theorem t110667_ok : checkTreeNode 12 85 11 [4,1,0,0,7,2,0,6,10,8,3] [] [] t110667 = true := by
  dsimp only [t110667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150081_ok]
  decide +kernel
def t110666 : CertTree := (.dual 10006 [(270,p 0x5cb4a05a4e2d261692913c618830c2),(271,p 0x5cb4a05a4e2d2614929134618830c2),(1081,p 0x992940b1c318818c2)] [])
theorem t110666_ok : checkTreeNode 12 85 11 [4,1,0,0,7,2,10,6,0,8,3] [] [] t110666 = true := by
  decide +kernel
def t110665 : CertTree := (.dual 9997 [(476,p 0x5cb4a0b96730939441c834618830c2),(357,p 0x5cb4a0990730839439c834618830c2),(1310,p 0x4a52)] [])
theorem t110665_ok : checkTreeNode 12 85 11 [4,1,0,10,7,2,0,6,0,8,3] [] [] t110665 = true := by
  decide +kernel
def t110664 : CertTree := (.conflictDup 1 3 9 11)
theorem t110664_ok : checkTreeNode 12 85 11 [4,1,10,0,7,2,0,6,0,8,3] [] [] t110664 = true := by
  decide +kernel
def t110663 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110663_ok : checkTreeNode 12 85 11 [4,1,0,0,7,2,0,6,0,8,3] [10] [] t110663 = true := by
  decide +kernel
def t110662 : CertTree := (.branch false t150076 [(2,t150077),(3,t150078),(4,t150079),(7,t150080)])
theorem t110662_ok : checkTreeNode 12 85 11 [4,1,0,0,0,2,6,0,9,7,3] [] [] t110662 = true := by
  dsimp only [t110662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150076_ok,t150077_ok,t150078_ok,t150079_ok,t150080_ok]
  decide +kernel
def t110661 : CertTree := (.branch false t150071 [(2,t150072),(4,t150073),(7,t150074),(8,t150075)])
theorem t110661_ok : checkTreeNode 12 85 11 [4,1,0,9,0,2,6,0,0,7,3] [] [] t110661 = true := by
  dsimp only [t110661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150071_ok,t150072_ok,t150073_ok,t150074_ok,t150075_ok]
  decide +kernel
def t110660 : CertTree := (.branch false t150066 [(2,t150067),(3,t150068),(6,t150069),(8,t150070)])
theorem t110660_ok : checkTreeNode 12 85 11 [4,1,0,0,6,2,0,9,0,7,3] [] [] t110660 = true := by
  dsimp only [t110660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150066_ok,t150067_ok,t150068_ok,t150069_ok,t150070_ok]
  decide +kernel
def t110659 : CertTree := (.advance 5 7 t150065)
theorem t110659_ok : checkTreeNode 12 85 11 [4,1,0,6,0,2,9,0,8,7,3] [] [] t110659 = true := by
  dsimp only [t110659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150065_ok]
  decide +kernel
def t72633 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t72633_ok : checkTreeNode 12 85 10 [4,1,0,8,0,2,0,9,6,7,3] [] [] t72633 = true := by
  decide +kernel
def t72632 : CertTree := (.advance 9 11 t110668)
theorem t72632_ok : checkTreeNode 12 85 10 [4,1,0,8,0,2,9,0,6,7,3] [] [] t72632 = true := by
  dsimp only [t72632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110668_ok]
  decide +kernel
def t72631 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t72631_ok : checkTreeNode 12 85 10 [4,1,0,8,9,2,0,0,6,7,3] [] [] t72631 = true := by
  decide +kernel
def t72630 : CertTree := (.conflictDup 1 3 9 11)
theorem t72630_ok : checkTreeNode 12 85 10 [4,1,9,8,0,2,0,0,6,7,3] [] [] t72630 = true := by
  decide +kernel
def t72629 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72629_ok : checkTreeNode 12 85 10 [4,1,0,8,0,2,0,0,6,7,3] [9] [] t72629 = true := by
  decide +kernel
def t72628 : CertTree := (.dual 10003 [(278,p 0x172ce626494834618830c2),(1111,p 0x1120e61e314824418820c2)] [])
theorem t72628_ok : checkTreeNode 12 85 10 [4,1,0,7,0,2,0,9,6,8,3] [] [] t72628 = true := by
  decide +kernel
def t72627 : CertTree := (.conflictDup 5 7 9 11)
theorem t72627_ok : checkTreeNode 12 85 10 [4,1,0,7,0,2,9,0,6,8,3] [] [] t72627 = true := by
  decide +kernel
def t72626 : CertTree := (.conflictDup 4 6 9 11)
theorem t72626_ok : checkTreeNode 12 85 10 [4,1,0,7,9,2,0,0,6,8,3] [] [] t72626 = true := by
  decide +kernel
def t72625 : CertTree := (.conflictDup 1 4 8 11)
theorem t72625_ok : checkTreeNode 12 85 10 [4,1,9,7,0,2,0,0,6,8,3] [] [] t72625 = true := by
  decide +kernel
def t72624 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72624_ok : checkTreeNode 12 85 10 [4,1,0,7,0,2,0,0,6,8,3] [9] [] t72624 = true := by
  decide +kernel
def t72623 : CertTree := (.branch false t110663 [(2,t110664),(3,t110665),(6,t110666),(8,t110667)])
theorem t72623_ok : checkTreeNode 12 85 10 [4,1,0,0,7,2,0,6,0,8,3] [] [] t72623 = true := by
  dsimp only [t72623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110663_ok,t110664_ok,t110665_ok,t110666_ok,t110667_ok]
  decide +kernel
def t72622 : CertTree := (.advance 9 11 t110662)
theorem t72622_ok : checkTreeNode 12 85 10 [4,1,0,0,0,2,6,0,9,7,3] [] [] t72622 = true := by
  dsimp only [t72622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110662_ok]
  decide +kernel
def t72621 : CertTree := (.dual 9 [(1,p 0xb96940949c4a4c44f24418820c2),(1,p 0x4a523491c318818c2),(1,p 0x2108)] [])
theorem t72621_ok : checkTreeNode 12 85 10 [4,1,0,0,0,2,6,9,0,7,3] [] [] t72621 = true := by
  decide +kernel
def t72620 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d061482913c718830c2),(2,p 0x2e890838b1c318818c2)] [])
theorem t72620_ok : checkTreeNode 12 85 10 [4,1,0,0,9,2,6,0,0,7,3] [] [] t72620 = true := by
  decide +kernel
def t72619 : CertTree := (.advance 9 11 t110661)
theorem t72619_ok : checkTreeNode 12 85 10 [4,1,0,9,0,2,6,0,0,7,3] [] [] t72619 = true := by
  dsimp only [t72619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110661_ok]
  decide +kernel
def t72618 : CertTree := (.conflictDup 1 3 9 11)
theorem t72618_ok : checkTreeNode 12 85 10 [4,1,9,0,0,2,6,0,0,7,3] [] [] t72618 = true := by
  decide +kernel
def t72617 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72617_ok : checkTreeNode 12 85 10 [4,1,0,0,0,2,6,0,0,7,3] [9] [] t72617 = true := by
  decide +kernel
def t72616 : CertTree := (.dual 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] [])
theorem t72616_ok : checkTreeNode 12 85 10 [4,1,0,0,6,2,0,0,9,7,3] [] [] t72616 = true := by
  decide +kernel
def t72615 : CertTree := (.advance 9 11 t110660)
theorem t72615_ok : checkTreeNode 12 85 10 [4,1,0,0,6,2,0,9,0,7,3] [] [] t72615 = true := by
  dsimp only [t72615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110660_ok]
  decide +kernel
def t72614 : CertTree := (.dual 10000 [(3333,p 0x2e890838d1c318818c2),(3334,p 0x4210)] [])
theorem t72614_ok : checkTreeNode 12 85 10 [4,1,0,0,6,2,9,0,0,7,3] [] [] t72614 = true := by
  decide +kernel
def t72613 : CertTree := (.dual 10001 [(385,p 0xbaeb96730939441c83c718830c2),(384,p 0xbae992730839439c834618830c2),(1923,p 0x4a52)] [])
theorem t72613_ok : checkTreeNode 12 85 10 [4,1,0,9,6,2,0,0,0,7,3] [] [] t72613 = true := by
  decide +kernel
def t72612 : CertTree := (.conflictDup 1 3 9 11)
theorem t72612_ok : checkTreeNode 12 85 10 [4,1,9,0,6,2,0,0,0,7,3] [] [] t72612 = true := by
  decide +kernel
def t72611 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72611_ok : checkTreeNode 12 85 10 [4,1,0,0,6,2,0,0,0,7,3] [9] [] t72611 = true := by
  decide +kernel
def t72610 : CertTree := (.dual 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] [])
theorem t72610_ok : checkTreeNode 12 85 10 [4,1,0,6,0,2,0,9,8,7,3] [] [] t72610 = true := by
  decide +kernel
def t72609 : CertTree := (.advance 9 11 t110659)
theorem t72609_ok : checkTreeNode 12 85 10 [4,1,0,6,0,2,9,0,8,7,3] [] [] t72609 = true := by
  dsimp only [t72609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110659_ok]
  decide +kernel
def t72608 : CertTree := (.conflictDup 3 5 8 10)
theorem t72608_ok : checkTreeNode 12 85 10 [4,1,0,6,9,2,0,0,8,7,3] [] [] t72608 = true := by
  decide +kernel
def t72607 : CertTree := (.conflictDup 1 3 9 11)
theorem t72607_ok : checkTreeNode 12 85 10 [4,1,9,6,0,2,0,0,8,7,3] [] [] t72607 = true := by
  decide +kernel
def t72606 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72606_ok : checkTreeNode 12 85 10 [4,1,0,6,0,2,0,0,8,7,3] [9] [] t72606 = true := by
  decide +kernel
def t72605 : CertTree := (.dual 10003 [(278,p 0x172ce626494834618830c2),(1111,p 0x1120e61e314824418820c2)] [])
theorem t72605_ok : checkTreeNode 12 85 10 [4,1,0,6,0,2,0,9,7,8,3] [] [] t72605 = true := by
  decide +kernel
def t72604 : CertTree := (.conflictDup 5 7 9 11)
theorem t72604_ok : checkTreeNode 12 85 10 [4,1,0,6,0,2,9,0,7,8,3] [] [] t72604 = true := by
  decide +kernel
def t72603 : CertTree := (.conflictDup 4 6 9 11)
theorem t72603_ok : checkTreeNode 12 85 10 [4,1,0,6,9,2,0,0,7,8,3] [] [] t72603 = true := by
  decide +kernel
def t72602 : CertTree := (.conflictDup 2 4 8 10)
theorem t72602_ok : checkTreeNode 12 85 10 [4,1,9,6,0,2,0,0,7,8,3] [] [] t72602 = true := by
  decide +kernel
def t72601 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72601_ok : checkTreeNode 12 85 10 [4,1,0,6,0,2,0,0,7,8,3] [9] [] t72601 = true := by
  decide +kernel
def t39200 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t39200_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,8,6,7,3] [] [] t39200 = true := by
  decide +kernel
def t39199 : CertTree := (.conflictDup 5 7 9 11)
theorem t39199_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,8,0,6,7,3] [] [] t39199 = true := by
  decide +kernel
def t39198 : CertTree := (.conflictDup 4 6 9 11)
theorem t39198_ok : checkTreeNode 12 85 9 [4,1,0,0,8,2,0,0,6,7,3] [] [] t39198 = true := by
  decide +kernel
def t39197 : CertTree := (.branch false t72629 [(2,t72630),(4,t72631),(6,t72632),(7,t72633)])
theorem t39197_ok : checkTreeNode 12 85 9 [4,1,0,8,0,2,0,0,6,7,3] [] [] t39197 = true := by
  dsimp only [t39197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72629_ok,t72630_ok,t72631_ok,t72632_ok,t72633_ok]
  decide +kernel
def t39196 : CertTree := (.conflictDup 0 3 8 10)
theorem t39196_ok : checkTreeNode 12 85 9 [4,1,8,0,0,2,0,0,6,7,3] [] [] t39196 = true := by
  decide +kernel
def t39195 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39195_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,0,6,7,3] [8] [] t39195 = true := by
  decide +kernel
def t39194 : CertTree := (.dual 10 [(1,p 0x5c941c4a0c3cf24418820c2),(2,p 0x21081a48e18c4),(1,p 0x2108)] [])
theorem t39194_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,7,0,6,8,3] [] [] t39194 = true := by
  decide +kernel
def t39193 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t39193_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,7,8,6,0,3] [] [] t39193 = true := by
  decide +kernel
def t39192 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t39192_ok : checkTreeNode 12 85 9 [4,1,0,0,8,2,7,0,6,0,3] [] [] t39192 = true := by
  decide +kernel
def t39191 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t39191_ok : checkTreeNode 12 85 9 [4,1,0,8,0,2,7,0,6,0,3] [] [] t39191 = true := by
  decide +kernel
def t39190 : CertTree := (.conflictDup 1 3 5 7)
theorem t39190_ok : checkTreeNode 12 85 9 [4,1,8,0,0,2,7,0,6,0,3] [] [] t39190 = true := by
  decide +kernel
def t39189 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t39189_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,7,0,6,0,3] [8] [] t39189 = true := by
  decide +kernel
def t39188 : CertTree := (.branch false t72624 [(2,t72625),(4,t72626),(6,t72627),(7,t72628)])
theorem t39188_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,0,0,6,8,3] [] [] t39188 = true := by
  dsimp only [t39188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72624_ok,t72625_ok,t72626_ok,t72627_ok,t72628_ok]
  decide +kernel
def t39187 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t39187_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,0,8,6,0,3] [] [] t39187 = true := by
  decide +kernel
def t39186 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t39186_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,8,0,6,0,3] [] [] t39186 = true := by
  decide +kernel
def t39185 : CertTree := (.dual 9997 [(500,p 0x172d492eb94730939441c834618830c2),(333,p 0x172d492e992730839439c834618830c2)] [])
theorem t39185_ok : checkTreeNode 12 85 9 [4,1,0,7,8,2,0,0,6,0,3] [] [] t39185 = true := by
  decide +kernel
def t39184 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t39184_ok : checkTreeNode 12 85 9 [4,1,8,7,0,2,0,0,6,0,3] [] [] t39184 = true := by
  decide +kernel
def t39183 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39183_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,0,0,6,0,3] [8] [] t39183 = true := by
  decide +kernel
def t39182 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t39182_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,6,8,7,3] [] [] t39182 = true := by
  decide +kernel
def t39181 : CertTree := (.conflictDup 5 7 9 11)
theorem t39181_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,8,6,0,7,3] [] [] t39181 = true := by
  decide +kernel
def t39180 : CertTree := (.conflictDup 4 6 9 11)
theorem t39180_ok : checkTreeNode 12 85 9 [4,1,0,0,8,2,0,6,0,7,3] [] [] t39180 = true := by
  decide +kernel
def t39179 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t39179_ok : checkTreeNode 12 85 9 [4,1,0,8,0,2,0,6,0,7,3] [] [] t39179 = true := by
  decide +kernel
def t39178 : CertTree := (.dual 10002 [(476,p 0xb96941120e61e68841842082102),(953,p 0xb94941120e61e68841842082102),(476,p 0xa92941120e61a2108),(952,p 0x4a521ce71a2108)] [])
theorem t39178_ok : checkTreeNode 12 85 9 [4,1,8,0,0,2,0,6,0,7,3] [] [] t39178 = true := by
  decide +kernel
def t39177 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t39177_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,6,0,7,3] [8] [] t39177 = true := by
  decide +kernel
def t39176 : CertTree := (.advance 4 6 t72623)
theorem t39176_ok : checkTreeNode 12 85 9 [4,1,0,0,7,2,0,6,0,8,3] [] [] t39176 = true := by
  dsimp only [t39176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72623_ok]
  decide +kernel
def t39175 : CertTree := (.dual 10000 [(625,p 0x172d4916a41728e612728f34618830c2),(156,p 0x172d4916a41324e610728d34618820c2),(313,p 0x5ca52478e73091c318818c2),(2500,p 0x5294)] [])
theorem t39175_ok : checkTreeNode 12 85 9 [4,1,0,0,7,2,0,6,8,0,3] [] [] t39175 = true := by
  decide +kernel
def t39174 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t39174_ok : checkTreeNode 12 85 9 [4,1,0,0,7,2,8,6,0,0,3] [] [] t39174 = true := by
  decide +kernel
def t39173 : CertTree := (.dual 9998 [(278,p 0x175cb4a0b94730939441c834618830c2),(555,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t39173_ok : checkTreeNode 12 85 9 [4,1,0,8,7,2,0,6,0,0,3] [] [] t39173 = true := by
  decide +kernel
def t39172 : CertTree := (.conflictDup 1 3 4 6)
theorem t39172_ok : checkTreeNode 12 85 9 [4,1,8,0,7,2,0,6,0,0,3] [] [] t39172 = true := by
  decide +kernel
def t39171 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t39171_ok : checkTreeNode 12 85 9 [4,1,0,0,7,2,0,6,0,0,3] [8] [] t39171 = true := by
  decide +kernel
def t39170 : CertTree := (.branch false t72617 [(2,t72618),(3,t72619),(4,t72620),(7,t72621),(8,t72622)])
theorem t39170_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,6,0,0,7,3] [] [] t39170 = true := by
  dsimp only [t39170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72617_ok,t72618_ok,t72619_ok,t72620_ok,t72621_ok,t72622_ok]
  decide +kernel
def t39169 : CertTree := (.branch false t72611 [(2,t72612),(3,t72613),(6,t72614),(7,t72615),(8,t72616)])
theorem t39169_ok : checkTreeNode 12 85 9 [4,1,0,0,6,2,0,0,0,7,3] [] [] t39169 = true := by
  dsimp only [t39169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72611_ok,t72612_ok,t72613_ok,t72614_ok,t72615_ok,t72616_ok]
  decide +kernel
def t39168 : CertTree := (.branch false t72606 [(2,t72607),(4,t72608),(6,t72609),(7,t72610)])
theorem t39168_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,0,0,8,7,3] [] [] t39168 = true := by
  dsimp only [t39168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72606_ok,t72607_ok,t72608_ok,t72609_ok,t72610_ok]
  decide +kernel
def t39167 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t39167_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,0,8,0,7,3] [] [] t39167 = true := by
  decide +kernel
def t39166 : CertTree := (.conflictDup 5 7 9 11)
theorem t39166_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,8,0,0,7,3] [] [] t39166 = true := by
  decide +kernel
def t39165 : CertTree := (.conflictDup 4 6 9 11)
theorem t39165_ok : checkTreeNode 12 85 9 [4,1,0,6,8,2,0,0,0,7,3] [] [] t39165 = true := by
  decide +kernel
def t39164 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t39164_ok : checkTreeNode 12 85 9 [4,1,8,6,0,2,0,0,0,7,3] [] [] t39164 = true := by
  decide +kernel
def t39163 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t39163_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,0,0,0,7,3] [8] [] t39163 = true := by
  decide +kernel
def t39162 : CertTree := (.branch false t72601 [(2,t72602),(4,t72603),(6,t72604),(7,t72605)])
theorem t39162_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,0,0,7,8,3] [] [] t39162 = true := by
  dsimp only [t39162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72601_ok,t72602_ok,t72603_ok,t72604_ok,t72605_ok]
  decide +kernel
def t39161 : CertTree := (.dual 9997 [(208,p 0x172d4916a41728e626414834618830c2),(834,p 0x172d4916a41320e61e314824418820c2),(416,p 0x172d4916a41120e61e314824418820c2),(625,p 0xa528294a)] [])
theorem t39161_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,0,8,7,0,3] [] [] t39161 = true := by
  decide +kernel
def t39160 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t39160_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,8,0,7,0,3] [] [] t39160 = true := by
  decide +kernel
def t39159 : CertTree := (.dual 9997 [(500,p 0x172d492eb94730939441c834618830c2),(333,p 0x172d492e992730839439c834618830c2)] [])
theorem t39159_ok : checkTreeNode 12 85 9 [4,1,0,6,8,2,0,0,7,0,3] [] [] t39159 = true := by
  decide +kernel
def t39158 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t39158_ok : checkTreeNode 12 85 9 [4,1,8,6,0,2,0,0,7,0,3] [] [] t39158 = true := by
  decide +kernel
def t39157 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39157_ok : checkTreeNode 12 85 9 [4,1,0,6,0,2,0,0,7,0,3] [8] [] t39157 = true := by
  decide +kernel
def t19457 : CertTree := (.branch false t39195 [(2,t39196),(3,t39197),(4,t39198),(6,t39199),(7,t39200)])
theorem t19457_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,0,6,7,3] [] [] t19457 = true := by
  dsimp only [t19457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39195_ok,t39196_ok,t39197_ok,t39198_ok,t39199_ok,t39200_ok]
  decide +kernel
def t19456 : CertTree := (.dual 9998 [(333,p 0x2e5a922d482e59cc4cf34618830c2),(500,p 0x2e5a922d482241cc3cd24418820c2),(500,p 0x2e5a922d482241cc3cd24418818c2),(167,p 0x172d491e39cc3491c318818c2)] [])
theorem t19456_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,7,6,0,3] [] [] t19456 = true := by
  decide +kernel
def t19455 : CertTree := (.branch false t39189 [(2,t39190),(3,t39191),(4,t39192),(7,t39193),(9,t39194)])
theorem t19455_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,7,0,6,0,3] [] [] t19455 = true := by
  dsimp only [t19455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39189_ok,t39190_ok,t39191_ok,t39192_ok,t39193_ok,t39194_ok]
  decide +kernel
def t19454 : CertTree := (.dual 10006 [(556,p 0x2e5a925d72ce612728f34618830c2),(833,p 0x172d492678e730d1c318818c2),(278,p 0x172d492678e73091c318818c2)] [])
theorem t19454_ok : checkTreeNode 12 85 8 [4,1,0,0,7,2,0,0,6,0,3] [] [] t19454 = true := by
  decide +kernel
def t19453 : CertTree := (.branch false t39183 [(2,t39184),(4,t39185),(6,t39186),(7,t39187),(9,t39188)])
theorem t19453_ok : checkTreeNode 12 85 8 [4,1,0,7,0,2,0,0,6,0,3] [] [] t19453 = true := by
  dsimp only [t19453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39183_ok,t39184_ok,t39185_ok,t39186_ok,t39187_ok,t39188_ok]
  decide +kernel
def t19452 : CertTree := (.dual 9999 [(236,p 0x2e5a925d324e62268c41862082902),(236,p 0x2e5a925d324e61e68a41852082902),(473,p 0x2e5a924d320e61e58841842082102),(315,p 0x2e5a924d11ce61a58841842082102),(1338,p 0x2e52924cf1ce61a2108)] [])
theorem t19452_ok : checkTreeNode 12 85 8 [4,1,7,0,0,2,0,0,6,0,3] [] [] t19452 = true := by
  decide +kernel
def t19451 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t19451_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,0,6,0,3] [7] [] t19451 = true := by
  decide +kernel
def t19450 : CertTree := (.branch false t39177 [(2,t39178),(3,t39179),(4,t39180),(6,t39181),(8,t39182)])
theorem t19450_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,6,0,7,3] [] [] t19450 = true := by
  dsimp only [t19450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39177_ok,t39178_ok,t39179_ok,t39180_ok,t39181_ok,t39182_ok]
  decide +kernel
def t19449 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482649cc44d24418820c2),(1111,p 0x2e5a922d482241cc3cd24418820c2)] [])
theorem t19449_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,6,7,0,3] [] [] t19449 = true := by
  decide +kernel
def t19448 : CertTree := (.dual 9996 [(370,p 0x2eb96940b49c5a4c4d134618830c2),(741,p 0x175ca4a04a4e3cd24418820c2),(370,p 0xba64a503491c318818c2)] [])
theorem t19448_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,7,6,0,0,3] [] [] t19448 = true := by
  decide +kernel
def t19447 : CertTree := (.branch false t39171 [(2,t39172),(3,t39173),(6,t39174),(8,t39175),(9,t39176)])
theorem t19447_ok : checkTreeNode 12 85 8 [4,1,0,0,7,2,0,6,0,0,3] [] [] t19447 = true := by
  dsimp only [t19447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39171_ok,t39172_ok,t39173_ok,t39174_ok,t39175_ok,t39176_ok]
  decide +kernel
def t19446 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t19446_ok : checkTreeNode 12 85 8 [4,1,0,7,0,2,0,6,0,0,3] [] [] t19446 = true := by
  decide +kernel
def t19445 : CertTree := (.dual 20 [(1,p 0x2eb96941324e62268841842082102),(2,p 0x2eb94941120e61e68841842082102),(2,p 0x2e4a521ce71a2108)] [])
theorem t19445_ok : checkTreeNode 12 85 8 [4,1,7,0,0,2,0,6,0,0,3] [] [] t19445 = true := by
  decide +kernel
def t19444 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t19444_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,6,0,0,3] [7] [] t19444 = true := by
  decide +kernel
def t19443 : CertTree := (.advance 5 7 t39170)
theorem t19443_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,6,0,0,7,3] [] [] t19443 = true := by
  dsimp only [t19443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39170_ok]
  decide +kernel
def t19442 : CertTree := (.dual 10005 [(286,p 0x2e5a925cb41c5a0c4d13c718830c2),(95,p 0x2e5a925c941c4a0c3cd24418820c2),(762,p 0x2e5a924c941c420c3cd24418820c2),(286,p 0x2e5a924c841c420c3c91c318818c2),(2381,p 0x5294)] [])
theorem t19442_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,6,0,7,0,3] [] [] t19442 = true := by
  decide +kernel
def t19441 : CertTree := (.dual 9996 [(370,p 0x2eb96940b49c5a4c4d134618830c2),(741,p 0x175ca4a04a4e3cd24418820c2),(370,p 0xba64a503491c318818c2)] [])
theorem t19441_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,6,7,0,0,3] [] [] t19441 = true := by
  decide +kernel
def t19440 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t19440_ok : checkTreeNode 12 85 8 [4,1,0,0,7,2,6,0,0,0,3] [] [] t19440 = true := by
  decide +kernel
def t19439 : CertTree := (.dual 10002 [(1111,p 0x2ebae4a0e21061e394824418820c2),(556,p 0x2eba6420e21061e394824418820c2)] [])
theorem t19439_ok : checkTreeNode 12 85 8 [4,1,0,7,0,2,6,0,0,0,3] [] [] t19439 = true := by
  decide +kernel
def t19438 : CertTree := (.conflictDup 1 3 5 7)
theorem t19438_ok : checkTreeNode 12 85 8 [4,1,7,0,0,2,6,0,0,0,3] [] [] t19438 = true := by
  decide +kernel
def t19437 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t19437_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,6,0,0,0,3] [7] [] t19437 = true := by
  decide +kernel
def t19436 : CertTree := (.advance 4 6 t39169)
theorem t19436_ok : checkTreeNode 12 85 8 [4,1,0,0,6,2,0,0,0,7,3] [] [] t19436 = true := by
  dsimp only [t19436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39169_ok]
  decide +kernel
def t19435 : CertTree := (.dual 10002 [(513,p 0x2e5a925d724e612728f34618830c2),(513,p 0x2e5a925511ce60e728d1c318818c2),(256,p 0x2e5a924cf1ce60e728d1c318818c2),(513,p 0x172d492678e730b1c318818c2),(256,p 0xa5284210)] [])
theorem t19435_ok : checkTreeNode 12 85 8 [4,1,0,0,6,2,0,0,7,0,3] [] [] t19435 = true := by
  decide +kernel
def t19434 : CertTree := (.dual 9999 [(769,p 0x2eb96941728e612728f34618830c2),(385,p 0x1725290e18c4),(384,p 0x2a4a52),(1924,p 0x5294)] [])
theorem t19434_ok : checkTreeNode 12 85 8 [4,1,0,0,6,2,0,7,0,0,3] [] [] t19434 = true := by
  decide +kernel
def t19433 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t19433_ok : checkTreeNode 12 85 8 [4,1,0,0,6,2,7,0,0,0,3] [] [] t19433 = true := by
  decide +kernel
def t19432 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19432_ok : checkTreeNode 12 85 8 [4,1,0,7,6,2,0,0,0,0,3] [] [] t19432 = true := by
  decide +kernel
def t19431 : CertTree := (.conflictDup 1 3 4 6)
theorem t19431_ok : checkTreeNode 12 85 8 [4,1,7,0,6,2,0,0,0,0,3] [] [] t19431 = true := by
  decide +kernel
def t19430 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19430_ok : checkTreeNode 12 85 8 [4,1,0,0,6,2,0,0,0,0,3] [7] [] t19430 = true := by
  decide +kernel
def t19429 : CertTree := (.branch false t39163 [(2,t39164),(4,t39165),(6,t39166),(7,t39167),(8,t39168)])
theorem t19429_ok : checkTreeNode 12 85 8 [4,1,0,6,0,2,0,0,0,7,3] [] [] t19429 = true := by
  dsimp only [t19429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39163_ok,t39164_ok,t39165_ok,t39166_ok,t39167_ok,t39168_ok]
  decide +kernel
def t19428 : CertTree := (.branch false t39157 [(2,t39158),(4,t39159),(6,t39160),(7,t39161),(9,t39162)])
theorem t19428_ok : checkTreeNode 12 85 8 [4,1,0,6,0,2,0,0,7,0,3] [] [] t19428 = true := by
  dsimp only [t19428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39157_ok,t39158_ok,t39159_ok,t39160_ok,t39161_ok,t39162_ok]
  decide +kernel
def t19427 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t19427_ok : checkTreeNode 12 85 8 [4,1,0,6,0,2,0,7,0,0,3] [] [] t19427 = true := by
  decide +kernel
def t19426 : CertTree := (.dual 10002 [(1111,p 0x2ebae4a0e21061e394824418820c2),(556,p 0x2eba6420e21061e394824418820c2)] [])
theorem t19426_ok : checkTreeNode 12 85 8 [4,1,0,6,0,2,7,0,0,0,3] [] [] t19426 = true := by
  decide +kernel
def t19425 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19425_ok : checkTreeNode 12 85 8 [4,1,0,6,7,2,0,0,0,0,3] [] [] t19425 = true := by
  decide +kernel
def t19424 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19424_ok : checkTreeNode 12 85 8 [4,1,7,6,0,2,0,0,0,0,3] [] [] t19424 = true := by
  decide +kernel
def t19423 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19423_ok : checkTreeNode 12 85 8 [4,1,0,6,0,2,0,0,0,0,3] [7] [] t19423 = true := by
  decide +kernel
def t8940 : CertTree := (.branch false t19451 [(2,t19452),(3,t19453),(4,t19454),(6,t19455),(7,t19456),(9,t19457)])
theorem t8940_ok : checkTreeNode 12 85 7 [4,1,0,0,0,2,0,0,6,0,3] [] [] t8940 = true := by
  dsimp only [t8940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19451_ok,t19452_ok,t19453_ok,t19454_ok,t19455_ok,t19456_ok,t19457_ok]
  decide +kernel
def t8939 : CertTree := (.branch false t19444 [(2,t19445),(3,t19446),(4,t19447),(6,t19448),(8,t19449),(9,t19450)])
theorem t8939_ok : checkTreeNode 12 85 7 [4,1,0,0,0,2,0,6,0,0,3] [] [] t8939 = true := by
  dsimp only [t8939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19444_ok,t19445_ok,t19446_ok,t19447_ok,t19448_ok,t19449_ok,t19450_ok]
  decide +kernel
def t8938 : CertTree := (.branch false t19437 [(2,t19438),(3,t19439),(4,t19440),(7,t19441),(8,t19442),(9,t19443)])
theorem t8938_ok : checkTreeNode 12 85 7 [4,1,0,0,0,2,6,0,0,0,3] [] [] t8938 = true := by
  dsimp only [t8938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19437_ok,t19438_ok,t19439_ok,t19440_ok,t19441_ok,t19442_ok,t19443_ok]
  decide +kernel
def t8937 : CertTree := (.branch false t19430 [(2,t19431),(3,t19432),(6,t19433),(7,t19434),(8,t19435),(9,t19436)])
theorem t8937_ok : checkTreeNode 12 85 7 [4,1,0,0,6,2,0,0,0,0,3] [] [] t8937 = true := by
  dsimp only [t8937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19430_ok,t19431_ok,t19432_ok,t19433_ok,t19434_ok,t19435_ok,t19436_ok]
  decide +kernel
def t8936 : CertTree := (.branch false t19423 [(2,t19424),(4,t19425),(6,t19426),(7,t19427),(8,t19428),(9,t19429)])
theorem t8936_ok : checkTreeNode 12 85 7 [4,1,0,6,0,2,0,0,0,0,3] [] [] t8936 = true := by
  dsimp only [t8936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19423_ok,t19424_ok,t19425_ok,t19426_ok,t19427_ok,t19428_ok,t19429_ok]
  decide +kernel
end Pure12L85
