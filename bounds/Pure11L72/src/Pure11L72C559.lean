import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199502 : CertTree := (.conflictDup 3 5 6 8)
theorem t199502_ok : checkTreeNode 11 72 13 [3,1,0,9,8,2,12,5,6,7] [] [] t199502 = true := by
  decide +kernel
def t199501 : CertTree := (.conflictDup 1 3 8 10)
theorem t199501_ok : checkTreeNode 11 72 13 [3,1,12,9,8,2,0,5,6,7] [] [] t199501 = true := by
  decide +kernel
def t199500 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199500_ok : checkTreeNode 11 72 13 [3,1,0,9,8,2,0,5,6,7] [12] [] t199500 = true := by
  decide +kernel
def t172259 : CertTree := (.conflictDup 5 7 8 10)
theorem t172259_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,11,5,7,6] [] [] t172259 = true := by
  decide +kernel
def t172258 : CertTree := (.conflictDup 1 3 7 9)
theorem t172258_ok : checkTreeNode 11 72 12 [3,1,11,9,8,2,0,5,7,6] [] [] t172258 = true := by
  decide +kernel
def t172257 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172257_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,0,5,7,6] [11] [] t172257 = true := by
  decide +kernel
def t172256 : CertTree := (.branch false t199500 [(2,t199501),(6,t199502)])
theorem t172256_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,0,5,6,7] [] [] t172256 = true := by
  dsimp only [t172256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199500_ok,t199501_ok,t199502_ok]
  decide +kernel
def t137042 : CertTree := (.branch false t172257 [(2,t172258),(6,t172259)])
theorem t137042_ok : checkTreeNode 11 72 11 [3,1,0,9,8,2,0,5,7,6] [] [] t137042 = true := by
  dsimp only [t137042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172257_ok,t172258_ok,t172259_ok]
  decide +kernel
def t137041 : CertTree := (.conflictDup 5 7 7 9)
theorem t137041_ok : checkTreeNode 11 72 11 [3,1,0,8,9,2,10,5,7,6] [] [] t137041 = true := by
  decide +kernel
def t137040 : CertTree := (.conflictDup 2 4 7 10)
theorem t137040_ok : checkTreeNode 11 72 11 [3,1,10,8,9,2,0,5,7,6] [] [] t137040 = true := by
  decide +kernel
def t137039 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137039_ok : checkTreeNode 11 72 11 [3,1,0,8,9,2,0,5,7,6] [10] [] t137039 = true := by
  decide +kernel
def t137038 : CertTree := (.conflictDup 4 7 7 10)
theorem t137038_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,10,5,8,6] [] [] t137038 = true := by
  decide +kernel
def t137037 : CertTree := (.conflictDup 3 6 7 10)
theorem t137037_ok : checkTreeNode 11 72 11 [3,1,0,10,7,2,0,5,8,6] [] [] t137037 = true := by
  decide +kernel
def t137036 : CertTree := (.conflictDup 0 3 8 10)
theorem t137036_ok : checkTreeNode 11 72 11 [3,1,10,0,7,2,0,5,8,6] [] [] t137036 = true := by
  decide +kernel
def t137035 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137035_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,0,5,8,6] [10] [] t137035 = true := by
  decide +kernel
def t137034 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t137034_ok : checkTreeNode 11 72 11 [3,1,0,7,9,2,10,5,8,6] [] [] t137034 = true := by
  decide +kernel
def t137033 : CertTree := (.conflictDup 0 3 8 10)
theorem t137033_ok : checkTreeNode 11 72 11 [3,1,10,7,9,2,0,5,8,6] [] [] t137033 = true := by
  decide +kernel
def t137032 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137032_ok : checkTreeNode 11 72 11 [3,1,0,7,9,2,0,5,8,6] [10] [] t137032 = true := by
  decide +kernel
def t137031 : CertTree := (.conflictDup 6 8 8 10)
theorem t137031_ok : checkTreeNode 11 72 11 [3,1,7,0,0,2,10,5,9,6] [] [] t137031 = true := by
  decide +kernel
def t137030 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t137030_ok : checkTreeNode 11 72 11 [3,1,7,0,10,2,0,5,9,6] [] [] t137030 = true := by
  decide +kernel
def t137029 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t137029_ok : checkTreeNode 11 72 11 [3,1,7,10,0,2,0,5,9,6] [] [] t137029 = true := by
  decide +kernel
def t137028 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t137028_ok : checkTreeNode 11 72 11 [3,1,7,0,0,2,0,5,9,6] [10] [] t137028 = true := by
  decide +kernel
def t137027 : CertTree := (.advance 7 9 t172256)
theorem t137027_ok : checkTreeNode 11 72 11 [3,1,0,9,8,2,0,5,6,7] [] [] t137027 = true := by
  dsimp only [t137027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172256_ok]
  decide +kernel
def t137026 : CertTree := (.conflictDup 4 7 7 10)
theorem t137026_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,10,5,6,8] [] [] t137026 = true := by
  decide +kernel
def t137025 : CertTree := (.conflictDup 3 6 7 10)
theorem t137025_ok : checkTreeNode 11 72 11 [3,1,0,10,7,2,0,5,6,8] [] [] t137025 = true := by
  decide +kernel
def t137024 : CertTree := (.conflictDup 0 3 8 10)
theorem t137024_ok : checkTreeNode 11 72 11 [3,1,10,0,7,2,0,5,6,8] [] [] t137024 = true := by
  decide +kernel
def t137023 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137023_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,0,5,6,8] [10] [] t137023 = true := by
  decide +kernel
def t137022 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t137022_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,10,5,9,7] [] [] t137022 = true := by
  decide +kernel
def t137021 : CertTree := (.conflictDup 3 5 8 10)
theorem t137021_ok : checkTreeNode 11 72 11 [3,1,0,10,6,2,0,5,9,7] [] [] t137021 = true := by
  decide +kernel
def t137020 : CertTree := (.conflictDup 0 3 7 9)
theorem t137020_ok : checkTreeNode 11 72 11 [3,1,10,0,6,2,0,5,9,7] [] [] t137020 = true := by
  decide +kernel
def t137019 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137019_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,0,5,9,7] [10] [] t137019 = true := by
  decide +kernel
def t98133 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t98133_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,9,5,7,6] [] [] t98133 = true := by
  decide +kernel
def t98132 : CertTree := (.advance 4 6 t137042)
theorem t98132_ok : checkTreeNode 11 72 10 [3,1,0,9,8,2,0,5,7,6] [] [] t98132 = true := by
  dsimp only [t98132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137042_ok]
  decide +kernel
def t98131 : CertTree := (.conflictDup 0 3 8 10)
theorem t98131_ok : checkTreeNode 11 72 10 [3,1,9,0,8,2,0,5,7,6] [] [] t98131 = true := by
  decide +kernel
def t98130 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98130_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,0,5,7,6] [9] [] t98130 = true := by
  decide +kernel
def t98129 : CertTree := (.dual 10000 [(116,p 0x2a41483c718830c2),(465,p 0x22394824418820c2),(931,p 0x1e314824418820c2)] [])
theorem t98129_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,9,5,7,6] [] [] t98129 = true := by
  decide +kernel
def t98128 : CertTree := (.branch false t137039 [(2,t137040),(6,t137041)])
theorem t98128_ok : checkTreeNode 11 72 10 [3,1,0,8,9,2,0,5,7,6] [] [] t98128 = true := by
  dsimp only [t98128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137039_ok,t137040_ok,t137041_ok]
  decide +kernel
def t98127 : CertTree := (.conflictDup 0 3 8 10)
theorem t98127_ok : checkTreeNode 11 72 10 [3,1,9,8,0,2,0,5,7,6] [] [] t98127 = true := by
  decide +kernel
def t98126 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98126_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,0,5,7,6] [9] [] t98126 = true := by
  decide +kernel
def t98125 : CertTree := (.branch false t137035 [(2,t137036),(3,t137037),(6,t137038)])
theorem t98125_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,0,5,8,6] [] [] t98125 = true := by
  dsimp only [t98125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137035_ok,t137036_ok,t137037_ok,t137038_ok]
  decide +kernel
def t98124 : CertTree := (.conflictDup 6 8 8 10)
theorem t98124_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,9,5,8,6] [] [] t98124 = true := by
  decide +kernel
def t98123 : CertTree := (.branch false t137032 [(2,t137033),(6,t137034)])
theorem t98123_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,0,5,8,6] [] [] t98123 = true := by
  dsimp only [t98123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137032_ok,t137033_ok,t137034_ok]
  decide +kernel
def t98122 : CertTree := (.conflictDup 0 3 7 9)
theorem t98122_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,0,5,8,6] [] [] t98122 = true := by
  decide +kernel
def t98121 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98121_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,0,5,8,6] [9] [] t98121 = true := by
  decide +kernel
def t98120 : CertTree := (.conflictDup 3 5 8 10)
theorem t98120_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,5,9,6] [] [] t98120 = true := by
  decide +kernel
def t98119 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t98119_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,9,5,0,6] [] [] t98119 = true := by
  decide +kernel
def t98118 : CertTree := (.conflictDup 1 3 4 6)
theorem t98118_ok : checkTreeNode 11 72 10 [3,1,9,7,8,2,0,5,0,6] [] [] t98118 = true := by
  decide +kernel
def t98117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98117_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,5,0,6] [9] [] t98117 = true := by
  decide +kernel
def t98116 : CertTree := (.branch false t137028 [(3,t137029),(4,t137030),(6,t137031)])
theorem t98116_ok : checkTreeNode 11 72 10 [3,1,7,0,0,2,0,5,9,6] [] [] t98116 = true := by
  dsimp only [t98116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137028_ok,t137029_ok,t137030_ok,t137031_ok]
  decide +kernel
def t98115 : CertTree := (.conflictDup 0 3 5 7)
theorem t98115_ok : checkTreeNode 11 72 10 [3,1,7,0,0,2,9,5,0,6] [] [] t98115 = true := by
  decide +kernel
def t98114 : CertTree := (.conflictDup 0 3 4 6)
theorem t98114_ok : checkTreeNode 11 72 10 [3,1,7,0,9,2,0,5,0,6] [] [] t98114 = true := by
  decide +kernel
def t98113 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t98113_ok : checkTreeNode 11 72 10 [3,1,7,9,0,2,0,5,0,6] [] [] t98113 = true := by
  decide +kernel
def t98112 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98112_ok : checkTreeNode 11 72 10 [3,1,7,0,0,2,0,5,0,6] [9] [] t98112 = true := by
  decide +kernel
def t98111 : CertTree := (.conflictDup 5 7 7 9)
theorem t98111_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,9,5,6,7] [] [] t98111 = true := by
  decide +kernel
def t98110 : CertTree := (.advance 4 6 t137027)
theorem t98110_ok : checkTreeNode 11 72 10 [3,1,0,9,8,2,0,5,6,7] [] [] t98110 = true := by
  dsimp only [t98110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137027_ok]
  decide +kernel
def t98109 : CertTree := (.conflictDup 0 3 8 10)
theorem t98109_ok : checkTreeNode 11 72 10 [3,1,9,0,8,2,0,5,6,7] [] [] t98109 = true := by
  decide +kernel
def t98108 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98108_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,0,5,6,7] [9] [] t98108 = true := by
  decide +kernel
def t98107 : CertTree := (.conflictDup 5 7 7 9)
theorem t98107_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,9,5,6,7] [] [] t98107 = true := by
  decide +kernel
def t98106 : CertTree := (.conflictDup 4 6 7 9)
theorem t98106_ok : checkTreeNode 11 72 10 [3,1,0,8,9,2,0,5,6,7] [] [] t98106 = true := by
  decide +kernel
def t98105 : CertTree := (.conflictDup 0 3 8 10)
theorem t98105_ok : checkTreeNode 11 72 10 [3,1,9,8,0,2,0,5,6,7] [] [] t98105 = true := by
  decide +kernel
def t98104 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98104_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,0,5,6,7] [9] [] t98104 = true := by
  decide +kernel
def t98103 : CertTree := (.branch false t137023 [(2,t137024),(3,t137025),(6,t137026)])
theorem t98103_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,0,5,6,8] [] [] t98103 = true := by
  dsimp only [t98103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137023_ok,t137024_ok,t137025_ok,t137026_ok]
  decide +kernel
def t98102 : CertTree := (.conflictDup 6 8 8 10)
theorem t98102_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,9,5,6,8] [] [] t98102 = true := by
  decide +kernel
def t98101 : CertTree := (.conflictDup 4 6 7 9)
theorem t98101_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,0,5,6,8] [] [] t98101 = true := by
  decide +kernel
def t98100 : CertTree := (.dual 4 [(1,p 0x1120e61a2948),(1,p 0x294a)] [])
theorem t98100_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,0,5,6,8] [] [] t98100 = true := by
  decide +kernel
def t98099 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98099_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,0,5,6,8] [9] [] t98099 = true := by
  decide +kernel
def t98098 : CertTree := (.branch false t137019 [(2,t137020),(3,t137021),(6,t137022)])
theorem t98098_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,5,9,7] [] [] t98098 = true := by
  dsimp only [t98098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137019_ok,t137020_ok,t137021_ok,t137022_ok]
  decide +kernel
def t98097 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t98097_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,9,5,0,7] [] [] t98097 = true := by
  decide +kernel
def t98096 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t98096_ok : checkTreeNode 11 72 10 [3,1,0,9,6,2,0,5,0,7] [] [] t98096 = true := by
  decide +kernel
def t98095 : CertTree := (.dual 9997 [(714,p 0x54a4a0a94730a39488c41862083102),(2857,p 0x4a52)] [])
theorem t98095_ok : checkTreeNode 11 72 10 [3,1,9,0,6,2,0,5,0,7] [] [] t98095 = true := by
  decide +kernel
def t98094 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t98094_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,5,0,7] [9] [] t98094 = true := by
  decide +kernel
def t98093 : CertTree := (.dual 10000 [(116,p 0x2a41483c718830c2),(465,p 0x22394824418820c2),(931,p 0x1e314824418820c2)] [])
theorem t98093_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,9,5,8,7] [] [] t98093 = true := by
  decide +kernel
def t98092 : CertTree := (.conflictDup 3 5 8 10)
theorem t98092_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,0,5,8,7] [] [] t98092 = true := by
  decide +kernel
def t98091 : CertTree := (.conflictDup 2 4 8 10)
theorem t98091_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,0,5,8,7] [] [] t98091 = true := by
  decide +kernel
def t98090 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98090_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,0,5,8,7] [9] [] t98090 = true := by
  decide +kernel
def t98089 : CertTree := (.dual 10000 [(116,p 0x2a41483c718830c2),(465,p 0x22394824418820c2),(931,p 0x1e314824418820c2)] [])
theorem t98089_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,9,5,7,8] [] [] t98089 = true := by
  decide +kernel
def t98088 : CertTree := (.conflictDup 3 5 8 10)
theorem t98088_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,0,5,7,8] [] [] t98088 = true := by
  decide +kernel
def t98087 : CertTree := (.conflictDup 2 4 8 10)
theorem t98087_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,0,5,7,8] [] [] t98087 = true := by
  decide +kernel
def t98086 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98086_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,0,5,7,8] [9] [] t98086 = true := by
  decide +kernel
def t60235 : CertTree := (.conflictDup 6 8 8 10)
theorem t60235_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,8,5,7,6] [] [] t60235 = true := by
  decide +kernel
def t60234 : CertTree := (.branch false t98130 [(2,t98131),(3,t98132),(6,t98133)])
theorem t60234_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,0,5,7,6] [] [] t60234 = true := by
  dsimp only [t60234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98130_ok,t98131_ok,t98132_ok,t98133_ok]
  decide +kernel
def t60233 : CertTree := (.branch false t98126 [(2,t98127),(4,t98128),(6,t98129)])
theorem t60233_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,0,5,7,6] [] [] t60233 = true := by
  dsimp only [t60233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98126_ok,t98127_ok,t98128_ok,t98129_ok]
  decide +kernel
def t60232 : CertTree := (.conflictDup 0 3 7 9)
theorem t60232_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,0,5,7,6] [] [] t60232 = true := by
  decide +kernel
def t60231 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60231_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,0,5,7,6] [8] [] t60231 = true := by
  decide +kernel
def t60230 : CertTree := (.advance 4 6 t98125)
theorem t60230_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,5,8,6] [] [] t60230 = true := by
  dsimp only [t60230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98125_ok]
  decide +kernel
def t60229 : CertTree := (.dual 9999 [(1111,p 0x2a5250252712930f24418820c2),(370,p 0x2a5250252712930b24418820c2),(371,p 0xa9294091c318818c2)] [])
theorem t60229_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,8,5,0,6] [] [] t60229 = true := by
  decide +kernel
def t60228 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t60228_ok : checkTreeNode 11 72 9 [3,1,0,8,7,2,0,5,0,6] [] [] t60228 = true := by
  decide +kernel
def t60227 : CertTree := (.conflictDup 1 3 4 6)
theorem t60227_ok : checkTreeNode 11 72 9 [3,1,8,0,7,2,0,5,0,6] [] [] t60227 = true := by
  decide +kernel
def t60226 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60226_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,5,0,6] [8] [] t60226 = true := by
  decide +kernel
def t60225 : CertTree := (.branch false t98121 [(2,t98122),(4,t98123),(6,t98124)])
theorem t60225_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,5,8,6] [] [] t60225 = true := by
  dsimp only [t60225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98121_ok,t98122_ok,t98123_ok,t98124_ok]
  decide +kernel
def t60224 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t60224_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,8,5,0,6] [] [] t60224 = true := by
  decide +kernel
def t60223 : CertTree := (.branch false t98117 [(2,t98118),(6,t98119),(8,t98120)])
theorem t60223_ok : checkTreeNode 11 72 9 [3,1,0,7,8,2,0,5,0,6] [] [] t60223 = true := by
  dsimp only [t60223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98117_ok,t98118_ok,t98119_ok,t98120_ok]
  decide +kernel
def t60222 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60222_ok : checkTreeNode 11 72 9 [3,1,8,7,0,2,0,5,0,6] [] [] t60222 = true := by
  decide +kernel
def t60221 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60221_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,5,0,6] [8] [] t60221 = true := by
  decide +kernel
def t60220 : CertTree := (.branch false t98112 [(3,t98113),(4,t98114),(6,t98115),(8,t98116)])
theorem t60220_ok : checkTreeNode 11 72 9 [3,1,7,0,0,2,0,5,0,6] [] [] t60220 = true := by
  dsimp only [t60220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98112_ok,t98113_ok,t98114_ok,t98115_ok,t98116_ok]
  decide +kernel
def t60219 : CertTree := (.conflictDup 6 8 8 10)
theorem t60219_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,8,5,6,7] [] [] t60219 = true := by
  decide +kernel
def t60218 : CertTree := (.branch false t98108 [(2,t98109),(3,t98110),(6,t98111)])
theorem t60218_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,0,5,6,7] [] [] t60218 = true := by
  dsimp only [t60218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98108_ok,t98109_ok,t98110_ok,t98111_ok]
  decide +kernel
def t60217 : CertTree := (.branch false t98104 [(2,t98105),(4,t98106),(6,t98107)])
theorem t60217_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,0,5,6,7] [] [] t60217 = true := by
  dsimp only [t60217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98104_ok,t98105_ok,t98106_ok,t98107_ok]
  decide +kernel
def t60216 : CertTree := (.dual 4 [(1,p 0x890730d24420c2104),(1,p 0x1a2108)] [])
theorem t60216_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,0,5,6,7] [] [] t60216 = true := by
  decide +kernel
def t60215 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60215_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,0,5,6,7] [8] [] t60215 = true := by
  decide +kernel
def t60214 : CertTree := (.advance 4 6 t98103)
theorem t60214_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,5,6,8] [] [] t60214 = true := by
  dsimp only [t60214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98103_ok]
  decide +kernel
def t60213 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t60213_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,8,5,6,0] [] [] t60213 = true := by
  decide +kernel
def t60212 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60212_ok : checkTreeNode 11 72 9 [3,1,0,8,7,2,0,5,6,0] [] [] t60212 = true := by
  decide +kernel
def t60211 : CertTree := (.conflictDup 1 3 4 6)
theorem t60211_ok : checkTreeNode 11 72 9 [3,1,8,0,7,2,0,5,6,0] [] [] t60211 = true := by
  decide +kernel
def t60210 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t60210_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,5,6,0] [8] [] t60210 = true := by
  decide +kernel
def t60209 : CertTree := (.branch false t98099 [(2,t98100),(4,t98101),(6,t98102)])
theorem t60209_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,5,6,8] [] [] t60209 = true := by
  dsimp only [t60209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98099_ok,t98100_ok,t98101_ok,t98102_ok]
  decide +kernel
def t60208 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t60208_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,8,5,6,0] [] [] t60208 = true := by
  decide +kernel
def t60207 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60207_ok : checkTreeNode 11 72 9 [3,1,0,7,8,2,0,5,6,0] [] [] t60207 = true := by
  decide +kernel
def t60206 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60206_ok : checkTreeNode 11 72 9 [3,1,8,7,0,2,0,5,6,0] [] [] t60206 = true := by
  decide +kernel
def t60205 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60205_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,5,6,0] [8] [] t60205 = true := by
  decide +kernel
def t60204 : CertTree := (.branch false t98094 [(2,t98095),(3,t98096),(6,t98097),(8,t98098)])
theorem t60204_ok : checkTreeNode 11 72 9 [3,1,0,0,6,2,0,5,0,7] [] [] t60204 = true := by
  dsimp only [t60204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98094_ok,t98095_ok,t98096_ok,t98097_ok,t98098_ok]
  decide +kernel
def t60203 : CertTree := (.branch false t98090 [(2,t98091),(4,t98092),(6,t98093)])
theorem t60203_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,5,8,7] [] [] t60203 = true := by
  dsimp only [t60203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98090_ok,t98091_ok,t98092_ok,t98093_ok]
  decide +kernel
def t60202 : CertTree := (.dual 9999 [(1111,p 0x54a4a04a4e252622394824418820c2),(370,p 0x54a4a04a4e25261e294824418820c2),(371,p 0x5494a0314a1c318818c2)] [])
theorem t60202_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,8,5,0,7] [] [] t60202 = true := by
  decide +kernel
def t60201 : CertTree := (.dual 9996 [(694,p 0x54a4a0a94730939441c834618830c2),(139,p 0x54a4a0890730839439c834618830c2),(834,p 0x4a52)] [])
theorem t60201_ok : checkTreeNode 11 72 9 [3,1,0,6,8,2,0,5,0,7] [] [] t60201 = true := by
  decide +kernel
def t60200 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60200_ok : checkTreeNode 11 72 9 [3,1,8,6,0,2,0,5,0,7] [] [] t60200 = true := by
  decide +kernel
def t60199 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60199_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,5,0,7] [8] [] t60199 = true := by
  decide +kernel
def t60198 : CertTree := (.branch false t98086 [(2,t98087),(4,t98088),(6,t98089)])
theorem t60198_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,5,7,8] [] [] t60198 = true := by
  dsimp only [t60198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98086_ok,t98087_ok,t98088_ok,t98089_ok]
  decide +kernel
def t60197 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t60197_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,8,5,7,0] [] [] t60197 = true := by
  decide +kernel
def t60196 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60196_ok : checkTreeNode 11 72 9 [3,1,0,6,8,2,0,5,7,0] [] [] t60196 = true := by
  decide +kernel
def t60195 : CertTree := (.conflictDup 0 3 7 9)
theorem t60195_ok : checkTreeNode 11 72 9 [3,1,8,6,0,2,0,5,7,0] [] [] t60195 = true := by
  decide +kernel
def t60194 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60194_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,5,7,0] [8] [] t60194 = true := by
  decide +kernel
def t30687 : CertTree := (.branch false t60231 [(2,t60232),(3,t60233),(4,t60234),(6,t60235)])
theorem t30687_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,5,7,6] [] [] t30687 = true := by
  dsimp only [t30687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60231_ok,t60232_ok,t60233_ok,t60234_ok,t60235_ok]
  decide +kernel
def t30686 : CertTree := (.dual 5001 [(139,p 0xa94940a49c524c45134618830c2),(347,p 0xa94940a49c524c44d24418820c2),(139,p 0x54a4a04a4e3cd24418820c2),(139,p 0x2a4a503491c318818c2)] [])
theorem t30686_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,7,5,0,6] [] [] t30686 = true := by
  decide +kernel
def t30685 : CertTree := (.branch false t60226 [(2,t60227),(3,t60228),(6,t60229),(8,t60230)])
theorem t30685_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,0,5,0,6] [] [] t30685 = true := by
  dsimp only [t30685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60226_ok,t60227_ok,t60228_ok,t60229_ok,t60230_ok]
  decide +kernel
def t30684 : CertTree := (.branch false t60221 [(2,t60222),(4,t60223),(6,t60224),(8,t60225)])
theorem t30684_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,0,5,0,6] [] [] t30684 = true := by
  dsimp only [t30684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60221_ok,t60222_ok,t60223_ok,t60224_ok,t60225_ok]
  decide +kernel
def t30683 : CertTree := (.advance 1 3 t60220)
theorem t30683_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,0,5,0,6] [] [] t30683 = true := by
  dsimp only [t30683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60220_ok]
  decide +kernel
def t30682 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t30682_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,5,0,6] [7] [] t30682 = true := by
  decide +kernel
def t30681 : CertTree := (.branch false t60215 [(2,t60216),(3,t60217),(4,t60218),(6,t60219)])
theorem t30681_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,5,6,7] [] [] t30681 = true := by
  dsimp only [t30681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60215_ok,t60216_ok,t60217_ok,t60218_ok,t60219_ok]
  decide +kernel
def t30680 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30680_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,7,5,6,0] [] [] t30680 = true := by
  decide +kernel
def t30679 : CertTree := (.branch false t60210 [(2,t60211),(3,t60212),(6,t60213),(9,t60214)])
theorem t30679_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,0,5,6,0] [] [] t30679 = true := by
  dsimp only [t30679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60210_ok,t60211_ok,t60212_ok,t60213_ok,t60214_ok]
  decide +kernel
def t30678 : CertTree := (.branch false t60205 [(2,t60206),(4,t60207),(6,t60208),(9,t60209)])
theorem t30678_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,0,5,6,0] [] [] t30678 = true := by
  dsimp only [t30678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60205_ok,t60206_ok,t60207_ok,t60208_ok,t60209_ok]
  decide +kernel
def t30677 : CertTree := (.conflictDup 0 3 7 9)
theorem t30677_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,0,5,6,0] [] [] t30677 = true := by
  decide +kernel
def t30676 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t30676_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,5,6,0] [7] [] t30676 = true := by
  decide +kernel
def t30675 : CertTree := (.advance 4 6 t60204)
theorem t30675_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,5,0,7] [] [] t30675 = true := by
  dsimp only [t30675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60204_ok]
  decide +kernel
def t30674 : CertTree := (.dual 10002 [(729,p 0x15294914a41524e612728f34618830c2),(261,p 0x15294914a41320e610728b1c318818c2),(156,p 0xa52839ce1c318818c2),(6146,p 0x5294)] [])
theorem t30674_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,5,7,0] [] [] t30674 = true := by
  decide +kernel
def t30673 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t30673_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,7,5,0,0] [] [] t30673 = true := by
  decide +kernel
def t30672 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t30672_ok : checkTreeNode 11 72 8 [3,1,0,7,6,2,0,5,0,0] [] [] t30672 = true := by
  decide +kernel
def t30671 : CertTree := (.conflictDup 1 3 4 6)
theorem t30671_ok : checkTreeNode 11 72 8 [3,1,7,0,6,2,0,5,0,0] [] [] t30671 = true := by
  decide +kernel
def t30670 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t30670_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,5,0,0] [7] [] t30670 = true := by
  decide +kernel
def t30669 : CertTree := (.branch false t60199 [(2,t60200),(4,t60201),(6,t60202),(8,t60203)])
theorem t30669_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,5,0,7] [] [] t30669 = true := by
  dsimp only [t30669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60199_ok,t60200_ok,t60201_ok,t60202_ok,t60203_ok]
  decide +kernel
def t30668 : CertTree := (.branch false t60194 [(2,t60195),(4,t60196),(6,t60197),(9,t60198)])
theorem t30668_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,5,7,0] [] [] t30668 = true := by
  dsimp only [t30668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60194_ok,t60195_ok,t60196_ok,t60197_ok,t60198_ok]
  decide +kernel
def t30667 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t30667_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,7,5,0,0] [] [] t30667 = true := by
  decide +kernel
def t30666 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t30666_ok : checkTreeNode 11 72 8 [3,1,0,6,7,2,0,5,0,0] [] [] t30666 = true := by
  decide +kernel
def t30665 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30665_ok : checkTreeNode 11 72 8 [3,1,7,6,0,2,0,5,0,0] [] [] t30665 = true := by
  decide +kernel
def t30664 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30664_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,5,0,0] [7] [] t30664 = true := by
  decide +kernel
def t12749 : CertTree := (.branch false t30682 [(2,t30683),(3,t30684),(4,t30685),(6,t30686),(8,t30687)])
theorem t12749_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,5,0,6] [] [] t12749 = true := by
  dsimp only [t12749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30682_ok,t30683_ok,t30684_ok,t30685_ok,t30686_ok,t30687_ok]
  decide +kernel
def t12748 : CertTree := (.branch false t30676 [(2,t30677),(3,t30678),(4,t30679),(6,t30680),(9,t30681)])
theorem t12748_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,5,6,0] [] [] t12748 = true := by
  dsimp only [t12748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30676_ok,t30677_ok,t30678_ok,t30679_ok,t30680_ok,t30681_ok]
  decide +kernel
def t12747 : CertTree := (.dual 9997 [(192,p 0x2aa94940a49c524c44f34518828c2),(577,p 0x2aa94940a49c524c44f24418820c2),(769,p 0x1554a4a04a4e44b24418820c2)] [])
theorem t12747_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,6,5,0,0] [] [] t12747 = true := by
  decide +kernel
def t12746 : CertTree := (.branch false t30670 [(2,t30671),(3,t30672),(6,t30673),(8,t30674),(9,t30675)])
theorem t12746_ok : checkTreeNode 11 72 7 [3,1,0,0,6,2,0,5,0,0] [] [] t12746 = true := by
  dsimp only [t12746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30670_ok,t30671_ok,t30672_ok,t30673_ok,t30674_ok,t30675_ok]
  decide +kernel
def t12745 : CertTree := (.branch false t30664 [(2,t30665),(4,t30666),(6,t30667),(8,t30668),(9,t30669)])
theorem t12745_ok : checkTreeNode 11 72 7 [3,1,0,6,0,2,0,5,0,0] [] [] t12745 = true := by
  dsimp only [t12745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30664_ok,t30665_ok,t30666_ok,t30667_ok,t30668_ok,t30669_ok]
  decide +kernel
def t12744 : CertTree := (.dual 9999 [(294,p 0x2aa94941528e62268c41862083102),(588,p 0x2aa94941320e61e68841842082102),(294,p 0x2aa94941120e61a68841842082102),(1177,p 0x2aa92940f1ce61a2108),(3529,p 0x5294)] [])
theorem t12744_ok : checkTreeNode 11 72 7 [3,1,6,0,0,2,0,5,0,0] [] [] t12744 = true := by
  decide +kernel
def t12743 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t12743_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,5,0,0] [6] [] t12743 = true := by
  decide +kernel
def t4035 : CertTree := (.branch false t12743 [(2,t12744),(3,t12745),(4,t12746),(6,t12747),(8,t12748),(9,t12749)])
theorem t4035_ok : checkTreeNode 11 72 6 [3,1,0,0,0,2,0,5,0,0] [] [] t4035 = true := by
  dsimp only [t4035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12743_ok,t12744_ok,t12745_ok,t12746_ok,t12747_ok,t12748_ok,t12749_ok]
  decide +kernel
end Pure11L72
