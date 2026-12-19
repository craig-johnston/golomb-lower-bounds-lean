import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198911 : CertTree := (.conflictDup 3 5 6 8)
theorem t198911_ok : checkTreeNode 12 85 14 [2,1,0,10,9,8,6,13,5,7,4] [] [] t198911 = true := by
  decide +kernel
def t198910 : CertTree := (.conflictDup 0 3 8 11)
theorem t198910_ok : checkTreeNode 12 85 14 [2,1,13,10,9,8,6,0,5,7,4] [] [] t198910 = true := by
  decide +kernel
def t198909 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198909_ok : checkTreeNode 12 85 14 [2,1,0,10,9,8,6,0,5,7,4] [13] [] t198909 = true := by
  decide +kernel
def t198908 : CertTree := (.conflictDup 4 6 7 9)
theorem t198908_ok : checkTreeNode 12 85 14 [2,1,0,9,10,8,6,13,5,7,4] [] [] t198908 = true := by
  decide +kernel
def t198907 : CertTree := (.conflictDup 0 3 8 11)
theorem t198907_ok : checkTreeNode 12 85 14 [2,1,13,9,10,8,6,0,5,7,4] [] [] t198907 = true := by
  decide +kernel
def t198906 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198906_ok : checkTreeNode 12 85 14 [2,1,0,9,10,8,6,0,5,7,4] [13] [] t198906 = true := by
  decide +kernel
def t198905 : CertTree := (.conflictDup 3 5 7 9)
theorem t198905_ok : checkTreeNode 12 85 14 [2,1,0,10,8,9,6,13,5,7,4] [] [] t198905 = true := by
  decide +kernel
def t198904 : CertTree := (.conflictDup 0 3 8 11)
theorem t198904_ok : checkTreeNode 12 85 14 [2,1,13,10,8,9,6,0,5,7,4] [] [] t198904 = true := by
  decide +kernel
def t198903 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198903_ok : checkTreeNode 12 85 14 [2,1,0,10,8,9,6,0,5,7,4] [13] [] t198903 = true := by
  decide +kernel
def t198902 : CertTree := (.conflictDup 4 7 7 10)
theorem t198902_ok : checkTreeNode 12 85 14 [2,1,0,8,10,9,6,13,5,7,4] [] [] t198902 = true := by
  decide +kernel
def t198901 : CertTree := (.conflictDup 0 3 8 11)
theorem t198901_ok : checkTreeNode 12 85 14 [2,1,13,8,10,9,6,0,5,7,4] [] [] t198901 = true := by
  decide +kernel
def t198900 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198900_ok : checkTreeNode 12 85 14 [2,1,0,8,10,9,6,0,5,7,4] [13] [] t198900 = true := by
  decide +kernel
def t180581 : CertTree := (.conflictDup 6 8 8 11)
theorem t180581_ok : checkTreeNode 12 85 13 [2,1,0,10,7,8,12,6,5,9,4] [] [] t180581 = true := by
  decide +kernel
def t180580 : CertTree := (.conflictDup 1 3 9 11)
theorem t180580_ok : checkTreeNode 12 85 13 [2,1,12,10,7,8,0,6,5,9,4] [] [] t180580 = true := by
  decide +kernel
def t180579 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180579_ok : checkTreeNode 12 85 13 [2,1,0,10,7,8,0,6,5,9,4] [12] [] t180579 = true := by
  decide +kernel
def t180578 : CertTree := (.conflictDup 6 8 8 11)
theorem t180578_ok : checkTreeNode 12 85 13 [2,1,0,8,7,10,12,6,5,9,4] [] [] t180578 = true := by
  decide +kernel
def t180577 : CertTree := (.conflictDup 1 3 9 11)
theorem t180577_ok : checkTreeNode 12 85 13 [2,1,12,8,7,10,0,6,5,9,4] [] [] t180577 = true := by
  decide +kernel
def t180576 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180576_ok : checkTreeNode 12 85 13 [2,1,0,8,7,10,0,6,5,9,4] [12] [] t180576 = true := by
  decide +kernel
def t180575 : CertTree := (.branch false t198909 [(2,t198910),(7,t198911)])
theorem t180575_ok : checkTreeNode 12 85 13 [2,1,0,10,9,8,6,0,5,7,4] [] [] t180575 = true := by
  dsimp only [t180575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198909_ok,t198910_ok,t198911_ok]
  decide +kernel
def t180574 : CertTree := (.branch false t198906 [(2,t198907),(7,t198908)])
theorem t180574_ok : checkTreeNode 12 85 13 [2,1,0,9,10,8,6,0,5,7,4] [] [] t180574 = true := by
  dsimp only [t180574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198906_ok,t198907_ok,t198908_ok]
  decide +kernel
def t180573 : CertTree := (.branch false t198903 [(2,t198904),(7,t198905)])
theorem t180573_ok : checkTreeNode 12 85 13 [2,1,0,10,8,9,6,0,5,7,4] [] [] t180573 = true := by
  dsimp only [t180573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198903_ok,t198904_ok,t198905_ok]
  decide +kernel
def t180572 : CertTree := (.branch false t198900 [(2,t198901),(7,t198902)])
theorem t180572_ok : checkTreeNode 12 85 13 [2,1,0,8,10,9,6,0,5,7,4] [] [] t180572 = true := by
  dsimp only [t180572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198900_ok,t198901_ok,t198902_ok]
  decide +kernel
def t149211 : CertTree := (.branch false t180579 [(2,t180580),(6,t180581)])
theorem t149211_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,0,6,5,9,4] [] [] t149211 = true := by
  dsimp only [t149211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180579_ok,t180580_ok,t180581_ok]
  decide +kernel
def t149210 : CertTree := (.branch false t180576 [(2,t180577),(6,t180578)])
theorem t149210_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,0,6,5,9,4] [] [] t149210 = true := by
  dsimp only [t149210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180576_ok,t180577_ok,t180578_ok]
  decide +kernel
def t149209 : CertTree := (.advance 8 10 t180575)
theorem t149209_ok : checkTreeNode 12 85 12 [2,1,0,10,9,8,6,0,5,7,4] [] [] t149209 = true := by
  dsimp only [t149209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180575_ok]
  decide +kernel
def t149208 : CertTree := (.advance 8 10 t180574)
theorem t149208_ok : checkTreeNode 12 85 12 [2,1,0,9,10,8,6,0,5,7,4] [] [] t149208 = true := by
  dsimp only [t149208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180574_ok]
  decide +kernel
def t149207 : CertTree := (.advance 8 10 t180573)
theorem t149207_ok : checkTreeNode 12 85 12 [2,1,0,10,8,9,6,0,5,7,4] [] [] t149207 = true := by
  dsimp only [t149207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180573_ok]
  decide +kernel
def t149206 : CertTree := (.advance 8 10 t180572)
theorem t149206_ok : checkTreeNode 12 85 12 [2,1,0,8,10,9,6,0,5,7,4] [] [] t149206 = true := by
  dsimp only [t149206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180572_ok]
  decide +kernel
def t149205 : CertTree := (.conflictDup 3 7 7 11)
theorem t149205_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,6,11,5,10,4] [] [] t149205 = true := by
  decide +kernel
def t149204 : CertTree := (.conflictDup 0 3 9 11)
theorem t149204_ok : checkTreeNode 12 85 12 [2,1,11,8,9,7,6,0,5,10,4] [] [] t149204 = true := by
  decide +kernel
def t149203 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t149203_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,6,0,5,10,4] [11] [] t149203 = true := by
  decide +kernel
def t149202 : CertTree := (.conflictDup 4 6 9 11)
theorem t149202_ok : checkTreeNode 12 85 12 [2,1,9,0,7,8,6,0,5,11,4] [] [] t149202 = true := by
  decide +kernel
def t149201 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t149201_ok : checkTreeNode 12 85 12 [2,1,9,0,7,8,6,11,5,0,4] [] [] t149201 = true := by
  decide +kernel
def t149200 : CertTree := (.conflictDup 1 4 4 7)
theorem t149200_ok : checkTreeNode 12 85 12 [2,1,9,11,7,8,6,0,5,0,4] [] [] t149200 = true := by
  decide +kernel
def t149199 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t149199_ok : checkTreeNode 12 85 12 [2,1,9,0,7,8,6,0,5,0,4] [11] [] t149199 = true := by
  decide +kernel
def t149198 : CertTree := (.conflictDup 3 6 7 10)
theorem t149198_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,11,5,9,4] [] [] t149198 = true := by
  decide +kernel
def t149197 : CertTree := (.conflictDup 0 3 8 10)
theorem t149197_ok : checkTreeNode 12 85 12 [2,1,11,8,7,10,6,0,5,9,4] [] [] t149197 = true := by
  decide +kernel
def t149196 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t149196_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,0,5,9,4] [11] [] t149196 = true := by
  decide +kernel
def t110116 : CertTree := (.conflictDup 5 7 8 11)
theorem t110116_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,10,6,5,9,4] [] [] t110116 = true := by
  decide +kernel
def t110115 : CertTree := (.advance 7 9 t149211)
theorem t110115_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,0,6,5,9,4] [] [] t110115 = true := by
  dsimp only [t110115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149211_ok]
  decide +kernel
def t110114 : CertTree := (.conflictDup 0 3 9 11)
theorem t110114_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,0,6,5,9,4] [] [] t110114 = true := by
  decide +kernel
def t110113 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110113_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,0,6,5,9,4] [10] [] t110113 = true := by
  decide +kernel
def t110112 : CertTree := (.conflictDup 4 6 8 10)
theorem t110112_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,6,5,10,4] [] [] t110112 = true := by
  decide +kernel
def t110111 : CertTree := (.conflictDup 3 5 6 8)
theorem t110111_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,10,6,5,0,4] [] [] t110111 = true := by
  decide +kernel
def t110110 : CertTree := (.conflictDup 1 3 7 9)
theorem t110110_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,0,6,5,0,4] [] [] t110110 = true := by
  decide +kernel
def t110109 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t110109_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,6,5,0,4] [10] [] t110109 = true := by
  decide +kernel
def t110108 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t110108_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,10,6,5,9,4] [] [] t110108 = true := by
  decide +kernel
def t110107 : CertTree := (.advance 7 9 t149210)
theorem t110107_ok : checkTreeNode 12 85 11 [2,1,0,8,7,10,0,6,5,9,4] [] [] t110107 = true := by
  dsimp only [t110107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149210_ok]
  decide +kernel
def t110106 : CertTree := (.conflictDup 0 3 9 11)
theorem t110106_ok : checkTreeNode 12 85 11 [2,1,10,8,7,0,0,6,5,9,4] [] [] t110106 = true := by
  decide +kernel
def t110105 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110105_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,0,6,5,9,4] [10] [] t110105 = true := by
  decide +kernel
def t110104 : CertTree := (.conflictDup 3 5 8 10)
theorem t110104_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,6,5,10,4] [] [] t110104 = true := by
  decide +kernel
def t110103 : CertTree := (.conflictDup 4 6 6 8)
theorem t110103_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,10,6,5,0,4] [] [] t110103 = true := by
  decide +kernel
def t110102 : CertTree := (.conflictDup 1 3 7 9)
theorem t110102_ok : checkTreeNode 12 85 11 [2,1,10,8,7,9,0,6,5,0,4] [] [] t110102 = true := by
  decide +kernel
def t110101 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t110101_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,6,5,0,4] [10] [] t110101 = true := by
  decide +kernel
def t110100 : CertTree := (.conflictDup 6 8 8 11)
theorem t110100_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,6,10,5,7,4] [] [] t110100 = true := by
  decide +kernel
def t110099 : CertTree := (.advance 9 11 t149209)
theorem t110099_ok : checkTreeNode 12 85 11 [2,1,0,10,9,8,6,0,5,7,4] [] [] t110099 = true := by
  dsimp only [t110099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149209_ok]
  decide +kernel
def t110098 : CertTree := (.conflictDup 1 3 9 11)
theorem t110098_ok : checkTreeNode 12 85 11 [2,1,10,0,9,8,6,0,5,7,4] [] [] t110098 = true := by
  decide +kernel
def t110097 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110097_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,6,0,5,7,4] [10] [] t110097 = true := by
  decide +kernel
def t110096 : CertTree := (.conflictDup 6 8 8 11)
theorem t110096_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,6,10,5,7,4] [] [] t110096 = true := by
  decide +kernel
def t110095 : CertTree := (.advance 9 11 t149208)
theorem t110095_ok : checkTreeNode 12 85 11 [2,1,0,9,10,8,6,0,5,7,4] [] [] t110095 = true := by
  dsimp only [t110095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149208_ok]
  decide +kernel
def t110094 : CertTree := (.conflictDup 1 3 9 11)
theorem t110094_ok : checkTreeNode 12 85 11 [2,1,10,9,0,8,6,0,5,7,4] [] [] t110094 = true := by
  decide +kernel
def t110093 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110093_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,6,0,5,7,4] [10] [] t110093 = true := by
  decide +kernel
def t110092 : CertTree := (.conflictDup 6 8 8 11)
theorem t110092_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,6,10,5,7,4] [] [] t110092 = true := by
  decide +kernel
def t110091 : CertTree := (.advance 9 11 t149207)
theorem t110091_ok : checkTreeNode 12 85 11 [2,1,0,10,8,9,6,0,5,7,4] [] [] t110091 = true := by
  dsimp only [t110091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149207_ok]
  decide +kernel
def t110090 : CertTree := (.conflictDup 1 3 9 11)
theorem t110090_ok : checkTreeNode 12 85 11 [2,1,10,0,8,9,6,0,5,7,4] [] [] t110090 = true := by
  decide +kernel
def t110089 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110089_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,6,0,5,7,4] [10] [] t110089 = true := by
  decide +kernel
def t110088 : CertTree := (.conflictDup 6 8 8 11)
theorem t110088_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,6,10,5,7,4] [] [] t110088 = true := by
  decide +kernel
def t110087 : CertTree := (.conflictDup 5 7 8 11)
theorem t110087_ok : checkTreeNode 12 85 11 [2,1,0,9,8,10,6,0,5,7,4] [] [] t110087 = true := by
  decide +kernel
def t110086 : CertTree := (.conflictDup 1 3 9 11)
theorem t110086_ok : checkTreeNode 12 85 11 [2,1,10,9,8,0,6,0,5,7,4] [] [] t110086 = true := by
  decide +kernel
def t110085 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110085_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,6,0,5,7,4] [10] [] t110085 = true := by
  decide +kernel
def t110084 : CertTree := (.conflictDup 6 8 8 11)
theorem t110084_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,6,10,5,7,4] [] [] t110084 = true := by
  decide +kernel
def t110083 : CertTree := (.advance 9 11 t149206)
theorem t110083_ok : checkTreeNode 12 85 11 [2,1,0,8,10,9,6,0,5,7,4] [] [] t110083 = true := by
  dsimp only [t110083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149206_ok]
  decide +kernel
def t110082 : CertTree := (.conflictDup 1 3 9 11)
theorem t110082_ok : checkTreeNode 12 85 11 [2,1,10,8,0,9,6,0,5,7,4] [] [] t110082 = true := by
  decide +kernel
def t110081 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110081_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,6,0,5,7,4] [10] [] t110081 = true := by
  decide +kernel
def t110080 : CertTree := (.conflictDup 6 8 8 11)
theorem t110080_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,6,10,5,7,4] [] [] t110080 = true := by
  decide +kernel
def t110079 : CertTree := (.conflictDup 5 7 8 11)
theorem t110079_ok : checkTreeNode 12 85 11 [2,1,0,8,9,10,6,0,5,7,4] [] [] t110079 = true := by
  decide +kernel
def t110078 : CertTree := (.conflictDup 1 3 9 11)
theorem t110078_ok : checkTreeNode 12 85 11 [2,1,10,8,9,0,6,0,5,7,4] [] [] t110078 = true := by
  decide +kernel
def t110077 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110077_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,6,0,5,7,4] [10] [] t110077 = true := by
  decide +kernel
def t110076 : CertTree := (.conflictDup 4 6 8 10)
theorem t110076_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,6,0,5,10,4] [] [] t110076 = true := by
  decide +kernel
def t110075 : CertTree := (.conflictDup 4 6 7 9)
theorem t110075_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,6,10,5,0,4] [] [] t110075 = true := by
  decide +kernel
def t110074 : CertTree := (.conflictDup 0 3 5 7)
theorem t110074_ok : checkTreeNode 12 85 11 [2,1,10,9,8,7,6,0,5,0,4] [] [] t110074 = true := by
  decide +kernel
def t110073 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110073_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,6,0,5,0,4] [10] [] t110073 = true := by
  decide +kernel
def t110072 : CertTree := (.branch false t149203 [(2,t149204),(7,t149205)])
theorem t110072_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,6,0,5,10,4] [] [] t110072 = true := by
  dsimp only [t110072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149203_ok,t149204_ok,t149205_ok]
  decide +kernel
def t110071 : CertTree := (.conflictDup 4 6 6 8)
theorem t110071_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,6,10,5,0,4] [] [] t110071 = true := by
  decide +kernel
def t110070 : CertTree := (.conflictDup 0 3 5 7)
theorem t110070_ok : checkTreeNode 12 85 11 [2,1,10,8,9,7,6,0,5,0,4] [] [] t110070 = true := by
  decide +kernel
def t110069 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110069_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,6,0,5,0,4] [10] [] t110069 = true := by
  decide +kernel
def t110068 : CertTree := (.conflictDup 5 7 7 9)
theorem t110068_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,6,10,5,8,4] [] [] t110068 = true := by
  decide +kernel
def t110067 : CertTree := (.conflictDup 3 5 8 11)
theorem t110067_ok : checkTreeNode 12 85 11 [2,1,0,10,7,9,6,0,5,8,4] [] [] t110067 = true := by
  decide +kernel
def t110066 : CertTree := (.conflictDup 0 3 8 10)
theorem t110066_ok : checkTreeNode 12 85 11 [2,1,10,0,7,9,6,0,5,8,4] [] [] t110066 = true := by
  decide +kernel
def t110065 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110065_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,6,0,5,8,4] [10] [] t110065 = true := by
  decide +kernel
def t110064 : CertTree := (.conflictDup 3 5 6 8)
theorem t110064_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,6,10,5,8,4] [] [] t110064 = true := by
  decide +kernel
def t110063 : CertTree := (.conflictDup 4 6 8 11)
theorem t110063_ok : checkTreeNode 12 85 11 [2,1,0,9,7,10,6,0,5,8,4] [] [] t110063 = true := by
  decide +kernel
def t110062 : CertTree := (.conflictDup 0 3 8 10)
theorem t110062_ok : checkTreeNode 12 85 11 [2,1,10,9,7,0,6,0,5,8,4] [] [] t110062 = true := by
  decide +kernel
def t110061 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110061_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,6,0,5,8,4] [10] [] t110061 = true := by
  decide +kernel
def t110060 : CertTree := (.conflictDup 5 7 9 11)
theorem t110060_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,6,0,5,10,4] [] [] t110060 = true := by
  decide +kernel
def t110059 : CertTree := (.conflictDup 4 6 7 9)
theorem t110059_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,6,10,5,0,4] [] [] t110059 = true := by
  decide +kernel
def t110058 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t110058_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,6,0,5,0,4] [] [] t110058 = true := by
  decide +kernel
def t110057 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110057_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,6,0,5,0,4] [10] [] t110057 = true := by
  decide +kernel
def t110056 : CertTree := (.branch false t149199 [(3,t149200),(7,t149201),(9,t149202)])
theorem t110056_ok : checkTreeNode 12 85 11 [2,1,9,0,7,8,6,0,5,0,4] [] [] t110056 = true := by
  dsimp only [t110056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149199_ok,t149200_ok,t149201_ok,t149202_ok]
  decide +kernel
def t110055 : CertTree := (.conflictDup 3 5 7 9)
theorem t110055_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,10,5,9,4] [] [] t110055 = true := by
  decide +kernel
def t110054 : CertTree := (.branch false t149196 [(2,t149197),(7,t149198)])
theorem t110054_ok : checkTreeNode 12 85 11 [2,1,0,8,7,10,6,0,5,9,4] [] [] t110054 = true := by
  dsimp only [t110054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149196_ok,t149197_ok,t149198_ok]
  decide +kernel
def t110053 : CertTree := (.conflictDup 0 3 9 11)
theorem t110053_ok : checkTreeNode 12 85 11 [2,1,10,8,7,0,6,0,5,9,4] [] [] t110053 = true := by
  decide +kernel
def t110052 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110052_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,0,5,9,4] [10] [] t110052 = true := by
  decide +kernel
def t110051 : CertTree := (.conflictDup 5 7 7 9)
theorem t110051_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,6,10,5,8,4] [] [] t110051 = true := by
  decide +kernel
def t110050 : CertTree := (.conflictDup 3 5 8 11)
theorem t110050_ok : checkTreeNode 12 85 11 [2,1,0,7,10,9,6,0,5,8,4] [] [] t110050 = true := by
  decide +kernel
def t110049 : CertTree := (.conflictDup 2 4 8 11)
theorem t110049_ok : checkTreeNode 12 85 11 [2,1,10,7,0,9,6,0,5,8,4] [] [] t110049 = true := by
  decide +kernel
def t110048 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110048_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,6,0,5,8,4] [10] [] t110048 = true := by
  decide +kernel
def t110047 : CertTree := (.conflictDup 3 5 6 8)
theorem t110047_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,6,10,5,8,4] [] [] t110047 = true := by
  decide +kernel
def t110046 : CertTree := (.conflictDup 3 5 5 7)
theorem t110046_ok : checkTreeNode 12 85 11 [2,1,0,7,9,10,6,0,5,8,4] [] [] t110046 = true := by
  decide +kernel
def t110045 : CertTree := (.conflictDup 2 4 8 11)
theorem t110045_ok : checkTreeNode 12 85 11 [2,1,10,7,9,0,6,0,5,8,4] [] [] t110045 = true := by
  decide +kernel
def t110044 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110044_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,6,0,5,8,4] [10] [] t110044 = true := by
  decide +kernel
def t110043 : CertTree := (.conflictDup 5 7 9 11)
theorem t110043_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,6,0,5,10,4] [] [] t110043 = true := by
  decide +kernel
def t110042 : CertTree := (.conflictDup 3 5 6 8)
theorem t110042_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,6,10,5,0,4] [] [] t110042 = true := by
  decide +kernel
def t110041 : CertTree := (.conflictDup 2 4 4 6)
theorem t110041_ok : checkTreeNode 12 85 11 [2,1,10,7,9,8,6,0,5,0,4] [] [] t110041 = true := by
  decide +kernel
def t110040 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110040_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,6,0,5,0,4] [10] [] t110040 = true := by
  decide +kernel
def t110039 : CertTree := (.conflictDup 3 5 7 9)
theorem t110039_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,10,5,9,4] [] [] t110039 = true := by
  decide +kernel
def t110038 : CertTree := (.conflictDup 4 6 8 11)
theorem t110038_ok : checkTreeNode 12 85 11 [2,1,0,7,8,10,6,0,5,9,4] [] [] t110038 = true := by
  decide +kernel
def t110037 : CertTree := (.conflictDup 0 3 9 11)
theorem t110037_ok : checkTreeNode 12 85 11 [2,1,10,7,8,0,6,0,5,9,4] [] [] t110037 = true := by
  decide +kernel
def t110036 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110036_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,0,5,9,4] [10] [] t110036 = true := by
  decide +kernel
def t72355 : CertTree := (.branch false t110113 [(2,t110114),(3,t110115),(6,t110116)])
theorem t72355_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,6,5,9,4] [] [] t72355 = true := by
  dsimp only [t72355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110113_ok,t110114_ok,t110115_ok,t110116_ok]
  decide +kernel
def t72354 : CertTree := (.conflictDup 4 6 6 8)
theorem t72354_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,9,6,5,0,4] [] [] t72354 = true := by
  decide +kernel
def t72353 : CertTree := (.branch false t110109 [(2,t110110),(6,t110111),(9,t110112)])
theorem t72353_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,0,6,5,0,4] [] [] t72353 = true := by
  dsimp only [t72353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110109_ok,t110110_ok,t110111_ok,t110112_ok]
  decide +kernel
def t72352 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t72352_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,0,6,5,0,4] [] [] t72352 = true := by
  decide +kernel
def t72351 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t72351_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,6,5,0,4] [9] [] t72351 = true := by
  decide +kernel
def t72350 : CertTree := (.branch false t110105 [(2,t110106),(5,t110107),(6,t110108)])
theorem t72350_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,6,5,9,4] [] [] t72350 = true := by
  dsimp only [t72350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110105_ok,t110106_ok,t110107_ok,t110108_ok]
  decide +kernel
def t72349 : CertTree := (.conflictDup 3 5 6 8)
theorem t72349_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,9,6,5,0,4] [] [] t72349 = true := by
  decide +kernel
def t72348 : CertTree := (.branch false t110101 [(2,t110102),(6,t110103),(9,t110104)])
theorem t72348_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,0,6,5,0,4] [] [] t72348 = true := by
  dsimp only [t72348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110101_ok,t110102_ok,t110103_ok,t110104_ok]
  decide +kernel
def t72347 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t72347_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,0,6,5,0,4] [] [] t72347 = true := by
  decide +kernel
def t72346 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t72346_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,6,5,0,4] [9] [] t72346 = true := by
  decide +kernel
def t72345 : CertTree := (.conflictDup 5 7 7 9)
theorem t72345_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,9,5,7,4] [] [] t72345 = true := by
  decide +kernel
def t72344 : CertTree := (.branch false t110097 [(2,t110098),(3,t110099),(7,t110100)])
theorem t72344_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,6,0,5,7,4] [] [] t72344 = true := by
  dsimp only [t72344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110097_ok,t110098_ok,t110099_ok,t110100_ok]
  decide +kernel
def t72343 : CertTree := (.branch false t110093 [(2,t110094),(4,t110095),(7,t110096)])
theorem t72343_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,6,0,5,7,4] [] [] t72343 = true := by
  dsimp only [t72343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110093_ok,t110094_ok,t110095_ok,t110096_ok]
  decide +kernel
def t72342 : CertTree := (.conflictDup 0 3 8 10)
theorem t72342_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,6,0,5,7,4] [] [] t72342 = true := by
  decide +kernel
def t72341 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72341_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,0,5,7,4] [9] [] t72341 = true := by
  decide +kernel
def t72340 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72340_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,9,5,7,4] [] [] t72340 = true := by
  decide +kernel
def t72339 : CertTree := (.branch false t110089 [(2,t110090),(3,t110091),(7,t110092)])
theorem t72339_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,6,0,5,7,4] [] [] t72339 = true := by
  dsimp only [t72339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110089_ok,t110090_ok,t110091_ok,t110092_ok]
  decide +kernel
def t72338 : CertTree := (.branch false t110085 [(2,t110086),(5,t110087),(7,t110088)])
theorem t72338_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,6,0,5,7,4] [] [] t72338 = true := by
  dsimp only [t72338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110085_ok,t110086_ok,t110087_ok,t110088_ok]
  decide +kernel
def t72337 : CertTree := (.conflictDup 0 3 8 10)
theorem t72337_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,6,0,5,7,4] [] [] t72337 = true := by
  decide +kernel
def t72336 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72336_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,0,5,7,4] [9] [] t72336 = true := by
  decide +kernel
def t72335 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72335_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,9,5,7,4] [] [] t72335 = true := by
  decide +kernel
def t72334 : CertTree := (.branch false t110081 [(2,t110082),(4,t110083),(7,t110084)])
theorem t72334_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,6,0,5,7,4] [] [] t72334 = true := by
  dsimp only [t72334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110081_ok,t110082_ok,t110083_ok,t110084_ok]
  decide +kernel
def t72333 : CertTree := (.branch false t110077 [(2,t110078),(5,t110079),(7,t110080)])
theorem t72333_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,6,0,5,7,4] [] [] t72333 = true := by
  dsimp only [t72333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110077_ok,t110078_ok,t110079_ok,t110080_ok]
  decide +kernel
def t72332 : CertTree := (.conflictDup 0 3 8 10)
theorem t72332_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,6,0,5,7,4] [] [] t72332 = true := by
  decide +kernel
def t72331 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72331_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,0,5,7,4] [9] [] t72331 = true := by
  decide +kernel
def t72330 : CertTree := (.conflictDup 5 7 9 11)
theorem t72330_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,0,5,9,4] [] [] t72330 = true := by
  decide +kernel
def t72329 : CertTree := (.conflictDup 4 6 6 8)
theorem t72329_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,9,5,0,4] [] [] t72329 = true := by
  decide +kernel
def t72328 : CertTree := (.branch false t110073 [(2,t110074),(7,t110075),(9,t110076)])
theorem t72328_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,6,0,5,0,4] [] [] t72328 = true := by
  dsimp only [t72328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110073_ok,t110074_ok,t110075_ok,t110076_ok]
  decide +kernel
def t72327 : CertTree := (.dual 11 [(2,p 0x5cb524992838841858841842082102),(1,p 0xb94a4884202108)] [])
theorem t72327_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,6,0,5,0,4] [] [] t72327 = true := by
  decide +kernel
def t72326 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72326_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,0,5,0,4] [9] [] t72326 = true := by
  decide +kernel
def t72325 : CertTree := (.conflictDup 5 7 9 11)
theorem t72325_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,0,5,9,4] [] [] t72325 = true := by
  decide +kernel
def t72324 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t72324_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,9,5,0,4] [] [] t72324 = true := by
  decide +kernel
def t72323 : CertTree := (.branch false t110069 [(2,t110070),(7,t110071),(9,t110072)])
theorem t72323_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,6,0,5,0,4] [] [] t72323 = true := by
  dsimp only [t72323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110069_ok,t110070_ok,t110071_ok,t110072_ok]
  decide +kernel
def t72322 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t72322_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,6,0,5,0,4] [] [] t72322 = true := by
  decide +kernel
def t72321 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72321_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,0,5,0,4] [9] [] t72321 = true := by
  decide +kernel
def t72320 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t72320_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,9,5,8,4] [] [] t72320 = true := by
  decide +kernel
def t72319 : CertTree := (.branch false t110065 [(2,t110066),(3,t110067),(7,t110068)])
theorem t72319_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,6,0,5,8,4] [] [] t72319 = true := by
  dsimp only [t72319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110065_ok,t110066_ok,t110067_ok,t110068_ok]
  decide +kernel
def t72318 : CertTree := (.branch false t110061 [(2,t110062),(5,t110063),(7,t110064)])
theorem t72318_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,6,0,5,8,4] [] [] t72318 = true := by
  dsimp only [t72318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110061_ok,t110062_ok,t110063_ok,t110064_ok]
  decide +kernel
def t72317 : CertTree := (.conflictDup 0 3 9 11)
theorem t72317_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,6,0,5,8,4] [] [] t72317 = true := by
  decide +kernel
def t72316 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72316_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,0,5,8,4] [9] [] t72316 = true := by
  decide +kernel
def t72315 : CertTree := (.conflictDup 5 7 8 10)
theorem t72315_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,0,5,9,4] [] [] t72315 = true := by
  decide +kernel
def t72314 : CertTree := (.conflictDup 5 7 7 9)
theorem t72314_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,9,5,0,4] [] [] t72314 = true := by
  decide +kernel
def t72313 : CertTree := (.branch false t110057 [(2,t110058),(7,t110059),(9,t110060)])
theorem t72313_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,6,0,5,0,4] [] [] t72313 = true := by
  dsimp only [t72313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110057_ok,t110058_ok,t110059_ok,t110060_ok]
  decide +kernel
def t72312 : CertTree := (.advance 1 3 t110056)
theorem t72312_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,6,0,5,0,4] [] [] t72312 = true := by
  dsimp only [t72312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110056_ok]
  decide +kernel
def t72311 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72311_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,0,5,0,4] [9] [] t72311 = true := by
  decide +kernel
def t72310 : CertTree := (.branch false t110052 [(2,t110053),(5,t110054),(7,t110055)])
theorem t72310_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,6,0,5,9,4] [] [] t72310 = true := by
  dsimp only [t72310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110052_ok,t110053_ok,t110054_ok,t110055_ok]
  decide +kernel
def t72309 : CertTree := (.conflictDup 3 5 6 8)
theorem t72309_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,6,9,5,0,4] [] [] t72309 = true := by
  decide +kernel
def t72308 : CertTree := (.conflictDup 3 5 5 7)
theorem t72308_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,6,0,5,0,4] [] [] t72308 = true := by
  decide +kernel
def t72307 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72307_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,6,0,5,0,4] [] [] t72307 = true := by
  decide +kernel
def t72306 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72306_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,6,0,5,0,4] [9] [] t72306 = true := by
  decide +kernel
def t72305 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t72305_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,9,5,8,4] [] [] t72305 = true := by
  decide +kernel
def t72304 : CertTree := (.branch false t110048 [(2,t110049),(4,t110050),(7,t110051)])
theorem t72304_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,6,0,5,8,4] [] [] t72304 = true := by
  dsimp only [t72304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110048_ok,t110049_ok,t110050_ok,t110051_ok]
  decide +kernel
def t72303 : CertTree := (.branch false t110044 [(2,t110045),(5,t110046),(7,t110047)])
theorem t72303_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,6,0,5,8,4] [] [] t72303 = true := by
  dsimp only [t72303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110044_ok,t110045_ok,t110046_ok,t110047_ok]
  decide +kernel
def t72302 : CertTree := (.conflictDup 0 3 9 11)
theorem t72302_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,6,0,5,8,4] [] [] t72302 = true := by
  decide +kernel
def t72301 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72301_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,0,5,8,4] [9] [] t72301 = true := by
  decide +kernel
def t72300 : CertTree := (.conflictDup 5 7 8 10)
theorem t72300_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,0,5,9,4] [] [] t72300 = true := by
  decide +kernel
def t72299 : CertTree := (.conflictDup 5 7 7 9)
theorem t72299_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,9,5,0,4] [] [] t72299 = true := by
  decide +kernel
def t72298 : CertTree := (.branch false t110040 [(2,t110041),(7,t110042),(9,t110043)])
theorem t72298_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,6,0,5,0,4] [] [] t72298 = true := by
  dsimp only [t72298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110040_ok,t110041_ok,t110042_ok,t110043_ok]
  decide +kernel
def t72297 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t72297_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,6,0,5,0,4] [] [] t72297 = true := by
  decide +kernel
def t72296 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72296_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,0,5,0,4] [9] [] t72296 = true := by
  decide +kernel
def t72295 : CertTree := (.branch false t110036 [(2,t110037),(5,t110038),(7,t110039)])
theorem t72295_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,6,0,5,9,4] [] [] t72295 = true := by
  dsimp only [t72295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110036_ok,t110037_ok,t110038_ok,t110039_ok]
  decide +kernel
def t72294 : CertTree := (.conflictDup 3 5 6 8)
theorem t72294_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,6,9,5,0,4] [] [] t72294 = true := by
  decide +kernel
def t72293 : CertTree := (.conflictDup 3 5 5 7)
theorem t72293_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,6,0,5,0,4] [] [] t72293 = true := by
  decide +kernel
def t72292 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72292_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,6,0,5,0,4] [] [] t72292 = true := by
  decide +kernel
def t72291 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72291_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,6,0,5,0,4] [9] [] t72291 = true := by
  decide +kernel
def t38811 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t38811_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,6,5,8,4] [] [] t38811 = true := by
  decide +kernel
def t38810 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38810_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,6,5,0,4] [] [] t38810 = true := by
  decide +kernel
def t38809 : CertTree := (.branch false t72351 [(2,t72352),(3,t72353),(6,t72354),(9,t72355)])
theorem t38809_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,6,5,0,4] [] [] t38809 = true := by
  dsimp only [t38809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72351_ok,t72352_ok,t72353_ok,t72354_ok,t72355_ok]
  decide +kernel
def t38808 : CertTree := (.branch false t72346 [(2,t72347),(5,t72348),(6,t72349),(9,t72350)])
theorem t38808_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,6,5,0,4] [] [] t38808 = true := by
  dsimp only [t38808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72346_ok,t72347_ok,t72348_ok,t72349_ok,t72350_ok]
  decide +kernel
def t38807 : CertTree := (.conflictDup 0 3 7 9)
theorem t38807_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,6,5,0,4] [] [] t38807 = true := by
  decide +kernel
def t38806 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t38806_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,6,5,0,4] [8] [] t38806 = true := by
  decide +kernel
def t38805 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t38805_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,8,5,7,4] [] [] t38805 = true := by
  decide +kernel
def t38804 : CertTree := (.branch false t72341 [(2,t72342),(3,t72343),(4,t72344),(7,t72345)])
theorem t38804_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,6,0,5,7,4] [] [] t38804 = true := by
  dsimp only [t38804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72341_ok,t72342_ok,t72343_ok,t72344_ok,t72345_ok]
  decide +kernel
def t38803 : CertTree := (.branch false t72336 [(2,t72337),(3,t72338),(5,t72339),(7,t72340)])
theorem t38803_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,6,0,5,7,4] [] [] t38803 = true := by
  dsimp only [t38803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72336_ok,t72337_ok,t72338_ok,t72339_ok,t72340_ok]
  decide +kernel
def t38802 : CertTree := (.branch false t72331 [(2,t72332),(4,t72333),(5,t72334),(7,t72335)])
theorem t38802_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,6,0,5,7,4] [] [] t38802 = true := by
  dsimp only [t38802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72331_ok,t72332_ok,t72333_ok,t72334_ok,t72335_ok]
  decide +kernel
def t38801 : CertTree := (.conflictDup 0 3 9 11)
theorem t38801_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,6,0,5,7,4] [] [] t38801 = true := by
  decide +kernel
def t38800 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t38800_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,0,5,7,4] [8] [] t38800 = true := by
  decide +kernel
def t38799 : CertTree := (.conflictDup 5 7 8 10)
theorem t38799_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,5,8,4] [] [] t38799 = true := by
  decide +kernel
def t38798 : CertTree := (.conflictDup 5 7 7 9)
theorem t38798_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,8,5,0,4] [] [] t38798 = true := by
  decide +kernel
def t38797 : CertTree := (.branch false t72326 [(2,t72327),(3,t72328),(7,t72329),(9,t72330)])
theorem t38797_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,6,0,5,0,4] [] [] t38797 = true := by
  dsimp only [t38797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72326_ok,t72327_ok,t72328_ok,t72329_ok,t72330_ok]
  decide +kernel
def t38796 : CertTree := (.branch false t72321 [(2,t72322),(4,t72323),(7,t72324),(9,t72325)])
theorem t38796_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,6,0,5,0,4] [] [] t38796 = true := by
  dsimp only [t38796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72321_ok,t72322_ok,t72323_ok,t72324_ok,t72325_ok]
  decide +kernel
def t38795 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t38795_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,6,0,5,0,4] [] [] t38795 = true := by
  decide +kernel
def t38794 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t38794_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,5,0,4] [8] [] t38794 = true := by
  decide +kernel
def t38793 : CertTree := (.branch false t72316 [(2,t72317),(3,t72318),(5,t72319),(7,t72320)])
theorem t38793_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,5,8,4] [] [] t38793 = true := by
  dsimp only [t38793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72316_ok,t72317_ok,t72318_ok,t72319_ok,t72320_ok]
  decide +kernel
def t38792 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38792_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,8,5,0,4] [] [] t38792 = true := by
  decide +kernel
def t38791 : CertTree := (.branch false t72311 [(2,t72312),(3,t72313),(7,t72314),(9,t72315)])
theorem t38791_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,6,0,5,0,4] [] [] t38791 = true := by
  dsimp only [t38791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72311_ok,t72312_ok,t72313_ok,t72314_ok,t72315_ok]
  decide +kernel
def t38790 : CertTree := (.branch false t72306 [(2,t72307),(5,t72308),(7,t72309),(9,t72310)])
theorem t38790_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,6,0,5,0,4] [] [] t38790 = true := by
  dsimp only [t38790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72306_ok,t72307_ok,t72308_ok,t72309_ok,t72310_ok]
  decide +kernel
def t38789 : CertTree := (.dual 5 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x14a508420318c)] [])
theorem t38789_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,6,0,5,0,4] [] [] t38789 = true := by
  decide +kernel
def t38788 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t38788_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,5,0,4] [8] [] t38788 = true := by
  decide +kernel
def t38787 : CertTree := (.branch false t72301 [(2,t72302),(4,t72303),(5,t72304),(7,t72305)])
theorem t38787_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,5,8,4] [] [] t38787 = true := by
  dsimp only [t38787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72301_ok,t72302_ok,t72303_ok,t72304_ok,t72305_ok]
  decide +kernel
def t38786 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38786_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,8,5,0,4] [] [] t38786 = true := by
  decide +kernel
def t38785 : CertTree := (.branch false t72296 [(2,t72297),(4,t72298),(7,t72299),(9,t72300)])
theorem t38785_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,6,0,5,0,4] [] [] t38785 = true := by
  dsimp only [t38785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72296_ok,t72297_ok,t72298_ok,t72299_ok,t72300_ok]
  decide +kernel
def t38784 : CertTree := (.branch false t72291 [(2,t72292),(5,t72293),(7,t72294),(9,t72295)])
theorem t38784_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,6,0,5,0,4] [] [] t38784 = true := by
  dsimp only [t38784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72291_ok,t72292_ok,t72293_ok,t72294_ok,t72295_ok]
  decide +kernel
def t38783 : CertTree := (.dual 10000 [(64,p 0x172d492e4a0e44f18a40c51852882942),(1019,p 0x5cb524b9283913c62902946),(63,p 0x5cb52499283913c62902946),(128,p 0x2e5a924c841c89e2948),(382,p 0x2e5a9244841c79a2948),(382,p 0x5a9421081a314a),(64,p 0x529421081a314a),(382,p 0x529421081a294a)] [])
theorem t38783_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,6,0,5,0,4] [] [] t38783 = true := by
  decide +kernel
def t38782 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t38782_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,5,0,4] [8] [] t38782 = true := by
  decide +kernel
def t19287 : CertTree := (.conflictDup 7 9 9 11)
theorem t19287_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,6,5,7,4] [] [] t19287 = true := by
  decide +kernel
def t19286 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19286_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,6,5,0,4] [] [] t19286 = true := by
  decide +kernel
def t19285 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3cd24418820c2)] [])
theorem t19285_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,6,5,0,4] [] [] t19285 = true := by
  decide +kernel
def t19284 : CertTree := (.branch false t38806 [(2,t38807),(3,t38808),(5,t38809),(6,t38810),(9,t38811)])
theorem t19284_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,6,5,0,4] [] [] t19284 = true := by
  dsimp only [t19284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38806_ok,t38807_ok,t38808_ok,t38809_ok,t38810_ok,t38811_ok]
  decide +kernel
def t19283 : CertTree := (.dual 10003 [(278,p 0x2e5a922d482e9a239482c518828c2),(278,p 0x2e5a922d482a9a239482c518828c2),(833,p 0x2e5a922d482689a314824418820c2),(833,p 0x294a1a294a)] [])
theorem t19283_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,6,5,0,4] [] [] t19283 = true := by
  decide +kernel
def t19282 : CertTree := (.dual 10000 [(526,p 0x2e5a922d482a9a268a41852082902),(1053,p 0x2e5a922d482689a58841842082102),(1579,p 0x1a294a)] [])
theorem t19282_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,6,5,0,4] [] [] t19282 = true := by
  decide +kernel
def t19281 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t19281_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,6,5,0,4] [7] [] t19281 = true := by
  decide +kernel
def t19280 : CertTree := (.branch false t38800 [(2,t38801),(3,t38802),(4,t38803),(5,t38804),(7,t38805)])
theorem t19280_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,5,7,4] [] [] t19280 = true := by
  dsimp only [t19280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38800_ok,t38801_ok,t38802_ok,t38803_ok,t38804_ok,t38805_ok]
  decide +kernel
def t19279 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19279_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,7,5,0,4] [] [] t19279 = true := by
  decide +kernel
def t19278 : CertTree := (.branch false t38794 [(2,t38795),(3,t38796),(4,t38797),(7,t38798),(9,t38799)])
theorem t19278_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,6,0,5,0,4] [] [] t19278 = true := by
  dsimp only [t19278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38794_ok,t38795_ok,t38796_ok,t38797_ok,t38798_ok,t38799_ok]
  decide +kernel
def t19277 : CertTree := (.branch false t38788 [(2,t38789),(3,t38790),(5,t38791),(7,t38792),(9,t38793)])
theorem t19277_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,6,0,5,0,4] [] [] t19277 = true := by
  dsimp only [t19277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38788_ok,t38789_ok,t38790_ok,t38791_ok,t38792_ok,t38793_ok]
  decide +kernel
def t19276 : CertTree := (.branch false t38782 [(2,t38783),(4,t38784),(5,t38785),(7,t38786),(9,t38787)])
theorem t19276_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,6,0,5,0,4] [] [] t19276 = true := by
  dsimp only [t19276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38782_ok,t38783_ok,t38784_ok,t38785_ok,t38786_ok,t38787_ok]
  decide +kernel
def t19275 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t19275_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,6,0,5,0,4] [] [] t19275 = true := by
  decide +kernel
def t19274 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t19274_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,5,0,4] [7] [] t19274 = true := by
  decide +kernel
def t8890 : CertTree := (.branch false t19281 [(2,t19282),(3,t19283),(4,t19284),(5,t19285),(6,t19286),(9,t19287)])
theorem t8890_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,6,5,0,4] [] [] t8890 = true := by
  dsimp only [t8890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19281_ok,t19282_ok,t19283_ok,t19284_ok,t19285_ok,t19286_ok,t19287_ok]
  decide +kernel
def t8889 : CertTree := (.branch false t19274 [(2,t19275),(3,t19276),(4,t19277),(5,t19278),(7,t19279),(9,t19280)])
theorem t8889_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,6,0,5,0,4] [] [] t8889 = true := by
  dsimp only [t8889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19274_ok,t19275_ok,t19276_ok,t19277_ok,t19278_ok,t19279_ok,t19280_ok]
  decide +kernel
end Pure12L85
