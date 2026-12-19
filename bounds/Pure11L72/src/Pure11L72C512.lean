import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229249 : CertTree := (.conflictDup 2 5 6 10)
theorem t229249_ok : checkTreeNode 11 72 17 [1,13,12,8,7,3,16,5,4,2] [] [] t229249 = true := by
  decide +kernel
def t229248 : CertTree := (.dual 1 [] [])
theorem t229248_ok : checkTreeNode 11 72 17 [1,13,12,8,7,3,0,5,4,2] [16] [] t229248 = true := by
  decide +kernel
def t229247 : CertTree := (.conflictDup 1 3 7 10)
theorem t229247_ok : checkTreeNode 11 72 17 [1,9,13,7,5,3,11,16,4,2] [] [] t229247 = true := by
  decide +kernel
def t229246 : CertTree := (.dual 1 [] [])
theorem t229246_ok : checkTreeNode 11 72 17 [1,9,13,7,5,3,11,0,4,2] [16] [] t229246 = true := by
  decide +kernel
def t227195 : CertTree := (.branch false t229248 [(6,t229249)])
theorem t227195_ok : checkTreeNode 11 72 16 [1,13,12,8,7,3,0,5,4,2] [] [] t227195 = true := by
  dsimp only [t227195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229248_ok,t229249_ok]
  decide +kernel
def t227194 : CertTree := (.conflictDup 3 6 6 10)
theorem t227194_ok : checkTreeNode 11 72 16 [1,12,8,15,7,3,14,5,4,2] [] [] t227194 = true := by
  decide +kernel
def t227193 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t227193_ok : checkTreeNode 11 72 16 [1,12,8,0,7,3,14,5,4,2] [15] [] t227193 = true := by
  decide +kernel
def t227192 : CertTree := (.conflictDup 4 7 7 9)
theorem t227192_ok : checkTreeNode 11 72 16 [1,9,7,13,11,3,5,15,4,2] [12] [] t227192 = true := by
  decide +kernel
def t227191 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227191_ok : checkTreeNode 11 72 16 [1,9,7,13,11,3,5,0,4,2] [15,12] [] t227191 = true := by
  decide +kernel
def t227190 : CertTree := (.branch false t229246 [(7,t229247)])
theorem t227190_ok : checkTreeNode 11 72 16 [1,9,13,7,5,3,11,0,4,2] [] [] t227190 = true := by
  dsimp only [t227190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229246_ok,t229247_ok]
  decide +kernel
def t223313 : CertTree := (.advance 3 5 t227195)
theorem t223313_ok : checkTreeNode 11 72 15 [1,13,12,8,7,3,0,5,4,2] [] [] t223313 = true := by
  dsimp only [t223313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227195_ok]
  decide +kernel
def t223312 : CertTree := (.branch false t227193 [(3,t227194)])
theorem t223312_ok : checkTreeNode 11 72 15 [1,12,8,0,7,3,14,5,4,2] [] [] t223312 = true := by
  dsimp only [t223312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227193_ok,t227194_ok]
  decide +kernel
def t223311 : CertTree := (.conflictDup 0 3 3 5)
theorem t223311_ok : checkTreeNode 11 72 15 [1,12,8,14,7,3,0,5,4,2] [] [] t223311 = true := by
  decide +kernel
def t223310 : CertTree := (.dual 1 [] [])
theorem t223310_ok : checkTreeNode 11 72 15 [1,12,8,0,7,3,0,5,4,2] [14] [] t223310 = true := by
  decide +kernel
def t223309 : CertTree := (.conflictDup 3 6 6 10)
theorem t223309_ok : checkTreeNode 11 72 15 [1,7,13,10,12,3,14,5,4,2] [] [] t223309 = true := by
  decide +kernel
def t223308 : CertTree := (.dual 1 [] [])
theorem t223308_ok : checkTreeNode 11 72 15 [1,7,13,10,12,3,0,5,4,2] [14] [] t223308 = true := by
  decide +kernel
def t223307 : CertTree := (.conflictDup 3 5 6 9)
theorem t223307_ok : checkTreeNode 11 72 15 [1,7,12,10,13,3,14,5,4,2] [] [] t223307 = true := by
  decide +kernel
def t223306 : CertTree := (.dual 1 [] [])
theorem t223306_ok : checkTreeNode 11 72 15 [1,7,12,10,13,3,0,5,4,2] [14] [] t223306 = true := by
  decide +kernel
def t223305 : CertTree := (.conflictDup 3 5 6 10)
theorem t223305_ok : checkTreeNode 11 72 15 [1,7,10,13,12,3,14,5,4,2] [] [] t223305 = true := by
  decide +kernel
def t223304 : CertTree := (.dual 1 [] [])
theorem t223304_ok : checkTreeNode 11 72 15 [1,7,10,13,12,3,0,5,4,2] [14] [] t223304 = true := by
  decide +kernel
def t223303 : CertTree := (.conflictDup 3 5 6 10)
theorem t223303_ok : checkTreeNode 11 72 15 [1,7,10,12,13,3,14,5,4,2] [] [] t223303 = true := by
  decide +kernel
def t223302 : CertTree := (.dual 1 [] [])
theorem t223302_ok : checkTreeNode 11 72 15 [1,7,10,12,13,3,0,5,4,2] [14] [] t223302 = true := by
  decide +kernel
def t223301 : CertTree := (.branch false t227191 [(7,t227192)])
theorem t223301_ok : checkTreeNode 11 72 15 [1,9,7,13,11,3,5,0,4,2] [12] [] t223301 = true := by
  dsimp only [t223301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227191_ok,t227192_ok]
  decide +kernel
def t223300 : CertTree := (.conflictDup 4 7 7 10)
theorem t223300_ok : checkTreeNode 11 72 15 [1,9,7,11,12,3,5,14,4,2] [13] [] t223300 = true := by
  decide +kernel
def t223299 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223299_ok : checkTreeNode 11 72 15 [1,9,7,11,12,3,5,0,4,2] [14,13] [] t223299 = true := by
  decide +kernel
def t223298 : CertTree := (.conflictDup 2 4 7 10)
theorem t223298_ok : checkTreeNode 11 72 15 [1,12,9,11,5,3,7,14,4,2] [] [] t223298 = true := by
  decide +kernel
def t223297 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t223297_ok : checkTreeNode 11 72 15 [1,12,9,11,5,3,7,0,4,2] [14] [] t223297 = true := by
  decide +kernel
def t223296 : CertTree := (.advance 3 6 t227190)
theorem t223296_ok : checkTreeNode 11 72 15 [1,9,13,7,5,3,11,0,4,2] [] [] t223296 = true := by
  dsimp only [t223296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227190_ok]
  decide +kernel
def t223295 : CertTree := (.conflictDup 5 7 7 9)
theorem t223295_ok : checkTreeNode 11 72 15 [1,9,11,7,5,3,14,13,4,2] [] [] t223295 = true := by
  decide +kernel
def t223294 : CertTree := (.dual 2 [(1,p 0x1e39cc)] [])
theorem t223294_ok : checkTreeNode 11 72 15 [1,9,11,7,5,3,0,13,4,2] [14] [] t223294 = true := by
  decide +kernel
def t214158 : CertTree := (.conflictDup 3 6 6 8)
theorem t214158_ok : checkTreeNode 11 72 14 [1,0,12,8,7,3,13,5,4,2] [] [] t214158 = true := by
  decide +kernel
def t214157 : CertTree := (.advance 0 2 t223313)
theorem t214157_ok : checkTreeNode 11 72 14 [1,13,12,8,7,3,0,5,4,2] [] [] t214157 = true := by
  dsimp only [t214157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223313_ok]
  decide +kernel
def t214156 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t214156_ok : checkTreeNode 11 72 14 [1,0,12,8,7,3,0,5,4,2] [13] [] t214156 = true := by
  decide +kernel
def t214155 : CertTree := (.conflictDup 3 6 6 9)
theorem t214155_ok : checkTreeNode 11 72 14 [1,0,8,12,7,3,13,5,4,2] [] [] t214155 = true := by
  decide +kernel
def t214154 : CertTree := (.conflictDup 0 3 3 6)
theorem t214154_ok : checkTreeNode 11 72 14 [1,13,8,12,7,3,0,5,4,2] [] [] t214154 = true := by
  decide +kernel
def t214153 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t214153_ok : checkTreeNode 11 72 14 [1,0,8,12,7,3,0,5,4,2] [13] [] t214153 = true := by
  decide +kernel
def t214152 : CertTree := (.branch false t223310 [(3,t223311),(6,t223312)])
theorem t214152_ok : checkTreeNode 11 72 14 [1,12,8,0,7,3,0,5,4,2] [] [] t214152 = true := by
  dsimp only [t214152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223310_ok,t223311_ok,t223312_ok]
  decide +kernel
def t214151 : CertTree := (.conflictDup 3 5 6 10)
theorem t214151_ok : checkTreeNode 11 72 14 [1,7,0,10,13,3,12,5,4,2] [] [] t214151 = true := by
  decide +kernel
def t214150 : CertTree := (.conflictDup 2 4 6 10)
theorem t214150_ok : checkTreeNode 11 72 14 [1,7,13,10,0,3,12,5,4,2] [] [] t214150 = true := by
  decide +kernel
def t214149 : CertTree := (.dual 2 [(2,p 0x294a)] [])
theorem t214149_ok : checkTreeNode 11 72 14 [1,7,0,10,0,3,12,5,4,2] [13] [] t214149 = true := by
  decide +kernel
def t214148 : CertTree := (.conflictDup 3 5 6 9)
theorem t214148_ok : checkTreeNode 11 72 14 [1,7,0,10,12,3,13,5,4,2] [] [] t214148 = true := by
  decide +kernel
def t214147 : CertTree := (.branch false t223308 [(6,t223309)])
theorem t214147_ok : checkTreeNode 11 72 14 [1,7,13,10,12,3,0,5,4,2] [] [] t214147 = true := by
  dsimp only [t214147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223308_ok,t223309_ok]
  decide +kernel
def t214146 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t214146_ok : checkTreeNode 11 72 14 [1,7,0,10,12,3,0,5,4,2] [13] [] t214146 = true := by
  decide +kernel
def t214145 : CertTree := (.conflictDup 2 4 6 9)
theorem t214145_ok : checkTreeNode 11 72 14 [1,7,12,10,0,3,13,5,4,2] [] [] t214145 = true := by
  decide +kernel
def t214144 : CertTree := (.branch false t223306 [(6,t223307)])
theorem t214144_ok : checkTreeNode 11 72 14 [1,7,12,10,13,3,0,5,4,2] [] [] t214144 = true := by
  dsimp only [t214144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223306_ok,t223307_ok]
  decide +kernel
def t214143 : CertTree := (.dual 1 [] [])
theorem t214143_ok : checkTreeNode 11 72 14 [1,7,12,10,0,3,0,5,4,2] [13] [] t214143 = true := by
  decide +kernel
def t214142 : CertTree := (.conflictDup 0 3 6 8)
theorem t214142_ok : checkTreeNode 11 72 14 [1,7,10,0,12,3,13,5,4,2] [] [] t214142 = true := by
  decide +kernel
def t214141 : CertTree := (.branch false t223304 [(6,t223305)])
theorem t214141_ok : checkTreeNode 11 72 14 [1,7,10,13,12,3,0,5,4,2] [] [] t214141 = true := by
  dsimp only [t214141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223304_ok,t223305_ok]
  decide +kernel
def t214140 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t214140_ok : checkTreeNode 11 72 14 [1,7,10,0,12,3,0,5,4,2] [13] [] t214140 = true := by
  decide +kernel
def t214139 : CertTree := (.conflictDup 2 4 6 9)
theorem t214139_ok : checkTreeNode 11 72 14 [1,7,10,12,0,3,13,5,4,2] [] [] t214139 = true := by
  decide +kernel
def t214138 : CertTree := (.branch false t223302 [(6,t223303)])
theorem t214138_ok : checkTreeNode 11 72 14 [1,7,10,12,13,3,0,5,4,2] [] [] t214138 = true := by
  dsimp only [t214138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223302_ok,t223303_ok]
  decide +kernel
def t214137 : CertTree := (.dual 1 [] [])
theorem t214137_ok : checkTreeNode 11 72 14 [1,7,10,12,0,3,0,5,4,2] [13] [] t214137 = true := by
  decide +kernel
def t214136 : CertTree := (.conflictDup 3 6 7 10)
theorem t214136_ok : checkTreeNode 11 72 14 [1,11,0,9,7,3,5,13,4,2] [] [] t214136 = true := by
  decide +kernel
def t214135 : CertTree := (.conflictDup 1 3 3 7)
theorem t214135_ok : checkTreeNode 11 72 14 [1,11,13,9,7,3,5,0,4,2] [] [] t214135 = true := by
  decide +kernel
def t214134 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t214134_ok : checkTreeNode 11 72 14 [1,11,0,9,7,3,5,0,4,2] [13] [] t214134 = true := by
  decide +kernel
def t214133 : CertTree := (.conflictDup 0 3 5 8)
theorem t214133_ok : checkTreeNode 11 72 14 [1,11,9,0,7,3,5,13,4,2] [] [] t214133 = true := by
  decide +kernel
def t214132 : CertTree := (.conflictDup 1 3 3 5)
theorem t214132_ok : checkTreeNode 11 72 14 [1,11,9,13,7,3,5,0,4,2] [] [] t214132 = true := by
  decide +kernel
def t214131 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t214131_ok : checkTreeNode 11 72 14 [1,11,9,0,7,3,5,0,4,2] [13] [] t214131 = true := by
  decide +kernel
def t214130 : CertTree := (.conflictDup 3 6 7 10)
theorem t214130_ok : checkTreeNode 11 72 14 [1,10,0,7,9,3,5,13,4,2] [] [] t214130 = true := by
  decide +kernel
def t214129 : CertTree := (.conflictDup 0 3 3 7)
theorem t214129_ok : checkTreeNode 11 72 14 [1,10,13,7,9,3,5,0,4,2] [] [] t214129 = true := by
  decide +kernel
def t214128 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t214128_ok : checkTreeNode 11 72 14 [1,10,0,7,9,3,5,0,4,2] [13] [] t214128 = true := by
  decide +kernel
def t214127 : CertTree := (.conflictDup 1 3 7 9)
theorem t214127_ok : checkTreeNode 11 72 14 [1,10,7,9,12,3,5,13,4,2] [] [] t214127 = true := by
  decide +kernel
def t214126 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t214126_ok : checkTreeNode 11 72 14 [1,10,7,9,12,3,5,0,4,2] [13] [] t214126 = true := by
  decide +kernel
def t214125 : CertTree := (.conflictDup 4 7 7 10)
theorem t214125_ok : checkTreeNode 11 72 14 [1,9,7,0,11,3,5,13,4,2] [12] [] t214125 = true := by
  decide +kernel
def t214124 : CertTree := (.advance 4 6 t223301)
theorem t214124_ok : checkTreeNode 11 72 14 [1,9,7,13,11,3,5,0,4,2] [12] [] t214124 = true := by
  dsimp only [t214124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223301_ok]
  decide +kernel
def t214123 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t214123_ok : checkTreeNode 11 72 14 [1,9,7,0,11,3,5,0,4,2] [13,12] [] t214123 = true := by
  decide +kernel
def t214122 : CertTree := (.conflictDup 0 3 7 9)
theorem t214122_ok : checkTreeNode 11 72 14 [1,9,7,11,12,3,5,13,4,2] [] [] t214122 = true := by
  decide +kernel
def t214121 : CertTree := (.branch false t223299 [(7,t223300)])
theorem t214121_ok : checkTreeNode 11 72 14 [1,9,7,11,12,3,5,0,4,2] [13] [] t214121 = true := by
  dsimp only [t214121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223299_ok,t223300_ok]
  decide +kernel
def t214120 : CertTree := (.conflictDup 0 3 7 9)
theorem t214120_ok : checkTreeNode 11 72 14 [1,9,7,11,0,3,5,13,4,2] [12] [] t214120 = true := by
  decide +kernel
def t214119 : CertTree := (.conflictDup 1 3 4 6)
theorem t214119_ok : checkTreeNode 11 72 14 [1,9,7,11,13,3,5,0,4,2] [12] [] t214119 = true := by
  decide +kernel
def t214118 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214118_ok : checkTreeNode 11 72 14 [1,9,7,11,0,3,5,0,4,2] [13,12] [] t214118 = true := by
  decide +kernel
def t214117 : CertTree := (.conflictDup 3 6 7 9)
theorem t214117_ok : checkTreeNode 11 72 14 [1,11,0,9,5,3,7,13,4,2] [] [] t214117 = true := by
  decide +kernel
def t214116 : CertTree := (.conflictDup 1 3 3 7)
theorem t214116_ok : checkTreeNode 11 72 14 [1,11,13,9,5,3,7,0,4,2] [] [] t214116 = true := by
  decide +kernel
def t214115 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t214115_ok : checkTreeNode 11 72 14 [1,11,0,9,5,3,7,0,4,2] [13] [] t214115 = true := by
  decide +kernel
def t214114 : CertTree := (.branch false t223297 [(7,t223298)])
theorem t214114_ok : checkTreeNode 11 72 14 [1,12,9,11,5,3,7,0,4,2] [] [] t214114 = true := by
  dsimp only [t214114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223297_ok,t223298_ok]
  decide +kernel
def t214113 : CertTree := (.conflictDup 1 3 6 8)
theorem t214113_ok : checkTreeNode 11 72 14 [1,11,9,0,5,3,7,13,4,2] [] [] t214113 = true := by
  decide +kernel
def t214112 : CertTree := (.conflictDup 0 3 3 6)
theorem t214112_ok : checkTreeNode 11 72 14 [1,11,9,13,5,3,7,0,4,2] [] [] t214112 = true := by
  decide +kernel
def t214111 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t214111_ok : checkTreeNode 11 72 14 [1,11,9,0,5,3,7,0,4,2] [13] [] t214111 = true := by
  decide +kernel
def t214110 : CertTree := (.conflictDup 1 3 7 10)
theorem t214110_ok : checkTreeNode 11 72 14 [1,10,9,7,5,3,0,13,4,2] [] [] t214110 = true := by
  decide +kernel
def t214109 : CertTree := (.conflictDup 2 4 5 7)
theorem t214109_ok : checkTreeNode 11 72 14 [1,10,9,7,5,3,13,0,4,2] [] [] t214109 = true := by
  decide +kernel
def t214108 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t214108_ok : checkTreeNode 11 72 14 [1,10,9,7,5,3,0,0,4,2] [13] [] t214108 = true := by
  decide +kernel
def t214107 : CertTree := (.conflictDup 4 7 7 10)
theorem t214107_ok : checkTreeNode 11 72 14 [1,9,0,7,5,3,11,13,4,2] [] [] t214107 = true := by
  decide +kernel
def t214106 : CertTree := (.advance 5 7 t223296)
theorem t214106_ok : checkTreeNode 11 72 14 [1,9,13,7,5,3,11,0,4,2] [] [] t214106 = true := by
  dsimp only [t214106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223296_ok]
  decide +kernel
def t214105 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t214105_ok : checkTreeNode 11 72 14 [1,9,0,7,5,3,11,0,4,2] [13] [] t214105 = true := by
  decide +kernel
def t214104 : CertTree := (.branch false t223294 [(6,t223295)])
theorem t214104_ok : checkTreeNode 11 72 14 [1,9,11,7,5,3,0,13,4,2] [] [] t214104 = true := by
  dsimp only [t214104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223294_ok,t223295_ok]
  decide +kernel
def t214103 : CertTree := (.conflictDup 0 3 4 7)
theorem t214103_ok : checkTreeNode 11 72 14 [1,9,11,7,5,3,13,0,4,2] [] [] t214103 = true := by
  decide +kernel
def t214102 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t214102_ok : checkTreeNode 11 72 14 [1,9,11,7,5,3,0,0,4,2] [13] [] t214102 = true := by
  decide +kernel
def t214101 : CertTree := (.conflictDup 4 7 7 10)
theorem t214101_ok : checkTreeNode 11 72 14 [1,9,7,0,5,3,11,13,4,2] [12] [] t214101 = true := by
  decide +kernel
def t214100 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t214100_ok : checkTreeNode 11 72 14 [1,9,7,13,5,3,11,0,4,2] [12] [] t214100 = true := by
  decide +kernel
def t214099 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t214099_ok : checkTreeNode 11 72 14 [1,9,7,0,5,3,11,0,4,2] [13,12] [] t214099 = true := by
  decide +kernel
def t195721 : CertTree := (.conflictDup 3 5 5 7)
theorem t195721_ok : checkTreeNode 11 72 13 [1,0,0,8,7,3,12,5,4,2] [] [] t195721 = true := by
  decide +kernel
def t195720 : CertTree := (.branch false t214156 [(1,t214157),(6,t214158)])
theorem t195720_ok : checkTreeNode 11 72 13 [1,0,12,8,7,3,0,5,4,2] [] [] t195720 = true := by
  dsimp only [t195720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214156_ok,t214157_ok,t214158_ok]
  decide +kernel
def t195719 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t195719_ok : checkTreeNode 11 72 13 [1,12,0,8,7,3,0,5,4,2] [] [] t195719 = true := by
  decide +kernel
def t195718 : CertTree := (.dual 3 [(1,p 0x44739838a1082)] [])
theorem t195718_ok : checkTreeNode 11 72 13 [1,0,0,8,7,3,0,5,4,2] [12] [] t195718 = true := by
  decide +kernel
def t195717 : CertTree := (.dual 5 [(1,p 0xd14830e1882)] [])
theorem t195717_ok : checkTreeNode 11 72 13 [1,0,8,0,7,3,12,5,4,2] [] [] t195717 = true := by
  decide +kernel
def t195716 : CertTree := (.branch false t214153 [(1,t214154),(6,t214155)])
theorem t195716_ok : checkTreeNode 11 72 13 [1,0,8,12,7,3,0,5,4,2] [] [] t195716 = true := by
  dsimp only [t195716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214153_ok,t214154_ok,t214155_ok]
  decide +kernel
def t195715 : CertTree := (.advance 0 2 t214152)
theorem t195715_ok : checkTreeNode 11 72 13 [1,12,8,0,7,3,0,5,4,2] [] [] t195715 = true := by
  dsimp only [t195715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214152_ok]
  decide +kernel
def t195714 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t195714_ok : checkTreeNode 11 72 13 [1,0,8,0,7,3,0,5,4,2] [12] [] t195714 = true := by
  decide +kernel
def t195713 : CertTree := (.conflictDup 3 5 6 8)
theorem t195713_ok : checkTreeNode 11 72 13 [1,0,8,7,10,3,12,5,4,2] [] [] t195713 = true := by
  decide +kernel
def t195712 : CertTree := (.conflictDup 0 2 4 6)
theorem t195712_ok : checkTreeNode 11 72 13 [1,12,8,7,10,3,0,5,4,2] [] [] t195712 = true := by
  decide +kernel
def t195711 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t195711_ok : checkTreeNode 11 72 13 [1,0,8,7,10,3,0,5,4,2] [12] [] t195711 = true := by
  decide +kernel
def t195710 : CertTree := (.conflictDup 3 6 6 9)
theorem t195710_ok : checkTreeNode 11 72 13 [1,0,7,8,10,3,12,5,4,2] [] [] t195710 = true := by
  decide +kernel
def t195709 : CertTree := (.conflictDup 0 2 4 6)
theorem t195709_ok : checkTreeNode 11 72 13 [1,12,7,8,10,3,0,5,4,2] [] [] t195709 = true := by
  decide +kernel
def t195708 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t195708_ok : checkTreeNode 11 72 13 [1,0,7,8,10,3,0,5,4,2] [12] [] t195708 = true := by
  decide +kernel
def t195707 : CertTree := (.branch false t214149 [(2,t214150),(4,t214151)])
theorem t195707_ok : checkTreeNode 11 72 13 [1,7,0,10,0,3,12,5,4,2] [] [] t195707 = true := by
  dsimp only [t195707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214149_ok,t214150_ok,t214151_ok]
  decide +kernel
def t195706 : CertTree := (.branch false t214146 [(2,t214147),(6,t214148)])
theorem t195706_ok : checkTreeNode 11 72 13 [1,7,0,10,12,3,0,5,4,2] [] [] t195706 = true := by
  dsimp only [t195706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214146_ok,t214147_ok,t214148_ok]
  decide +kernel
def t195705 : CertTree := (.branch false t214143 [(4,t214144),(6,t214145)])
theorem t195705_ok : checkTreeNode 11 72 13 [1,7,12,10,0,3,0,5,4,2] [] [] t195705 = true := by
  dsimp only [t195705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214143_ok,t214144_ok,t214145_ok]
  decide +kernel
def t195704 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t195704_ok : checkTreeNode 11 72 13 [1,7,0,10,0,3,0,5,4,2] [12] [] t195704 = true := by
  decide +kernel
def t195703 : CertTree := (.conflictDup 1 3 6 8)
theorem t195703_ok : checkTreeNode 11 72 13 [1,7,10,0,0,3,12,5,4,2] [] [] t195703 = true := by
  decide +kernel
def t195702 : CertTree := (.branch false t214140 [(3,t214141),(6,t214142)])
theorem t195702_ok : checkTreeNode 11 72 13 [1,7,10,0,12,3,0,5,4,2] [] [] t195702 = true := by
  dsimp only [t195702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214140_ok,t214141_ok,t214142_ok]
  decide +kernel
def t195701 : CertTree := (.branch false t214137 [(4,t214138),(6,t214139)])
theorem t195701_ok : checkTreeNode 11 72 13 [1,7,10,12,0,3,0,5,4,2] [] [] t195701 = true := by
  dsimp only [t195701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214137_ok,t214138_ok,t214139_ok]
  decide +kernel
def t195700 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t195700_ok : checkTreeNode 11 72 13 [1,7,10,0,0,3,0,5,4,2] [12] [] t195700 = true := by
  decide +kernel
def t195699 : CertTree := (.conflictDup 3 5 7 9)
theorem t195699_ok : checkTreeNode 11 72 13 [1,0,11,9,7,3,5,12,4,2] [] [] t195699 = true := by
  decide +kernel
def t195698 : CertTree := (.conflictDup 0 3 3 7)
theorem t195698_ok : checkTreeNode 11 72 13 [1,12,11,9,7,3,5,0,4,2] [] [] t195698 = true := by
  decide +kernel
def t195697 : CertTree := (.dual 13 [(1,p 0xa94838a418520a21041a3082)] [])
theorem t195697_ok : checkTreeNode 11 72 13 [1,0,11,9,7,3,5,0,4,2] [12] [] t195697 = true := by
  decide +kernel
def t195696 : CertTree := (.branch false t214134 [(2,t214135),(7,t214136)])
theorem t195696_ok : checkTreeNode 11 72 13 [1,11,0,9,7,3,5,0,4,2] [] [] t195696 = true := by
  dsimp only [t195696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214134_ok,t214135_ok,t214136_ok]
  decide +kernel
def t195695 : CertTree := (.conflictDup 3 5 7 10)
theorem t195695_ok : checkTreeNode 11 72 13 [1,0,9,11,7,3,5,12,4,2] [] [] t195695 = true := by
  decide +kernel
def t195694 : CertTree := (.conflictDup 1 3 3 6)
theorem t195694_ok : checkTreeNode 11 72 13 [1,12,9,11,7,3,5,0,4,2] [] [] t195694 = true := by
  decide +kernel
def t195693 : CertTree := (.dual 13 [(1,p 0xa94838a418520a21041a3082)] [])
theorem t195693_ok : checkTreeNode 11 72 13 [1,0,9,11,7,3,5,0,4,2] [12] [] t195693 = true := by
  decide +kernel
def t195692 : CertTree := (.branch false t214131 [(3,t214132),(7,t214133)])
theorem t195692_ok : checkTreeNode 11 72 13 [1,11,9,0,7,3,5,0,4,2] [] [] t195692 = true := by
  dsimp only [t195692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214131_ok,t214132_ok,t214133_ok]
  decide +kernel
def t195691 : CertTree := (.branch false t214128 [(2,t214129),(7,t214130)])
theorem t195691_ok : checkTreeNode 11 72 13 [1,10,0,7,9,3,5,0,4,2] [] [] t195691 = true := by
  dsimp only [t195691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214128_ok,t214129_ok,t214130_ok]
  decide +kernel
def t195690 : CertTree := (.conflictDup 2 4 7 9)
theorem t195690_ok : checkTreeNode 11 72 13 [1,10,9,7,0,3,5,12,4,2] [] [] t195690 = true := by
  decide +kernel
def t195689 : CertTree := (.conflictDup 0 3 4 7)
theorem t195689_ok : checkTreeNode 11 72 13 [1,10,9,7,12,3,5,0,4,2] [] [] t195689 = true := by
  decide +kernel
def t195688 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t195688_ok : checkTreeNode 11 72 13 [1,10,9,7,0,3,5,0,4,2] [12] [] t195688 = true := by
  decide +kernel
def t195687 : CertTree := (.conflictDup 4 6 7 9)
theorem t195687_ok : checkTreeNode 11 72 13 [1,9,0,7,12,3,5,11,4,2] [] [] t195687 = true := by
  decide +kernel
def t195686 : CertTree := (.conflictDup 0 3 6 10)
theorem t195686_ok : checkTreeNode 11 72 13 [1,9,12,7,0,3,5,11,4,2] [] [] t195686 = true := by
  decide +kernel
def t195685 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195685_ok : checkTreeNode 11 72 13 [1,9,0,7,0,3,5,11,4,2] [12] [] t195685 = true := by
  decide +kernel
def t195684 : CertTree := (.conflictDup 3 5 7 10)
theorem t195684_ok : checkTreeNode 11 72 13 [1,9,0,7,11,3,5,12,4,2] [] [] t195684 = true := by
  decide +kernel
def t195683 : CertTree := (.conflictDup 2 4 4 7)
theorem t195683_ok : checkTreeNode 11 72 13 [1,9,12,7,11,3,5,0,4,2] [] [] t195683 = true := by
  decide +kernel
def t195682 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t195682_ok : checkTreeNode 11 72 13 [1,9,0,7,11,3,5,0,4,2] [12] [] t195682 = true := by
  decide +kernel
def t195681 : CertTree := (.conflictDup 2 4 7 10)
theorem t195681_ok : checkTreeNode 11 72 13 [1,9,11,7,0,3,5,12,4,2] [] [] t195681 = true := by
  decide +kernel
def t195680 : CertTree := (.conflictDup 1 3 4 7)
theorem t195680_ok : checkTreeNode 11 72 13 [1,9,11,7,12,3,5,0,4,2] [] [] t195680 = true := by
  decide +kernel
def t195679 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t195679_ok : checkTreeNode 11 72 13 [1,9,11,7,0,3,5,0,4,2] [12] [] t195679 = true := by
  decide +kernel
def t195678 : CertTree := (.conflictDup 0 3 7 10)
theorem t195678_ok : checkTreeNode 11 72 13 [1,10,7,9,0,3,5,12,4,2] [] [] t195678 = true := by
  decide +kernel
def t195677 : CertTree := (.branch false t214126 [(7,t214127)])
theorem t195677_ok : checkTreeNode 11 72 13 [1,10,7,9,12,3,5,0,4,2] [] [] t195677 = true := by
  dsimp only [t195677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214126_ok,t214127_ok]
  decide +kernel
def t195676 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t195676_ok : checkTreeNode 11 72 13 [1,10,7,9,0,3,5,0,4,2] [12] [] t195676 = true := by
  decide +kernel
def t195675 : CertTree := (.conflictDup 1 3 7 9)
theorem t195675_ok : checkTreeNode 11 72 13 [1,9,7,0,11,3,5,12,4,2] [] [] t195675 = true := by
  decide +kernel
def t195674 : CertTree := (.conflictDup 2 4 4 7)
theorem t195674_ok : checkTreeNode 11 72 13 [1,9,7,12,11,3,5,0,4,2] [] [] t195674 = true := by
  decide +kernel
def t195673 : CertTree := (.branch false t214123 [(3,t214124),(7,t214125)])
theorem t195673_ok : checkTreeNode 11 72 13 [1,9,7,0,11,3,5,0,4,2] [12] [] t195673 = true := by
  dsimp only [t195673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214123_ok,t214124_ok,t214125_ok]
  decide +kernel
def t195672 : CertTree := (.conflictDup 2 4 7 10)
theorem t195672_ok : checkTreeNode 11 72 13 [1,9,7,11,0,3,5,12,4,2] [] [] t195672 = true := by
  decide +kernel
def t195671 : CertTree := (.branch false t214121 [(7,t214122)])
theorem t195671_ok : checkTreeNode 11 72 13 [1,9,7,11,12,3,5,0,4,2] [] [] t195671 = true := by
  dsimp only [t195671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214121_ok,t214122_ok]
  decide +kernel
def t195670 : CertTree := (.branch false t214118 [(4,t214119),(7,t214120)])
theorem t195670_ok : checkTreeNode 11 72 13 [1,9,7,11,0,3,5,0,4,2] [12] [] t195670 = true := by
  dsimp only [t195670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214118_ok,t214119_ok,t214120_ok]
  decide +kernel
def t195669 : CertTree := (.conflictDup 2 4 6 8)
theorem t195669_ok : checkTreeNode 11 72 13 [1,0,10,9,5,3,12,7,4,2] [] [] t195669 = true := by
  decide +kernel
def t195668 : CertTree := (.conflictDup 0 2 7 10)
theorem t195668_ok : checkTreeNode 11 72 13 [1,12,10,9,5,3,0,7,4,2] [] [] t195668 = true := by
  decide +kernel
def t195667 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t195667_ok : checkTreeNode 11 72 13 [1,0,10,9,5,3,0,7,4,2] [12] [] t195667 = true := by
  decide +kernel
def t195666 : CertTree := (.conflictDup 2 4 6 8)
theorem t195666_ok : checkTreeNode 11 72 13 [1,0,9,10,5,3,12,7,4,2] [] [] t195666 = true := by
  decide +kernel
def t195665 : CertTree := (.conflictDup 0 2 7 10)
theorem t195665_ok : checkTreeNode 11 72 13 [1,12,9,10,5,3,0,7,4,2] [] [] t195665 = true := by
  decide +kernel
def t195664 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t195664_ok : checkTreeNode 11 72 13 [1,0,9,10,5,3,0,7,4,2] [12] [] t195664 = true := by
  decide +kernel
def t195663 : CertTree := (.conflictDup 2 5 6 10)
theorem t195663_ok : checkTreeNode 11 72 13 [1,0,11,9,5,3,7,12,4,2] [] [] t195663 = true := by
  decide +kernel
def t195662 : CertTree := (.conflictDup 0 3 3 7)
theorem t195662_ok : checkTreeNode 11 72 13 [1,12,11,9,5,3,7,0,4,2] [] [] t195662 = true := by
  decide +kernel
def t195661 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195661_ok : checkTreeNode 11 72 13 [1,0,11,9,5,3,7,0,4,2] [12] [] t195661 = true := by
  decide +kernel
def t195660 : CertTree := (.branch false t214115 [(2,t214116),(7,t214117)])
theorem t195660_ok : checkTreeNode 11 72 13 [1,11,0,9,5,3,7,0,4,2] [] [] t195660 = true := by
  dsimp only [t195660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214115_ok,t214116_ok,t214117_ok]
  decide +kernel
def t195659 : CertTree := (.conflictDup 3 5 7 9)
theorem t195659_ok : checkTreeNode 11 72 13 [1,0,9,11,5,3,7,12,4,2] [] [] t195659 = true := by
  decide +kernel
def t195658 : CertTree := (.advance 0 2 t214114)
theorem t195658_ok : checkTreeNode 11 72 13 [1,12,9,11,5,3,7,0,4,2] [] [] t195658 = true := by
  dsimp only [t195658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214114_ok]
  decide +kernel
def t195657 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195657_ok : checkTreeNode 11 72 13 [1,0,9,11,5,3,7,0,4,2] [12] [] t195657 = true := by
  decide +kernel
def t195656 : CertTree := (.branch false t214111 [(3,t214112),(7,t214113)])
theorem t195656_ok : checkTreeNode 11 72 13 [1,11,9,0,5,3,7,0,4,2] [] [] t195656 = true := by
  dsimp only [t195656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214111_ok,t214112_ok,t214113_ok]
  decide +kernel
def t195655 : CertTree := (.branch false t214108 [(6,t214109),(7,t214110)])
theorem t195655_ok : checkTreeNode 11 72 13 [1,10,9,7,5,3,0,0,4,2] [] [] t195655 = true := by
  dsimp only [t195655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214108_ok,t214109_ok,t214110_ok]
  decide +kernel
def t195654 : CertTree := (.branch false t214105 [(2,t214106),(7,t214107)])
theorem t195654_ok : checkTreeNode 11 72 13 [1,9,0,7,5,3,11,0,4,2] [] [] t195654 = true := by
  dsimp only [t195654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214105_ok,t214106_ok,t214107_ok]
  decide +kernel
def t195653 : CertTree := (.branch false t214102 [(6,t214103),(7,t214104)])
theorem t195653_ok : checkTreeNode 11 72 13 [1,9,11,7,5,3,0,0,4,2] [] [] t195653 = true := by
  dsimp only [t195653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214102_ok,t214103_ok,t214104_ok]
  decide +kernel
def t195652 : CertTree := (.conflictDup 5 7 7 10)
theorem t195652_ok : checkTreeNode 11 72 13 [1,10,7,0,5,3,12,9,4,2] [] [] t195652 = true := by
  decide +kernel
def t195651 : CertTree := (.conflictDup 1 3 3 5)
theorem t195651_ok : checkTreeNode 11 72 13 [1,10,7,12,5,3,0,9,4,2] [] [] t195651 = true := by
  decide +kernel
def t195650 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t195650_ok : checkTreeNode 11 72 13 [1,10,7,0,5,3,0,9,4,2] [12] [] t195650 = true := by
  decide +kernel
def t195649 : CertTree := (.conflictDup 1 3 7 9)
theorem t195649_ok : checkTreeNode 11 72 13 [1,9,7,0,5,3,11,12,4,2] [] [] t195649 = true := by
  decide +kernel
def t195648 : CertTree := (.conflictDup 2 4 4 7)
theorem t195648_ok : checkTreeNode 11 72 13 [1,9,7,12,5,3,11,0,4,2] [] [] t195648 = true := by
  decide +kernel
def t195647 : CertTree := (.branch false t214099 [(3,t214100),(7,t214101)])
theorem t195647_ok : checkTreeNode 11 72 13 [1,9,7,0,5,3,11,0,4,2] [12] [] t195647 = true := by
  dsimp only [t195647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214099_ok,t214100_ok,t214101_ok]
  decide +kernel
def t167007 : CertTree := (.branch false t195718 [(1,t195719),(2,t195720),(6,t195721)])
theorem t167007_ok : checkTreeNode 11 72 12 [1,0,0,8,7,3,0,5,4,2] [] [] t167007 = true := by
  dsimp only [t167007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195718_ok,t195719_ok,t195720_ok,t195721_ok]
  decide +kernel
def t167006 : CertTree := (.branch false t195714 [(1,t195715),(3,t195716),(6,t195717)])
theorem t167006_ok : checkTreeNode 11 72 12 [1,0,8,0,7,3,0,5,4,2] [] [] t167006 = true := by
  dsimp only [t167006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195714_ok,t195715_ok,t195716_ok,t195717_ok]
  decide +kernel
def t167005 : CertTree := (.branch false t195711 [(1,t195712),(6,t195713)])
theorem t167005_ok : checkTreeNode 11 72 12 [1,0,8,7,10,3,0,5,4,2] [] [] t167005 = true := by
  dsimp only [t167005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195711_ok,t195712_ok,t195713_ok]
  decide +kernel
def t167004 : CertTree := (.branch false t195708 [(1,t195709),(6,t195710)])
theorem t167004_ok : checkTreeNode 11 72 12 [1,0,7,8,10,3,0,5,4,2] [] [] t167004 = true := by
  dsimp only [t167004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195708_ok,t195709_ok,t195710_ok]
  decide +kernel
def t167003 : CertTree := (.branch false t195704 [(2,t195705),(4,t195706),(6,t195707)])
theorem t167003_ok : checkTreeNode 11 72 12 [1,7,0,10,0,3,0,5,4,2] [] [] t167003 = true := by
  dsimp only [t167003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195704_ok,t195705_ok,t195706_ok,t195707_ok]
  decide +kernel
def t167002 : CertTree := (.branch false t195700 [(3,t195701),(4,t195702),(6,t195703)])
theorem t167002_ok : checkTreeNode 11 72 12 [1,7,10,0,0,3,0,5,4,2] [] [] t167002 = true := by
  dsimp only [t167002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195700_ok,t195701_ok,t195702_ok,t195703_ok]
  decide +kernel
def t167001 : CertTree := (.conflictDup 4 7 7 9)
theorem t167001_ok : checkTreeNode 11 72 12 [1,0,0,9,7,3,5,11,4,2] [] [] t167001 = true := by
  decide +kernel
def t167000 : CertTree := (.branch false t195697 [(1,t195698),(7,t195699)])
theorem t167000_ok : checkTreeNode 11 72 12 [1,0,11,9,7,3,5,0,4,2] [] [] t167000 = true := by
  dsimp only [t167000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195697_ok,t195698_ok,t195699_ok]
  decide +kernel
def t166999 : CertTree := (.advance 0 2 t195696)
theorem t166999_ok : checkTreeNode 11 72 12 [1,11,0,9,7,3,5,0,4,2] [] [] t166999 = true := by
  dsimp only [t166999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195696_ok]
  decide +kernel
def t166998 : CertTree := (.dual 10001 [(159,p 0xa94838a41879e3882),(952,p 0xa94838a4186922082),(1111,p 0xa1082)] [])
theorem t166998_ok : checkTreeNode 11 72 12 [1,0,0,9,7,3,5,0,4,2] [11] [] t166998 = true := by
  decide +kernel
def t166997 : CertTree := (.conflictDup 4 7 7 9)
theorem t166997_ok : checkTreeNode 11 72 12 [1,0,9,0,7,3,5,11,4,2] [] [] t166997 = true := by
  decide +kernel
def t166996 : CertTree := (.branch false t195693 [(1,t195694),(7,t195695)])
theorem t166996_ok : checkTreeNode 11 72 12 [1,0,9,11,7,3,5,0,4,2] [] [] t166996 = true := by
  dsimp only [t166996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195693_ok,t195694_ok,t195695_ok]
  decide +kernel
def t166995 : CertTree := (.advance 0 2 t195692)
theorem t166995_ok : checkTreeNode 11 72 12 [1,11,9,0,7,3,5,0,4,2] [] [] t166995 = true := by
  dsimp only [t166995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195692_ok]
  decide +kernel
def t166994 : CertTree := (.dual 10000 [(833,p 0x2a520e290614828f18830e1882),(3334,p 0x10840a1082)] [])
theorem t166994_ok : checkTreeNode 11 72 12 [1,0,9,0,7,3,5,0,4,2] [11] [] t166994 = true := by
  decide +kernel
def t166993 : CertTree := (.advance 4 6 t195691)
theorem t166993_ok : checkTreeNode 11 72 12 [1,10,0,7,9,3,5,0,4,2] [] [] t166993 = true := by
  dsimp only [t166993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195691_ok]
  decide +kernel
def t166992 : CertTree := (.conflictDup 3 5 7 10)
theorem t166992_ok : checkTreeNode 11 72 12 [1,0,9,7,10,3,5,11,4,2] [] [] t166992 = true := by
  decide +kernel
def t166991 : CertTree := (.conflictDup 1 3 3 6)
theorem t166991_ok : checkTreeNode 11 72 12 [1,11,9,7,10,3,5,0,4,2] [] [] t166991 = true := by
  decide +kernel
def t166990 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166990_ok : checkTreeNode 11 72 12 [1,0,9,7,10,3,5,0,4,2] [11] [] t166990 = true := by
  decide +kernel
def t166989 : CertTree := (.branch false t195688 [(4,t195689),(7,t195690)])
theorem t166989_ok : checkTreeNode 11 72 12 [1,10,9,7,0,3,5,0,4,2] [] [] t166989 = true := by
  dsimp only [t166989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195688_ok,t195689_ok,t195690_ok]
  decide +kernel
def t166988 : CertTree := (.branch false t195685 [(2,t195686),(4,t195687)])
theorem t166988_ok : checkTreeNode 11 72 12 [1,9,0,7,0,3,5,11,4,2] [] [] t166988 = true := by
  dsimp only [t166988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195685_ok,t195686_ok,t195687_ok]
  decide +kernel
def t166987 : CertTree := (.branch false t195682 [(2,t195683),(7,t195684)])
theorem t166987_ok : checkTreeNode 11 72 12 [1,9,0,7,11,3,5,0,4,2] [] [] t166987 = true := by
  dsimp only [t166987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195682_ok,t195683_ok,t195684_ok]
  decide +kernel
def t166986 : CertTree := (.branch false t195679 [(4,t195680),(7,t195681)])
theorem t166986_ok : checkTreeNode 11 72 12 [1,9,11,7,0,3,5,0,4,2] [] [] t166986 = true := by
  dsimp only [t166986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195679_ok,t195680_ok,t195681_ok]
  decide +kernel
def t166985 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t166985_ok : checkTreeNode 11 72 12 [1,9,0,7,0,3,5,0,4,2] [11] [] t166985 = true := by
  decide +kernel
def t166984 : CertTree := (.conflictDup 3 6 6 10)
theorem t166984_ok : checkTreeNode 11 72 12 [1,0,7,9,10,3,5,11,4,2] [] [] t166984 = true := by
  decide +kernel
def t166983 : CertTree := (.conflictDup 1 3 4 7)
theorem t166983_ok : checkTreeNode 11 72 12 [1,11,7,9,10,3,5,0,4,2] [] [] t166983 = true := by
  decide +kernel
def t166982 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t166982_ok : checkTreeNode 11 72 12 [1,0,7,9,10,3,5,0,4,2] [11] [] t166982 = true := by
  decide +kernel
def t166981 : CertTree := (.branch false t195676 [(4,t195677),(7,t195678)])
theorem t166981_ok : checkTreeNode 11 72 12 [1,10,7,9,0,3,5,0,4,2] [] [] t166981 = true := by
  dsimp only [t166981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195676_ok,t195677_ok,t195678_ok]
  decide +kernel
def t166980 : CertTree := (.conflictDup 0 3 7 10)
theorem t166980_ok : checkTreeNode 11 72 12 [1,9,7,0,0,3,5,11,4,2] [] [] t166980 = true := by
  decide +kernel
def t166979 : CertTree := (.branch false t195673 [(3,t195674),(7,t195675)])
theorem t166979_ok : checkTreeNode 11 72 12 [1,9,7,0,11,3,5,0,4,2] [] [] t166979 = true := by
  dsimp only [t166979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195673_ok,t195674_ok,t195675_ok]
  decide +kernel
def t166978 : CertTree := (.branch false t195670 [(4,t195671),(7,t195672)])
theorem t166978_ok : checkTreeNode 11 72 12 [1,9,7,11,0,3,5,0,4,2] [] [] t166978 = true := by
  dsimp only [t166978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195670_ok,t195671_ok,t195672_ok]
  decide +kernel
def t166977 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t166977_ok : checkTreeNode 11 72 12 [1,9,7,0,0,3,5,0,4,2] [11] [] t166977 = true := by
  decide +kernel
def t166976 : CertTree := (.branch false t195667 [(1,t195668),(6,t195669)])
theorem t166976_ok : checkTreeNode 11 72 12 [1,0,10,9,5,3,0,7,4,2] [] [] t166976 = true := by
  dsimp only [t166976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195667_ok,t195668_ok,t195669_ok]
  decide +kernel
def t166975 : CertTree := (.branch false t195664 [(1,t195665),(6,t195666)])
theorem t166975_ok : checkTreeNode 11 72 12 [1,0,9,10,5,3,0,7,4,2] [] [] t166975 = true := by
  dsimp only [t166975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195664_ok,t195665_ok,t195666_ok]
  decide +kernel
def t166974 : CertTree := (.conflictDup 3 6 7 10)
theorem t166974_ok : checkTreeNode 11 72 12 [1,0,0,9,5,3,7,11,4,2] [] [] t166974 = true := by
  decide +kernel
def t166973 : CertTree := (.branch false t195661 [(1,t195662),(7,t195663)])
theorem t166973_ok : checkTreeNode 11 72 12 [1,0,11,9,5,3,7,0,4,2] [] [] t166973 = true := by
  dsimp only [t166973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195661_ok,t195662_ok,t195663_ok]
  decide +kernel
def t166972 : CertTree := (.advance 0 2 t195660)
theorem t166972_ok : checkTreeNode 11 72 12 [1,11,0,9,5,3,7,0,4,2] [] [] t166972 = true := by
  dsimp only [t166972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195660_ok]
  decide +kernel
def t166971 : CertTree := (.dual 10001 [(159,p 0xa94838a41879e3882),(952,p 0xa94838a4186922082),(1111,p 0xa1082)] [])
theorem t166971_ok : checkTreeNode 11 72 12 [1,0,0,9,5,3,7,0,4,2] [11] [] t166971 = true := by
  decide +kernel
def t166970 : CertTree := (.conflictDup 4 7 7 9)
theorem t166970_ok : checkTreeNode 11 72 12 [1,0,9,0,5,3,7,11,4,2] [] [] t166970 = true := by
  decide +kernel
def t166969 : CertTree := (.branch false t195657 [(1,t195658),(7,t195659)])
theorem t166969_ok : checkTreeNode 11 72 12 [1,0,9,11,5,3,7,0,4,2] [] [] t166969 = true := by
  dsimp only [t166969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195657_ok,t195658_ok,t195659_ok]
  decide +kernel
def t166968 : CertTree := (.advance 0 2 t195656)
theorem t166968_ok : checkTreeNode 11 72 12 [1,11,9,0,5,3,7,0,4,2] [] [] t166968 = true := by
  dsimp only [t166968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195656_ok]
  decide +kernel
def t166967 : CertTree := (.dual 10000 [(833,p 0x2a520e290614828f18830e1882),(3334,p 0x10840a1082)] [])
theorem t166967_ok : checkTreeNode 11 72 12 [1,0,9,0,5,3,7,0,4,2] [11] [] t166967 = true := by
  decide +kernel
def t166966 : CertTree := (.conflictDup 3 6 7 9)
theorem t166966_ok : checkTreeNode 11 72 12 [1,0,9,7,5,3,10,11,4,2] [] [] t166966 = true := by
  decide +kernel
def t166965 : CertTree := (.conflictDup 0 2 3 5)
theorem t166965_ok : checkTreeNode 11 72 12 [1,11,9,7,5,3,10,0,4,2] [] [] t166965 = true := by
  decide +kernel
def t166964 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166964_ok : checkTreeNode 11 72 12 [1,0,9,7,5,3,10,0,4,2] [11] [] t166964 = true := by
  decide +kernel
def t166963 : CertTree := (.advance 3 5 t195655)
theorem t166963_ok : checkTreeNode 11 72 12 [1,10,9,7,5,3,0,0,4,2] [] [] t166963 = true := by
  dsimp only [t166963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195655_ok]
  decide +kernel
def t166962 : CertTree := (.conflictDup 3 6 7 9)
theorem t166962_ok : checkTreeNode 11 72 12 [1,9,0,7,5,3,0,11,4,2] [] [] t166962 = true := by
  decide +kernel
def t166961 : CertTree := (.advance 3 5 t195654)
theorem t166961_ok : checkTreeNode 11 72 12 [1,9,0,7,5,3,11,0,4,2] [] [] t166961 = true := by
  dsimp only [t166961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195654_ok]
  decide +kernel
def t166960 : CertTree := (.advance 3 5 t195653)
theorem t166960_ok : checkTreeNode 11 72 12 [1,9,11,7,5,3,0,0,4,2] [] [] t166960 = true := by
  dsimp only [t166960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195653_ok]
  decide +kernel
def t166959 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t166959_ok : checkTreeNode 11 72 12 [1,9,0,7,5,3,0,0,4,2] [11] [] t166959 = true := by
  decide +kernel
def t166958 : CertTree := (.branch false t195650 [(3,t195651),(6,t195652)])
theorem t166958_ok : checkTreeNode 11 72 12 [1,10,7,0,5,3,0,9,4,2] [] [] t166958 = true := by
  dsimp only [t166958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195650_ok,t195651_ok,t195652_ok]
  decide +kernel
def t166957 : CertTree := (.conflictDup 3 5 7 10)
theorem t166957_ok : checkTreeNode 11 72 12 [1,0,7,11,5,3,9,10,4,2] [] [] t166957 = true := by
  decide +kernel
def t166956 : CertTree := (.conflictDup 0 3 6 8)
theorem t166956_ok : checkTreeNode 11 72 12 [1,11,7,0,5,3,9,10,4,2] [] [] t166956 = true := by
  decide +kernel
def t166955 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t166955_ok : checkTreeNode 11 72 12 [1,0,7,0,5,3,9,10,4,2] [11] [] t166955 = true := by
  decide +kernel
def t166954 : CertTree := (.conflictDup 3 6 7 10)
theorem t166954_ok : checkTreeNode 11 72 12 [1,0,7,9,5,3,10,11,4,2] [] [] t166954 = true := by
  decide +kernel
def t166953 : CertTree := (.conflictDup 1 3 4 7)
theorem t166953_ok : checkTreeNode 11 72 12 [1,11,7,9,5,3,10,0,4,2] [] [] t166953 = true := by
  decide +kernel
def t166952 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166952_ok : checkTreeNode 11 72 12 [1,0,7,9,5,3,10,0,4,2] [11] [] t166952 = true := by
  decide +kernel
def t166951 : CertTree := (.conflictDup 0 3 7 10)
theorem t166951_ok : checkTreeNode 11 72 12 [1,9,7,0,5,3,0,11,4,2] [] [] t166951 = true := by
  decide +kernel
def t166950 : CertTree := (.branch false t195647 [(3,t195648),(7,t195649)])
theorem t166950_ok : checkTreeNode 11 72 12 [1,9,7,0,5,3,11,0,4,2] [] [] t166950 = true := by
  dsimp only [t166950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195647_ok,t195648_ok,t195649_ok]
  decide +kernel
def t166949 : CertTree := (.conflictDup 1 3 3 5)
theorem t166949_ok : checkTreeNode 11 72 12 [1,9,7,11,5,3,0,0,4,2] [] [] t166949 = true := by
  decide +kernel
def t166948 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t166948_ok : checkTreeNode 11 72 12 [1,9,7,0,5,3,0,0,4,2] [11] [] t166948 = true := by
  decide +kernel
def t130475 : CertTree := (.advance 7 10 t167007)
theorem t130475_ok : checkTreeNode 11 72 11 [1,0,0,8,7,3,0,5,4,2] [] [] t130475 = true := by
  dsimp only [t130475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167007_ok]
  decide +kernel
def t130474 : CertTree := (.advance 7 10 t167006)
theorem t130474_ok : checkTreeNode 11 72 11 [1,0,8,0,7,3,0,5,4,2] [] [] t130474 = true := by
  dsimp only [t130474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167006_ok]
  decide +kernel
def t130473 : CertTree := (.conflictDup 2 4 6 8)
theorem t130473_ok : checkTreeNode 11 72 11 [1,0,8,7,0,3,10,5,4,2] [] [] t130473 = true := by
  decide +kernel
def t130472 : CertTree := (.advance 7 10 t167005)
theorem t130472_ok : checkTreeNode 11 72 11 [1,0,8,7,10,3,0,5,4,2] [] [] t130472 = true := by
  dsimp only [t130472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167005_ok]
  decide +kernel
def t130471 : CertTree := (.conflictDup 0 2 7 10)
theorem t130471_ok : checkTreeNode 11 72 11 [1,10,8,7,0,3,0,5,4,2] [] [] t130471 = true := by
  decide +kernel
def t130470 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t130470_ok : checkTreeNode 11 72 11 [1,0,8,7,0,3,0,5,4,2] [10] [] t130470 = true := by
  decide +kernel
def t130469 : CertTree := (.conflictDup 2 4 6 8)
theorem t130469_ok : checkTreeNode 11 72 11 [1,0,7,8,0,3,10,5,4,2] [] [] t130469 = true := by
  decide +kernel
def t130468 : CertTree := (.advance 7 10 t167004)
theorem t130468_ok : checkTreeNode 11 72 11 [1,0,7,8,10,3,0,5,4,2] [] [] t130468 = true := by
  dsimp only [t130468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167004_ok]
  decide +kernel
def t130467 : CertTree := (.conflictDup 0 2 7 10)
theorem t130467_ok : checkTreeNode 11 72 11 [1,10,7,8,0,3,0,5,4,2] [] [] t130467 = true := by
  decide +kernel
def t130466 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t130466_ok : checkTreeNode 11 72 11 [1,0,7,8,0,3,0,5,4,2] [10] [] t130466 = true := by
  decide +kernel
def t130465 : CertTree := (.dual 3 [(1,p 0x34b1c318818c2)] [])
theorem t130465_ok : checkTreeNode 11 72 11 [1,7,0,0,0,3,10,5,4,2] [] [] t130465 = true := by
  decide +kernel
def t130464 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t130464_ok : checkTreeNode 11 72 11 [1,7,0,0,10,3,0,5,4,2] [] [] t130464 = true := by
  decide +kernel
def t130463 : CertTree := (.advance 7 10 t167003)
theorem t130463_ok : checkTreeNode 11 72 11 [1,7,0,10,0,3,0,5,4,2] [] [] t130463 = true := by
  dsimp only [t130463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167003_ok]
  decide +kernel
def t130462 : CertTree := (.advance 7 10 t167002)
theorem t130462_ok : checkTreeNode 11 72 11 [1,7,10,0,0,3,0,5,4,2] [] [] t130462 = true := by
  dsimp only [t130462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167002_ok]
  decide +kernel
def t130461 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t130461_ok : checkTreeNode 11 72 11 [1,7,0,0,0,3,0,5,4,2] [10] [] t130461 = true := by
  decide +kernel
def t130460 : CertTree := (.branch false t166998 [(1,t166999),(2,t167000),(7,t167001)])
theorem t130460_ok : checkTreeNode 11 72 11 [1,0,0,9,7,3,5,0,4,2] [] [] t130460 = true := by
  dsimp only [t130460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166998_ok,t166999_ok,t167000_ok,t167001_ok]
  decide +kernel
def t130459 : CertTree := (.branch false t166994 [(1,t166995),(3,t166996),(7,t166997)])
theorem t130459_ok : checkTreeNode 11 72 11 [1,0,9,0,7,3,5,0,4,2] [] [] t130459 = true := by
  dsimp only [t130459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166994_ok,t166995_ok,t166996_ok,t166997_ok]
  decide +kernel
def t130458 : CertTree := (.conflictDup 3 5 7 10)
theorem t130458_ok : checkTreeNode 11 72 11 [1,0,0,7,9,3,5,10,4,2] [] [] t130458 = true := by
  decide +kernel
def t130457 : CertTree := (.conflictDup 2 4 4 7)
theorem t130457_ok : checkTreeNode 11 72 11 [1,0,10,7,9,3,5,0,4,2] [] [] t130457 = true := by
  decide +kernel
def t130456 : CertTree := (.advance 0 2 t166993)
theorem t130456_ok : checkTreeNode 11 72 11 [1,10,0,7,9,3,5,0,4,2] [] [] t130456 = true := by
  dsimp only [t130456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166993_ok]
  decide +kernel
def t130455 : CertTree := (.dual 10005 [(385,p 0x2a520e290614828a41079a3082),(1153,p 0x942048a1082),(770,p 0x842048a1082),(1154,p 0x842038a1082)] [])
theorem t130455_ok : checkTreeNode 11 72 11 [1,0,0,7,9,3,5,0,4,2] [10] [] t130455 = true := by
  decide +kernel
def t130454 : CertTree := (.conflictDup 2 4 7 10)
theorem t130454_ok : checkTreeNode 11 72 11 [1,0,9,7,0,3,5,10,4,2] [] [] t130454 = true := by
  decide +kernel
def t130453 : CertTree := (.branch false t166990 [(1,t166991),(7,t166992)])
theorem t130453_ok : checkTreeNode 11 72 11 [1,0,9,7,10,3,5,0,4,2] [] [] t130453 = true := by
  dsimp only [t130453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166990_ok,t166991_ok,t166992_ok]
  decide +kernel
def t130452 : CertTree := (.advance 0 2 t166989)
theorem t130452_ok : checkTreeNode 11 72 11 [1,10,9,7,0,3,5,0,4,2] [] [] t130452 = true := by
  dsimp only [t130452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166989_ok]
  decide +kernel
def t130451 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t130451_ok : checkTreeNode 11 72 11 [1,0,9,7,0,3,5,0,4,2] [10] [] t130451 = true := by
  decide +kernel
def t130450 : CertTree := (.branch false t166985 [(2,t166986),(4,t166987),(7,t166988)])
theorem t130450_ok : checkTreeNode 11 72 11 [1,9,0,7,0,3,5,0,4,2] [] [] t130450 = true := by
  dsimp only [t130450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166985_ok,t166986_ok,t166987_ok,t166988_ok]
  decide +kernel
def t130449 : CertTree := (.dual 4 [(1,p 0xd10830e1882)] [])
theorem t130449_ok : checkTreeNode 11 72 11 [1,0,7,0,9,3,5,10,4,2] [] [] t130449 = true := by
  decide +kernel
def t130448 : CertTree := (.conflictDup 2 4 4 7)
theorem t130448_ok : checkTreeNode 11 72 11 [1,0,7,10,9,3,5,0,4,2] [] [] t130448 = true := by
  decide +kernel
def t130447 : CertTree := (.conflictDup 1 3 4 7)
theorem t130447_ok : checkTreeNode 11 72 11 [1,10,7,0,9,3,5,0,4,2] [] [] t130447 = true := by
  decide +kernel
def t130446 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t130446_ok : checkTreeNode 11 72 11 [1,0,7,0,9,3,5,0,4,2] [10] [] t130446 = true := by
  decide +kernel
def t130445 : CertTree := (.conflictDup 2 4 7 10)
theorem t130445_ok : checkTreeNode 11 72 11 [1,0,7,9,0,3,5,10,4,2] [] [] t130445 = true := by
  decide +kernel
def t130444 : CertTree := (.branch false t166982 [(1,t166983),(7,t166984)])
theorem t130444_ok : checkTreeNode 11 72 11 [1,0,7,9,10,3,5,0,4,2] [] [] t130444 = true := by
  dsimp only [t130444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166982_ok,t166983_ok,t166984_ok]
  decide +kernel
def t130443 : CertTree := (.advance 0 2 t166981)
theorem t130443_ok : checkTreeNode 11 72 11 [1,10,7,9,0,3,5,0,4,2] [] [] t130443 = true := by
  dsimp only [t130443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166981_ok]
  decide +kernel
def t130442 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t130442_ok : checkTreeNode 11 72 11 [1,0,7,9,0,3,5,0,4,2] [10] [] t130442 = true := by
  decide +kernel
def t130441 : CertTree := (.branch false t166977 [(3,t166978),(4,t166979),(7,t166980)])
theorem t130441_ok : checkTreeNode 11 72 11 [1,9,7,0,0,3,5,0,4,2] [] [] t130441 = true := by
  dsimp only [t130441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166977_ok,t166978_ok,t166979_ok,t166980_ok]
  decide +kernel
def t130440 : CertTree := (.conflictDup 5 7 7 10)
theorem t130440_ok : checkTreeNode 11 72 11 [1,0,0,9,5,3,10,7,4,2] [] [] t130440 = true := by
  decide +kernel
def t130439 : CertTree := (.advance 7 9 t166976)
theorem t130439_ok : checkTreeNode 11 72 11 [1,0,10,9,5,3,0,7,4,2] [] [] t130439 = true := by
  dsimp only [t130439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166976_ok]
  decide +kernel
def t130438 : CertTree := (.conflictDup 0 2 7 9)
theorem t130438_ok : checkTreeNode 11 72 11 [1,10,0,9,5,3,0,7,4,2] [] [] t130438 = true := by
  decide +kernel
def t130437 : CertTree := (.dual 2 [(1,p 0x3c739848a1082)] [])
theorem t130437_ok : checkTreeNode 11 72 11 [1,0,0,9,5,3,0,7,4,2] [10] [] t130437 = true := by
  decide +kernel
def t130436 : CertTree := (.conflictDup 5 7 7 10)
theorem t130436_ok : checkTreeNode 11 72 11 [1,0,9,0,5,3,10,7,4,2] [] [] t130436 = true := by
  decide +kernel
def t130435 : CertTree := (.advance 7 9 t166975)
theorem t130435_ok : checkTreeNode 11 72 11 [1,0,9,10,5,3,0,7,4,2] [] [] t130435 = true := by
  dsimp only [t130435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166975_ok]
  decide +kernel
def t130434 : CertTree := (.conflictDup 0 2 7 9)
theorem t130434_ok : checkTreeNode 11 72 11 [1,10,9,0,5,3,0,7,4,2] [] [] t130434 = true := by
  decide +kernel
def t130433 : CertTree := (.dual 4 [(1,p 0x111ce60e728d10830e1882)] [])
theorem t130433_ok : checkTreeNode 11 72 11 [1,0,9,0,5,3,0,7,4,2] [10] [] t130433 = true := by
  decide +kernel
def t130432 : CertTree := (.branch false t166971 [(1,t166972),(2,t166973),(7,t166974)])
theorem t130432_ok : checkTreeNode 11 72 11 [1,0,0,9,5,3,7,0,4,2] [] [] t130432 = true := by
  dsimp only [t130432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166971_ok,t166972_ok,t166973_ok,t166974_ok]
  decide +kernel
def t130431 : CertTree := (.branch false t166967 [(1,t166968),(3,t166969),(7,t166970)])
theorem t130431_ok : checkTreeNode 11 72 11 [1,0,9,0,5,3,7,0,4,2] [] [] t130431 = true := by
  dsimp only [t130431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166967_ok,t166968_ok,t166969_ok,t166970_ok]
  decide +kernel
def t130430 : CertTree := (.conflictDup 2 4 7 10)
theorem t130430_ok : checkTreeNode 11 72 11 [1,0,9,7,5,3,0,10,4,2] [] [] t130430 = true := by
  decide +kernel
def t130429 : CertTree := (.branch false t166964 [(1,t166965),(7,t166966)])
theorem t130429_ok : checkTreeNode 11 72 11 [1,0,9,7,5,3,10,0,4,2] [] [] t130429 = true := by
  dsimp only [t130429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166964_ok,t166965_ok,t166966_ok]
  decide +kernel
def t130428 : CertTree := (.advance 0 2 t166963)
theorem t130428_ok : checkTreeNode 11 72 11 [1,10,9,7,5,3,0,0,4,2] [] [] t130428 = true := by
  dsimp only [t130428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166963_ok]
  decide +kernel
def t130427 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t130427_ok : checkTreeNode 11 72 11 [1,0,9,7,5,3,0,0,4,2] [10] [] t130427 = true := by
  decide +kernel
def t130426 : CertTree := (.branch false t166959 [(2,t166960),(6,t166961),(7,t166962)])
theorem t130426_ok : checkTreeNode 11 72 11 [1,9,0,7,5,3,0,0,4,2] [] [] t130426 = true := by
  dsimp only [t130426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166959_ok,t166960_ok,t166961_ok,t166962_ok]
  decide +kernel
def t130425 : CertTree := (.conflictDup 5 7 7 9)
theorem t130425_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,10,9,4,2] [] [] t130425 = true := by
  decide +kernel
def t130424 : CertTree := (.conflictDup 3 5 7 10)
theorem t130424_ok : checkTreeNode 11 72 11 [1,0,7,10,5,3,0,9,4,2] [] [] t130424 = true := by
  decide +kernel
def t130423 : CertTree := (.advance 0 2 t166958)
theorem t130423_ok : checkTreeNode 11 72 11 [1,10,7,0,5,3,0,9,4,2] [] [] t130423 = true := by
  dsimp only [t130423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166958_ok]
  decide +kernel
def t130422 : CertTree := (.dual 4 [(1,p 0x111ce60e728d10830e1882)] [])
theorem t130422_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,0,9,4,2] [10] [] t130422 = true := by
  decide +kernel
def t130421 : CertTree := (.branch false t166955 [(1,t166956),(3,t166957)])
theorem t130421_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,9,10,4,2] [] [] t130421 = true := by
  dsimp only [t130421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166955_ok,t166956_ok,t166957_ok]
  decide +kernel
def t130420 : CertTree := (.conflictDup 2 4 4 7)
theorem t130420_ok : checkTreeNode 11 72 11 [1,0,7,10,5,3,9,0,4,2] [] [] t130420 = true := by
  decide +kernel
def t130419 : CertTree := (.conflictDup 1 3 4 7)
theorem t130419_ok : checkTreeNode 11 72 11 [1,10,7,0,5,3,9,0,4,2] [] [] t130419 = true := by
  decide +kernel
def t130418 : CertTree := (.dual 10006 [(556,p 0x2a520e290614828f1c831a3082),(1111,p 0x521014840e1882)] [])
theorem t130418_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,9,0,4,2] [10] [] t130418 = true := by
  decide +kernel
def t130417 : CertTree := (.conflictDup 2 4 7 10)
theorem t130417_ok : checkTreeNode 11 72 11 [1,0,7,9,5,3,0,10,4,2] [] [] t130417 = true := by
  decide +kernel
def t130416 : CertTree := (.branch false t166952 [(1,t166953),(7,t166954)])
theorem t130416_ok : checkTreeNode 11 72 11 [1,0,7,9,5,3,10,0,4,2] [] [] t130416 = true := by
  dsimp only [t130416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166952_ok,t166953_ok,t166954_ok]
  decide +kernel
def t130415 : CertTree := (.conflictDup 1 3 3 6)
theorem t130415_ok : checkTreeNode 11 72 11 [1,10,7,9,5,3,0,0,4,2] [] [] t130415 = true := by
  decide +kernel
def t130414 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t130414_ok : checkTreeNode 11 72 11 [1,0,7,9,5,3,0,0,4,2] [10] [] t130414 = true := by
  decide +kernel
def t130413 : CertTree := (.branch false t166948 [(3,t166949),(6,t166950),(7,t166951)])
theorem t130413_ok : checkTreeNode 11 72 11 [1,9,7,0,5,3,0,0,4,2] [] [] t130413 = true := by
  dsimp only [t130413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166948_ok,t166949_ok,t166950_ok,t166951_ok]
  decide +kernel
def t90845 : CertTree := (.advance 4 6 t130475)
theorem t90845_ok : checkTreeNode 11 72 10 [1,0,0,8,7,3,0,5,4,2] [] [] t90845 = true := by
  dsimp only [t90845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130475_ok]
  decide +kernel
def t90844 : CertTree := (.advance 4 6 t130474)
theorem t90844_ok : checkTreeNode 11 72 10 [1,0,8,0,7,3,0,5,4,2] [] [] t90844 = true := by
  dsimp only [t90844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130474_ok]
  decide +kernel
def t90843 : CertTree := (.branch false t130470 [(1,t130471),(4,t130472),(6,t130473)])
theorem t90843_ok : checkTreeNode 11 72 10 [1,0,8,7,0,3,0,5,4,2] [] [] t90843 = true := by
  dsimp only [t90843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130470_ok,t130471_ok,t130472_ok,t130473_ok]
  decide +kernel
def t90842 : CertTree := (.branch false t130466 [(1,t130467),(4,t130468),(6,t130469)])
theorem t90842_ok : checkTreeNode 11 72 10 [1,0,7,8,0,3,0,5,4,2] [] [] t90842 = true := by
  dsimp only [t90842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130466_ok,t130467_ok,t130468_ok,t130469_ok]
  decide +kernel
def t90841 : CertTree := (.branch false t130461 [(2,t130462),(3,t130463),(4,t130464),(6,t130465)])
theorem t90841_ok : checkTreeNode 11 72 10 [1,7,0,0,0,3,0,5,4,2] [] [] t90841 = true := by
  dsimp only [t90841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130461_ok,t130462_ok,t130463_ok,t130464_ok,t130465_ok]
  decide +kernel
def t90840 : CertTree := (.conflictDup 4 7 7 10)
theorem t90840_ok : checkTreeNode 11 72 10 [1,0,0,0,7,3,5,9,4,2] [] [] t90840 = true := by
  decide +kernel
def t90839 : CertTree := (.advance 4 6 t130460)
theorem t90839_ok : checkTreeNode 11 72 10 [1,0,0,9,7,3,5,0,4,2] [] [] t90839 = true := by
  dsimp only [t90839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130460_ok]
  decide +kernel
def t90838 : CertTree := (.advance 4 6 t130459)
theorem t90838_ok : checkTreeNode 11 72 10 [1,0,9,0,7,3,5,0,4,2] [] [] t90838 = true := by
  dsimp only [t90838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130459_ok]
  decide +kernel
def t90837 : CertTree := (.conflictDup 0 2 4 6)
theorem t90837_ok : checkTreeNode 11 72 10 [1,9,0,0,7,3,5,0,4,2] [] [] t90837 = true := by
  decide +kernel
def t90836 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e6922082),(3333,p 0x21081238a1082)] [])
theorem t90836_ok : checkTreeNode 11 72 10 [1,0,0,0,7,3,5,0,4,2] [9] [] t90836 = true := by
  decide +kernel
def t90835 : CertTree := (.dual 13 [(1,p 0x4472905922082),(1,p 0x3c62904922082)] [])
theorem t90835_ok : checkTreeNode 11 72 10 [1,0,0,7,0,3,5,9,4,2] [] [] t90835 = true := by
  decide +kernel
def t90834 : CertTree := (.branch false t130455 [(1,t130456),(2,t130457),(7,t130458)])
theorem t90834_ok : checkTreeNode 11 72 10 [1,0,0,7,9,3,5,0,4,2] [] [] t90834 = true := by
  dsimp only [t90834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130455_ok,t130456_ok,t130457_ok,t130458_ok]
  decide +kernel
def t90833 : CertTree := (.branch false t130451 [(1,t130452),(4,t130453),(7,t130454)])
theorem t90833_ok : checkTreeNode 11 72 10 [1,0,9,7,0,3,5,0,4,2] [] [] t90833 = true := by
  dsimp only [t90833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130451_ok,t130452_ok,t130453_ok,t130454_ok]
  decide +kernel
def t90832 : CertTree := (.advance 0 2 t130450)
theorem t90832_ok : checkTreeNode 11 72 10 [1,9,0,7,0,3,5,0,4,2] [] [] t90832 = true := by
  dsimp only [t90832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130450_ok]
  decide +kernel
def t90831 : CertTree := (.dual 10001 [(159,p 0x54a41c520c3c729079e3882),(952,p 0x54a41c520c3c72906922082),(1111,p 0xa1082)] [])
theorem t90831_ok : checkTreeNode 11 72 10 [1,0,0,7,0,3,5,0,4,2] [9] [] t90831 = true := by
  decide +kernel
def t90830 : CertTree := (.dual 8 [(1,p 0x44b10830e1882),(1,p 0x3c910830e1882)] [])
theorem t90830_ok : checkTreeNode 11 72 10 [1,0,7,0,0,3,5,9,4,2] [] [] t90830 = true := by
  decide +kernel
def t90829 : CertTree := (.branch false t130446 [(1,t130447),(3,t130448),(7,t130449)])
theorem t90829_ok : checkTreeNode 11 72 10 [1,0,7,0,9,3,5,0,4,2] [] [] t90829 = true := by
  dsimp only [t90829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130446_ok,t130447_ok,t130448_ok,t130449_ok]
  decide +kernel
def t90828 : CertTree := (.branch false t130442 [(1,t130443),(4,t130444),(7,t130445)])
theorem t90828_ok : checkTreeNode 11 72 10 [1,0,7,9,0,3,5,0,4,2] [] [] t90828 = true := by
  dsimp only [t90828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130442_ok,t130443_ok,t130444_ok,t130445_ok]
  decide +kernel
def t90827 : CertTree := (.advance 0 2 t130441)
theorem t90827_ok : checkTreeNode 11 72 10 [1,9,7,0,0,3,5,0,4,2] [] [] t90827 = true := by
  dsimp only [t90827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130441_ok]
  decide +kernel
def t90826 : CertTree := (.dual 10 [(1,p 0x54a41c520c44f1883122082),(1,p 0xb10840a1082)] [])
theorem t90826_ok : checkTreeNode 11 72 10 [1,0,7,0,0,3,5,0,4,2] [9] [] t90826 = true := by
  decide +kernel
def t90825 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t90825_ok : checkTreeNode 11 72 10 [1,0,0,0,5,3,9,7,4,2] [] [] t90825 = true := by
  decide +kernel
def t90824 : CertTree := (.branch false t130437 [(1,t130438),(2,t130439),(6,t130440)])
theorem t90824_ok : checkTreeNode 11 72 10 [1,0,0,9,5,3,0,7,4,2] [] [] t90824 = true := by
  dsimp only [t90824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130437_ok,t130438_ok,t130439_ok,t130440_ok]
  decide +kernel
def t90823 : CertTree := (.branch false t130433 [(1,t130434),(3,t130435),(6,t130436)])
theorem t90823_ok : checkTreeNode 11 72 10 [1,0,9,0,5,3,0,7,4,2] [] [] t90823 = true := by
  dsimp only [t90823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130433_ok,t130434_ok,t130435_ok,t130436_ok]
  decide +kernel
def t90822 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t90822_ok : checkTreeNode 11 72 10 [1,9,0,0,5,3,0,7,4,2] [] [] t90822 = true := by
  decide +kernel
def t90821 : CertTree := (.dual 10005 [(556,p 0x2a51cc24e51e6922082),(833,p 0xf1ce61638e1882),(1667,p 0x1ce71638a1082)] [])
theorem t90821_ok : checkTreeNode 11 72 10 [1,0,0,0,5,3,0,7,4,2] [9] [] t90821 = true := by
  decide +kernel
def t90820 : CertTree := (.conflictDup 4 7 7 10)
theorem t90820_ok : checkTreeNode 11 72 10 [1,0,0,0,5,3,7,9,4,2] [] [] t90820 = true := by
  decide +kernel
def t90819 : CertTree := (.advance 5 7 t130432)
theorem t90819_ok : checkTreeNode 11 72 10 [1,0,0,9,5,3,7,0,4,2] [] [] t90819 = true := by
  dsimp only [t90819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130432_ok]
  decide +kernel
def t90818 : CertTree := (.advance 5 7 t130431)
theorem t90818_ok : checkTreeNode 11 72 10 [1,0,9,0,5,3,7,0,4,2] [] [] t90818 = true := by
  dsimp only [t90818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130431_ok]
  decide +kernel
def t90817 : CertTree := (.conflictDup 0 2 5 7)
theorem t90817_ok : checkTreeNode 11 72 10 [1,9,0,0,5,3,7,0,4,2] [] [] t90817 = true := by
  decide +kernel
def t90816 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t90816_ok : checkTreeNode 11 72 10 [1,0,0,0,5,3,7,0,4,2] [9] [] t90816 = true := by
  decide +kernel
def t90815 : CertTree := (.conflictDup 3 6 7 10)
theorem t90815_ok : checkTreeNode 11 72 10 [1,0,0,7,5,3,0,9,4,2] [] [] t90815 = true := by
  decide +kernel
def t90814 : CertTree := (.conflictDup 3 5 5 7)
theorem t90814_ok : checkTreeNode 11 72 10 [1,0,0,7,5,3,9,0,4,2] [] [] t90814 = true := by
  decide +kernel
def t90813 : CertTree := (.branch false t130427 [(1,t130428),(6,t130429),(7,t130430)])
theorem t90813_ok : checkTreeNode 11 72 10 [1,0,9,7,5,3,0,0,4,2] [] [] t90813 = true := by
  dsimp only [t90813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130427_ok,t130428_ok,t130429_ok,t130430_ok]
  decide +kernel
def t90812 : CertTree := (.advance 0 2 t130426)
theorem t90812_ok : checkTreeNode 11 72 10 [1,9,0,7,5,3,0,0,4,2] [] [] t90812 = true := by
  dsimp only [t90812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130426_ok]
  decide +kernel
def t90811 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t90811_ok : checkTreeNode 11 72 10 [1,0,0,7,5,3,0,0,4,2] [9] [] t90811 = true := by
  decide +kernel
def t90810 : CertTree := (.branch false t130422 [(1,t130423),(3,t130424),(6,t130425)])
theorem t90810_ok : checkTreeNode 11 72 10 [1,0,7,0,5,3,0,9,4,2] [] [] t90810 = true := by
  dsimp only [t90810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130422_ok,t130423_ok,t130424_ok,t130425_ok]
  decide +kernel
def t90809 : CertTree := (.branch false t130418 [(1,t130419),(3,t130420),(7,t130421)])
theorem t90809_ok : checkTreeNode 11 72 10 [1,0,7,0,5,3,9,0,4,2] [] [] t90809 = true := by
  dsimp only [t90809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130418_ok,t130419_ok,t130420_ok,t130421_ok]
  decide +kernel
def t90808 : CertTree := (.branch false t130414 [(1,t130415),(6,t130416),(7,t130417)])
theorem t90808_ok : checkTreeNode 11 72 10 [1,0,7,9,5,3,0,0,4,2] [] [] t90808 = true := by
  dsimp only [t90808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130414_ok,t130415_ok,t130416_ok,t130417_ok]
  decide +kernel
def t90807 : CertTree := (.advance 0 2 t130413)
theorem t90807_ok : checkTreeNode 11 72 10 [1,9,7,0,5,3,0,0,4,2] [] [] t90807 = true := by
  dsimp only [t90807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130413_ok]
  decide +kernel
def t90806 : CertTree := (.dual 4 [(1,p 0x5511ce60e728d10830e1882)] [])
theorem t90806_ok : checkTreeNode 11 72 10 [1,0,7,0,5,3,0,0,4,2] [9] [] t90806 = true := by
  decide +kernel
def t54809 : CertTree := (.conflictDup 5 7 7 10)
theorem t54809_ok : checkTreeNode 11 72 9 [1,0,0,0,7,3,8,5,4,2] [] [] t54809 = true := by
  decide +kernel
def t54808 : CertTree := (.advance 7 9 t90845)
theorem t54808_ok : checkTreeNode 11 72 9 [1,0,0,8,7,3,0,5,4,2] [] [] t54808 = true := by
  dsimp only [t54808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90845_ok]
  decide +kernel
def t54807 : CertTree := (.advance 7 9 t90844)
theorem t54807_ok : checkTreeNode 11 72 9 [1,0,8,0,7,3,0,5,4,2] [] [] t54807 = true := by
  dsimp only [t54807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90844_ok]
  decide +kernel
def t54806 : CertTree := (.conflictDup 0 2 7 9)
theorem t54806_ok : checkTreeNode 11 72 9 [1,8,0,0,7,3,0,5,4,2] [] [] t54806 = true := by
  decide +kernel
def t54805 : CertTree := (.dual 8 [(1,p 0x2a41cc1ce51a5922082),(1,p 0x1ce71238a1082)] [])
theorem t54805_ok : checkTreeNode 11 72 9 [1,0,0,0,7,3,0,5,4,2] [8] [] t54805 = true := by
  decide +kernel
def t54804 : CertTree := (.conflictDup 5 7 7 10)
theorem t54804_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,8,5,4,2] [] [] t54804 = true := by
  decide +kernel
def t54803 : CertTree := (.conflictDup 4 6 7 10)
theorem t54803_ok : checkTreeNode 11 72 9 [1,0,0,7,8,3,0,5,4,2] [] [] t54803 = true := by
  decide +kernel
def t54802 : CertTree := (.advance 7 9 t90843)
theorem t54802_ok : checkTreeNode 11 72 9 [1,0,8,7,0,3,0,5,4,2] [] [] t54802 = true := by
  dsimp only [t54802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90843_ok]
  decide +kernel
def t54801 : CertTree := (.conflictDup 0 2 7 9)
theorem t54801_ok : checkTreeNode 11 72 9 [1,8,0,7,0,3,0,5,4,2] [] [] t54801 = true := by
  decide +kernel
def t54800 : CertTree := (.dual 10000 [(909,p 0x2a51cc3c62906922082),(455,p 0x1e39cc34629048e1882),(454,p 0x1e39cc34629048a1082)] [])
theorem t54800_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,0,5,4,2] [8] [] t54800 = true := by
  decide +kernel
def t54799 : CertTree := (.conflictDup 5 7 7 10)
theorem t54799_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,8,5,4,2] [] [] t54799 = true := by
  decide +kernel
def t54798 : CertTree := (.conflictDup 4 6 7 10)
theorem t54798_ok : checkTreeNode 11 72 9 [1,0,7,0,8,3,0,5,4,2] [] [] t54798 = true := by
  decide +kernel
def t54797 : CertTree := (.advance 7 9 t90842)
theorem t54797_ok : checkTreeNode 11 72 9 [1,0,7,8,0,3,0,5,4,2] [] [] t54797 = true := by
  dsimp only [t54797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90842_ok]
  decide +kernel
def t54796 : CertTree := (.conflictDup 0 2 7 9)
theorem t54796_ok : checkTreeNode 11 72 9 [1,8,7,0,0,3,0,5,4,2] [] [] t54796 = true := by
  decide +kernel
def t54795 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t54795_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,0,5,4,2] [8] [] t54795 = true := by
  decide +kernel
def t54794 : CertTree := (.advance 7 9 t90841)
theorem t54794_ok : checkTreeNode 11 72 9 [1,7,0,0,0,3,0,5,4,2] [] [] t54794 = true := by
  dsimp only [t54794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90841_ok]
  decide +kernel
def t54793 : CertTree := (.branch false t90836 [(1,t90837),(2,t90838),(3,t90839),(7,t90840)])
theorem t54793_ok : checkTreeNode 11 72 9 [1,0,0,0,7,3,5,0,4,2] [] [] t54793 = true := by
  dsimp only [t54793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90836_ok,t90837_ok,t90838_ok,t90839_ok,t90840_ok]
  decide +kernel
def t54792 : CertTree := (.branch false t90831 [(1,t90832),(2,t90833),(4,t90834),(7,t90835)])
theorem t54792_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,5,0,4,2] [] [] t54792 = true := by
  dsimp only [t54792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90831_ok,t90832_ok,t90833_ok,t90834_ok,t90835_ok]
  decide +kernel
def t54791 : CertTree := (.branch false t90826 [(1,t90827),(3,t90828),(4,t90829),(7,t90830)])
theorem t54791_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,5,0,4,2] [] [] t54791 = true := by
  dsimp only [t54791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90826_ok,t90827_ok,t90828_ok,t90829_ok,t90830_ok]
  decide +kernel
def t54790 : CertTree := (.branch false t90821 [(1,t90822),(2,t90823),(3,t90824),(6,t90825)])
theorem t54790_ok : checkTreeNode 11 72 9 [1,0,0,0,5,3,0,7,4,2] [] [] t54790 = true := by
  dsimp only [t54790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90821_ok,t90822_ok,t90823_ok,t90824_ok,t90825_ok]
  decide +kernel
def t54789 : CertTree := (.branch false t90816 [(1,t90817),(2,t90818),(3,t90819),(7,t90820)])
theorem t54789_ok : checkTreeNode 11 72 9 [1,0,0,0,5,3,7,0,4,2] [] [] t54789 = true := by
  dsimp only [t54789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90816_ok,t90817_ok,t90818_ok,t90819_ok,t90820_ok]
  decide +kernel
def t54788 : CertTree := (.branch false t90811 [(1,t90812),(2,t90813),(6,t90814),(7,t90815)])
theorem t54788_ok : checkTreeNode 11 72 9 [1,0,0,7,5,3,0,0,4,2] [] [] t54788 = true := by
  dsimp only [t54788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90811_ok,t90812_ok,t90813_ok,t90814_ok,t90815_ok]
  decide +kernel
def t54787 : CertTree := (.branch false t90806 [(1,t90807),(3,t90808),(6,t90809),(7,t90810)])
theorem t54787_ok : checkTreeNode 11 72 9 [1,0,7,0,5,3,0,0,4,2] [] [] t54787 = true := by
  dsimp only [t54787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90806_ok,t90807_ok,t90808_ok,t90809_ok,t90810_ok]
  decide +kernel
def t28215 : CertTree := (.dual 2 [(1,p 0x59238a1082),(1,p 0x162108)] [])
theorem t28215_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,7,5,4,2] [] [] t28215 = true := by
  decide +kernel
def t28214 : CertTree := (.branch false t54805 [(1,t54806),(2,t54807),(3,t54808),(6,t54809)])
theorem t28214_ok : checkTreeNode 11 72 8 [1,0,0,0,7,3,0,5,4,2] [] [] t28214 = true := by
  dsimp only [t28214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54805_ok,t54806_ok,t54807_ok,t54808_ok,t54809_ok]
  decide +kernel
def t28213 : CertTree := (.branch false t54800 [(1,t54801),(2,t54802),(4,t54803),(6,t54804)])
theorem t28213_ok : checkTreeNode 11 72 8 [1,0,0,7,0,3,0,5,4,2] [] [] t28213 = true := by
  dsimp only [t28213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54800_ok,t54801_ok,t54802_ok,t54803_ok,t54804_ok]
  decide +kernel
def t28212 : CertTree := (.branch false t54795 [(1,t54796),(3,t54797),(4,t54798),(6,t54799)])
theorem t28212_ok : checkTreeNode 11 72 8 [1,0,7,0,0,3,0,5,4,2] [] [] t28212 = true := by
  dsimp only [t28212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54795_ok,t54796_ok,t54797_ok,t54798_ok,t54799_ok]
  decide +kernel
def t28211 : CertTree := (.advance 0 2 t54794)
theorem t28211_ok : checkTreeNode 11 72 8 [1,7,0,0,0,3,0,5,4,2] [] [] t28211 = true := by
  dsimp only [t28211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54794_ok]
  decide +kernel
def t28210 : CertTree := (.dual 8 [(1,p 0x54839879a5922082),(1,p 0x739c69238a1082)] [])
theorem t28210_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,0,5,4,2] [7] [] t28210 = true := by
  decide +kernel
def t28209 : CertTree := (.dual 8 [(1,p 0x79a5922082),(1,p 0x69238a1082)] [])
theorem t28209_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,5,7,4,2] [] [] t28209 = true := by
  decide +kernel
def t28208 : CertTree := (.advance 5 7 t54793)
theorem t28208_ok : checkTreeNode 11 72 8 [1,0,0,0,7,3,5,0,4,2] [] [] t28208 = true := by
  dsimp only [t28208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54793_ok]
  decide +kernel
def t28207 : CertTree := (.advance 5 7 t54792)
theorem t28207_ok : checkTreeNode 11 72 8 [1,0,0,7,0,3,5,0,4,2] [] [] t28207 = true := by
  dsimp only [t28207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54792_ok]
  decide +kernel
def t28206 : CertTree := (.advance 5 7 t54791)
theorem t28206_ok : checkTreeNode 11 72 8 [1,0,7,0,0,3,5,0,4,2] [] [] t28206 = true := by
  dsimp only [t28206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54791_ok]
  decide +kernel
def t28205 : CertTree := (.conflictDup 0 2 5 7)
theorem t28205_ok : checkTreeNode 11 72 8 [1,7,0,0,0,3,5,0,4,2] [] [] t28205 = true := by
  decide +kernel
def t28204 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t28204_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,5,0,4,2] [7] [] t28204 = true := by
  decide +kernel
def t28203 : CertTree := (.advance 4 6 t54790)
theorem t28203_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,7,4,2] [] [] t28203 = true := by
  dsimp only [t28203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54790_ok]
  decide +kernel
def t28202 : CertTree := (.advance 4 6 t54789)
theorem t28202_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,7,0,4,2] [] [] t28202 = true := by
  dsimp only [t28202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54789_ok]
  decide +kernel
def t28201 : CertTree := (.advance 4 6 t54788)
theorem t28201_ok : checkTreeNode 11 72 8 [1,0,0,7,5,3,0,0,4,2] [] [] t28201 = true := by
  dsimp only [t28201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54788_ok]
  decide +kernel
def t28200 : CertTree := (.advance 4 6 t54787)
theorem t28200_ok : checkTreeNode 11 72 8 [1,0,7,0,5,3,0,0,4,2] [] [] t28200 = true := by
  dsimp only [t28200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54787_ok]
  decide +kernel
def t28199 : CertTree := (.conflictDup 0 2 4 6)
theorem t28199_ok : checkTreeNode 11 72 8 [1,7,0,0,5,3,0,0,4,2] [] [] t28199 = true := by
  decide +kernel
def t28198 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t28198_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,0,4,2] [7] [] t28198 = true := by
  decide +kernel
def t11731 : CertTree := (.branch false t28210 [(1,t28211),(2,t28212),(3,t28213),(4,t28214),(6,t28215)])
theorem t11731_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,0,5,4,2] [] [] t11731 = true := by
  dsimp only [t11731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28210_ok,t28211_ok,t28212_ok,t28213_ok,t28214_ok,t28215_ok]
  decide +kernel
def t11730 : CertTree := (.branch false t28204 [(1,t28205),(2,t28206),(3,t28207),(4,t28208),(7,t28209)])
theorem t11730_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,5,0,4,2] [] [] t11730 = true := by
  dsimp only [t11730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28204_ok,t28205_ok,t28206_ok,t28207_ok,t28208_ok,t28209_ok]
  decide +kernel
def t11729 : CertTree := (.branch false t28198 [(1,t28199),(2,t28200),(3,t28201),(6,t28202),(7,t28203)])
theorem t11729_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,0,4,2] [] [] t11729 = true := by
  dsimp only [t11729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28198_ok,t28199_ok,t28200_ok,t28201_ok,t28202_ok,t28203_ok]
  decide +kernel
def t3709 : CertTree := (.advance 8 10 t11731)
theorem t3709_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,5,4,2] [] [] t3709 = true := by
  dsimp only [t3709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11731_ok]
  decide +kernel
def t3708 : CertTree := (.advance 8 10 t11730)
theorem t3708_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,5,0,4,2] [] [] t3708 = true := by
  dsimp only [t3708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11730_ok]
  decide +kernel
def t3707 : CertTree := (.advance 8 10 t11729)
theorem t3707_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,0,0,4,2] [] [] t3707 = true := by
  dsimp only [t3707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11729_ok]
  decide +kernel
end Pure11L72
