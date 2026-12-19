import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227616 : CertTree := (.conflictDup 3 6 7 10)
theorem t227616_ok : checkTreeNode 11 72 16 [3,1,9,15,6,2,12,7,11,5] [] [] t227616 = true := by
  decide +kernel
def t227615 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227615_ok : checkTreeNode 11 72 16 [3,1,9,0,6,2,12,7,11,5] [15] [] t227615 = true := by
  decide +kernel
def t224166 : CertTree := (.conflictDup 1 4 7 10)
theorem t224166_ok : checkTreeNode 11 72 15 [3,1,14,10,6,2,9,13,7,5] [] [] t224166 = true := by
  decide +kernel
def t224165 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224165_ok : checkTreeNode 11 72 15 [3,1,0,10,6,2,9,13,7,5] [14] [] t224165 = true := by
  decide +kernel
def t224164 : CertTree := (.branch false t227615 [(3,t227616)])
theorem t224164_ok : checkTreeNode 11 72 15 [3,1,9,0,6,2,12,7,11,5] [] [] t224164 = true := by
  dsimp only [t224164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227615_ok,t227616_ok]
  decide +kernel
def t216063 : CertTree := (.conflictDup 3 5 6 8)
theorem t216063_ok : checkTreeNode 11 72 14 [3,1,0,10,9,2,6,13,7,5] [] [] t216063 = true := by
  decide +kernel
def t216062 : CertTree := (.conflictDup 0 3 4 7)
theorem t216062_ok : checkTreeNode 11 72 14 [3,1,13,10,9,2,6,0,7,5] [] [] t216062 = true := by
  decide +kernel
def t216061 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216061_ok : checkTreeNode 11 72 14 [3,1,0,10,9,2,6,0,7,5] [13] [] t216061 = true := by
  decide +kernel
def t216060 : CertTree := (.conflictDup 1 4 7 9)
theorem t216060_ok : checkTreeNode 11 72 14 [3,1,10,9,0,2,6,13,7,5] [] [] t216060 = true := by
  decide +kernel
def t216059 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216059_ok : checkTreeNode 11 72 14 [3,1,10,9,13,2,6,0,7,5] [] [] t216059 = true := by
  decide +kernel
def t216058 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216058_ok : checkTreeNode 11 72 14 [3,1,10,9,0,2,6,0,7,5] [13] [] t216058 = true := by
  decide +kernel
def t216057 : CertTree := (.conflictDup 4 7 7 10)
theorem t216057_ok : checkTreeNode 11 72 14 [3,1,10,0,6,2,13,9,7,5] [] [] t216057 = true := by
  decide +kernel
def t216056 : CertTree := (.conflictDup 3 6 7 10)
theorem t216056_ok : checkTreeNode 11 72 14 [3,1,10,13,6,2,0,9,7,5] [] [] t216056 = true := by
  decide +kernel
def t216055 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t216055_ok : checkTreeNode 11 72 14 [3,1,10,0,6,2,0,9,7,5] [13] [] t216055 = true := by
  decide +kernel
def t216054 : CertTree := (.branch false t224165 [(2,t224166)])
theorem t216054_ok : checkTreeNode 11 72 14 [3,1,0,10,6,2,9,13,7,5] [] [] t216054 = true := by
  dsimp only [t216054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224165_ok,t224166_ok]
  decide +kernel
def t216053 : CertTree := (.conflictDup 0 3 4 7)
theorem t216053_ok : checkTreeNode 11 72 14 [3,1,13,10,6,2,9,0,7,5] [] [] t216053 = true := by
  decide +kernel
def t216052 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216052_ok : checkTreeNode 11 72 14 [3,1,0,10,6,2,9,0,7,5] [13] [] t216052 = true := by
  decide +kernel
def t216051 : CertTree := (.advance 5 7 t224164)
theorem t216051_ok : checkTreeNode 11 72 14 [3,1,9,0,6,2,12,7,11,5] [] [] t216051 = true := by
  dsimp only [t216051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224164_ok]
  decide +kernel
def t216050 : CertTree := (.conflictDup 3 7 7 10)
theorem t216050_ok : checkTreeNode 11 72 14 [3,1,0,6,9,2,8,13,7,5] [] [] t216050 = true := by
  decide +kernel
def t216049 : CertTree := (.conflictDup 2 4 4 7)
theorem t216049_ok : checkTreeNode 11 72 14 [3,1,13,6,9,2,8,0,7,5] [] [] t216049 = true := by
  decide +kernel
def t216048 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216048_ok : checkTreeNode 11 72 14 [3,1,0,6,9,2,8,0,7,5] [13] [] t216048 = true := by
  decide +kernel
def t216047 : CertTree := (.conflictDup 3 7 7 10)
theorem t216047_ok : checkTreeNode 11 72 14 [3,1,0,6,8,2,9,13,7,5] [] [] t216047 = true := by
  decide +kernel
def t216046 : CertTree := (.conflictDup 2 4 4 7)
theorem t216046_ok : checkTreeNode 11 72 14 [3,1,13,6,8,2,9,0,7,5] [] [] t216046 = true := by
  decide +kernel
def t216045 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216045_ok : checkTreeNode 11 72 14 [3,1,0,6,8,2,9,0,7,5] [13] [] t216045 = true := by
  decide +kernel
def t199540 : CertTree := (.branch false t216061 [(2,t216062),(7,t216063)])
theorem t199540_ok : checkTreeNode 11 72 13 [3,1,0,10,9,2,6,0,7,5] [] [] t199540 = true := by
  dsimp only [t199540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216061_ok,t216062_ok,t216063_ok]
  decide +kernel
def t199539 : CertTree := (.branch false t216058 [(4,t216059),(7,t216060)])
theorem t199539_ok : checkTreeNode 11 72 13 [3,1,10,9,0,2,6,0,7,5] [] [] t199539 = true := by
  dsimp only [t199539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216058_ok,t216059_ok,t216060_ok]
  decide +kernel
def t199538 : CertTree := (.branch false t216055 [(3,t216056),(6,t216057)])
theorem t199538_ok : checkTreeNode 11 72 13 [3,1,10,0,6,2,0,9,7,5] [] [] t199538 = true := by
  dsimp only [t199538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216055_ok,t216056_ok,t216057_ok]
  decide +kernel
def t199537 : CertTree := (.branch false t216052 [(2,t216053),(7,t216054)])
theorem t199537_ok : checkTreeNode 11 72 13 [3,1,0,10,6,2,9,0,7,5] [] [] t199537 = true := by
  dsimp only [t199537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216052_ok,t216053_ok,t216054_ok]
  decide +kernel
def t199536 : CertTree := (.advance 0 3 t216051)
theorem t199536_ok : checkTreeNode 11 72 13 [3,1,9,0,6,2,12,7,11,5] [] [] t199536 = true := by
  dsimp only [t199536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216051_ok]
  decide +kernel
def t199535 : CertTree := (.conflictDup 3 5 7 9)
theorem t199535_ok : checkTreeNode 11 72 13 [3,1,9,12,6,2,0,7,11,5] [] [] t199535 = true := by
  decide +kernel
def t199534 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t199534_ok : checkTreeNode 11 72 13 [3,1,9,0,6,2,0,7,11,5] [12] [] t199534 = true := by
  decide +kernel
def t199533 : CertTree := (.branch false t216048 [(2,t216049),(7,t216050)])
theorem t199533_ok : checkTreeNode 11 72 13 [3,1,0,6,9,2,8,0,7,5] [] [] t199533 = true := by
  dsimp only [t199533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216048_ok,t216049_ok,t216050_ok]
  decide +kernel
def t199532 : CertTree := (.branch false t216045 [(2,t216046),(7,t216047)])
theorem t199532_ok : checkTreeNode 11 72 13 [3,1,0,6,8,2,9,0,7,5] [] [] t199532 = true := by
  dsimp only [t199532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216045_ok,t216046_ok,t216047_ok]
  decide +kernel
def t199531 : CertTree := (.conflictDup 0 4 7 9)
theorem t199531_ok : checkTreeNode 11 72 13 [3,1,10,6,0,2,7,12,8,5] [] [] t199531 = true := by
  decide +kernel
def t199530 : CertTree := (.conflictDup 0 3 4 6)
theorem t199530_ok : checkTreeNode 11 72 13 [3,1,10,6,12,2,7,0,8,5] [] [] t199530 = true := by
  decide +kernel
def t199529 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199529_ok : checkTreeNode 11 72 13 [3,1,10,6,0,2,7,0,8,5] [12] [] t199529 = true := by
  decide +kernel
def t172310 : CertTree := (.advance 8 10 t199540)
theorem t172310_ok : checkTreeNode 11 72 12 [3,1,0,10,9,2,6,0,7,5] [] [] t172310 = true := by
  dsimp only [t172310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199540_ok]
  decide +kernel
def t172309 : CertTree := (.conflictDup 3 6 7 10)
theorem t172309_ok : checkTreeNode 11 72 12 [3,1,0,9,11,2,6,10,7,5] [] [] t172309 = true := by
  decide +kernel
def t172308 : CertTree := (.conflictDup 1 3 8 10)
theorem t172308_ok : checkTreeNode 11 72 12 [3,1,11,9,0,2,6,10,7,5] [] [] t172308 = true := by
  decide +kernel
def t172307 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172307_ok : checkTreeNode 11 72 12 [3,1,0,9,0,2,6,10,7,5] [11] [] t172307 = true := by
  decide +kernel
def t172306 : CertTree := (.advance 8 10 t199539)
theorem t172306_ok : checkTreeNode 11 72 12 [3,1,10,9,0,2,6,0,7,5] [] [] t172306 = true := by
  dsimp only [t172306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199539_ok]
  decide +kernel
def t172305 : CertTree := (.conflictDup 4 7 7 9)
theorem t172305_ok : checkTreeNode 11 72 12 [3,1,0,7,11,2,6,10,9,5] [] [] t172305 = true := by
  decide +kernel
def t172304 : CertTree := (.conflictDup 1 4 7 9)
theorem t172304_ok : checkTreeNode 11 72 12 [3,1,11,7,0,2,6,10,9,5] [] [] t172304 = true := by
  decide +kernel
def t172303 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172303_ok : checkTreeNode 11 72 12 [3,1,0,7,0,2,6,10,9,5] [11] [] t172303 = true := by
  decide +kernel
def t172302 : CertTree := (.conflictDup 3 7 7 10)
theorem t172302_ok : checkTreeNode 11 72 12 [3,1,0,7,10,2,6,11,9,5] [] [] t172302 = true := by
  decide +kernel
def t172301 : CertTree := (.conflictDup 2 4 4 7)
theorem t172301_ok : checkTreeNode 11 72 12 [3,1,11,7,10,2,6,0,9,5] [] [] t172301 = true := by
  decide +kernel
def t172300 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172300_ok : checkTreeNode 11 72 12 [3,1,0,7,10,2,6,0,9,5] [11] [] t172300 = true := by
  decide +kernel
def t172299 : CertTree := (.advance 8 10 t199538)
theorem t172299_ok : checkTreeNode 11 72 12 [3,1,10,0,6,2,0,9,7,5] [] [] t172299 = true := by
  dsimp only [t172299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199538_ok]
  decide +kernel
def t172298 : CertTree := (.advance 8 10 t199537)
theorem t172298_ok : checkTreeNode 11 72 12 [3,1,0,10,6,2,9,0,7,5] [] [] t172298 = true := by
  dsimp only [t172298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199537_ok]
  decide +kernel
def t172297 : CertTree := (.branch false t199534 [(3,t199535),(6,t199536)])
theorem t172297_ok : checkTreeNode 11 72 12 [3,1,9,0,6,2,0,7,11,5] [] [] t172297 = true := by
  dsimp only [t172297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199534_ok,t199535_ok,t199536_ok]
  decide +kernel
def t172296 : CertTree := (.conflictDup 0 3 5 7)
theorem t172296_ok : checkTreeNode 11 72 12 [3,1,9,0,6,2,11,7,0,5] [] [] t172296 = true := by
  decide +kernel
def t172295 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t172295_ok : checkTreeNode 11 72 12 [3,1,9,11,6,2,0,7,0,5] [] [] t172295 = true := by
  decide +kernel
def t172294 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t172294_ok : checkTreeNode 11 72 12 [3,1,9,0,6,2,0,7,0,5] [11] [] t172294 = true := by
  decide +kernel
def t172293 : CertTree := (.conflictDup 4 7 7 9)
theorem t172293_ok : checkTreeNode 11 72 12 [3,1,0,7,6,2,11,10,9,5] [] [] t172293 = true := by
  decide +kernel
def t172292 : CertTree := (.conflictDup 2 5 7 10)
theorem t172292_ok : checkTreeNode 11 72 12 [3,1,11,7,6,2,0,10,9,5] [] [] t172292 = true := by
  decide +kernel
def t172291 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172291_ok : checkTreeNode 11 72 12 [3,1,0,7,6,2,0,10,9,5] [11] [] t172291 = true := by
  decide +kernel
def t172290 : CertTree := (.conflictDup 4 7 7 10)
theorem t172290_ok : checkTreeNode 11 72 12 [3,1,0,6,11,2,8,9,7,5] [] [] t172290 = true := by
  decide +kernel
def t172289 : CertTree := (.conflictDup 1 3 8 10)
theorem t172289_ok : checkTreeNode 11 72 12 [3,1,11,6,0,2,8,9,7,5] [] [] t172289 = true := by
  decide +kernel
def t172288 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172288_ok : checkTreeNode 11 72 12 [3,1,0,6,0,2,8,9,7,5] [11] [] t172288 = true := by
  decide +kernel
def t172287 : CertTree := (.advance 8 10 t199533)
theorem t172287_ok : checkTreeNode 11 72 12 [3,1,0,6,9,2,8,0,7,5] [] [] t172287 = true := by
  dsimp only [t172287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199533_ok]
  decide +kernel
def t172286 : CertTree := (.advance 8 10 t199532)
theorem t172286_ok : checkTreeNode 11 72 12 [3,1,0,6,8,2,9,0,7,5] [] [] t172286 = true := by
  dsimp only [t172286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199532_ok]
  decide +kernel
def t172285 : CertTree := (.conflictDup 4 7 7 10)
theorem t172285_ok : checkTreeNode 11 72 12 [3,1,0,6,11,2,8,7,9,5] [] [] t172285 = true := by
  decide +kernel
def t172284 : CertTree := (.conflictDup 0 4 7 10)
theorem t172284_ok : checkTreeNode 11 72 12 [3,1,11,6,0,2,8,7,9,5] [] [] t172284 = true := by
  decide +kernel
def t172283 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172283_ok : checkTreeNode 11 72 12 [3,1,0,6,0,2,8,7,9,5] [11] [] t172283 = true := by
  decide +kernel
def t172282 : CertTree := (.conflictDup 4 6 8 10)
theorem t172282_ok : checkTreeNode 11 72 12 [3,1,0,6,11,2,7,10,8,5] [] [] t172282 = true := by
  decide +kernel
def t172281 : CertTree := (.conflictDup 1 4 7 9)
theorem t172281_ok : checkTreeNode 11 72 12 [3,1,11,6,0,2,7,10,8,5] [] [] t172281 = true := by
  decide +kernel
def t172280 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172280_ok : checkTreeNode 11 72 12 [3,1,0,6,0,2,7,10,8,5] [11] [] t172280 = true := by
  decide +kernel
def t172279 : CertTree := (.conflictDup 4 7 7 9)
theorem t172279_ok : checkTreeNode 11 72 12 [3,1,0,6,10,2,7,11,8,5] [] [] t172279 = true := by
  decide +kernel
def t172278 : CertTree := (.conflictDup 1 3 4 6)
theorem t172278_ok : checkTreeNode 11 72 12 [3,1,11,6,10,2,7,0,8,5] [] [] t172278 = true := by
  decide +kernel
def t172277 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172277_ok : checkTreeNode 11 72 12 [3,1,0,6,10,2,7,0,8,5] [11] [] t172277 = true := by
  decide +kernel
def t172276 : CertTree := (.branch false t199529 [(4,t199530),(7,t199531)])
theorem t172276_ok : checkTreeNode 11 72 12 [3,1,10,6,0,2,7,0,8,5] [] [] t172276 = true := by
  dsimp only [t172276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199529_ok,t199530_ok,t199531_ok]
  decide +kernel
def t137159 : CertTree := (.conflictDup 4 7 7 9)
theorem t137159_ok : checkTreeNode 11 72 11 [3,1,0,0,9,2,6,10,7,5] [] [] t137159 = true := by
  decide +kernel
def t137158 : CertTree := (.advance 4 6 t172310)
theorem t137158_ok : checkTreeNode 11 72 11 [3,1,0,10,9,2,6,0,7,5] [] [] t137158 = true := by
  dsimp only [t137158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172310_ok]
  decide +kernel
def t137157 : CertTree := (.conflictDup 1 3 4 6)
theorem t137157_ok : checkTreeNode 11 72 11 [3,1,10,0,9,2,6,0,7,5] [] [] t137157 = true := by
  decide +kernel
def t137156 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137156_ok : checkTreeNode 11 72 11 [3,1,0,0,9,2,6,0,7,5] [10] [] t137156 = true := by
  decide +kernel
def t137155 : CertTree := (.branch false t172307 [(2,t172308),(4,t172309)])
theorem t137155_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,6,10,7,5] [] [] t137155 = true := by
  dsimp only [t137155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172307_ok,t172308_ok,t172309_ok]
  decide +kernel
def t137154 : CertTree := (.conflictDup 4 6 8 10)
theorem t137154_ok : checkTreeNode 11 72 11 [3,1,0,9,10,2,6,0,7,5] [] [] t137154 = true := by
  decide +kernel
def t137153 : CertTree := (.advance 1 3 t172306)
theorem t137153_ok : checkTreeNode 11 72 11 [3,1,10,9,0,2,6,0,7,5] [] [] t137153 = true := by
  dsimp only [t137153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172306_ok]
  decide +kernel
def t137152 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137152_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,6,0,7,5] [10] [] t137152 = true := by
  decide +kernel
def t137151 : CertTree := (.conflictDup 5 8 8 10)
theorem t137151_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,6,7,10,5] [] [] t137151 = true := by
  decide +kernel
def t137150 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t137150_ok : checkTreeNode 11 72 11 [3,1,0,9,10,2,6,7,0,5] [] [] t137150 = true := by
  decide +kernel
def t137149 : CertTree := (.dual 4 [(1,p 0x5494a0314a),(1,p 0x94a4314a)] [])
theorem t137149_ok : checkTreeNode 11 72 11 [3,1,10,9,0,2,6,7,0,5] [] [] t137149 = true := by
  decide +kernel
def t137148 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137148_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,6,7,0,5] [10] [] t137148 = true := by
  decide +kernel
def t137147 : CertTree := (.conflictDup 4 7 8 10)
theorem t137147_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,6,0,10,5] [] [] t137147 = true := by
  decide +kernel
def t137146 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t137146_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,6,10,0,5] [] [] t137146 = true := by
  decide +kernel
def t137145 : CertTree := (.dual 15 [(1,p 0x555290714830941442083c718838c2)] [])
theorem t137145_ok : checkTreeNode 11 72 11 [3,1,0,10,7,2,6,0,0,5] [] [] t137145 = true := by
  decide +kernel
def t137144 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(2291,p 0x1544841c2108),(625,p 0xa4a42108)] [])
theorem t137144_ok : checkTreeNode 11 72 11 [3,1,10,0,7,2,6,0,0,5] [] [] t137144 = true := by
  decide +kernel
def t137143 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t137143_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,6,0,0,5] [10] [] t137143 = true := by
  decide +kernel
def t137142 : CertTree := (.branch false t172303 [(2,t172304),(4,t172305)])
theorem t137142_ok : checkTreeNode 11 72 11 [3,1,0,7,0,2,6,10,9,5] [] [] t137142 = true := by
  dsimp only [t137142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172303_ok,t172304_ok,t172305_ok]
  decide +kernel
def t137141 : CertTree := (.branch false t172300 [(2,t172301),(7,t172302)])
theorem t137141_ok : checkTreeNode 11 72 11 [3,1,0,7,10,2,6,0,9,5] [] [] t137141 = true := by
  dsimp only [t137141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172300_ok,t172301_ok,t172302_ok]
  decide +kernel
def t137140 : CertTree := (.conflictDup 0 3 8 10)
theorem t137140_ok : checkTreeNode 11 72 11 [3,1,10,7,0,2,6,0,9,5] [] [] t137140 = true := by
  decide +kernel
def t137139 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137139_ok : checkTreeNode 11 72 11 [3,1,0,7,0,2,6,0,9,5] [10] [] t137139 = true := by
  decide +kernel
def t137138 : CertTree := (.conflictDup 6 8 8 10)
theorem t137138_ok : checkTreeNode 11 72 11 [3,1,0,7,0,2,6,9,10,5] [] [] t137138 = true := by
  decide +kernel
def t137137 : CertTree := (.conflictDup 3 5 5 8)
theorem t137137_ok : checkTreeNode 11 72 11 [3,1,0,7,10,2,6,9,0,5] [] [] t137137 = true := by
  decide +kernel
def t137136 : CertTree := (.conflictDup 2 4 5 8)
theorem t137136_ok : checkTreeNode 11 72 11 [3,1,10,7,0,2,6,9,0,5] [] [] t137136 = true := by
  decide +kernel
def t137135 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137135_ok : checkTreeNode 11 72 11 [3,1,0,7,0,2,6,9,0,5] [10] [] t137135 = true := by
  decide +kernel
def t137134 : CertTree := (.conflictDup 5 7 8 10)
theorem t137134_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,10,9,7,5] [] [] t137134 = true := by
  decide +kernel
def t137133 : CertTree := (.conflictDup 3 5 7 9)
theorem t137133_ok : checkTreeNode 11 72 11 [3,1,0,10,6,2,0,9,7,5] [] [] t137133 = true := by
  decide +kernel
def t137132 : CertTree := (.advance 1 3 t172299)
theorem t137132_ok : checkTreeNode 11 72 11 [3,1,10,0,6,2,0,9,7,5] [] [] t137132 = true := by
  dsimp only [t137132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172299_ok]
  decide +kernel
def t137131 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137131_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,0,9,7,5] [10] [] t137131 = true := by
  decide +kernel
def t137130 : CertTree := (.conflictDup 4 7 7 9)
theorem t137130_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,9,10,7,5] [] [] t137130 = true := by
  decide +kernel
def t137129 : CertTree := (.advance 5 7 t172298)
theorem t137129_ok : checkTreeNode 11 72 11 [3,1,0,10,6,2,9,0,7,5] [] [] t137129 = true := by
  dsimp only [t137129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172298_ok]
  decide +kernel
def t137128 : CertTree := (.conflictDup 1 3 5 7)
theorem t137128_ok : checkTreeNode 11 72 11 [3,1,10,0,6,2,9,0,7,5] [] [] t137128 = true := by
  decide +kernel
def t137127 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137127_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,9,0,7,5] [10] [] t137127 = true := by
  decide +kernel
def t137126 : CertTree := (.conflictDup 3 6 7 9)
theorem t137126_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,0,10,7,5] [] [] t137126 = true := by
  decide +kernel
def t137125 : CertTree := (.conflictDup 5 7 8 10)
theorem t137125_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,10,0,7,5] [] [] t137125 = true := by
  decide +kernel
def t137124 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t137124_ok : checkTreeNode 11 72 11 [3,1,10,9,6,2,0,0,7,5] [] [] t137124 = true := by
  decide +kernel
def t137123 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137123_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,0,0,7,5] [10] [] t137123 = true := by
  decide +kernel
def t137122 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t137122_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,10,7,9,5] [] [] t137122 = true := by
  decide +kernel
def t137121 : CertTree := (.conflictDup 3 5 7 9)
theorem t137121_ok : checkTreeNode 11 72 11 [3,1,0,10,6,2,0,7,9,5] [] [] t137121 = true := by
  decide +kernel
def t137120 : CertTree := (.conflictDup 0 3 8 10)
theorem t137120_ok : checkTreeNode 11 72 11 [3,1,10,0,6,2,0,7,9,5] [] [] t137120 = true := by
  decide +kernel
def t137119 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137119_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,0,7,9,5] [10] [] t137119 = true := by
  decide +kernel
def t137118 : CertTree := (.conflictDup 3 5 8 10)
theorem t137118_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,0,7,10,5] [] [] t137118 = true := by
  decide +kernel
def t137117 : CertTree := (.conflictDup 3 6 6 8)
theorem t137117_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,10,7,0,5] [] [] t137117 = true := by
  decide +kernel
def t137116 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t137116_ok : checkTreeNode 11 72 11 [3,1,10,9,6,2,0,7,0,5] [] [] t137116 = true := by
  decide +kernel
def t137115 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137115_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,0,7,0,5] [10] [] t137115 = true := by
  decide +kernel
def t137114 : CertTree := (.branch false t172294 [(3,t172295),(6,t172296),(8,t172297)])
theorem t137114_ok : checkTreeNode 11 72 11 [3,1,9,0,6,2,0,7,0,5] [] [] t137114 = true := by
  dsimp only [t137114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172294_ok,t172295_ok,t172296_ok,t172297_ok]
  decide +kernel
def t137113 : CertTree := (.branch false t172291 [(2,t172292),(6,t172293)])
theorem t137113_ok : checkTreeNode 11 72 11 [3,1,0,7,6,2,0,10,9,5] [] [] t137113 = true := by
  dsimp only [t137113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172291_ok,t172292_ok,t172293_ok]
  decide +kernel
def t137112 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t137112_ok : checkTreeNode 11 72 11 [3,1,0,7,6,2,10,0,9,5] [] [] t137112 = true := by
  decide +kernel
def t137111 : CertTree := (.conflictDup 0 3 8 10)
theorem t137111_ok : checkTreeNode 11 72 11 [3,1,10,7,6,2,0,0,9,5] [] [] t137111 = true := by
  decide +kernel
def t137110 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137110_ok : checkTreeNode 11 72 11 [3,1,0,7,6,2,0,0,9,5] [10] [] t137110 = true := by
  decide +kernel
def t137109 : CertTree := (.conflictDup 4 6 8 10)
theorem t137109_ok : checkTreeNode 11 72 11 [3,1,0,6,10,2,9,8,7,5] [] [] t137109 = true := by
  decide +kernel
def t137108 : CertTree := (.conflictDup 0 4 7 10)
theorem t137108_ok : checkTreeNode 11 72 11 [3,1,10,6,0,2,9,8,7,5] [] [] t137108 = true := by
  decide +kernel
def t137107 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t137107_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,9,8,7,5] [10] [] t137107 = true := by
  decide +kernel
def t137106 : CertTree := (.branch false t172288 [(2,t172289),(4,t172290)])
theorem t137106_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,8,9,7,5] [] [] t137106 = true := by
  dsimp only [t137106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172288_ok,t172289_ok,t172290_ok]
  decide +kernel
def t137105 : CertTree := (.advance 4 6 t172287)
theorem t137105_ok : checkTreeNode 11 72 11 [3,1,0,6,9,2,8,0,7,5] [] [] t137105 = true := by
  dsimp only [t137105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172287_ok]
  decide +kernel
def t137104 : CertTree := (.advance 5 7 t172286)
theorem t137104_ok : checkTreeNode 11 72 11 [3,1,0,6,8,2,9,0,7,5] [] [] t137104 = true := by
  dsimp only [t137104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172286_ok]
  decide +kernel
def t137103 : CertTree := (.conflictDup 3 5 6 8)
theorem t137103_ok : checkTreeNode 11 72 11 [3,1,0,6,10,2,9,7,8,5] [] [] t137103 = true := by
  decide +kernel
def t137102 : CertTree := (.conflictDup 0 4 7 10)
theorem t137102_ok : checkTreeNode 11 72 11 [3,1,10,6,0,2,9,7,8,5] [] [] t137102 = true := by
  decide +kernel
def t137101 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t137101_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,9,7,8,5] [10] [] t137101 = true := by
  decide +kernel
def t137100 : CertTree := (.branch false t172283 [(2,t172284),(4,t172285)])
theorem t137100_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,8,7,9,5] [] [] t137100 = true := by
  dsimp only [t137100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172283_ok,t172284_ok,t172285_ok]
  decide +kernel
def t137099 : CertTree := (.branch false t172280 [(2,t172281),(4,t172282)])
theorem t137099_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,7,10,8,5] [] [] t137099 = true := by
  dsimp only [t137099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172280_ok,t172281_ok,t172282_ok]
  decide +kernel
def t137098 : CertTree := (.branch false t172277 [(2,t172278),(7,t172279)])
theorem t137098_ok : checkTreeNode 11 72 11 [3,1,0,6,10,2,7,0,8,5] [] [] t137098 = true := by
  dsimp only [t137098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172277_ok,t172278_ok,t172279_ok]
  decide +kernel
def t137097 : CertTree := (.advance 1 3 t172276)
theorem t137097_ok : checkTreeNode 11 72 11 [3,1,10,6,0,2,7,0,8,5] [] [] t137097 = true := by
  dsimp only [t137097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172276_ok]
  decide +kernel
def t137096 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137096_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,7,0,8,5] [10] [] t137096 = true := by
  decide +kernel
def t137095 : CertTree := (.conflictDup 6 8 8 10)
theorem t137095_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,7,8,10,5] [] [] t137095 = true := by
  decide +kernel
def t137094 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c24418820c2)] [])
theorem t137094_ok : checkTreeNode 11 72 11 [3,1,0,6,10,2,7,8,0,5] [] [] t137094 = true := by
  decide +kernel
def t137093 : CertTree := (.conflictDup 1 4 5 8)
theorem t137093_ok : checkTreeNode 11 72 11 [3,1,10,6,0,2,7,8,0,5] [] [] t137093 = true := by
  decide +kernel
def t137092 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137092_ok : checkTreeNode 11 72 11 [3,1,0,6,0,2,7,8,0,5] [10] [] t137092 = true := by
  decide +kernel
def t98259 : CertTree := (.dual 10002 [(952,p 0x44f24418820c2),(477,p 0x3cd24418820c2),(476,p 0x3491c318818c2)] [])
theorem t98259_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,6,9,7,5] [] [] t98259 = true := by
  decide +kernel
def t98258 : CertTree := (.branch false t137156 [(2,t137157),(3,t137158),(7,t137159)])
theorem t98258_ok : checkTreeNode 11 72 10 [3,1,0,0,9,2,6,0,7,5] [] [] t98258 = true := by
  dsimp only [t98258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137156_ok,t137157_ok,t137158_ok,t137159_ok]
  decide +kernel
def t98257 : CertTree := (.branch false t137152 [(2,t137153),(4,t137154),(7,t137155)])
theorem t98257_ok : checkTreeNode 11 72 10 [3,1,0,9,0,2,6,0,7,5] [] [] t98257 = true := by
  dsimp only [t98257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137152_ok,t137153_ok,t137154_ok,t137155_ok]
  decide +kernel
def t98256 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t98256_ok : checkTreeNode 11 72 10 [3,1,9,0,0,2,6,0,7,5] [] [] t98256 = true := by
  decide +kernel
def t98255 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98255_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,6,0,7,5] [9] [] t98255 = true := by
  decide +kernel
def t98254 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t98254_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,6,7,9,5] [] [] t98254 = true := by
  decide +kernel
def t98253 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t98253_ok : checkTreeNode 11 72 10 [3,1,0,0,9,2,6,7,0,5] [] [] t98253 = true := by
  decide +kernel
def t98252 : CertTree := (.branch false t137148 [(2,t137149),(4,t137150),(8,t137151)])
theorem t98252_ok : checkTreeNode 11 72 10 [3,1,0,9,0,2,6,7,0,5] [] [] t98252 = true := by
  dsimp only [t98252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137148_ok,t137149_ok,t137150_ok,t137151_ok]
  decide +kernel
def t98251 : CertTree := (.conflictDup 0 3 6 8)
theorem t98251_ok : checkTreeNode 11 72 10 [3,1,9,0,0,2,6,7,0,5] [] [] t98251 = true := by
  decide +kernel
def t98250 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t98250_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,6,7,0,5] [9] [] t98250 = true := by
  decide +kernel
def t98249 : CertTree := (.branch false t137143 [(2,t137144),(3,t137145),(7,t137146),(8,t137147)])
theorem t98249_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,6,0,0,5] [] [] t98249 = true := by
  dsimp only [t98249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137143_ok,t137144_ok,t137145_ok,t137146_ok,t137147_ok]
  decide +kernel
def t98248 : CertTree := (.branch false t137139 [(2,t137140),(4,t137141),(7,t137142)])
theorem t98248_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,6,0,9,5] [] [] t98248 = true := by
  dsimp only [t98248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137139_ok,t137140_ok,t137141_ok,t137142_ok]
  decide +kernel
def t98247 : CertTree := (.branch false t137135 [(2,t137136),(4,t137137),(8,t137138)])
theorem t98247_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,6,9,0,5] [] [] t98247 = true := by
  dsimp only [t98247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137135_ok,t137136_ok,t137137_ok,t137138_ok]
  decide +kernel
def t98246 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t98246_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,6,0,0,5] [] [] t98246 = true := by
  decide +kernel
def t98245 : CertTree := (.dual 5 [(1,p 0xaa6420e21061e3148),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t98245_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,6,0,0,5] [] [] t98245 = true := by
  decide +kernel
def t98244 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98244_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,6,0,0,5] [9] [] t98244 = true := by
  decide +kernel
def t98243 : CertTree := (.branch false t137131 [(2,t137132),(3,t137133),(6,t137134)])
theorem t98243_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,9,7,5] [] [] t98243 = true := by
  dsimp only [t98243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137131_ok,t137132_ok,t137133_ok,t137134_ok]
  decide +kernel
def t98242 : CertTree := (.branch false t137127 [(2,t137128),(3,t137129),(7,t137130)])
theorem t98242_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,9,0,7,5] [] [] t98242 = true := by
  dsimp only [t98242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137127_ok,t137128_ok,t137129_ok,t137130_ok]
  decide +kernel
def t98241 : CertTree := (.branch false t137123 [(2,t137124),(6,t137125),(7,t137126)])
theorem t98241_ok : checkTreeNode 11 72 10 [3,1,0,9,6,2,0,0,7,5] [] [] t98241 = true := by
  dsimp only [t98241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137123_ok,t137124_ok,t137125_ok,t137126_ok]
  decide +kernel
def t98240 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t98240_ok : checkTreeNode 11 72 10 [3,1,9,0,6,2,0,0,7,5] [] [] t98240 = true := by
  decide +kernel
def t98239 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98239_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,0,7,5] [9] [] t98239 = true := by
  decide +kernel
def t98238 : CertTree := (.branch false t137119 [(2,t137120),(3,t137121),(6,t137122)])
theorem t98238_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,7,9,5] [] [] t98238 = true := by
  dsimp only [t98238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137119_ok,t137120_ok,t137121_ok,t137122_ok]
  decide +kernel
def t98237 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t98237_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,9,7,0,5] [] [] t98237 = true := by
  decide +kernel
def t98236 : CertTree := (.branch false t137115 [(2,t137116),(6,t137117),(8,t137118)])
theorem t98236_ok : checkTreeNode 11 72 10 [3,1,0,9,6,2,0,7,0,5] [] [] t98236 = true := by
  dsimp only [t98236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137115_ok,t137116_ok,t137117_ok,t137118_ok]
  decide +kernel
def t98235 : CertTree := (.advance 1 3 t137114)
theorem t98235_ok : checkTreeNode 11 72 10 [3,1,9,0,6,2,0,7,0,5] [] [] t98235 = true := by
  dsimp only [t98235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137114_ok]
  decide +kernel
def t98234 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t98234_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,7,0,5] [9] [] t98234 = true := by
  decide +kernel
def t98233 : CertTree := (.branch false t137110 [(2,t137111),(6,t137112),(7,t137113)])
theorem t98233_ok : checkTreeNode 11 72 10 [3,1,0,7,6,2,0,0,9,5] [] [] t98233 = true := by
  dsimp only [t98233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137110_ok,t137111_ok,t137112_ok,t137113_ok]
  decide +kernel
def t98232 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t98232_ok : checkTreeNode 11 72 10 [3,1,0,7,6,2,0,9,0,5] [] [] t98232 = true := by
  decide +kernel
def t98231 : CertTree := (.dual 15 [(1,p 0x555290714830941442083c718838c2)] [])
theorem t98231_ok : checkTreeNode 11 72 10 [3,1,0,7,6,2,9,0,0,5] [] [] t98231 = true := by
  decide +kernel
def t98230 : CertTree := (.conflictDup 0 3 3 5)
theorem t98230_ok : checkTreeNode 11 72 10 [3,1,9,7,6,2,0,0,0,5] [] [] t98230 = true := by
  decide +kernel
def t98229 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98229_ok : checkTreeNode 11 72 10 [3,1,0,7,6,2,0,0,0,5] [9] [] t98229 = true := by
  decide +kernel
def t98228 : CertTree := (.branch false t137107 [(2,t137108),(4,t137109)])
theorem t98228_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,9,8,7,5] [] [] t98228 = true := by
  dsimp only [t98228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137107_ok,t137108_ok,t137109_ok]
  decide +kernel
def t98227 : CertTree := (.conflictDup 3 5 7 9)
theorem t98227_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,0,8,7,5] [] [] t98227 = true := by
  decide +kernel
def t98226 : CertTree := (.conflictDup 2 4 7 9)
theorem t98226_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,0,8,7,5] [] [] t98226 = true := by
  decide +kernel
def t98225 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98225_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,0,8,7,5] [9] [] t98225 = true := by
  decide +kernel
def t98224 : CertTree := (.advance 5 7 t137106)
theorem t98224_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,8,9,7,5] [] [] t98224 = true := by
  dsimp only [t98224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137106_ok]
  decide +kernel
def t98223 : CertTree := (.advance 5 7 t137105)
theorem t98223_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,8,0,7,5] [] [] t98223 = true := by
  dsimp only [t98223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137105_ok]
  decide +kernel
def t98222 : CertTree := (.conflictDup 1 3 5 7)
theorem t98222_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,8,0,7,5] [] [] t98222 = true := by
  decide +kernel
def t98221 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98221_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,8,0,7,5] [9] [] t98221 = true := by
  decide +kernel
def t98220 : CertTree := (.conflictDup 3 6 7 9)
theorem t98220_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,0,9,7,5] [] [] t98220 = true := by
  decide +kernel
def t98219 : CertTree := (.advance 4 6 t137104)
theorem t98219_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,9,0,7,5] [] [] t98219 = true := by
  dsimp only [t98219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137104_ok]
  decide +kernel
def t98218 : CertTree := (.conflictDup 1 3 4 6)
theorem t98218_ok : checkTreeNode 11 72 10 [3,1,9,6,8,2,0,0,7,5] [] [] t98218 = true := by
  decide +kernel
def t98217 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t98217_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,0,0,7,5] [9] [] t98217 = true := by
  decide +kernel
def t98216 : CertTree := (.branch false t137101 [(2,t137102),(4,t137103)])
theorem t98216_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,9,7,8,5] [] [] t98216 = true := by
  dsimp only [t98216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137101_ok,t137102_ok,t137103_ok]
  decide +kernel
def t98215 : CertTree := (.conflictDup 3 5 7 9)
theorem t98215_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,0,7,8,5] [] [] t98215 = true := by
  decide +kernel
def t98214 : CertTree := (.conflictDup 0 3 8 10)
theorem t98214_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,0,7,8,5] [] [] t98214 = true := by
  decide +kernel
def t98213 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98213_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,0,7,8,5] [9] [] t98213 = true := by
  decide +kernel
def t98212 : CertTree := (.advance 5 7 t137100)
theorem t98212_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,8,7,9,5] [] [] t98212 = true := by
  dsimp only [t98212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137100_ok]
  decide +kernel
def t98211 : CertTree := (.conflictDup 3 5 6 8)
theorem t98211_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,8,7,0,5] [] [] t98211 = true := by
  decide +kernel
def t98210 : CertTree := (.conflictDup 2 4 6 8)
theorem t98210_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,8,7,0,5] [] [] t98210 = true := by
  decide +kernel
def t98209 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98209_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,8,7,0,5] [9] [] t98209 = true := by
  decide +kernel
def t98208 : CertTree := (.conflictDup 3 5 8 10)
theorem t98208_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,0,7,9,5] [] [] t98208 = true := by
  decide +kernel
def t98207 : CertTree := (.conflictDup 3 6 6 8)
theorem t98207_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,9,7,0,5] [] [] t98207 = true := by
  decide +kernel
def t98206 : CertTree := (.conflictDup 1 3 4 6)
theorem t98206_ok : checkTreeNode 11 72 10 [3,1,9,6,8,2,0,7,0,5] [] [] t98206 = true := by
  decide +kernel
def t98205 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98205_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,0,7,0,5] [9] [] t98205 = true := by
  decide +kernel
def t98204 : CertTree := (.branch false t137096 [(2,t137097),(4,t137098),(7,t137099)])
theorem t98204_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,7,0,8,5] [] [] t98204 = true := by
  dsimp only [t98204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137096_ok,t137097_ok,t137098_ok,t137099_ok]
  decide +kernel
def t98203 : CertTree := (.branch false t137092 [(2,t137093),(4,t137094),(8,t137095)])
theorem t98203_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,7,8,0,5] [] [] t98203 = true := by
  dsimp only [t98203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137092_ok,t137093_ok,t137094_ok,t137095_ok]
  decide +kernel
def t60315 : CertTree := (.branch false t98255 [(2,t98256),(3,t98257),(4,t98258),(7,t98259)])
theorem t60315_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,6,0,7,5] [] [] t60315 = true := by
  dsimp only [t60315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98255_ok,t98256_ok,t98257_ok,t98258_ok,t98259_ok]
  decide +kernel
def t60314 : CertTree := (.branch false t98250 [(2,t98251),(3,t98252),(4,t98253),(8,t98254)])
theorem t60314_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,6,7,0,5] [] [] t60314 = true := by
  dsimp only [t60314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98250_ok,t98251_ok,t98252_ok,t98253_ok,t98254_ok]
  decide +kernel
def t60313 : CertTree := (.advance 4 6 t98249)
theorem t60313_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,6,0,0,5] [] [] t60313 = true := by
  dsimp only [t60313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98249_ok]
  decide +kernel
def t60312 : CertTree := (.branch false t98244 [(2,t98245),(4,t98246),(7,t98247),(8,t98248)])
theorem t60312_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,6,0,0,5] [] [] t60312 = true := by
  dsimp only [t60312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98244_ok,t98245_ok,t98246_ok,t98247_ok,t98248_ok]
  decide +kernel
def t60311 : CertTree := (.branch false t98239 [(2,t98240),(3,t98241),(6,t98242),(7,t98243)])
theorem t60311_ok : checkTreeNode 11 72 9 [3,1,0,0,6,2,0,0,7,5] [] [] t60311 = true := by
  dsimp only [t60311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98239_ok,t98240_ok,t98241_ok,t98242_ok,t98243_ok]
  decide +kernel
def t60310 : CertTree := (.branch false t98234 [(2,t98235),(3,t98236),(6,t98237),(8,t98238)])
theorem t60310_ok : checkTreeNode 11 72 9 [3,1,0,0,6,2,0,7,0,5] [] [] t60310 = true := by
  dsimp only [t60310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98234_ok,t98235_ok,t98236_ok,t98237_ok,t98238_ok]
  decide +kernel
def t60309 : CertTree := (.branch false t98229 [(2,t98230),(6,t98231),(7,t98232),(8,t98233)])
theorem t60309_ok : checkTreeNode 11 72 9 [3,1,0,7,6,2,0,0,0,5] [] [] t60309 = true := by
  dsimp only [t60309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98229_ok,t98230_ok,t98231_ok,t98232_ok,t98233_ok]
  decide +kernel
def t60308 : CertTree := (.branch false t98225 [(2,t98226),(4,t98227),(6,t98228)])
theorem t60308_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,8,7,5] [] [] t60308 = true := by
  dsimp only [t60308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98225_ok,t98226_ok,t98227_ok,t98228_ok]
  decide +kernel
def t60307 : CertTree := (.branch false t98221 [(2,t98222),(4,t98223),(7,t98224)])
theorem t60307_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,8,0,7,5] [] [] t60307 = true := by
  dsimp only [t60307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98221_ok,t98222_ok,t98223_ok,t98224_ok]
  decide +kernel
def t60306 : CertTree := (.branch false t98217 [(2,t98218),(6,t98219),(7,t98220)])
theorem t60306_ok : checkTreeNode 11 72 9 [3,1,0,6,8,2,0,0,7,5] [] [] t60306 = true := by
  dsimp only [t60306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98217_ok,t98218_ok,t98219_ok,t98220_ok]
  decide +kernel
def t60305 : CertTree := (.conflictDup 0 3 8 10)
theorem t60305_ok : checkTreeNode 11 72 9 [3,1,8,6,0,2,0,0,7,5] [] [] t60305 = true := by
  decide +kernel
def t60304 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60304_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,0,7,5] [8] [] t60304 = true := by
  decide +kernel
def t60303 : CertTree := (.branch false t98213 [(2,t98214),(4,t98215),(6,t98216)])
theorem t60303_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,7,8,5] [] [] t60303 = true := by
  dsimp only [t60303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98213_ok,t98214_ok,t98215_ok,t98216_ok]
  decide +kernel
def t60302 : CertTree := (.branch false t98209 [(2,t98210),(4,t98211),(8,t98212)])
theorem t60302_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,8,7,0,5] [] [] t60302 = true := by
  dsimp only [t60302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98209_ok,t98210_ok,t98211_ok,t98212_ok]
  decide +kernel
def t60301 : CertTree := (.branch false t98205 [(2,t98206),(6,t98207),(8,t98208)])
theorem t60301_ok : checkTreeNode 11 72 9 [3,1,0,6,8,2,0,7,0,5] [] [] t60301 = true := by
  dsimp only [t60301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98205_ok,t98206_ok,t98207_ok,t98208_ok]
  decide +kernel
def t60300 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60300_ok : checkTreeNode 11 72 9 [3,1,8,6,0,2,0,7,0,5] [] [] t60300 = true := by
  decide +kernel
def t60299 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60299_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,7,0,5] [8] [] t60299 = true := by
  decide +kernel
def t60298 : CertTree := (.advance 5 7 t98204)
theorem t60298_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,7,0,8,5] [] [] t60298 = true := by
  dsimp only [t60298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98204_ok]
  decide +kernel
def t60297 : CertTree := (.advance 5 7 t98203)
theorem t60297_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,7,8,0,5] [] [] t60297 = true := by
  dsimp only [t60297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98203_ok]
  decide +kernel
def t60296 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60296_ok : checkTreeNode 11 72 9 [3,1,0,6,8,2,7,0,0,5] [] [] t60296 = true := by
  decide +kernel
def t60295 : CertTree := (.conflictDup 1 3 5 7)
theorem t60295_ok : checkTreeNode 11 72 9 [3,1,8,6,0,2,7,0,0,5] [] [] t60295 = true := by
  decide +kernel
def t60294 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60294_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,7,0,0,5] [8] [] t60294 = true := by
  decide +kernel
def t60293 : CertTree := (.conflictDup 3 5 8 10)
theorem t60293_ok : checkTreeNode 11 72 9 [3,1,0,6,7,2,0,0,8,5] [] [] t60293 = true := by
  decide +kernel
def t60292 : CertTree := (.dual 9999 [(417,p 0x54a4a0a94730939441c834618830c2),(416,p 0x54a4a0a92730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t60292_ok : checkTreeNode 11 72 9 [3,1,0,6,7,2,0,8,0,5] [] [] t60292 = true := by
  decide +kernel
def t60291 : CertTree := (.dual 9996 [(694,p 0x5552907148309414420834618830c2),(139,p 0x2aa908388418420a34618830c2),(834,p 0x264210)] [])
theorem t60291_ok : checkTreeNode 11 72 9 [3,1,0,6,7,2,8,0,0,5] [] [] t60291 = true := by
  decide +kernel
def t60290 : CertTree := (.conflictDup 1 3 4 6)
theorem t60290_ok : checkTreeNode 11 72 9 [3,1,8,6,7,2,0,0,0,5] [] [] t60290 = true := by
  decide +kernel
def t60289 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t60289_ok : checkTreeNode 11 72 9 [3,1,0,6,7,2,0,0,0,5] [8] [] t60289 = true := by
  decide +kernel
def t30736 : CertTree := (.advance 5 7 t60315)
theorem t30736_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,6,0,7,5] [] [] t30736 = true := by
  dsimp only [t30736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60315_ok]
  decide +kernel
def t30735 : CertTree := (.advance 5 7 t60314)
theorem t30735_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,6,7,0,5] [] [] t30735 = true := by
  dsimp only [t30735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60314_ok]
  decide +kernel
def t30734 : CertTree := (.advance 5 7 t60313)
theorem t30734_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,6,0,0,5] [] [] t30734 = true := by
  dsimp only [t30734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60313_ok]
  decide +kernel
def t30733 : CertTree := (.advance 5 7 t60312)
theorem t30733_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,6,0,0,5] [] [] t30733 = true := by
  dsimp only [t30733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60312_ok]
  decide +kernel
def t30732 : CertTree := (.conflictDup 1 3 5 7)
theorem t30732_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,6,0,0,5] [] [] t30732 = true := by
  decide +kernel
def t30731 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t30731_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,6,0,0,5] [7] [] t30731 = true := by
  decide +kernel
def t30730 : CertTree := (.advance 4 6 t60311)
theorem t30730_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,0,7,5] [] [] t30730 = true := by
  dsimp only [t30730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60311_ok]
  decide +kernel
def t30729 : CertTree := (.advance 4 6 t60310)
theorem t30729_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,7,0,5] [] [] t30729 = true := by
  dsimp only [t30729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60310_ok]
  decide +kernel
def t30728 : CertTree := (.dual 10004 [(385,p 0xaaa520e29061482913c718830c2),(1153,p 0x553210710830d1c318818c2),(385,p 0xa9084091c318818c2),(1923,p 0x4a52)] [])
theorem t30728_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,7,0,0,5] [] [] t30728 = true := by
  decide +kernel
def t30727 : CertTree := (.advance 4 6 t60309)
theorem t30727_ok : checkTreeNode 11 72 8 [3,1,0,7,6,2,0,0,0,5] [] [] t30727 = true := by
  dsimp only [t30727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60309_ok]
  decide +kernel
def t30726 : CertTree := (.conflictDup 1 3 4 6)
theorem t30726_ok : checkTreeNode 11 72 8 [3,1,7,0,6,2,0,0,0,5] [] [] t30726 = true := by
  decide +kernel
def t30725 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t30725_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,0,0,5] [7] [] t30725 = true := by
  decide +kernel
def t30724 : CertTree := (.branch false t60304 [(2,t60305),(4,t60306),(6,t60307),(7,t60308)])
theorem t30724_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,0,7,5] [] [] t30724 = true := by
  dsimp only [t30724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60304_ok,t60305_ok,t60306_ok,t60307_ok,t60308_ok]
  decide +kernel
def t30723 : CertTree := (.branch false t60299 [(2,t60300),(4,t60301),(6,t60302),(8,t60303)])
theorem t30723_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,7,0,5] [] [] t30723 = true := by
  dsimp only [t30723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60299_ok,t60300_ok,t60301_ok,t60302_ok,t60303_ok]
  decide +kernel
def t30722 : CertTree := (.branch false t60294 [(2,t60295),(4,t60296),(7,t60297),(8,t60298)])
theorem t30722_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,7,0,0,5] [] [] t30722 = true := by
  dsimp only [t30722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60294_ok,t60295_ok,t60296_ok,t60297_ok,t60298_ok]
  decide +kernel
def t30721 : CertTree := (.branch false t60289 [(2,t60290),(6,t60291),(7,t60292),(8,t60293)])
theorem t30721_ok : checkTreeNode 11 72 8 [3,1,0,6,7,2,0,0,0,5] [] [] t30721 = true := by
  dsimp only [t30721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60289_ok,t60290_ok,t60291_ok,t60292_ok,t60293_ok]
  decide +kernel
def t30720 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t30720_ok : checkTreeNode 11 72 8 [3,1,7,6,0,2,0,0,0,5] [] [] t30720 = true := by
  decide +kernel
def t30719 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30719_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,0,0,5] [7] [] t30719 = true := by
  decide +kernel
def t12761 : CertTree := (.branch false t30731 [(2,t30732),(3,t30733),(4,t30734),(7,t30735),(8,t30736)])
theorem t12761_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,6,0,0,5] [] [] t12761 = true := by
  dsimp only [t12761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30731_ok,t30732_ok,t30733_ok,t30734_ok,t30735_ok,t30736_ok]
  decide +kernel
def t12760 : CertTree := (.branch false t30725 [(2,t30726),(3,t30727),(6,t30728),(7,t30729),(8,t30730)])
theorem t12760_ok : checkTreeNode 11 72 7 [3,1,0,0,6,2,0,0,0,5] [] [] t12760 = true := by
  dsimp only [t12760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30725_ok,t30726_ok,t30727_ok,t30728_ok,t30729_ok,t30730_ok]
  decide +kernel
def t12759 : CertTree := (.branch false t30719 [(2,t30720),(4,t30721),(6,t30722),(7,t30723),(8,t30724)])
theorem t12759_ok : checkTreeNode 11 72 7 [3,1,0,6,0,2,0,0,0,5] [] [] t12759 = true := by
  dsimp only [t12759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30719_ok,t30720_ok,t30721_ok,t30722_ok,t30723_ok,t30724_ok]
  decide +kernel
end Pure11L72
