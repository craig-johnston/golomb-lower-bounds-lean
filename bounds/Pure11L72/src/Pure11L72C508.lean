import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229240 : CertTree := (.conflictDup 2 5 7 10)
theorem t229240_ok : checkTreeNode 11 72 17 [1,11,9,5,10,3,4,16,6,2] [] [] t229240 = true := by
  decide +kernel
def t229239 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229239_ok : checkTreeNode 11 72 17 [1,11,9,5,10,3,4,0,6,2] [16] [] t229239 = true := by
  decide +kernel
def t229238 : CertTree := (.conflictDup 3 7 7 10)
theorem t229238_ok : checkTreeNode 11 72 17 [1,8,5,6,15,3,4,16,10,2] [] [] t229238 = true := by
  decide +kernel
def t229237 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t229237_ok : checkTreeNode 11 72 17 [1,8,5,6,15,3,4,0,10,2] [16] [] t229237 = true := by
  decide +kernel
def t227179 : CertTree := (.conflictDup 1 3 7 10)
theorem t227179_ok : checkTreeNode 11 72 16 [1,10,13,5,9,3,4,15,6,2] [] [] t227179 = true := by
  decide +kernel
def t227178 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227178_ok : checkTreeNode 11 72 16 [1,10,13,5,9,3,4,0,6,2] [15] [] t227178 = true := by
  decide +kernel
def t227177 : CertTree := (.branch false t229239 [(7,t229240)])
theorem t227177_ok : checkTreeNode 11 72 16 [1,11,9,5,10,3,4,0,6,2] [] [] t227177 = true := by
  dsimp only [t227177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229239_ok,t229240_ok]
  decide +kernel
def t227176 : CertTree := (.conflictDup 3 6 7 10)
theorem t227176_ok : checkTreeNode 11 72 16 [1,11,5,15,6,3,4,14,8,2] [] [] t227176 = true := by
  decide +kernel
def t227175 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227175_ok : checkTreeNode 11 72 16 [1,11,5,0,6,3,4,14,8,2] [15] [] t227175 = true := by
  decide +kernel
def t227174 : CertTree := (.conflictDup 2 5 7 10)
theorem t227174_ok : checkTreeNode 11 72 16 [1,11,5,14,6,3,4,15,8,2] [] [] t227174 = true := by
  decide +kernel
def t227173 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t227173_ok : checkTreeNode 11 72 16 [1,11,5,14,6,3,4,0,8,2] [15] [] t227173 = true := by
  decide +kernel
def t227172 : CertTree := (.conflictDup 1 4 6 8)
theorem t227172_ok : checkTreeNode 11 72 16 [1,8,5,6,0,3,4,15,10,2] [] [] t227172 = true := by
  decide +kernel
def t227171 : CertTree := (.branch false t229237 [(7,t229238)])
theorem t227171_ok : checkTreeNode 11 72 16 [1,8,5,6,15,3,4,0,10,2] [] [] t227171 = true := by
  dsimp only [t227171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229237_ok,t229238_ok]
  decide +kernel
def t227170 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t227170_ok : checkTreeNode 11 72 16 [1,8,5,6,0,3,4,0,10,2] [15] [] t227170 = true := by
  decide +kernel
def t223272 : CertTree := (.branch false t227178 [(7,t227179)])
theorem t223272_ok : checkTreeNode 11 72 15 [1,10,13,5,9,3,4,0,6,2] [] [] t223272 = true := by
  dsimp only [t223272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227178_ok,t227179_ok]
  decide +kernel
def t223271 : CertTree := (.advance 3 5 t227177)
theorem t223271_ok : checkTreeNode 11 72 15 [1,11,9,5,10,3,4,0,6,2] [] [] t223271 = true := by
  dsimp only [t223271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227177_ok]
  decide +kernel
def t223270 : CertTree := (.branch false t227175 [(3,t227176)])
theorem t223270_ok : checkTreeNode 11 72 15 [1,11,5,0,6,3,4,14,8,2] [] [] t223270 = true := by
  dsimp only [t223270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227175_ok,t227176_ok]
  decide +kernel
def t223269 : CertTree := (.branch false t227173 [(7,t227174)])
theorem t223269_ok : checkTreeNode 11 72 15 [1,11,5,14,6,3,4,0,8,2] [] [] t223269 = true := by
  dsimp only [t223269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227173_ok,t227174_ok]
  decide +kernel
def t223268 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t223268_ok : checkTreeNode 11 72 15 [1,11,5,0,6,3,4,0,8,2] [14] [] t223268 = true := by
  decide +kernel
def t223267 : CertTree := (.branch false t227170 [(4,t227171),(7,t227172)])
theorem t223267_ok : checkTreeNode 11 72 15 [1,8,5,6,0,3,4,0,10,2] [] [] t223267 = true := by
  dsimp only [t223267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227170_ok,t227171_ok,t227172_ok]
  decide +kernel
def t214048 : CertTree := (.conflictDup 4 7 7 10)
theorem t214048_ok : checkTreeNode 11 72 14 [1,5,0,8,9,3,7,4,13,2] [] [] t214048 = true := by
  decide +kernel
def t214047 : CertTree := (.conflictDup 0 3 4 7)
theorem t214047_ok : checkTreeNode 11 72 14 [1,5,13,8,9,3,7,4,0,2] [] [] t214047 = true := by
  decide +kernel
def t214046 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t214046_ok : checkTreeNode 11 72 14 [1,5,0,8,9,3,7,4,0,2] [13] [] t214046 = true := by
  decide +kernel
def t214045 : CertTree := (.conflictDup 5 8 8 10)
theorem t214045_ok : checkTreeNode 11 72 14 [1,5,0,9,7,3,8,4,13,2] [] [] t214045 = true := by
  decide +kernel
def t214044 : CertTree := (.conflictDup 2 4 4 8)
theorem t214044_ok : checkTreeNode 11 72 14 [1,5,13,9,7,3,8,4,0,2] [] [] t214044 = true := by
  decide +kernel
def t214043 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t214043_ok : checkTreeNode 11 72 14 [1,5,0,9,7,3,8,4,0,2] [13] [] t214043 = true := by
  decide +kernel
def t214042 : CertTree := (.conflictDup 3 7 7 10)
theorem t214042_ok : checkTreeNode 11 72 14 [1,10,0,5,9,3,4,13,6,2] [] [] t214042 = true := by
  decide +kernel
def t214041 : CertTree := (.advance 3 5 t223272)
theorem t214041_ok : checkTreeNode 11 72 14 [1,10,13,5,9,3,4,0,6,2] [] [] t214041 = true := by
  dsimp only [t214041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223272_ok]
  decide +kernel
def t214040 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t214040_ok : checkTreeNode 11 72 14 [1,10,0,5,9,3,4,0,6,2] [13] [] t214040 = true := by
  decide +kernel
def t214039 : CertTree := (.advance 2 4 t223271)
theorem t214039_ok : checkTreeNode 11 72 14 [1,11,9,5,10,3,4,0,6,2] [] [] t214039 = true := by
  dsimp only [t214039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223271_ok]
  decide +kernel
def t214038 : CertTree := (.conflictDup 1 3 7 10)
theorem t214038_ok : checkTreeNode 11 72 14 [1,9,12,5,11,3,4,13,6,2] [] [] t214038 = true := by
  decide +kernel
def t214037 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t214037_ok : checkTreeNode 11 72 14 [1,9,12,5,11,3,4,0,6,2] [13] [] t214037 = true := by
  decide +kernel
def t214036 : CertTree := (.conflictDup 0 4 5 8)
theorem t214036_ok : checkTreeNode 11 72 14 [1,8,6,5,0,3,4,13,10,2] [] [] t214036 = true := by
  decide +kernel
def t214035 : CertTree := (.conflictDup 0 4 4 7)
theorem t214035_ok : checkTreeNode 11 72 14 [1,8,6,5,13,3,4,0,10,2] [] [] t214035 = true := by
  decide +kernel
def t214034 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t214034_ok : checkTreeNode 11 72 14 [1,8,6,5,0,3,4,0,10,2] [13] [] t214034 = true := by
  decide +kernel
def t214033 : CertTree := (.branch false t223268 [(3,t223269),(7,t223270)])
theorem t214033_ok : checkTreeNode 11 72 14 [1,11,5,0,6,3,4,0,8,2] [] [] t214033 = true := by
  dsimp only [t214033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223268_ok,t223269_ok,t223270_ok]
  decide +kernel
def t214032 : CertTree := (.advance 0 3 t223267)
theorem t214032_ok : checkTreeNode 11 72 14 [1,8,5,6,0,3,4,0,10,2] [] [] t214032 = true := by
  dsimp only [t214032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223267_ok]
  decide +kernel
def t195561 : CertTree := (.conflictDup 1 4 6 9)
theorem t195561_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,12,4,7,2] [] [] t195561 = true := by
  decide +kernel
def t195560 : CertTree := (.conflictDup 1 3 4 6)
theorem t195560_ok : checkTreeNode 11 72 13 [1,5,10,8,12,3,0,4,7,2] [] [] t195560 = true := by
  decide +kernel
def t195559 : CertTree := (.dual 5 [(1,p 0x1320e61a3148),(1,p 0x294a)] [])
theorem t195559_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,0,4,7,2] [12] [] t195559 = true := by
  decide +kernel
def t195558 : CertTree := (.branch false t214046 [(2,t214047),(8,t214048)])
theorem t195558_ok : checkTreeNode 11 72 13 [1,5,0,8,9,3,7,4,0,2] [] [] t195558 = true := by
  dsimp only [t195558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214046_ok,t214047_ok,t214048_ok]
  decide +kernel
def t195557 : CertTree := (.branch false t214043 [(2,t214044),(8,t214045)])
theorem t195557_ok : checkTreeNode 11 72 13 [1,5,0,9,7,3,8,4,0,2] [] [] t195557 = true := by
  dsimp only [t195557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214043_ok,t214044_ok,t214045_ok]
  decide +kernel
def t195556 : CertTree := (.branch false t214040 [(2,t214041),(7,t214042)])
theorem t195556_ok : checkTreeNode 11 72 13 [1,10,0,5,9,3,4,0,6,2] [] [] t195556 = true := by
  dsimp only [t195556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214040_ok,t214041_ok,t214042_ok]
  decide +kernel
def t195555 : CertTree := (.advance 4 6 t214039)
theorem t195555_ok : checkTreeNode 11 72 13 [1,11,9,5,10,3,4,0,6,2] [] [] t195555 = true := by
  dsimp only [t195555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214039_ok]
  decide +kernel
def t195554 : CertTree := (.conflictDup 0 3 7 10)
theorem t195554_ok : checkTreeNode 11 72 13 [1,10,9,5,0,3,4,12,6,2] [] [] t195554 = true := by
  decide +kernel
def t195553 : CertTree := (.conflictDup 1 3 4 7)
theorem t195553_ok : checkTreeNode 11 72 13 [1,10,9,5,12,3,4,0,6,2] [] [] t195553 = true := by
  decide +kernel
def t195552 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t195552_ok : checkTreeNode 11 72 13 [1,10,9,5,0,3,4,0,6,2] [12] [] t195552 = true := by
  decide +kernel
def t195551 : CertTree := (.conflictDup 4 7 7 10)
theorem t195551_ok : checkTreeNode 11 72 13 [1,9,0,5,12,3,4,11,6,2] [] [] t195551 = true := by
  decide +kernel
def t195550 : CertTree := (.conflictDup 2 4 7 9)
theorem t195550_ok : checkTreeNode 11 72 13 [1,9,12,5,0,3,4,11,6,2] [] [] t195550 = true := by
  decide +kernel
def t195549 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195549_ok : checkTreeNode 11 72 13 [1,9,0,5,0,3,4,11,6,2] [12] [] t195549 = true := by
  decide +kernel
def t195548 : CertTree := (.conflictDup 4 7 7 9)
theorem t195548_ok : checkTreeNode 11 72 13 [1,9,0,5,11,3,4,12,6,2] [] [] t195548 = true := by
  decide +kernel
def t195547 : CertTree := (.branch false t214037 [(7,t214038)])
theorem t195547_ok : checkTreeNode 11 72 13 [1,9,12,5,11,3,4,0,6,2] [] [] t195547 = true := by
  dsimp only [t195547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214037_ok,t214038_ok]
  decide +kernel
def t195546 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t195546_ok : checkTreeNode 11 72 13 [1,9,0,5,11,3,4,0,6,2] [12] [] t195546 = true := by
  decide +kernel
def t195545 : CertTree := (.conflictDup 1 3 7 10)
theorem t195545_ok : checkTreeNode 11 72 13 [1,9,11,5,0,3,4,12,6,2] [] [] t195545 = true := by
  decide +kernel
def t195544 : CertTree := (.conflictDup 1 3 3 6)
theorem t195544_ok : checkTreeNode 11 72 13 [1,9,11,5,12,3,4,0,6,2] [] [] t195544 = true := by
  decide +kernel
def t195543 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t195543_ok : checkTreeNode 11 72 13 [1,9,11,5,0,3,4,0,6,2] [12] [] t195543 = true := by
  decide +kernel
def t195542 : CertTree := (.conflictDup 0 3 7 10)
theorem t195542_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,4,6,12,2] [] [] t195542 = true := by
  decide +kernel
def t195541 : CertTree := (.conflictDup 0 4 4 8)
theorem t195541_ok : checkTreeNode 11 72 13 [1,8,11,5,12,3,4,6,0,2] [] [] t195541 = true := by
  decide +kernel
def t195540 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t195540_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,4,6,0,2] [12] [] t195540 = true := by
  decide +kernel
def t195539 : CertTree := (.branch false t214034 [(4,t214035),(7,t214036)])
theorem t195539_ok : checkTreeNode 11 72 13 [1,8,6,5,0,3,4,0,10,2] [] [] t195539 = true := by
  dsimp only [t195539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214034_ok,t214035_ok,t214036_ok]
  decide +kernel
def t195538 : CertTree := (.conflictDup 1 4 6 10)
theorem t195538_ok : checkTreeNode 11 72 13 [1,10,5,9,0,3,4,12,6,2] [] [] t195538 = true := by
  decide +kernel
def t195537 : CertTree := (.conflictDup 1 3 4 6)
theorem t195537_ok : checkTreeNode 11 72 13 [1,10,5,9,12,3,4,0,6,2] [] [] t195537 = true := by
  decide +kernel
def t195536 : CertTree := (.dual 10001 [(159,p 0x15290714830f1ca40e51872883942),(952,p 0x54a41c520c3c72903146)] [])
theorem t195536_ok : checkTreeNode 11 72 13 [1,10,5,9,0,3,4,0,6,2] [12] [] t195536 = true := by
  decide +kernel
def t195535 : CertTree := (.conflictDup 2 4 6 8)
theorem t195535_ok : checkTreeNode 11 72 13 [1,9,5,11,0,3,4,12,6,2] [] [] t195535 = true := by
  decide +kernel
def t195534 : CertTree := (.conflictDup 0 3 4 6)
theorem t195534_ok : checkTreeNode 11 72 13 [1,9,5,11,12,3,4,0,6,2] [] [] t195534 = true := by
  decide +kernel
def t195533 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t195533_ok : checkTreeNode 11 72 13 [1,9,5,11,0,3,4,0,6,2] [12] [] t195533 = true := by
  decide +kernel
def t195532 : CertTree := (.conflictDup 2 5 7 10)
theorem t195532_ok : checkTreeNode 11 72 13 [1,0,5,11,6,3,4,12,8,2] [] [] t195532 = true := by
  decide +kernel
def t195531 : CertTree := (.conflictDup 0 2 4 7)
theorem t195531_ok : checkTreeNode 11 72 13 [1,12,5,11,6,3,4,0,8,2] [] [] t195531 = true := by
  decide +kernel
def t195530 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195530_ok : checkTreeNode 11 72 13 [1,0,5,11,6,3,4,0,8,2] [12] [] t195530 = true := by
  decide +kernel
def t195529 : CertTree := (.advance 4 7 t214033)
theorem t195529_ok : checkTreeNode 11 72 13 [1,11,5,0,6,3,4,0,8,2] [] [] t195529 = true := by
  dsimp only [t195529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214033_ok]
  decide +kernel
def t195528 : CertTree := (.advance 1 3 t214032)
theorem t195528_ok : checkTreeNode 11 72 13 [1,8,5,6,0,3,4,0,10,2] [] [] t195528 = true := by
  dsimp only [t195528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214032_ok]
  decide +kernel
def t166842 : CertTree := (.branch false t195559 [(4,t195560),(6,t195561)])
theorem t166842_ok : checkTreeNode 11 72 12 [1,5,10,8,0,3,0,4,7,2] [] [] t166842 = true := by
  dsimp only [t166842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195559_ok,t195560_ok,t195561_ok]
  decide +kernel
def t166841 : CertTree := (.advance 4 6 t195558)
theorem t166841_ok : checkTreeNode 11 72 12 [1,5,0,8,9,3,7,4,0,2] [] [] t166841 = true := by
  dsimp only [t166841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195558_ok]
  decide +kernel
def t166840 : CertTree := (.advance 6 8 t195557)
theorem t166840_ok : checkTreeNode 11 72 12 [1,5,0,9,7,3,8,4,0,2] [] [] t166840 = true := by
  dsimp only [t166840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195557_ok]
  decide +kernel
def t166839 : CertTree := (.conflictDup 6 8 8 10)
theorem t166839_ok : checkTreeNode 11 72 12 [1,5,0,8,7,3,9,4,11,2] [] [] t166839 = true := by
  decide +kernel
def t166838 : CertTree := (.conflictDup 1 3 5 8)
theorem t166838_ok : checkTreeNode 11 72 12 [1,5,11,8,7,3,9,4,0,2] [] [] t166838 = true := by
  decide +kernel
def t166837 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166837_ok : checkTreeNode 11 72 12 [1,5,0,8,7,3,9,4,0,2] [11] [] t166837 = true := by
  decide +kernel
def t166836 : CertTree := (.conflictDup 1 3 8 10)
theorem t166836_ok : checkTreeNode 11 72 12 [1,5,8,9,7,3,0,4,11,2] [] [] t166836 = true := by
  decide +kernel
def t166835 : CertTree := (.conflictDup 0 3 5 7)
theorem t166835_ok : checkTreeNode 11 72 12 [1,5,8,9,7,3,11,4,0,2] [] [] t166835 = true := by
  decide +kernel
def t166834 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t166834_ok : checkTreeNode 11 72 12 [1,5,8,9,7,3,0,4,0,2] [11] [] t166834 = true := by
  decide +kernel
def t166833 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t166833_ok : checkTreeNode 11 72 12 [1,9,6,0,5,3,4,0,11,2] [] [] t166833 = true := by
  decide +kernel
def t166832 : CertTree := (.conflictDup 1 3 6 8)
theorem t166832_ok : checkTreeNode 11 72 12 [1,9,6,0,5,3,4,11,0,2] [] [] t166832 = true := by
  decide +kernel
def t166831 : CertTree := (.conflictDup 0 3 3 5)
theorem t166831_ok : checkTreeNode 11 72 12 [1,9,6,11,5,3,4,0,0,2] [] [] t166831 = true := by
  decide +kernel
def t166830 : CertTree := (.dual 10005 [(556,p 0x555290714830841478e41862082102),(1111,p 0x154c841c420c24420c2104)] [])
theorem t166830_ok : checkTreeNode 11 72 12 [1,9,6,0,5,3,4,0,0,2] [11] [] t166830 = true := by
  decide +kernel
def t166829 : CertTree := (.conflictDup 3 6 7 9)
theorem t166829_ok : checkTreeNode 11 72 12 [1,0,10,5,9,3,4,11,6,2] [] [] t166829 = true := by
  decide +kernel
def t166828 : CertTree := (.conflictDup 0 2 4 6)
theorem t166828_ok : checkTreeNode 11 72 12 [1,11,10,5,9,3,4,0,6,2] [] [] t166828 = true := by
  decide +kernel
def t166827 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166827_ok : checkTreeNode 11 72 12 [1,0,10,5,9,3,4,0,6,2] [11] [] t166827 = true := by
  decide +kernel
def t166826 : CertTree := (.advance 4 6 t195556)
theorem t166826_ok : checkTreeNode 11 72 12 [1,10,0,5,9,3,4,0,6,2] [] [] t166826 = true := by
  dsimp only [t166826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195556_ok]
  decide +kernel
def t166825 : CertTree := (.conflictDup 4 7 7 9)
theorem t166825_ok : checkTreeNode 11 72 12 [1,0,9,5,10,3,4,11,6,2] [] [] t166825 = true := by
  decide +kernel
def t166824 : CertTree := (.advance 0 2 t195555)
theorem t166824_ok : checkTreeNode 11 72 12 [1,11,9,5,10,3,4,0,6,2] [] [] t166824 = true := by
  dsimp only [t166824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195555_ok]
  decide +kernel
def t166823 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166823_ok : checkTreeNode 11 72 12 [1,0,9,5,10,3,4,0,6,2] [11] [] t166823 = true := by
  decide +kernel
def t166822 : CertTree := (.branch false t195552 [(4,t195553),(7,t195554)])
theorem t166822_ok : checkTreeNode 11 72 12 [1,10,9,5,0,3,4,0,6,2] [] [] t166822 = true := by
  dsimp only [t166822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195552_ok,t195553_ok,t195554_ok]
  decide +kernel
def t166821 : CertTree := (.branch false t195549 [(2,t195550),(4,t195551)])
theorem t166821_ok : checkTreeNode 11 72 12 [1,9,0,5,0,3,4,11,6,2] [] [] t166821 = true := by
  dsimp only [t166821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195549_ok,t195550_ok,t195551_ok]
  decide +kernel
def t166820 : CertTree := (.branch false t195546 [(2,t195547),(7,t195548)])
theorem t166820_ok : checkTreeNode 11 72 12 [1,9,0,5,11,3,4,0,6,2] [] [] t166820 = true := by
  dsimp only [t166820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195546_ok,t195547_ok,t195548_ok]
  decide +kernel
def t166819 : CertTree := (.branch false t195543 [(4,t195544),(7,t195545)])
theorem t166819_ok : checkTreeNode 11 72 12 [1,9,11,5,0,3,4,0,6,2] [] [] t166819 = true := by
  dsimp only [t166819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195543_ok,t195544_ok,t195545_ok]
  decide +kernel
def t166818 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t166818_ok : checkTreeNode 11 72 12 [1,9,0,5,0,3,4,0,6,2] [11] [] t166818 = true := by
  decide +kernel
def t166817 : CertTree := (.conflictDup 5 8 8 10)
theorem t166817_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,4,6,11,2] [] [] t166817 = true := by
  decide +kernel
def t166816 : CertTree := (.dual 10001 [(159,p 0xa94940a49c524c3c718838c2),(952,p 0xa94940a49c524c34418820c2),(1111,p 0x4a52)] [])
theorem t166816_ok : checkTreeNode 11 72 12 [1,8,0,5,11,3,4,6,0,2] [] [] t166816 = true := by
  decide +kernel
def t166815 : CertTree := (.branch false t195540 [(4,t195541),(8,t195542)])
theorem t166815_ok : checkTreeNode 11 72 12 [1,8,11,5,0,3,4,6,0,2] [] [] t166815 = true := by
  dsimp only [t166815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195540_ok,t195541_ok,t195542_ok]
  decide +kernel
def t166814 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t166814_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,4,6,0,2] [11] [] t166814 = true := by
  decide +kernel
def t166813 : CertTree := (.advance 8 10 t195539)
theorem t166813_ok : checkTreeNode 11 72 12 [1,8,6,5,0,3,4,0,10,2] [] [] t166813 = true := by
  dsimp only [t166813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195539_ok]
  decide +kernel
def t166812 : CertTree := (.conflictDup 3 5 7 10)
theorem t166812_ok : checkTreeNode 11 72 12 [1,0,5,10,9,3,4,11,6,2] [] [] t166812 = true := by
  decide +kernel
def t166811 : CertTree := (.conflictDup 1 3 4 7)
theorem t166811_ok : checkTreeNode 11 72 12 [1,11,5,10,9,3,4,0,6,2] [] [] t166811 = true := by
  decide +kernel
def t166810 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166810_ok : checkTreeNode 11 72 12 [1,0,5,10,9,3,4,0,6,2] [11] [] t166810 = true := by
  decide +kernel
def t166809 : CertTree := (.conflictDup 3 5 7 10)
theorem t166809_ok : checkTreeNode 11 72 12 [1,0,5,9,10,3,4,11,6,2] [] [] t166809 = true := by
  decide +kernel
def t166808 : CertTree := (.conflictDup 0 3 4 7)
theorem t166808_ok : checkTreeNode 11 72 12 [1,11,5,9,10,3,4,0,6,2] [] [] t166808 = true := by
  decide +kernel
def t166807 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166807_ok : checkTreeNode 11 72 12 [1,0,5,9,10,3,4,0,6,2] [11] [] t166807 = true := by
  decide +kernel
def t166806 : CertTree := (.branch false t195536 [(4,t195537),(7,t195538)])
theorem t166806_ok : checkTreeNode 11 72 12 [1,10,5,9,0,3,4,0,6,2] [] [] t166806 = true := by
  dsimp only [t166806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195536_ok,t195537_ok,t195538_ok]
  decide +kernel
def t166805 : CertTree := (.conflictDup 0 3 6 8)
theorem t166805_ok : checkTreeNode 11 72 12 [1,9,5,0,0,3,4,11,6,2] [] [] t166805 = true := by
  decide +kernel
def t166804 : CertTree := (.conflictDup 1 3 4 6)
theorem t166804_ok : checkTreeNode 11 72 12 [1,9,5,0,11,3,4,0,6,2] [] [] t166804 = true := by
  decide +kernel
def t166803 : CertTree := (.branch false t195533 [(4,t195534),(7,t195535)])
theorem t166803_ok : checkTreeNode 11 72 12 [1,9,5,11,0,3,4,0,6,2] [] [] t166803 = true := by
  dsimp only [t166803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195533_ok,t195534_ok,t195535_ok]
  decide +kernel
def t166802 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t166802_ok : checkTreeNode 11 72 12 [1,9,5,0,0,3,4,0,6,2] [11] [] t166802 = true := by
  decide +kernel
def t166801 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t166801_ok : checkTreeNode 11 72 12 [1,0,5,0,6,3,4,11,8,2] [] [] t166801 = true := by
  decide +kernel
def t166800 : CertTree := (.branch false t195530 [(1,t195531),(7,t195532)])
theorem t166800_ok : checkTreeNode 11 72 12 [1,0,5,11,6,3,4,0,8,2] [] [] t166800 = true := by
  dsimp only [t166800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195530_ok,t195531_ok,t195532_ok]
  decide +kernel
def t166799 : CertTree := (.advance 0 2 t195529)
theorem t166799_ok : checkTreeNode 11 72 12 [1,11,5,0,6,3,4,0,8,2] [] [] t166799 = true := by
  dsimp only [t166799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195529_ok]
  decide +kernel
def t166798 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t166798_ok : checkTreeNode 11 72 12 [1,0,5,0,6,3,4,0,8,2] [11] [] t166798 = true := by
  decide +kernel
def t166797 : CertTree := (.advance 8 10 t195528)
theorem t166797_ok : checkTreeNode 11 72 12 [1,8,5,6,0,3,4,0,10,2] [] [] t166797 = true := by
  dsimp only [t166797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195528_ok]
  decide +kernel
def t130305 : CertTree := (.conflictDup 5 7 7 10)
theorem t130305_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,10,4,7,2] [] [] t130305 = true := by
  decide +kernel
def t130304 : CertTree := (.conflictDup 4 6 7 10)
theorem t130304_ok : checkTreeNode 11 72 11 [1,5,0,8,10,3,0,4,7,2] [] [] t130304 = true := by
  decide +kernel
def t130303 : CertTree := (.advance 7 9 t166842)
theorem t130303_ok : checkTreeNode 11 72 11 [1,5,10,8,0,3,0,4,7,2] [] [] t130303 = true := by
  dsimp only [t130303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166842_ok]
  decide +kernel
def t130302 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t130302_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,0,4,7,2] [10] [] t130302 = true := by
  decide +kernel
def t130301 : CertTree := (.advance 6 8 t166841)
theorem t130301_ok : checkTreeNode 11 72 11 [1,5,0,8,9,3,7,4,0,2] [] [] t130301 = true := by
  dsimp only [t130301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166841_ok]
  decide +kernel
def t130300 : CertTree := (.advance 5 7 t166840)
theorem t130300_ok : checkTreeNode 11 72 11 [1,5,0,9,7,3,8,4,0,2] [] [] t130300 = true := by
  dsimp only [t130300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166840_ok]
  decide +kernel
def t130299 : CertTree := (.branch false t166837 [(2,t166838),(8,t166839)])
theorem t130299_ok : checkTreeNode 11 72 11 [1,5,0,8,7,3,9,4,0,2] [] [] t130299 = true := by
  dsimp only [t130299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166837_ok,t166838_ok,t166839_ok]
  decide +kernel
def t130298 : CertTree := (.branch false t166834 [(6,t166835),(8,t166836)])
theorem t130298_ok : checkTreeNode 11 72 11 [1,5,8,9,7,3,0,4,0,2] [] [] t130298 = true := by
  dsimp only [t130298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166834_ok,t166835_ok,t166836_ok]
  decide +kernel
def t130297 : CertTree := (.conflictDup 5 7 8 10)
theorem t130297_ok : checkTreeNode 11 72 11 [1,5,0,7,8,3,9,4,10,2] [] [] t130297 = true := by
  decide +kernel
def t130296 : CertTree := (.conflictDup 0 3 5 8)
theorem t130296_ok : checkTreeNode 11 72 11 [1,5,10,7,8,3,9,4,0,2] [] [] t130296 = true := by
  decide +kernel
def t130295 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t130295_ok : checkTreeNode 11 72 11 [1,5,0,7,8,3,9,4,0,2] [10] [] t130295 = true := by
  decide +kernel
def t130294 : CertTree := (.conflictDup 4 6 8 10)
theorem t130294_ok : checkTreeNode 11 72 11 [1,5,8,7,9,3,0,4,10,2] [] [] t130294 = true := by
  decide +kernel
def t130293 : CertTree := (.conflictDup 0 3 6 8)
theorem t130293_ok : checkTreeNode 11 72 11 [1,5,8,7,9,3,10,4,0,2] [] [] t130293 = true := by
  decide +kernel
def t130292 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t130292_ok : checkTreeNode 11 72 11 [1,5,8,7,9,3,0,4,0,2] [10] [] t130292 = true := by
  decide +kernel
def t130291 : CertTree := (.conflictDup 1 3 8 10)
theorem t130291_ok : checkTreeNode 11 72 11 [1,5,7,9,8,3,0,4,10,2] [] [] t130291 = true := by
  decide +kernel
def t130290 : CertTree := (.conflictDup 3 5 5 8)
theorem t130290_ok : checkTreeNode 11 72 11 [1,5,7,9,8,3,10,4,0,2] [] [] t130290 = true := by
  decide +kernel
def t130289 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t130289_ok : checkTreeNode 11 72 11 [1,5,7,9,8,3,0,4,0,2] [10] [] t130289 = true := by
  decide +kernel
def t130288 : CertTree := (.dual 10003 [(385,p 0xf1883162882),(769,p 0xd14830e1882),(1923,p 0x10840a1082)] [])
theorem t130288_ok : checkTreeNode 11 72 11 [1,0,6,0,5,3,4,10,9,2] [] [] t130288 = true := by
  decide +kernel
def t130287 : CertTree := (.dual 9998 [(833,p 0x54a41c520c25051a3082),(417,p 0x25080e1882)] [])
theorem t130287_ok : checkTreeNode 11 72 11 [1,0,6,10,5,3,4,0,9,2] [] [] t130287 = true := by
  decide +kernel
def t130286 : CertTree := (.conflictDup 0 2 8 10)
theorem t130286_ok : checkTreeNode 11 72 11 [1,10,6,0,5,3,4,0,9,2] [] [] t130286 = true := by
  decide +kernel
def t130285 : CertTree := (.dual 10006 [(556,p 0x2a520e290614828f1c831a3082),(1111,p 0x521014840e1882)] [])
theorem t130285_ok : checkTreeNode 11 72 11 [1,0,6,0,5,3,4,0,9,2] [10] [] t130285 = true := by
  decide +kernel
def t130284 : CertTree := (.branch false t166830 [(3,t166831),(7,t166832),(8,t166833)])
theorem t130284_ok : checkTreeNode 11 72 11 [1,9,6,0,5,3,4,0,0,2] [] [] t130284 = true := by
  dsimp only [t130284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166830_ok,t166831_ok,t166832_ok,t166833_ok]
  decide +kernel
def t130283 : CertTree := (.conflictDup 4 7 7 9)
theorem t130283_ok : checkTreeNode 11 72 11 [1,0,0,5,9,3,4,10,6,2] [] [] t130283 = true := by
  decide +kernel
def t130282 : CertTree := (.branch false t166827 [(1,t166828),(7,t166829)])
theorem t130282_ok : checkTreeNode 11 72 11 [1,0,10,5,9,3,4,0,6,2] [] [] t130282 = true := by
  dsimp only [t130282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166827_ok,t166828_ok,t166829_ok]
  decide +kernel
def t130281 : CertTree := (.advance 0 2 t166826)
theorem t130281_ok : checkTreeNode 11 72 11 [1,10,0,5,9,3,4,0,6,2] [] [] t130281 = true := by
  dsimp only [t130281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166826_ok]
  decide +kernel
def t130280 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t130280_ok : checkTreeNode 11 72 11 [1,0,0,5,9,3,4,0,6,2] [10] [] t130280 = true := by
  decide +kernel
def t130279 : CertTree := (.conflictDup 2 4 6 8)
theorem t130279_ok : checkTreeNode 11 72 11 [1,0,9,5,0,3,4,10,6,2] [] [] t130279 = true := by
  decide +kernel
def t130278 : CertTree := (.branch false t166823 [(1,t166824),(7,t166825)])
theorem t130278_ok : checkTreeNode 11 72 11 [1,0,9,5,10,3,4,0,6,2] [] [] t130278 = true := by
  dsimp only [t130278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166823_ok,t166824_ok,t166825_ok]
  decide +kernel
def t130277 : CertTree := (.advance 0 2 t166822)
theorem t130277_ok : checkTreeNode 11 72 11 [1,10,9,5,0,3,4,0,6,2] [] [] t130277 = true := by
  dsimp only [t130277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166822_ok]
  decide +kernel
def t130276 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t130276_ok : checkTreeNode 11 72 11 [1,0,9,5,0,3,4,0,6,2] [10] [] t130276 = true := by
  decide +kernel
def t130275 : CertTree := (.branch false t166818 [(2,t166819),(4,t166820),(7,t166821)])
theorem t130275_ok : checkTreeNode 11 72 11 [1,9,0,5,0,3,4,0,6,2] [] [] t130275 = true := by
  dsimp only [t130275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166818_ok,t166819_ok,t166820_ok,t166821_ok]
  decide +kernel
def t130274 : CertTree := (.branch false t166814 [(2,t166815),(4,t166816),(8,t166817)])
theorem t130274_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,4,6,0,2] [] [] t130274 = true := by
  dsimp only [t130274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166814_ok,t166815_ok,t166816_ok,t166817_ok]
  decide +kernel
def t130273 : CertTree := (.advance 2 4 t166813)
theorem t130273_ok : checkTreeNode 11 72 11 [1,8,6,5,0,3,4,0,10,2] [] [] t130273 = true := by
  dsimp only [t130273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166813_ok]
  decide +kernel
def t130272 : CertTree := (.conflictDup 1 3 6 8)
theorem t130272_ok : checkTreeNode 11 72 11 [1,8,6,5,0,3,4,10,0,2] [] [] t130272 = true := by
  decide +kernel
def t130271 : CertTree := (.conflictDup 0 3 3 5)
theorem t130271_ok : checkTreeNode 11 72 11 [1,8,6,5,10,3,4,0,0,2] [] [] t130271 = true := by
  decide +kernel
def t130270 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t130270_ok : checkTreeNode 11 72 11 [1,8,6,5,0,3,4,0,0,2] [10] [] t130270 = true := by
  decide +kernel
def t130269 : CertTree := (.conflictDup 4 7 7 9)
theorem t130269_ok : checkTreeNode 11 72 11 [1,0,5,0,9,3,4,10,6,2] [] [] t130269 = true := by
  decide +kernel
def t130268 : CertTree := (.branch false t166810 [(1,t166811),(7,t166812)])
theorem t130268_ok : checkTreeNode 11 72 11 [1,0,5,10,9,3,4,0,6,2] [] [] t130268 = true := by
  dsimp only [t130268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166810_ok,t166811_ok,t166812_ok]
  decide +kernel
def t130267 : CertTree := (.conflictDup 0 3 4 7)
theorem t130267_ok : checkTreeNode 11 72 11 [1,10,5,0,9,3,4,0,6,2] [] [] t130267 = true := by
  decide +kernel
def t130266 : CertTree := (.dual 10000 [(714,p 0x2a520e290610828f1c83122082),(1429,p 0x890838910830e1882)] [])
theorem t130266_ok : checkTreeNode 11 72 11 [1,0,5,0,9,3,4,0,6,2] [10] [] t130266 = true := by
  decide +kernel
def t130265 : CertTree := (.conflictDup 2 4 6 8)
theorem t130265_ok : checkTreeNode 11 72 11 [1,0,5,9,0,3,4,10,6,2] [] [] t130265 = true := by
  decide +kernel
def t130264 : CertTree := (.branch false t166807 [(1,t166808),(7,t166809)])
theorem t130264_ok : checkTreeNode 11 72 11 [1,0,5,9,10,3,4,0,6,2] [] [] t130264 = true := by
  dsimp only [t130264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166807_ok,t166808_ok,t166809_ok]
  decide +kernel
def t130263 : CertTree := (.advance 0 2 t166806)
theorem t130263_ok : checkTreeNode 11 72 11 [1,10,5,9,0,3,4,0,6,2] [] [] t130263 = true := by
  dsimp only [t130263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166806_ok]
  decide +kernel
def t130262 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t130262_ok : checkTreeNode 11 72 11 [1,0,5,9,0,3,4,0,6,2] [10] [] t130262 = true := by
  decide +kernel
def t130261 : CertTree := (.branch false t166802 [(3,t166803),(4,t166804),(7,t166805)])
theorem t130261_ok : checkTreeNode 11 72 11 [1,9,5,0,0,3,4,0,6,2] [] [] t130261 = true := by
  dsimp only [t130261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166802_ok,t166803_ok,t166804_ok,t166805_ok]
  decide +kernel
def t130260 : CertTree := (.branch false t166798 [(1,t166799),(3,t166800),(7,t166801)])
theorem t130260_ok : checkTreeNode 11 72 11 [1,0,5,0,6,3,4,0,8,2] [] [] t130260 = true := by
  dsimp only [t130260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166798_ok,t166799_ok,t166800_ok,t166801_ok]
  decide +kernel
def t130259 : CertTree := (.advance 2 4 t166797)
theorem t130259_ok : checkTreeNode 11 72 11 [1,8,5,6,0,3,4,0,10,2] [] [] t130259 = true := by
  dsimp only [t130259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166797_ok]
  decide +kernel
def t130258 : CertTree := (.conflictDup 0 3 6 8)
theorem t130258_ok : checkTreeNode 11 72 11 [1,8,5,6,0,3,4,10,0,2] [] [] t130258 = true := by
  decide +kernel
def t130257 : CertTree := (.conflictDup 1 3 4 6)
theorem t130257_ok : checkTreeNode 11 72 11 [1,8,5,6,10,3,4,0,0,2] [] [] t130257 = true := by
  decide +kernel
def t130256 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t130256_ok : checkTreeNode 11 72 11 [1,8,5,6,0,3,4,0,0,2] [10] [] t130256 = true := by
  decide +kernel
def t90686 : CertTree := (.branch false t130302 [(2,t130303),(4,t130304),(6,t130305)])
theorem t90686_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,0,4,7,2] [] [] t90686 = true := by
  dsimp only [t90686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130302_ok,t130303_ok,t130304_ok,t130305_ok]
  decide +kernel
def t90685 : CertTree := (.conflictDup 6 8 8 10)
theorem t90685_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,7,4,9,2] [] [] t90685 = true := by
  decide +kernel
def t90684 : CertTree := (.advance 5 7 t130301)
theorem t90684_ok : checkTreeNode 11 72 10 [1,5,0,8,9,3,7,4,0,2] [] [] t90684 = true := by
  dsimp only [t90684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130301_ok]
  decide +kernel
def t90683 : CertTree := (.conflictDup 1 3 5 8)
theorem t90683_ok : checkTreeNode 11 72 10 [1,5,9,8,0,3,7,4,0,2] [] [] t90683 = true := by
  decide +kernel
def t90682 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t90682_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,7,4,0,2] [9] [] t90682 = true := by
  decide +kernel
def t90681 : CertTree := (.conflictDup 5 7 8 10)
theorem t90681_ok : checkTreeNode 11 72 10 [1,5,0,0,7,3,8,4,9,2] [] [] t90681 = true := by
  decide +kernel
def t90680 : CertTree := (.advance 4 6 t130300)
theorem t90680_ok : checkTreeNode 11 72 10 [1,5,0,9,7,3,8,4,0,2] [] [] t90680 = true := by
  dsimp only [t90680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130300_ok]
  decide +kernel
def t90679 : CertTree := (.conflictDup 0 3 5 8)
theorem t90679_ok : checkTreeNode 11 72 10 [1,5,9,0,7,3,8,4,0,2] [] [] t90679 = true := by
  decide +kernel
def t90678 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t90678_ok : checkTreeNode 11 72 10 [1,5,0,0,7,3,8,4,0,2] [9] [] t90678 = true := by
  decide +kernel
def t90677 : CertTree := (.conflictDup 3 5 7 10)
theorem t90677_ok : checkTreeNode 11 72 10 [1,5,0,8,7,3,0,4,9,2] [] [] t90677 = true := by
  decide +kernel
def t90676 : CertTree := (.advance 4 6 t130299)
theorem t90676_ok : checkTreeNode 11 72 10 [1,5,0,8,7,3,9,4,0,2] [] [] t90676 = true := by
  dsimp only [t90676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130299_ok]
  decide +kernel
def t90675 : CertTree := (.conflictDup 0 3 3 5)
theorem t90675_ok : checkTreeNode 11 72 10 [1,5,9,8,7,3,0,4,0,2] [] [] t90675 = true := by
  decide +kernel
def t90674 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t90674_ok : checkTreeNode 11 72 10 [1,5,0,8,7,3,0,4,0,2] [9] [] t90674 = true := by
  decide +kernel
def t90673 : CertTree := (.conflictDup 1 3 7 9)
theorem t90673_ok : checkTreeNode 11 72 10 [1,5,8,0,7,3,0,4,9,2] [] [] t90673 = true := by
  decide +kernel
def t90672 : CertTree := (.conflictDup 1 3 6 8)
theorem t90672_ok : checkTreeNode 11 72 10 [1,5,8,0,7,3,9,4,0,2] [] [] t90672 = true := by
  decide +kernel
def t90671 : CertTree := (.advance 4 6 t130298)
theorem t90671_ok : checkTreeNode 11 72 10 [1,5,8,9,7,3,0,4,0,2] [] [] t90671 = true := by
  dsimp only [t90671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130298_ok]
  decide +kernel
def t90670 : CertTree := (.dual 10001 [(455,p 0x54a4a0890730739468a41842082102),(909,p 0x1529282241cc1ce51a2106),(454,p 0xa94941120e61a2106),(682,p 0x2a52503c73982908)] [])
theorem t90670_ok : checkTreeNode 11 72 10 [1,5,8,0,7,3,0,4,0,2] [9] [] t90670 = true := by
  decide +kernel
def t90669 : CertTree := (.conflictDup 5 7 7 9)
theorem t90669_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,9,4,8,2] [] [] t90669 = true := by
  decide +kernel
def t90668 : CertTree := (.conflictDup 4 6 7 9)
theorem t90668_ok : checkTreeNode 11 72 10 [1,5,0,7,9,3,0,4,8,2] [] [] t90668 = true := by
  decide +kernel
def t90667 : CertTree := (.conflictDup 1 3 7 10)
theorem t90667_ok : checkTreeNode 11 72 10 [1,5,9,7,0,3,0,4,8,2] [] [] t90667 = true := by
  decide +kernel
def t90666 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t90666_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,0,4,8,2] [9] [] t90666 = true := by
  decide +kernel
def t90665 : CertTree := (.conflictDup 5 7 8 10)
theorem t90665_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,8,4,9,2] [] [] t90665 = true := by
  decide +kernel
def t90664 : CertTree := (.conflictDup 4 6 6 8)
theorem t90664_ok : checkTreeNode 11 72 10 [1,5,0,7,9,3,8,4,0,2] [] [] t90664 = true := by
  decide +kernel
def t90663 : CertTree := (.conflictDup 0 3 5 8)
theorem t90663_ok : checkTreeNode 11 72 10 [1,5,9,7,0,3,8,4,0,2] [] [] t90663 = true := by
  decide +kernel
def t90662 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t90662_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,8,4,0,2] [9] [] t90662 = true := by
  decide +kernel
def t90661 : CertTree := (.conflictDup 4 6 8 10)
theorem t90661_ok : checkTreeNode 11 72 10 [1,5,0,7,8,3,0,4,9,2] [] [] t90661 = true := by
  decide +kernel
def t90660 : CertTree := (.branch false t130295 [(2,t130296),(8,t130297)])
theorem t90660_ok : checkTreeNode 11 72 10 [1,5,0,7,8,3,9,4,0,2] [] [] t90660 = true := by
  dsimp only [t90660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130295_ok,t130296_ok,t130297_ok]
  decide +kernel
def t90659 : CertTree := (.conflictDup 0 3 3 5)
theorem t90659_ok : checkTreeNode 11 72 10 [1,5,9,7,8,3,0,4,0,2] [] [] t90659 = true := by
  decide +kernel
def t90658 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t90658_ok : checkTreeNode 11 72 10 [1,5,0,7,8,3,0,4,0,2] [9] [] t90658 = true := by
  decide +kernel
def t90657 : CertTree := (.conflictDup 2 4 7 10)
theorem t90657_ok : checkTreeNode 11 72 10 [1,5,8,7,0,3,0,4,9,2] [] [] t90657 = true := by
  decide +kernel
def t90656 : CertTree := (.conflictDup 1 3 6 8)
theorem t90656_ok : checkTreeNode 11 72 10 [1,5,8,7,0,3,9,4,0,2] [] [] t90656 = true := by
  decide +kernel
def t90655 : CertTree := (.branch false t130292 [(6,t130293),(8,t130294)])
theorem t90655_ok : checkTreeNode 11 72 10 [1,5,8,7,9,3,0,4,0,2] [] [] t90655 = true := by
  dsimp only [t90655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130292_ok,t130293_ok,t130294_ok]
  decide +kernel
def t90654 : CertTree := (.dual 10001 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462902946)] [])
theorem t90654_ok : checkTreeNode 11 72 10 [1,5,8,7,0,3,0,4,0,2] [9] [] t90654 = true := by
  decide +kernel
def t90653 : CertTree := (.conflictDup 4 6 8 10)
theorem t90653_ok : checkTreeNode 11 72 10 [1,5,7,0,8,3,0,4,9,2] [] [] t90653 = true := by
  decide +kernel
def t90652 : CertTree := (.conflictDup 0 3 6 8)
theorem t90652_ok : checkTreeNode 11 72 10 [1,5,7,0,8,3,9,4,0,2] [] [] t90652 = true := by
  decide +kernel
def t90651 : CertTree := (.branch false t130289 [(6,t130290),(8,t130291)])
theorem t90651_ok : checkTreeNode 11 72 10 [1,5,7,9,8,3,0,4,0,2] [] [] t90651 = true := by
  dsimp only [t90651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130289_ok,t130290_ok,t130291_ok]
  decide +kernel
def t90650 : CertTree := (.dual 8 [(1,p 0x54a4a0890730739468841842082102),(1,p 0x52523c73982108),(1,p 0x14948739c2108)] [])
theorem t90650_ok : checkTreeNode 11 72 10 [1,5,7,0,8,3,0,4,0,2] [9] [] t90650 = true := by
  decide +kernel
def t90649 : CertTree := (.conflictDup 2 4 7 10)
theorem t90649_ok : checkTreeNode 11 72 10 [1,5,7,8,0,3,0,4,9,2] [] [] t90649 = true := by
  decide +kernel
def t90648 : CertTree := (.conflictDup 0 3 6 8)
theorem t90648_ok : checkTreeNode 11 72 10 [1,5,7,8,0,3,9,4,0,2] [] [] t90648 = true := by
  decide +kernel
def t90647 : CertTree := (.conflictDup 1 3 4 6)
theorem t90647_ok : checkTreeNode 11 72 10 [1,5,7,8,9,3,0,4,0,2] [] [] t90647 = true := by
  decide +kernel
def t90646 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90646_ok : checkTreeNode 11 72 10 [1,5,7,8,0,3,0,4,0,2] [9] [] t90646 = true := by
  decide +kernel
def t90645 : CertTree := (.branch false t130285 [(1,t130286),(3,t130287),(7,t130288)])
theorem t90645_ok : checkTreeNode 11 72 10 [1,0,6,0,5,3,4,0,9,2] [] [] t90645 = true := by
  dsimp only [t90645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130285_ok,t130286_ok,t130287_ok,t130288_ok]
  decide +kernel
def t90644 : CertTree := (.dual 40 [(1,p 0x54a4a0524e29261492911c83162882),(2,p 0x54a4a0524e29261492911c83122082),(5,p 0x525210840e1882)] [])
theorem t90644_ok : checkTreeNode 11 72 10 [1,0,6,0,5,3,4,9,0,2] [] [] t90644 = true := by
  decide +kernel
def t90643 : CertTree := (.dual 10004 [(556,p 0x1554a41c520c21051a2082),(1111,p 0xaa6420e2106121882)] [])
theorem t90643_ok : checkTreeNode 11 72 10 [1,0,6,9,5,3,4,0,0,2] [] [] t90643 = true := by
  decide +kernel
def t90642 : CertTree := (.advance 0 2 t130284)
theorem t90642_ok : checkTreeNode 11 72 10 [1,9,6,0,5,3,4,0,0,2] [] [] t90642 = true := by
  dsimp only [t90642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130284_ok]
  decide +kernel
def t90641 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t90641_ok : checkTreeNode 11 72 10 [1,0,6,0,5,3,4,0,0,2] [9] [] t90641 = true := by
  decide +kernel
def t90640 : CertTree := (.dual 13 [(1,p 0x4472905922082),(1,p 0x3c62904922082)] [])
theorem t90640_ok : checkTreeNode 11 72 10 [1,0,0,5,0,3,4,9,6,2] [] [] t90640 = true := by
  decide +kernel
def t90639 : CertTree := (.branch false t130280 [(1,t130281),(2,t130282),(7,t130283)])
theorem t90639_ok : checkTreeNode 11 72 10 [1,0,0,5,9,3,4,0,6,2] [] [] t90639 = true := by
  dsimp only [t90639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130280_ok,t130281_ok,t130282_ok,t130283_ok]
  decide +kernel
def t90638 : CertTree := (.branch false t130276 [(1,t130277),(4,t130278),(7,t130279)])
theorem t90638_ok : checkTreeNode 11 72 10 [1,0,9,5,0,3,4,0,6,2] [] [] t90638 = true := by
  dsimp only [t90638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130276_ok,t130277_ok,t130278_ok,t130279_ok]
  decide +kernel
def t90637 : CertTree := (.advance 0 2 t130275)
theorem t90637_ok : checkTreeNode 11 72 10 [1,9,0,5,0,3,4,0,6,2] [] [] t90637 = true := by
  dsimp only [t90637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130275_ok]
  decide +kernel
def t90636 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t90636_ok : checkTreeNode 11 72 10 [1,0,0,5,0,3,4,0,6,2] [9] [] t90636 = true := by
  decide +kernel
def t90635 : CertTree := (.advance 6 8 t130274)
theorem t90635_ok : checkTreeNode 11 72 10 [1,8,0,5,0,3,4,6,0,2] [] [] t90635 = true := by
  dsimp only [t90635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130274_ok]
  decide +kernel
def t90634 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t90634_ok : checkTreeNode 11 72 10 [1,0,6,5,0,3,4,9,8,2] [] [] t90634 = true := by
  decide +kernel
def t90633 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t90633_ok : checkTreeNode 11 72 10 [1,0,6,5,9,3,4,0,8,2] [] [] t90633 = true := by
  decide +kernel
def t90632 : CertTree := (.conflictDup 0 2 8 10)
theorem t90632_ok : checkTreeNode 11 72 10 [1,9,6,5,0,3,4,0,8,2] [] [] t90632 = true := by
  decide +kernel
def t90631 : CertTree := (.dual 10 [(1,p 0x2a520e290622394818a3122082),(1,p 0x14a50a1082)] [])
theorem t90631_ok : checkTreeNode 11 72 10 [1,0,6,5,0,3,4,0,8,2] [9] [] t90631 = true := by
  decide +kernel
def t90630 : CertTree := (.conflictDup 2 4 8 10)
theorem t90630_ok : checkTreeNode 11 72 10 [1,0,6,5,0,3,4,8,9,2] [] [] t90630 = true := by
  decide +kernel
def t90629 : CertTree := (.conflictDup 4 6 6 8)
theorem t90629_ok : checkTreeNode 11 72 10 [1,0,6,5,9,3,4,8,0,2] [] [] t90629 = true := by
  decide +kernel
def t90628 : CertTree := (.conflictDup 1 3 5 8)
theorem t90628_ok : checkTreeNode 11 72 10 [1,9,6,5,0,3,4,8,0,2] [] [] t90628 = true := by
  decide +kernel
def t90627 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t90627_ok : checkTreeNode 11 72 10 [1,0,6,5,0,3,4,8,0,2] [9] [] t90627 = true := by
  decide +kernel
def t90626 : CertTree := (.branch false t130270 [(4,t130271),(7,t130272),(8,t130273)])
theorem t90626_ok : checkTreeNode 11 72 10 [1,8,6,5,0,3,4,0,0,2] [] [] t90626 = true := by
  dsimp only [t90626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130270_ok,t130271_ok,t130272_ok,t130273_ok]
  decide +kernel
def t90625 : CertTree := (.dual 8 [(1,p 0x44b10830e1882),(1,p 0x3c910830e1882)] [])
theorem t90625_ok : checkTreeNode 11 72 10 [1,0,5,0,0,3,4,9,6,2] [] [] t90625 = true := by
  decide +kernel
def t90624 : CertTree := (.branch false t130266 [(1,t130267),(3,t130268),(7,t130269)])
theorem t90624_ok : checkTreeNode 11 72 10 [1,0,5,0,9,3,4,0,6,2] [] [] t90624 = true := by
  dsimp only [t90624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130266_ok,t130267_ok,t130268_ok,t130269_ok]
  decide +kernel
def t90623 : CertTree := (.branch false t130262 [(1,t130263),(4,t130264),(7,t130265)])
theorem t90623_ok : checkTreeNode 11 72 10 [1,0,5,9,0,3,4,0,6,2] [] [] t90623 = true := by
  dsimp only [t90623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130262_ok,t130263_ok,t130264_ok,t130265_ok]
  decide +kernel
def t90622 : CertTree := (.advance 0 2 t130261)
theorem t90622_ok : checkTreeNode 11 72 10 [1,9,5,0,0,3,4,0,6,2] [] [] t90622 = true := by
  dsimp only [t90622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130261_ok]
  decide +kernel
def t90621 : CertTree := (.dual 10 [(1,p 0x54a41c520c44f1883122082),(1,p 0xb10840a1082)] [])
theorem t90621_ok : checkTreeNode 11 72 10 [1,0,5,0,0,3,4,0,6,2] [9] [] t90621 = true := by
  decide +kernel
def t90620 : CertTree := (.advance 8 10 t130260)
theorem t90620_ok : checkTreeNode 11 72 10 [1,0,5,0,6,3,4,0,8,2] [] [] t90620 = true := by
  dsimp only [t90620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130260_ok]
  decide +kernel
def t90619 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t90619_ok : checkTreeNode 11 72 10 [1,0,5,6,0,3,4,9,8,2] [] [] t90619 = true := by
  decide +kernel
def t90618 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t90618_ok : checkTreeNode 11 72 10 [1,0,5,6,9,3,4,0,8,2] [] [] t90618 = true := by
  decide +kernel
def t90617 : CertTree := (.conflictDup 0 2 8 10)
theorem t90617_ok : checkTreeNode 11 72 10 [1,9,5,6,0,3,4,0,8,2] [] [] t90617 = true := by
  decide +kernel
def t90616 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t90616_ok : checkTreeNode 11 72 10 [1,0,5,6,0,3,4,0,8,2] [9] [] t90616 = true := by
  decide +kernel
def t90615 : CertTree := (.conflictDup 2 4 8 10)
theorem t90615_ok : checkTreeNode 11 72 10 [1,0,5,6,0,3,4,8,9,2] [] [] t90615 = true := by
  decide +kernel
def t90614 : CertTree := (.conflictDup 4 6 6 8)
theorem t90614_ok : checkTreeNode 11 72 10 [1,0,5,6,9,3,4,8,0,2] [] [] t90614 = true := by
  decide +kernel
def t90613 : CertTree := (.conflictDup 0 3 5 8)
theorem t90613_ok : checkTreeNode 11 72 10 [1,9,5,6,0,3,4,8,0,2] [] [] t90613 = true := by
  decide +kernel
def t90612 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t90612_ok : checkTreeNode 11 72 10 [1,0,5,6,0,3,4,8,0,2] [9] [] t90612 = true := by
  decide +kernel
def t90611 : CertTree := (.branch false t130256 [(4,t130257),(7,t130258),(8,t130259)])
theorem t90611_ok : checkTreeNode 11 72 10 [1,8,5,6,0,3,4,0,0,2] [] [] t90611 = true := by
  dsimp only [t90611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130256_ok,t130257_ok,t130258_ok,t130259_ok]
  decide +kernel
def t54683 : CertTree := (.conflictDup 5 7 7 9)
theorem t54683_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,8,4,7,2] [] [] t54683 = true := by
  decide +kernel
def t54682 : CertTree := (.conflictDup 4 6 7 9)
theorem t54682_ok : checkTreeNode 11 72 9 [1,5,0,0,8,3,0,4,7,2] [] [] t54682 = true := by
  decide +kernel
def t54681 : CertTree := (.advance 8 10 t90686)
theorem t54681_ok : checkTreeNode 11 72 9 [1,5,0,8,0,3,0,4,7,2] [] [] t54681 = true := by
  dsimp only [t54681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90686_ok]
  decide +kernel
def t54680 : CertTree := (.conflictDup 1 3 7 10)
theorem t54680_ok : checkTreeNode 11 72 9 [1,5,8,0,0,3,0,4,7,2] [] [] t54680 = true := by
  decide +kernel
def t54679 : CertTree := (.dual 10000 [(1667,p 0x2239cc34b1c318818c2),(1666,p 0x1e39cc3491c318818c2),(1667,p 0x1ce7162108)] [])
theorem t54679_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,0,4,7,2] [8] [] t54679 = true := by
  decide +kernel
def t54678 : CertTree := (.conflictDup 5 7 8 10)
theorem t54678_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,7,4,8,2] [] [] t54678 = true := by
  decide +kernel
def t54677 : CertTree := (.conflictDup 4 6 6 8)
theorem t54677_ok : checkTreeNode 11 72 9 [1,5,0,0,8,3,7,4,0,2] [] [] t54677 = true := by
  decide +kernel
def t54676 : CertTree := (.branch false t90682 [(2,t90683),(4,t90684),(8,t90685)])
theorem t54676_ok : checkTreeNode 11 72 9 [1,5,0,8,0,3,7,4,0,2] [] [] t54676 = true := by
  dsimp only [t54676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90682_ok,t90683_ok,t90684_ok,t90685_ok]
  decide +kernel
def t54675 : CertTree := (.conflictDup 0 3 5 8)
theorem t54675_ok : checkTreeNode 11 72 9 [1,5,8,0,0,3,7,4,0,2] [] [] t54675 = true := by
  decide +kernel
def t54674 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t54674_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,7,4,0,2] [8] [] t54674 = true := by
  decide +kernel
def t54673 : CertTree := (.conflictDup 4 6 8 10)
theorem t54673_ok : checkTreeNode 11 72 9 [1,5,0,0,7,3,0,4,8,2] [] [] t54673 = true := by
  decide +kernel
def t54672 : CertTree := (.branch false t90678 [(2,t90679),(3,t90680),(8,t90681)])
theorem t54672_ok : checkTreeNode 11 72 9 [1,5,0,0,7,3,8,4,0,2] [] [] t54672 = true := by
  dsimp only [t54672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90678_ok,t90679_ok,t90680_ok,t90681_ok]
  decide +kernel
def t54671 : CertTree := (.branch false t90674 [(2,t90675),(6,t90676),(8,t90677)])
theorem t54671_ok : checkTreeNode 11 72 9 [1,5,0,8,7,3,0,4,0,2] [] [] t54671 = true := by
  dsimp only [t54671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90674_ok,t90675_ok,t90676_ok,t90677_ok]
  decide +kernel
def t54670 : CertTree := (.branch false t90670 [(3,t90671),(6,t90672),(8,t90673)])
theorem t54670_ok : checkTreeNode 11 72 9 [1,5,8,0,7,3,0,4,0,2] [] [] t54670 = true := by
  dsimp only [t54670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90670_ok,t90671_ok,t90672_ok,t90673_ok]
  decide +kernel
def t54669 : CertTree := (.dual 4 [(1,p 0xa9494111ce60e728d24318818c2)] [])
theorem t54669_ok : checkTreeNode 11 72 9 [1,5,0,0,7,3,0,4,0,2] [8] [] t54669 = true := by
  decide +kernel
def t54668 : CertTree := (.branch false t90666 [(2,t90667),(4,t90668),(6,t90669)])
theorem t54668_ok : checkTreeNode 11 72 9 [1,5,0,7,0,3,0,4,8,2] [] [] t54668 = true := by
  dsimp only [t54668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90666_ok,t90667_ok,t90668_ok,t90669_ok]
  decide +kernel
def t54667 : CertTree := (.branch false t90662 [(2,t90663),(4,t90664),(8,t90665)])
theorem t54667_ok : checkTreeNode 11 72 9 [1,5,0,7,0,3,8,4,0,2] [] [] t54667 = true := by
  dsimp only [t54667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90662_ok,t90663_ok,t90664_ok,t90665_ok]
  decide +kernel
def t54666 : CertTree := (.branch false t90658 [(2,t90659),(6,t90660),(8,t90661)])
theorem t54666_ok : checkTreeNode 11 72 9 [1,5,0,7,8,3,0,4,0,2] [] [] t54666 = true := by
  dsimp only [t54666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90658_ok,t90659_ok,t90660_ok,t90661_ok]
  decide +kernel
def t54665 : CertTree := (.branch false t90654 [(4,t90655),(6,t90656),(8,t90657)])
theorem t54665_ok : checkTreeNode 11 72 9 [1,5,8,7,0,3,0,4,0,2] [] [] t54665 = true := by
  dsimp only [t54665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90654_ok,t90655_ok,t90656_ok,t90657_ok]
  decide +kernel
def t54664 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t54664_ok : checkTreeNode 11 72 9 [1,5,0,7,0,3,0,4,0,2] [8] [] t54664 = true := by
  decide +kernel
def t54663 : CertTree := (.conflictDup 1 3 7 9)
theorem t54663_ok : checkTreeNode 11 72 9 [1,5,7,0,0,3,0,4,8,2] [] [] t54663 = true := by
  decide +kernel
def t54662 : CertTree := (.conflictDup 1 3 6 8)
theorem t54662_ok : checkTreeNode 11 72 9 [1,5,7,0,0,3,8,4,0,2] [] [] t54662 = true := by
  decide +kernel
def t54661 : CertTree := (.branch false t90650 [(3,t90651),(6,t90652),(8,t90653)])
theorem t54661_ok : checkTreeNode 11 72 9 [1,5,7,0,8,3,0,4,0,2] [] [] t54661 = true := by
  dsimp only [t54661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90650_ok,t90651_ok,t90652_ok,t90653_ok]
  decide +kernel
def t54660 : CertTree := (.branch false t90646 [(4,t90647),(6,t90648),(8,t90649)])
theorem t54660_ok : checkTreeNode 11 72 9 [1,5,7,8,0,3,0,4,0,2] [] [] t54660 = true := by
  dsimp only [t54660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90646_ok,t90647_ok,t90648_ok,t90649_ok]
  decide +kernel
def t54659 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t54659_ok : checkTreeNode 11 72 9 [1,5,7,0,0,3,0,4,0,2] [8] [] t54659 = true := by
  decide +kernel
def t54658 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t54658_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,4,5,8,2] [] [] t54658 = true := by
  decide +kernel
def t54657 : CertTree := (.dual 10000 [(167,p 0x54a4a0524e29261492911c83162882),(666,p 0x54a4a0524e292612928f1c83122082),(1167,p 0x525210840e1882)] [])
theorem t54657_ok : checkTreeNode 11 72 9 [1,0,6,0,8,3,4,5,0,2] [] [] t54657 = true := by
  decide +kernel
def t54656 : CertTree := (.dual 10000 [(833,p 0x54a4a0524e292622394818a3122082),(417,p 0x2a5250292714931118a4122082),(1250,p 0xa1082)] [])
theorem t54656_ok : checkTreeNode 11 72 9 [1,0,6,8,0,3,4,5,0,2] [] [] t54656 = true := by
  decide +kernel
def t54655 : CertTree := (.conflictDup 0 2 6 8)
theorem t54655_ok : checkTreeNode 11 72 9 [1,8,6,0,0,3,4,5,0,2] [] [] t54655 = true := by
  decide +kernel
def t54654 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t54654_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,4,5,0,2] [8] [] t54654 = true := by
  decide +kernel
def t54653 : CertTree := (.branch false t90641 [(1,t90642),(3,t90643),(7,t90644),(8,t90645)])
theorem t54653_ok : checkTreeNode 11 72 9 [1,0,6,0,5,3,4,0,0,2] [] [] t54653 = true := by
  dsimp only [t54653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90641_ok,t90642_ok,t90643_ok,t90644_ok,t90645_ok]
  decide +kernel
def t54652 : CertTree := (.branch false t90636 [(1,t90637),(2,t90638),(4,t90639),(7,t90640)])
theorem t54652_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,4,0,6,2] [] [] t54652 = true := by
  dsimp only [t54652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90636_ok,t90637_ok,t90638_ok,t90639_ok,t90640_ok]
  decide +kernel
def t54651 : CertTree := (.conflictDup 6 8 8 10)
theorem t54651_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,4,6,8,2] [] [] t54651 = true := by
  decide +kernel
def t54650 : CertTree := (.conflictDup 3 5 5 8)
theorem t54650_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,4,6,0,2] [] [] t54650 = true := by
  decide +kernel
def t54649 : CertTree := (.conflictDup 2 4 5 8)
theorem t54649_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,4,6,0,2] [] [] t54649 = true := by
  decide +kernel
def t54648 : CertTree := (.advance 0 2 t90635)
theorem t54648_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,4,6,0,2] [] [] t54648 = true := by
  dsimp only [t54648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90635_ok]
  decide +kernel
def t54647 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t54647_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,4,6,0,2] [8] [] t54647 = true := by
  decide +kernel
def t54646 : CertTree := (.branch false t90631 [(1,t90632),(4,t90633),(7,t90634)])
theorem t54646_ok : checkTreeNode 11 72 9 [1,0,6,5,0,3,4,0,8,2] [] [] t54646 = true := by
  dsimp only [t54646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90631_ok,t90632_ok,t90633_ok,t90634_ok]
  decide +kernel
def t54645 : CertTree := (.branch false t90627 [(1,t90628),(4,t90629),(8,t90630)])
theorem t54645_ok : checkTreeNode 11 72 9 [1,0,6,5,0,3,4,8,0,2] [] [] t54645 = true := by
  dsimp only [t54645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90627_ok,t90628_ok,t90629_ok,t90630_ok]
  decide +kernel
def t54644 : CertTree := (.conflictDup 2 4 4 6)
theorem t54644_ok : checkTreeNode 11 72 9 [1,0,6,5,8,3,4,0,0,2] [] [] t54644 = true := by
  decide +kernel
def t54643 : CertTree := (.advance 0 2 t90626)
theorem t54643_ok : checkTreeNode 11 72 9 [1,8,6,5,0,3,4,0,0,2] [] [] t54643 = true := by
  dsimp only [t54643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90626_ok]
  decide +kernel
def t54642 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t54642_ok : checkTreeNode 11 72 9 [1,0,6,5,0,3,4,0,0,2] [8] [] t54642 = true := by
  decide +kernel
def t54641 : CertTree := (.branch false t90621 [(1,t90622),(3,t90623),(4,t90624),(7,t90625)])
theorem t54641_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,4,0,6,2] [] [] t54641 = true := by
  dsimp only [t54641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90621_ok,t90622_ok,t90623_ok,t90624_ok,t90625_ok]
  decide +kernel
def t54640 : CertTree := (.conflictDup 6 8 8 10)
theorem t54640_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,4,6,8,2] [] [] t54640 = true := by
  decide +kernel
def t54639 : CertTree := (.dual 10000 [(167,p 0x54a4a0524e29261492911c83162882),(666,p 0x54a4a0524e292612928f1c83122082),(1167,p 0x525210840e1882)] [])
theorem t54639_ok : checkTreeNode 11 72 9 [1,0,5,0,8,3,4,6,0,2] [] [] t54639 = true := by
  decide +kernel
def t54638 : CertTree := (.conflictDup 2 4 5 8)
theorem t54638_ok : checkTreeNode 11 72 9 [1,0,5,8,0,3,4,6,0,2] [] [] t54638 = true := by
  decide +kernel
def t54637 : CertTree := (.conflictDup 1 3 5 8)
theorem t54637_ok : checkTreeNode 11 72 9 [1,8,5,0,0,3,4,6,0,2] [] [] t54637 = true := by
  decide +kernel
def t54636 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t54636_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,4,6,0,2] [8] [] t54636 = true := by
  decide +kernel
def t54635 : CertTree := (.advance 4 6 t90620)
theorem t54635_ok : checkTreeNode 11 72 9 [1,0,5,0,6,3,4,0,8,2] [] [] t54635 = true := by
  dsimp only [t54635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90620_ok]
  decide +kernel
def t54634 : CertTree := (.dual 10000 [(167,p 0x54a4a0524e29261492911c83162882),(666,p 0x54a4a0524e292612928f1c83122082),(1167,p 0x525210840e1882)] [])
theorem t54634_ok : checkTreeNode 11 72 9 [1,0,5,0,6,3,4,8,0,2] [] [] t54634 = true := by
  decide +kernel
def t54633 : CertTree := (.conflictDup 2 4 4 7)
theorem t54633_ok : checkTreeNode 11 72 9 [1,0,5,8,6,3,4,0,0,2] [] [] t54633 = true := by
  decide +kernel
def t54632 : CertTree := (.conflictDup 1 3 4 7)
theorem t54632_ok : checkTreeNode 11 72 9 [1,8,5,0,6,3,4,0,0,2] [] [] t54632 = true := by
  decide +kernel
def t54631 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t54631_ok : checkTreeNode 11 72 9 [1,0,5,0,6,3,4,0,0,2] [8] [] t54631 = true := by
  decide +kernel
def t54630 : CertTree := (.branch false t90616 [(1,t90617),(4,t90618),(7,t90619)])
theorem t54630_ok : checkTreeNode 11 72 9 [1,0,5,6,0,3,4,0,8,2] [] [] t54630 = true := by
  dsimp only [t54630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90616_ok,t90617_ok,t90618_ok,t90619_ok]
  decide +kernel
def t54629 : CertTree := (.branch false t90612 [(1,t90613),(4,t90614),(8,t90615)])
theorem t54629_ok : checkTreeNode 11 72 9 [1,0,5,6,0,3,4,8,0,2] [] [] t54629 = true := by
  dsimp only [t54629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90612_ok,t90613_ok,t90614_ok,t90615_ok]
  decide +kernel
def t54628 : CertTree := (.conflictDup 2 4 4 6)
theorem t54628_ok : checkTreeNode 11 72 9 [1,0,5,6,8,3,4,0,0,2] [] [] t54628 = true := by
  decide +kernel
def t54627 : CertTree := (.advance 0 2 t90611)
theorem t54627_ok : checkTreeNode 11 72 9 [1,8,5,6,0,3,4,0,0,2] [] [] t54627 = true := by
  dsimp only [t54627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90611_ok]
  decide +kernel
def t54626 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t54626_ok : checkTreeNode 11 72 9 [1,0,5,6,0,3,4,0,0,2] [8] [] t54626 = true := by
  decide +kernel
def t28124 : CertTree := (.branch false t54679 [(2,t54680),(3,t54681),(4,t54682),(6,t54683)])
theorem t28124_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,0,4,7,2] [] [] t28124 = true := by
  dsimp only [t28124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54679_ok,t54680_ok,t54681_ok,t54682_ok,t54683_ok]
  decide +kernel
def t28123 : CertTree := (.branch false t54674 [(2,t54675),(3,t54676),(4,t54677),(8,t54678)])
theorem t28123_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,7,4,0,2] [] [] t28123 = true := by
  dsimp only [t28123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54674_ok,t54675_ok,t54676_ok,t54677_ok,t54678_ok]
  decide +kernel
def t28122 : CertTree := (.branch false t54669 [(2,t54670),(3,t54671),(6,t54672),(8,t54673)])
theorem t28122_ok : checkTreeNode 11 72 8 [1,5,0,0,7,3,0,4,0,2] [] [] t28122 = true := by
  dsimp only [t28122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54669_ok,t54670_ok,t54671_ok,t54672_ok,t54673_ok]
  decide +kernel
def t28121 : CertTree := (.branch false t54664 [(2,t54665),(4,t54666),(6,t54667),(8,t54668)])
theorem t28121_ok : checkTreeNode 11 72 8 [1,5,0,7,0,3,0,4,0,2] [] [] t28121 = true := by
  dsimp only [t28121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54664_ok,t54665_ok,t54666_ok,t54667_ok,t54668_ok]
  decide +kernel
def t28120 : CertTree := (.branch false t54659 [(3,t54660),(4,t54661),(6,t54662),(8,t54663)])
theorem t28120_ok : checkTreeNode 11 72 8 [1,5,7,0,0,3,0,4,0,2] [] [] t28120 = true := by
  dsimp only [t28120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54659_ok,t54660_ok,t54661_ok,t54662_ok,t54663_ok]
  decide +kernel
def t28119 : CertTree := (.dual 4 [(1,p 0x1529282241cc34d24318818c2)] [])
theorem t28119_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,0,4,0,2] [7] [] t28119 = true := by
  decide +kernel
def t28118 : CertTree := (.branch false t54654 [(1,t54655),(3,t54656),(4,t54657),(8,t54658)])
theorem t28118_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,4,5,0,2] [] [] t28118 = true := by
  dsimp only [t28118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54654_ok,t54655_ok,t54656_ok,t54657_ok,t54658_ok]
  decide +kernel
def t28117 : CertTree := (.advance 4 6 t54653)
theorem t28117_ok : checkTreeNode 11 72 8 [1,0,6,0,5,3,4,0,0,2] [] [] t28117 = true := by
  dsimp only [t28117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54653_ok]
  decide +kernel
def t28116 : CertTree := (.advance 8 10 t54652)
theorem t28116_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,4,0,6,2] [] [] t28116 = true := by
  dsimp only [t28116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54652_ok]
  decide +kernel
def t28115 : CertTree := (.branch false t54647 [(1,t54648),(2,t54649),(4,t54650),(8,t54651)])
theorem t28115_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,4,6,0,2] [] [] t28115 = true := by
  dsimp only [t28115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54647_ok,t54648_ok,t54649_ok,t54650_ok,t54651_ok]
  decide +kernel
def t28114 : CertTree := (.branch false t54642 [(1,t54643),(4,t54644),(7,t54645),(8,t54646)])
theorem t28114_ok : checkTreeNode 11 72 8 [1,0,6,5,0,3,4,0,0,2] [] [] t28114 = true := by
  dsimp only [t28114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54642_ok,t54643_ok,t54644_ok,t54645_ok,t54646_ok]
  decide +kernel
def t28113 : CertTree := (.advance 8 10 t54641)
theorem t28113_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,4,0,6,2] [] [] t28113 = true := by
  dsimp only [t28113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54641_ok]
  decide +kernel
def t28112 : CertTree := (.branch false t54636 [(1,t54637),(3,t54638),(4,t54639),(8,t54640)])
theorem t28112_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,4,6,0,2] [] [] t28112 = true := by
  dsimp only [t28112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54636_ok,t54637_ok,t54638_ok,t54639_ok,t54640_ok]
  decide +kernel
def t28111 : CertTree := (.branch false t54631 [(1,t54632),(3,t54633),(7,t54634),(8,t54635)])
theorem t28111_ok : checkTreeNode 11 72 8 [1,0,5,0,6,3,4,0,0,2] [] [] t28111 = true := by
  dsimp only [t28111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54631_ok,t54632_ok,t54633_ok,t54634_ok,t54635_ok]
  decide +kernel
def t28110 : CertTree := (.branch false t54626 [(1,t54627),(4,t54628),(7,t54629),(8,t54630)])
theorem t28110_ok : checkTreeNode 11 72 8 [1,0,5,6,0,3,4,0,0,2] [] [] t28110 = true := by
  dsimp only [t28110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54626_ok,t54627_ok,t54628_ok,t54629_ok,t54630_ok]
  decide +kernel
def t11696 : CertTree := (.branch false t28119 [(2,t28120),(3,t28121),(4,t28122),(6,t28123),(8,t28124)])
theorem t11696_ok : checkTreeNode 11 72 7 [1,5,0,0,0,3,0,4,0,2] [] [] t11696 = true := by
  dsimp only [t11696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28119_ok,t28120_ok,t28121_ok,t28122_ok,t28123_ok,t28124_ok]
  decide +kernel
def t11695 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t11695_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,4,5,6,2] [] [] t11695 = true := by
  decide +kernel
def t11694 : CertTree := (.conflictDup 4 6 6 8)
theorem t11694_ok : checkTreeNode 11 72 7 [1,0,0,0,6,3,4,5,0,2] [] [] t11694 = true := by
  decide +kernel
def t11693 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t11693_ok : checkTreeNode 11 72 7 [1,0,0,6,0,3,4,5,0,2] [] [] t11693 = true := by
  decide +kernel
def t11692 : CertTree := (.advance 5 7 t28118)
theorem t11692_ok : checkTreeNode 11 72 7 [1,0,6,0,0,3,4,5,0,2] [] [] t11692 = true := by
  dsimp only [t11692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28118_ok]
  decide +kernel
def t11691 : CertTree := (.conflictDup 0 2 5 7)
theorem t11691_ok : checkTreeNode 11 72 7 [1,6,0,0,0,3,4,5,0,2] [] [] t11691 = true := by
  decide +kernel
def t11690 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e6962882),(2,p 0xa94940a49c79a5922082),(2,p 0x54a4a069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t11690_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,4,5,0,2] [6] [] t11690 = true := by
  decide +kernel
def t11689 : CertTree := (.conflictDup 4 6 8 10)
theorem t11689_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,4,0,6,2] [] [] t11689 = true := by
  decide +kernel
def t11688 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11688_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,4,6,0,2] [] [] t11688 = true := by
  decide +kernel
def t11687 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11687_ok : checkTreeNode 11 72 7 [1,0,0,6,5,3,4,0,0,2] [] [] t11687 = true := by
  decide +kernel
def t11686 : CertTree := (.advance 5 7 t28117)
theorem t11686_ok : checkTreeNode 11 72 7 [1,0,6,0,5,3,4,0,0,2] [] [] t11686 = true := by
  dsimp only [t11686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28117_ok]
  decide +kernel
def t11685 : CertTree := (.conflictDup 0 2 5 7)
theorem t11685_ok : checkTreeNode 11 72 7 [1,6,0,0,5,3,4,0,0,2] [] [] t11685 = true := by
  decide +kernel
def t11684 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t11684_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,4,0,0,2] [6] [] t11684 = true := by
  decide +kernel
def t11683 : CertTree := (.advance 5 7 t28116)
theorem t11683_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,4,0,6,2] [] [] t11683 = true := by
  dsimp only [t11683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28116_ok]
  decide +kernel
def t11682 : CertTree := (.advance 5 7 t28115)
theorem t11682_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,4,6,0,2] [] [] t11682 = true := by
  dsimp only [t11682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28115_ok]
  decide +kernel
def t11681 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11681_ok : checkTreeNode 11 72 7 [1,0,0,5,6,3,4,0,0,2] [] [] t11681 = true := by
  decide +kernel
def t11680 : CertTree := (.advance 5 7 t28114)
theorem t11680_ok : checkTreeNode 11 72 7 [1,0,6,5,0,3,4,0,0,2] [] [] t11680 = true := by
  dsimp only [t11680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28114_ok]
  decide +kernel
def t11679 : CertTree := (.conflictDup 0 2 5 7)
theorem t11679_ok : checkTreeNode 11 72 7 [1,6,0,5,0,3,4,0,0,2] [] [] t11679 = true := by
  decide +kernel
def t11678 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t11678_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,4,0,0,2] [6] [] t11678 = true := by
  decide +kernel
def t11677 : CertTree := (.advance 5 7 t28113)
theorem t11677_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,4,0,6,2] [] [] t11677 = true := by
  dsimp only [t11677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28113_ok]
  decide +kernel
def t11676 : CertTree := (.advance 5 7 t28112)
theorem t11676_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,4,6,0,2] [] [] t11676 = true := by
  dsimp only [t11676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28112_ok]
  decide +kernel
def t11675 : CertTree := (.advance 5 7 t28111)
theorem t11675_ok : checkTreeNode 11 72 7 [1,0,5,0,6,3,4,0,0,2] [] [] t11675 = true := by
  dsimp only [t11675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28111_ok]
  decide +kernel
def t11674 : CertTree := (.advance 5 7 t28110)
theorem t11674_ok : checkTreeNode 11 72 7 [1,0,5,6,0,3,4,0,0,2] [] [] t11674 = true := by
  dsimp only [t11674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28110_ok]
  decide +kernel
def t11673 : CertTree := (.conflictDup 0 2 5 7)
theorem t11673_ok : checkTreeNode 11 72 7 [1,6,5,0,0,3,4,0,0,2] [] [] t11673 = true := by
  decide +kernel
def t11672 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t11672_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,4,0,0,2] [6] [] t11672 = true := by
  decide +kernel
def t3697 : CertTree := (.advance 0 2 t11696)
theorem t3697_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,0,4,0,2] [] [] t3697 = true := by
  dsimp only [t3697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11696_ok]
  decide +kernel
def t3696 : CertTree := (.dual 4 [(1,p 0x2a525044839869a48e1882)] [])
theorem t3696_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,4,0,2] [5] [] t3696 = true := by
  decide +kernel
def t3695 : CertTree := (.conflictDup 5 7 8 10)
theorem t3695_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,4,0,5,2] [] [] t3695 = true := by
  decide +kernel
def t3694 : CertTree := (.branch false t11690 [(1,t11691),(2,t11692),(3,t11693),(4,t11694),(8,t11695)])
theorem t3694_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,4,5,0,2] [] [] t3694 = true := by
  dsimp only [t3694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11690_ok,t11691_ok,t11692_ok,t11693_ok,t11694_ok,t11695_ok]
  decide +kernel
def t3693 : CertTree := (.branch false t11684 [(1,t11685),(2,t11686),(3,t11687),(7,t11688),(8,t11689)])
theorem t3693_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,4,0,0,2] [] [] t3693 = true := by
  dsimp only [t3693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11684_ok,t11685_ok,t11686_ok,t11687_ok,t11688_ok,t11689_ok]
  decide +kernel
def t3692 : CertTree := (.branch false t11678 [(1,t11679),(2,t11680),(4,t11681),(7,t11682),(8,t11683)])
theorem t3692_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,4,0,0,2] [] [] t3692 = true := by
  dsimp only [t3692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11678_ok,t11679_ok,t11680_ok,t11681_ok,t11682_ok,t11683_ok]
  decide +kernel
def t3691 : CertTree := (.branch false t11672 [(1,t11673),(3,t11674),(4,t11675),(7,t11676),(8,t11677)])
theorem t3691_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,4,0,0,2] [] [] t3691 = true := by
  dsimp only [t3691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11672_ok,t11673_ok,t11674_ok,t11675_ok,t11676_ok,t11677_ok]
  decide +kernel
end Pure11L72
