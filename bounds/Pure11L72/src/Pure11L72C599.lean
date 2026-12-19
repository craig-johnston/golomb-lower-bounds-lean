import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230281 : CertTree := (.conflictDup 0 3 6 9)
theorem t230281_ok : checkTreeNode 11 72 18 [2,4,17,13,1,8,11,5,7,3] [] [] t230281 = true := by
  decide +kernel
def t230280 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230280_ok : checkTreeNode 11 72 18 [2,4,0,13,1,8,11,5,7,3] [17] [] t230280 = true := by
  decide +kernel
def t230279 : CertTree := (.conflictDup 2 5 6 10)
theorem t230279_ok : checkTreeNode 11 72 18 [2,4,17,8,1,13,11,5,7,3] [] [] t230279 = true := by
  decide +kernel
def t230278 : CertTree := (.dual 1 [] [])
theorem t230278_ok : checkTreeNode 11 72 18 [2,4,0,8,1,13,11,5,7,3] [17] [] t230278 = true := by
  decide +kernel
def t230277 : CertTree := (.conflictDup 0 3 6 10)
theorem t230277_ok : checkTreeNode 11 72 18 [2,4,17,9,1,14,7,5,8,3] [] [] t230277 = true := by
  decide +kernel
def t230276 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t230276_ok : checkTreeNode 11 72 18 [2,4,0,9,1,14,7,5,8,3] [17] [] t230276 = true := by
  decide +kernel
def t229751 : CertTree := (.branch false t230280 [(2,t230281)])
theorem t229751_ok : checkTreeNode 11 72 17 [2,4,0,13,1,8,11,5,7,3] [] [] t229751 = true := by
  dsimp only [t229751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230280_ok,t230281_ok]
  decide +kernel
def t229750 : CertTree := (.branch false t230278 [(2,t230279)])
theorem t229750_ok : checkTreeNode 11 72 17 [2,4,0,8,1,13,11,5,7,3] [] [] t229750 = true := by
  dsimp only [t229750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230278_ok,t230279_ok]
  decide +kernel
def t229749 : CertTree := (.branch false t230276 [(2,t230277)])
theorem t229749_ok : checkTreeNode 11 72 17 [2,4,0,9,1,14,7,5,8,3] [] [] t229749 = true := by
  dsimp only [t229749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230276_ok,t230277_ok]
  decide +kernel
def t229748 : CertTree := (.conflictDup 1 4 6 10)
theorem t229748_ok : checkTreeNode 11 72 17 [2,4,16,7,1,11,9,5,10,3] [] [] t229748 = true := by
  decide +kernel
def t229747 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229747_ok : checkTreeNode 11 72 17 [2,4,0,7,1,11,9,5,10,3] [16] [] t229747 = true := by
  decide +kernel
def t228316 : CertTree := (.advance 6 8 t229751)
theorem t228316_ok : checkTreeNode 11 72 16 [2,4,0,13,1,8,11,5,7,3] [] [] t228316 = true := by
  dsimp only [t228316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229751_ok]
  decide +kernel
def t228315 : CertTree := (.advance 6 8 t229750)
theorem t228315_ok : checkTreeNode 11 72 16 [2,4,0,8,1,13,11,5,7,3] [] [] t228315 = true := by
  dsimp only [t228315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229750_ok]
  decide +kernel
def t228314 : CertTree := (.advance 7 10 t229749)
theorem t228314_ok : checkTreeNode 11 72 16 [2,4,0,9,1,14,7,5,8,3] [] [] t228314 = true := by
  dsimp only [t228314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229749_ok]
  decide +kernel
def t228313 : CertTree := (.branch false t229747 [(2,t229748)])
theorem t228313_ok : checkTreeNode 11 72 16 [2,4,0,7,1,11,9,5,10,3] [] [] t228313 = true := by
  dsimp only [t228313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229747_ok,t229748_ok]
  decide +kernel
def t225426 : CertTree := (.advance 7 10 t228316)
theorem t225426_ok : checkTreeNode 11 72 15 [2,4,0,13,1,8,11,5,7,3] [] [] t225426 = true := by
  dsimp only [t225426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228316_ok]
  decide +kernel
def t225425 : CertTree := (.advance 7 10 t228315)
theorem t225425_ok : checkTreeNode 11 72 15 [2,4,0,8,1,13,11,5,7,3] [] [] t225425 = true := by
  dsimp only [t225425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228315_ok]
  decide +kernel
def t225424 : CertTree := (.advance 4 6 t228314)
theorem t225424_ok : checkTreeNode 11 72 15 [2,4,0,9,1,14,7,5,8,3] [] [] t225424 = true := by
  dsimp only [t225424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228314_ok]
  decide +kernel
def t225423 : CertTree := (.conflictDup 2 4 6 10)
theorem t225423_ok : checkTreeNode 11 72 15 [2,4,14,9,1,0,7,5,8,3] [] [] t225423 = true := by
  decide +kernel
def t225422 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225422_ok : checkTreeNode 11 72 15 [2,4,0,9,1,0,7,5,8,3] [14] [] t225422 = true := by
  decide +kernel
def t225421 : CertTree := (.advance 7 9 t228313)
theorem t225421_ok : checkTreeNode 11 72 15 [2,4,0,7,1,11,9,5,10,3] [] [] t225421 = true := by
  dsimp only [t225421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228313_ok]
  decide +kernel
def t225420 : CertTree := (.conflictDup 0 4 7 10)
theorem t225420_ok : checkTreeNode 11 72 15 [2,4,13,7,1,10,5,14,9,3] [] [] t225420 = true := by
  decide +kernel
def t225419 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225419_ok : checkTreeNode 11 72 15 [2,4,13,7,1,10,5,0,9,3] [14] [] t225419 = true := by
  decide +kernel
def t219447 : CertTree := (.advance 3 5 t225426)
theorem t219447_ok : checkTreeNode 11 72 14 [2,4,0,13,1,8,11,5,7,3] [] [] t219447 = true := by
  dsimp only [t219447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225426_ok]
  decide +kernel
def t219446 : CertTree := (.conflictDup 0 3 5 7)
theorem t219446_ok : checkTreeNode 11 72 14 [2,4,13,0,1,8,11,5,7,3] [] [] t219446 = true := by
  decide +kernel
def t219445 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219445_ok : checkTreeNode 11 72 14 [2,4,0,0,1,8,11,5,7,3] [13] [] t219445 = true := by
  decide +kernel
def t219444 : CertTree := (.advance 4 6 t225425)
theorem t219444_ok : checkTreeNode 11 72 14 [2,4,0,8,1,13,11,5,7,3] [] [] t219444 = true := by
  dsimp only [t219444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225425_ok]
  decide +kernel
def t219443 : CertTree := (.conflictDup 1 5 6 10)
theorem t219443_ok : checkTreeNode 11 72 14 [2,4,13,8,1,0,11,5,7,3] [] [] t219443 = true := by
  decide +kernel
def t219442 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219442_ok : checkTreeNode 11 72 14 [2,4,0,8,1,0,11,5,7,3] [13] [] t219442 = true := by
  decide +kernel
def t219441 : CertTree := (.branch false t225422 [(2,t225423),(5,t225424)])
theorem t219441_ok : checkTreeNode 11 72 14 [2,4,0,9,1,0,7,5,8,3] [] [] t219441 = true := by
  dsimp only [t219441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225422_ok,t225423_ok,t225424_ok]
  decide +kernel
def t219440 : CertTree := (.conflictDup 4 7 7 9)
theorem t219440_ok : checkTreeNode 11 72 14 [2,4,0,8,1,10,7,5,13,3] [] [] t219440 = true := by
  decide +kernel
def t219439 : CertTree := (.conflictDup 2 5 5 8)
theorem t219439_ok : checkTreeNode 11 72 14 [2,4,13,8,1,10,7,5,0,3] [] [] t219439 = true := by
  decide +kernel
def t219438 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t219438_ok : checkTreeNode 11 72 14 [2,4,0,8,1,10,7,5,0,3] [13] [] t219438 = true := by
  decide +kernel
def t219437 : CertTree := (.conflictDup 3 6 6 8)
theorem t219437_ok : checkTreeNode 11 72 14 [2,4,0,10,1,7,13,5,9,3] [] [] t219437 = true := by
  decide +kernel
def t219436 : CertTree := (.conflictDup 1 3 7 10)
theorem t219436_ok : checkTreeNode 11 72 14 [2,4,13,10,1,7,0,5,9,3] [] [] t219436 = true := by
  decide +kernel
def t219435 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t219435_ok : checkTreeNode 11 72 14 [2,4,0,10,1,7,0,5,9,3] [13] [] t219435 = true := by
  decide +kernel
def t219434 : CertTree := (.conflictDup 3 6 6 8)
theorem t219434_ok : checkTreeNode 11 72 14 [2,4,0,7,1,10,13,5,9,3] [] [] t219434 = true := by
  decide +kernel
def t219433 : CertTree := (.conflictDup 1 3 7 10)
theorem t219433_ok : checkTreeNode 11 72 14 [2,4,13,7,1,10,0,5,9,3] [] [] t219433 = true := by
  decide +kernel
def t219432 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t219432_ok : checkTreeNode 11 72 14 [2,4,0,7,1,10,0,5,9,3] [13] [] t219432 = true := by
  decide +kernel
def t219431 : CertTree := (.advance 6 8 t225421)
theorem t219431_ok : checkTreeNode 11 72 14 [2,4,0,7,1,11,9,5,10,3] [] [] t219431 = true := by
  dsimp only [t219431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225421_ok]
  decide +kernel
def t219430 : CertTree := (.conflictDup 3 6 7 9)
theorem t219430_ok : checkTreeNode 11 72 14 [2,4,0,8,1,11,5,13,7,3] [] [] t219430 = true := by
  decide +kernel
def t219429 : CertTree := (.conflictDup 1 3 4 7)
theorem t219429_ok : checkTreeNode 11 72 14 [2,4,13,8,1,11,5,0,7,3] [] [] t219429 = true := by
  decide +kernel
def t219428 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219428_ok : checkTreeNode 11 72 14 [2,4,0,8,1,11,5,0,7,3] [13] [] t219428 = true := by
  decide +kernel
def t219427 : CertTree := (.conflictDup 5 7 7 10)
theorem t219427_ok : checkTreeNode 11 72 14 [2,4,0,9,1,13,5,7,8,3] [] [] t219427 = true := by
  decide +kernel
def t219426 : CertTree := (.conflictDup 2 5 6 10)
theorem t219426_ok : checkTreeNode 11 72 14 [2,4,13,9,1,0,5,7,8,3] [] [] t219426 = true := by
  decide +kernel
def t219425 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219425_ok : checkTreeNode 11 72 14 [2,4,0,9,1,0,5,7,8,3] [13] [] t219425 = true := by
  decide +kernel
def t219424 : CertTree := (.conflictDup 4 7 8 10)
theorem t219424_ok : checkTreeNode 11 72 14 [2,4,0,8,1,10,5,7,13,3] [] [] t219424 = true := by
  decide +kernel
def t219423 : CertTree := (.conflictDup 2 5 5 8)
theorem t219423_ok : checkTreeNode 11 72 14 [2,4,13,8,1,10,5,7,0,3] [] [] t219423 = true := by
  decide +kernel
def t219422 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t219422_ok : checkTreeNode 11 72 14 [2,4,0,8,1,10,5,7,0,3] [13] [] t219422 = true := by
  decide +kernel
def t219421 : CertTree := (.conflictDup 3 6 6 8)
theorem t219421_ok : checkTreeNode 11 72 14 [2,4,0,7,1,10,5,13,9,3] [] [] t219421 = true := by
  decide +kernel
def t219420 : CertTree := (.branch false t225419 [(7,t225420)])
theorem t219420_ok : checkTreeNode 11 72 14 [2,4,13,7,1,10,5,0,9,3] [] [] t219420 = true := by
  dsimp only [t219420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225419_ok,t225420_ok]
  decide +kernel
def t219419 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219419_ok : checkTreeNode 11 72 14 [2,4,0,7,1,10,5,0,9,3] [13] [] t219419 = true := by
  decide +kernel
def t206173 : CertTree := (.branch false t219445 [(2,t219446),(3,t219447)])
theorem t206173_ok : checkTreeNode 11 72 13 [2,4,0,0,1,8,11,5,7,3] [] [] t206173 = true := by
  dsimp only [t206173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219445_ok,t219446_ok,t219447_ok]
  decide +kernel
def t206172 : CertTree := (.branch false t219442 [(2,t219443),(5,t219444)])
theorem t206172_ok : checkTreeNode 11 72 13 [2,4,0,8,1,0,11,5,7,3] [] [] t206172 = true := by
  dsimp only [t206172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219442_ok,t219443_ok,t219444_ok]
  decide +kernel
def t206171 : CertTree := (.advance 7 9 t219441)
theorem t206171_ok : checkTreeNode 11 72 13 [2,4,0,9,1,0,7,5,8,3] [] [] t206171 = true := by
  dsimp only [t206171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219441_ok]
  decide +kernel
def t206170 : CertTree := (.branch false t219438 [(2,t219439),(8,t219440)])
theorem t206170_ok : checkTreeNode 11 72 13 [2,4,0,8,1,10,7,5,0,3] [] [] t206170 = true := by
  dsimp only [t206170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219438_ok,t219439_ok,t219440_ok]
  decide +kernel
def t206169 : CertTree := (.branch false t219435 [(2,t219436),(6,t219437)])
theorem t206169_ok : checkTreeNode 11 72 13 [2,4,0,10,1,7,0,5,9,3] [] [] t206169 = true := by
  dsimp only [t206169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219435_ok,t219436_ok,t219437_ok]
  decide +kernel
def t206168 : CertTree := (.conflictDup 4 7 7 9)
theorem t206168_ok : checkTreeNode 11 72 13 [2,4,0,10,1,7,9,5,12,3] [] [] t206168 = true := by
  decide +kernel
def t206167 : CertTree := (.conflictDup 1 3 5 7)
theorem t206167_ok : checkTreeNode 11 72 13 [2,4,12,10,1,7,9,5,0,3] [] [] t206167 = true := by
  decide +kernel
def t206166 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206166_ok : checkTreeNode 11 72 13 [2,4,0,10,1,7,9,5,0,3] [12] [] t206166 = true := by
  decide +kernel
def t206165 : CertTree := (.conflictDup 5 7 7 10)
theorem t206165_ok : checkTreeNode 11 72 13 [2,4,0,9,1,7,12,5,11,3] [] [] t206165 = true := by
  decide +kernel
def t206164 : CertTree := (.conflictDup 1 3 7 9)
theorem t206164_ok : checkTreeNode 11 72 13 [2,4,12,9,1,7,0,5,11,3] [] [] t206164 = true := by
  decide +kernel
def t206163 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t206163_ok : checkTreeNode 11 72 13 [2,4,0,9,1,7,0,5,11,3] [12] [] t206163 = true := by
  decide +kernel
def t206162 : CertTree := (.conflictDup 3 6 7 9)
theorem t206162_ok : checkTreeNode 11 72 13 [2,4,0,9,1,7,11,5,12,3] [] [] t206162 = true := by
  decide +kernel
def t206161 : CertTree := (.conflictDup 1 3 6 8)
theorem t206161_ok : checkTreeNode 11 72 13 [2,4,12,9,1,7,11,5,0,3] [] [] t206161 = true := by
  decide +kernel
def t206160 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206160_ok : checkTreeNode 11 72 13 [2,4,0,9,1,7,11,5,0,3] [12] [] t206160 = true := by
  decide +kernel
def t206159 : CertTree := (.branch false t219432 [(2,t219433),(6,t219434)])
theorem t206159_ok : checkTreeNode 11 72 13 [2,4,0,7,1,10,0,5,9,3] [] [] t206159 = true := by
  dsimp only [t206159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219432_ok,t219433_ok,t219434_ok]
  decide +kernel
def t206158 : CertTree := (.advance 8 10 t219431)
theorem t206158_ok : checkTreeNode 11 72 13 [2,4,0,7,1,11,9,5,10,3] [] [] t206158 = true := by
  dsimp only [t206158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219431_ok]
  decide +kernel
def t206157 : CertTree := (.conflictDup 4 7 7 10)
theorem t206157_ok : checkTreeNode 11 72 13 [2,4,0,7,1,10,9,5,12,3] [] [] t206157 = true := by
  decide +kernel
def t206156 : CertTree := (.conflictDup 1 5 5 8)
theorem t206156_ok : checkTreeNode 11 72 13 [2,4,12,7,1,10,9,5,0,3] [] [] t206156 = true := by
  decide +kernel
def t206155 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206155_ok : checkTreeNode 11 72 13 [2,4,0,7,1,10,9,5,0,3] [12] [] t206155 = true := by
  decide +kernel
def t206154 : CertTree := (.conflictDup 3 6 6 8)
theorem t206154_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,12,5,11,3] [] [] t206154 = true := by
  decide +kernel
def t206153 : CertTree := (.conflictDup 2 4 7 10)
theorem t206153_ok : checkTreeNode 11 72 13 [2,4,12,7,1,9,0,5,11,3] [] [] t206153 = true := by
  decide +kernel
def t206152 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t206152_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,0,5,11,3] [12] [] t206152 = true := by
  decide +kernel
def t206151 : CertTree := (.conflictDup 5 7 7 10)
theorem t206151_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,11,5,12,3] [] [] t206151 = true := by
  decide +kernel
def t206150 : CertTree := (.conflictDup 1 3 6 8)
theorem t206150_ok : checkTreeNode 11 72 13 [2,4,12,7,1,9,11,5,0,3] [] [] t206150 = true := by
  decide +kernel
def t206149 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206149_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,11,5,0,3] [12] [] t206149 = true := by
  decide +kernel
def t206148 : CertTree := (.conflictDup 6 8 8 10)
theorem t206148_ok : checkTreeNode 11 72 13 [2,4,7,0,1,8,10,5,12,3] [] [] t206148 = true := by
  decide +kernel
def t206147 : CertTree := (.conflictDup 1 4 5 8)
theorem t206147_ok : checkTreeNode 11 72 13 [2,4,7,12,1,8,10,5,0,3] [] [] t206147 = true := by
  decide +kernel
def t206146 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206146_ok : checkTreeNode 11 72 13 [2,4,7,0,1,8,10,5,0,3] [12] [] t206146 = true := by
  decide +kernel
def t206145 : CertTree := (.conflictDup 3 6 7 10)
theorem t206145_ok : checkTreeNode 11 72 13 [2,4,0,12,1,8,5,11,7,3] [] [] t206145 = true := by
  decide +kernel
def t206144 : CertTree := (.conflictDup 0 3 7 9)
theorem t206144_ok : checkTreeNode 11 72 13 [2,4,12,0,1,8,5,11,7,3] [] [] t206144 = true := by
  decide +kernel
def t206143 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206143_ok : checkTreeNode 11 72 13 [2,4,0,0,1,8,5,11,7,3] [12] [] t206143 = true := by
  decide +kernel
def t206142 : CertTree := (.conflictDup 0 3 6 8)
theorem t206142_ok : checkTreeNode 11 72 13 [2,4,11,0,1,8,5,12,7,3] [] [] t206142 = true := by
  decide +kernel
def t206141 : CertTree := (.conflictDup 3 5 5 7)
theorem t206141_ok : checkTreeNode 11 72 13 [2,4,11,12,1,8,5,0,7,3] [] [] t206141 = true := by
  decide +kernel
def t206140 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t206140_ok : checkTreeNode 11 72 13 [2,4,11,0,1,8,5,0,7,3] [12] [] t206140 = true := by
  decide +kernel
def t206139 : CertTree := (.conflictDup 3 6 7 10)
theorem t206139_ok : checkTreeNode 11 72 13 [2,4,0,8,1,12,5,11,7,3] [] [] t206139 = true := by
  decide +kernel
def t206138 : CertTree := (.conflictDup 2 5 7 10)
theorem t206138_ok : checkTreeNode 11 72 13 [2,4,12,8,1,0,5,11,7,3] [] [] t206138 = true := by
  decide +kernel
def t206137 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t206137_ok : checkTreeNode 11 72 13 [2,4,0,8,1,0,5,11,7,3] [12] [] t206137 = true := by
  decide +kernel
def t206136 : CertTree := (.branch false t219428 [(2,t219429),(7,t219430)])
theorem t206136_ok : checkTreeNode 11 72 13 [2,4,0,8,1,11,5,0,7,3] [] [] t206136 = true := by
  dsimp only [t206136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219428_ok,t219429_ok,t219430_ok]
  decide +kernel
def t206135 : CertTree := (.conflictDup 2 4 7 9)
theorem t206135_ok : checkTreeNode 11 72 13 [2,4,11,8,1,0,5,12,7,3] [] [] t206135 = true := by
  decide +kernel
def t206134 : CertTree := (.conflictDup 0 3 5 7)
theorem t206134_ok : checkTreeNode 11 72 13 [2,4,11,8,1,12,5,0,7,3] [] [] t206134 = true := by
  decide +kernel
def t206133 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206133_ok : checkTreeNode 11 72 13 [2,4,11,8,1,0,5,0,7,3] [12] [] t206133 = true := by
  decide +kernel
def t206132 : CertTree := (.branch false t219425 [(2,t219426),(5,t219427)])
theorem t206132_ok : checkTreeNode 11 72 13 [2,4,0,9,1,0,5,7,8,3] [] [] t206132 = true := by
  dsimp only [t206132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219425_ok,t219426_ok,t219427_ok]
  decide +kernel
def t206131 : CertTree := (.branch false t219422 [(2,t219423),(8,t219424)])
theorem t206131_ok : checkTreeNode 11 72 13 [2,4,0,8,1,10,5,7,0,3] [] [] t206131 = true := by
  dsimp only [t206131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219422_ok,t219423_ok,t219424_ok]
  decide +kernel
def t206130 : CertTree := (.branch false t219419 [(2,t219420),(7,t219421)])
theorem t206130_ok : checkTreeNode 11 72 13 [2,4,0,7,1,10,5,0,9,3] [] [] t206130 = true := by
  dsimp only [t206130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219419_ok,t219420_ok,t219421_ok]
  decide +kernel
def t206129 : CertTree := (.conflictDup 5 7 8 10)
theorem t206129_ok : checkTreeNode 11 72 13 [2,4,0,7,1,10,5,9,12,3] [] [] t206129 = true := by
  decide +kernel
def t206128 : CertTree := (.conflictDup 1 5 5 8)
theorem t206128_ok : checkTreeNode 11 72 13 [2,4,12,7,1,10,5,9,0,3] [] [] t206128 = true := by
  decide +kernel
def t206127 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206127_ok : checkTreeNode 11 72 13 [2,4,0,7,1,10,5,9,0,3] [12] [] t206127 = true := by
  decide +kernel
def t206126 : CertTree := (.conflictDup 4 7 8 10)
theorem t206126_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,5,11,12,3] [] [] t206126 = true := by
  decide +kernel
def t206125 : CertTree := (.conflictDup 1 3 6 8)
theorem t206125_ok : checkTreeNode 11 72 13 [2,4,12,7,1,9,5,11,0,3] [] [] t206125 = true := by
  decide +kernel
def t206124 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206124_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,5,11,0,3] [12] [] t206124 = true := by
  decide +kernel
def t181400 : CertTree := (.advance 7 9 t206173)
theorem t181400_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,11,5,7,3] [] [] t181400 = true := by
  dsimp only [t181400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206173_ok]
  decide +kernel
def t181399 : CertTree := (.conflictDup 3 5 7 9)
theorem t181399_ok : checkTreeNode 11 72 12 [2,4,0,11,1,8,0,5,7,3] [] [] t181399 = true := by
  decide +kernel
def t181398 : CertTree := (.conflictDup 1 3 7 10)
theorem t181398_ok : checkTreeNode 11 72 12 [2,4,11,0,1,8,0,5,7,3] [] [] t181398 = true := by
  decide +kernel
def t181397 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t181397_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,0,5,7,3] [11] [] t181397 = true := by
  decide +kernel
def t181396 : CertTree := (.advance 7 9 t206172)
theorem t181396_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,11,5,7,3] [] [] t181396 = true := by
  dsimp only [t181396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206172_ok]
  decide +kernel
def t181395 : CertTree := (.conflictDup 4 6 7 9)
theorem t181395_ok : checkTreeNode 11 72 12 [2,4,0,8,1,11,0,5,7,3] [] [] t181395 = true := by
  decide +kernel
def t181394 : CertTree := (.conflictDup 1 3 7 10)
theorem t181394_ok : checkTreeNode 11 72 12 [2,4,11,8,1,0,0,5,7,3] [] [] t181394 = true := by
  decide +kernel
def t181393 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t181393_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,0,5,7,3] [11] [] t181393 = true := by
  decide +kernel
def t181392 : CertTree := (.advance 6 8 t206171)
theorem t181392_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,7,5,8,3] [] [] t181392 = true := by
  dsimp only [t181392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206171_ok]
  decide +kernel
def t181391 : CertTree := (.conflictDup 5 7 7 10)
theorem t181391_ok : checkTreeNode 11 72 12 [2,4,0,8,1,11,7,5,10,3] [] [] t181391 = true := by
  decide +kernel
def t181390 : CertTree := (.conflictDup 1 3 7 9)
theorem t181390_ok : checkTreeNode 11 72 12 [2,4,11,8,1,0,7,5,10,3] [] [] t181390 = true := by
  decide +kernel
def t181389 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t181389_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,7,5,10,3] [11] [] t181389 = true := by
  decide +kernel
def t181388 : CertTree := (.advance 6 8 t206170)
theorem t181388_ok : checkTreeNode 11 72 12 [2,4,0,8,1,10,7,5,0,3] [] [] t181388 = true := by
  dsimp only [t181388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206170_ok]
  decide +kernel
def t181387 : CertTree := (.advance 8 10 t206169)
theorem t181387_ok : checkTreeNode 11 72 12 [2,4,0,10,1,7,0,5,9,3] [] [] t181387 = true := by
  dsimp only [t181387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206169_ok]
  decide +kernel
def t181386 : CertTree := (.branch false t206166 [(2,t206167),(8,t206168)])
theorem t181386_ok : checkTreeNode 11 72 12 [2,4,0,10,1,7,9,5,0,3] [] [] t181386 = true := by
  dsimp only [t181386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206166_ok,t206167_ok,t206168_ok]
  decide +kernel
def t181385 : CertTree := (.branch false t206163 [(2,t206164),(6,t206165)])
theorem t181385_ok : checkTreeNode 11 72 12 [2,4,0,9,1,7,0,5,11,3] [] [] t181385 = true := by
  dsimp only [t181385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206163_ok,t206164_ok,t206165_ok]
  decide +kernel
def t181384 : CertTree := (.branch false t206160 [(2,t206161),(8,t206162)])
theorem t181384_ok : checkTreeNode 11 72 12 [2,4,0,9,1,7,11,5,0,3] [] [] t181384 = true := by
  dsimp only [t181384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206160_ok,t206161_ok,t206162_ok]
  decide +kernel
def t181383 : CertTree := (.conflictDup 0 3 3 6)
theorem t181383_ok : checkTreeNode 11 72 12 [2,4,11,9,1,7,0,5,0,3] [] [] t181383 = true := by
  decide +kernel
def t181382 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t181382_ok : checkTreeNode 11 72 12 [2,4,0,9,1,7,0,5,0,3] [11] [] t181382 = true := by
  decide +kernel
def t181381 : CertTree := (.conflictDup 4 6 8 10)
theorem t181381_ok : checkTreeNode 11 72 12 [2,4,0,7,1,11,10,5,9,3] [] [] t181381 = true := by
  decide +kernel
def t181380 : CertTree := (.conflictDup 0 3 7 10)
theorem t181380_ok : checkTreeNode 11 72 12 [2,4,11,7,1,0,10,5,9,3] [] [] t181380 = true := by
  decide +kernel
def t181379 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t181379_ok : checkTreeNode 11 72 12 [2,4,0,7,1,0,10,5,9,3] [11] [] t181379 = true := by
  decide +kernel
def t181378 : CertTree := (.advance 8 10 t206159)
theorem t181378_ok : checkTreeNode 11 72 12 [2,4,0,7,1,10,0,5,9,3] [] [] t181378 = true := by
  dsimp only [t181378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206159_ok]
  decide +kernel
def t181377 : CertTree := (.advance 4 6 t206158)
theorem t181377_ok : checkTreeNode 11 72 12 [2,4,0,7,1,11,9,5,10,3] [] [] t181377 = true := by
  dsimp only [t181377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206158_ok]
  decide +kernel
def t181376 : CertTree := (.conflictDup 2 4 7 10)
theorem t181376_ok : checkTreeNode 11 72 12 [2,4,11,7,1,0,9,5,10,3] [] [] t181376 = true := by
  decide +kernel
def t181375 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t181375_ok : checkTreeNode 11 72 12 [2,4,0,7,1,0,9,5,10,3] [11] [] t181375 = true := by
  decide +kernel
def t181374 : CertTree := (.branch false t206155 [(2,t206156),(8,t206157)])
theorem t181374_ok : checkTreeNode 11 72 12 [2,4,0,7,1,10,9,5,0,3] [] [] t181374 = true := by
  dsimp only [t181374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206155_ok,t206156_ok,t206157_ok]
  decide +kernel
def t181373 : CertTree := (.branch false t206152 [(2,t206153),(6,t206154)])
theorem t181373_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,0,5,11,3] [] [] t181373 = true := by
  dsimp only [t181373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206152_ok,t206153_ok,t206154_ok]
  decide +kernel
def t181372 : CertTree := (.branch false t206149 [(2,t206150),(8,t206151)])
theorem t181372_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,11,5,0,3] [] [] t181372 = true := by
  dsimp only [t181372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206149_ok,t206150_ok,t206151_ok]
  decide +kernel
def t181371 : CertTree := (.conflictDup 0 3 3 6)
theorem t181371_ok : checkTreeNode 11 72 12 [2,4,11,7,1,9,0,5,0,3] [] [] t181371 = true := by
  decide +kernel
def t181370 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t181370_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,0,5,0,3] [11] [] t181370 = true := by
  decide +kernel
def t181369 : CertTree := (.branch false t206146 [(3,t206147),(8,t206148)])
theorem t181369_ok : checkTreeNode 11 72 12 [2,4,7,0,1,8,10,5,0,3] [] [] t181369 = true := by
  dsimp only [t181369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206146_ok,t206147_ok,t206148_ok]
  decide +kernel
def t181368 : CertTree := (.branch false t206143 [(2,t206144),(3,t206145)])
theorem t181368_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,5,11,7,3] [] [] t181368 = true := by
  dsimp only [t181368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206143_ok,t206144_ok,t206145_ok]
  decide +kernel
def t181367 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t181367_ok : checkTreeNode 11 72 12 [2,4,0,11,1,8,5,0,7,3] [] [] t181367 = true := by
  decide +kernel
def t181366 : CertTree := (.branch false t206140 [(3,t206141),(7,t206142)])
theorem t181366_ok : checkTreeNode 11 72 12 [2,4,11,0,1,8,5,0,7,3] [] [] t181366 = true := by
  dsimp only [t181366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206140_ok,t206141_ok,t206142_ok]
  decide +kernel
def t181365 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t181365_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,5,0,7,3] [11] [] t181365 = true := by
  decide +kernel
def t181364 : CertTree := (.branch false t206137 [(2,t206138),(5,t206139)])
theorem t181364_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,5,11,7,3] [] [] t181364 = true := by
  dsimp only [t181364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206137_ok,t206138_ok,t206139_ok]
  decide +kernel
def t181363 : CertTree := (.advance 4 6 t206136)
theorem t181363_ok : checkTreeNode 11 72 12 [2,4,0,8,1,11,5,0,7,3] [] [] t181363 = true := by
  dsimp only [t181363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206136_ok]
  decide +kernel
def t181362 : CertTree := (.branch false t206133 [(5,t206134),(7,t206135)])
theorem t181362_ok : checkTreeNode 11 72 12 [2,4,11,8,1,0,5,0,7,3] [] [] t181362 = true := by
  dsimp only [t181362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206133_ok,t206134_ok,t206135_ok]
  decide +kernel
def t181361 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181361_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,5,0,7,3] [11] [] t181361 = true := by
  decide +kernel
def t181360 : CertTree := (.advance 6 8 t206132)
theorem t181360_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,5,7,8,3] [] [] t181360 = true := by
  dsimp only [t181360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206132_ok]
  decide +kernel
def t181359 : CertTree := (.conflictDup 3 6 7 10)
theorem t181359_ok : checkTreeNode 11 72 12 [2,4,0,8,1,11,5,7,10,3] [] [] t181359 = true := by
  decide +kernel
def t181358 : CertTree := (.conflictDup 2 5 7 10)
theorem t181358_ok : checkTreeNode 11 72 12 [2,4,11,8,1,0,5,7,10,3] [] [] t181358 = true := by
  decide +kernel
def t181357 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t181357_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,5,7,10,3] [11] [] t181357 = true := by
  decide +kernel
def t181356 : CertTree := (.advance 6 8 t206131)
theorem t181356_ok : checkTreeNode 11 72 12 [2,4,0,8,1,10,5,7,0,3] [] [] t181356 = true := by
  dsimp only [t181356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206131_ok]
  decide +kernel
def t181355 : CertTree := (.conflictDup 4 6 8 10)
theorem t181355_ok : checkTreeNode 11 72 12 [2,4,0,7,1,11,5,10,9,3] [] [] t181355 = true := by
  decide +kernel
def t181354 : CertTree := (.conflictDup 1 4 7 10)
theorem t181354_ok : checkTreeNode 11 72 12 [2,4,11,7,1,0,5,10,9,3] [] [] t181354 = true := by
  decide +kernel
def t181353 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t181353_ok : checkTreeNode 11 72 12 [2,4,0,7,1,0,5,10,9,3] [11] [] t181353 = true := by
  decide +kernel
def t181352 : CertTree := (.advance 8 10 t206130)
theorem t181352_ok : checkTreeNode 11 72 12 [2,4,0,7,1,10,5,0,9,3] [] [] t181352 = true := by
  dsimp only [t181352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206130_ok]
  decide +kernel
def t181351 : CertTree := (.conflictDup 3 6 7 9)
theorem t181351_ok : checkTreeNode 11 72 12 [2,4,0,7,1,11,5,9,10,3] [] [] t181351 = true := by
  decide +kernel
def t181350 : CertTree := (.conflictDup 1 4 7 10)
theorem t181350_ok : checkTreeNode 11 72 12 [2,4,11,7,1,0,5,9,10,3] [] [] t181350 = true := by
  decide +kernel
def t181349 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t181349_ok : checkTreeNode 11 72 12 [2,4,0,7,1,0,5,9,10,3] [11] [] t181349 = true := by
  decide +kernel
def t181348 : CertTree := (.branch false t206127 [(2,t206128),(8,t206129)])
theorem t181348_ok : checkTreeNode 11 72 12 [2,4,0,7,1,10,5,9,0,3] [] [] t181348 = true := by
  dsimp only [t181348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206127_ok,t206128_ok,t206129_ok]
  decide +kernel
def t181347 : CertTree := (.conflictDup 5 7 8 10)
theorem t181347_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,5,0,11,3] [] [] t181347 = true := by
  decide +kernel
def t181346 : CertTree := (.branch false t206124 [(2,t206125),(8,t206126)])
theorem t181346_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,5,11,0,3] [] [] t181346 = true := by
  dsimp only [t181346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206124_ok,t206125_ok,t206126_ok]
  decide +kernel
def t181345 : CertTree := (.conflictDup 1 3 4 7)
theorem t181345_ok : checkTreeNode 11 72 12 [2,4,11,7,1,9,5,0,0,3] [] [] t181345 = true := by
  decide +kernel
def t181344 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t181344_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,5,0,0,3] [11] [] t181344 = true := by
  decide +kernel
def t147905 : CertTree := (.branch false t181397 [(2,t181398),(3,t181399),(6,t181400)])
theorem t147905_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,0,5,7,3] [] [] t147905 = true := by
  dsimp only [t147905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181397_ok,t181398_ok,t181399_ok,t181400_ok]
  decide +kernel
def t147904 : CertTree := (.branch false t181393 [(2,t181394),(5,t181395),(6,t181396)])
theorem t147904_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,0,5,7,3] [] [] t147904 = true := by
  dsimp only [t147904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181393_ok,t181394_ok,t181395_ok,t181396_ok]
  decide +kernel
def t147903 : CertTree := (.advance 8 10 t181392)
theorem t147903_ok : checkTreeNode 11 72 11 [2,4,0,9,1,0,7,5,8,3] [] [] t147903 = true := by
  dsimp only [t147903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181392_ok]
  decide +kernel
def t147902 : CertTree := (.conflictDup 5 7 7 9)
theorem t147902_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,7,5,10,3] [] [] t147902 = true := by
  decide +kernel
def t147901 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t147901_ok : checkTreeNode 11 72 11 [2,4,0,10,1,8,7,5,0,3] [] [] t147901 = true := by
  decide +kernel
def t147900 : CertTree := (.conflictDup 0 3 4 7)
theorem t147900_ok : checkTreeNode 11 72 11 [2,4,10,0,1,8,7,5,0,3] [] [] t147900 = true := by
  decide +kernel
def t147899 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147899_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,7,5,0,3] [10] [] t147899 = true := by
  decide +kernel
def t147898 : CertTree := (.branch false t181389 [(2,t181390),(5,t181391)])
theorem t147898_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,7,5,10,3] [] [] t147898 = true := by
  dsimp only [t147898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181389_ok,t181390_ok,t181391_ok]
  decide +kernel
def t147897 : CertTree := (.advance 4 6 t181388)
theorem t147897_ok : checkTreeNode 11 72 11 [2,4,0,8,1,10,7,5,0,3] [] [] t147897 = true := by
  dsimp only [t147897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181388_ok]
  decide +kernel
def t147896 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t147896_ok : checkTreeNode 11 72 11 [2,4,10,8,1,0,7,5,0,3] [] [] t147896 = true := by
  decide +kernel
def t147895 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147895_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,7,5,0,3] [10] [] t147895 = true := by
  decide +kernel
def t147894 : CertTree := (.conflictDup 5 7 7 10)
theorem t147894_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,10,5,9,3] [] [] t147894 = true := by
  decide +kernel
def t147893 : CertTree := (.advance 3 5 t181387)
theorem t147893_ok : checkTreeNode 11 72 11 [2,4,0,10,1,7,0,5,9,3] [] [] t147893 = true := by
  dsimp only [t147893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181387_ok]
  decide +kernel
def t147892 : CertTree := (.conflictDup 1 3 7 9)
theorem t147892_ok : checkTreeNode 11 72 11 [2,4,10,0,1,7,0,5,9,3] [] [] t147892 = true := by
  decide +kernel
def t147891 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t147891_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,0,5,9,3] [10] [] t147891 = true := by
  decide +kernel
def t147890 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t147890_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,9,5,10,3] [] [] t147890 = true := by
  decide +kernel
def t147889 : CertTree := (.advance 3 5 t181386)
theorem t147889_ok : checkTreeNode 11 72 11 [2,4,0,10,1,7,9,5,0,3] [] [] t147889 = true := by
  dsimp only [t147889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181386_ok]
  decide +kernel
def t147888 : CertTree := (.conflictDup 1 3 6 8)
theorem t147888_ok : checkTreeNode 11 72 11 [2,4,10,0,1,7,9,5,0,3] [] [] t147888 = true := by
  decide +kernel
def t147887 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147887_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,9,5,0,3] [10] [] t147887 = true := by
  decide +kernel
def t147886 : CertTree := (.branch false t181382 [(2,t181383),(6,t181384),(8,t181385)])
theorem t147886_ok : checkTreeNode 11 72 11 [2,4,0,9,1,7,0,5,0,3] [] [] t147886 = true := by
  dsimp only [t147886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181382_ok,t181383_ok,t181384_ok,t181385_ok]
  decide +kernel
def t147885 : CertTree := (.conflictDup 1 3 8 10)
theorem t147885_ok : checkTreeNode 11 72 11 [2,4,9,0,1,7,0,5,10,3] [] [] t147885 = true := by
  decide +kernel
def t147884 : CertTree := (.conflictDup 0 3 6 8)
theorem t147884_ok : checkTreeNode 11 72 11 [2,4,9,0,1,7,10,5,0,3] [] [] t147884 = true := by
  decide +kernel
def t147883 : CertTree := (.dual 4 [(1,p 0x2a525044739839ca)] [])
theorem t147883_ok : checkTreeNode 11 72 11 [2,4,9,10,1,7,0,5,0,3] [] [] t147883 = true := by
  decide +kernel
def t147882 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39478c41862083102),(858,p 0x54a4a078e73073943108),(285,p 0x5252),(286,p 0x4a52)] [])
theorem t147882_ok : checkTreeNode 11 72 11 [2,4,9,0,1,7,0,5,0,3] [10] [] t147882 = true := by
  decide +kernel
def t147881 : CertTree := (.branch false t181379 [(2,t181380),(5,t181381)])
theorem t147881_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,10,5,9,3] [] [] t147881 = true := by
  dsimp only [t147881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181379_ok,t181380_ok,t181381_ok]
  decide +kernel
def t147880 : CertTree := (.advance 4 6 t181378)
theorem t147880_ok : checkTreeNode 11 72 11 [2,4,0,7,1,10,0,5,9,3] [] [] t147880 = true := by
  dsimp only [t147880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181378_ok]
  decide +kernel
def t147879 : CertTree := (.conflictDup 2 4 7 10)
theorem t147879_ok : checkTreeNode 11 72 11 [2,4,10,7,1,0,0,5,9,3] [] [] t147879 = true := by
  decide +kernel
def t147878 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t147878_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,0,5,9,3] [10] [] t147878 = true := by
  decide +kernel
def t147877 : CertTree := (.branch false t181375 [(2,t181376),(5,t181377)])
theorem t147877_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,9,5,10,3] [] [] t147877 = true := by
  dsimp only [t147877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181375_ok,t181376_ok,t181377_ok]
  decide +kernel
def t147876 : CertTree := (.advance 4 6 t181374)
theorem t147876_ok : checkTreeNode 11 72 11 [2,4,0,7,1,10,9,5,0,3] [] [] t147876 = true := by
  dsimp only [t147876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181374_ok]
  decide +kernel
def t147875 : CertTree := (.conflictDup 1 3 6 8)
theorem t147875_ok : checkTreeNode 11 72 11 [2,4,10,7,1,0,9,5,0,3] [] [] t147875 = true := by
  decide +kernel
def t147874 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t147874_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,9,5,0,3] [10] [] t147874 = true := by
  decide +kernel
def t147873 : CertTree := (.branch false t181370 [(2,t181371),(6,t181372),(8,t181373)])
theorem t147873_ok : checkTreeNode 11 72 11 [2,4,0,7,1,9,0,5,0,3] [] [] t147873 = true := by
  dsimp only [t147873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181370_ok,t181371_ok,t181372_ok,t181373_ok]
  decide +kernel
def t147872 : CertTree := (.conflictDup 0 3 8 10)
theorem t147872_ok : checkTreeNode 11 72 11 [2,4,7,0,1,8,0,5,10,3] [] [] t147872 = true := by
  decide +kernel
def t147871 : CertTree := (.advance 1 3 t181369)
theorem t147871_ok : checkTreeNode 11 72 11 [2,4,7,0,1,8,10,5,0,3] [] [] t147871 = true := by
  dsimp only [t147871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181369_ok]
  decide +kernel
def t147870 : CertTree := (.conflictDup 1 3 3 5)
theorem t147870_ok : checkTreeNode 11 72 11 [2,4,7,10,1,8,0,5,0,3] [] [] t147870 = true := by
  decide +kernel
def t147869 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t147869_ok : checkTreeNode 11 72 11 [2,4,7,0,1,8,0,5,0,3] [10] [] t147869 = true := by
  decide +kernel
def t147868 : CertTree := (.branch false t181365 [(2,t181366),(3,t181367),(7,t181368)])
theorem t147868_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,5,0,7,3] [] [] t147868 = true := by
  dsimp only [t147868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181365_ok,t181366_ok,t181367_ok,t181368_ok]
  decide +kernel
def t147867 : CertTree := (.branch false t181361 [(2,t181362),(5,t181363),(7,t181364)])
theorem t147867_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,5,0,7,3] [] [] t147867 = true := by
  dsimp only [t147867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181361_ok,t181362_ok,t181363_ok,t181364_ok]
  decide +kernel
def t147866 : CertTree := (.advance 8 10 t181360)
theorem t147866_ok : checkTreeNode 11 72 11 [2,4,0,9,1,0,5,7,8,3] [] [] t147866 = true := by
  dsimp only [t147866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181360_ok]
  decide +kernel
def t147865 : CertTree := (.conflictDup 5 7 8 10)
theorem t147865_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,5,7,10,3] [] [] t147865 = true := by
  decide +kernel
def t147864 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t147864_ok : checkTreeNode 11 72 11 [2,4,0,10,1,8,5,7,0,3] [] [] t147864 = true := by
  decide +kernel
def t147863 : CertTree := (.conflictDup 1 3 4 7)
theorem t147863_ok : checkTreeNode 11 72 11 [2,4,10,0,1,8,5,7,0,3] [] [] t147863 = true := by
  decide +kernel
def t147862 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147862_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,5,7,0,3] [10] [] t147862 = true := by
  decide +kernel
def t147861 : CertTree := (.branch false t181357 [(2,t181358),(5,t181359)])
theorem t147861_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,5,7,10,3] [] [] t147861 = true := by
  dsimp only [t147861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181357_ok,t181358_ok,t181359_ok]
  decide +kernel
def t147860 : CertTree := (.advance 4 6 t181356)
theorem t147860_ok : checkTreeNode 11 72 11 [2,4,0,8,1,10,5,7,0,3] [] [] t147860 = true := by
  dsimp only [t147860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181356_ok]
  decide +kernel
def t147859 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t147859_ok : checkTreeNode 11 72 11 [2,4,10,8,1,0,5,7,0,3] [] [] t147859 = true := by
  decide +kernel
def t147858 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147858_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,5,7,0,3] [10] [] t147858 = true := by
  decide +kernel
def t147857 : CertTree := (.conflictDup 4 7 8 10)
theorem t147857_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,5,9,10,3] [] [] t147857 = true := by
  decide +kernel
def t147856 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t147856_ok : checkTreeNode 11 72 11 [2,4,0,10,1,7,5,9,0,3] [] [] t147856 = true := by
  decide +kernel
def t147855 : CertTree := (.conflictDup 1 3 6 8)
theorem t147855_ok : checkTreeNode 11 72 11 [2,4,10,0,1,7,5,9,0,3] [] [] t147855 = true := by
  decide +kernel
def t147854 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147854_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,5,9,0,3] [10] [] t147854 = true := by
  decide +kernel
def t147853 : CertTree := (.branch false t181353 [(2,t181354),(5,t181355)])
theorem t147853_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,5,10,9,3] [] [] t147853 = true := by
  dsimp only [t147853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181353_ok,t181354_ok,t181355_ok]
  decide +kernel
def t147852 : CertTree := (.advance 4 6 t181352)
theorem t147852_ok : checkTreeNode 11 72 11 [2,4,0,7,1,10,5,0,9,3] [] [] t147852 = true := by
  dsimp only [t147852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181352_ok]
  decide +kernel
def t147851 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147851_ok : checkTreeNode 11 72 11 [2,4,10,7,1,0,5,0,9,3] [] [] t147851 = true := by
  decide +kernel
def t147850 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t147850_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,5,0,9,3] [10] [] t147850 = true := by
  decide +kernel
def t147849 : CertTree := (.branch false t181349 [(2,t181350),(5,t181351)])
theorem t147849_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,5,9,10,3] [] [] t147849 = true := by
  dsimp only [t147849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181349_ok,t181350_ok,t181351_ok]
  decide +kernel
def t147848 : CertTree := (.advance 4 6 t181348)
theorem t147848_ok : checkTreeNode 11 72 11 [2,4,0,7,1,10,5,9,0,3] [] [] t147848 = true := by
  dsimp only [t147848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181348_ok]
  decide +kernel
def t147847 : CertTree := (.conflictDup 1 3 6 8)
theorem t147847_ok : checkTreeNode 11 72 11 [2,4,10,7,1,0,5,9,0,3] [] [] t147847 = true := by
  decide +kernel
def t147846 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t147846_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,5,9,0,3] [10] [] t147846 = true := by
  decide +kernel
def t147845 : CertTree := (.branch false t181344 [(2,t181345),(7,t181346),(8,t181347)])
theorem t147845_ok : checkTreeNode 11 72 11 [2,4,0,7,1,9,5,0,0,3] [] [] t147845 = true := by
  dsimp only [t147845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181344_ok,t181345_ok,t181346_ok,t181347_ok]
  decide +kernel
def t108609 : CertTree := (.conflictDup 4 6 8 10)
theorem t108609_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,8,5,7,3] [] [] t108609 = true := by
  decide +kernel
def t108608 : CertTree := (.conflictDup 3 5 8 10)
theorem t108608_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,8,5,7,3] [] [] t108608 = true := by
  decide +kernel
def t108607 : CertTree := (.conflictDup 0 3 7 10)
theorem t108607_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,8,5,7,3] [] [] t108607 = true := by
  decide +kernel
def t108606 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108606_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,8,5,7,3] [9] [] t108606 = true := by
  decide +kernel
def t108605 : CertTree := (.advance 8 10 t147905)
theorem t108605_ok : checkTreeNode 11 72 10 [2,4,0,0,1,8,0,5,7,3] [] [] t108605 = true := by
  dsimp only [t108605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147905_ok]
  decide +kernel
def t108604 : CertTree := (.advance 8 10 t147904)
theorem t108604_ok : checkTreeNode 11 72 10 [2,4,0,8,1,0,0,5,7,3] [] [] t108604 = true := by
  dsimp only [t108604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147904_ok]
  decide +kernel
def t108603 : CertTree := (.conflictDup 5 7 7 10)
theorem t108603_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,7,5,8,3] [] [] t108603 = true := by
  decide +kernel
def t108602 : CertTree := (.advance 3 5 t147903)
theorem t108602_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,7,5,8,3] [] [] t108602 = true := by
  dsimp only [t108602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147903_ok]
  decide +kernel
def t108601 : CertTree := (.conflictDup 1 3 7 9)
theorem t108601_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,7,5,8,3] [] [] t108601 = true := by
  decide +kernel
def t108600 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108600_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,7,5,8,3] [9] [] t108600 = true := by
  decide +kernel
def t108599 : CertTree := (.branch false t147899 [(2,t147900),(3,t147901),(8,t147902)])
theorem t108599_ok : checkTreeNode 11 72 10 [2,4,0,0,1,8,7,5,0,3] [] [] t108599 = true := by
  dsimp only [t108599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147899_ok,t147900_ok,t147901_ok,t147902_ok]
  decide +kernel
def t108598 : CertTree := (.branch false t147895 [(2,t147896),(5,t147897),(8,t147898)])
theorem t108598_ok : checkTreeNode 11 72 10 [2,4,0,8,1,0,7,5,0,3] [] [] t108598 = true := by
  dsimp only [t108598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147895_ok,t147896_ok,t147897_ok,t147898_ok]
  decide +kernel
def t108597 : CertTree := (.branch false t147891 [(2,t147892),(3,t147893),(6,t147894)])
theorem t108597_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,0,5,9,3] [] [] t108597 = true := by
  dsimp only [t108597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147891_ok,t147892_ok,t147893_ok,t147894_ok]
  decide +kernel
def t108596 : CertTree := (.branch false t147887 [(2,t147888),(3,t147889),(8,t147890)])
theorem t108596_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,9,5,0,3] [] [] t108596 = true := by
  dsimp only [t108596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147887_ok,t147888_ok,t147889_ok,t147890_ok]
  decide +kernel
def t108595 : CertTree := (.advance 3 5 t147886)
theorem t108595_ok : checkTreeNode 11 72 10 [2,4,0,9,1,7,0,5,0,3] [] [] t108595 = true := by
  dsimp only [t108595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147886_ok]
  decide +kernel
def t108594 : CertTree := (.branch false t147882 [(3,t147883),(6,t147884),(8,t147885)])
theorem t108594_ok : checkTreeNode 11 72 10 [2,4,9,0,1,7,0,5,0,3] [] [] t108594 = true := by
  dsimp only [t108594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147882_ok,t147883_ok,t147884_ok,t147885_ok]
  decide +kernel
def t108593 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t108593_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,0,5,0,3] [9] [] t108593 = true := by
  decide +kernel
def t108592 : CertTree := (.branch false t147878 [(2,t147879),(5,t147880),(6,t147881)])
theorem t108592_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,0,5,9,3] [] [] t108592 = true := by
  dsimp only [t108592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147878_ok,t147879_ok,t147880_ok,t147881_ok]
  decide +kernel
def t108591 : CertTree := (.branch false t147874 [(2,t147875),(5,t147876),(8,t147877)])
theorem t108591_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,9,5,0,3] [] [] t108591 = true := by
  dsimp only [t108591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147874_ok,t147875_ok,t147876_ok,t147877_ok]
  decide +kernel
def t108590 : CertTree := (.advance 4 6 t147873)
theorem t108590_ok : checkTreeNode 11 72 10 [2,4,0,7,1,9,0,5,0,3] [] [] t108590 = true := by
  dsimp only [t108590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147873_ok]
  decide +kernel
def t108589 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t108589_ok : checkTreeNode 11 72 10 [2,4,9,7,1,0,0,5,0,3] [] [] t108589 = true := by
  decide +kernel
def t108588 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t108588_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,0,5,0,3] [9] [] t108588 = true := by
  decide +kernel
def t108587 : CertTree := (.branch false t147869 [(3,t147870),(6,t147871),(8,t147872)])
theorem t108587_ok : checkTreeNode 11 72 10 [2,4,7,0,1,8,0,5,0,3] [] [] t108587 = true := by
  dsimp only [t108587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147869_ok,t147870_ok,t147871_ok,t147872_ok]
  decide +kernel
def t108586 : CertTree := (.conflictDup 4 6 8 10)
theorem t108586_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,5,8,7,3] [] [] t108586 = true := by
  decide +kernel
def t108585 : CertTree := (.conflictDup 3 5 8 10)
theorem t108585_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,5,8,7,3] [] [] t108585 = true := by
  decide +kernel
def t108584 : CertTree := (.conflictDup 0 3 7 9)
theorem t108584_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,5,8,7,3] [] [] t108584 = true := by
  decide +kernel
def t108583 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108583_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,5,8,7,3] [9] [] t108583 = true := by
  decide +kernel
def t108582 : CertTree := (.advance 8 10 t147868)
theorem t108582_ok : checkTreeNode 11 72 10 [2,4,0,0,1,8,5,0,7,3] [] [] t108582 = true := by
  dsimp only [t108582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147868_ok]
  decide +kernel
def t108581 : CertTree := (.advance 8 10 t147867)
theorem t108581_ok : checkTreeNode 11 72 10 [2,4,0,8,1,0,5,0,7,3] [] [] t108581 = true := by
  dsimp only [t108581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147867_ok]
  decide +kernel
def t108580 : CertTree := (.conflictDup 0 3 6 8)
theorem t108580_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,5,9,7,3] [] [] t108580 = true := by
  decide +kernel
def t108579 : CertTree := (.conflictDup 4 6 8 10)
theorem t108579_ok : checkTreeNode 11 72 10 [2,4,8,0,1,9,5,0,7,3] [] [] t108579 = true := by
  decide +kernel
def t108578 : CertTree := (.conflictDup 3 5 8 10)
theorem t108578_ok : checkTreeNode 11 72 10 [2,4,8,9,1,0,5,0,7,3] [] [] t108578 = true := by
  decide +kernel
def t108577 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t108577_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,5,0,7,3] [9] [] t108577 = true := by
  decide +kernel
def t108576 : CertTree := (.conflictDup 4 7 7 9)
theorem t108576_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,5,7,8,3] [] [] t108576 = true := by
  decide +kernel
def t108575 : CertTree := (.advance 3 5 t147866)
theorem t108575_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,5,7,8,3] [] [] t108575 = true := by
  dsimp only [t108575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147866_ok]
  decide +kernel
def t108574 : CertTree := (.conflictDup 0 3 7 9)
theorem t108574_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,5,7,8,3] [] [] t108574 = true := by
  decide +kernel
def t108573 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108573_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,5,7,8,3] [9] [] t108573 = true := by
  decide +kernel
def t108572 : CertTree := (.branch false t147862 [(2,t147863),(3,t147864),(8,t147865)])
theorem t108572_ok : checkTreeNode 11 72 10 [2,4,0,0,1,8,5,7,0,3] [] [] t108572 = true := by
  dsimp only [t108572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147862_ok,t147863_ok,t147864_ok,t147865_ok]
  decide +kernel
def t108571 : CertTree := (.branch false t147858 [(2,t147859),(5,t147860),(8,t147861)])
theorem t108571_ok : checkTreeNode 11 72 10 [2,4,0,8,1,0,5,7,0,3] [] [] t108571 = true := by
  dsimp only [t108571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147858_ok,t147859_ok,t147860_ok,t147861_ok]
  decide +kernel
def t108570 : CertTree := (.conflictDup 5 7 8 10)
theorem t108570_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,5,0,9,3] [] [] t108570 = true := by
  decide +kernel
def t108569 : CertTree := (.branch false t147854 [(2,t147855),(3,t147856),(8,t147857)])
theorem t108569_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,5,9,0,3] [] [] t108569 = true := by
  dsimp only [t108569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147854_ok,t147855_ok,t147856_ok,t147857_ok]
  decide +kernel
def t108568 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t108568_ok : checkTreeNode 11 72 10 [2,4,0,9,1,7,5,0,0,3] [] [] t108568 = true := by
  decide +kernel
def t108567 : CertTree := (.conflictDup 1 3 4 7)
theorem t108567_ok : checkTreeNode 11 72 10 [2,4,9,0,1,7,5,0,0,3] [] [] t108567 = true := by
  decide +kernel
def t108566 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t108566_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,5,0,0,3] [9] [] t108566 = true := by
  decide +kernel
def t108565 : CertTree := (.branch false t147850 [(2,t147851),(5,t147852),(7,t147853)])
theorem t108565_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,5,0,9,3] [] [] t108565 = true := by
  dsimp only [t108565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147850_ok,t147851_ok,t147852_ok,t147853_ok]
  decide +kernel
def t108564 : CertTree := (.branch false t147846 [(2,t147847),(5,t147848),(8,t147849)])
theorem t108564_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,5,9,0,3] [] [] t108564 = true := by
  dsimp only [t108564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147846_ok,t147847_ok,t147848_ok,t147849_ok]
  decide +kernel
def t108563 : CertTree := (.advance 4 6 t147845)
theorem t108563_ok : checkTreeNode 11 72 10 [2,4,0,7,1,9,5,0,0,3] [] [] t108563 = true := by
  dsimp only [t108563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147845_ok]
  decide +kernel
def t108562 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t108562_ok : checkTreeNode 11 72 10 [2,4,9,7,1,0,5,0,0,3] [] [] t108562 = true := by
  decide +kernel
def t108561 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t108561_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,5,0,0,3] [9] [] t108561 = true := by
  decide +kernel
def t69111 : CertTree := (.branch false t108606 [(2,t108607),(3,t108608),(5,t108609)])
theorem t69111_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,8,5,7,3] [] [] t69111 = true := by
  dsimp only [t69111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108606_ok,t108607_ok,t108608_ok,t108609_ok]
  decide +kernel
def t69110 : CertTree := (.advance 4 6 t108605)
theorem t69110_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,0,5,7,3] [] [] t69110 = true := by
  dsimp only [t69110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108605_ok]
  decide +kernel
def t69109 : CertTree := (.advance 3 5 t108604)
theorem t69109_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,0,5,7,3] [] [] t69109 = true := by
  dsimp only [t69109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108604_ok]
  decide +kernel
def t69108 : CertTree := (.conflictDup 1 3 7 9)
theorem t69108_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,0,5,7,3] [] [] t69108 = true := by
  decide +kernel
def t69107 : CertTree := (.dual 16 [(1,p 0x2a992628d34518828c2),(2,p 0x1334631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t69107_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,0,5,7,3] [8] [] t69107 = true := by
  decide +kernel
def t69106 : CertTree := (.branch false t108600 [(2,t108601),(3,t108602),(5,t108603)])
theorem t69106_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,7,5,8,3] [] [] t69106 = true := by
  dsimp only [t69106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108600_ok,t108601_ok,t108602_ok,t108603_ok]
  decide +kernel
def t69105 : CertTree := (.advance 4 6 t108599)
theorem t69105_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,7,5,0,3] [] [] t69105 = true := by
  dsimp only [t69105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108599_ok]
  decide +kernel
def t69104 : CertTree := (.advance 3 5 t108598)
theorem t69104_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,7,5,0,3] [] [] t69104 = true := by
  dsimp only [t69104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108598_ok]
  decide +kernel
def t69103 : CertTree := (.conflictDup 1 3 6 8)
theorem t69103_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,7,5,0,3] [] [] t69103 = true := by
  decide +kernel
def t69102 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69102_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,7,5,0,3] [8] [] t69102 = true := by
  decide +kernel
def t69101 : CertTree := (.branch false t108593 [(2,t108594),(3,t108595),(6,t108596),(8,t108597)])
theorem t69101_ok : checkTreeNode 11 72 9 [2,4,0,0,1,7,0,5,0,3] [] [] t69101 = true := by
  dsimp only [t69101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108593_ok,t108594_ok,t108595_ok,t108596_ok,t108597_ok]
  decide +kernel
def t69100 : CertTree := (.branch false t108588 [(2,t108589),(5,t108590),(6,t108591),(8,t108592)])
theorem t69100_ok : checkTreeNode 11 72 9 [2,4,0,7,1,0,0,5,0,3] [] [] t69100 = true := by
  dsimp only [t69100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108588_ok,t108589_ok,t108590_ok,t108591_ok,t108592_ok]
  decide +kernel
def t69099 : CertTree := (.conflictDup 1 3 8 10)
theorem t69099_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,0,5,8,3] [] [] t69099 = true := by
  decide +kernel
def t69098 : CertTree := (.conflictDup 0 3 6 8)
theorem t69098_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,8,5,0,3] [] [] t69098 = true := by
  decide +kernel
def t69097 : CertTree := (.advance 4 6 t108587)
theorem t69097_ok : checkTreeNode 11 72 9 [2,4,7,0,1,8,0,5,0,3] [] [] t69097 = true := by
  dsimp only [t69097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108587_ok]
  decide +kernel
def t69096 : CertTree := (.dual 10001 [(667,p 0xa9494154483143188),(666,p 0x54a4a099e398a),(1334,p 0xa4a479a318a)] [])
theorem t69096_ok : checkTreeNode 11 72 9 [2,4,7,8,1,0,0,5,0,3] [] [] t69096 = true := by
  decide +kernel
def t69095 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69095_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,0,5,0,3] [8] [] t69095 = true := by
  decide +kernel
def t69094 : CertTree := (.branch false t108583 [(2,t108584),(3,t108585),(5,t108586)])
theorem t69094_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,8,7,3] [] [] t69094 = true := by
  dsimp only [t69094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108583_ok,t108584_ok,t108585_ok,t108586_ok]
  decide +kernel
def t69093 : CertTree := (.advance 4 6 t108582)
theorem t69093_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,5,0,7,3] [] [] t69093 = true := by
  dsimp only [t69093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108582_ok]
  decide +kernel
def t69092 : CertTree := (.advance 3 5 t108581)
theorem t69092_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,5,0,7,3] [] [] t69092 = true := by
  dsimp only [t69092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108581_ok]
  decide +kernel
def t69091 : CertTree := (.branch false t108577 [(3,t108578),(5,t108579),(7,t108580)])
theorem t69091_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,5,0,7,3] [] [] t69091 = true := by
  dsimp only [t69091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108577_ok,t108578_ok,t108579_ok,t108580_ok]
  decide +kernel
def t69090 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t69090_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,0,7,3] [8] [] t69090 = true := by
  decide +kernel
def t69089 : CertTree := (.branch false t108573 [(2,t108574),(3,t108575),(5,t108576)])
theorem t69089_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,7,8,3] [] [] t69089 = true := by
  dsimp only [t69089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108573_ok,t108574_ok,t108575_ok,t108576_ok]
  decide +kernel
def t69088 : CertTree := (.advance 4 6 t108572)
theorem t69088_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,5,7,0,3] [] [] t69088 = true := by
  dsimp only [t69088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108572_ok]
  decide +kernel
def t69087 : CertTree := (.advance 3 5 t108571)
theorem t69087_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,5,7,0,3] [] [] t69087 = true := by
  dsimp only [t69087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108571_ok]
  decide +kernel
def t69086 : CertTree := (.conflictDup 1 3 6 8)
theorem t69086_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,5,7,0,3] [] [] t69086 = true := by
  decide +kernel
def t69085 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69085_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,7,0,3] [8] [] t69085 = true := by
  decide +kernel
def t69084 : CertTree := (.branch false t108566 [(2,t108567),(3,t108568),(7,t108569),(8,t108570)])
theorem t69084_ok : checkTreeNode 11 72 9 [2,4,0,0,1,7,5,0,0,3] [] [] t69084 = true := by
  dsimp only [t69084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108566_ok,t108567_ok,t108568_ok,t108569_ok,t108570_ok]
  decide +kernel
def t69083 : CertTree := (.branch false t108561 [(2,t108562),(5,t108563),(7,t108564),(8,t108565)])
theorem t69083_ok : checkTreeNode 11 72 9 [2,4,0,7,1,0,5,0,0,3] [] [] t69083 = true := by
  dsimp only [t69083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108561_ok,t108562_ok,t108563_ok,t108564_ok,t108565_ok]
  decide +kernel
def t69082 : CertTree := (.conflictDup 1 3 8 10)
theorem t69082_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,5,0,8,3] [] [] t69082 = true := by
  decide +kernel
def t69081 : CertTree := (.conflictDup 0 3 6 8)
theorem t69081_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,5,8,0,3] [] [] t69081 = true := by
  decide +kernel
def t69080 : CertTree := (.conflictDup 0 3 5 7)
theorem t69080_ok : checkTreeNode 11 72 9 [2,4,7,0,1,8,5,0,0,3] [] [] t69080 = true := by
  decide +kernel
def t69079 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t69079_ok : checkTreeNode 11 72 9 [2,4,7,8,1,0,5,0,0,3] [] [] t69079 = true := by
  decide +kernel
def t69078 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t69078_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,5,0,0,3] [8] [] t69078 = true := by
  decide +kernel
def t37393 : CertTree := (.branch false t69107 [(2,t69108),(3,t69109),(5,t69110),(6,t69111)])
theorem t37393_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,5,7,3] [] [] t37393 = true := by
  dsimp only [t37393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69107_ok,t69108_ok,t69109_ok,t69110_ok,t69111_ok]
  decide +kernel
def t37392 : CertTree := (.branch false t69102 [(2,t69103),(3,t69104),(5,t69105),(8,t69106)])
theorem t37392_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,7,5,0,3] [] [] t37392 = true := by
  dsimp only [t37392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69102_ok,t69103_ok,t69104_ok,t69105_ok,t69106_ok]
  decide +kernel
def t37391 : CertTree := (.advance 4 6 t69101)
theorem t37391_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,0,5,0,3] [] [] t37391 = true := by
  dsimp only [t37391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69101_ok]
  decide +kernel
def t37390 : CertTree := (.advance 3 5 t69100)
theorem t37390_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,0,5,0,3] [] [] t37390 = true := by
  dsimp only [t37390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69100_ok]
  decide +kernel
def t37389 : CertTree := (.branch false t69095 [(3,t69096),(5,t69097),(6,t69098),(8,t69099)])
theorem t37389_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,0,5,0,3] [] [] t37389 = true := by
  dsimp only [t37389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69095_ok,t69096_ok,t69097_ok,t69098_ok,t69099_ok]
  decide +kernel
def t37388 : CertTree := (.dual 20 [(1,p 0x1529282aa90628f34518828c2),(1,p 0x1529282a88e628d2c418820c2),(1,p 0x1529281e78c628b1c318818c2)] [])
theorem t37388_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,5,0,3] [7] [] t37388 = true := by
  decide +kernel
def t37387 : CertTree := (.branch false t69090 [(2,t69091),(3,t69092),(5,t69093),(7,t69094)])
theorem t37387_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,5,0,7,3] [] [] t37387 = true := by
  dsimp only [t37387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69090_ok,t69091_ok,t69092_ok,t69093_ok,t69094_ok]
  decide +kernel
def t37386 : CertTree := (.branch false t69085 [(2,t69086),(3,t69087),(5,t69088),(8,t69089)])
theorem t37386_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,5,7,0,3] [] [] t37386 = true := by
  dsimp only [t37386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69085_ok,t69086_ok,t69087_ok,t69088_ok,t69089_ok]
  decide +kernel
def t37385 : CertTree := (.advance 4 6 t69084)
theorem t37385_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,5,0,0,3] [] [] t37385 = true := by
  dsimp only [t37385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69084_ok]
  decide +kernel
def t37384 : CertTree := (.advance 3 5 t69083)
theorem t37384_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,5,0,0,3] [] [] t37384 = true := by
  dsimp only [t37384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69083_ok]
  decide +kernel
def t37383 : CertTree := (.branch false t69078 [(3,t69079),(5,t69080),(7,t69081),(8,t69082)])
theorem t37383_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,5,0,0,3] [] [] t37383 = true := by
  dsimp only [t37383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69078_ok,t69079_ok,t69080_ok,t69081_ok,t69082_ok]
  decide +kernel
def t37382 : CertTree := (.dual 20 [(1,p 0x1554a41ca90628f34518828c2),(1,p 0x1554a41c88e628d2c418820c2),(1,p 0x54a42078c628b1c318818c2)] [])
theorem t37382_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,5,0,0,3] [7] [] t37382 = true := by
  decide +kernel
def t17529 : CertTree := (.branch false t37388 [(2,t37389),(3,t37390),(5,t37391),(6,t37392),(8,t37393)])
theorem t17529_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,0,5,0,3] [] [] t17529 = true := by
  dsimp only [t17529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37388_ok,t37389_ok,t37390_ok,t37391_ok,t37392_ok,t37393_ok]
  decide +kernel
def t17528 : CertTree := (.branch false t37382 [(2,t37383),(3,t37384),(5,t37385),(7,t37386),(8,t37387)])
theorem t17528_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,5,0,0,3] [] [] t17528 = true := by
  dsimp only [t17528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37382_ok,t37383_ok,t37384_ok,t37385_ok,t37386_ok,t37387_ok]
  decide +kernel
def t6222 : CertTree := (.advance 0 2 t17529)
theorem t6222_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,5,0,3] [] [] t6222 = true := by
  dsimp only [t6222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17529_ok]
  decide +kernel
def t6221 : CertTree := (.advance 0 2 t17528)
theorem t6221_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,5,0,0,3] [] [] t6221 = true := by
  dsimp only [t6221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17528_ok]
  decide +kernel
end Pure11L72
