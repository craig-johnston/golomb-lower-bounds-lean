import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215476 : CertTree := (.conflictDup 2 4 6 9)
theorem t215476_ok : checkTreeNode 11 72 14 [2,1,13,8,10,7,12,4,5,6] [] [] t215476 = true := by
  decide +kernel
def t215475 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215475_ok : checkTreeNode 11 72 14 [2,1,0,8,10,7,12,4,5,6] [13] [] t215475 = true := by
  decide +kernel
def t215474 : CertTree := (.conflictDup 1 4 6 9)
theorem t215474_ok : checkTreeNode 11 72 14 [2,1,13,7,10,8,12,4,5,6] [] [] t215474 = true := by
  decide +kernel
def t215473 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215473_ok : checkTreeNode 11 72 14 [2,1,0,7,10,8,12,4,5,6] [13] [] t215473 = true := by
  decide +kernel
def t215472 : CertTree := (.conflictDup 0 3 7 10)
theorem t215472_ok : checkTreeNode 11 72 14 [2,1,13,10,8,6,11,4,5,7] [] [] t215472 = true := by
  decide +kernel
def t215471 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215471_ok : checkTreeNode 11 72 14 [2,1,0,10,8,6,11,4,5,7] [13] [] t215471 = true := by
  decide +kernel
def t215470 : CertTree := (.conflictDup 0 3 7 10)
theorem t215470_ok : checkTreeNode 11 72 14 [2,1,13,6,8,10,11,4,5,7] [] [] t215470 = true := by
  decide +kernel
def t215469 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215469_ok : checkTreeNode 11 72 14 [2,1,0,6,8,10,11,4,5,7] [13] [] t215469 = true := by
  decide +kernel
def t198158 : CertTree := (.conflictDup 4 6 6 9)
theorem t198158_ok : checkTreeNode 11 72 13 [2,1,0,8,12,7,10,4,5,6] [] [] t198158 = true := by
  decide +kernel
def t198157 : CertTree := (.conflictDup 0 3 7 10)
theorem t198157_ok : checkTreeNode 11 72 13 [2,1,12,8,0,7,10,4,5,6] [] [] t198157 = true := by
  decide +kernel
def t198156 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198156_ok : checkTreeNode 11 72 13 [2,1,0,8,0,7,10,4,5,6] [12] [] t198156 = true := by
  decide +kernel
def t198155 : CertTree := (.branch false t215475 [(2,t215476)])
theorem t198155_ok : checkTreeNode 11 72 13 [2,1,0,8,10,7,12,4,5,6] [] [] t198155 = true := by
  dsimp only [t198155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215475_ok,t215476_ok]
  decide +kernel
def t198154 : CertTree := (.conflictDup 0 3 7 10)
theorem t198154_ok : checkTreeNode 11 72 13 [2,1,12,8,10,7,0,4,5,6] [] [] t198154 = true := by
  decide +kernel
def t198153 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198153_ok : checkTreeNode 11 72 13 [2,1,0,8,10,7,0,4,5,6] [12] [] t198153 = true := by
  decide +kernel
def t198152 : CertTree := (.conflictDup 3 5 6 9)
theorem t198152_ok : checkTreeNode 11 72 13 [2,1,0,7,12,8,10,4,5,6] [] [] t198152 = true := by
  decide +kernel
def t198151 : CertTree := (.conflictDup 0 3 7 10)
theorem t198151_ok : checkTreeNode 11 72 13 [2,1,12,7,0,8,10,4,5,6] [] [] t198151 = true := by
  decide +kernel
def t198150 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198150_ok : checkTreeNode 11 72 13 [2,1,0,7,0,8,10,4,5,6] [12] [] t198150 = true := by
  decide +kernel
def t198149 : CertTree := (.branch false t215473 [(2,t215474)])
theorem t198149_ok : checkTreeNode 11 72 13 [2,1,0,7,10,8,12,4,5,6] [] [] t198149 = true := by
  dsimp only [t198149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215473_ok,t215474_ok]
  decide +kernel
def t198148 : CertTree := (.conflictDup 0 3 7 10)
theorem t198148_ok : checkTreeNode 11 72 13 [2,1,12,7,10,8,0,4,5,6] [] [] t198148 = true := by
  decide +kernel
def t198147 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198147_ok : checkTreeNode 11 72 13 [2,1,0,7,10,8,0,4,5,6] [12] [] t198147 = true := by
  decide +kernel
def t198146 : CertTree := (.branch false t215471 [(2,t215472)])
theorem t198146_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,11,4,5,7] [] [] t198146 = true := by
  dsimp only [t198146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215471_ok,t215472_ok]
  decide +kernel
def t198145 : CertTree := (.branch false t215469 [(2,t215470)])
theorem t198145_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,11,4,5,7] [] [] t198145 = true := by
  dsimp only [t198145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215469_ok,t215470_ok]
  decide +kernel
def t170389 : CertTree := (.branch false t198156 [(2,t198157),(4,t198158)])
theorem t170389_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,10,4,5,6] [] [] t170389 = true := by
  dsimp only [t170389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198156_ok,t198157_ok,t198158_ok]
  decide +kernel
def t170388 : CertTree := (.branch false t198153 [(2,t198154),(6,t198155)])
theorem t170388_ok : checkTreeNode 11 72 12 [2,1,0,8,10,7,0,4,5,6] [] [] t170388 = true := by
  dsimp only [t170388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198153_ok,t198154_ok,t198155_ok]
  decide +kernel
def t170387 : CertTree := (.branch false t198150 [(2,t198151),(4,t198152)])
theorem t170387_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,10,4,5,6] [] [] t170387 = true := by
  dsimp only [t170387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198150_ok,t198151_ok,t198152_ok]
  decide +kernel
def t170386 : CertTree := (.branch false t198147 [(2,t198148),(6,t198149)])
theorem t170386_ok : checkTreeNode 11 72 12 [2,1,0,7,10,8,0,4,5,6] [] [] t170386 = true := by
  dsimp only [t170386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198147_ok,t198148_ok,t198149_ok]
  decide +kernel
def t170385 : CertTree := (.advance 8 10 t198146)
theorem t170385_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,11,4,5,7] [] [] t170385 = true := by
  dsimp only [t170385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198146_ok]
  decide +kernel
def t170384 : CertTree := (.conflictDup 1 3 8 10)
theorem t170384_ok : checkTreeNode 11 72 12 [2,1,11,10,8,6,0,4,5,7] [] [] t170384 = true := by
  decide +kernel
def t170383 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170383_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,0,4,5,7] [11] [] t170383 = true := by
  decide +kernel
def t170382 : CertTree := (.conflictDup 6 8 8 10)
theorem t170382_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,11,4,5,10] [] [] t170382 = true := by
  decide +kernel
def t170381 : CertTree := (.conflictDup 2 4 7 10)
theorem t170381_ok : checkTreeNode 11 72 12 [2,1,11,8,6,7,0,4,5,10] [] [] t170381 = true := by
  decide +kernel
def t170380 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170380_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,0,4,5,10] [11] [] t170380 = true := by
  decide +kernel
def t170379 : CertTree := (.conflictDup 6 8 8 10)
theorem t170379_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,11,4,5,10] [] [] t170379 = true := by
  decide +kernel
def t170378 : CertTree := (.conflictDup 1 4 7 10)
theorem t170378_ok : checkTreeNode 11 72 12 [2,1,11,7,6,8,0,4,5,10] [] [] t170378 = true := by
  decide +kernel
def t170377 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170377_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,0,4,5,10] [11] [] t170377 = true := by
  decide +kernel
def t170376 : CertTree := (.conflictDup 4 6 6 9)
theorem t170376_ok : checkTreeNode 11 72 12 [2,1,0,6,11,8,10,4,5,7] [] [] t170376 = true := by
  decide +kernel
def t170375 : CertTree := (.conflictDup 1 3 8 10)
theorem t170375_ok : checkTreeNode 11 72 12 [2,1,11,6,0,8,10,4,5,7] [] [] t170375 = true := by
  decide +kernel
def t170374 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170374_ok : checkTreeNode 11 72 12 [2,1,0,6,0,8,10,4,5,7] [11] [] t170374 = true := by
  decide +kernel
def t170373 : CertTree := (.advance 8 10 t198145)
theorem t170373_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,11,4,5,7] [] [] t170373 = true := by
  dsimp only [t170373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198145_ok]
  decide +kernel
def t170372 : CertTree := (.conflictDup 1 3 8 10)
theorem t170372_ok : checkTreeNode 11 72 12 [2,1,11,6,8,10,0,4,5,7] [] [] t170372 = true := by
  decide +kernel
def t170371 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170371_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,0,4,5,7] [11] [] t170371 = true := by
  decide +kernel
def t134300 : CertTree := (.advance 8 10 t170389)
theorem t134300_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,10,4,5,6] [] [] t134300 = true := by
  dsimp only [t134300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170389_ok]
  decide +kernel
def t134299 : CertTree := (.advance 8 10 t170388)
theorem t134299_ok : checkTreeNode 11 72 11 [2,1,0,8,10,7,0,4,5,6] [] [] t134299 = true := by
  dsimp only [t134299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170388_ok]
  decide +kernel
def t134298 : CertTree := (.conflictDup 1 3 8 10)
theorem t134298_ok : checkTreeNode 11 72 11 [2,1,10,8,0,7,0,4,5,6] [] [] t134298 = true := by
  decide +kernel
def t134297 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134297_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,0,4,5,6] [10] [] t134297 = true := by
  decide +kernel
def t134296 : CertTree := (.advance 8 10 t170387)
theorem t134296_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,10,4,5,6] [] [] t134296 = true := by
  dsimp only [t134296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170387_ok]
  decide +kernel
def t134295 : CertTree := (.advance 8 10 t170386)
theorem t134295_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,0,4,5,6] [] [] t134295 = true := by
  dsimp only [t134295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170386_ok]
  decide +kernel
def t134294 : CertTree := (.conflictDup 1 3 8 10)
theorem t134294_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,0,4,5,6] [] [] t134294 = true := by
  decide +kernel
def t134293 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134293_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,0,4,5,6] [10] [] t134293 = true := by
  decide +kernel
def t134292 : CertTree := (.conflictDup 5 7 7 10)
theorem t134292_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,10,4,5,7] [] [] t134292 = true := by
  decide +kernel
def t134291 : CertTree := (.branch false t170383 [(2,t170384),(6,t170385)])
theorem t134291_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,0,4,5,7] [] [] t134291 = true := by
  dsimp only [t134291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170383_ok,t170384_ok,t170385_ok]
  decide +kernel
def t134290 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t134290_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,0,4,5,7] [] [] t134290 = true := by
  decide +kernel
def t134289 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134289_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,0,4,5,7] [10] [] t134289 = true := by
  decide +kernel
def t134288 : CertTree := (.conflictDup 5 7 7 10)
theorem t134288_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,10,4,5,7] [] [] t134288 = true := by
  decide +kernel
def t134287 : CertTree := (.conflictDup 4 6 7 10)
theorem t134287_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,0,4,5,7] [] [] t134287 = true := by
  decide +kernel
def t134286 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t134286_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,0,4,5,7] [] [] t134286 = true := by
  decide +kernel
def t134285 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134285_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,0,4,5,7] [10] [] t134285 = true := by
  decide +kernel
def t134284 : CertTree := (.conflictDup 3 5 8 10)
theorem t134284_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,4,5,10] [] [] t134284 = true := by
  decide +kernel
def t134283 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t134283_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,10,4,5,0] [] [] t134283 = true := by
  decide +kernel
def t134282 : CertTree := (.conflictDup 0 3 4 6)
theorem t134282_ok : checkTreeNode 11 72 11 [2,1,10,8,7,6,0,4,5,0] [] [] t134282 = true := by
  decide +kernel
def t134281 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134281_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,4,5,0] [10] [] t134281 = true := by
  decide +kernel
def t134280 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t134280_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,10,4,5,8] [] [] t134280 = true := by
  decide +kernel
def t134279 : CertTree := (.conflictDup 3 5 7 10)
theorem t134279_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,0,4,5,8] [] [] t134279 = true := by
  decide +kernel
def t134278 : CertTree := (.conflictDup 0 3 8 10)
theorem t134278_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,0,4,5,8] [] [] t134278 = true := by
  decide +kernel
def t134277 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134277_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,0,4,5,8] [10] [] t134277 = true := by
  decide +kernel
def t134276 : CertTree := (.conflictDup 3 5 8 10)
theorem t134276_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,4,5,10] [] [] t134276 = true := by
  decide +kernel
def t134275 : CertTree := (.conflictDup 4 6 6 8)
theorem t134275_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,10,4,5,0] [] [] t134275 = true := by
  decide +kernel
def t134274 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134274_ok : checkTreeNode 11 72 11 [2,1,10,7,8,6,0,4,5,0] [] [] t134274 = true := by
  decide +kernel
def t134273 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134273_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,4,5,0] [10] [] t134273 = true := by
  decide +kernel
def t134272 : CertTree := (.conflictDup 4 6 6 8)
theorem t134272_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,10,4,5,7] [] [] t134272 = true := by
  decide +kernel
def t134271 : CertTree := (.conflictDup 3 5 7 10)
theorem t134271_ok : checkTreeNode 11 72 11 [2,1,0,10,6,8,0,4,5,7] [] [] t134271 = true := by
  decide +kernel
def t134270 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t134270_ok : checkTreeNode 11 72 11 [2,1,10,0,6,8,0,4,5,7] [] [] t134270 = true := by
  decide +kernel
def t134269 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134269_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,0,4,5,7] [10] [] t134269 = true := by
  decide +kernel
def t134268 : CertTree := (.conflictDup 3 5 6 8)
theorem t134268_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,10,4,5,7] [] [] t134268 = true := by
  decide +kernel
def t134267 : CertTree := (.conflictDup 4 6 7 10)
theorem t134267_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,0,4,5,7] [] [] t134267 = true := by
  decide +kernel
def t134266 : CertTree := (.dual 2 [(1,p 0x22318c),(1,p 0x318c)] [])
theorem t134266_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,0,4,5,7] [] [] t134266 = true := by
  decide +kernel
def t134265 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134265_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,0,4,5,7] [10] [] t134265 = true := by
  decide +kernel
def t134264 : CertTree := (.branch false t170380 [(2,t170381),(6,t170382)])
theorem t134264_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,4,5,10] [] [] t134264 = true := by
  dsimp only [t134264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170380_ok,t170381_ok,t170382_ok]
  decide +kernel
def t134263 : CertTree := (.conflictDup 3 5 6 8)
theorem t134263_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,10,4,5,0] [] [] t134263 = true := by
  decide +kernel
def t134262 : CertTree := (.conflictDup 0 3 4 6)
theorem t134262_ok : checkTreeNode 11 72 11 [2,1,10,8,6,7,0,4,5,0] [] [] t134262 = true := by
  decide +kernel
def t134261 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134261_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,4,5,0] [10] [] t134261 = true := by
  decide +kernel
def t134260 : CertTree := (.branch false t170377 [(2,t170378),(6,t170379)])
theorem t134260_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,4,5,10] [] [] t134260 = true := by
  dsimp only [t134260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170377_ok,t170378_ok,t170379_ok]
  decide +kernel
def t134259 : CertTree := (.conflictDup 4 6 6 8)
theorem t134259_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,10,4,5,0] [] [] t134259 = true := by
  decide +kernel
def t134258 : CertTree := (.conflictDup 0 3 3 5)
theorem t134258_ok : checkTreeNode 11 72 11 [2,1,10,7,6,8,0,4,5,0] [] [] t134258 = true := by
  decide +kernel
def t134257 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134257_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,4,5,0] [10] [] t134257 = true := by
  decide +kernel
def t134256 : CertTree := (.branch false t170374 [(2,t170375),(4,t170376)])
theorem t134256_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,10,4,5,7] [] [] t134256 = true := by
  dsimp only [t134256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170374_ok,t170375_ok,t170376_ok]
  decide +kernel
def t134255 : CertTree := (.conflictDup 3 5 7 10)
theorem t134255_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,0,4,5,7] [] [] t134255 = true := by
  decide +kernel
def t134254 : CertTree := (.conflictDup 2 4 7 10)
theorem t134254_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,0,4,5,7] [] [] t134254 = true := by
  decide +kernel
def t134253 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134253_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,0,4,5,7] [10] [] t134253 = true := by
  decide +kernel
def t134252 : CertTree := (.conflictDup 3 5 6 8)
theorem t134252_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,10,4,5,7] [] [] t134252 = true := by
  decide +kernel
def t134251 : CertTree := (.branch false t170371 [(2,t170372),(6,t170373)])
theorem t134251_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,0,4,5,7] [] [] t134251 = true := by
  dsimp only [t134251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170371_ok,t170372_ok,t170373_ok]
  decide +kernel
def t134250 : CertTree := (.conflictDup 2 4 7 10)
theorem t134250_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,0,4,5,7] [] [] t134250 = true := by
  decide +kernel
def t134249 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134249_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,0,4,5,7] [10] [] t134249 = true := by
  decide +kernel
def t134248 : CertTree := (.conflictDup 5 7 7 10)
theorem t134248_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,10,4,5,8] [] [] t134248 = true := by
  decide +kernel
def t134247 : CertTree := (.conflictDup 4 6 7 10)
theorem t134247_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,0,4,5,8] [] [] t134247 = true := by
  decide +kernel
def t134246 : CertTree := (.conflictDup 0 3 8 10)
theorem t134246_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,0,4,5,8] [] [] t134246 = true := by
  decide +kernel
def t134245 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134245_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,0,4,5,8] [10] [] t134245 = true := by
  decide +kernel
def t134244 : CertTree := (.conflictDup 4 6 8 10)
theorem t134244_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,4,5,10] [] [] t134244 = true := by
  decide +kernel
def t134243 : CertTree := (.conflictDup 3 5 6 8)
theorem t134243_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,10,4,5,0] [] [] t134243 = true := by
  decide +kernel
def t134242 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134242_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,0,4,5,0] [] [] t134242 = true := by
  decide +kernel
def t134241 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134241_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,4,5,0] [10] [] t134241 = true := by
  decide +kernel
def t134240 : CertTree := (.conflictDup 4 6 8 10)
theorem t134240_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,4,5,10] [] [] t134240 = true := by
  decide +kernel
def t134239 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t134239_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,10,4,5,0] [] [] t134239 = true := by
  decide +kernel
def t134238 : CertTree := (.conflictDup 0 3 3 5)
theorem t134238_ok : checkTreeNode 11 72 11 [2,1,10,6,7,8,0,4,5,0] [] [] t134238 = true := by
  decide +kernel
def t134237 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134237_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,4,5,0] [10] [] t134237 = true := by
  decide +kernel
def t95108 : CertTree := (.branch false t134297 [(2,t134298),(4,t134299),(6,t134300)])
theorem t95108_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,0,4,5,6] [] [] t95108 = true := by
  dsimp only [t95108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134297_ok,t134298_ok,t134299_ok,t134300_ok]
  decide +kernel
def t95107 : CertTree := (.branch false t134293 [(2,t134294),(4,t134295),(6,t134296)])
theorem t95107_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,0,4,5,6] [] [] t95107 = true := by
  dsimp only [t95107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134293_ok,t134294_ok,t134295_ok,t134296_ok]
  decide +kernel
def t95106 : CertTree := (.branch false t134289 [(2,t134290),(3,t134291),(6,t134292)])
theorem t95106_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,0,4,5,7] [] [] t95106 = true := by
  dsimp only [t95106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134289_ok,t134290_ok,t134291_ok,t134292_ok]
  decide +kernel
def t95105 : CertTree := (.branch false t134285 [(2,t134286),(4,t134287),(6,t134288)])
theorem t95105_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,0,4,5,7] [] [] t95105 = true := by
  dsimp only [t95105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134285_ok,t134286_ok,t134287_ok,t134288_ok]
  decide +kernel
def t95104 : CertTree := (.branch false t134281 [(2,t134282),(6,t134283),(9,t134284)])
theorem t95104_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,4,5,0] [] [] t95104 = true := by
  dsimp only [t95104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134281_ok,t134282_ok,t134283_ok,t134284_ok]
  decide +kernel
def t95103 : CertTree := (.branch false t134277 [(2,t134278),(4,t134279),(6,t134280)])
theorem t95103_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,0,4,5,8] [] [] t95103 = true := by
  dsimp only [t95103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134277_ok,t134278_ok,t134279_ok,t134280_ok]
  decide +kernel
def t95102 : CertTree := (.branch false t134273 [(2,t134274),(6,t134275),(9,t134276)])
theorem t95102_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,4,5,0] [] [] t95102 = true := by
  dsimp only [t95102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134273_ok,t134274_ok,t134275_ok,t134276_ok]
  decide +kernel
def t95101 : CertTree := (.branch false t134269 [(2,t134270),(3,t134271),(6,t134272)])
theorem t95101_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,0,4,5,7] [] [] t95101 = true := by
  dsimp only [t95101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134269_ok,t134270_ok,t134271_ok,t134272_ok]
  decide +kernel
def t95100 : CertTree := (.branch false t134265 [(2,t134266),(5,t134267),(6,t134268)])
theorem t95100_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,0,4,5,7] [] [] t95100 = true := by
  dsimp only [t95100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134265_ok,t134266_ok,t134267_ok,t134268_ok]
  decide +kernel
def t95099 : CertTree := (.branch false t134261 [(2,t134262),(6,t134263),(9,t134264)])
theorem t95099_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,4,5,0] [] [] t95099 = true := by
  dsimp only [t95099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134261_ok,t134262_ok,t134263_ok,t134264_ok]
  decide +kernel
def t95098 : CertTree := (.branch false t134257 [(2,t134258),(6,t134259),(9,t134260)])
theorem t95098_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,4,5,0] [] [] t95098 = true := by
  dsimp only [t95098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134257_ok,t134258_ok,t134259_ok,t134260_ok]
  decide +kernel
def t95097 : CertTree := (.branch false t134253 [(2,t134254),(4,t134255),(6,t134256)])
theorem t95097_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,0,4,5,7] [] [] t95097 = true := by
  dsimp only [t95097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134253_ok,t134254_ok,t134255_ok,t134256_ok]
  decide +kernel
def t95096 : CertTree := (.branch false t134249 [(2,t134250),(5,t134251),(6,t134252)])
theorem t95096_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,0,4,5,7] [] [] t95096 = true := by
  dsimp only [t95096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134249_ok,t134250_ok,t134251_ok,t134252_ok]
  decide +kernel
def t95095 : CertTree := (.branch false t134245 [(2,t134246),(4,t134247),(6,t134248)])
theorem t95095_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,0,4,5,8] [] [] t95095 = true := by
  dsimp only [t95095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134245_ok,t134246_ok,t134247_ok,t134248_ok]
  decide +kernel
def t95094 : CertTree := (.branch false t134241 [(2,t134242),(6,t134243),(9,t134244)])
theorem t95094_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,4,5,0] [] [] t95094 = true := by
  dsimp only [t95094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134241_ok,t134242_ok,t134243_ok,t134244_ok]
  decide +kernel
def t95093 : CertTree := (.branch false t134237 [(2,t134238),(6,t134239),(9,t134240)])
theorem t95093_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,4,5,0] [] [] t95093 = true := by
  dsimp only [t95093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134237_ok,t134238_ok,t134239_ok,t134240_ok]
  decide +kernel
def t57997 : CertTree := (.conflictDup 5 7 7 10)
theorem t57997_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,8,4,5,6] [] [] t57997 = true := by
  decide +kernel
def t57996 : CertTree := (.conflictDup 4 6 7 10)
theorem t57996_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,0,4,5,6] [] [] t57996 = true := by
  decide +kernel
def t57995 : CertTree := (.advance 7 9 t95108)
theorem t57995_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,0,4,5,6] [] [] t57995 = true := by
  dsimp only [t57995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95108_ok]
  decide +kernel
def t57994 : CertTree := (.conflictDup 0 3 8 10)
theorem t57994_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,0,4,5,6] [] [] t57994 = true := by
  decide +kernel
def t57993 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57993_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,0,4,5,6] [8] [] t57993 = true := by
  decide +kernel
def t57992 : CertTree := (.dual 10001 [(1667,p 0x78c628b1c318818c2),(1666,p 0xc630b1c318818c2),(3334,p 0x63182108)] [])
theorem t57992_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,8,4,5,6] [] [] t57992 = true := by
  decide +kernel
def t57991 : CertTree := (.conflictDup 4 6 7 10)
theorem t57991_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,0,4,5,6] [] [] t57991 = true := by
  decide +kernel
def t57990 : CertTree := (.conflictDup 3 5 7 10)
theorem t57990_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,0,4,5,6] [] [] t57990 = true := by
  decide +kernel
def t57989 : CertTree := (.conflictDup 0 3 8 10)
theorem t57989_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,0,4,5,6] [] [] t57989 = true := by
  decide +kernel
def t57988 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t57988_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,0,4,5,6] [8] [] t57988 = true := by
  decide +kernel
def t57987 : CertTree := (.dual 10000 [(1111,p 0x89a294824418820c2),(1111,p 0x69629481c318818c2),(4445,p 0x1a294a)] [])
theorem t57987_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,8,4,5,6] [] [] t57987 = true := by
  decide +kernel
def t57986 : CertTree := (.advance 7 9 t95107)
theorem t57986_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,0,4,5,6] [] [] t57986 = true := by
  dsimp only [t57986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95107_ok]
  decide +kernel
def t57985 : CertTree := (.conflictDup 3 5 7 10)
theorem t57985_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,0,4,5,6] [] [] t57985 = true := by
  decide +kernel
def t57984 : CertTree := (.conflictDup 0 3 8 10)
theorem t57984_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,0,4,5,6] [] [] t57984 = true := by
  decide +kernel
def t57983 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57983_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,0,4,5,6] [8] [] t57983 = true := by
  decide +kernel
def t57982 : CertTree := (.conflictDup 6 8 8 10)
theorem t57982_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,8,4,5,7] [] [] t57982 = true := by
  decide +kernel
def t57981 : CertTree := (.advance 7 9 t95106)
theorem t57981_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,0,4,5,7] [] [] t57981 = true := by
  dsimp only [t57981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95106_ok]
  decide +kernel
def t57980 : CertTree := (.advance 7 9 t95105)
theorem t57980_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,0,4,5,7] [] [] t57980 = true := by
  dsimp only [t57980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95105_ok]
  decide +kernel
def t57979 : CertTree := (.conflictDup 1 3 7 9)
theorem t57979_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,0,4,5,7] [] [] t57979 = true := by
  decide +kernel
def t57978 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57978_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,0,4,5,7] [8] [] t57978 = true := by
  decide +kernel
def t57977 : CertTree := (.conflictDup 4 6 8 10)
theorem t57977_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,4,5,8] [] [] t57977 = true := by
  decide +kernel
def t57976 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57976_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,8,4,5,0] [] [] t57976 = true := by
  decide +kernel
def t57975 : CertTree := (.advance 7 9 t95104)
theorem t57975_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,0,4,5,0] [] [] t57975 = true := by
  dsimp only [t57975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95104_ok]
  decide +kernel
def t57974 : CertTree := (.conflictDup 1 3 7 9)
theorem t57974_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,0,4,5,0] [] [] t57974 = true := by
  decide +kernel
def t57973 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57973_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,4,5,0] [8] [] t57973 = true := by
  decide +kernel
def t57972 : CertTree := (.advance 7 9 t95103)
theorem t57972_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,4,5,8] [] [] t57972 = true := by
  dsimp only [t57972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95103_ok]
  decide +kernel
def t57971 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57971_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,8,4,5,0] [] [] t57971 = true := by
  decide +kernel
def t57970 : CertTree := (.advance 7 9 t95102)
theorem t57970_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,0,4,5,0] [] [] t57970 = true := by
  dsimp only [t57970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95102_ok]
  decide +kernel
def t57969 : CertTree := (.conflictDup 1 3 7 9)
theorem t57969_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,0,4,5,0] [] [] t57969 = true := by
  decide +kernel
def t57968 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57968_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,4,5,0] [8] [] t57968 = true := by
  decide +kernel
def t57967 : CertTree := (.conflictDup 6 8 8 10)
theorem t57967_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,8,4,5,7] [] [] t57967 = true := by
  decide +kernel
def t57966 : CertTree := (.advance 7 9 t95101)
theorem t57966_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,0,4,5,7] [] [] t57966 = true := by
  dsimp only [t57966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95101_ok]
  decide +kernel
def t57965 : CertTree := (.advance 7 9 t95100)
theorem t57965_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,0,4,5,7] [] [] t57965 = true := by
  dsimp only [t57965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95100_ok]
  decide +kernel
def t57964 : CertTree := (.conflictDup 1 3 7 9)
theorem t57964_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,0,4,5,7] [] [] t57964 = true := by
  decide +kernel
def t57963 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t57963_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,0,4,5,7] [8] [] t57963 = true := by
  decide +kernel
def t57962 : CertTree := (.conflictDup 4 6 8 10)
theorem t57962_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,4,5,8] [] [] t57962 = true := by
  decide +kernel
def t57961 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57961_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,8,4,5,0] [] [] t57961 = true := by
  decide +kernel
def t57960 : CertTree := (.advance 7 9 t95099)
theorem t57960_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,0,4,5,0] [] [] t57960 = true := by
  dsimp only [t57960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95099_ok]
  decide +kernel
def t57959 : CertTree := (.conflictDup 1 3 7 9)
theorem t57959_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,0,4,5,0] [] [] t57959 = true := by
  decide +kernel
def t57958 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57958_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,4,5,0] [8] [] t57958 = true := by
  decide +kernel
def t57957 : CertTree := (.conflictDup 3 5 8 10)
theorem t57957_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,4,5,8] [] [] t57957 = true := by
  decide +kernel
def t57956 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t57956_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,8,4,5,0] [] [] t57956 = true := by
  decide +kernel
def t57955 : CertTree := (.advance 7 9 t95098)
theorem t57955_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,0,4,5,0] [] [] t57955 = true := by
  dsimp only [t57955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95098_ok]
  decide +kernel
def t57954 : CertTree := (.conflictDup 1 3 7 9)
theorem t57954_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,0,4,5,0] [] [] t57954 = true := by
  decide +kernel
def t57953 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t57953_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,4,5,0] [8] [] t57953 = true := by
  decide +kernel
def t57952 : CertTree := (.conflictDup 6 8 8 10)
theorem t57952_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,8,4,5,7] [] [] t57952 = true := by
  decide +kernel
def t57951 : CertTree := (.advance 7 9 t95097)
theorem t57951_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,0,4,5,7] [] [] t57951 = true := by
  dsimp only [t57951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95097_ok]
  decide +kernel
def t57950 : CertTree := (.advance 7 9 t95096)
theorem t57950_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,0,4,5,7] [] [] t57950 = true := by
  dsimp only [t57950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95096_ok]
  decide +kernel
def t57949 : CertTree := (.conflictDup 1 3 7 9)
theorem t57949_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,0,4,5,7] [] [] t57949 = true := by
  decide +kernel
def t57948 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57948_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,0,4,5,7] [8] [] t57948 = true := by
  decide +kernel
def t57947 : CertTree := (.advance 7 9 t95095)
theorem t57947_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,4,5,8] [] [] t57947 = true := by
  dsimp only [t57947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95095_ok]
  decide +kernel
def t57946 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57946_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,8,4,5,0] [] [] t57946 = true := by
  decide +kernel
def t57945 : CertTree := (.advance 7 9 t95094)
theorem t57945_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,0,4,5,0] [] [] t57945 = true := by
  dsimp only [t57945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95094_ok]
  decide +kernel
def t57944 : CertTree := (.conflictDup 1 3 7 9)
theorem t57944_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,0,4,5,0] [] [] t57944 = true := by
  decide +kernel
def t57943 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57943_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,4,5,0] [8] [] t57943 = true := by
  decide +kernel
def t57942 : CertTree := (.conflictDup 3 5 8 10)
theorem t57942_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,4,5,8] [] [] t57942 = true := by
  decide +kernel
def t57941 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t57941_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,8,4,5,0] [] [] t57941 = true := by
  decide +kernel
def t57940 : CertTree := (.advance 7 9 t95093)
theorem t57940_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,0,4,5,0] [] [] t57940 = true := by
  dsimp only [t57940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95093_ok]
  decide +kernel
def t57939 : CertTree := (.conflictDup 1 3 7 9)
theorem t57939_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,0,4,5,0] [] [] t57939 = true := by
  decide +kernel
def t57938 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t57938_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,4,5,0] [8] [] t57938 = true := by
  decide +kernel
def t29711 : CertTree := (.conflictDup 6 8 8 10)
theorem t29711_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,7,4,5,6] [] [] t29711 = true := by
  decide +kernel
def t29710 : CertTree := (.branch false t57993 [(2,t57994),(3,t57995),(4,t57996),(6,t57997)])
theorem t29710_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,0,4,5,6] [] [] t29710 = true := by
  dsimp only [t29710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57993_ok,t57994_ok,t57995_ok,t57996_ok,t57997_ok]
  decide +kernel
def t29709 : CertTree := (.branch false t57988 [(2,t57989),(3,t57990),(5,t57991),(6,t57992)])
theorem t29709_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,0,4,5,6] [] [] t29709 = true := by
  dsimp only [t29709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57988_ok,t57989_ok,t57990_ok,t57991_ok,t57992_ok]
  decide +kernel
def t29708 : CertTree := (.branch false t57983 [(2,t57984),(4,t57985),(5,t57986),(6,t57987)])
theorem t29708_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,0,4,5,6] [] [] t29708 = true := by
  dsimp only [t29708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57983_ok,t57984_ok,t57985_ok,t57986_ok,t57987_ok]
  decide +kernel
def t29707 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t29707_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,0,4,5,6] [] [] t29707 = true := by
  decide +kernel
def t29706 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t29706_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,0,4,5,6] [7] [] t29706 = true := by
  decide +kernel
def t29705 : CertTree := (.branch false t57978 [(2,t57979),(3,t57980),(4,t57981),(6,t57982)])
theorem t29705_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,4,5,7] [] [] t29705 = true := by
  dsimp only [t29705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57978_ok,t57979_ok,t57980_ok,t57981_ok,t57982_ok]
  decide +kernel
def t29704 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29704_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,7,4,5,0] [] [] t29704 = true := by
  decide +kernel
def t29703 : CertTree := (.branch false t57973 [(2,t57974),(3,t57975),(6,t57976),(9,t57977)])
theorem t29703_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,0,4,5,0] [] [] t29703 = true := by
  dsimp only [t29703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57973_ok,t57974_ok,t57975_ok,t57976_ok,t57977_ok]
  decide +kernel
def t29702 : CertTree := (.branch false t57968 [(2,t57969),(4,t57970),(6,t57971),(9,t57972)])
theorem t29702_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,0,4,5,0] [] [] t29702 = true := by
  dsimp only [t29702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57968_ok,t57969_ok,t57970_ok,t57971_ok,t57972_ok]
  decide +kernel
def t29701 : CertTree := (.dual 8 [(1,p 0x15294914a4111ce61a58a41842082102),(1,p 0x2a52924473986922106),(2,p 0x14a50739c294a),(1,p 0x5294)] [])
theorem t29701_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,0,4,5,0] [] [] t29701 = true := by
  decide +kernel
def t29700 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t29700_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,4,5,0] [7] [] t29700 = true := by
  decide +kernel
def t29699 : CertTree := (.branch false t57963 [(2,t57964),(3,t57965),(5,t57966),(6,t57967)])
theorem t29699_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,4,5,7] [] [] t29699 = true := by
  dsimp only [t29699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57963_ok,t57964_ok,t57965_ok,t57966_ok,t57967_ok]
  decide +kernel
def t29698 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c990628d2c518820c2),(4,p 0xa94a48a52078c628b1c318818c2),(4,p 0xa5282108)] [])
theorem t29698_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,7,4,5,0] [] [] t29698 = true := by
  decide +kernel
def t29697 : CertTree := (.branch false t57958 [(2,t57959),(3,t57960),(6,t57961),(9,t57962)])
theorem t29697_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,0,4,5,0] [] [] t29697 = true := by
  dsimp only [t29697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57958_ok,t57959_ok,t57960_ok,t57961_ok,t57962_ok]
  decide +kernel
def t29696 : CertTree := (.branch false t57953 [(2,t57954),(5,t57955),(6,t57956),(9,t57957)])
theorem t29696_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,0,4,5,0] [] [] t29696 = true := by
  dsimp only [t29696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57953_ok,t57954_ok,t57955_ok,t57956_ok,t57957_ok]
  decide +kernel
def t29695 : CertTree := (.dual 16 [(1,p 0x15294914a4134c831468a41852082902),(1,p 0xa94a48f3463142108),(5,p 0x2a52923c63182108),(1,p 0x52943c63182108)] [])
theorem t29695_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,0,4,5,0] [] [] t29695 = true := by
  decide +kernel
def t29694 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t29694_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,4,5,0] [7] [] t29694 = true := by
  decide +kernel
def t29693 : CertTree := (.branch false t57948 [(2,t57949),(4,t57950),(5,t57951),(6,t57952)])
theorem t29693_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,4,5,7] [] [] t29693 = true := by
  dsimp only [t29693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57948_ok,t57949_ok,t57950_ok,t57951_ok,t57952_ok]
  decide +kernel
def t29692 : CertTree := (.dual 10002 [(1000,p 0x15294914a40a51c99e314824418820c2),(667,p 0x15294914a40a51c89a294824418820c2),(333,p 0x1529491a294a),(2667,p 0xa528294a)] [])
theorem t29692_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,7,4,5,0] [] [] t29692 = true := by
  decide +kernel
def t29691 : CertTree := (.branch false t57943 [(2,t57944),(4,t57945),(6,t57946),(9,t57947)])
theorem t29691_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,0,4,5,0] [] [] t29691 = true := by
  dsimp only [t29691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57943_ok,t57944_ok,t57945_ok,t57946_ok,t57947_ok]
  decide +kernel
def t29690 : CertTree := (.branch false t57938 [(2,t57939),(5,t57940),(6,t57941),(9,t57942)])
theorem t29690_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,0,4,5,0] [] [] t29690 = true := by
  dsimp only [t29690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57938_ok,t57939_ok,t57940_ok,t57941_ok,t57942_ok]
  decide +kernel
def t29689 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29689_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,0,4,5,0] [] [] t29689 = true := by
  decide +kernel
def t29688 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29688_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,4,5,0] [7] [] t29688 = true := by
  decide +kernel
def t12290 : CertTree := (.branch false t29706 [(2,t29707),(3,t29708),(4,t29709),(5,t29710),(6,t29711)])
theorem t12290_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,4,5,6] [] [] t12290 = true := by
  dsimp only [t12290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29706_ok,t29707_ok,t29708_ok,t29709_ok,t29710_ok,t29711_ok]
  decide +kernel
def t12289 : CertTree := (.dual 9999 [(333,p 0x2a5292294814a39344d24418820c2),(667,p 0x2a5292294814a39334b24418820c2),(1333,p 0x15294914a40f34b1c318818c2),(2000,p 0x294a162108)] [])
theorem t12289_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,6,4,5,0] [] [] t12289 = true := by
  decide +kernel
def t12288 : CertTree := (.branch false t29700 [(2,t29701),(3,t29702),(4,t29703),(6,t29704),(9,t29705)])
theorem t12288_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,0,4,5,0] [] [] t12288 = true := by
  dsimp only [t12288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29700_ok,t29701_ok,t29702_ok,t29703_ok,t29704_ok,t29705_ok]
  decide +kernel
def t12287 : CertTree := (.branch false t29694 [(2,t29695),(3,t29696),(5,t29697),(6,t29698),(9,t29699)])
theorem t12287_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,0,4,5,0] [] [] t12287 = true := by
  dsimp only [t12287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29694_ok,t29695_ok,t29696_ok,t29697_ok,t29698_ok,t29699_ok]
  decide +kernel
def t12286 : CertTree := (.branch false t29688 [(2,t29689),(4,t29690),(5,t29691),(6,t29692),(9,t29693)])
theorem t12286_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,0,4,5,0] [] [] t12286 = true := by
  dsimp only [t12286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29688_ok,t29689_ok,t29690_ok,t29691_ok,t29692_ok,t29693_ok]
  decide +kernel
def t12285 : CertTree := (.conflictDup 0 3 7 9)
theorem t12285_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,0,4,5,0] [] [] t12285 = true := by
  decide +kernel
def t12284 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t12284_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,4,5,0] [6] [] t12284 = true := by
  decide +kernel
def t3843 : CertTree := (.dual 9 [(1,p 0x54a524aa679e58a41842082102),(1,p 0x1529492679e6922106),(1,p 0x54a52499e6962108),(1,p 0x54a52479a294a)] [])
theorem t3843_ok : checkTreeNode 11 72 6 [2,1,5,0,0,0,0,0,4,0] [] [] t3843 = true := by
  decide +kernel
def t3842 : CertTree := (.dual 30 [(1,p 0xa94a49555544f34518828c2),(2,p 0xa94a4955513cd2c418820c2),(2,p 0xa94a4953cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t3842_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,0,0,4,0] [5] [] t3842 = true := by
  decide +kernel
def t3840 : CertTree := (.branch false t12284 [(2,t12285),(3,t12286),(4,t12287),(5,t12288),(6,t12289),(9,t12290)])
theorem t3840_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,0,4,5,0] [] [] t3840 = true := by
  dsimp only [t3840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12284_ok,t12285_ok,t12286_ok,t12287_ok,t12288_ok,t12289_ok,t12290_ok]
  decide +kernel
end Pure11L72
