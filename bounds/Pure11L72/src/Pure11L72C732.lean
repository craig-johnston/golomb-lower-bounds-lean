import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230002 : CertTree := (.conflictDup 1 5 7 10)
theorem t230002_ok : checkTreeNode 11 72 18 [1,3,10,5,7,9,11,17,6,2] [] [] t230002 = true := by
  decide +kernel
def t230001 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230001_ok : checkTreeNode 11 72 18 [1,3,10,5,7,9,11,0,6,2] [17] [] t230001 = true := by
  decide +kernel
def t228988 : CertTree := (.conflictDup 0 4 6 10)
theorem t228988_ok : checkTreeNode 11 72 17 [1,3,16,5,9,12,10,7,6,2] [11] [] t228988 = true := by
  decide +kernel
def t228987 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228987_ok : checkTreeNode 11 72 17 [1,3,0,5,9,12,10,7,6,2] [16,11] [] t228987 = true := by
  decide +kernel
def t228986 : CertTree := (.branch false t230001 [(7,t230002)])
theorem t228986_ok : checkTreeNode 11 72 17 [1,3,10,5,7,9,11,0,6,2] [] [] t228986 = true := by
  dsimp only [t228986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230001_ok,t230002_ok]
  decide +kernel
def t226760 : CertTree := (.branch false t228987 [(2,t228988)])
theorem t226760_ok : checkTreeNode 11 72 16 [1,3,0,5,9,12,10,7,6,2] [11] [] t226760 = true := by
  dsimp only [t226760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228987_ok,t228988_ok]
  decide +kernel
def t226759 : CertTree := (.advance 4 6 t228986)
theorem t226759_ok : checkTreeNode 11 72 16 [1,3,10,5,7,9,11,0,6,2] [] [] t226759 = true := by
  dsimp only [t226759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228986_ok]
  decide +kernel
def t222412 : CertTree := (.advance 7 10 t226760)
theorem t222412_ok : checkTreeNode 11 72 15 [1,3,0,5,9,12,10,7,6,2] [11] [] t222412 = true := by
  dsimp only [t222412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226760_ok]
  decide +kernel
def t222411 : CertTree := (.conflictDup 1 3 7 10)
theorem t222411_ok : checkTreeNode 11 72 15 [1,3,14,5,7,11,10,9,6,2] [13] [] t222411 = true := by
  decide +kernel
def t222410 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222410_ok : checkTreeNode 11 72 15 [1,3,0,5,7,11,10,9,6,2] [14,13] [] t222410 = true := by
  decide +kernel
def t222409 : CertTree := (.conflictDup 2 4 7 9)
theorem t222409_ok : checkTreeNode 11 72 15 [1,3,14,5,7,11,9,13,6,2] [10] [] t222409 = true := by
  decide +kernel
def t222408 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222408_ok : checkTreeNode 11 72 15 [1,3,0,5,7,11,9,13,6,2] [14,10] [] t222408 = true := by
  decide +kernel
def t222407 : CertTree := (.advance 2 4 t226759)
theorem t222407_ok : checkTreeNode 11 72 15 [1,3,10,5,7,9,11,0,6,2] [] [] t222407 = true := by
  dsimp only [t222407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226759_ok]
  decide +kernel
def t212293 : CertTree := (.advance 3 5 t222412)
theorem t212293_ok : checkTreeNode 11 72 14 [1,3,0,5,9,12,10,7,6,2] [11] [] t212293 = true := by
  dsimp only [t212293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222412_ok]
  decide +kernel
def t212292 : CertTree := (.conflictDup 2 4 7 10)
theorem t212292_ok : checkTreeNode 11 72 14 [1,3,13,5,9,12,7,10,6,2] [11] [] t212292 = true := by
  decide +kernel
def t212291 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212291_ok : checkTreeNode 11 72 14 [1,3,0,5,9,12,7,10,6,2] [13,11] [] t212291 = true := by
  decide +kernel
def t212290 : CertTree := (.conflictDup 2 4 7 9)
theorem t212290_ok : checkTreeNode 11 72 14 [1,3,13,5,11,10,7,12,6,2] [9] [] t212290 = true := by
  decide +kernel
def t212289 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212289_ok : checkTreeNode 11 72 14 [1,3,0,5,11,10,7,12,6,2] [13,9] [] t212289 = true := by
  decide +kernel
def t212288 : CertTree := (.conflictDup 0 3 7 10)
theorem t212288_ok : checkTreeNode 11 72 14 [1,3,13,5,11,7,12,9,6,2] [10] [] t212288 = true := by
  decide +kernel
def t212287 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212287_ok : checkTreeNode 11 72 14 [1,3,0,5,11,7,12,9,6,2] [13,10] [] t212287 = true := by
  decide +kernel
def t212286 : CertTree := (.conflictDup 2 4 7 9)
theorem t212286_ok : checkTreeNode 11 72 14 [1,3,13,5,10,7,9,12,6,2] [11] [] t212286 = true := by
  decide +kernel
def t212285 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212285_ok : checkTreeNode 11 72 14 [1,3,0,5,10,7,9,12,6,2] [13,11] [] t212285 = true := by
  decide +kernel
def t212284 : CertTree := (.conflictDup 2 4 7 9)
theorem t212284_ok : checkTreeNode 11 72 14 [1,3,13,5,9,7,10,12,6,2] [11] [] t212284 = true := by
  decide +kernel
def t212283 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212283_ok : checkTreeNode 11 72 14 [1,3,0,5,9,7,10,12,6,2] [13,11] [] t212283 = true := by
  decide +kernel
def t212282 : CertTree := (.conflictDup 0 3 7 10)
theorem t212282_ok : checkTreeNode 11 72 14 [1,3,13,5,7,11,10,9,6,2] [] [] t212282 = true := by
  decide +kernel
def t212281 : CertTree := (.branch false t222410 [(2,t222411)])
theorem t212281_ok : checkTreeNode 11 72 14 [1,3,0,5,7,11,10,9,6,2] [13] [] t212281 = true := by
  dsimp only [t212281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222410_ok,t222411_ok]
  decide +kernel
def t212280 : CertTree := (.conflictDup 3 6 6 9)
theorem t212280_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,10,9,6,2] [11] [] t212280 = true := by
  decide +kernel
def t212279 : CertTree := (.conflictDup 0 3 7 10)
theorem t212279_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,10,9,6,2] [11] [] t212279 = true := by
  decide +kernel
def t212278 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212278_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,10,9,6,2] [13,11] [] t212278 = true := by
  decide +kernel
def t212277 : CertTree := (.conflictDup 3 6 6 9)
theorem t212277_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,9,10,6,2] [11] [] t212277 = true := by
  decide +kernel
def t212276 : CertTree := (.conflictDup 2 4 7 10)
theorem t212276_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,9,10,6,2] [11] [] t212276 = true := by
  decide +kernel
def t212275 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212275_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,9,10,6,2] [13,11] [] t212275 = true := by
  decide +kernel
def t212274 : CertTree := (.conflictDup 5 7 7 9)
theorem t212274_ok : checkTreeNode 11 72 14 [1,3,0,5,7,10,9,13,6,2] [11] [] t212274 = true := by
  decide +kernel
def t212273 : CertTree := (.conflictDup 0 3 4 6)
theorem t212273_ok : checkTreeNode 11 72 14 [1,3,13,5,7,10,9,0,6,2] [11] [] t212273 = true := by
  decide +kernel
def t212272 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212272_ok : checkTreeNode 11 72 14 [1,3,0,5,7,10,9,0,6,2] [13,11] [] t212272 = true := by
  decide +kernel
def t212271 : CertTree := (.branch false t222408 [(2,t222409)])
theorem t212271_ok : checkTreeNode 11 72 14 [1,3,0,5,7,11,9,13,6,2] [10] [] t212271 = true := by
  dsimp only [t212271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222408_ok,t222409_ok]
  decide +kernel
def t212270 : CertTree := (.conflictDup 2 4 4 6)
theorem t212270_ok : checkTreeNode 11 72 14 [1,3,13,5,7,11,9,0,6,2] [10] [] t212270 = true := by
  decide +kernel
def t212269 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212269_ok : checkTreeNode 11 72 14 [1,3,0,5,7,11,9,0,6,2] [13,10] [] t212269 = true := by
  decide +kernel
def t212268 : CertTree := (.conflictDup 3 6 7 10)
theorem t212268_ok : checkTreeNode 11 72 14 [1,3,0,5,7,9,10,13,6,2] [11] [] t212268 = true := by
  decide +kernel
def t212267 : CertTree := (.conflictDup 1 3 4 6)
theorem t212267_ok : checkTreeNode 11 72 14 [1,3,13,5,7,9,10,0,6,2] [11] [] t212267 = true := by
  decide +kernel
def t212266 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212266_ok : checkTreeNode 11 72 14 [1,3,0,5,7,9,10,0,6,2] [13,11] [] t212266 = true := by
  decide +kernel
def t212265 : CertTree := (.advance 0 3 t222407)
theorem t212265_ok : checkTreeNode 11 72 14 [1,3,10,5,7,9,11,0,6,2] [] [] t212265 = true := by
  dsimp only [t212265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222407_ok]
  decide +kernel
def t212264 : CertTree := (.conflictDup 3 6 7 10)
theorem t212264_ok : checkTreeNode 11 72 14 [1,3,0,5,7,9,11,13,6,2] [10] [] t212264 = true := by
  decide +kernel
def t212263 : CertTree := (.conflictDup 1 3 4 6)
theorem t212263_ok : checkTreeNode 11 72 14 [1,3,13,5,7,9,11,0,6,2] [10] [] t212263 = true := by
  decide +kernel
def t212262 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212262_ok : checkTreeNode 11 72 14 [1,3,0,5,7,9,11,0,6,2] [13,10] [] t212262 = true := by
  decide +kernel
def t192453 : CertTree := (.conflictDup 3 6 6 9)
theorem t192453_ok : checkTreeNode 11 72 13 [1,3,0,5,11,9,12,7,6,2] [10] [] t192453 = true := by
  decide +kernel
def t192452 : CertTree := (.conflictDup 1 3 7 10)
theorem t192452_ok : checkTreeNode 11 72 13 [1,3,12,5,11,9,0,7,6,2] [10] [] t192452 = true := by
  decide +kernel
def t192451 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192451_ok : checkTreeNode 11 72 13 [1,3,0,5,11,9,0,7,6,2] [12,10] [] t192451 = true := by
  decide +kernel
def t192450 : CertTree := (.advance 7 9 t212293)
theorem t192450_ok : checkTreeNode 11 72 13 [1,3,0,5,9,12,10,7,6,2] [11] [] t192450 = true := by
  dsimp only [t192450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212293_ok]
  decide +kernel
def t192449 : CertTree := (.conflictDup 1 3 7 10)
theorem t192449_ok : checkTreeNode 11 72 13 [1,3,12,5,9,0,10,7,6,2] [11] [] t192449 = true := by
  decide +kernel
def t192448 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192448_ok : checkTreeNode 11 72 13 [1,3,0,5,9,0,10,7,6,2] [12,11] [] t192448 = true := by
  decide +kernel
def t192447 : CertTree := (.conflictDup 4 6 6 8)
theorem t192447_ok : checkTreeNode 11 72 13 [1,3,0,5,9,10,12,7,6,2] [11] [] t192447 = true := by
  decide +kernel
def t192446 : CertTree := (.conflictDup 1 3 7 10)
theorem t192446_ok : checkTreeNode 11 72 13 [1,3,12,5,9,10,0,7,6,2] [11] [] t192446 = true := by
  decide +kernel
def t192445 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192445_ok : checkTreeNode 11 72 13 [1,3,0,5,9,10,0,7,6,2] [12,11] [] t192445 = true := by
  decide +kernel
def t192444 : CertTree := (.conflictDup 4 6 6 8)
theorem t192444_ok : checkTreeNode 11 72 13 [1,3,0,5,10,9,7,12,6,2] [11] [] t192444 = true := by
  decide +kernel
def t192443 : CertTree := (.conflictDup 0 3 5 7)
theorem t192443_ok : checkTreeNode 11 72 13 [1,3,12,5,10,9,7,0,6,2] [11] [] t192443 = true := by
  decide +kernel
def t192442 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192442_ok : checkTreeNode 11 72 13 [1,3,0,5,10,9,7,0,6,2] [12,11] [] t192442 = true := by
  decide +kernel
def t192441 : CertTree := (.conflictDup 3 5 7 9)
theorem t192441_ok : checkTreeNode 11 72 13 [1,3,0,5,12,9,7,11,6,2] [10] [] t192441 = true := by
  decide +kernel
def t192440 : CertTree := (.conflictDup 2 4 7 9)
theorem t192440_ok : checkTreeNode 11 72 13 [1,3,12,5,0,9,7,11,6,2] [10] [] t192440 = true := by
  decide +kernel
def t192439 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192439_ok : checkTreeNode 11 72 13 [1,3,0,5,0,9,7,11,6,2] [12,10] [] t192439 = true := by
  decide +kernel
def t192438 : CertTree := (.branch false t212291 [(2,t212292)])
theorem t192438_ok : checkTreeNode 11 72 13 [1,3,0,5,9,12,7,10,6,2] [11] [] t192438 = true := by
  dsimp only [t192438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212291_ok,t212292_ok]
  decide +kernel
def t192437 : CertTree := (.conflictDup 0 3 7 9)
theorem t192437_ok : checkTreeNode 11 72 13 [1,3,12,5,9,0,7,10,6,2] [11] [] t192437 = true := by
  decide +kernel
def t192436 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192436_ok : checkTreeNode 11 72 13 [1,3,0,5,9,0,7,10,6,2] [12,11] [] t192436 = true := by
  decide +kernel
def t192435 : CertTree := (.conflictDup 4 6 6 8)
theorem t192435_ok : checkTreeNode 11 72 13 [1,3,0,5,9,10,7,12,6,2] [11] [] t192435 = true := by
  decide +kernel
def t192434 : CertTree := (.conflictDup 2 4 5 7)
theorem t192434_ok : checkTreeNode 11 72 13 [1,3,12,5,9,10,7,0,6,2] [11] [] t192434 = true := by
  decide +kernel
def t192433 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192433_ok : checkTreeNode 11 72 13 [1,3,0,5,9,10,7,0,6,2] [12,11] [] t192433 = true := by
  decide +kernel
def t192432 : CertTree := (.conflictDup 5 7 7 10)
theorem t192432_ok : checkTreeNode 11 72 13 [1,3,0,5,9,12,7,11,6,2] [10] [] t192432 = true := by
  decide +kernel
def t192431 : CertTree := (.conflictDup 2 4 7 9)
theorem t192431_ok : checkTreeNode 11 72 13 [1,3,12,5,9,0,7,11,6,2] [10] [] t192431 = true := by
  decide +kernel
def t192430 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192430_ok : checkTreeNode 11 72 13 [1,3,0,5,9,0,7,11,6,2] [12,10] [] t192430 = true := by
  decide +kernel
def t192429 : CertTree := (.conflictDup 4 6 7 10)
theorem t192429_ok : checkTreeNode 11 72 13 [1,3,0,5,9,11,7,12,6,2] [10] [] t192429 = true := by
  decide +kernel
def t192428 : CertTree := (.conflictDup 1 4 4 6)
theorem t192428_ok : checkTreeNode 11 72 13 [1,3,12,5,9,11,7,0,6,2] [10] [] t192428 = true := by
  decide +kernel
def t192427 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192427_ok : checkTreeNode 11 72 13 [1,3,0,5,9,11,7,0,6,2] [12,10] [] t192427 = true := by
  decide +kernel
def t192426 : CertTree := (.branch false t212289 [(2,t212290)])
theorem t192426_ok : checkTreeNode 11 72 13 [1,3,0,5,11,10,7,12,6,2] [9] [] t192426 = true := by
  dsimp only [t192426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212289_ok,t212290_ok]
  decide +kernel
def t192425 : CertTree := (.conflictDup 2 4 5 7)
theorem t192425_ok : checkTreeNode 11 72 13 [1,3,12,5,11,10,7,0,6,2] [9] [] t192425 = true := by
  decide +kernel
def t192424 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192424_ok : checkTreeNode 11 72 13 [1,3,0,5,11,10,7,0,6,2] [12,9] [] t192424 = true := by
  decide +kernel
def t192423 : CertTree := (.conflictDup 5 7 7 10)
theorem t192423_ok : checkTreeNode 11 72 13 [1,3,0,5,10,12,7,11,6,2] [9] [] t192423 = true := by
  decide +kernel
def t192422 : CertTree := (.conflictDup 2 4 7 9)
theorem t192422_ok : checkTreeNode 11 72 13 [1,3,12,5,10,0,7,11,6,2] [9] [] t192422 = true := by
  decide +kernel
def t192421 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192421_ok : checkTreeNode 11 72 13 [1,3,0,5,10,0,7,11,6,2] [12,9] [] t192421 = true := by
  decide +kernel
def t192420 : CertTree := (.conflictDup 5 7 7 9)
theorem t192420_ok : checkTreeNode 11 72 13 [1,3,0,5,10,11,7,12,6,2] [9] [] t192420 = true := by
  decide +kernel
def t192419 : CertTree := (.conflictDup 0 4 4 6)
theorem t192419_ok : checkTreeNode 11 72 13 [1,3,12,5,10,11,7,0,6,2] [9] [] t192419 = true := by
  decide +kernel
def t192418 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192418_ok : checkTreeNode 11 72 13 [1,3,0,5,10,11,7,0,6,2] [12,9] [] t192418 = true := by
  decide +kernel
def t192417 : CertTree := (.conflictDup 3 5 7 10)
theorem t192417_ok : checkTreeNode 11 72 13 [1,3,0,5,12,7,11,9,6,2] [10] [] t192417 = true := by
  decide +kernel
def t192416 : CertTree := (.conflictDup 2 4 7 10)
theorem t192416_ok : checkTreeNode 11 72 13 [1,3,12,5,0,7,11,9,6,2] [10] [] t192416 = true := by
  decide +kernel
def t192415 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192415_ok : checkTreeNode 11 72 13 [1,3,0,5,0,7,11,9,6,2] [12,10] [] t192415 = true := by
  decide +kernel
def t192414 : CertTree := (.branch false t212287 [(2,t212288)])
theorem t192414_ok : checkTreeNode 11 72 13 [1,3,0,5,11,7,12,9,6,2] [10] [] t192414 = true := by
  dsimp only [t192414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212287_ok,t212288_ok]
  decide +kernel
def t192413 : CertTree := (.conflictDup 2 4 7 10)
theorem t192413_ok : checkTreeNode 11 72 13 [1,3,12,5,11,7,0,9,6,2] [10] [] t192413 = true := by
  decide +kernel
def t192412 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192412_ok : checkTreeNode 11 72 13 [1,3,0,5,11,7,0,9,6,2] [12,10] [] t192412 = true := by
  decide +kernel
def t192411 : CertTree := (.branch false t212285 [(2,t212286)])
theorem t192411_ok : checkTreeNode 11 72 13 [1,3,0,5,10,7,9,12,6,2] [11] [] t192411 = true := by
  dsimp only [t192411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212285_ok,t212286_ok]
  decide +kernel
def t192410 : CertTree := (.conflictDup 0 3 5 7)
theorem t192410_ok : checkTreeNode 11 72 13 [1,3,12,5,10,7,9,0,6,2] [11] [] t192410 = true := by
  decide +kernel
def t192409 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192409_ok : checkTreeNode 11 72 13 [1,3,0,5,10,7,9,0,6,2] [12,11] [] t192409 = true := by
  decide +kernel
def t192408 : CertTree := (.conflictDup 4 6 7 10)
theorem t192408_ok : checkTreeNode 11 72 13 [1,3,0,5,12,7,9,11,6,2] [10] [] t192408 = true := by
  decide +kernel
def t192407 : CertTree := (.conflictDup 2 4 7 9)
theorem t192407_ok : checkTreeNode 11 72 13 [1,3,12,5,0,7,9,11,6,2] [10] [] t192407 = true := by
  decide +kernel
def t192406 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192406_ok : checkTreeNode 11 72 13 [1,3,0,5,0,7,9,11,6,2] [12,10] [] t192406 = true := by
  decide +kernel
def t192405 : CertTree := (.branch false t212283 [(2,t212284)])
theorem t192405_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,10,12,6,2] [11] [] t192405 = true := by
  dsimp only [t192405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212283_ok,t212284_ok]
  decide +kernel
def t192404 : CertTree := (.conflictDup 2 4 5 7)
theorem t192404_ok : checkTreeNode 11 72 13 [1,3,12,5,9,7,10,0,6,2] [11] [] t192404 = true := by
  decide +kernel
def t192403 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192403_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,10,0,6,2] [12,11] [] t192403 = true := by
  decide +kernel
def t192402 : CertTree := (.conflictDup 5 7 7 10)
theorem t192402_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,12,11,6,2] [10] [] t192402 = true := by
  decide +kernel
def t192401 : CertTree := (.conflictDup 2 4 7 9)
theorem t192401_ok : checkTreeNode 11 72 13 [1,3,12,5,9,7,0,11,6,2] [10] [] t192401 = true := by
  decide +kernel
def t192400 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192400_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,0,11,6,2] [12,10] [] t192400 = true := by
  decide +kernel
def t192399 : CertTree := (.conflictDup 5 7 7 9)
theorem t192399_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,11,12,6,2] [10] [] t192399 = true := by
  decide +kernel
def t192398 : CertTree := (.conflictDup 0 3 4 6)
theorem t192398_ok : checkTreeNode 11 72 13 [1,3,12,5,9,7,11,0,6,2] [10] [] t192398 = true := by
  decide +kernel
def t192397 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192397_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,11,0,6,2] [12,10] [] t192397 = true := by
  decide +kernel
def t192396 : CertTree := (.conflictDup 4 6 7 9)
theorem t192396_ok : checkTreeNode 11 72 13 [1,3,0,5,11,7,10,12,6,2] [9] [] t192396 = true := by
  decide +kernel
def t192395 : CertTree := (.conflictDup 2 4 5 7)
theorem t192395_ok : checkTreeNode 11 72 13 [1,3,12,5,11,7,10,0,6,2] [9] [] t192395 = true := by
  decide +kernel
def t192394 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192394_ok : checkTreeNode 11 72 13 [1,3,0,5,11,7,10,0,6,2] [12,9] [] t192394 = true := by
  decide +kernel
def t192393 : CertTree := (.branch false t212281 [(2,t212282)])
theorem t192393_ok : checkTreeNode 11 72 13 [1,3,0,5,7,11,10,9,6,2] [] [] t192393 = true := by
  dsimp only [t192393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212281_ok,t212282_ok]
  decide +kernel
def t192392 : CertTree := (.branch false t212278 [(2,t212279),(5,t212280)])
theorem t192392_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,10,9,6,2] [11] [] t192392 = true := by
  dsimp only [t192392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212278_ok,t212279_ok,t212280_ok]
  decide +kernel
def t192391 : CertTree := (.branch false t212275 [(2,t212276),(5,t212277)])
theorem t192391_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,9,10,6,2] [11] [] t192391 = true := by
  dsimp only [t192391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212275_ok,t212276_ok,t212277_ok]
  decide +kernel
def t192390 : CertTree := (.branch false t212272 [(2,t212273),(7,t212274)])
theorem t192390_ok : checkTreeNode 11 72 13 [1,3,0,5,7,10,9,0,6,2] [11] [] t192390 = true := by
  dsimp only [t192390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212272_ok,t212273_ok,t212274_ok]
  decide +kernel
def t192389 : CertTree := (.branch false t212269 [(2,t212270),(7,t212271)])
theorem t192389_ok : checkTreeNode 11 72 13 [1,3,0,5,7,11,9,0,6,2] [10] [] t192389 = true := by
  dsimp only [t192389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212269_ok,t212270_ok,t212271_ok]
  decide +kernel
def t192388 : CertTree := (.branch false t212266 [(2,t212267),(7,t212268)])
theorem t192388_ok : checkTreeNode 11 72 13 [1,3,0,5,7,9,10,0,6,2] [11] [] t192388 = true := by
  dsimp only [t192388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212266_ok,t212267_ok,t212268_ok]
  decide +kernel
def t192387 : CertTree := (.advance 1 3 t212265)
theorem t192387_ok : checkTreeNode 11 72 13 [1,3,10,5,7,9,11,0,6,2] [] [] t192387 = true := by
  dsimp only [t192387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212265_ok]
  decide +kernel
def t192386 : CertTree := (.branch false t212262 [(2,t212263),(7,t212264)])
theorem t192386_ok : checkTreeNode 11 72 13 [1,3,0,5,7,9,11,0,6,2] [10] [] t192386 = true := by
  dsimp only [t192386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212262_ok,t212263_ok,t212264_ok]
  decide +kernel
def t163250 : CertTree := (.conflictDup 3 5 6 8)
theorem t163250_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,9,7,6,2] [] [] t163250 = true := by
  decide +kernel
def t163249 : CertTree := (.conflictDup 0 3 7 10)
theorem t163249_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,9,7,6,2] [] [] t163249 = true := by
  decide +kernel
def t163248 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163248_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,9,7,6,2] [11] [] t163248 = true := by
  decide +kernel
def t163247 : CertTree := (.conflictDup 3 6 6 10)
theorem t163247_ok : checkTreeNode 11 72 12 [1,3,0,5,11,9,10,7,6,2] [] [] t163247 = true := by
  decide +kernel
def t163246 : CertTree := (.conflictDup 0 3 7 10)
theorem t163246_ok : checkTreeNode 11 72 12 [1,3,11,5,0,9,10,7,6,2] [] [] t163246 = true := by
  decide +kernel
def t163245 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163245_ok : checkTreeNode 11 72 12 [1,3,0,5,0,9,10,7,6,2] [11] [] t163245 = true := by
  decide +kernel
def t163244 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163244_ok : checkTreeNode 11 72 12 [1,3,0,5,0,9,11,7,6,2] [10] [] t163244 = true := by
  decide +kernel
def t163243 : CertTree := (.branch false t192451 [(2,t192452),(6,t192453)])
theorem t163243_ok : checkTreeNode 11 72 12 [1,3,0,5,11,9,0,7,6,2] [10] [] t163243 = true := by
  dsimp only [t163243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192451_ok,t192452_ok,t192453_ok]
  decide +kernel
def t163242 : CertTree := (.conflictDup 0 3 7 10)
theorem t163242_ok : checkTreeNode 11 72 12 [1,3,11,5,0,9,0,7,6,2] [10] [] t163242 = true := by
  decide +kernel
def t163241 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163241_ok : checkTreeNode 11 72 12 [1,3,0,5,0,9,0,7,6,2] [11,10] [] t163241 = true := by
  decide +kernel
def t163240 : CertTree := (.conflictDup 3 6 6 10)
theorem t163240_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,10,7,6,2] [] [] t163240 = true := by
  decide +kernel
def t163239 : CertTree := (.conflictDup 0 3 7 10)
theorem t163239_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,10,7,6,2] [] [] t163239 = true := by
  decide +kernel
def t163238 : CertTree := (.branch false t192448 [(2,t192449),(5,t192450)])
theorem t163238_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,10,7,6,2] [11] [] t163238 = true := by
  dsimp only [t163238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192448_ok,t192449_ok,t192450_ok]
  decide +kernel
def t163237 : CertTree := (.conflictDup 3 6 6 9)
theorem t163237_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,11,7,6,2] [] [] t163237 = true := by
  decide +kernel
def t163236 : CertTree := (.conflictDup 0 3 7 10)
theorem t163236_ok : checkTreeNode 11 72 12 [1,3,11,5,9,10,0,7,6,2] [] [] t163236 = true := by
  decide +kernel
def t163235 : CertTree := (.branch false t192445 [(2,t192446),(6,t192447)])
theorem t163235_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,0,7,6,2] [11] [] t163235 = true := by
  dsimp only [t163235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192445_ok,t192446_ok,t192447_ok]
  decide +kernel
def t163234 : CertTree := (.conflictDup 4 6 7 10)
theorem t163234_ok : checkTreeNode 11 72 12 [1,3,0,5,10,9,7,11,6,2] [] [] t163234 = true := by
  decide +kernel
def t163233 : CertTree := (.conflictDup 2 4 5 7)
theorem t163233_ok : checkTreeNode 11 72 12 [1,3,11,5,10,9,7,0,6,2] [] [] t163233 = true := by
  decide +kernel
def t163232 : CertTree := (.branch false t192442 [(2,t192443),(7,t192444)])
theorem t163232_ok : checkTreeNode 11 72 12 [1,3,0,5,10,9,7,0,6,2] [11] [] t163232 = true := by
  dsimp only [t163232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192442_ok,t192443_ok,t192444_ok]
  decide +kernel
def t163231 : CertTree := (.conflictDup 0 4 7 10)
theorem t163231_ok : checkTreeNode 11 72 12 [1,3,10,5,0,9,7,11,6,2] [] [] t163231 = true := by
  decide +kernel
def t163230 : CertTree := (.conflictDup 3 5 5 7)
theorem t163230_ok : checkTreeNode 11 72 12 [1,3,10,5,11,9,7,0,6,2] [] [] t163230 = true := by
  decide +kernel
def t163229 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163229_ok : checkTreeNode 11 72 12 [1,3,10,5,0,9,7,0,6,2] [11] [] t163229 = true := by
  decide +kernel
def t163228 : CertTree := (.branch false t192439 [(2,t192440),(4,t192441)])
theorem t163228_ok : checkTreeNode 11 72 12 [1,3,0,5,0,9,7,11,6,2] [10] [] t163228 = true := by
  dsimp only [t163228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192439_ok,t192440_ok,t192441_ok]
  decide +kernel
def t163227 : CertTree := (.conflictDup 3 5 5 7)
theorem t163227_ok : checkTreeNode 11 72 12 [1,3,0,5,11,9,7,0,6,2] [10] [] t163227 = true := by
  decide +kernel
def t163226 : CertTree := (.conflictDup 2 4 5 7)
theorem t163226_ok : checkTreeNode 11 72 12 [1,3,11,5,0,9,7,0,6,2] [10] [] t163226 = true := by
  decide +kernel
def t163225 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163225_ok : checkTreeNode 11 72 12 [1,3,0,5,0,9,7,0,6,2] [11,10] [] t163225 = true := by
  decide +kernel
def t163224 : CertTree := (.conflictDup 5 7 7 10)
theorem t163224_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,7,10,6,2] [] [] t163224 = true := by
  decide +kernel
def t163223 : CertTree := (.conflictDup 2 4 7 9)
theorem t163223_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,7,10,6,2] [] [] t163223 = true := by
  decide +kernel
def t163222 : CertTree := (.branch false t192436 [(2,t192437),(5,t192438)])
theorem t163222_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,7,10,6,2] [11] [] t163222 = true := by
  dsimp only [t163222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192436_ok,t192437_ok,t192438_ok]
  decide +kernel
def t163221 : CertTree := (.conflictDup 4 6 7 10)
theorem t163221_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,7,11,6,2] [] [] t163221 = true := by
  decide +kernel
def t163220 : CertTree := (.conflictDup 1 4 4 6)
theorem t163220_ok : checkTreeNode 11 72 12 [1,3,11,5,9,10,7,0,6,2] [] [] t163220 = true := by
  decide +kernel
def t163219 : CertTree := (.branch false t192433 [(2,t192434),(7,t192435)])
theorem t163219_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,7,0,6,2] [11] [] t163219 = true := by
  dsimp only [t163219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192433_ok,t192434_ok,t192435_ok]
  decide +kernel
def t163218 : CertTree := (.branch false t192430 [(2,t192431),(5,t192432)])
theorem t163218_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,7,11,6,2] [10] [] t163218 = true := by
  dsimp only [t163218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192430_ok,t192431_ok,t192432_ok]
  decide +kernel
def t163217 : CertTree := (.branch false t192427 [(2,t192428),(7,t192429)])
theorem t163217_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,7,0,6,2] [10] [] t163217 = true := by
  dsimp only [t163217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192427_ok,t192428_ok,t192429_ok]
  decide +kernel
def t163216 : CertTree := (.conflictDup 1 3 3 5)
theorem t163216_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,7,0,6,2] [10] [] t163216 = true := by
  decide +kernel
def t163215 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163215_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,7,0,6,2] [11,10] [] t163215 = true := by
  decide +kernel
def t163214 : CertTree := (.conflictDup 1 4 7 9)
theorem t163214_ok : checkTreeNode 11 72 12 [1,3,9,5,10,0,7,11,6,2] [] [] t163214 = true := by
  decide +kernel
def t163213 : CertTree := (.conflictDup 0 4 5 7)
theorem t163213_ok : checkTreeNode 11 72 12 [1,3,9,5,10,11,7,0,6,2] [] [] t163213 = true := by
  decide +kernel
def t163212 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t163212_ok : checkTreeNode 11 72 12 [1,3,9,5,10,0,7,0,6,2] [11] [] t163212 = true := by
  decide +kernel
def t163211 : CertTree := (.conflictDup 5 7 7 9)
theorem t163211_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,7,11,6,2] [9] [] t163211 = true := by
  decide +kernel
def t163210 : CertTree := (.branch false t192424 [(2,t192425),(7,t192426)])
theorem t163210_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,7,0,6,2] [9] [] t163210 = true := by
  dsimp only [t163210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192424_ok,t192425_ok,t192426_ok]
  decide +kernel
def t163209 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163209_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,7,0,6,2] [9] [] t163209 = true := by
  decide +kernel
def t163208 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163208_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,7,0,6,2] [11,9] [] t163208 = true := by
  decide +kernel
def t163207 : CertTree := (.branch false t192421 [(2,t192422),(5,t192423)])
theorem t163207_ok : checkTreeNode 11 72 12 [1,3,0,5,10,0,7,11,6,2] [9] [] t163207 = true := by
  dsimp only [t163207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192421_ok,t192422_ok,t192423_ok]
  decide +kernel
def t163206 : CertTree := (.branch false t192418 [(2,t192419),(7,t192420)])
theorem t163206_ok : checkTreeNode 11 72 12 [1,3,0,5,10,11,7,0,6,2] [9] [] t163206 = true := by
  dsimp only [t163206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192418_ok,t192419_ok,t192420_ok]
  decide +kernel
def t163205 : CertTree := (.conflictDup 0 3 3 5)
theorem t163205_ok : checkTreeNode 11 72 12 [1,3,11,5,10,0,7,0,6,2] [9] [] t163205 = true := by
  decide +kernel
def t163204 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163204_ok : checkTreeNode 11 72 12 [1,3,0,5,10,0,7,0,6,2] [11,9] [] t163204 = true := by
  decide +kernel
def t163203 : CertTree := (.branch false t192415 [(2,t192416),(4,t192417)])
theorem t163203_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,11,9,6,2] [10] [] t163203 = true := by
  dsimp only [t163203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192415_ok,t192416_ok,t192417_ok]
  decide +kernel
def t163202 : CertTree := (.branch false t192412 [(2,t192413),(6,t192414)])
theorem t163202_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,0,9,6,2] [10] [] t163202 = true := by
  dsimp only [t163202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192412_ok,t192413_ok,t192414_ok]
  decide +kernel
def t163201 : CertTree := (.conflictDup 0 3 7 9)
theorem t163201_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,0,9,6,2] [10] [] t163201 = true := by
  decide +kernel
def t163200 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163200_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,0,9,6,2] [11,10] [] t163200 = true := by
  decide +kernel
def t163199 : CertTree := (.conflictDup 4 6 7 9)
theorem t163199_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,9,11,6,2] [] [] t163199 = true := by
  decide +kernel
def t163198 : CertTree := (.conflictDup 2 4 5 7)
theorem t163198_ok : checkTreeNode 11 72 12 [1,3,11,5,10,7,9,0,6,2] [] [] t163198 = true := by
  decide +kernel
def t163197 : CertTree := (.branch false t192409 [(2,t192410),(7,t192411)])
theorem t163197_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,9,0,6,2] [11] [] t163197 = true := by
  dsimp only [t163197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192409_ok,t192410_ok,t192411_ok]
  decide +kernel
def t163196 : CertTree := (.conflictDup 0 4 7 10)
theorem t163196_ok : checkTreeNode 11 72 12 [1,3,10,5,0,7,9,11,6,2] [] [] t163196 = true := by
  decide +kernel
def t163195 : CertTree := (.conflictDup 3 5 5 7)
theorem t163195_ok : checkTreeNode 11 72 12 [1,3,10,5,11,7,9,0,6,2] [] [] t163195 = true := by
  decide +kernel
def t163194 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163194_ok : checkTreeNode 11 72 12 [1,3,10,5,0,7,9,0,6,2] [11] [] t163194 = true := by
  decide +kernel
def t163193 : CertTree := (.branch false t192406 [(2,t192407),(4,t192408)])
theorem t163193_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,9,11,6,2] [10] [] t163193 = true := by
  dsimp only [t163193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192406_ok,t192407_ok,t192408_ok]
  decide +kernel
def t163192 : CertTree := (.conflictDup 3 5 5 7)
theorem t163192_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,9,0,6,2] [10] [] t163192 = true := by
  decide +kernel
def t163191 : CertTree := (.conflictDup 2 4 5 7)
theorem t163191_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,9,0,6,2] [10] [] t163191 = true := by
  decide +kernel
def t163190 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163190_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,9,0,6,2] [11,10] [] t163190 = true := by
  decide +kernel
def t163189 : CertTree := (.conflictDup 5 7 7 9)
theorem t163189_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,10,11,6,2] [] [] t163189 = true := by
  decide +kernel
def t163188 : CertTree := (.conflictDup 2 4 4 6)
theorem t163188_ok : checkTreeNode 11 72 12 [1,3,11,5,9,7,10,0,6,2] [] [] t163188 = true := by
  decide +kernel
def t163187 : CertTree := (.branch false t192403 [(2,t192404),(7,t192405)])
theorem t163187_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,10,0,6,2] [11] [] t163187 = true := by
  dsimp only [t163187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192403_ok,t192404_ok,t192405_ok]
  decide +kernel
def t163186 : CertTree := (.branch false t192400 [(2,t192401),(6,t192402)])
theorem t163186_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,0,11,6,2] [10] [] t163186 = true := by
  dsimp only [t163186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192400_ok,t192401_ok,t192402_ok]
  decide +kernel
def t163185 : CertTree := (.branch false t192397 [(2,t192398),(7,t192399)])
theorem t163185_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,11,0,6,2] [10] [] t163185 = true := by
  dsimp only [t163185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192397_ok,t192398_ok,t192399_ok]
  decide +kernel
def t163184 : CertTree := (.conflictDup 2 4 4 6)
theorem t163184_ok : checkTreeNode 11 72 12 [1,3,11,5,9,7,0,0,6,2] [10] [] t163184 = true := by
  decide +kernel
def t163183 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163183_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,0,0,6,2] [11,10] [] t163183 = true := by
  decide +kernel
def t163182 : CertTree := (.conflictDup 5 7 7 9)
theorem t163182_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,10,11,6,2] [9] [] t163182 = true := by
  decide +kernel
def t163181 : CertTree := (.branch false t192394 [(2,t192395),(7,t192396)])
theorem t163181_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,10,0,6,2] [9] [] t163181 = true := by
  dsimp only [t163181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192394_ok,t192395_ok,t192396_ok]
  decide +kernel
def t163180 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163180_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,10,0,6,2] [9] [] t163180 = true := by
  decide +kernel
def t163179 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163179_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,10,0,6,2] [11,9] [] t163179 = true := by
  decide +kernel
def t163178 : CertTree := (.advance 3 5 t192393)
theorem t163178_ok : checkTreeNode 11 72 12 [1,3,0,5,7,11,10,9,6,2] [] [] t163178 = true := by
  dsimp only [t163178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192393_ok]
  decide +kernel
def t163177 : CertTree := (.conflictDup 0 3 7 9)
theorem t163177_ok : checkTreeNode 11 72 12 [1,3,11,5,7,0,10,9,6,2] [] [] t163177 = true := by
  decide +kernel
def t163176 : CertTree := (.advance 3 5 t192392)
theorem t163176_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,10,9,6,2] [11] [] t163176 = true := by
  dsimp only [t163176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192392_ok]
  decide +kernel
def t163175 : CertTree := (.conflictDup 4 6 7 10)
theorem t163175_ok : checkTreeNode 11 72 12 [1,3,0,5,7,11,9,10,6,2] [] [] t163175 = true := by
  decide +kernel
def t163174 : CertTree := (.conflictDup 2 4 7 9)
theorem t163174_ok : checkTreeNode 11 72 12 [1,3,11,5,7,0,9,10,6,2] [] [] t163174 = true := by
  decide +kernel
def t163173 : CertTree := (.advance 3 5 t192391)
theorem t163173_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,9,10,6,2] [11] [] t163173 = true := by
  dsimp only [t163173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192391_ok]
  decide +kernel
def t163172 : CertTree := (.conflictDup 5 7 7 10)
theorem t163172_ok : checkTreeNode 11 72 12 [1,3,0,5,7,10,9,11,6,2] [] [] t163172 = true := by
  decide +kernel
def t163171 : CertTree := (.conflictDup 1 4 5 7)
theorem t163171_ok : checkTreeNode 11 72 12 [1,3,11,5,7,10,9,0,6,2] [] [] t163171 = true := by
  decide +kernel
def t163170 : CertTree := (.advance 3 5 t192390)
theorem t163170_ok : checkTreeNode 11 72 12 [1,3,0,5,7,10,9,0,6,2] [11] [] t163170 = true := by
  dsimp only [t163170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192390_ok]
  decide +kernel
def t163169 : CertTree := (.conflictDup 0 4 7 10)
theorem t163169_ok : checkTreeNode 11 72 12 [1,3,10,5,7,0,9,11,6,2] [] [] t163169 = true := by
  decide +kernel
def t163168 : CertTree := (.conflictDup 1 4 4 6)
theorem t163168_ok : checkTreeNode 11 72 12 [1,3,10,5,7,11,9,0,6,2] [] [] t163168 = true := by
  decide +kernel
def t163167 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t163167_ok : checkTreeNode 11 72 12 [1,3,10,5,7,0,9,0,6,2] [11] [] t163167 = true := by
  decide +kernel
def t163166 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t163166_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,9,11,6,2] [10] [] t163166 = true := by
  decide +kernel
def t163165 : CertTree := (.advance 3 5 t192389)
theorem t163165_ok : checkTreeNode 11 72 12 [1,3,0,5,7,11,9,0,6,2] [10] [] t163165 = true := by
  dsimp only [t163165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192389_ok]
  decide +kernel
def t163164 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t163164_ok : checkTreeNode 11 72 12 [1,3,11,5,7,0,9,0,6,2] [10] [] t163164 = true := by
  decide +kernel
def t163163 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163163_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,9,0,6,2] [11,10] [] t163163 = true := by
  decide +kernel
def t163162 : CertTree := (.conflictDup 5 7 7 10)
theorem t163162_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,10,11,6,2] [] [] t163162 = true := by
  decide +kernel
def t163161 : CertTree := (.conflictDup 1 4 5 7)
theorem t163161_ok : checkTreeNode 11 72 12 [1,3,11,5,7,9,10,0,6,2] [] [] t163161 = true := by
  decide +kernel
def t163160 : CertTree := (.advance 3 5 t192388)
theorem t163160_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,10,0,6,2] [11] [] t163160 = true := by
  dsimp only [t163160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192388_ok]
  decide +kernel
def t163159 : CertTree := (.conflictDup 0 4 7 10)
theorem t163159_ok : checkTreeNode 11 72 12 [1,3,10,5,7,9,0,11,6,2] [] [] t163159 = true := by
  decide +kernel
def t163158 : CertTree := (.advance 3 5 t192387)
theorem t163158_ok : checkTreeNode 11 72 12 [1,3,10,5,7,9,11,0,6,2] [] [] t163158 = true := by
  dsimp only [t163158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192387_ok]
  decide +kernel
def t163157 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t163157_ok : checkTreeNode 11 72 12 [1,3,10,5,7,9,0,0,6,2] [11] [] t163157 = true := by
  decide +kernel
def t163156 : CertTree := (.dual 10003 [(1429,p 0x2239cc2c418820c2),(4285,p 0x39ce)] [])
theorem t163156_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,0,11,6,2] [10] [] t163156 = true := by
  decide +kernel
def t163155 : CertTree := (.advance 3 5 t192386)
theorem t163155_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,11,0,6,2] [10] [] t163155 = true := by
  dsimp only [t163155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192386_ok]
  decide +kernel
def t163154 : CertTree := (.conflictDup 2 4 4 6)
theorem t163154_ok : checkTreeNode 11 72 12 [1,3,11,5,7,9,0,0,6,2] [10] [] t163154 = true := by
  decide +kernel
def t163153 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163153_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,0,0,6,2] [11,10] [] t163153 = true := by
  decide +kernel
def t126664 : CertTree := (.branch false t163248 [(2,t163249),(4,t163250)])
theorem t126664_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,9,7,6,2] [] [] t126664 = true := by
  dsimp only [t126664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163248_ok,t163249_ok,t163250_ok]
  decide +kernel
def t126663 : CertTree := (.conflictDup 3 5 7 10)
theorem t126663_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,9,7,6,2] [] [] t126663 = true := by
  decide +kernel
def t126662 : CertTree := (.conflictDup 2 4 7 10)
theorem t126662_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,9,7,6,2] [] [] t126662 = true := by
  decide +kernel
def t126661 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t126661_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,9,7,6,2] [10] [] t126661 = true := by
  decide +kernel
def t126660 : CertTree := (.branch false t163245 [(2,t163246),(4,t163247)])
theorem t126660_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,10,7,6,2] [] [] t126660 = true := by
  dsimp only [t126660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163245_ok,t163246_ok,t163247_ok]
  decide +kernel
def t126659 : CertTree := (.conflictDup 3 5 7 10)
theorem t126659_ok : checkTreeNode 11 72 11 [1,3,0,5,10,9,0,7,6,2] [] [] t126659 = true := by
  decide +kernel
def t126658 : CertTree := (.conflictDup 2 4 7 10)
theorem t126658_ok : checkTreeNode 11 72 11 [1,3,10,5,0,9,0,7,6,2] [] [] t126658 = true := by
  decide +kernel
def t126657 : CertTree := (.branch false t163241 [(2,t163242),(4,t163243),(6,t163244)])
theorem t126657_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,0,7,6,2] [10] [] t126657 = true := by
  dsimp only [t126657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163241_ok,t163242_ok,t163243_ok,t163244_ok]
  decide +kernel
def t126656 : CertTree := (.branch false t163238 [(2,t163239),(5,t163240)])
theorem t126656_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,10,7,6,2] [] [] t126656 = true := by
  dsimp only [t126656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163238_ok,t163239_ok,t163240_ok]
  decide +kernel
def t126655 : CertTree := (.branch false t163235 [(2,t163236),(6,t163237)])
theorem t126655_ok : checkTreeNode 11 72 11 [1,3,0,5,9,10,0,7,6,2] [] [] t126655 = true := by
  dsimp only [t126655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163235_ok,t163236_ok,t163237_ok]
  decide +kernel
def t126654 : CertTree := (.conflictDup 2 4 7 10)
theorem t126654_ok : checkTreeNode 11 72 11 [1,3,10,5,9,0,0,7,6,2] [] [] t126654 = true := by
  decide +kernel
def t126653 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t126653_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,0,7,6,2] [10] [] t126653 = true := by
  decide +kernel
def t126652 : CertTree := (.conflictDup 5 7 7 10)
theorem t126652_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,7,9,6,2] [] [] t126652 = true := by
  decide +kernel
def t126651 : CertTree := (.conflictDup 3 5 7 9)
theorem t126651_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,7,9,6,2] [] [] t126651 = true := by
  decide +kernel
def t126650 : CertTree := (.conflictDup 2 4 7 9)
theorem t126650_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,7,9,6,2] [] [] t126650 = true := by
  decide +kernel
def t126649 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t126649_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,7,9,6,2] [10] [] t126649 = true := by
  decide +kernel
def t126648 : CertTree := (.conflictDup 5 7 7 9)
theorem t126648_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,7,10,6,2] [] [] t126648 = true := by
  decide +kernel
def t126647 : CertTree := (.branch false t163232 [(2,t163233),(7,t163234)])
theorem t126647_ok : checkTreeNode 11 72 11 [1,3,0,5,10,9,7,0,6,2] [] [] t126647 = true := by
  dsimp only [t126647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163232_ok,t163233_ok,t163234_ok]
  decide +kernel
def t126646 : CertTree := (.branch false t163229 [(4,t163230),(7,t163231)])
theorem t126646_ok : checkTreeNode 11 72 11 [1,3,10,5,0,9,7,0,6,2] [] [] t126646 = true := by
  dsimp only [t126646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163229_ok,t163230_ok,t163231_ok]
  decide +kernel
def t126645 : CertTree := (.branch false t163225 [(2,t163226),(4,t163227),(7,t163228)])
theorem t126645_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,7,0,6,2] [10] [] t126645 = true := by
  dsimp only [t126645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163225_ok,t163226_ok,t163227_ok,t163228_ok]
  decide +kernel
def t126644 : CertTree := (.branch false t163222 [(2,t163223),(5,t163224)])
theorem t126644_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,7,10,6,2] [] [] t126644 = true := by
  dsimp only [t126644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163222_ok,t163223_ok,t163224_ok]
  decide +kernel
def t126643 : CertTree := (.branch false t163219 [(2,t163220),(7,t163221)])
theorem t126643_ok : checkTreeNode 11 72 11 [1,3,0,5,9,10,7,0,6,2] [] [] t126643 = true := by
  dsimp only [t126643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163219_ok,t163220_ok,t163221_ok]
  decide +kernel
def t126642 : CertTree := (.conflictDup 0 3 3 5)
theorem t126642_ok : checkTreeNode 11 72 11 [1,3,10,5,9,0,7,0,6,2] [] [] t126642 = true := by
  decide +kernel
def t126641 : CertTree := (.branch false t163215 [(2,t163216),(5,t163217),(7,t163218)])
theorem t126641_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,7,0,6,2] [10] [] t126641 = true := by
  dsimp only [t126641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163215_ok,t163216_ok,t163217_ok,t163218_ok]
  decide +kernel
def t126640 : CertTree := (.conflictDup 0 4 7 10)
theorem t126640_ok : checkTreeNode 11 72 11 [1,3,9,5,0,0,7,10,6,2] [] [] t126640 = true := by
  decide +kernel
def t126639 : CertTree := (.conflictDup 1 4 5 7)
theorem t126639_ok : checkTreeNode 11 72 11 [1,3,9,5,0,10,7,0,6,2] [] [] t126639 = true := by
  decide +kernel
def t126638 : CertTree := (.branch false t163212 [(5,t163213),(7,t163214)])
theorem t126638_ok : checkTreeNode 11 72 11 [1,3,9,5,10,0,7,0,6,2] [] [] t126638 = true := by
  dsimp only [t126638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163212_ok,t163213_ok,t163214_ok]
  decide +kernel
def t126637 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126637_ok : checkTreeNode 11 72 11 [1,3,9,5,0,0,7,0,6,2] [10] [] t126637 = true := by
  decide +kernel
def t126636 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t126636_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,7,10,6,2] [9] [] t126636 = true := by
  decide +kernel
def t126635 : CertTree := (.branch false t163208 [(2,t163209),(4,t163210),(7,t163211)])
theorem t126635_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,7,0,6,2] [9] [] t126635 = true := by
  dsimp only [t126635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163208_ok,t163209_ok,t163210_ok,t163211_ok]
  decide +kernel
def t126634 : CertTree := (.branch false t163204 [(2,t163205),(5,t163206),(7,t163207)])
theorem t126634_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,7,0,6,2] [9] [] t126634 = true := by
  dsimp only [t126634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163204_ok,t163205_ok,t163206_ok,t163207_ok]
  decide +kernel
def t126633 : CertTree := (.dual 10000 [(294,p 0x1529071e78a520528c2944),(1471,p 0x54841c79e2948),(588,p 0x29081e314a),(294,p 0x25081a294a),(882,p 0x1a294a)] [])
theorem t126633_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,7,0,6,2] [9] [] t126633 = true := by
  decide +kernel
def t126632 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126632_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,7,0,6,2] [10,9] [] t126632 = true := by
  decide +kernel
def t126631 : CertTree := (.conflictDup 5 7 7 10)
theorem t126631_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,10,9,6,2] [] [] t126631 = true := by
  decide +kernel
def t126630 : CertTree := (.conflictDup 4 6 7 10)
theorem t126630_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,0,9,6,2] [] [] t126630 = true := by
  decide +kernel
def t126629 : CertTree := (.conflictDup 2 4 7 9)
theorem t126629_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,0,9,6,2] [] [] t126629 = true := by
  decide +kernel
def t126628 : CertTree := (.branch false t163200 [(2,t163201),(4,t163202),(6,t163203)])
theorem t126628_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,9,6,2] [10] [] t126628 = true := by
  dsimp only [t126628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163200_ok,t163201_ok,t163202_ok,t163203_ok]
  decide +kernel
def t126627 : CertTree := (.conflictDup 5 7 7 9)
theorem t126627_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,9,10,6,2] [] [] t126627 = true := by
  decide +kernel
def t126626 : CertTree := (.branch false t163197 [(2,t163198),(7,t163199)])
theorem t126626_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,9,0,6,2] [] [] t126626 = true := by
  dsimp only [t126626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163197_ok,t163198_ok,t163199_ok]
  decide +kernel
def t126625 : CertTree := (.branch false t163194 [(4,t163195),(7,t163196)])
theorem t126625_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,9,0,6,2] [] [] t126625 = true := by
  dsimp only [t126625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163194_ok,t163195_ok,t163196_ok]
  decide +kernel
def t126624 : CertTree := (.branch false t163190 [(2,t163191),(4,t163192),(7,t163193)])
theorem t126624_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,9,0,6,2] [10] [] t126624 = true := by
  dsimp only [t126624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163190_ok,t163191_ok,t163192_ok,t163193_ok]
  decide +kernel
def t126623 : CertTree := (.conflictDup 4 6 7 9)
theorem t126623_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,10,6,2] [] [] t126623 = true := by
  decide +kernel
def t126622 : CertTree := (.branch false t163187 [(2,t163188),(7,t163189)])
theorem t126622_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,10,0,6,2] [] [] t126622 = true := by
  dsimp only [t126622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163187_ok,t163188_ok,t163189_ok]
  decide +kernel
def t126621 : CertTree := (.conflictDup 0 3 3 5)
theorem t126621_ok : checkTreeNode 11 72 11 [1,3,10,5,9,7,0,0,6,2] [] [] t126621 = true := by
  decide +kernel
def t126620 : CertTree := (.branch false t163183 [(2,t163184),(6,t163185),(7,t163186)])
theorem t126620_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,0,6,2] [10] [] t126620 = true := by
  dsimp only [t126620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163183_ok,t163184_ok,t163185_ok,t163186_ok]
  decide +kernel
def t126619 : CertTree := (.conflictDup 0 4 7 10)
theorem t126619_ok : checkTreeNode 11 72 11 [1,3,9,5,0,7,0,10,6,2] [] [] t126619 = true := by
  decide +kernel
def t126618 : CertTree := (.conflictDup 1 4 5 7)
theorem t126618_ok : checkTreeNode 11 72 11 [1,3,9,5,0,7,10,0,6,2] [] [] t126618 = true := by
  decide +kernel
def t126617 : CertTree := (.conflictDup 1 4 4 6)
theorem t126617_ok : checkTreeNode 11 72 11 [1,3,9,5,10,7,0,0,6,2] [] [] t126617 = true := by
  decide +kernel
def t126616 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t126616_ok : checkTreeNode 11 72 11 [1,3,9,5,0,7,0,0,6,2] [10] [] t126616 = true := by
  decide +kernel
def t126615 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t126615_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,10,6,2] [9] [] t126615 = true := by
  decide +kernel
def t126614 : CertTree := (.branch false t163179 [(2,t163180),(4,t163181),(7,t163182)])
theorem t126614_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,10,0,6,2] [9] [] t126614 = true := by
  dsimp only [t126614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163179_ok,t163180_ok,t163181_ok,t163182_ok]
  decide +kernel
def t126613 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t126613_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,0,0,6,2] [9] [] t126613 = true := by
  decide +kernel
def t126612 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t126612_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,0,0,6,2] [9] [] t126612 = true := by
  decide +kernel
def t126611 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t126611_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,0,6,2] [10,9] [] t126611 = true := by
  decide +kernel
def t126610 : CertTree := (.branch false t163176 [(2,t163177),(5,t163178)])
theorem t126610_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,10,9,6,2] [] [] t126610 = true := by
  dsimp only [t126610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163176_ok,t163177_ok,t163178_ok]
  decide +kernel
def t126609 : CertTree := (.conflictDup 4 6 7 10)
theorem t126609_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,0,9,6,2] [] [] t126609 = true := by
  decide +kernel
def t126608 : CertTree := (.conflictDup 2 4 7 9)
theorem t126608_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,0,9,6,2] [] [] t126608 = true := by
  decide +kernel
def t126607 : CertTree := (.dual 16 [(1,p 0x153c731431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t126607_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,0,9,6,2] [10] [] t126607 = true := by
  decide +kernel
def t126606 : CertTree := (.branch false t163173 [(2,t163174),(5,t163175)])
theorem t126606_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,10,6,2] [] [] t126606 = true := by
  dsimp only [t126606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163173_ok,t163174_ok,t163175_ok]
  decide +kernel
def t126605 : CertTree := (.branch false t163170 [(2,t163171),(7,t163172)])
theorem t126605_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,9,0,6,2] [] [] t126605 = true := by
  dsimp only [t126605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163170_ok,t163171_ok,t163172_ok]
  decide +kernel
def t126604 : CertTree := (.branch false t163167 [(5,t163168),(7,t163169)])
theorem t126604_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,9,0,6,2] [] [] t126604 = true := by
  dsimp only [t126604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163167_ok,t163168_ok,t163169_ok]
  decide +kernel
def t126603 : CertTree := (.branch false t163163 [(2,t163164),(5,t163165),(7,t163166)])
theorem t126603_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,0,6,2] [10] [] t126603 = true := by
  dsimp only [t126603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163163_ok,t163164_ok,t163165_ok,t163166_ok]
  decide +kernel
def t126602 : CertTree := (.conflictDup 4 6 7 9)
theorem t126602_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,10,6,2] [] [] t126602 = true := by
  decide +kernel
def t126601 : CertTree := (.branch false t163160 [(2,t163161),(7,t163162)])
theorem t126601_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,10,0,6,2] [] [] t126601 = true := by
  dsimp only [t126601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163160_ok,t163161_ok,t163162_ok]
  decide +kernel
def t126600 : CertTree := (.branch false t163157 [(6,t163158),(7,t163159)])
theorem t126600_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,0,0,6,2] [] [] t126600 = true := by
  dsimp only [t126600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163157_ok,t163158_ok,t163159_ok]
  decide +kernel
def t126599 : CertTree := (.branch false t163153 [(2,t163154),(6,t163155),(7,t163156)])
theorem t126599_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,0,6,2] [10] [] t126599 = true := by
  dsimp only [t126599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163153_ok,t163154_ok,t163155_ok,t163156_ok]
  decide +kernel
def t87468 : CertTree := (.branch false t126661 [(2,t126662),(4,t126663),(5,t126664)])
theorem t87468_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,9,7,6,2] [] [] t87468 = true := by
  dsimp only [t87468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126661_ok,t126662_ok,t126663_ok,t126664_ok]
  decide +kernel
def t87467 : CertTree := (.branch false t126657 [(2,t126658),(4,t126659),(6,t126660)])
theorem t87467_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,0,7,6,2] [] [] t87467 = true := by
  dsimp only [t87467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126657_ok,t126658_ok,t126659_ok,t126660_ok]
  decide +kernel
def t87466 : CertTree := (.branch false t126653 [(2,t126654),(5,t126655),(6,t126656)])
theorem t87466_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,0,7,6,2] [] [] t87466 = true := by
  dsimp only [t87466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126653_ok,t126654_ok,t126655_ok,t126656_ok]
  decide +kernel
def t87465 : CertTree := (.conflictDup 0 3 7 9)
theorem t87465_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,0,7,6,2] [] [] t87465 = true := by
  decide +kernel
def t87464 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t87464_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,0,7,6,2] [9] [] t87464 = true := by
  decide +kernel
def t87463 : CertTree := (.branch false t126649 [(2,t126650),(4,t126651),(5,t126652)])
theorem t87463_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,9,6,2] [] [] t87463 = true := by
  dsimp only [t87463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126649_ok,t126650_ok,t126651_ok,t126652_ok]
  decide +kernel
def t87462 : CertTree := (.branch false t126645 [(2,t126646),(4,t126647),(7,t126648)])
theorem t87462_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,7,0,6,2] [] [] t87462 = true := by
  dsimp only [t87462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126645_ok,t126646_ok,t126647_ok,t126648_ok]
  decide +kernel
def t87461 : CertTree := (.branch false t126641 [(2,t126642),(5,t126643),(7,t126644)])
theorem t87461_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,7,0,6,2] [] [] t87461 = true := by
  dsimp only [t87461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126641_ok,t126642_ok,t126643_ok,t126644_ok]
  decide +kernel
def t87460 : CertTree := (.branch false t126637 [(4,t126638),(5,t126639),(7,t126640)])
theorem t87460_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,7,0,6,2] [] [] t87460 = true := by
  dsimp only [t87460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126637_ok,t126638_ok,t126639_ok,t126640_ok]
  decide +kernel
def t87459 : CertTree := (.branch false t126632 [(2,t126633),(4,t126634),(5,t126635),(7,t126636)])
theorem t87459_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,0,6,2] [9] [] t87459 = true := by
  dsimp only [t87459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126632_ok,t126633_ok,t126634_ok,t126635_ok,t126636_ok]
  decide +kernel
def t87458 : CertTree := (.branch false t126628 [(2,t126629),(4,t126630),(6,t126631)])
theorem t87458_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,9,6,2] [] [] t87458 = true := by
  dsimp only [t87458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126628_ok,t126629_ok,t126630_ok,t126631_ok]
  decide +kernel
def t87457 : CertTree := (.branch false t126624 [(2,t126625),(4,t126626),(7,t126627)])
theorem t87457_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,9,0,6,2] [] [] t87457 = true := by
  dsimp only [t87457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126624_ok,t126625_ok,t126626_ok,t126627_ok]
  decide +kernel
def t87456 : CertTree := (.branch false t126620 [(2,t126621),(6,t126622),(7,t126623)])
theorem t87456_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,0,0,6,2] [] [] t87456 = true := by
  dsimp only [t87456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126620_ok,t126621_ok,t126622_ok,t126623_ok]
  decide +kernel
def t87455 : CertTree := (.branch false t126616 [(4,t126617),(6,t126618),(7,t126619)])
theorem t87455_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,0,0,6,2] [] [] t87455 = true := by
  dsimp only [t87455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126616_ok,t126617_ok,t126618_ok,t126619_ok]
  decide +kernel
def t87454 : CertTree := (.branch false t126611 [(2,t126612),(4,t126613),(6,t126614),(7,t126615)])
theorem t87454_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,0,6,2] [9] [] t87454 = true := by
  dsimp only [t87454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126611_ok,t126612_ok,t126613_ok,t126614_ok,t126615_ok]
  decide +kernel
def t87453 : CertTree := (.branch false t126607 [(2,t126608),(5,t126609),(6,t126610)])
theorem t87453_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,9,6,2] [] [] t87453 = true := by
  dsimp only [t87453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126607_ok,t126608_ok,t126609_ok,t126610_ok]
  decide +kernel
def t87452 : CertTree := (.branch false t126603 [(2,t126604),(5,t126605),(7,t126606)])
theorem t87452_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,9,0,6,2] [] [] t87452 = true := by
  dsimp only [t87452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126603_ok,t126604_ok,t126605_ok,t126606_ok]
  decide +kernel
def t87451 : CertTree := (.branch false t126599 [(2,t126600),(6,t126601),(7,t126602)])
theorem t87451_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,0,0,6,2] [] [] t87451 = true := by
  dsimp only [t87451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126599_ok,t126600_ok,t126601_ok,t126602_ok]
  decide +kernel
def t87450 : CertTree := (.conflictDup 1 3 3 5)
theorem t87450_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,0,0,6,2] [] [] t87450 = true := by
  decide +kernel
def t87449 : CertTree := (.dual 10002 [(1667,p 0x5513c6314318824418820c2),(3333,p 0x89e318c)] [])
theorem t87449_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,0,6,2] [9] [] t87449 = true := by
  decide +kernel
def t52491 : CertTree := (.branch false t87464 [(2,t87465),(4,t87466),(5,t87467),(6,t87468)])
theorem t52491_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,7,6,2] [] [] t52491 = true := by
  dsimp only [t52491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87464_ok,t87465_ok,t87466_ok,t87467_ok,t87468_ok]
  decide +kernel
def t52490 : CertTree := (.branch false t87459 [(2,t87460),(4,t87461),(5,t87462),(7,t87463)])
theorem t52490_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,7,0,6,2] [] [] t52490 = true := by
  dsimp only [t52490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87459_ok,t87460_ok,t87461_ok,t87462_ok,t87463_ok]
  decide +kernel
def t52489 : CertTree := (.branch false t87454 [(2,t87455),(4,t87456),(6,t87457),(7,t87458)])
theorem t52489_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,0,6,2] [] [] t52489 = true := by
  dsimp only [t52489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87454_ok,t87455_ok,t87456_ok,t87457_ok,t87458_ok]
  decide +kernel
def t52488 : CertTree := (.branch false t87449 [(2,t87450),(5,t87451),(6,t87452),(7,t87453)])
theorem t52488_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,0,6,2] [] [] t52488 = true := by
  dsimp only [t52488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87449_ok,t87450_ok,t87451_ok,t87452_ok,t87453_ok]
  decide +kernel
def t26895 : CertTree := (.advance 8 10 t52491)
theorem t26895_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,7,6,2] [] [] t26895 = true := by
  dsimp only [t26895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52491_ok]
  decide +kernel
def t26894 : CertTree := (.advance 8 10 t52490)
theorem t26894_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,7,0,6,2] [] [] t26894 = true := by
  dsimp only [t26894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52490_ok]
  decide +kernel
def t26893 : CertTree := (.advance 8 10 t52489)
theorem t26893_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,0,0,6,2] [] [] t26893 = true := by
  dsimp only [t26893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52489_ok]
  decide +kernel
def t26892 : CertTree := (.advance 8 10 t52488)
theorem t26892_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,0,0,6,2] [] [] t26892 = true := by
  dsimp only [t26892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52488_ok]
  decide +kernel
def t26891 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t26891_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,0,0,6,2] [] [] t26891 = true := by
  decide +kernel
def t26890 : CertTree := (.dual 1 [(1,p 0x44f34529418c6)] [])
theorem t26890_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,0,6,2] [7] [] t26890 = true := by
  decide +kernel
def t11072 : CertTree := (.branch false t26890 [(2,t26891),(4,t26892),(5,t26893),(6,t26894),(7,t26895)])
theorem t11072_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,0,6,2] [] [] t11072 = true := by
  dsimp only [t11072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26890_ok,t26891_ok,t26892_ok,t26893_ok,t26894_ok,t26895_ok]
  decide +kernel
end Pure11L72
