import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230439 : CertTree := (.conflictDup 2 4 5 8)
theorem t230439_ok : checkTreeNode 11 72 19 [1,6,18,3,11,12,4,5,8,2] [] [] t230439 = true := by
  decide +kernel
def t230438 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t230438_ok : checkTreeNode 11 72 19 [1,6,0,3,11,12,4,5,8,2] [18] [] t230438 = true := by
  decide +kernel
def t230060 : CertTree := (.branch false t230438 [(2,t230439)])
theorem t230060_ok : checkTreeNode 11 72 18 [1,6,0,3,11,12,4,5,8,2] [] [] t230060 = true := by
  dsimp only [t230060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230438_ok,t230439_ok]
  decide +kernel
def t229139 : CertTree := (.conflictDup 2 4 6 10)
theorem t229139_ok : checkTreeNode 11 72 17 [1,10,16,3,6,14,4,8,5,2] [] [] t229139 = true := by
  decide +kernel
def t229138 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229138_ok : checkTreeNode 11 72 17 [1,10,0,3,6,14,4,8,5,2] [16] [] t229138 = true := by
  decide +kernel
def t229137 : CertTree := (.advance 6 9 t230060)
theorem t229137_ok : checkTreeNode 11 72 17 [1,6,0,3,11,12,4,5,8,2] [] [] t229137 = true := by
  dsimp only [t229137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230060_ok]
  decide +kernel
def t227003 : CertTree := (.branch false t229138 [(2,t229139)])
theorem t227003_ok : checkTreeNode 11 72 16 [1,10,0,3,6,14,4,8,5,2] [] [] t227003 = true := by
  dsimp only [t227003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229138_ok,t229139_ok]
  decide +kernel
def t227002 : CertTree := (.conflictDup 2 5 7 10)
theorem t227002_ok : checkTreeNode 11 72 16 [1,10,13,3,6,8,4,15,5,2] [] [] t227002 = true := by
  decide +kernel
def t227001 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227001_ok : checkTreeNode 11 72 16 [1,10,13,3,6,8,4,0,5,2] [15] [] t227001 = true := by
  decide +kernel
def t227000 : CertTree := (.advance 5 7 t229137)
theorem t227000_ok : checkTreeNode 11 72 16 [1,6,0,3,11,12,4,5,8,2] [] [] t227000 = true := by
  dsimp only [t227000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229137_ok]
  decide +kernel
def t226999 : CertTree := (.conflictDup 2 5 7 10)
theorem t226999_ok : checkTreeNode 11 72 16 [1,6,15,3,8,5,4,14,10,2] [] [] t226999 = true := by
  decide +kernel
def t226998 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226998_ok : checkTreeNode 11 72 16 [1,6,0,3,8,5,4,14,10,2] [15] [] t226998 = true := by
  decide +kernel
def t222888 : CertTree := (.advance 7 10 t227003)
theorem t222888_ok : checkTreeNode 11 72 15 [1,10,0,3,6,14,4,8,5,2] [] [] t222888 = true := by
  dsimp only [t222888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227003_ok]
  decide +kernel
def t222887 : CertTree := (.conflictDup 2 4 6 9)
theorem t222887_ok : checkTreeNode 11 72 15 [1,10,14,3,6,0,4,8,5,2] [] [] t222887 = true := by
  decide +kernel
def t222886 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t222886_ok : checkTreeNode 11 72 15 [1,10,0,3,6,0,4,8,5,2] [14] [] t222886 = true := by
  decide +kernel
def t222885 : CertTree := (.branch false t227001 [(7,t227002)])
theorem t222885_ok : checkTreeNode 11 72 15 [1,10,13,3,6,8,4,0,5,2] [] [] t222885 = true := by
  dsimp only [t222885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227001_ok,t227002_ok]
  decide +kernel
def t222884 : CertTree := (.advance 7 10 t227000)
theorem t222884_ok : checkTreeNode 11 72 15 [1,6,0,3,11,12,4,5,8,2] [] [] t222884 = true := by
  dsimp only [t222884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227000_ok]
  decide +kernel
def t222883 : CertTree := (.branch false t226998 [(2,t226999)])
theorem t222883_ok : checkTreeNode 11 72 15 [1,6,0,3,8,5,4,14,10,2] [] [] t222883 = true := by
  dsimp only [t222883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226998_ok,t226999_ok]
  decide +kernel
def t222882 : CertTree := (.conflictDup 2 4 4 7)
theorem t222882_ok : checkTreeNode 11 72 15 [1,6,14,3,8,5,4,0,10,2] [] [] t222882 = true := by
  decide +kernel
def t222881 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t222881_ok : checkTreeNode 11 72 15 [1,6,0,3,8,5,4,0,10,2] [14] [] t222881 = true := by
  decide +kernel
def t222880 : CertTree := (.conflictDup 4 6 6 10)
theorem t222880_ok : checkTreeNode 11 72 15 [1,11,0,3,5,14,4,6,7,2] [] [] t222880 = true := by
  decide +kernel
def t222879 : CertTree := (.conflictDup 2 4 6 9)
theorem t222879_ok : checkTreeNode 11 72 15 [1,11,14,3,5,0,4,6,7,2] [] [] t222879 = true := by
  decide +kernel
def t222878 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t222878_ok : checkTreeNode 11 72 15 [1,11,0,3,5,0,4,6,7,2] [14] [] t222878 = true := by
  decide +kernel
def t213289 : CertTree := (.conflictDup 2 5 7 10)
theorem t213289_ok : checkTreeNode 11 72 14 [1,0,9,3,8,6,4,13,5,2] [] [] t213289 = true := by
  decide +kernel
def t213288 : CertTree := (.conflictDup 0 2 4 6)
theorem t213288_ok : checkTreeNode 11 72 14 [1,13,9,3,8,6,4,0,5,2] [] [] t213288 = true := by
  decide +kernel
def t213287 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213287_ok : checkTreeNode 11 72 14 [1,0,9,3,8,6,4,0,5,2] [13] [] t213287 = true := by
  decide +kernel
def t213286 : CertTree := (.conflictDup 2 5 7 10)
theorem t213286_ok : checkTreeNode 11 72 14 [1,0,8,3,9,6,4,13,5,2] [] [] t213286 = true := by
  decide +kernel
def t213285 : CertTree := (.conflictDup 0 3 3 7)
theorem t213285_ok : checkTreeNode 11 72 14 [1,13,8,3,9,6,4,0,5,2] [] [] t213285 = true := by
  decide +kernel
def t213284 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213284_ok : checkTreeNode 11 72 14 [1,0,8,3,9,6,4,0,5,2] [13] [] t213284 = true := by
  decide +kernel
def t213283 : CertTree := (.branch false t222886 [(2,t222887),(5,t222888)])
theorem t213283_ok : checkTreeNode 11 72 14 [1,10,0,3,6,0,4,8,5,2] [] [] t213283 = true := by
  dsimp only [t213283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222886_ok,t222887_ok,t222888_ok]
  decide +kernel
def t213282 : CertTree := (.conflictDup 4 7 7 9)
theorem t213282_ok : checkTreeNode 11 72 14 [1,10,0,3,6,8,4,13,5,2] [] [] t213282 = true := by
  decide +kernel
def t213281 : CertTree := (.advance 4 6 t222885)
theorem t213281_ok : checkTreeNode 11 72 14 [1,10,13,3,6,8,4,0,5,2] [] [] t213281 = true := by
  dsimp only [t213281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222885_ok]
  decide +kernel
def t213280 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213280_ok : checkTreeNode 11 72 14 [1,10,0,3,6,8,4,0,5,2] [13] [] t213280 = true := by
  decide +kernel
def t213279 : CertTree := (.conflictDup 0 4 7 10)
theorem t213279_ok : checkTreeNode 11 72 14 [1,10,6,3,0,8,4,13,5,2] [] [] t213279 = true := by
  decide +kernel
def t213278 : CertTree := (.conflictDup 1 3 3 5)
theorem t213278_ok : checkTreeNode 11 72 14 [1,10,6,3,13,8,4,0,5,2] [] [] t213278 = true := by
  decide +kernel
def t213277 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t213277_ok : checkTreeNode 11 72 14 [1,10,6,3,0,8,4,0,5,2] [13] [] t213277 = true := by
  decide +kernel
def t213276 : CertTree := (.advance 3 5 t222884)
theorem t213276_ok : checkTreeNode 11 72 14 [1,6,0,3,11,12,4,5,8,2] [] [] t213276 = true := by
  dsimp only [t213276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222884_ok]
  decide +kernel
def t213275 : CertTree := (.conflictDup 5 7 7 10)
theorem t213275_ok : checkTreeNode 11 72 14 [1,6,0,3,8,13,4,5,10,2] [] [] t213275 = true := by
  decide +kernel
def t213274 : CertTree := (.conflictDup 1 3 6 9)
theorem t213274_ok : checkTreeNode 11 72 14 [1,6,13,3,8,0,4,5,10,2] [] [] t213274 = true := by
  decide +kernel
def t213273 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213273_ok : checkTreeNode 11 72 14 [1,6,0,3,8,0,4,5,10,2] [13] [] t213273 = true := by
  decide +kernel
def t213272 : CertTree := (.conflictDup 1 4 7 10)
theorem t213272_ok : checkTreeNode 11 72 14 [1,11,7,3,0,5,4,13,6,2] [] [] t213272 = true := by
  decide +kernel
def t213271 : CertTree := (.conflictDup 0 4 4 7)
theorem t213271_ok : checkTreeNode 11 72 14 [1,11,7,3,13,5,4,0,6,2] [] [] t213271 = true := by
  decide +kernel
def t213270 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213270_ok : checkTreeNode 11 72 14 [1,11,7,3,0,5,4,0,6,2] [13] [] t213270 = true := by
  decide +kernel
def t213269 : CertTree := (.branch false t222881 [(2,t222882),(7,t222883)])
theorem t213269_ok : checkTreeNode 11 72 14 [1,6,0,3,8,5,4,0,10,2] [] [] t213269 = true := by
  dsimp only [t213269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222881_ok,t222882_ok,t222883_ok]
  decide +kernel
def t213268 : CertTree := (.conflictDup 1 4 6 8)
theorem t213268_ok : checkTreeNode 11 72 14 [1,6,8,3,0,5,4,13,10,2] [] [] t213268 = true := by
  decide +kernel
def t213267 : CertTree := (.conflictDup 0 4 4 6)
theorem t213267_ok : checkTreeNode 11 72 14 [1,6,8,3,13,5,4,0,10,2] [] [] t213267 = true := by
  decide +kernel
def t213266 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213266_ok : checkTreeNode 11 72 14 [1,6,8,3,0,5,4,0,10,2] [13] [] t213266 = true := by
  decide +kernel
def t213265 : CertTree := (.branch false t222878 [(2,t222879),(5,t222880)])
theorem t213265_ok : checkTreeNode 11 72 14 [1,11,0,3,5,0,4,6,7,2] [] [] t213265 = true := by
  dsimp only [t213265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222878_ok,t222879_ok,t222880_ok]
  decide +kernel
def t213264 : CertTree := (.conflictDup 5 7 7 9)
theorem t213264_ok : checkTreeNode 11 72 14 [1,0,6,3,5,13,4,7,10,2] [] [] t213264 = true := by
  decide +kernel
def t213263 : CertTree := (.conflictDup 1 3 7 10)
theorem t213263_ok : checkTreeNode 11 72 14 [1,13,6,3,5,0,4,7,10,2] [] [] t213263 = true := by
  decide +kernel
def t213262 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t213262_ok : checkTreeNode 11 72 14 [1,0,6,3,5,0,4,7,10,2] [13] [] t213262 = true := by
  decide +kernel
def t213261 : CertTree := (.conflictDup 0 4 7 10)
theorem t213261_ok : checkTreeNode 11 72 14 [1,6,13,3,5,10,4,12,9,2] [] [] t213261 = true := by
  decide +kernel
def t213260 : CertTree := (.dual 13 [(1,p 0x3c618830c2)] [])
theorem t213260_ok : checkTreeNode 11 72 14 [1,6,0,3,5,10,4,12,9,2] [13] [] t213260 = true := by
  decide +kernel
def t194359 : CertTree := (.branch false t213287 [(1,t213288),(7,t213289)])
theorem t194359_ok : checkTreeNode 11 72 13 [1,0,9,3,8,6,4,0,5,2] [] [] t194359 = true := by
  dsimp only [t194359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213287_ok,t213288_ok,t213289_ok]
  decide +kernel
def t194358 : CertTree := (.branch false t213284 [(1,t213285),(7,t213286)])
theorem t194358_ok : checkTreeNode 11 72 13 [1,0,8,3,9,6,4,0,5,2] [] [] t194358 = true := by
  dsimp only [t194358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213284_ok,t213285_ok,t213286_ok]
  decide +kernel
def t194357 : CertTree := (.conflictDup 4 6 7 10)
theorem t194357_ok : checkTreeNode 11 72 13 [1,8,0,3,12,6,4,11,5,2] [] [] t194357 = true := by
  decide +kernel
def t194356 : CertTree := (.conflictDup 1 3 6 9)
theorem t194356_ok : checkTreeNode 11 72 13 [1,8,12,3,0,6,4,11,5,2] [] [] t194356 = true := by
  decide +kernel
def t194355 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t194355_ok : checkTreeNode 11 72 13 [1,8,0,3,0,6,4,11,5,2] [12] [] t194355 = true := by
  decide +kernel
def t194354 : CertTree := (.conflictDup 4 6 7 9)
theorem t194354_ok : checkTreeNode 11 72 13 [1,8,0,3,11,6,4,12,5,2] [] [] t194354 = true := by
  decide +kernel
def t194353 : CertTree := (.conflictDup 0 3 4 7)
theorem t194353_ok : checkTreeNode 11 72 13 [1,8,12,3,11,6,4,0,5,2] [] [] t194353 = true := by
  decide +kernel
def t194352 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t194352_ok : checkTreeNode 11 72 13 [1,8,0,3,11,6,4,0,5,2] [12] [] t194352 = true := by
  decide +kernel
def t194351 : CertTree := (.conflictDup 1 3 7 10)
theorem t194351_ok : checkTreeNode 11 72 13 [1,8,11,3,0,6,4,12,5,2] [] [] t194351 = true := by
  decide +kernel
def t194350 : CertTree := (.conflictDup 1 4 4 7)
theorem t194350_ok : checkTreeNode 11 72 13 [1,8,11,3,12,6,4,0,5,2] [] [] t194350 = true := by
  decide +kernel
def t194349 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t194349_ok : checkTreeNode 11 72 13 [1,8,11,3,0,6,4,0,5,2] [12] [] t194349 = true := by
  decide +kernel
def t194348 : CertTree := (.advance 7 9 t213283)
theorem t194348_ok : checkTreeNode 11 72 13 [1,10,0,3,6,0,4,8,5,2] [] [] t194348 = true := by
  dsimp only [t194348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213283_ok]
  decide +kernel
def t194347 : CertTree := (.branch false t213280 [(2,t213281),(7,t213282)])
theorem t194347_ok : checkTreeNode 11 72 13 [1,10,0,3,6,8,4,0,5,2] [] [] t194347 = true := by
  dsimp only [t194347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213280_ok,t213281_ok,t213282_ok]
  decide +kernel
def t194346 : CertTree := (.conflictDup 3 6 7 10)
theorem t194346_ok : checkTreeNode 11 72 13 [1,0,8,3,6,10,4,12,5,2] [] [] t194346 = true := by
  decide +kernel
def t194345 : CertTree := (.conflictDup 1 3 4 7)
theorem t194345_ok : checkTreeNode 11 72 13 [1,12,8,3,6,10,4,0,5,2] [] [] t194345 = true := by
  decide +kernel
def t194344 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194344_ok : checkTreeNode 11 72 13 [1,0,8,3,6,10,4,0,5,2] [12] [] t194344 = true := by
  decide +kernel
def t194343 : CertTree := (.branch false t213277 [(4,t213278),(7,t213279)])
theorem t194343_ok : checkTreeNode 11 72 13 [1,10,6,3,0,8,4,0,5,2] [] [] t194343 = true := by
  dsimp only [t194343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213277_ok,t213278_ok,t213279_ok]
  decide +kernel
def t194342 : CertTree := (.conflictDup 2 5 7 9)
theorem t194342_ok : checkTreeNode 11 72 13 [1,0,6,3,8,10,4,12,5,2] [] [] t194342 = true := by
  decide +kernel
def t194341 : CertTree := (.conflictDup 0 4 4 7)
theorem t194341_ok : checkTreeNode 11 72 13 [1,12,6,3,8,10,4,0,5,2] [] [] t194341 = true := by
  decide +kernel
def t194340 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194340_ok : checkTreeNode 11 72 13 [1,0,6,3,8,10,4,0,5,2] [12] [] t194340 = true := by
  decide +kernel
def t194339 : CertTree := (.conflictDup 4 6 7 10)
theorem t194339_ok : checkTreeNode 11 72 13 [1,7,0,3,12,6,4,5,11,2] [] [] t194339 = true := by
  decide +kernel
def t194338 : CertTree := (.conflictDup 1 4 6 10)
theorem t194338_ok : checkTreeNode 11 72 13 [1,7,12,3,0,6,4,5,11,2] [] [] t194338 = true := by
  decide +kernel
def t194337 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194337_ok : checkTreeNode 11 72 13 [1,7,0,3,0,6,4,5,11,2] [12] [] t194337 = true := by
  decide +kernel
def t194336 : CertTree := (.conflictDup 2 4 8 10)
theorem t194336_ok : checkTreeNode 11 72 13 [1,7,11,3,0,6,4,5,12,2] [] [] t194336 = true := by
  decide +kernel
def t194335 : CertTree := (.conflictDup 3 5 5 8)
theorem t194335_ok : checkTreeNode 11 72 13 [1,7,11,3,12,6,4,5,0,2] [] [] t194335 = true := by
  decide +kernel
def t194334 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t194334_ok : checkTreeNode 11 72 13 [1,7,11,3,0,6,4,5,0,2] [12] [] t194334 = true := by
  decide +kernel
def t194333 : CertTree := (.advance 7 9 t213276)
theorem t194333_ok : checkTreeNode 11 72 13 [1,6,0,3,11,12,4,5,8,2] [] [] t194333 = true := by
  dsimp only [t194333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213276_ok]
  decide +kernel
def t194332 : CertTree := (.conflictDup 2 4 7 10)
theorem t194332_ok : checkTreeNode 11 72 13 [1,6,12,3,11,0,4,5,8,2] [] [] t194332 = true := by
  decide +kernel
def t194331 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t194331_ok : checkTreeNode 11 72 13 [1,6,0,3,11,0,4,5,8,2] [12] [] t194331 = true := by
  decide +kernel
def t194330 : CertTree := (.branch false t213273 [(2,t213274),(5,t213275)])
theorem t194330_ok : checkTreeNode 11 72 13 [1,6,0,3,8,0,4,5,10,2] [] [] t194330 = true := by
  dsimp only [t194330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213273_ok,t213274_ok,t213275_ok]
  decide +kernel
def t194329 : CertTree := (.conflictDup 5 7 8 10)
theorem t194329_ok : checkTreeNode 11 72 13 [1,6,0,3,8,10,4,5,12,2] [] [] t194329 = true := by
  decide +kernel
def t194328 : CertTree := (.conflictDup 0 3 5 8)
theorem t194328_ok : checkTreeNode 11 72 13 [1,6,12,3,8,10,4,5,0,2] [] [] t194328 = true := by
  decide +kernel
def t194327 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194327_ok : checkTreeNode 11 72 13 [1,6,0,3,8,10,4,5,0,2] [12] [] t194327 = true := by
  decide +kernel
def t194326 : CertTree := (.conflictDup 1 4 7 10)
theorem t194326_ok : checkTreeNode 11 72 13 [1,6,10,3,8,0,4,5,12,2] [] [] t194326 = true := by
  decide +kernel
def t194325 : CertTree := (.conflictDup 2 5 5 8)
theorem t194325_ok : checkTreeNode 11 72 13 [1,6,10,3,8,12,4,5,0,2] [] [] t194325 = true := by
  decide +kernel
def t194324 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t194324_ok : checkTreeNode 11 72 13 [1,6,10,3,8,0,4,5,0,2] [12] [] t194324 = true := by
  decide +kernel
def t194323 : CertTree := (.conflictDup 4 6 7 9)
theorem t194323_ok : checkTreeNode 11 72 13 [1,0,7,3,12,5,4,11,6,2] [] [] t194323 = true := by
  decide +kernel
def t194322 : CertTree := (.conflictDup 1 3 7 10)
theorem t194322_ok : checkTreeNode 11 72 13 [1,12,7,3,0,5,4,11,6,2] [] [] t194322 = true := by
  decide +kernel
def t194321 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194321_ok : checkTreeNode 11 72 13 [1,0,7,3,0,5,4,11,6,2] [12] [] t194321 = true := by
  decide +kernel
def t194320 : CertTree := (.conflictDup 4 7 7 10)
theorem t194320_ok : checkTreeNode 11 72 13 [1,0,7,3,11,5,4,12,6,2] [] [] t194320 = true := by
  decide +kernel
def t194319 : CertTree := (.conflictDup 0 3 4 7)
theorem t194319_ok : checkTreeNode 11 72 13 [1,12,7,3,11,5,4,0,6,2] [] [] t194319 = true := by
  decide +kernel
def t194318 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194318_ok : checkTreeNode 11 72 13 [1,0,7,3,11,5,4,0,6,2] [12] [] t194318 = true := by
  decide +kernel
def t194317 : CertTree := (.branch false t213270 [(4,t213271),(7,t213272)])
theorem t194317_ok : checkTreeNode 11 72 13 [1,11,7,3,0,5,4,0,6,2] [] [] t194317 = true := by
  dsimp only [t194317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213270_ok,t213271_ok,t213272_ok]
  decide +kernel
def t194316 : CertTree := (.conflictDup 4 6 7 9)
theorem t194316_ok : checkTreeNode 11 72 13 [1,7,0,3,12,5,4,6,11,2] [] [] t194316 = true := by
  decide +kernel
def t194315 : CertTree := (.conflictDup 1 3 7 10)
theorem t194315_ok : checkTreeNode 11 72 13 [1,7,12,3,0,5,4,6,11,2] [] [] t194315 = true := by
  decide +kernel
def t194314 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194314_ok : checkTreeNode 11 72 13 [1,7,0,3,0,5,4,6,11,2] [12] [] t194314 = true := by
  decide +kernel
def t194313 : CertTree := (.conflictDup 2 4 8 10)
theorem t194313_ok : checkTreeNode 11 72 13 [1,7,11,3,0,5,4,6,12,2] [] [] t194313 = true := by
  decide +kernel
def t194312 : CertTree := (.conflictDup 3 5 5 8)
theorem t194312_ok : checkTreeNode 11 72 13 [1,7,11,3,12,5,4,6,0,2] [] [] t194312 = true := by
  decide +kernel
def t194311 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t194311_ok : checkTreeNode 11 72 13 [1,7,11,3,0,5,4,6,0,2] [12] [] t194311 = true := by
  decide +kernel
def t194310 : CertTree := (.conflictDup 4 7 7 10)
theorem t194310_ok : checkTreeNode 11 72 13 [1,6,0,3,12,5,4,11,8,2] [] [] t194310 = true := by
  decide +kernel
def t194309 : CertTree := (.conflictDup 1 4 7 10)
theorem t194309_ok : checkTreeNode 11 72 13 [1,6,12,3,0,5,4,11,8,2] [] [] t194309 = true := by
  decide +kernel
def t194308 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t194308_ok : checkTreeNode 11 72 13 [1,6,0,3,0,5,4,11,8,2] [12] [] t194308 = true := by
  decide +kernel
def t194307 : CertTree := (.conflictDup 4 7 7 9)
theorem t194307_ok : checkTreeNode 11 72 13 [1,6,0,3,11,5,4,12,8,2] [] [] t194307 = true := by
  decide +kernel
def t194306 : CertTree := (.conflictDup 0 3 3 6)
theorem t194306_ok : checkTreeNode 11 72 13 [1,6,12,3,11,5,4,0,8,2] [] [] t194306 = true := by
  decide +kernel
def t194305 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t194305_ok : checkTreeNode 11 72 13 [1,6,0,3,11,5,4,0,8,2] [12] [] t194305 = true := by
  decide +kernel
def t194304 : CertTree := (.conflictDup 1 4 7 9)
theorem t194304_ok : checkTreeNode 11 72 13 [1,6,11,3,0,5,4,12,8,2] [] [] t194304 = true := by
  decide +kernel
def t194303 : CertTree := (.conflictDup 0 4 4 7)
theorem t194303_ok : checkTreeNode 11 72 13 [1,6,11,3,12,5,4,0,8,2] [] [] t194303 = true := by
  decide +kernel
def t194302 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t194302_ok : checkTreeNode 11 72 13 [1,6,11,3,0,5,4,0,8,2] [12] [] t194302 = true := by
  decide +kernel
def t194301 : CertTree := (.advance 4 6 t213269)
theorem t194301_ok : checkTreeNode 11 72 13 [1,6,0,3,8,5,4,0,10,2] [] [] t194301 = true := by
  dsimp only [t194301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213269_ok]
  decide +kernel
def t194300 : CertTree := (.conflictDup 6 8 8 10)
theorem t194300_ok : checkTreeNode 11 72 13 [1,6,0,3,8,5,4,10,12,2] [] [] t194300 = true := by
  decide +kernel
def t194299 : CertTree := (.conflictDup 0 3 5 8)
theorem t194299_ok : checkTreeNode 11 72 13 [1,6,12,3,8,5,4,10,0,2] [] [] t194299 = true := by
  decide +kernel
def t194298 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194298_ok : checkTreeNode 11 72 13 [1,6,0,3,8,5,4,10,0,2] [12] [] t194298 = true := by
  decide +kernel
def t194297 : CertTree := (.branch false t213266 [(4,t213267),(7,t213268)])
theorem t194297_ok : checkTreeNode 11 72 13 [1,6,8,3,0,5,4,0,10,2] [] [] t194297 = true := by
  dsimp only [t194297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213266_ok,t213267_ok,t213268_ok]
  decide +kernel
def t194296 : CertTree := (.advance 7 9 t213265)
theorem t194296_ok : checkTreeNode 11 72 13 [1,11,0,3,5,0,4,6,7,2] [] [] t194296 = true := by
  dsimp only [t194296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213265_ok]
  decide +kernel
def t194295 : CertTree := (.branch false t213262 [(1,t213263),(5,t213264)])
theorem t194295_ok : checkTreeNode 11 72 13 [1,0,6,3,5,0,4,7,10,2] [] [] t194295 = true := by
  dsimp only [t194295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213262_ok,t213263_ok,t213264_ok]
  decide +kernel
def t194294 : CertTree := (.conflictDup 4 7 7 10)
theorem t194294_ok : checkTreeNode 11 72 13 [1,6,0,3,5,12,4,10,9,2] [] [] t194294 = true := by
  decide +kernel
def t194293 : CertTree := (.conflictDup 1 4 7 10)
theorem t194293_ok : checkTreeNode 11 72 13 [1,6,12,3,5,0,4,10,9,2] [] [] t194293 = true := by
  decide +kernel
def t194292 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t194292_ok : checkTreeNode 11 72 13 [1,6,0,3,5,0,4,10,9,2] [12] [] t194292 = true := by
  decide +kernel
def t194291 : CertTree := (.branch false t213260 [(2,t213261)])
theorem t194291_ok : checkTreeNode 11 72 13 [1,6,0,3,5,10,4,12,9,2] [] [] t194291 = true := by
  dsimp only [t194291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213260_ok,t213261_ok]
  decide +kernel
def t194290 : CertTree := (.conflictDup 0 3 4 7)
theorem t194290_ok : checkTreeNode 11 72 13 [1,6,12,3,5,10,4,0,9,2] [] [] t194290 = true := by
  decide +kernel
def t194289 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t194289_ok : checkTreeNode 11 72 13 [1,6,0,3,5,10,4,0,9,2] [12] [] t194289 = true := by
  decide +kernel
def t165479 : CertTree := (.advance 2 4 t194359)
theorem t165479_ok : checkTreeNode 11 72 12 [1,0,9,3,8,6,4,0,5,2] [] [] t165479 = true := by
  dsimp only [t165479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194359_ok]
  decide +kernel
def t165478 : CertTree := (.advance 3 5 t194358)
theorem t165478_ok : checkTreeNode 11 72 12 [1,0,8,3,9,6,4,0,5,2] [] [] t165478 = true := by
  dsimp only [t165478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194358_ok]
  decide +kernel
def t165477 : CertTree := (.branch false t194355 [(2,t194356),(4,t194357)])
theorem t165477_ok : checkTreeNode 11 72 12 [1,8,0,3,0,6,4,11,5,2] [] [] t165477 = true := by
  dsimp only [t165477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194355_ok,t194356_ok,t194357_ok]
  decide +kernel
def t165476 : CertTree := (.branch false t194352 [(2,t194353),(7,t194354)])
theorem t165476_ok : checkTreeNode 11 72 12 [1,8,0,3,11,6,4,0,5,2] [] [] t165476 = true := by
  dsimp only [t165476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194352_ok,t194353_ok,t194354_ok]
  decide +kernel
def t165475 : CertTree := (.branch false t194349 [(4,t194350),(7,t194351)])
theorem t165475_ok : checkTreeNode 11 72 12 [1,8,11,3,0,6,4,0,5,2] [] [] t165475 = true := by
  dsimp only [t165475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194349_ok,t194350_ok,t194351_ok]
  decide +kernel
def t165474 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t165474_ok : checkTreeNode 11 72 12 [1,8,0,3,0,6,4,0,5,2] [11] [] t165474 = true := by
  decide +kernel
def t165473 : CertTree := (.advance 6 8 t194348)
theorem t165473_ok : checkTreeNode 11 72 12 [1,10,0,3,6,0,4,8,5,2] [] [] t165473 = true := by
  dsimp only [t165473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194348_ok]
  decide +kernel
def t165472 : CertTree := (.conflictDup 4 7 7 10)
theorem t165472_ok : checkTreeNode 11 72 12 [1,0,10,3,6,8,4,11,5,2] [] [] t165472 = true := by
  decide +kernel
def t165471 : CertTree := (.conflictDup 0 2 5 7)
theorem t165471_ok : checkTreeNode 11 72 12 [1,11,10,3,6,8,4,0,5,2] [] [] t165471 = true := by
  decide +kernel
def t165470 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165470_ok : checkTreeNode 11 72 12 [1,0,10,3,6,8,4,0,5,2] [11] [] t165470 = true := by
  decide +kernel
def t165469 : CertTree := (.advance 5 7 t194347)
theorem t165469_ok : checkTreeNode 11 72 12 [1,10,0,3,6,8,4,0,5,2] [] [] t165469 = true := by
  dsimp only [t165469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194347_ok]
  decide +kernel
def t165468 : CertTree := (.branch false t194344 [(1,t194345),(7,t194346)])
theorem t165468_ok : checkTreeNode 11 72 12 [1,0,8,3,6,10,4,0,5,2] [] [] t165468 = true := by
  dsimp only [t165468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194344_ok,t194345_ok,t194346_ok]
  decide +kernel
def t165467 : CertTree := (.conflictDup 3 5 5 7)
theorem t165467_ok : checkTreeNode 11 72 12 [1,0,6,3,11,10,4,8,5,2] [] [] t165467 = true := by
  decide +kernel
def t165466 : CertTree := (.conflictDup 1 3 6 9)
theorem t165466_ok : checkTreeNode 11 72 12 [1,11,6,3,0,10,4,8,5,2] [] [] t165466 = true := by
  decide +kernel
def t165465 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165465_ok : checkTreeNode 11 72 12 [1,0,6,3,0,10,4,8,5,2] [11] [] t165465 = true := by
  decide +kernel
def t165464 : CertTree := (.conflictDup 4 6 6 9)
theorem t165464_ok : checkTreeNode 11 72 12 [1,0,6,3,11,8,4,10,5,2] [] [] t165464 = true := by
  decide +kernel
def t165463 : CertTree := (.conflictDup 1 3 7 10)
theorem t165463_ok : checkTreeNode 11 72 12 [1,11,6,3,0,8,4,10,5,2] [] [] t165463 = true := by
  decide +kernel
def t165462 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165462_ok : checkTreeNode 11 72 12 [1,0,6,3,0,8,4,10,5,2] [11] [] t165462 = true := by
  decide +kernel
def t165461 : CertTree := (.conflictDup 4 6 7 10)
theorem t165461_ok : checkTreeNode 11 72 12 [1,0,6,3,10,8,4,11,5,2] [] [] t165461 = true := by
  decide +kernel
def t165460 : CertTree := (.conflictDup 0 2 5 7)
theorem t165460_ok : checkTreeNode 11 72 12 [1,11,6,3,10,8,4,0,5,2] [] [] t165460 = true := by
  decide +kernel
def t165459 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165459_ok : checkTreeNode 11 72 12 [1,0,6,3,10,8,4,0,5,2] [11] [] t165459 = true := by
  decide +kernel
def t165458 : CertTree := (.advance 5 7 t194343)
theorem t165458_ok : checkTreeNode 11 72 12 [1,10,6,3,0,8,4,0,5,2] [] [] t165458 = true := by
  dsimp only [t165458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194343_ok]
  decide +kernel
def t165457 : CertTree := (.branch false t194340 [(1,t194341),(7,t194342)])
theorem t165457_ok : checkTreeNode 11 72 12 [1,0,6,3,8,10,4,0,5,2] [] [] t165457 = true := by
  dsimp only [t165457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194340_ok,t194341_ok,t194342_ok]
  decide +kernel
def t165456 : CertTree := (.branch false t194337 [(2,t194338),(4,t194339)])
theorem t165456_ok : checkTreeNode 11 72 12 [1,7,0,3,0,6,4,5,11,2] [] [] t165456 = true := by
  dsimp only [t165456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194337_ok,t194338_ok,t194339_ok]
  decide +kernel
def t165455 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t165455_ok : checkTreeNode 11 72 12 [1,7,0,3,11,6,4,5,0,2] [] [] t165455 = true := by
  decide +kernel
def t165454 : CertTree := (.branch false t194334 [(4,t194335),(8,t194336)])
theorem t165454_ok : checkTreeNode 11 72 12 [1,7,11,3,0,6,4,5,0,2] [] [] t165454 = true := by
  dsimp only [t165454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194334_ok,t194335_ok,t194336_ok]
  decide +kernel
def t165453 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t165453_ok : checkTreeNode 11 72 12 [1,7,0,3,0,6,4,5,0,2] [11] [] t165453 = true := by
  decide +kernel
def t165452 : CertTree := (.conflictDup 5 7 7 10)
theorem t165452_ok : checkTreeNode 11 72 12 [1,6,0,3,0,11,4,5,8,2] [] [] t165452 = true := by
  decide +kernel
def t165451 : CertTree := (.branch false t194331 [(2,t194332),(5,t194333)])
theorem t165451_ok : checkTreeNode 11 72 12 [1,6,0,3,11,0,4,5,8,2] [] [] t165451 = true := by
  dsimp only [t165451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194331_ok,t194332_ok,t194333_ok]
  decide +kernel
def t165450 : CertTree := (.conflictDup 1 3 6 9)
theorem t165450_ok : checkTreeNode 11 72 12 [1,6,11,3,0,0,4,5,8,2] [] [] t165450 = true := by
  decide +kernel
def t165449 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t165449_ok : checkTreeNode 11 72 12 [1,6,0,3,0,0,4,5,8,2] [11] [] t165449 = true := by
  decide +kernel
def t165448 : CertTree := (.conflictDup 3 5 8 10)
theorem t165448_ok : checkTreeNode 11 72 12 [1,6,0,3,10,8,4,5,11,2] [] [] t165448 = true := by
  decide +kernel
def t165447 : CertTree := (.conflictDup 1 3 5 8)
theorem t165447_ok : checkTreeNode 11 72 12 [1,6,11,3,10,8,4,5,0,2] [] [] t165447 = true := by
  decide +kernel
def t165446 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165446_ok : checkTreeNode 11 72 12 [1,6,0,3,10,8,4,5,0,2] [11] [] t165446 = true := by
  decide +kernel
def t165445 : CertTree := (.advance 8 10 t194330)
theorem t165445_ok : checkTreeNode 11 72 12 [1,6,0,3,8,0,4,5,10,2] [] [] t165445 = true := by
  dsimp only [t165445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194330_ok]
  decide +kernel
def t165444 : CertTree := (.branch false t194327 [(2,t194328),(8,t194329)])
theorem t165444_ok : checkTreeNode 11 72 12 [1,6,0,3,8,10,4,5,0,2] [] [] t165444 = true := by
  dsimp only [t165444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194327_ok,t194328_ok,t194329_ok]
  decide +kernel
def t165443 : CertTree := (.branch false t194324 [(5,t194325),(8,t194326)])
theorem t165443_ok : checkTreeNode 11 72 12 [1,6,10,3,8,0,4,5,0,2] [] [] t165443 = true := by
  dsimp only [t165443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194324_ok,t194325_ok,t194326_ok]
  decide +kernel
def t165442 : CertTree := (.conflictDup 3 7 7 10)
theorem t165442_ok : checkTreeNode 11 72 12 [1,0,0,3,7,5,4,11,6,2] [] [] t165442 = true := by
  decide +kernel
def t165441 : CertTree := (.dual 20 [(1,p 0xa94838a418520a29041a3082),(5,p 0x21080a1082)] [])
theorem t165441_ok : checkTreeNode 11 72 12 [1,0,11,3,7,5,4,0,6,2] [] [] t165441 = true := by
  decide +kernel
def t165440 : CertTree := (.conflictDup 0 2 4 6)
theorem t165440_ok : checkTreeNode 11 72 12 [1,11,0,3,7,5,4,0,6,2] [] [] t165440 = true := by
  decide +kernel
def t165439 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t165439_ok : checkTreeNode 11 72 12 [1,0,0,3,7,5,4,0,6,2] [11] [] t165439 = true := by
  decide +kernel
def t165438 : CertTree := (.branch false t194321 [(1,t194322),(4,t194323)])
theorem t165438_ok : checkTreeNode 11 72 12 [1,0,7,3,0,5,4,11,6,2] [] [] t165438 = true := by
  dsimp only [t165438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194321_ok,t194322_ok,t194323_ok]
  decide +kernel
def t165437 : CertTree := (.branch false t194318 [(1,t194319),(7,t194320)])
theorem t165437_ok : checkTreeNode 11 72 12 [1,0,7,3,11,5,4,0,6,2] [] [] t165437 = true := by
  dsimp only [t165437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194318_ok,t194319_ok,t194320_ok]
  decide +kernel
def t165436 : CertTree := (.advance 0 2 t194317)
theorem t165436_ok : checkTreeNode 11 72 12 [1,11,7,3,0,5,4,0,6,2] [] [] t165436 = true := by
  dsimp only [t165436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194317_ok]
  decide +kernel
def t165435 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t165435_ok : checkTreeNode 11 72 12 [1,0,7,3,0,5,4,0,6,2] [11] [] t165435 = true := by
  decide +kernel
def t165434 : CertTree := (.branch false t194314 [(2,t194315),(4,t194316)])
theorem t165434_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,4,6,11,2] [] [] t165434 = true := by
  dsimp only [t165434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194314_ok,t194315_ok,t194316_ok]
  decide +kernel
def t165433 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t165433_ok : checkTreeNode 11 72 12 [1,7,0,3,11,5,4,6,0,2] [] [] t165433 = true := by
  decide +kernel
def t165432 : CertTree := (.branch false t194311 [(4,t194312),(8,t194313)])
theorem t165432_ok : checkTreeNode 11 72 12 [1,7,11,3,0,5,4,6,0,2] [] [] t165432 = true := by
  dsimp only [t165432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194311_ok,t194312_ok,t194313_ok]
  decide +kernel
def t165431 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t165431_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,4,6,0,2] [11] [] t165431 = true := by
  decide +kernel
def t165430 : CertTree := (.branch false t194308 [(2,t194309),(4,t194310)])
theorem t165430_ok : checkTreeNode 11 72 12 [1,6,0,3,0,5,4,11,8,2] [] [] t165430 = true := by
  dsimp only [t165430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194308_ok,t194309_ok,t194310_ok]
  decide +kernel
def t165429 : CertTree := (.branch false t194305 [(2,t194306),(7,t194307)])
theorem t165429_ok : checkTreeNode 11 72 12 [1,6,0,3,11,5,4,0,8,2] [] [] t165429 = true := by
  dsimp only [t165429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194305_ok,t194306_ok,t194307_ok]
  decide +kernel
def t165428 : CertTree := (.branch false t194302 [(4,t194303),(7,t194304)])
theorem t165428_ok : checkTreeNode 11 72 12 [1,6,11,3,0,5,4,0,8,2] [] [] t165428 = true := by
  dsimp only [t165428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194302_ok,t194303_ok,t194304_ok]
  decide +kernel
def t165427 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t165427_ok : checkTreeNode 11 72 12 [1,6,0,3,0,5,4,0,8,2] [11] [] t165427 = true := by
  decide +kernel
def t165426 : CertTree := (.conflictDup 3 5 8 10)
theorem t165426_ok : checkTreeNode 11 72 12 [1,6,0,3,10,5,4,8,11,2] [] [] t165426 = true := by
  decide +kernel
def t165425 : CertTree := (.conflictDup 1 3 5 8)
theorem t165425_ok : checkTreeNode 11 72 12 [1,6,11,3,10,5,4,8,0,2] [] [] t165425 = true := by
  decide +kernel
def t165424 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165424_ok : checkTreeNode 11 72 12 [1,6,0,3,10,5,4,8,0,2] [11] [] t165424 = true := by
  decide +kernel
def t165423 : CertTree := (.advance 8 10 t194301)
theorem t165423_ok : checkTreeNode 11 72 12 [1,6,0,3,8,5,4,0,10,2] [] [] t165423 = true := by
  dsimp only [t165423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194301_ok]
  decide +kernel
def t165422 : CertTree := (.branch false t194298 [(2,t194299),(8,t194300)])
theorem t165422_ok : checkTreeNode 11 72 12 [1,6,0,3,8,5,4,10,0,2] [] [] t165422 = true := by
  dsimp only [t165422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194298_ok,t194299_ok,t194300_ok]
  decide +kernel
def t165421 : CertTree := (.advance 8 10 t194297)
theorem t165421_ok : checkTreeNode 11 72 12 [1,6,8,3,0,5,4,0,10,2] [] [] t165421 = true := by
  dsimp only [t165421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194297_ok]
  decide +kernel
def t165420 : CertTree := (.conflictDup 5 7 7 10)
theorem t165420_ok : checkTreeNode 11 72 12 [1,0,0,3,5,11,4,6,7,2] [] [] t165420 = true := by
  decide +kernel
def t165419 : CertTree := (.conflictDup 2 5 6 10)
theorem t165419_ok : checkTreeNode 11 72 12 [1,0,11,3,5,0,4,6,7,2] [] [] t165419 = true := by
  decide +kernel
def t165418 : CertTree := (.advance 0 2 t194296)
theorem t165418_ok : checkTreeNode 11 72 12 [1,11,0,3,5,0,4,6,7,2] [] [] t165418 = true := by
  dsimp only [t165418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194296_ok]
  decide +kernel
def t165417 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t165417_ok : checkTreeNode 11 72 12 [1,0,0,3,5,0,4,6,7,2] [11] [] t165417 = true := by
  decide +kernel
def t165416 : CertTree := (.advance 8 10 t194295)
theorem t165416_ok : checkTreeNode 11 72 12 [1,0,6,3,5,0,4,7,10,2] [] [] t165416 = true := by
  dsimp only [t165416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194295_ok]
  decide +kernel
def t165415 : CertTree := (.branch false t194292 [(2,t194293),(5,t194294)])
theorem t165415_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,4,10,9,2] [] [] t165415 = true := by
  dsimp only [t165415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194292_ok,t194293_ok,t194294_ok]
  decide +kernel
def t165414 : CertTree := (.branch false t194289 [(2,t194290),(7,t194291)])
theorem t165414_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,4,0,9,2] [] [] t165414 = true := by
  dsimp only [t165414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194289_ok,t194290_ok,t194291_ok]
  decide +kernel
def t165413 : CertTree := (.conflictDup 3 6 7 9)
theorem t165413_ok : checkTreeNode 11 72 12 [1,6,0,3,5,11,4,9,10,2] [] [] t165413 = true := by
  decide +kernel
def t165412 : CertTree := (.conflictDup 0 4 7 10)
theorem t165412_ok : checkTreeNode 11 72 12 [1,6,11,3,5,0,4,9,10,2] [] [] t165412 = true := by
  decide +kernel
def t165411 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t165411_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,4,9,10,2] [11] [] t165411 = true := by
  decide +kernel
def t165410 : CertTree := (.conflictDup 6 8 8 10)
theorem t165410_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,4,9,11,2] [] [] t165410 = true := by
  decide +kernel
def t165409 : CertTree := (.conflictDup 2 4 5 7)
theorem t165409_ok : checkTreeNode 11 72 12 [1,6,11,3,5,10,4,9,0,2] [] [] t165409 = true := by
  decide +kernel
def t165408 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165408_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,4,9,0,2] [11] [] t165408 = true := by
  decide +kernel
def t165407 : CertTree := (.conflictDup 3 7 7 9)
theorem t165407_ok : checkTreeNode 11 72 12 [1,6,0,3,5,9,4,11,10,2] [] [] t165407 = true := by
  decide +kernel
def t165406 : CertTree := (.conflictDup 0 3 4 7)
theorem t165406_ok : checkTreeNode 11 72 12 [1,6,11,3,5,9,4,0,10,2] [] [] t165406 = true := by
  decide +kernel
def t165405 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t165405_ok : checkTreeNode 11 72 12 [1,6,0,3,5,9,4,0,10,2] [11] [] t165405 = true := by
  decide +kernel
def t128881 : CertTree := (.advance 3 5 t165479)
theorem t128881_ok : checkTreeNode 11 72 11 [1,0,9,3,8,6,4,0,5,2] [] [] t128881 = true := by
  dsimp only [t128881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165479_ok]
  decide +kernel
def t128880 : CertTree := (.advance 2 4 t165478)
theorem t128880_ok : checkTreeNode 11 72 11 [1,0,8,3,9,6,4,0,5,2] [] [] t128880 = true := by
  dsimp only [t128880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165478_ok]
  decide +kernel
def t128879 : CertTree := (.branch false t165474 [(2,t165475),(4,t165476),(7,t165477)])
theorem t128879_ok : checkTreeNode 11 72 11 [1,8,0,3,0,6,4,0,5,2] [] [] t128879 = true := by
  dsimp only [t128879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165474_ok,t165475_ok,t165476_ok,t165477_ok]
  decide +kernel
def t128878 : CertTree := (.conflictDup 3 6 6 10)
theorem t128878_ok : checkTreeNode 11 72 11 [1,0,0,3,6,10,4,8,5,2] [] [] t128878 = true := by
  decide +kernel
def t128877 : CertTree := (.conflictDup 2 4 7 9)
theorem t128877_ok : checkTreeNode 11 72 11 [1,0,10,3,6,0,4,8,5,2] [] [] t128877 = true := by
  decide +kernel
def t128876 : CertTree := (.advance 0 2 t165473)
theorem t128876_ok : checkTreeNode 11 72 11 [1,10,0,3,6,0,4,8,5,2] [] [] t128876 = true := by
  dsimp only [t128876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165473_ok]
  decide +kernel
def t128875 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t128875_ok : checkTreeNode 11 72 11 [1,0,0,3,6,0,4,8,5,2] [10] [] t128875 = true := by
  decide +kernel
def t128874 : CertTree := (.conflictDup 3 6 7 10)
theorem t128874_ok : checkTreeNode 11 72 11 [1,0,0,3,6,8,4,10,5,2] [] [] t128874 = true := by
  decide +kernel
def t128873 : CertTree := (.branch false t165470 [(1,t165471),(7,t165472)])
theorem t128873_ok : checkTreeNode 11 72 11 [1,0,10,3,6,8,4,0,5,2] [] [] t128873 = true := by
  dsimp only [t128873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165470_ok,t165471_ok,t165472_ok]
  decide +kernel
def t128872 : CertTree := (.advance 0 2 t165469)
theorem t128872_ok : checkTreeNode 11 72 11 [1,10,0,3,6,8,4,0,5,2] [] [] t128872 = true := by
  dsimp only [t128872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165469_ok]
  decide +kernel
def t128871 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t128871_ok : checkTreeNode 11 72 11 [1,0,0,3,6,8,4,0,5,2] [10] [] t128871 = true := by
  decide +kernel
def t128870 : CertTree := (.conflictDup 2 5 7 10)
theorem t128870_ok : checkTreeNode 11 72 11 [1,0,8,3,6,0,4,10,5,2] [] [] t128870 = true := by
  decide +kernel
def t128869 : CertTree := (.advance 2 4 t165468)
theorem t128869_ok : checkTreeNode 11 72 11 [1,0,8,3,6,10,4,0,5,2] [] [] t128869 = true := by
  dsimp only [t128869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165468_ok]
  decide +kernel
def t128868 : CertTree := (.conflictDup 0 2 2 4)
theorem t128868_ok : checkTreeNode 11 72 11 [1,10,8,3,6,0,4,0,5,2] [] [] t128868 = true := by
  decide +kernel
def t128867 : CertTree := (.dual 9999 [(667,p 0x15290726398a1cc4162082),(666,p 0x15290722398a1cc4122082),(1334,p 0x1084)] [])
theorem t128867_ok : checkTreeNode 11 72 11 [1,0,8,3,6,0,4,0,5,2] [10] [] t128867 = true := by
  decide +kernel
def t128866 : CertTree := (.branch false t165465 [(1,t165466),(4,t165467)])
theorem t128866_ok : checkTreeNode 11 72 11 [1,0,6,3,0,10,4,8,5,2] [] [] t128866 = true := by
  dsimp only [t128866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165465_ok,t165466_ok,t165467_ok]
  decide +kernel
def t128865 : CertTree := (.conflictDup 3 5 7 9)
theorem t128865_ok : checkTreeNode 11 72 11 [1,0,6,3,10,0,4,8,5,2] [] [] t128865 = true := by
  decide +kernel
def t128864 : CertTree := (.conflictDup 1 4 6 10)
theorem t128864_ok : checkTreeNode 11 72 11 [1,10,6,3,0,0,4,8,5,2] [] [] t128864 = true := by
  decide +kernel
def t128863 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128863_ok : checkTreeNode 11 72 11 [1,0,6,3,0,0,4,8,5,2] [10] [] t128863 = true := by
  decide +kernel
def t128862 : CertTree := (.branch false t165462 [(1,t165463),(4,t165464)])
theorem t128862_ok : checkTreeNode 11 72 11 [1,0,6,3,0,8,4,10,5,2] [] [] t128862 = true := by
  dsimp only [t128862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165462_ok,t165463_ok,t165464_ok]
  decide +kernel
def t128861 : CertTree := (.branch false t165459 [(1,t165460),(7,t165461)])
theorem t128861_ok : checkTreeNode 11 72 11 [1,0,6,3,10,8,4,0,5,2] [] [] t128861 = true := by
  dsimp only [t128861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165459_ok,t165460_ok,t165461_ok]
  decide +kernel
def t128860 : CertTree := (.advance 0 2 t165458)
theorem t128860_ok : checkTreeNode 11 72 11 [1,10,6,3,0,8,4,0,5,2] [] [] t128860 = true := by
  dsimp only [t128860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165458_ok]
  decide +kernel
def t128859 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128859_ok : checkTreeNode 11 72 11 [1,0,6,3,0,8,4,0,5,2] [10] [] t128859 = true := by
  decide +kernel
def t128858 : CertTree := (.conflictDup 2 5 7 10)
theorem t128858_ok : checkTreeNode 11 72 11 [1,0,6,3,8,0,4,10,5,2] [] [] t128858 = true := by
  decide +kernel
def t128857 : CertTree := (.advance 3 5 t165457)
theorem t128857_ok : checkTreeNode 11 72 11 [1,0,6,3,8,10,4,0,5,2] [] [] t128857 = true := by
  dsimp only [t128857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165457_ok]
  decide +kernel
def t128856 : CertTree := (.conflictDup 0 2 3 5)
theorem t128856_ok : checkTreeNode 11 72 11 [1,10,6,3,8,0,4,0,5,2] [] [] t128856 = true := by
  decide +kernel
def t128855 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128855_ok : checkTreeNode 11 72 11 [1,0,6,3,8,0,4,0,5,2] [10] [] t128855 = true := by
  decide +kernel
def t128854 : CertTree := (.branch false t165453 [(2,t165454),(4,t165455),(8,t165456)])
theorem t128854_ok : checkTreeNode 11 72 11 [1,7,0,3,0,6,4,5,0,2] [] [] t128854 = true := by
  dsimp only [t128854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165453_ok,t165454_ok,t165455_ok,t165456_ok]
  decide +kernel
def t128853 : CertTree := (.branch false t165449 [(2,t165450),(4,t165451),(5,t165452)])
theorem t128853_ok : checkTreeNode 11 72 11 [1,6,0,3,0,0,4,5,8,2] [] [] t128853 = true := by
  dsimp only [t128853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165449_ok,t165450_ok,t165451_ok,t165452_ok]
  decide +kernel
def t128852 : CertTree := (.conflictDup 5 7 8 10)
theorem t128852_ok : checkTreeNode 11 72 11 [1,6,0,3,0,8,4,5,10,2] [] [] t128852 = true := by
  decide +kernel
def t128851 : CertTree := (.branch false t165446 [(2,t165447),(8,t165448)])
theorem t128851_ok : checkTreeNode 11 72 11 [1,6,0,3,10,8,4,5,0,2] [] [] t128851 = true := by
  dsimp only [t128851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165446_ok,t165447_ok,t165448_ok]
  decide +kernel
def t128850 : CertTree := (.conflictDup 0 3 5 8)
theorem t128850_ok : checkTreeNode 11 72 11 [1,6,10,3,0,8,4,5,0,2] [] [] t128850 = true := by
  decide +kernel
def t128849 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t128849_ok : checkTreeNode 11 72 11 [1,6,0,3,0,8,4,5,0,2] [10] [] t128849 = true := by
  decide +kernel
def t128848 : CertTree := (.advance 3 5 t165445)
theorem t128848_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,4,5,10,2] [] [] t128848 = true := by
  dsimp only [t128848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165445_ok]
  decide +kernel
def t128847 : CertTree := (.advance 3 5 t165444)
theorem t128847_ok : checkTreeNode 11 72 11 [1,6,0,3,8,10,4,5,0,2] [] [] t128847 = true := by
  dsimp only [t128847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165444_ok]
  decide +kernel
def t128846 : CertTree := (.advance 3 5 t165443)
theorem t128846_ok : checkTreeNode 11 72 11 [1,6,10,3,8,0,4,5,0,2] [] [] t128846 = true := by
  dsimp only [t128846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165443_ok]
  decide +kernel
def t128845 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t128845_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,4,5,0,2] [10] [] t128845 = true := by
  decide +kernel
def t128844 : CertTree := (.conflictDup 1 4 7 10)
theorem t128844_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,4,5,10,2] [] [] t128844 = true := by
  decide +kernel
def t128843 : CertTree := (.conflictDup 1 3 5 7)
theorem t128843_ok : checkTreeNode 11 72 11 [1,6,8,3,0,10,4,5,0,2] [] [] t128843 = true := by
  decide +kernel
def t128842 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t128842_ok : checkTreeNode 11 72 11 [1,6,8,3,10,0,4,5,0,2] [] [] t128842 = true := by
  decide +kernel
def t128841 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t128841_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,4,5,0,2] [10] [] t128841 = true := by
  decide +kernel
def t128840 : CertTree := (.branch false t165439 [(1,t165440),(2,t165441),(7,t165442)])
theorem t128840_ok : checkTreeNode 11 72 11 [1,0,0,3,7,5,4,0,6,2] [] [] t128840 = true := by
  dsimp only [t128840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165439_ok,t165440_ok,t165441_ok,t165442_ok]
  decide +kernel
def t128839 : CertTree := (.branch false t165435 [(1,t165436),(4,t165437),(7,t165438)])
theorem t128839_ok : checkTreeNode 11 72 11 [1,0,7,3,0,5,4,0,6,2] [] [] t128839 = true := by
  dsimp only [t128839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165435_ok,t165436_ok,t165437_ok,t165438_ok]
  decide +kernel
def t128838 : CertTree := (.branch false t165431 [(2,t165432),(4,t165433),(8,t165434)])
theorem t128838_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,4,6,0,2] [] [] t128838 = true := by
  dsimp only [t128838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165431_ok,t165432_ok,t165433_ok,t165434_ok]
  decide +kernel
def t128837 : CertTree := (.branch false t165427 [(2,t165428),(4,t165429),(7,t165430)])
theorem t128837_ok : checkTreeNode 11 72 11 [1,6,0,3,0,5,4,0,8,2] [] [] t128837 = true := by
  dsimp only [t128837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165427_ok,t165428_ok,t165429_ok,t165430_ok]
  decide +kernel
def t128836 : CertTree := (.conflictDup 6 8 8 10)
theorem t128836_ok : checkTreeNode 11 72 11 [1,6,0,3,0,5,4,8,10,2] [] [] t128836 = true := by
  decide +kernel
def t128835 : CertTree := (.branch false t165424 [(2,t165425),(8,t165426)])
theorem t128835_ok : checkTreeNode 11 72 11 [1,6,0,3,10,5,4,8,0,2] [] [] t128835 = true := by
  dsimp only [t128835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165424_ok,t165425_ok,t165426_ok]
  decide +kernel
def t128834 : CertTree := (.conflictDup 0 3 5 8)
theorem t128834_ok : checkTreeNode 11 72 11 [1,6,10,3,0,5,4,8,0,2] [] [] t128834 = true := by
  decide +kernel
def t128833 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t128833_ok : checkTreeNode 11 72 11 [1,6,0,3,0,5,4,8,0,2] [10] [] t128833 = true := by
  decide +kernel
def t128832 : CertTree := (.advance 3 5 t165423)
theorem t128832_ok : checkTreeNode 11 72 11 [1,6,0,3,8,5,4,0,10,2] [] [] t128832 = true := by
  dsimp only [t128832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165423_ok]
  decide +kernel
def t128831 : CertTree := (.advance 3 5 t165422)
theorem t128831_ok : checkTreeNode 11 72 11 [1,6,0,3,8,5,4,10,0,2] [] [] t128831 = true := by
  dsimp only [t128831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165422_ok]
  decide +kernel
def t128830 : CertTree := (.conflictDup 0 3 4 7)
theorem t128830_ok : checkTreeNode 11 72 11 [1,6,10,3,8,5,4,0,0,2] [] [] t128830 = true := by
  decide +kernel
def t128829 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t128829_ok : checkTreeNode 11 72 11 [1,6,0,3,8,5,4,0,0,2] [10] [] t128829 = true := by
  decide +kernel
def t128828 : CertTree := (.advance 2 4 t165421)
theorem t128828_ok : checkTreeNode 11 72 11 [1,6,8,3,0,5,4,0,10,2] [] [] t128828 = true := by
  dsimp only [t128828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165421_ok]
  decide +kernel
def t128827 : CertTree := (.conflictDup 1 3 6 8)
theorem t128827_ok : checkTreeNode 11 72 11 [1,6,8,3,0,5,4,10,0,2] [] [] t128827 = true := by
  decide +kernel
def t128826 : CertTree := (.conflictDup 0 3 4 6)
theorem t128826_ok : checkTreeNode 11 72 11 [1,6,8,3,10,5,4,0,0,2] [] [] t128826 = true := by
  decide +kernel
def t128825 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t128825_ok : checkTreeNode 11 72 11 [1,6,8,3,0,5,4,0,0,2] [10] [] t128825 = true := by
  decide +kernel
def t128824 : CertTree := (.branch false t165417 [(1,t165418),(2,t165419),(5,t165420)])
theorem t128824_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,4,6,7,2] [] [] t128824 = true := by
  dsimp only [t128824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165417_ok,t165418_ok,t165419_ok,t165420_ok]
  decide +kernel
def t128823 : CertTree := (.advance 6 8 t165416)
theorem t128823_ok : checkTreeNode 11 72 11 [1,0,6,3,5,0,4,7,10,2] [] [] t128823 = true := by
  dsimp only [t128823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165416_ok]
  decide +kernel
def t128822 : CertTree := (.conflictDup 2 5 5 7)
theorem t128822_ok : checkTreeNode 11 72 11 [1,0,6,3,5,10,4,7,0,2] [] [] t128822 = true := by
  decide +kernel
def t128821 : CertTree := (.conflictDup 0 2 6 8)
theorem t128821_ok : checkTreeNode 11 72 11 [1,10,6,3,5,0,4,7,0,2] [] [] t128821 = true := by
  decide +kernel
def t128820 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t128820_ok : checkTreeNode 11 72 11 [1,0,6,3,5,0,4,7,0,2] [10] [] t128820 = true := by
  decide +kernel
def t128819 : CertTree := (.advance 8 10 t165415)
theorem t128819_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,4,10,9,2] [] [] t128819 = true := by
  dsimp only [t128819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165415_ok]
  decide +kernel
def t128818 : CertTree := (.advance 8 10 t165414)
theorem t128818_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,4,0,9,2] [] [] t128818 = true := by
  dsimp only [t128818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165414_ok]
  decide +kernel
def t128817 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t128817_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,4,0,9,2] [] [] t128817 = true := by
  decide +kernel
def t128816 : CertTree := (.dual 10003 [(714,p 0x2a520e4c731439882c418820c2),(715,p 0x2a520e3c731439882c418820c2)] [])
theorem t128816_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,4,0,9,2] [10] [] t128816 = true := by
  decide +kernel
def t128815 : CertTree := (.branch false t165411 [(2,t165412),(5,t165413)])
theorem t128815_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,4,9,10,2] [] [] t128815 = true := by
  dsimp only [t128815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165411_ok,t165412_ok,t165413_ok]
  decide +kernel
def t128814 : CertTree := (.branch false t165408 [(2,t165409),(8,t165410)])
theorem t128814_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,4,9,0,2] [] [] t128814 = true := by
  dsimp only [t128814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165408_ok,t165409_ok,t165410_ok]
  decide +kernel
def t128813 : CertTree := (.conflictDup 2 4 6 8)
theorem t128813_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,4,9,0,2] [] [] t128813 = true := by
  decide +kernel
def t128812 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t128812_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,4,9,0,2] [10] [] t128812 = true := by
  decide +kernel
def t128811 : CertTree := (.branch false t165405 [(2,t165406),(7,t165407)])
theorem t128811_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,4,0,10,2] [] [] t128811 = true := by
  dsimp only [t128811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165405_ok,t165406_ok,t165407_ok]
  decide +kernel
def t128810 : CertTree := (.conflictDup 4 6 6 8)
theorem t128810_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,4,10,0,2] [] [] t128810 = true := by
  decide +kernel
def t128809 : CertTree := (.conflictDup 2 4 5 7)
theorem t128809_ok : checkTreeNode 11 72 11 [1,6,10,3,5,9,4,0,0,2] [] [] t128809 = true := by
  decide +kernel
def t128808 : CertTree := (.dual 10005 [(556,p 0x555290714830841442083c618830c2),(2777,p 0x54842018c6)] [])
theorem t128808_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,4,0,0,2] [10] [] t128808 = true := by
  decide +kernel
def t89358 : CertTree := (.conflictDup 4 6 7 9)
theorem t89358_ok : checkTreeNode 11 72 10 [1,0,0,3,8,6,4,9,5,2] [] [] t89358 = true := by
  decide +kernel
def t89357 : CertTree := (.advance 5 7 t128881)
theorem t89357_ok : checkTreeNode 11 72 10 [1,0,9,3,8,6,4,0,5,2] [] [] t89357 = true := by
  dsimp only [t89357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128881_ok]
  decide +kernel
def t89356 : CertTree := (.conflictDup 0 2 5 7)
theorem t89356_ok : checkTreeNode 11 72 10 [1,9,0,3,8,6,4,0,5,2] [] [] t89356 = true := by
  decide +kernel
def t89355 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t89355_ok : checkTreeNode 11 72 10 [1,0,0,3,8,6,4,0,5,2] [9] [] t89355 = true := by
  decide +kernel
def t89354 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t89354_ok : checkTreeNode 11 72 10 [1,0,8,3,0,6,4,9,5,2] [] [] t89354 = true := by
  decide +kernel
def t89353 : CertTree := (.advance 5 7 t128880)
theorem t89353_ok : checkTreeNode 11 72 10 [1,0,8,3,9,6,4,0,5,2] [] [] t89353 = true := by
  dsimp only [t89353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128880_ok]
  decide +kernel
def t89352 : CertTree := (.conflictDup 0 2 5 7)
theorem t89352_ok : checkTreeNode 11 72 10 [1,9,8,3,0,6,4,0,5,2] [] [] t89352 = true := by
  decide +kernel
def t89351 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t89351_ok : checkTreeNode 11 72 10 [1,0,8,3,0,6,4,0,5,2] [9] [] t89351 = true := by
  decide +kernel
def t89350 : CertTree := (.advance 5 7 t128879)
theorem t89350_ok : checkTreeNode 11 72 10 [1,8,0,3,0,6,4,0,5,2] [] [] t89350 = true := by
  dsimp only [t89350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128879_ok]
  decide +kernel
def t89349 : CertTree := (.branch false t128875 [(1,t128876),(2,t128877),(5,t128878)])
theorem t89349_ok : checkTreeNode 11 72 10 [1,0,0,3,6,0,4,8,5,2] [] [] t89349 = true := by
  dsimp only [t89349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128875_ok,t128876_ok,t128877_ok,t128878_ok]
  decide +kernel
def t89348 : CertTree := (.branch false t128871 [(1,t128872),(2,t128873),(7,t128874)])
theorem t89348_ok : checkTreeNode 11 72 10 [1,0,0,3,6,8,4,0,5,2] [] [] t89348 = true := by
  dsimp only [t89348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128871_ok,t128872_ok,t128873_ok,t128874_ok]
  decide +kernel
def t89347 : CertTree := (.branch false t128867 [(1,t128868),(5,t128869),(7,t128870)])
theorem t89347_ok : checkTreeNode 11 72 10 [1,0,8,3,6,0,4,0,5,2] [] [] t89347 = true := by
  dsimp only [t89347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128867_ok,t128868_ok,t128869_ok,t128870_ok]
  decide +kernel
def t89346 : CertTree := (.branch false t128863 [(1,t128864),(4,t128865),(5,t128866)])
theorem t89346_ok : checkTreeNode 11 72 10 [1,0,6,3,0,0,4,8,5,2] [] [] t89346 = true := by
  dsimp only [t89346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128863_ok,t128864_ok,t128865_ok,t128866_ok]
  decide +kernel
def t89345 : CertTree := (.branch false t128859 [(1,t128860),(4,t128861),(7,t128862)])
theorem t89345_ok : checkTreeNode 11 72 10 [1,0,6,3,0,8,4,0,5,2] [] [] t89345 = true := by
  dsimp only [t89345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128859_ok,t128860_ok,t128861_ok,t128862_ok]
  decide +kernel
def t89344 : CertTree := (.branch false t128855 [(1,t128856),(5,t128857),(7,t128858)])
theorem t89344_ok : checkTreeNode 11 72 10 [1,0,6,3,8,0,4,0,5,2] [] [] t89344 = true := by
  dsimp only [t89344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128855_ok,t128856_ok,t128857_ok,t128858_ok]
  decide +kernel
def t89343 : CertTree := (.advance 5 7 t128854)
theorem t89343_ok : checkTreeNode 11 72 10 [1,7,0,3,0,6,4,5,0,2] [] [] t89343 = true := by
  dsimp only [t89343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128854_ok]
  decide +kernel
def t89342 : CertTree := (.advance 8 10 t128853)
theorem t89342_ok : checkTreeNode 11 72 10 [1,6,0,3,0,0,4,5,8,2] [] [] t89342 = true := by
  dsimp only [t89342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128853_ok]
  decide +kernel
def t89341 : CertTree := (.branch false t128849 [(2,t128850),(4,t128851),(8,t128852)])
theorem t89341_ok : checkTreeNode 11 72 10 [1,6,0,3,0,8,4,5,0,2] [] [] t89341 = true := by
  dsimp only [t89341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128849_ok,t128850_ok,t128851_ok,t128852_ok]
  decide +kernel
def t89340 : CertTree := (.branch false t128845 [(2,t128846),(5,t128847),(8,t128848)])
theorem t89340_ok : checkTreeNode 11 72 10 [1,6,0,3,8,0,4,5,0,2] [] [] t89340 = true := by
  dsimp only [t89340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128845_ok,t128846_ok,t128847_ok,t128848_ok]
  decide +kernel
def t89339 : CertTree := (.branch false t128841 [(4,t128842),(5,t128843),(8,t128844)])
theorem t89339_ok : checkTreeNode 11 72 10 [1,6,8,3,0,0,4,5,0,2] [] [] t89339 = true := by
  dsimp only [t89339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128841_ok,t128842_ok,t128843_ok,t128844_ok]
  decide +kernel
def t89338 : CertTree := (.advance 3 5 t128840)
theorem t89338_ok : checkTreeNode 11 72 10 [1,0,0,3,7,5,4,0,6,2] [] [] t89338 = true := by
  dsimp only [t89338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128840_ok]
  decide +kernel
def t89337 : CertTree := (.advance 2 4 t128839)
theorem t89337_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,4,0,6,2] [] [] t89337 = true := by
  dsimp only [t89337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128839_ok]
  decide +kernel
def t89336 : CertTree := (.advance 6 8 t128838)
theorem t89336_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,4,6,0,2] [] [] t89336 = true := by
  dsimp only [t89336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128838_ok]
  decide +kernel
def t89335 : CertTree := (.advance 8 10 t128837)
theorem t89335_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,4,0,8,2] [] [] t89335 = true := by
  dsimp only [t89335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128837_ok]
  decide +kernel
def t89334 : CertTree := (.branch false t128833 [(2,t128834),(4,t128835),(8,t128836)])
theorem t89334_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,4,8,0,2] [] [] t89334 = true := by
  dsimp only [t89334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128833_ok,t128834_ok,t128835_ok,t128836_ok]
  decide +kernel
def t89333 : CertTree := (.branch false t128829 [(2,t128830),(7,t128831),(8,t128832)])
theorem t89333_ok : checkTreeNode 11 72 10 [1,6,0,3,8,5,4,0,0,2] [] [] t89333 = true := by
  dsimp only [t89333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128829_ok,t128830_ok,t128831_ok,t128832_ok]
  decide +kernel
def t89332 : CertTree := (.branch false t128825 [(4,t128826),(7,t128827),(8,t128828)])
theorem t89332_ok : checkTreeNode 11 72 10 [1,6,8,3,0,5,4,0,0,2] [] [] t89332 = true := by
  dsimp only [t89332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128825_ok,t128826_ok,t128827_ok,t128828_ok]
  decide +kernel
def t89331 : CertTree := (.advance 6 8 t128824)
theorem t89331_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,4,6,7,2] [] [] t89331 = true := by
  dsimp only [t89331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128824_ok]
  decide +kernel
def t89330 : CertTree := (.branch false t128820 [(1,t128821),(5,t128822),(8,t128823)])
theorem t89330_ok : checkTreeNode 11 72 10 [1,0,6,3,5,0,4,7,0,2] [] [] t89330 = true := by
  dsimp only [t89330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128820_ok,t128821_ok,t128822_ok,t128823_ok]
  decide +kernel
def t89329 : CertTree := (.branch false t128816 [(2,t128817),(5,t128818),(7,t128819)])
theorem t89329_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,4,0,9,2] [] [] t89329 = true := by
  dsimp only [t89329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128816_ok,t128817_ok,t128818_ok,t128819_ok]
  decide +kernel
def t89328 : CertTree := (.branch false t128812 [(2,t128813),(5,t128814),(8,t128815)])
theorem t89328_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,4,9,0,2] [] [] t89328 = true := by
  dsimp only [t89328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128812_ok,t128813_ok,t128814_ok,t128815_ok]
  decide +kernel
def t89327 : CertTree := (.branch false t128808 [(2,t128809),(7,t128810),(8,t128811)])
theorem t89327_ok : checkTreeNode 11 72 10 [1,6,0,3,5,9,4,0,0,2] [] [] t89327 = true := by
  dsimp only [t89327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128808_ok,t128809_ok,t128810_ok,t128811_ok]
  decide +kernel
def t89326 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t89326_ok : checkTreeNode 11 72 10 [1,6,9,3,5,0,4,0,0,2] [] [] t89326 = true := by
  decide +kernel
def t89325 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t89325_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,4,0,0,2] [9] [] t89325 = true := by
  decide +kernel
def t53719 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t53719_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,4,8,5,2] [] [] t53719 = true := by
  decide +kernel
def t53718 : CertTree := (.branch false t89355 [(1,t89356),(2,t89357),(7,t89358)])
theorem t53718_ok : checkTreeNode 11 72 9 [1,0,0,3,8,6,4,0,5,2] [] [] t53718 = true := by
  dsimp only [t53718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89355_ok,t89356_ok,t89357_ok,t89358_ok]
  decide +kernel
def t53717 : CertTree := (.branch false t89351 [(1,t89352),(4,t89353),(7,t89354)])
theorem t53717_ok : checkTreeNode 11 72 9 [1,0,8,3,0,6,4,0,5,2] [] [] t53717 = true := by
  dsimp only [t53717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89351_ok,t89352_ok,t89353_ok,t89354_ok]
  decide +kernel
def t53716 : CertTree := (.advance 0 2 t89350)
theorem t53716_ok : checkTreeNode 11 72 9 [1,8,0,3,0,6,4,0,5,2] [] [] t53716 = true := by
  dsimp only [t53716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89350_ok]
  decide +kernel
def t53715 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t53715_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,4,0,5,2] [8] [] t53715 = true := by
  decide +kernel
def t53714 : CertTree := (.advance 3 5 t89349)
theorem t53714_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,4,8,5,2] [] [] t53714 = true := by
  dsimp only [t53714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89349_ok]
  decide +kernel
def t53713 : CertTree := (.advance 3 5 t89348)
theorem t53713_ok : checkTreeNode 11 72 9 [1,0,0,3,6,8,4,0,5,2] [] [] t53713 = true := by
  dsimp only [t53713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89348_ok]
  decide +kernel
def t53712 : CertTree := (.advance 3 5 t89347)
theorem t53712_ok : checkTreeNode 11 72 9 [1,0,8,3,6,0,4,0,5,2] [] [] t53712 = true := by
  dsimp only [t53712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89347_ok]
  decide +kernel
def t53711 : CertTree := (.conflictDup 0 2 3 5)
theorem t53711_ok : checkTreeNode 11 72 9 [1,8,0,3,6,0,4,0,5,2] [] [] t53711 = true := by
  decide +kernel
def t53710 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t53710_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,4,0,5,2] [8] [] t53710 = true := by
  decide +kernel
def t53709 : CertTree := (.advance 2 4 t89346)
theorem t53709_ok : checkTreeNode 11 72 9 [1,0,6,3,0,0,4,8,5,2] [] [] t53709 = true := by
  dsimp only [t53709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89346_ok]
  decide +kernel
def t53708 : CertTree := (.advance 2 4 t89345)
theorem t53708_ok : checkTreeNode 11 72 9 [1,0,6,3,0,8,4,0,5,2] [] [] t53708 = true := by
  dsimp only [t53708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89345_ok]
  decide +kernel
def t53707 : CertTree := (.advance 2 4 t89344)
theorem t53707_ok : checkTreeNode 11 72 9 [1,0,6,3,8,0,4,0,5,2] [] [] t53707 = true := by
  dsimp only [t53707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89344_ok]
  decide +kernel
def t53706 : CertTree := (.conflictDup 0 2 2 4)
theorem t53706_ok : checkTreeNode 11 72 9 [1,8,6,3,0,0,4,0,5,2] [] [] t53706 = true := by
  decide +kernel
def t53705 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t53705_ok : checkTreeNode 11 72 9 [1,0,6,3,0,0,4,0,5,2] [8] [] t53705 = true := by
  decide +kernel
def t53704 : CertTree := (.advance 6 8 t89343)
theorem t53704_ok : checkTreeNode 11 72 9 [1,7,0,3,0,6,4,5,0,2] [] [] t53704 = true := by
  dsimp only [t53704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89343_ok]
  decide +kernel
def t53703 : CertTree := (.advance 6 8 t89342)
theorem t53703_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,4,5,8,2] [] [] t53703 = true := by
  dsimp only [t53703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89342_ok]
  decide +kernel
def t53702 : CertTree := (.advance 6 8 t89341)
theorem t53702_ok : checkTreeNode 11 72 9 [1,6,0,3,0,8,4,5,0,2] [] [] t53702 = true := by
  dsimp only [t53702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89341_ok]
  decide +kernel
def t53701 : CertTree := (.advance 6 8 t89340)
theorem t53701_ok : checkTreeNode 11 72 9 [1,6,0,3,8,0,4,5,0,2] [] [] t53701 = true := by
  dsimp only [t53701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89340_ok]
  decide +kernel
def t53700 : CertTree := (.advance 6 8 t89339)
theorem t53700_ok : checkTreeNode 11 72 9 [1,6,8,3,0,0,4,5,0,2] [] [] t53700 = true := by
  dsimp only [t53700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89339_ok]
  decide +kernel
def t53699 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t53699_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,4,5,0,2] [8] [] t53699 = true := by
  decide +kernel
def t53698 : CertTree := (.advance 5 7 t89338)
theorem t53698_ok : checkTreeNode 11 72 9 [1,0,0,3,7,5,4,0,6,2] [] [] t53698 = true := by
  dsimp only [t53698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89338_ok]
  decide +kernel
def t53697 : CertTree := (.advance 5 7 t89337)
theorem t53697_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,4,0,6,2] [] [] t53697 = true := by
  dsimp only [t53697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89337_ok]
  decide +kernel
def t53696 : CertTree := (.advance 5 7 t89336)
theorem t53696_ok : checkTreeNode 11 72 9 [1,7,0,3,0,5,4,6,0,2] [] [] t53696 = true := by
  dsimp only [t53696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89336_ok]
  decide +kernel
def t53695 : CertTree := (.advance 5 7 t89335)
theorem t53695_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,4,0,8,2] [] [] t53695 = true := by
  dsimp only [t53695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89335_ok]
  decide +kernel
def t53694 : CertTree := (.advance 5 7 t89334)
theorem t53694_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,4,8,0,2] [] [] t53694 = true := by
  dsimp only [t53694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89334_ok]
  decide +kernel
def t53693 : CertTree := (.advance 5 7 t89333)
theorem t53693_ok : checkTreeNode 11 72 9 [1,6,0,3,8,5,4,0,0,2] [] [] t53693 = true := by
  dsimp only [t53693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89333_ok]
  decide +kernel
def t53692 : CertTree := (.advance 5 7 t89332)
theorem t53692_ok : checkTreeNode 11 72 9 [1,6,8,3,0,5,4,0,0,2] [] [] t53692 = true := by
  dsimp only [t53692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89332_ok]
  decide +kernel
def t53691 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t53691_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,4,0,0,2] [8] [] t53691 = true := by
  decide +kernel
def t53690 : CertTree := (.advance 8 10 t89331)
theorem t53690_ok : checkTreeNode 11 72 9 [1,0,0,3,5,0,4,6,7,2] [] [] t53690 = true := by
  dsimp only [t53690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89331_ok]
  decide +kernel
def t53689 : CertTree := (.advance 2 4 t89330)
theorem t53689_ok : checkTreeNode 11 72 9 [1,0,6,3,5,0,4,7,0,2] [] [] t53689 = true := by
  dsimp only [t53689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89330_ok]
  decide +kernel
def t53688 : CertTree := (.branch false t89325 [(2,t89326),(5,t89327),(7,t89328),(8,t89329)])
theorem t53688_ok : checkTreeNode 11 72 9 [1,6,0,3,5,0,4,0,0,2] [] [] t53688 = true := by
  dsimp only [t53688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89325_ok,t89326_ok,t89327_ok,t89328_ok,t89329_ok]
  decide +kernel
def t27559 : CertTree := (.branch false t53715 [(1,t53716),(2,t53717),(4,t53718),(7,t53719)])
theorem t27559_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,4,0,5,2] [] [] t27559 = true := by
  dsimp only [t27559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53715_ok,t53716_ok,t53717_ok,t53718_ok,t53719_ok]
  decide +kernel
def t27558 : CertTree := (.branch false t53710 [(1,t53711),(2,t53712),(5,t53713),(7,t53714)])
theorem t27558_ok : checkTreeNode 11 72 8 [1,0,0,3,6,0,4,0,5,2] [] [] t27558 = true := by
  dsimp only [t27558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53710_ok,t53711_ok,t53712_ok,t53713_ok,t53714_ok]
  decide +kernel
def t27557 : CertTree := (.branch false t53705 [(1,t53706),(4,t53707),(5,t53708),(7,t53709)])
theorem t27557_ok : checkTreeNode 11 72 8 [1,0,6,3,0,0,4,0,5,2] [] [] t27557 = true := by
  dsimp only [t27557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53705_ok,t53706_ok,t53707_ok,t53708_ok,t53709_ok]
  decide +kernel
def t27556 : CertTree := (.conflictDup 6 8 8 10)
theorem t27556_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,4,5,7,2] [] [] t27556 = true := by
  decide +kernel
def t27555 : CertTree := (.conflictDup 3 5 5 7)
theorem t27555_ok : checkTreeNode 11 72 8 [1,0,0,3,7,6,4,5,0,2] [] [] t27555 = true := by
  decide +kernel
def t27554 : CertTree := (.conflictDup 2 4 5 7)
theorem t27554_ok : checkTreeNode 11 72 8 [1,0,7,3,0,6,4,5,0,2] [] [] t27554 = true := by
  decide +kernel
def t27553 : CertTree := (.advance 0 2 t53704)
theorem t27553_ok : checkTreeNode 11 72 8 [1,7,0,3,0,6,4,5,0,2] [] [] t27553 = true := by
  dsimp only [t27553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53704_ok]
  decide +kernel
def t27552 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t27552_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,4,5,0,2] [7] [] t27552 = true := by
  decide +kernel
def t27551 : CertTree := (.branch false t53699 [(2,t53700),(4,t53701),(5,t53702),(8,t53703)])
theorem t27551_ok : checkTreeNode 11 72 8 [1,6,0,3,0,0,4,5,0,2] [] [] t27551 = true := by
  dsimp only [t27551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53699_ok,t53700_ok,t53701_ok,t53702_ok,t53703_ok]
  decide +kernel
def t27550 : CertTree := (.dual 9998 [(769,p 0x4472905922082),(769,p 0x3c62904922082),(385,p 0xa1082)] [])
theorem t27550_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,4,7,6,2] [] [] t27550 = true := by
  decide +kernel
def t27549 : CertTree := (.advance 8 10 t53698)
theorem t27549_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,4,0,6,2] [] [] t27549 = true := by
  dsimp only [t27549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53698_ok]
  decide +kernel
def t27548 : CertTree := (.advance 8 10 t53697)
theorem t27548_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,4,0,6,2] [] [] t27548 = true := by
  dsimp only [t27548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53697_ok]
  decide +kernel
def t27547 : CertTree := (.conflictDup 0 2 8 10)
theorem t27547_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,4,0,6,2] [] [] t27547 = true := by
  decide +kernel
def t27546 : CertTree := (.dual 10002 [(323,p 0x54a41c520c4472906962882),(107,p 0x54a41c4a0c3c72906962882),(753,p 0x54a41c420c3c62905922082),(215,p 0x521034629048a1082)] [])
theorem t27546_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,4,0,6,2] [7] [] t27546 = true := by
  decide +kernel
def t27545 : CertTree := (.conflictDup 5 7 8 10)
theorem t27545_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,4,6,7,2] [] [] t27545 = true := by
  decide +kernel
def t27544 : CertTree := (.conflictDup 3 5 6 8)
theorem t27544_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,4,6,0,2] [] [] t27544 = true := by
  decide +kernel
def t27543 : CertTree := (.conflictDup 2 4 6 8)
theorem t27543_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,4,6,0,2] [] [] t27543 = true := by
  decide +kernel
def t27542 : CertTree := (.advance 0 2 t53696)
theorem t27542_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,4,6,0,2] [] [] t27542 = true := by
  dsimp only [t27542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53696_ok]
  decide +kernel
def t27541 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t27541_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,4,6,0,2] [7] [] t27541 = true := by
  decide +kernel
def t27540 : CertTree := (.branch false t53691 [(2,t53692),(4,t53693),(7,t53694),(8,t53695)])
theorem t27540_ok : checkTreeNode 11 72 8 [1,6,0,3,0,5,4,0,0,2] [] [] t27540 = true := by
  dsimp only [t27540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53691_ok,t53692_ok,t53693_ok,t53694_ok,t53695_ok]
  decide +kernel
def t27539 : CertTree := (.advance 3 5 t53690)
theorem t27539_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,4,6,7,2] [] [] t27539 = true := by
  dsimp only [t27539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53690_ok]
  decide +kernel
def t27538 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t27538_ok : checkTreeNode 11 72 8 [1,0,0,3,5,7,4,6,0,2] [] [] t27538 = true := by
  decide +kernel
def t27537 : CertTree := (.conflictDup 2 4 6 8)
theorem t27537_ok : checkTreeNode 11 72 8 [1,0,7,3,5,0,4,6,0,2] [] [] t27537 = true := by
  decide +kernel
def t27536 : CertTree := (.conflictDup 0 2 3 5)
theorem t27536_ok : checkTreeNode 11 72 8 [1,7,0,3,5,0,4,6,0,2] [] [] t27536 = true := by
  decide +kernel
def t27535 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t27535_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,4,6,0,2] [7] [] t27535 = true := by
  decide +kernel
def t27534 : CertTree := (.conflictDup 2 4 8 10)
theorem t27534_ok : checkTreeNode 11 72 8 [1,0,6,3,5,0,4,0,7,2] [] [] t27534 = true := by
  decide +kernel
def t27533 : CertTree := (.advance 3 5 t53689)
theorem t27533_ok : checkTreeNode 11 72 8 [1,0,6,3,5,0,4,7,0,2] [] [] t27533 = true := by
  dsimp only [t27533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53689_ok]
  decide +kernel
def t27532 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27532_ok : checkTreeNode 11 72 8 [1,0,6,3,5,7,4,0,0,2] [] [] t27532 = true := by
  decide +kernel
def t27531 : CertTree := (.conflictDup 0 2 3 5)
theorem t27531_ok : checkTreeNode 11 72 8 [1,7,6,3,5,0,4,0,0,2] [] [] t27531 = true := by
  decide +kernel
def t27530 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27530_ok : checkTreeNode 11 72 8 [1,0,6,3,5,0,4,0,0,2] [7] [] t27530 = true := by
  decide +kernel
def t27529 : CertTree := (.advance 3 5 t53688)
theorem t27529_ok : checkTreeNode 11 72 8 [1,6,0,3,5,0,4,0,0,2] [] [] t27529 = true := by
  dsimp only [t27529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53688_ok]
  decide +kernel
def t11385 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t11385_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,4,6,5,2] [] [] t11385 = true := by
  decide +kernel
def t11384 : CertTree := (.advance 8 10 t27559)
theorem t11384_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,4,0,5,2] [] [] t11384 = true := by
  dsimp only [t11384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27559_ok]
  decide +kernel
def t11383 : CertTree := (.advance 8 10 t27558)
theorem t11383_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,4,0,5,2] [] [] t11383 = true := by
  dsimp only [t11383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27558_ok]
  decide +kernel
def t11382 : CertTree := (.advance 8 10 t27557)
theorem t11382_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,4,0,5,2] [] [] t11382 = true := by
  dsimp only [t11382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27557_ok]
  decide +kernel
def t11381 : CertTree := (.conflictDup 0 2 8 10)
theorem t11381_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,4,0,5,2] [] [] t11381 = true := by
  decide +kernel
def t11380 : CertTree := (.dual 10001 [(161,p 0xa9483954472906962882),(968,p 0xa9483913c62905922082),(323,p 0xa92838f3c529048e1882),(322,p 0x3c529438a1082),(484,p 0xd14a50a1082)] [])
theorem t11380_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,4,0,5,2] [6] [] t11380 = true := by
  decide +kernel
def t11379 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t11379_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,4,5,6,2] [] [] t11379 = true := by
  decide +kernel
def t11378 : CertTree := (.branch false t27552 [(1,t27553),(2,t27554),(4,t27555),(8,t27556)])
theorem t11378_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,4,5,0,2] [] [] t11378 = true := by
  dsimp only [t11378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27552_ok,t27553_ok,t27554_ok,t27555_ok,t27556_ok]
  decide +kernel
def t11377 : CertTree := (.conflictDup 3 5 6 8)
theorem t11377_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,4,5,0,2] [] [] t11377 = true := by
  decide +kernel
def t11376 : CertTree := (.conflictDup 2 4 6 8)
theorem t11376_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,4,5,0,2] [] [] t11376 = true := by
  decide +kernel
def t11375 : CertTree := (.advance 0 2 t27551)
theorem t11375_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,4,5,0,2] [] [] t11375 = true := by
  dsimp only [t11375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27551_ok]
  decide +kernel
def t11374 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11374_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,4,5,0,2] [6] [] t11374 = true := by
  decide +kernel
def t11373 : CertTree := (.branch false t27546 [(1,t27547),(2,t27548),(4,t27549),(7,t27550)])
theorem t11373_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,4,0,6,2] [] [] t11373 = true := by
  dsimp only [t11373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27546_ok,t27547_ok,t27548_ok,t27549_ok,t27550_ok]
  decide +kernel
def t11372 : CertTree := (.branch false t27541 [(1,t27542),(2,t27543),(4,t27544),(8,t27545)])
theorem t11372_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,4,6,0,2] [] [] t11372 = true := by
  dsimp only [t11372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27541_ok,t27542_ok,t27543_ok,t27544_ok,t27545_ok]
  decide +kernel
def t11371 : CertTree := (.conflictDup 3 5 5 7)
theorem t11371_ok : checkTreeNode 11 72 7 [1,0,0,3,6,5,4,0,0,2] [] [] t11371 = true := by
  decide +kernel
def t11370 : CertTree := (.conflictDup 2 4 5 7)
theorem t11370_ok : checkTreeNode 11 72 7 [1,0,6,3,0,5,4,0,0,2] [] [] t11370 = true := by
  decide +kernel
def t11369 : CertTree := (.advance 0 2 t27540)
theorem t11369_ok : checkTreeNode 11 72 7 [1,6,0,3,0,5,4,0,0,2] [] [] t11369 = true := by
  dsimp only [t11369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27540_ok]
  decide +kernel
def t11368 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t11368_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,4,0,0,2] [6] [] t11368 = true := by
  decide +kernel
def t11367 : CertTree := (.conflictDup 3 5 8 10)
theorem t11367_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,4,0,6,2] [] [] t11367 = true := by
  decide +kernel
def t11366 : CertTree := (.branch false t27535 [(1,t27536),(2,t27537),(5,t27538),(8,t27539)])
theorem t11366_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,4,6,0,2] [] [] t11366 = true := by
  dsimp only [t11366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27535_ok,t27536_ok,t27537_ok,t27538_ok,t27539_ok]
  decide +kernel
def t11365 : CertTree := (.dual 9998 [(652,p 0xaaa520e290614828841079a3082),(1522,p 0x54842038a1082),(217,p 0x29290a1082)] [])
theorem t11365_ok : checkTreeNode 11 72 7 [1,0,0,3,5,6,4,0,0,2] [] [] t11365 = true := by
  decide +kernel
def t11364 : CertTree := (.branch false t27530 [(1,t27531),(5,t27532),(7,t27533),(8,t27534)])
theorem t11364_ok : checkTreeNode 11 72 7 [1,0,6,3,5,0,4,0,0,2] [] [] t11364 = true := by
  dsimp only [t11364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27530_ok,t27531_ok,t27532_ok,t27533_ok,t27534_ok]
  decide +kernel
def t11363 : CertTree := (.advance 0 2 t27529)
theorem t11363_ok : checkTreeNode 11 72 7 [1,6,0,3,5,0,4,0,0,2] [] [] t11363 = true := by
  dsimp only [t11363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27529_ok]
  decide +kernel
def t11362 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t11362_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,4,0,0,2] [6] [] t11362 = true := by
  decide +kernel
def t3609 : CertTree := (.branch false t11380 [(1,t11381),(2,t11382),(4,t11383),(5,t11384),(7,t11385)])
theorem t3609_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,0,5,2] [] [] t3609 = true := by
  dsimp only [t3609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11380_ok,t11381_ok,t11382_ok,t11383_ok,t11384_ok,t11385_ok]
  decide +kernel
def t3608 : CertTree := (.branch false t11374 [(1,t11375),(2,t11376),(4,t11377),(5,t11378),(8,t11379)])
theorem t3608_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,5,0,2] [] [] t3608 = true := by
  dsimp only [t3608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11374_ok,t11375_ok,t11376_ok,t11377_ok,t11378_ok,t11379_ok]
  decide +kernel
def t3607 : CertTree := (.branch false t11368 [(1,t11369),(2,t11370),(4,t11371),(7,t11372),(8,t11373)])
theorem t3607_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,4,0,0,2] [] [] t3607 = true := by
  dsimp only [t3607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11368_ok,t11369_ok,t11370_ok,t11371_ok,t11372_ok,t11373_ok]
  decide +kernel
def t3606 : CertTree := (.branch false t11362 [(1,t11363),(2,t11364),(5,t11365),(7,t11366),(8,t11367)])
theorem t3606_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,4,0,0,2] [] [] t3606 = true := by
  dsimp only [t3606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11362_ok,t11363_ok,t11364_ok,t11365_ok,t11366_ok,t11367_ok]
  decide +kernel
end Pure11L72
