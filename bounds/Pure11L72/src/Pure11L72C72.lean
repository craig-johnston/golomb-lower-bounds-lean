import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228566 : CertTree := (.conflictDup 1 4 6 10)
theorem t228566_ok : checkTreeNode 11 72 17 [1,8,16,2,4,13,11,3,7,5] [] [] t228566 = true := by
  decide +kernel
def t228565 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228565_ok : checkTreeNode 11 72 17 [1,8,0,2,4,13,11,3,7,5] [16] [] t228565 = true := by
  decide +kernel
def t225990 : CertTree := (.branch false t228565 [(2,t228566)])
theorem t225990_ok : checkTreeNode 11 72 16 [1,8,0,2,4,13,11,3,7,5] [] [] t225990 = true := by
  dsimp only [t225990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228565_ok,t228566_ok]
  decide +kernel
def t220623 : CertTree := (.advance 7 10 t225990)
theorem t220623_ok : checkTreeNode 11 72 15 [1,8,0,2,4,13,11,3,7,5] [] [] t220623 = true := by
  dsimp only [t220623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225990_ok]
  decide +kernel
def t208420 : CertTree := (.advance 6 8 t220623)
theorem t208420_ok : checkTreeNode 11 72 14 [1,8,0,2,4,13,11,3,7,5] [] [] t208420 = true := by
  dsimp only [t208420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220623_ok]
  decide +kernel
def t208419 : CertTree := (.conflictDup 2 4 7 10)
theorem t208419_ok : checkTreeNode 11 72 14 [1,8,13,2,4,0,11,3,7,5] [] [] t208419 = true := by
  decide +kernel
def t208418 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208418_ok : checkTreeNode 11 72 14 [1,8,0,2,4,0,11,3,7,5] [13] [] t208418 = true := by
  decide +kernel
def t208417 : CertTree := (.conflictDup 3 6 6 9)
theorem t208417_ok : checkTreeNode 11 72 14 [1,9,0,2,4,13,11,3,5,7] [] [] t208417 = true := by
  decide +kernel
def t208416 : CertTree := (.conflictDup 2 4 7 10)
theorem t208416_ok : checkTreeNode 11 72 14 [1,9,13,2,4,0,11,3,5,7] [] [] t208416 = true := by
  decide +kernel
def t208415 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208415_ok : checkTreeNode 11 72 14 [1,9,0,2,4,0,11,3,5,7] [13] [] t208415 = true := by
  decide +kernel
def t185324 : CertTree := (.branch false t208418 [(2,t208419),(5,t208420)])
theorem t185324_ok : checkTreeNode 11 72 13 [1,8,0,2,4,0,11,3,7,5] [] [] t185324 = true := by
  dsimp only [t185324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208418_ok,t208419_ok,t208420_ok]
  decide +kernel
def t185323 : CertTree := (.branch false t208415 [(2,t208416),(5,t208417)])
theorem t185323_ok : checkTreeNode 11 72 13 [1,9,0,2,4,0,11,3,5,7] [] [] t185323 = true := by
  dsimp only [t185323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208415_ok,t208416_ok,t208417_ok]
  decide +kernel
def t153535 : CertTree := (.advance 8 10 t185324)
theorem t153535_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,11,3,7,5] [] [] t153535 = true := by
  dsimp only [t153535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185324_ok]
  decide +kernel
def t153534 : CertTree := (.conflictDup 4 6 7 10)
theorem t153534_ok : checkTreeNode 11 72 12 [1,8,0,2,4,11,0,3,7,5] [] [] t153534 = true := by
  decide +kernel
def t153533 : CertTree := (.dual 10000 [(455,p 0x154c63143188),(681,p 0x134463143188),(1591,p 0x89a318a),(228,p 0x79a318a),(227,p 0x318c)] [])
theorem t153533_ok : checkTreeNode 11 72 12 [1,8,11,2,4,0,0,3,7,5] [] [] t153533 = true := by
  decide +kernel
def t153532 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t153532_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,0,3,7,5] [11] [] t153532 = true := by
  decide +kernel
def t153531 : CertTree := (.conflictDup 3 6 7 10)
theorem t153531_ok : checkTreeNode 11 72 12 [1,7,0,2,4,11,10,3,9,5] [] [] t153531 = true := by
  decide +kernel
def t153530 : CertTree := (.conflictDup 2 5 7 10)
theorem t153530_ok : checkTreeNode 11 72 12 [1,7,11,2,4,0,10,3,9,5] [] [] t153530 = true := by
  decide +kernel
def t153529 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153529_ok : checkTreeNode 11 72 12 [1,7,0,2,4,0,10,3,9,5] [11] [] t153529 = true := by
  decide +kernel
def t153528 : CertTree := (.advance 8 10 t185323)
theorem t153528_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,11,3,5,7] [] [] t153528 = true := by
  dsimp only [t153528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185323_ok]
  decide +kernel
def t153527 : CertTree := (.conflictDup 4 6 7 10)
theorem t153527_ok : checkTreeNode 11 72 12 [1,9,0,2,4,11,0,3,5,7] [] [] t153527 = true := by
  decide +kernel
def t153526 : CertTree := (.dual 4 [(4,p 0x1e318c)] [])
theorem t153526_ok : checkTreeNode 11 72 12 [1,9,11,2,4,0,0,3,5,7] [] [] t153526 = true := by
  decide +kernel
def t153525 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153525_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,0,3,5,7] [11] [] t153525 = true := by
  decide +kernel
def t115738 : CertTree := (.conflictDup 5 7 7 10)
theorem t115738_ok : checkTreeNode 11 72 11 [1,7,0,2,0,4,10,3,6,5] [] [] t115738 = true := by
  decide +kernel
def t115737 : CertTree := (.conflictDup 4 6 7 10)
theorem t115737_ok : checkTreeNode 11 72 11 [1,7,0,2,10,4,0,3,6,5] [] [] t115737 = true := by
  decide +kernel
def t115736 : CertTree := (.dual 10001 [(769,p 0x2641cc3462902946),(769,p 0x1320e61a3148),(770,p 0x111ce61a3148)] [])
theorem t115736_ok : checkTreeNode 11 72 11 [1,7,10,2,0,4,0,3,6,5] [] [] t115736 = true := by
  decide +kernel
def t115735 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t115735_ok : checkTreeNode 11 72 11 [1,7,0,2,0,4,0,3,6,5] [10] [] t115735 = true := by
  decide +kernel
def t115734 : CertTree := (.branch false t153532 [(2,t153533),(5,t153534),(6,t153535)])
theorem t115734_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,0,3,7,5] [] [] t115734 = true := by
  dsimp only [t115734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153532_ok,t153533_ok,t153534_ok,t153535_ok]
  decide +kernel
def t115733 : CertTree := (.branch false t153529 [(2,t153530),(5,t153531)])
theorem t115733_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,10,3,9,5] [] [] t115733 = true := by
  dsimp only [t115733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153529_ok,t153530_ok,t153531_ok]
  decide +kernel
def t115732 : CertTree := (.conflictDup 4 6 8 10)
theorem t115732_ok : checkTreeNode 11 72 11 [1,7,0,2,4,10,0,3,9,5] [] [] t115732 = true := by
  decide +kernel
def t115731 : CertTree := (.conflictDup 1 3 7 10)
theorem t115731_ok : checkTreeNode 11 72 11 [1,7,10,2,4,0,0,3,9,5] [] [] t115731 = true := by
  decide +kernel
def t115730 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115730_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,0,3,9,5] [10] [] t115730 = true := by
  decide +kernel
def t115729 : CertTree := (.conflictDup 3 6 8 10)
theorem t115729_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,0,3,10,5] [] [] t115729 = true := by
  decide +kernel
def t115728 : CertTree := (.conflictDup 4 6 6 8)
theorem t115728_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,10,3,0,5] [] [] t115728 = true := by
  decide +kernel
def t115727 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t115727_ok : checkTreeNode 11 72 11 [1,7,10,2,4,9,0,3,0,5] [] [] t115727 = true := by
  decide +kernel
def t115726 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115726_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,0,3,0,5] [10] [] t115726 = true := by
  decide +kernel
def t115725 : CertTree := (.branch false t153525 [(2,t153526),(5,t153527),(6,t153528)])
theorem t115725_ok : checkTreeNode 11 72 11 [1,9,0,2,4,0,0,3,5,7] [] [] t115725 = true := by
  dsimp only [t115725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153525_ok,t153526_ok,t153527_ok,t153528_ok]
  decide +kernel
def t77286 : CertTree := (.branch false t115735 [(2,t115736),(4,t115737),(6,t115738)])
theorem t77286_ok : checkTreeNode 11 72 10 [1,7,0,2,0,4,0,3,6,5] [] [] t77286 = true := by
  dsimp only [t77286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115735_ok,t115736_ok,t115737_ok,t115738_ok]
  decide +kernel
def t77285 : CertTree := (.conflictDup 5 7 8 10)
theorem t77285_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,9,3,8,5] [] [] t77285 = true := by
  decide +kernel
def t77284 : CertTree := (.conflictDup 4 6 8 10)
theorem t77284_ok : checkTreeNode 11 72 10 [1,6,0,2,9,4,0,3,8,5] [] [] t77284 = true := by
  decide +kernel
def t77283 : CertTree := (.conflictDup 0 3 7 10)
theorem t77283_ok : checkTreeNode 11 72 10 [1,6,9,2,0,4,0,3,8,5] [] [] t77283 = true := by
  decide +kernel
def t77282 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77282_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,3,8,5] [9] [] t77282 = true := by
  decide +kernel
def t77281 : CertTree := (.conflictDup 5 7 7 9)
theorem t77281_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,8,3,9,5] [] [] t77281 = true := by
  decide +kernel
def t77280 : CertTree := (.conflictDup 3 5 6 8)
theorem t77280_ok : checkTreeNode 11 72 10 [1,6,0,2,9,4,8,3,0,5] [] [] t77280 = true := by
  decide +kernel
def t77279 : CertTree := (.conflictDup 2 4 6 8)
theorem t77279_ok : checkTreeNode 11 72 10 [1,6,9,2,0,4,8,3,0,5] [] [] t77279 = true := by
  decide +kernel
def t77278 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77278_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,8,3,0,5] [9] [] t77278 = true := by
  decide +kernel
def t77277 : CertTree := (.conflictDup 3 6 8 10)
theorem t77277_ok : checkTreeNode 11 72 10 [1,6,0,2,8,4,0,3,9,5] [] [] t77277 = true := by
  decide +kernel
def t77276 : CertTree := (.conflictDup 4 6 6 8)
theorem t77276_ok : checkTreeNode 11 72 10 [1,6,0,2,8,4,9,3,0,5] [] [] t77276 = true := by
  decide +kernel
def t77275 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t77275_ok : checkTreeNode 11 72 10 [1,6,9,2,8,4,0,3,0,5] [] [] t77275 = true := by
  decide +kernel
def t77274 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t77274_ok : checkTreeNode 11 72 10 [1,6,0,2,8,4,0,3,0,5] [9] [] t77274 = true := by
  decide +kernel
def t77273 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t77273_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,9,3,8,7] [] [] t77273 = true := by
  decide +kernel
def t77272 : CertTree := (.conflictDup 3 6 8 10)
theorem t77272_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,0,3,8,7] [] [] t77272 = true := by
  decide +kernel
def t77271 : CertTree := (.conflictDup 0 3 8 10)
theorem t77271_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,0,3,8,7] [] [] t77271 = true := by
  decide +kernel
def t77270 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77270_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,0,3,8,7] [9] [] t77270 = true := by
  decide +kernel
def t77269 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t77269_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,9,3,7,8] [] [] t77269 = true := by
  decide +kernel
def t77268 : CertTree := (.conflictDup 3 6 8 10)
theorem t77268_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,0,3,7,8] [] [] t77268 = true := by
  decide +kernel
def t77267 : CertTree := (.conflictDup 0 3 8 10)
theorem t77267_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,0,3,7,8] [] [] t77267 = true := by
  decide +kernel
def t77266 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77266_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,0,3,7,8] [9] [] t77266 = true := by
  decide +kernel
def t77265 : CertTree := (.conflictDup 3 6 7 10)
theorem t77265_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,8,3,7,5] [] [] t77265 = true := by
  decide +kernel
def t77264 : CertTree := (.conflictDup 2 5 7 10)
theorem t77264_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,8,3,7,5] [] [] t77264 = true := by
  decide +kernel
def t77263 : CertTree := (.conflictDup 0 2 7 9)
theorem t77263_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,8,3,7,5] [] [] t77263 = true := by
  decide +kernel
def t77262 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77262_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,8,3,7,5] [9] [] t77262 = true := by
  decide +kernel
def t77261 : CertTree := (.advance 7 9 t115734)
theorem t77261_ok : checkTreeNode 11 72 10 [1,8,0,2,4,0,0,3,7,5] [] [] t77261 = true := by
  dsimp only [t77261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115734_ok]
  decide +kernel
def t77260 : CertTree := (.conflictDup 4 6 8 10)
theorem t77260_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,7,3,8,5] [] [] t77260 = true := by
  decide +kernel
def t77259 : CertTree := (.conflictDup 2 4 7 9)
theorem t77259_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,7,3,8,5] [] [] t77259 = true := by
  decide +kernel
def t77258 : CertTree := (.conflictDup 0 2 6 8)
theorem t77258_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,7,3,8,5] [] [] t77258 = true := by
  decide +kernel
def t77257 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77257_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,7,3,8,5] [9] [] t77257 = true := by
  decide +kernel
def t77256 : CertTree := (.branch false t115730 [(2,t115731),(5,t115732),(6,t115733)])
theorem t77256_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,0,3,9,5] [] [] t77256 = true := by
  dsimp only [t77256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115730_ok,t115731_ok,t115732_ok,t115733_ok]
  decide +kernel
def t77255 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t77255_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,9,3,0,5] [] [] t77255 = true := by
  decide +kernel
def t77254 : CertTree := (.branch false t115726 [(2,t115727),(6,t115728),(8,t115729)])
theorem t77254_ok : checkTreeNode 11 72 10 [1,7,0,2,4,9,0,3,0,5] [] [] t77254 = true := by
  dsimp only [t77254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115726_ok,t115727_ok,t115728_ok,t115729_ok]
  decide +kernel
def t77253 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t77253_ok : checkTreeNode 11 72 10 [1,7,9,2,4,0,0,3,0,5] [] [] t77253 = true := by
  decide +kernel
def t77252 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t77252_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,0,3,0,5] [9] [] t77252 = true := by
  decide +kernel
def t77251 : CertTree := (.conflictDup 6 8 8 10)
theorem t77251_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,9,3,5,7] [] [] t77251 = true := by
  decide +kernel
def t77250 : CertTree := (.conflictDup 3 6 7 10)
theorem t77250_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,0,3,5,7] [] [] t77250 = true := by
  decide +kernel
def t77249 : CertTree := (.conflictDup 2 5 7 10)
theorem t77249_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,0,3,5,7] [] [] t77249 = true := by
  decide +kernel
def t77248 : CertTree := (.advance 0 2 t115725)
theorem t77248_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,0,3,5,7] [] [] t77248 = true := by
  dsimp only [t77248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115725_ok]
  decide +kernel
def t77247 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t77247_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,0,3,5,7] [9] [] t77247 = true := by
  decide +kernel
def t44168 : CertTree := (.advance 7 9 t77286)
theorem t44168_ok : checkTreeNode 11 72 9 [1,7,0,2,0,4,0,3,6,5] [] [] t44168 = true := by
  dsimp only [t44168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77286_ok]
  decide +kernel
def t44167 : CertTree := (.branch false t77282 [(2,t77283),(4,t77284),(6,t77285)])
theorem t44167_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,0,3,8,5] [] [] t44167 = true := by
  dsimp only [t44167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77282_ok,t77283_ok,t77284_ok,t77285_ok]
  decide +kernel
def t44166 : CertTree := (.branch false t77278 [(2,t77279),(4,t77280),(8,t77281)])
theorem t44166_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,8,3,0,5] [] [] t44166 = true := by
  dsimp only [t44166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77278_ok,t77279_ok,t77280_ok,t77281_ok]
  decide +kernel
def t44165 : CertTree := (.branch false t77274 [(2,t77275),(6,t77276),(8,t77277)])
theorem t44165_ok : checkTreeNode 11 72 9 [1,6,0,2,8,4,0,3,0,5] [] [] t44165 = true := by
  dsimp only [t44165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77274_ok,t77275_ok,t77276_ok,t77277_ok]
  decide +kernel
def t44164 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44164_ok : checkTreeNode 11 72 9 [1,6,8,2,0,4,0,3,0,5] [] [] t44164 = true := by
  decide +kernel
def t44163 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t44163_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,0,3,0,5] [8] [] t44163 = true := by
  decide +kernel
def t44162 : CertTree := (.branch false t77270 [(2,t77271),(4,t77272),(6,t77273)])
theorem t44162_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,3,8,7] [] [] t44162 = true := by
  dsimp only [t44162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77270_ok,t77271_ok,t77272_ok,t77273_ok]
  decide +kernel
def t44161 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271a314824418820c2)] [])
theorem t44161_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,8,3,0,7] [] [] t44161 = true := by
  decide +kernel
def t44160 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t44160_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,0,3,0,7] [] [] t44160 = true := by
  decide +kernel
def t44159 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44159_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,0,3,0,7] [] [] t44159 = true := by
  decide +kernel
def t44158 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t44158_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,3,0,7] [8] [] t44158 = true := by
  decide +kernel
def t44157 : CertTree := (.branch false t77266 [(2,t77267),(4,t77268),(6,t77269)])
theorem t44157_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,3,7,8] [] [] t44157 = true := by
  dsimp only [t44157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77266_ok,t77267_ok,t77268_ok,t77269_ok]
  decide +kernel
def t44156 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t44156_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,8,3,7,0] [] [] t44156 = true := by
  decide +kernel
def t44155 : CertTree := (.conflictDup 3 5 7 9)
theorem t44155_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,0,3,7,0] [] [] t44155 = true := by
  decide +kernel
def t44154 : CertTree := (.conflictDup 2 4 7 9)
theorem t44154_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,0,3,7,0] [] [] t44154 = true := by
  decide +kernel
def t44153 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44153_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,3,7,0] [8] [] t44153 = true := by
  decide +kernel
def t44152 : CertTree := (.branch false t77262 [(1,t77263),(2,t77264),(5,t77265)])
theorem t44152_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,8,3,7,5] [] [] t44152 = true := by
  dsimp only [t44152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77262_ok,t77263_ok,t77264_ok,t77265_ok]
  decide +kernel
def t44151 : CertTree := (.conflictDup 4 6 8 10)
theorem t44151_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,0,3,7,5] [] [] t44151 = true := by
  decide +kernel
def t44150 : CertTree := (.conflictDup 2 4 7 9)
theorem t44150_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,0,3,7,5] [] [] t44150 = true := by
  decide +kernel
def t44149 : CertTree := (.advance 0 2 t77261)
theorem t44149_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,0,3,7,5] [] [] t44149 = true := by
  dsimp only [t44149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77261_ok]
  decide +kernel
def t44148 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t44148_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,0,3,7,5] [8] [] t44148 = true := by
  decide +kernel
def t44147 : CertTree := (.branch false t77257 [(1,t77258),(2,t77259),(5,t77260)])
theorem t44147_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,7,3,8,5] [] [] t44147 = true := by
  dsimp only [t44147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77257_ok,t77258_ok,t77259_ok,t77260_ok]
  decide +kernel
def t44146 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44146_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,7,3,0,5] [] [] t44146 = true := by
  decide +kernel
def t44145 : CertTree := (.conflictDup 2 4 6 8)
theorem t44145_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,7,3,0,5] [] [] t44145 = true := by
  decide +kernel
def t44144 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t44144_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,7,3,0,5] [] [] t44144 = true := by
  decide +kernel
def t44143 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t44143_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,7,3,0,5] [8] [] t44143 = true := by
  decide +kernel
def t44142 : CertTree := (.conflictDup 3 6 8 10)
theorem t44142_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,0,3,8,5] [] [] t44142 = true := by
  decide +kernel
def t44141 : CertTree := (.conflictDup 4 6 6 8)
theorem t44141_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,8,3,0,5] [] [] t44141 = true := by
  decide +kernel
def t44140 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t44140_ok : checkTreeNode 11 72 9 [1,0,8,2,4,7,0,3,0,5] [] [] t44140 = true := by
  decide +kernel
def t44139 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t44139_ok : checkTreeNode 11 72 9 [1,8,0,2,4,7,0,3,0,5] [] [] t44139 = true := by
  decide +kernel
def t44138 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t44138_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,0,3,0,5] [8] [] t44138 = true := by
  decide +kernel
def t44137 : CertTree := (.branch false t77252 [(2,t77253),(5,t77254),(6,t77255),(8,t77256)])
theorem t44137_ok : checkTreeNode 11 72 9 [1,7,0,2,4,0,0,3,0,5] [] [] t44137 = true := by
  dsimp only [t44137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77252_ok,t77253_ok,t77254_ok,t77255_ok,t77256_ok]
  decide +kernel
def t44136 : CertTree := (.branch false t77247 [(1,t77248),(2,t77249),(5,t77250),(6,t77251)])
theorem t44136_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,0,3,5,7] [] [] t44136 = true := by
  dsimp only [t44136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77247_ok,t77248_ok,t77249_ok,t77250_ok,t77251_ok]
  decide +kernel
def t21616 : CertTree := (.conflictDup 5 7 8 10)
theorem t21616_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,7,3,6,5] [] [] t21616 = true := by
  decide +kernel
def t21615 : CertTree := (.conflictDup 4 6 8 10)
theorem t21615_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,0,3,6,5] [] [] t21615 = true := by
  decide +kernel
def t21614 : CertTree := (.conflictDup 2 4 7 9)
theorem t21614_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,0,3,6,5] [] [] t21614 = true := by
  decide +kernel
def t21613 : CertTree := (.advance 0 2 t44168)
theorem t21613_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,0,3,6,5] [] [] t21613 = true := by
  dsimp only [t21613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44168_ok]
  decide +kernel
def t21612 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21612_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,0,3,6,5] [7] [] t21612 = true := by
  decide +kernel
def t21611 : CertTree := (.branch false t44163 [(2,t44164),(4,t44165),(6,t44166),(8,t44167)])
theorem t21611_ok : checkTreeNode 11 72 8 [1,6,0,2,0,4,0,3,0,5] [] [] t21611 = true := by
  dsimp only [t21611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44163_ok,t44164_ok,t44165_ok,t44166_ok,t44167_ok]
  decide +kernel
def t21610 : CertTree := (.conflictDup 5 7 8 10)
theorem t21610_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,7,3,5,6] [] [] t21610 = true := by
  decide +kernel
def t21609 : CertTree := (.conflictDup 4 6 8 10)
theorem t21609_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,0,3,5,6] [] [] t21609 = true := by
  decide +kernel
def t21608 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t21608_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,0,3,5,6] [] [] t21608 = true := by
  decide +kernel
def t21607 : CertTree := (.conflictDup 0 2 7 9)
theorem t21607_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,0,3,5,6] [] [] t21607 = true := by
  decide +kernel
def t21606 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21606_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,0,3,5,6] [7] [] t21606 = true := by
  decide +kernel
def t21605 : CertTree := (.branch false t44158 [(2,t44159),(4,t44160),(6,t44161),(8,t44162)])
theorem t21605_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,3,0,7] [] [] t21605 = true := by
  dsimp only [t21605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44158_ok,t44159_ok,t44160_ok,t44161_ok,t44162_ok]
  decide +kernel
def t21604 : CertTree := (.branch false t44153 [(2,t44154),(4,t44155),(6,t44156),(9,t44157)])
theorem t21604_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,3,7,0] [] [] t21604 = true := by
  dsimp only [t21604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44153_ok,t44154_ok,t44155_ok,t44156_ok,t44157_ok]
  decide +kernel
def t21603 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21603_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,7,3,0,0] [] [] t21603 = true := by
  decide +kernel
def t21602 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21602_ok : checkTreeNode 11 72 8 [1,5,0,2,7,4,0,3,0,0] [] [] t21602 = true := by
  decide +kernel
def t21601 : CertTree := (.dual 10001 [(833,p 0x55529282a49cc3462903146),(834,p 0x55529282641cc3462902946)] [])
theorem t21601_ok : checkTreeNode 11 72 8 [1,5,7,2,0,4,0,3,0,0] [] [] t21601 = true := by
  decide +kernel
def t21600 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21600_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,3,0,0] [7] [] t21600 = true := by
  decide +kernel
def t21599 : CertTree := (.branch false t44148 [(1,t44149),(2,t44150),(5,t44151),(6,t44152)])
theorem t21599_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,3,7,5] [] [] t21599 = true := by
  dsimp only [t21599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44148_ok,t44149_ok,t44150_ok,t44151_ok,t44152_ok]
  decide +kernel
def t21598 : CertTree := (.branch false t44143 [(1,t44144),(2,t44145),(5,t44146),(8,t44147)])
theorem t21598_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,7,3,0,5] [] [] t21598 = true := by
  dsimp only [t21598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44143_ok,t44144_ok,t44145_ok,t44146_ok,t44147_ok]
  decide +kernel
def t21597 : CertTree := (.branch false t44138 [(1,t44139),(2,t44140),(6,t44141),(8,t44142)])
theorem t21597_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,0,3,0,5] [] [] t21597 = true := by
  dsimp only [t21597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44138_ok,t44139_ok,t44140_ok,t44141_ok,t44142_ok]
  decide +kernel
def t21596 : CertTree := (.dual 9999 [(1000,p 0xa949415448314398818c3162882),(333,p 0x54a4a099a318a18c4122082)] [])
theorem t21596_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,0,3,0,5] [] [] t21596 = true := by
  decide +kernel
def t21595 : CertTree := (.advance 0 2 t44137)
theorem t21595_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,0,3,0,5] [] [] t21595 = true := by
  dsimp only [t21595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44137_ok]
  decide +kernel
def t21594 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t21594_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,3,0,5] [7] [] t21594 = true := by
  decide +kernel
def t21593 : CertTree := (.advance 7 9 t44136)
theorem t21593_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,3,5,7] [] [] t21593 = true := by
  dsimp only [t21593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44136_ok]
  decide +kernel
def t21592 : CertTree := (.dual 9998 [(690,p 0x15294914a40a51ca9062873106962882),(344,p 0x15294914a40a51c88e62873105962882),(863,p 0x294a0a1082)] [])
theorem t21592_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,7,3,5,0] [] [] t21592 = true := by
  decide +kernel
def t21591 : CertTree := (.dual 50 [(2,p 0x15294914a41528e612728939069a2882),(1,p 0x15294914a41520e60e72873906962882),(2,p 0x15294914a4151ce60e72873905962882),(3,p 0x54a5241084),(5,p 0xa5281084),(17,p 0x5294)] [])
theorem t21591_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,0,3,5,0] [] [] t21591 = true := by
  decide +kernel
def t21590 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t21590_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,0,3,5,0] [] [] t21590 = true := by
  decide +kernel
def t21589 : CertTree := (.conflictDup 0 2 7 9)
theorem t21589_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,0,3,5,0] [] [] t21589 = true := by
  decide +kernel
def t21588 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t21588_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,3,5,0] [7] [] t21588 = true := by
  decide +kernel
def t8099 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8099_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,3,6,5] [] [] t8099 = true := by
  decide +kernel
def t8098 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t8098_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,4,3,0,5] [] [] t8098 = true := by
  decide +kernel
def t8097 : CertTree := (.dual 16 [(1,p 0xa94940a49c99062883105962882),(1,p 0xa94940a49c88e62863105922082),(1,p 0x1525280a1082)] [])
theorem t8097_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,4,3,0,5] [] [] t8097 = true := by
  decide +kernel
def t8096 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t8096_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,4,3,0,5] [] [] t8096 = true := by
  decide +kernel
def t8095 : CertTree := (.conflictDup 0 2 6 8)
theorem t8095_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,4,3,0,5] [] [] t8095 = true := by
  decide +kernel
def t8094 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8094_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,3,0,5] [6] [] t8094 = true := by
  decide +kernel
def t8093 : CertTree := (.branch false t21612 [(1,t21613),(2,t21614),(4,t21615),(6,t21616)])
theorem t8093_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,3,6,5] [] [] t8093 = true := by
  dsimp only [t8093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21612_ok,t21613_ok,t21614_ok,t21615_ok,t21616_ok]
  decide +kernel
def t8092 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t8092_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,6,3,0,5] [] [] t8092 = true := by
  decide +kernel
def t8091 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t8091_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,0,3,0,5] [] [] t8091 = true := by
  decide +kernel
def t8090 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t8090_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,0,3,0,5] [] [] t8090 = true := by
  decide +kernel
def t8089 : CertTree := (.advance 0 2 t21611)
theorem t8089_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,0,3,0,5] [] [] t8089 = true := by
  dsimp only [t8089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21611_ok]
  decide +kernel
def t8088 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t8088_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,3,0,5] [6] [] t8088 = true := by
  decide +kernel
def t8087 : CertTree := (.branch false t21606 [(1,t21607),(2,t21608),(4,t21609),(6,t21610)])
theorem t8087_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,3,5,6] [] [] t8087 = true := by
  dsimp only [t8087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21606_ok,t21607_ok,t21608_ok,t21609_ok,t21610_ok]
  decide +kernel
def t8086 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8086_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,6,3,5,0] [] [] t8086 = true := by
  decide +kernel
def t8085 : CertTree := (.conflictDup 3 5 7 9)
theorem t8085_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,0,3,5,0] [] [] t8085 = true := by
  decide +kernel
def t8084 : CertTree := (.conflictDup 2 4 7 9)
theorem t8084_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,0,3,5,0] [] [] t8084 = true := by
  decide +kernel
def t8083 : CertTree := (.dual 10004 [(417,p 0x15294914a41528e626494834618830c2),(833,p 0x15294914a41320e61a314824418820c2),(5417,p 0x5294)] [])
theorem t8083_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,0,3,5,0] [] [] t8083 = true := by
  decide +kernel
def t8082 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t8082_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,3,5,0] [6] [] t8082 = true := by
  decide +kernel
def t8081 : CertTree := (.branch false t21600 [(2,t21601),(4,t21602),(6,t21603),(8,t21604),(9,t21605)])
theorem t8081_ok : checkTreeNode 11 72 7 [1,5,0,2,0,4,0,3,0,0] [] [] t8081 = true := by
  dsimp only [t8081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21600_ok,t21601_ok,t21602_ok,t21603_ok,t21604_ok,t21605_ok]
  decide +kernel
def t8080 : CertTree := (.branch false t21594 [(1,t21595),(2,t21596),(5,t21597),(6,t21598),(8,t21599)])
theorem t8080_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,0,3,0,5] [] [] t8080 = true := by
  dsimp only [t8080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21594_ok,t21595_ok,t21596_ok,t21597_ok,t21598_ok,t21599_ok]
  decide +kernel
def t8079 : CertTree := (.branch false t21588 [(1,t21589),(2,t21590),(5,t21591),(6,t21592),(9,t21593)])
theorem t8079_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,0,3,5,0] [] [] t8079 = true := by
  dsimp only [t8079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21588_ok,t21589_ok,t21590_ok,t21591_ok,t21592_ok,t21593_ok]
  decide +kernel
def t2368 : CertTree := (.branch false t8094 [(1,t8095),(2,t8096),(4,t8097),(5,t8098),(8,t8099)])
theorem t2368_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,3,0,5] [] [] t2368 = true := by
  dsimp only [t2368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8094_ok,t8095_ok,t8096_ok,t8097_ok,t8098_ok,t8099_ok]
  decide +kernel
def t2367 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2367_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,3,5,0] [] [] t2367 = true := by
  decide +kernel
def t2366 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2366_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,4,3,0,0] [] [] t2366 = true := by
  decide +kernel
def t2365 : CertTree := (.conflictDup 3 5 6 8)
theorem t2365_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,4,3,0,0] [] [] t2365 = true := by
  decide +kernel
def t2364 : CertTree := (.conflictDup 2 4 6 8)
theorem t2364_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,4,3,0,0] [] [] t2364 = true := by
  decide +kernel
def t2363 : CertTree := (.dual 10003 [(490,p 0x2aa94940a49c9a239482c418820c2),(883,p 0x2aa94940a49c89e31482c418820c2),(98,p 0x2aa94940a49c896294824318818c2),(588,p 0x5494a4294a),(98,p 0x2a4a52),(3431,p 0x5294)] [])
theorem t2363_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,4,3,0,0] [] [] t2363 = true := by
  decide +kernel
def t2362 : CertTree := (.dual 30 [(1,p 0x55529281493954472906962882),(2,p 0x55529281493913c62905922082),(2,p 0x2aa94940f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t2362_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,3,0,0] [5] [] t2362 = true := by
  decide +kernel
def t2361 : CertTree := (.branch false t8088 [(1,t8089),(2,t8090),(4,t8091),(6,t8092),(8,t8093)])
theorem t2361_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,3,0,5] [] [] t2361 = true := by
  dsimp only [t2361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8088_ok,t8089_ok,t8090_ok,t8091_ok,t8092_ok,t8093_ok]
  decide +kernel
def t2360 : CertTree := (.branch false t8082 [(1,t8083),(2,t8084),(4,t8085),(6,t8086),(9,t8087)])
theorem t2360_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,3,5,0] [] [] t2360 = true := by
  dsimp only [t2360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8082_ok,t8083_ok,t8084_ok,t8085_ok,t8086_ok,t8087_ok]
  decide +kernel
def t2359 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2359_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,5,3,0,0] [] [] t2359 = true := by
  decide +kernel
def t2358 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2358_ok : checkTreeNode 11 72 6 [1,0,0,2,5,4,0,3,0,0] [] [] t2358 = true := by
  decide +kernel
def t2357 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2357_ok : checkTreeNode 11 72 6 [1,0,5,2,0,4,0,3,0,0] [] [] t2357 = true := by
  decide +kernel
def t2356 : CertTree := (.advance 0 2 t8081)
theorem t2356_ok : checkTreeNode 11 72 6 [1,5,0,2,0,4,0,3,0,0] [] [] t2356 = true := by
  dsimp only [t2356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8081_ok]
  decide +kernel
def t2355 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2355_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,3,0,0] [5] [] t2355 = true := by
  decide +kernel
def t2354 : CertTree := (.advance 3 5 t8080)
theorem t2354_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,3,0,5] [] [] t2354 = true := by
  dsimp only [t2354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8080_ok]
  decide +kernel
def t2353 : CertTree := (.advance 3 5 t8079)
theorem t2353_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,3,5,0] [] [] t2353 = true := by
  dsimp only [t2353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8079_ok]
  decide +kernel
def t2352 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2352_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,5,3,0,0] [] [] t2352 = true := by
  decide +kernel
def t2351 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2351_ok : checkTreeNode 11 72 6 [1,0,0,2,4,5,0,3,0,0] [] [] t2351 = true := by
  decide +kernel
def t2350 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t2350_ok : checkTreeNode 11 72 6 [1,0,5,2,4,0,0,3,0,0] [] [] t2350 = true := by
  decide +kernel
def t2349 : CertTree := (.conflictDup 0 2 3 5)
theorem t2349_ok : checkTreeNode 11 72 6 [1,5,0,2,4,0,0,3,0,0] [] [] t2349 = true := by
  decide +kernel
def t2348 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873106962882),(2,p 0x55529282a88e62863105922082),(2,p 0x2aa94940f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t2348_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,3,0,0] [5] [] t2348 = true := by
  decide +kernel
def t486 : CertTree := (.branch false t2362 [(1,t2363),(2,t2364),(4,t2365),(5,t2366),(8,t2367),(9,t2368)])
theorem t486_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,4,3,0,0] [] [] t486 = true := by
  dsimp only [t486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2362_ok,t2363_ok,t2364_ok,t2365_ok,t2366_ok,t2367_ok,t2368_ok]
  decide +kernel
def t485 : CertTree := (.branch false t2355 [(1,t2356),(2,t2357),(4,t2358),(6,t2359),(8,t2360),(9,t2361)])
theorem t485_ok : checkTreeNode 11 72 5 [1,0,0,2,0,4,0,3,0,0] [] [] t485 = true := by
  dsimp only [t485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2355_ok,t2356_ok,t2357_ok,t2358_ok,t2359_ok,t2360_ok,t2361_ok]
  decide +kernel
def t484 : CertTree := (.branch false t2348 [(1,t2349),(2,t2350),(5,t2351),(6,t2352),(8,t2353),(9,t2354)])
theorem t484_ok : checkTreeNode 11 72 5 [1,0,0,2,4,0,0,3,0,0] [] [] t484 = true := by
  dsimp only [t484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2348_ok,t2349_ok,t2350_ok,t2351_ok,t2352_ok,t2353_ok,t2354_ok]
  decide +kernel
end Pure11L72
