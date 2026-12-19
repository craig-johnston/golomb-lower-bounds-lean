import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225450 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225450_ok : checkTreeNode 11 72 15 [2,10,0,6,1,14,4,5,8,3] [] [] t225450 = true := by
  decide +kernel
def t225449 : CertTree := (.conflictDup 2 4 6 10)
theorem t225449_ok : checkTreeNode 11 72 15 [2,10,14,6,1,0,4,5,8,3] [] [] t225449 = true := by
  decide +kernel
def t225448 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225448_ok : checkTreeNode 11 72 15 [2,10,0,6,1,0,4,5,8,3] [14] [] t225448 = true := by
  decide +kernel
def t219504 : CertTree := (.branch false t225448 [(2,t225449),(5,t225450)])
theorem t219504_ok : checkTreeNode 11 72 14 [2,10,0,6,1,0,4,5,8,3] [] [] t219504 = true := by
  dsimp only [t219504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225448_ok,t225449_ok,t225450_ok]
  decide +kernel
def t219503 : CertTree := (.conflictDup 4 7 7 10)
theorem t219503_ok : checkTreeNode 11 72 14 [2,9,0,5,1,13,4,8,7,3] [] [] t219503 = true := by
  decide +kernel
def t219502 : CertTree := (.conflictDup 2 4 7 10)
theorem t219502_ok : checkTreeNode 11 72 14 [2,9,13,5,1,0,4,8,7,3] [] [] t219502 = true := by
  decide +kernel
def t219501 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219501_ok : checkTreeNode 11 72 14 [2,9,0,5,1,0,4,8,7,3] [13] [] t219501 = true := by
  decide +kernel
def t219500 : CertTree := (.conflictDup 3 6 7 10)
theorem t219500_ok : checkTreeNode 11 72 14 [2,8,0,5,1,13,4,7,9,3] [] [] t219500 = true := by
  decide +kernel
def t219499 : CertTree := (.conflictDup 2 5 7 10)
theorem t219499_ok : checkTreeNode 11 72 14 [2,8,13,5,1,0,4,7,9,3] [] [] t219499 = true := by
  decide +kernel
def t219498 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219498_ok : checkTreeNode 11 72 14 [2,8,0,5,1,0,4,7,9,3] [13] [] t219498 = true := by
  decide +kernel
def t219497 : CertTree := (.conflictDup 5 7 7 10)
theorem t219497_ok : checkTreeNode 11 72 14 [2,5,0,10,1,13,4,8,6,3] [] [] t219497 = true := by
  decide +kernel
def t219496 : CertTree := (.conflictDup 1 3 6 9)
theorem t219496_ok : checkTreeNode 11 72 14 [2,5,13,10,1,0,4,8,6,3] [] [] t219496 = true := by
  decide +kernel
def t219495 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t219495_ok : checkTreeNode 11 72 14 [2,5,0,10,1,0,4,8,6,3] [13] [] t219495 = true := by
  decide +kernel
def t206289 : CertTree := (.conflictDup 3 6 6 9)
theorem t206289_ok : checkTreeNode 11 72 13 [2,9,0,6,1,12,4,10,5,3] [] [] t206289 = true := by
  decide +kernel
def t206288 : CertTree := (.conflictDup 2 4 7 10)
theorem t206288_ok : checkTreeNode 11 72 13 [2,9,12,6,1,0,4,10,5,3] [] [] t206288 = true := by
  decide +kernel
def t206287 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206287_ok : checkTreeNode 11 72 13 [2,9,0,6,1,0,4,10,5,3] [12] [] t206287 = true := by
  decide +kernel
def t206286 : CertTree := (.conflictDup 2 5 7 9)
theorem t206286_ok : checkTreeNode 11 72 13 [2,9,10,6,1,0,4,12,5,3] [] [] t206286 = true := by
  decide +kernel
def t206285 : CertTree := (.conflictDup 2 4 5 7)
theorem t206285_ok : checkTreeNode 11 72 13 [2,9,10,6,1,12,4,0,5,3] [] [] t206285 = true := by
  decide +kernel
def t206284 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206284_ok : checkTreeNode 11 72 13 [2,9,10,6,1,0,4,0,5,3] [12] [] t206284 = true := by
  decide +kernel
def t206283 : CertTree := (.conflictDup 2 5 7 9)
theorem t206283_ok : checkTreeNode 11 72 13 [2,7,6,10,1,0,4,12,5,3] [] [] t206283 = true := by
  decide +kernel
def t206282 : CertTree := (.conflictDup 2 4 5 7)
theorem t206282_ok : checkTreeNode 11 72 13 [2,7,6,10,1,12,4,0,5,3] [] [] t206282 = true := by
  decide +kernel
def t206281 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206281_ok : checkTreeNode 11 72 13 [2,7,6,10,1,0,4,0,5,3] [12] [] t206281 = true := by
  decide +kernel
def t206280 : CertTree := (.advance 7 9 t219504)
theorem t206280_ok : checkTreeNode 11 72 13 [2,10,0,6,1,0,4,5,8,3] [] [] t206280 = true := by
  dsimp only [t206280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219504_ok]
  decide +kernel
def t206279 : CertTree := (.branch false t219501 [(2,t219502),(5,t219503)])
theorem t206279_ok : checkTreeNode 11 72 13 [2,9,0,5,1,0,4,8,7,3] [] [] t206279 = true := by
  dsimp only [t206279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219501_ok,t219502_ok,t219503_ok]
  decide +kernel
def t206278 : CertTree := (.branch false t219498 [(2,t219499),(5,t219500)])
theorem t206278_ok : checkTreeNode 11 72 13 [2,8,0,5,1,0,4,7,9,3] [] [] t206278 = true := by
  dsimp only [t206278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219498_ok,t219499_ok,t219500_ok]
  decide +kernel
def t206277 : CertTree := (.conflictDup 3 6 7 9)
theorem t206277_ok : checkTreeNode 11 72 13 [2,7,0,5,1,12,4,10,8,3] [] [] t206277 = true := by
  decide +kernel
def t206276 : CertTree := (.conflictDup 0 3 7 10)
theorem t206276_ok : checkTreeNode 11 72 13 [2,7,12,5,1,0,4,10,8,3] [] [] t206276 = true := by
  decide +kernel
def t206275 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206275_ok : checkTreeNode 11 72 13 [2,7,0,5,1,0,4,10,8,3] [12] [] t206275 = true := by
  decide +kernel
def t206274 : CertTree := (.branch false t219495 [(2,t219496),(5,t219497)])
theorem t206274_ok : checkTreeNode 11 72 13 [2,5,0,10,1,0,4,8,6,3] [] [] t206274 = true := by
  dsimp only [t206274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219495_ok,t219496_ok,t219497_ok]
  decide +kernel
def t206273 : CertTree := (.conflictDup 2 4 7 9)
theorem t206273_ok : checkTreeNode 11 72 13 [2,5,8,10,1,0,4,12,6,3] [] [] t206273 = true := by
  decide +kernel
def t206272 : CertTree := (.conflictDup 1 3 4 6)
theorem t206272_ok : checkTreeNode 11 72 13 [2,5,8,10,1,12,4,0,6,3] [] [] t206272 = true := by
  decide +kernel
def t206271 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206271_ok : checkTreeNode 11 72 13 [2,5,8,10,1,0,4,0,6,3] [12] [] t206271 = true := by
  decide +kernel
def t206270 : CertTree := (.conflictDup 4 7 7 9)
theorem t206270_ok : checkTreeNode 11 72 13 [2,5,0,8,1,12,4,6,11,3] [] [] t206270 = true := by
  decide +kernel
def t206269 : CertTree := (.conflictDup 2 4 7 10)
theorem t206269_ok : checkTreeNode 11 72 13 [2,5,12,8,1,0,4,6,11,3] [] [] t206269 = true := by
  decide +kernel
def t206268 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206268_ok : checkTreeNode 11 72 13 [2,5,0,8,1,0,4,6,11,3] [12] [] t206268 = true := by
  decide +kernel
def t181553 : CertTree := (.conflictDup 3 6 6 9)
theorem t181553_ok : checkTreeNode 11 72 12 [2,10,0,6,1,11,4,9,5,3] [] [] t181553 = true := by
  decide +kernel
def t181552 : CertTree := (.conflictDup 2 4 7 10)
theorem t181552_ok : checkTreeNode 11 72 12 [2,10,11,6,1,0,4,9,5,3] [] [] t181552 = true := by
  decide +kernel
def t181551 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181551_ok : checkTreeNode 11 72 12 [2,10,0,6,1,0,4,9,5,3] [11] [] t181551 = true := by
  decide +kernel
def t181550 : CertTree := (.conflictDup 1 3 7 10)
theorem t181550_ok : checkTreeNode 11 72 12 [2,10,9,6,1,0,4,11,5,3] [] [] t181550 = true := by
  decide +kernel
def t181549 : CertTree := (.conflictDup 2 4 5 7)
theorem t181549_ok : checkTreeNode 11 72 12 [2,10,9,6,1,11,4,0,5,3] [] [] t181549 = true := by
  decide +kernel
def t181548 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t181548_ok : checkTreeNode 11 72 12 [2,10,9,6,1,0,4,0,5,3] [11] [] t181548 = true := by
  decide +kernel
def t181547 : CertTree := (.branch false t206287 [(2,t206288),(5,t206289)])
theorem t181547_ok : checkTreeNode 11 72 12 [2,9,0,6,1,0,4,10,5,3] [] [] t181547 = true := by
  dsimp only [t181547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206287_ok,t206288_ok,t206289_ok]
  decide +kernel
def t181546 : CertTree := (.branch false t206284 [(5,t206285),(7,t206286)])
theorem t181546_ok : checkTreeNode 11 72 12 [2,9,10,6,1,0,4,0,5,3] [] [] t181546 = true := by
  dsimp only [t181546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206284_ok,t206285_ok,t206286_ok]
  decide +kernel
def t181545 : CertTree := (.branch false t206281 [(5,t206282),(7,t206283)])
theorem t181545_ok : checkTreeNode 11 72 12 [2,7,6,10,1,0,4,0,5,3] [] [] t181545 = true := by
  dsimp only [t181545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206281_ok,t206282_ok,t206283_ok]
  decide +kernel
def t181544 : CertTree := (.advance 0 2 t206280)
theorem t181544_ok : checkTreeNode 11 72 12 [2,10,0,6,1,0,4,5,8,3] [] [] t181544 = true := by
  dsimp only [t181544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206280_ok]
  decide +kernel
def t181543 : CertTree := (.conflictDup 5 7 7 10)
theorem t181543_ok : checkTreeNode 11 72 12 [2,6,0,0,1,11,4,5,7,3] [] [] t181543 = true := by
  decide +kernel
def t181542 : CertTree := (.conflictDup 3 5 7 9)
theorem t181542_ok : checkTreeNode 11 72 12 [2,6,0,11,1,0,4,5,7,3] [] [] t181542 = true := by
  decide +kernel
def t181541 : CertTree := (.conflictDup 0 3 6 10)
theorem t181541_ok : checkTreeNode 11 72 12 [2,6,11,0,1,0,4,5,7,3] [] [] t181541 = true := by
  decide +kernel
def t181540 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t181540_ok : checkTreeNode 11 72 12 [2,6,0,0,1,0,4,5,7,3] [11] [] t181540 = true := by
  decide +kernel
def t181539 : CertTree := (.advance 6 8 t206279)
theorem t181539_ok : checkTreeNode 11 72 12 [2,9,0,5,1,0,4,8,7,3] [] [] t181539 = true := by
  dsimp only [t181539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206279_ok]
  decide +kernel
def t181538 : CertTree := (.advance 8 10 t206278)
theorem t181538_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,4,7,9,3] [] [] t181538 = true := by
  dsimp only [t181538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206278_ok]
  decide +kernel
def t181537 : CertTree := (.branch false t206275 [(2,t206276),(5,t206277)])
theorem t181537_ok : checkTreeNode 11 72 12 [2,7,0,5,1,0,4,10,8,3] [] [] t181537 = true := by
  dsimp only [t181537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206275_ok,t206276_ok,t206277_ok]
  decide +kernel
def t181536 : CertTree := (.conflictDup 3 7 7 10)
theorem t181536_ok : checkTreeNode 11 72 12 [2,7,0,5,1,11,4,8,10,3] [] [] t181536 = true := by
  decide +kernel
def t181535 : CertTree := (.conflictDup 1 3 7 9)
theorem t181535_ok : checkTreeNode 11 72 12 [2,7,11,5,1,0,4,8,10,3] [] [] t181535 = true := by
  decide +kernel
def t181534 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181534_ok : checkTreeNode 11 72 12 [2,7,0,5,1,0,4,8,10,3] [11] [] t181534 = true := by
  decide +kernel
def t181533 : CertTree := (.conflictDup 3 6 7 10)
theorem t181533_ok : checkTreeNode 11 72 12 [2,0,5,7,1,11,4,10,6,3] [] [] t181533 = true := by
  decide +kernel
def t181532 : CertTree := (.conflictDup 1 3 7 9)
theorem t181532_ok : checkTreeNode 11 72 12 [2,11,5,7,1,0,4,10,6,3] [] [] t181532 = true := by
  decide +kernel
def t181531 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t181531_ok : checkTreeNode 11 72 12 [2,0,5,7,1,0,4,10,6,3] [11] [] t181531 = true := by
  decide +kernel
def t181530 : CertTree := (.advance 6 8 t206274)
theorem t181530_ok : checkTreeNode 11 72 12 [2,5,0,10,1,0,4,8,6,3] [] [] t181530 = true := by
  dsimp only [t181530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206274_ok]
  decide +kernel
def t181529 : CertTree := (.conflictDup 4 7 7 9)
theorem t181529_ok : checkTreeNode 11 72 12 [2,5,8,0,1,11,4,10,6,3] [] [] t181529 = true := by
  decide +kernel
def t181528 : CertTree := (.conflictDup 2 4 7 10)
theorem t181528_ok : checkTreeNode 11 72 12 [2,5,8,11,1,0,4,10,6,3] [] [] t181528 = true := by
  decide +kernel
def t181527 : CertTree := (.dual 10000 [(1667,p 0x1e318a2c420c2104),(1666,p 0x3c63142908)] [])
theorem t181527_ok : checkTreeNode 11 72 12 [2,5,8,0,1,0,4,10,6,3] [11] [] t181527 = true := by
  decide +kernel
def t181526 : CertTree := (.branch false t206271 [(5,t206272),(7,t206273)])
theorem t181526_ok : checkTreeNode 11 72 12 [2,5,8,10,1,0,4,0,6,3] [] [] t181526 = true := by
  dsimp only [t181526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206271_ok,t206272_ok,t206273_ok]
  decide +kernel
def t181525 : CertTree := (.branch false t206268 [(2,t206269),(5,t206270)])
theorem t181525_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,4,6,11,3] [] [] t181525 = true := by
  dsimp only [t181525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206268_ok,t206269_ok,t206270_ok]
  decide +kernel
def t181524 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t181524_ok : checkTreeNode 11 72 12 [2,5,0,8,1,11,4,6,0,3] [] [] t181524 = true := by
  decide +kernel
def t181523 : CertTree := (.dual 8 [(1,p 0x54a4a0524e4483143988)] [])
theorem t181523_ok : checkTreeNode 11 72 12 [2,5,11,8,1,0,4,6,0,3] [] [] t181523 = true := by
  decide +kernel
def t181522 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t181522_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,4,6,0,3] [11] [] t181522 = true := by
  decide +kernel
def t148122 : CertTree := (.conflictDup 3 6 7 10)
theorem t148122_ok : checkTreeNode 11 72 11 [2,0,0,6,1,10,4,9,5,3] [] [] t148122 = true := by
  decide +kernel
def t148121 : CertTree := (.conflictDup 2 5 7 10)
theorem t148121_ok : checkTreeNode 11 72 11 [2,0,10,6,1,0,4,9,5,3] [] [] t148121 = true := by
  decide +kernel
def t148120 : CertTree := (.branch false t181551 [(2,t181552),(5,t181553)])
theorem t148120_ok : checkTreeNode 11 72 11 [2,10,0,6,1,0,4,9,5,3] [] [] t148120 = true := by
  dsimp only [t148120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181551_ok,t181552_ok,t181553_ok]
  decide +kernel
def t148119 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t148119_ok : checkTreeNode 11 72 11 [2,0,0,6,1,0,4,9,5,3] [10] [] t148119 = true := by
  decide +kernel
def t148118 : CertTree := (.conflictDup 2 4 7 9)
theorem t148118_ok : checkTreeNode 11 72 11 [2,0,9,6,1,0,4,10,5,3] [] [] t148118 = true := by
  decide +kernel
def t148117 : CertTree := (.conflictDup 2 4 4 7)
theorem t148117_ok : checkTreeNode 11 72 11 [2,0,9,6,1,10,4,0,5,3] [] [] t148117 = true := by
  decide +kernel
def t148116 : CertTree := (.branch false t181548 [(5,t181549),(7,t181550)])
theorem t148116_ok : checkTreeNode 11 72 11 [2,10,9,6,1,0,4,0,5,3] [] [] t148116 = true := by
  dsimp only [t148116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181548_ok,t181549_ok,t181550_ok]
  decide +kernel
def t148115 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148115_ok : checkTreeNode 11 72 11 [2,0,9,6,1,0,4,0,5,3] [10] [] t148115 = true := by
  decide +kernel
def t148114 : CertTree := (.advance 0 2 t181547)
theorem t148114_ok : checkTreeNode 11 72 11 [2,9,0,6,1,0,4,10,5,3] [] [] t148114 = true := by
  dsimp only [t148114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181547_ok]
  decide +kernel
def t148113 : CertTree := (.conflictDup 0 2 4 6)
theorem t148113_ok : checkTreeNode 11 72 11 [2,9,0,6,1,10,4,0,5,3] [] [] t148113 = true := by
  decide +kernel
def t148112 : CertTree := (.advance 0 2 t181546)
theorem t148112_ok : checkTreeNode 11 72 11 [2,9,10,6,1,0,4,0,5,3] [] [] t148112 = true := by
  dsimp only [t148112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181546_ok]
  decide +kernel
def t148111 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t148111_ok : checkTreeNode 11 72 11 [2,9,0,6,1,0,4,0,5,3] [10] [] t148111 = true := by
  decide +kernel
def t148110 : CertTree := (.conflictDup 0 3 7 9)
theorem t148110_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,4,10,5,3] [] [] t148110 = true := by
  decide +kernel
def t148109 : CertTree := (.conflictDup 0 3 4 7)
theorem t148109_ok : checkTreeNode 11 72 11 [2,7,6,0,1,10,4,0,5,3] [] [] t148109 = true := by
  decide +kernel
def t148108 : CertTree := (.advance 3 5 t181545)
theorem t148108_ok : checkTreeNode 11 72 11 [2,7,6,10,1,0,4,0,5,3] [] [] t148108 = true := by
  dsimp only [t148108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181545_ok]
  decide +kernel
def t148107 : CertTree := (.dual 10001 [(476,p 0x2a520e3c731468a41852082902),(1429,p 0xa92838f1cc5162906)] [])
theorem t148107_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,4,0,5,3] [10] [] t148107 = true := by
  decide +kernel
def t148106 : CertTree := (.conflictDup 4 6 8 10)
theorem t148106_ok : checkTreeNode 11 72 11 [2,0,0,6,1,10,4,5,8,3] [] [] t148106 = true := by
  decide +kernel
def t148105 : CertTree := (.conflictDup 2 4 7 10)
theorem t148105_ok : checkTreeNode 11 72 11 [2,0,10,6,1,0,4,5,8,3] [] [] t148105 = true := by
  decide +kernel
def t148104 : CertTree := (.advance 8 10 t181544)
theorem t148104_ok : checkTreeNode 11 72 11 [2,10,0,6,1,0,4,5,8,3] [] [] t148104 = true := by
  dsimp only [t148104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181544_ok]
  decide +kernel
def t148103 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t148103_ok : checkTreeNode 11 72 11 [2,0,0,6,1,0,4,5,8,3] [10] [] t148103 = true := by
  decide +kernel
def t148102 : CertTree := (.branch false t181540 [(2,t181541),(3,t181542),(5,t181543)])
theorem t148102_ok : checkTreeNode 11 72 11 [2,6,0,0,1,0,4,5,7,3] [] [] t148102 = true := by
  dsimp only [t148102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181540_ok,t181541_ok,t181542_ok,t181543_ok]
  decide +kernel
def t148101 : CertTree := (.conflictDup 1 3 8 10)
theorem t148101_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,4,5,10,3] [] [] t148101 = true := by
  decide +kernel
def t148100 : CertTree := (.conflictDup 0 3 4 7)
theorem t148100_ok : checkTreeNode 11 72 11 [2,6,7,0,1,10,4,5,0,3] [] [] t148100 = true := by
  decide +kernel
def t148099 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t148099_ok : checkTreeNode 11 72 11 [2,6,7,10,1,0,4,5,0,3] [] [] t148099 = true := by
  decide +kernel
def t148098 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148098_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,4,5,0,3] [10] [] t148098 = true := by
  decide +kernel
def t148097 : CertTree := (.advance 0 2 t181539)
theorem t148097_ok : checkTreeNode 11 72 11 [2,9,0,5,1,0,4,8,7,3] [] [] t148097 = true := by
  dsimp only [t148097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181539_ok]
  decide +kernel
def t148096 : CertTree := (.advance 6 8 t181538)
theorem t148096_ok : checkTreeNode 11 72 11 [2,8,0,5,1,0,4,7,9,3] [] [] t148096 = true := by
  dsimp only [t148096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181538_ok]
  decide +kernel
def t148095 : CertTree := (.advance 8 10 t181537)
theorem t148095_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,4,10,8,3] [] [] t148095 = true := by
  dsimp only [t148095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181537_ok]
  decide +kernel
def t148094 : CertTree := (.conflictDup 4 6 8 10)
theorem t148094_ok : checkTreeNode 11 72 11 [2,7,0,5,1,10,4,0,8,3] [] [] t148094 = true := by
  decide +kernel
def t148093 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148093_ok : checkTreeNode 11 72 11 [2,7,10,5,1,0,4,0,8,3] [] [] t148093 = true := by
  decide +kernel
def t148092 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t148092_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,4,0,8,3] [10] [] t148092 = true := by
  decide +kernel
def t148091 : CertTree := (.branch false t181534 [(2,t181535),(5,t181536)])
theorem t148091_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,4,8,10,3] [] [] t148091 = true := by
  dsimp only [t148091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181534_ok,t181535_ok,t181536_ok]
  decide +kernel
def t148090 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t148090_ok : checkTreeNode 11 72 11 [2,7,0,5,1,10,4,8,0,3] [] [] t148090 = true := by
  decide +kernel
def t148089 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t148089_ok : checkTreeNode 11 72 11 [2,7,10,5,1,0,4,8,0,3] [] [] t148089 = true := by
  decide +kernel
def t148088 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148088_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,4,8,0,3] [10] [] t148088 = true := by
  decide +kernel
def t148087 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t148087_ok : checkTreeNode 11 72 11 [2,0,5,0,1,7,4,10,6,3] [] [] t148087 = true := by
  decide +kernel
def t148086 : CertTree := (.conflictDup 3 5 5 7)
theorem t148086_ok : checkTreeNode 11 72 11 [2,0,5,10,1,7,4,0,6,3] [] [] t148086 = true := by
  decide +kernel
def t148085 : CertTree := (.conflictDup 0 2 4 7)
theorem t148085_ok : checkTreeNode 11 72 11 [2,10,5,0,1,7,4,0,6,3] [] [] t148085 = true := by
  decide +kernel
def t148084 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148084_ok : checkTreeNode 11 72 11 [2,0,5,0,1,7,4,0,6,3] [10] [] t148084 = true := by
  decide +kernel
def t148083 : CertTree := (.branch false t181531 [(1,t181532),(5,t181533)])
theorem t148083_ok : checkTreeNode 11 72 11 [2,0,5,7,1,0,4,10,6,3] [] [] t148083 = true := by
  dsimp only [t148083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181531_ok,t181532_ok,t181533_ok]
  decide +kernel
def t148082 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t148082_ok : checkTreeNode 11 72 11 [2,0,5,7,1,10,4,0,6,3] [] [] t148082 = true := by
  decide +kernel
def t148081 : CertTree := (.conflictDup 0 2 2 4)
theorem t148081_ok : checkTreeNode 11 72 11 [2,10,5,7,1,0,4,0,6,3] [] [] t148081 = true := by
  decide +kernel
def t148080 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148080_ok : checkTreeNode 11 72 11 [2,0,5,7,1,0,4,0,6,3] [10] [] t148080 = true := by
  decide +kernel
def t148079 : CertTree := (.conflictDup 5 7 7 9)
theorem t148079_ok : checkTreeNode 11 72 11 [2,5,0,0,1,10,4,8,6,3] [] [] t148079 = true := by
  decide +kernel
def t148078 : CertTree := (.advance 3 5 t181530)
theorem t148078_ok : checkTreeNode 11 72 11 [2,5,0,10,1,0,4,8,6,3] [] [] t148078 = true := by
  dsimp only [t148078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181530_ok]
  decide +kernel
def t148077 : CertTree := (.conflictDup 0 3 7 10)
theorem t148077_ok : checkTreeNode 11 72 11 [2,5,10,0,1,0,4,8,6,3] [] [] t148077 = true := by
  decide +kernel
def t148076 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148076_ok : checkTreeNode 11 72 11 [2,5,0,0,1,0,4,8,6,3] [10] [] t148076 = true := by
  decide +kernel
def t148075 : CertTree := (.branch false t181527 [(3,t181528),(5,t181529)])
theorem t148075_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,4,10,6,3] [] [] t148075 = true := by
  dsimp only [t148075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181527_ok,t181528_ok,t181529_ok]
  decide +kernel
def t148074 : CertTree := (.conflictDup 0 3 4 7)
theorem t148074_ok : checkTreeNode 11 72 11 [2,5,8,0,1,10,4,0,6,3] [] [] t148074 = true := by
  decide +kernel
def t148073 : CertTree := (.advance 3 5 t181526)
theorem t148073_ok : checkTreeNode 11 72 11 [2,5,8,10,1,0,4,0,6,3] [] [] t148073 = true := by
  dsimp only [t148073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181526_ok]
  decide +kernel
def t148072 : CertTree := (.dual 10001 [(476,p 0x2a520e3c731468a41852082902),(1429,p 0xa92838f1cc5162906)] [])
theorem t148072_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,4,0,6,3] [10] [] t148072 = true := by
  decide +kernel
def t148071 : CertTree := (.branch false t181522 [(2,t181523),(5,t181524),(8,t181525)])
theorem t148071_ok : checkTreeNode 11 72 11 [2,5,0,8,1,0,4,6,0,3] [] [] t148071 = true := by
  dsimp only [t148071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181522_ok,t181523_ok,t181524_ok,t181525_ok]
  decide +kernel
def t108812 : CertTree := (.branch false t148119 [(1,t148120),(2,t148121),(5,t148122)])
theorem t108812_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,4,9,5,3] [] [] t108812 = true := by
  dsimp only [t108812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148119_ok,t148120_ok,t148121_ok,t148122_ok]
  decide +kernel
def t108811 : CertTree := (.dual 16 [(1,p 0x2a520e290614828a41079e3082),(1,p 0x842048a1082)] [])
theorem t108811_ok : checkTreeNode 11 72 10 [2,0,0,6,1,9,4,0,5,3] [] [] t108811 = true := by
  decide +kernel
def t108810 : CertTree := (.branch false t148115 [(1,t148116),(5,t148117),(7,t148118)])
theorem t108810_ok : checkTreeNode 11 72 10 [2,0,9,6,1,0,4,0,5,3] [] [] t108810 = true := by
  dsimp only [t108810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148115_ok,t148116_ok,t148117_ok,t148118_ok]
  decide +kernel
def t108809 : CertTree := (.branch false t148111 [(2,t148112),(5,t148113),(7,t148114)])
theorem t108809_ok : checkTreeNode 11 72 10 [2,9,0,6,1,0,4,0,5,3] [] [] t108809 = true := by
  dsimp only [t108809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148111_ok,t148112_ok,t148113_ok,t148114_ok]
  decide +kernel
def t108808 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t108808_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,4,0,5,3] [9] [] t108808 = true := by
  decide +kernel
def t108807 : CertTree := (.branch false t148107 [(3,t148108),(5,t148109),(7,t148110)])
theorem t108807_ok : checkTreeNode 11 72 10 [2,7,6,0,1,0,4,0,5,3] [] [] t108807 = true := by
  dsimp only [t108807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148107_ok,t148108_ok,t148109_ok,t148110_ok]
  decide +kernel
def t108806 : CertTree := (.branch false t148103 [(1,t148104),(2,t148105),(5,t148106)])
theorem t108806_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,4,5,8,3] [] [] t108806 = true := by
  dsimp only [t108806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148103_ok,t148104_ok,t148105_ok,t148106_ok]
  decide +kernel
def t108805 : CertTree := (.advance 8 10 t148102)
theorem t108805_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,4,5,7,3] [] [] t108805 = true := by
  dsimp only [t108805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148102_ok]
  decide +kernel
def t108804 : CertTree := (.branch false t148098 [(3,t148099),(5,t148100),(8,t148101)])
theorem t108804_ok : checkTreeNode 11 72 10 [2,6,7,0,1,0,4,5,0,3] [] [] t108804 = true := by
  dsimp only [t108804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148098_ok,t148099_ok,t148100_ok,t148101_ok]
  decide +kernel
def t108803 : CertTree := (.conflictDup 4 6 8 10)
theorem t108803_ok : checkTreeNode 11 72 10 [2,0,0,5,1,9,4,8,7,3] [] [] t108803 = true := by
  decide +kernel
def t108802 : CertTree := (.conflictDup 2 5 7 9)
theorem t108802_ok : checkTreeNode 11 72 10 [2,0,9,5,1,0,4,8,7,3] [] [] t108802 = true := by
  decide +kernel
def t108801 : CertTree := (.advance 8 10 t148097)
theorem t108801_ok : checkTreeNode 11 72 10 [2,9,0,5,1,0,4,8,7,3] [] [] t108801 = true := by
  dsimp only [t108801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148097_ok]
  decide +kernel
def t108800 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108800_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,4,8,7,3] [9] [] t108800 = true := by
  decide +kernel
def t108799 : CertTree := (.advance 0 2 t148096)
theorem t108799_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,4,7,9,3] [] [] t108799 = true := by
  dsimp only [t108799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148096_ok]
  decide +kernel
def t108798 : CertTree := (.conflictDup 0 2 4 6)
theorem t108798_ok : checkTreeNode 11 72 10 [2,8,0,5,1,9,4,7,0,3] [] [] t108798 = true := by
  decide +kernel
def t108797 : CertTree := (.dual 10002 [(556,p 0xa94940a49c88e62863103186),(555,p 0x54a4a0524e4473143188),(556,p 0x2a52503c73143188)] [])
theorem t108797_ok : checkTreeNode 11 72 10 [2,8,9,5,1,0,4,7,0,3] [] [] t108797 = true := by
  decide +kernel
def t108796 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t108796_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,4,7,0,3] [9] [] t108796 = true := by
  decide +kernel
def t108795 : CertTree := (.branch false t148092 [(2,t148093),(5,t148094),(7,t148095)])
theorem t108795_ok : checkTreeNode 11 72 10 [2,7,0,5,1,0,4,0,8,3] [] [] t108795 = true := by
  dsimp only [t108795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148092_ok,t148093_ok,t148094_ok,t148095_ok]
  decide +kernel
def t108794 : CertTree := (.branch false t148088 [(2,t148089),(5,t148090),(8,t148091)])
theorem t108794_ok : checkTreeNode 11 72 10 [2,7,0,5,1,0,4,8,0,3] [] [] t108794 = true := by
  dsimp only [t108794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148088_ok,t148089_ok,t148090_ok,t148091_ok]
  decide +kernel
def t108793 : CertTree := (.branch false t148084 [(1,t148085),(3,t148086),(7,t148087)])
theorem t108793_ok : checkTreeNode 11 72 10 [2,0,5,0,1,7,4,0,6,3] [] [] t108793 = true := by
  dsimp only [t108793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148084_ok,t148085_ok,t148086_ok,t148087_ok]
  decide +kernel
def t108792 : CertTree := (.branch false t148080 [(1,t148081),(5,t148082),(7,t148083)])
theorem t108792_ok : checkTreeNode 11 72 10 [2,0,5,7,1,0,4,0,6,3] [] [] t108792 = true := by
  dsimp only [t108792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148080_ok,t148081_ok,t148082_ok,t148083_ok]
  decide +kernel
def t108791 : CertTree := (.conflictDup 0 3 6 8)
theorem t108791_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,4,9,7,3] [] [] t108791 = true := by
  decide +kernel
def t108790 : CertTree := (.conflictDup 4 6 8 10)
theorem t108790_ok : checkTreeNode 11 72 10 [2,6,5,0,1,9,4,0,7,3] [] [] t108790 = true := by
  decide +kernel
def t108789 : CertTree := (.conflictDup 3 5 8 10)
theorem t108789_ok : checkTreeNode 11 72 10 [2,6,5,9,1,0,4,0,7,3] [] [] t108789 = true := by
  decide +kernel
def t108788 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t108788_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,4,0,7,3] [9] [] t108788 = true := by
  decide +kernel
def t108787 : CertTree := (.branch false t148076 [(2,t148077),(3,t148078),(5,t148079)])
theorem t108787_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,4,8,6,3] [] [] t108787 = true := by
  dsimp only [t108787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148076_ok,t148077_ok,t148078_ok,t148079_ok]
  decide +kernel
def t108786 : CertTree := (.branch false t148072 [(3,t148073),(5,t148074),(7,t148075)])
theorem t108786_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,4,0,6,3] [] [] t108786 = true := by
  dsimp only [t108786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148072_ok,t148073_ok,t148074_ok,t148075_ok]
  decide +kernel
def t108785 : CertTree := (.conflictDup 4 7 7 9)
theorem t108785_ok : checkTreeNode 11 72 10 [2,5,0,0,1,9,4,6,8,3] [] [] t108785 = true := by
  decide +kernel
def t108784 : CertTree := (.conflictDup 3 5 6 8)
theorem t108784_ok : checkTreeNode 11 72 10 [2,5,0,9,1,0,4,6,8,3] [] [] t108784 = true := by
  decide +kernel
def t108783 : CertTree := (.conflictDup 1 3 7 9)
theorem t108783_ok : checkTreeNode 11 72 10 [2,5,9,0,1,0,4,6,8,3] [] [] t108783 = true := by
  decide +kernel
def t108782 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108782_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,4,6,8,3] [9] [] t108782 = true := by
  decide +kernel
def t108781 : CertTree := (.advance 6 8 t148071)
theorem t108781_ok : checkTreeNode 11 72 10 [2,5,0,8,1,0,4,6,0,3] [] [] t108781 = true := by
  dsimp only [t108781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148071_ok]
  decide +kernel
def t108780 : CertTree := (.conflictDup 0 3 7 9)
theorem t108780_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,4,6,9,3] [] [] t108780 = true := by
  decide +kernel
def t108779 : CertTree := (.conflictDup 4 6 6 8)
theorem t108779_ok : checkTreeNode 11 72 10 [2,5,8,0,1,9,4,6,0,3] [] [] t108779 = true := by
  decide +kernel
def t108778 : CertTree := (.conflictDup 3 5 6 8)
theorem t108778_ok : checkTreeNode 11 72 10 [2,5,8,9,1,0,4,6,0,3] [] [] t108778 = true := by
  decide +kernel
def t108777 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108777_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,4,6,0,3] [9] [] t108777 = true := by
  decide +kernel
def t108776 : CertTree := (.conflictDup 6 8 8 10)
theorem t108776_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,4,8,9,3] [] [] t108776 = true := by
  decide +kernel
def t108775 : CertTree := (.conflictDup 0 3 5 7)
theorem t108775_ok : checkTreeNode 11 72 10 [2,5,6,0,1,9,4,8,0,3] [] [] t108775 = true := by
  decide +kernel
def t108774 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t108774_ok : checkTreeNode 11 72 10 [2,5,6,9,1,0,4,8,0,3] [] [] t108774 = true := by
  decide +kernel
def t108773 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108773_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,4,8,0,3] [9] [] t108773 = true := by
  decide +kernel
def t69296 : CertTree := (.branch false t108808 [(1,t108809),(2,t108810),(5,t108811),(7,t108812)])
theorem t69296_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,4,0,5,3] [] [] t69296 = true := by
  dsimp only [t69296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108808_ok,t108809_ok,t108810_ok,t108811_ok,t108812_ok]
  decide +kernel
def t69295 : CertTree := (.advance 0 2 t108807)
theorem t69295_ok : checkTreeNode 11 72 9 [2,7,6,0,1,0,4,0,5,3] [] [] t69295 = true := by
  dsimp only [t69295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108807_ok]
  decide +kernel
def t69294 : CertTree := (.advance 6 8 t108806)
theorem t69294_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,4,5,8,3] [] [] t69294 = true := by
  dsimp only [t69294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108806_ok]
  decide +kernel
def t69293 : CertTree := (.conflictDup 4 6 6 8)
theorem t69293_ok : checkTreeNode 11 72 9 [2,0,0,6,1,8,4,5,0,3] [] [] t69293 = true := by
  decide +kernel
def t69292 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x29290a1082)] [])
theorem t69292_ok : checkTreeNode 11 72 9 [2,0,8,6,1,0,4,5,0,3] [] [] t69292 = true := by
  decide +kernel
def t69291 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69291_ok : checkTreeNode 11 72 9 [2,8,0,6,1,0,4,5,0,3] [] [] t69291 = true := by
  decide +kernel
def t69290 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t69290_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,4,5,0,3] [8] [] t69290 = true := by
  decide +kernel
def t69289 : CertTree := (.advance 6 8 t108805)
theorem t69289_ok : checkTreeNode 11 72 9 [2,6,0,0,1,0,4,5,7,3] [] [] t69289 = true := by
  dsimp only [t69289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108805_ok]
  decide +kernel
def t69288 : CertTree := (.advance 6 8 t108804)
theorem t69288_ok : checkTreeNode 11 72 9 [2,6,7,0,1,0,4,5,0,3] [] [] t69288 = true := by
  dsimp only [t69288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108804_ok]
  decide +kernel
def t69287 : CertTree := (.branch false t108800 [(1,t108801),(2,t108802),(5,t108803)])
theorem t69287_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,4,8,7,3] [] [] t69287 = true := by
  dsimp only [t69287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108800_ok,t108801_ok,t108802_ok,t108803_ok]
  decide +kernel
def t69286 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t69286_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,4,0,7,3] [] [] t69286 = true := by
  decide +kernel
def t69285 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69285_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,4,0,7,3] [] [] t69285 = true := by
  decide +kernel
def t69284 : CertTree := (.conflictDup 0 2 8 10)
theorem t69284_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,4,0,7,3] [] [] t69284 = true := by
  decide +kernel
def t69283 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t69283_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,4,0,7,3] [8] [] t69283 = true := by
  decide +kernel
def t69282 : CertTree := (.conflictDup 6 8 8 10)
theorem t69282_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,4,7,8,3] [] [] t69282 = true := by
  decide +kernel
def t69281 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t69281_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,4,7,0,3] [] [] t69281 = true := by
  decide +kernel
def t69280 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x29290a1082)] [])
theorem t69280_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,4,7,0,3] [] [] t69280 = true := by
  decide +kernel
def t69279 : CertTree := (.branch false t108796 [(2,t108797),(5,t108798),(8,t108799)])
theorem t69279_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,4,7,0,3] [] [] t69279 = true := by
  dsimp only [t69279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108796_ok,t108797_ok,t108798_ok,t108799_ok]
  decide +kernel
def t69278 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t69278_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,4,7,0,3] [8] [] t69278 = true := by
  decide +kernel
def t69277 : CertTree := (.advance 0 2 t108795)
theorem t69277_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,4,0,8,3] [] [] t69277 = true := by
  dsimp only [t69277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108795_ok]
  decide +kernel
def t69276 : CertTree := (.advance 0 2 t108794)
theorem t69276_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,4,8,0,3] [] [] t69276 = true := by
  dsimp only [t69276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108794_ok]
  decide +kernel
def t69275 : CertTree := (.conflictDup 0 2 4 6)
theorem t69275_ok : checkTreeNode 11 72 9 [2,7,0,5,1,8,4,0,0,3] [] [] t69275 = true := by
  decide +kernel
def t69274 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t69274_ok : checkTreeNode 11 72 9 [2,7,8,5,1,0,4,0,0,3] [] [] t69274 = true := by
  decide +kernel
def t69273 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t69273_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,4,0,0,3] [8] [] t69273 = true := by
  decide +kernel
def t69272 : CertTree := (.advance 8 10 t108793)
theorem t69272_ok : checkTreeNode 11 72 9 [2,0,5,0,1,7,4,0,6,3] [] [] t69272 = true := by
  dsimp only [t69272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108793_ok]
  decide +kernel
def t69271 : CertTree := (.advance 8 10 t108792)
theorem t69271_ok : checkTreeNode 11 72 9 [2,0,5,7,1,0,4,0,6,3] [] [] t69271 = true := by
  dsimp only [t69271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108792_ok]
  decide +kernel
def t69270 : CertTree := (.conflictDup 0 3 7 9)
theorem t69270_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,4,6,8,3] [] [] t69270 = true := by
  decide +kernel
def t69269 : CertTree := (.conflictDup 1 3 5 7)
theorem t69269_ok : checkTreeNode 11 72 9 [2,7,5,0,1,8,4,6,0,3] [] [] t69269 = true := by
  decide +kernel
def t69268 : CertTree := (.conflictDup 0 2 3 5)
theorem t69268_ok : checkTreeNode 11 72 9 [2,7,5,8,1,0,4,6,0,3] [] [] t69268 = true := by
  decide +kernel
def t69267 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t69267_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,4,6,0,3] [8] [] t69267 = true := by
  decide +kernel
def t69266 : CertTree := (.branch false t108788 [(3,t108789),(5,t108790),(7,t108791)])
theorem t69266_ok : checkTreeNode 11 72 9 [2,6,5,0,1,0,4,0,7,3] [] [] t69266 = true := by
  dsimp only [t69266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108788_ok,t108789_ok,t108790_ok,t108791_ok]
  decide +kernel
def t69265 : CertTree := (.advance 8 10 t108787)
theorem t69265_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,4,8,6,3] [] [] t69265 = true := by
  dsimp only [t69265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108787_ok]
  decide +kernel
def t69264 : CertTree := (.conflictDup 4 6 8 10)
theorem t69264_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,4,0,6,3] [] [] t69264 = true := by
  decide +kernel
def t69263 : CertTree := (.conflictDup 3 5 8 10)
theorem t69263_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,4,0,6,3] [] [] t69263 = true := by
  decide +kernel
def t69262 : CertTree := (.advance 8 10 t108786)
theorem t69262_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,4,0,6,3] [] [] t69262 = true := by
  dsimp only [t69262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108786_ok]
  decide +kernel
def t69261 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t69261_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,4,0,6,3] [8] [] t69261 = true := by
  decide +kernel
def t69260 : CertTree := (.branch false t108782 [(2,t108783),(3,t108784),(5,t108785)])
theorem t69260_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,4,6,8,3] [] [] t69260 = true := by
  dsimp only [t69260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108782_ok,t108783_ok,t108784_ok,t108785_ok]
  decide +kernel
def t69259 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614929134518828c2),(715,p 0xa94940b1c318818c2)] [])
theorem t69259_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,4,6,0,3] [] [] t69259 = true := by
  decide +kernel
def t69258 : CertTree := (.advance 3 5 t108781)
theorem t69258_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,4,6,0,3] [] [] t69258 = true := by
  dsimp only [t69258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108781_ok]
  decide +kernel
def t69257 : CertTree := (.branch false t108777 [(3,t108778),(5,t108779),(8,t108780)])
theorem t69257_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,4,6,0,3] [] [] t69257 = true := by
  dsimp only [t69257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108777_ok,t108778_ok,t108779_ok,t108780_ok]
  decide +kernel
def t69256 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69256_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,4,6,0,3] [8] [] t69256 = true := by
  decide +kernel
def t69255 : CertTree := (.conflictDup 1 3 8 10)
theorem t69255_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,4,0,8,3] [] [] t69255 = true := by
  decide +kernel
def t69254 : CertTree := (.branch false t108773 [(3,t108774),(5,t108775),(8,t108776)])
theorem t69254_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,4,8,0,3] [] [] t69254 = true := by
  dsimp only [t69254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108773_ok,t108774_ok,t108775_ok,t108776_ok]
  decide +kernel
def t69253 : CertTree := (.conflictDup 0 3 4 7)
theorem t69253_ok : checkTreeNode 11 72 9 [2,5,6,0,1,8,4,0,0,3] [] [] t69253 = true := by
  decide +kernel
def t69252 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t69252_ok : checkTreeNode 11 72 9 [2,5,6,8,1,0,4,0,0,3] [] [] t69252 = true := by
  decide +kernel
def t69251 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t69251_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,4,0,0,3] [8] [] t69251 = true := by
  decide +kernel
def t37539 : CertTree := (.advance 8 10 t69296)
theorem t37539_ok : checkTreeNode 11 72 8 [2,0,0,6,1,0,4,0,5,3] [] [] t37539 = true := by
  dsimp only [t37539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69296_ok]
  decide +kernel
def t37538 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37538_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,4,7,5,3] [] [] t37538 = true := by
  decide +kernel
def t37537 : CertTree := (.conflictDup 4 6 8 10)
theorem t37537_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,4,0,5,3] [] [] t37537 = true := by
  decide +kernel
def t37536 : CertTree := (.conflictDup 3 5 8 10)
theorem t37536_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,4,0,5,3] [] [] t37536 = true := by
  decide +kernel
def t37535 : CertTree := (.advance 8 10 t69295)
theorem t37535_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,4,0,5,3] [] [] t37535 = true := by
  dsimp only [t37535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69295_ok]
  decide +kernel
def t37534 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f1883162882),(1,p 0x54a41c88e628d1483122082),(1,p 0x29081e318a14840e1882)] [])
theorem t37534_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,4,0,5,3] [7] [] t37534 = true := by
  decide +kernel
def t37533 : CertTree := (.branch false t69290 [(1,t69291),(2,t69292),(5,t69293),(8,t69294)])
theorem t37533_ok : checkTreeNode 11 72 8 [2,0,0,6,1,0,4,5,0,3] [] [] t37533 = true := by
  dsimp only [t37533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69290_ok,t69291_ok,t69292_ok,t69293_ok,t69294_ok]
  decide +kernel
def t37532 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37532_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,4,5,7,3] [] [] t37532 = true := by
  decide +kernel
def t37531 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t37531_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,4,5,0,3] [] [] t37531 = true := by
  decide +kernel
def t37530 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t37530_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,4,5,0,3] [] [] t37530 = true := by
  decide +kernel
def t37529 : CertTree := (.conflictDup 0 2 6 8)
theorem t37529_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,4,5,0,3] [] [] t37529 = true := by
  decide +kernel
def t37528 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37528_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,4,5,0,3] [7] [] t37528 = true := by
  decide +kernel
def t37527 : CertTree := (.advance 0 2 t69289)
theorem t37527_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,4,5,7,3] [] [] t37527 = true := by
  dsimp only [t37527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69289_ok]
  decide +kernel
def t37526 : CertTree := (.conflictDup 0 2 4 6)
theorem t37526_ok : checkTreeNode 11 72 8 [2,6,0,0,1,7,4,5,0,3] [] [] t37526 = true := by
  decide +kernel
def t37525 : CertTree := (.conflictDup 0 2 3 5)
theorem t37525_ok : checkTreeNode 11 72 8 [2,6,0,7,1,0,4,5,0,3] [] [] t37525 = true := by
  decide +kernel
def t37524 : CertTree := (.advance 0 2 t69288)
theorem t37524_ok : checkTreeNode 11 72 8 [2,6,7,0,1,0,4,5,0,3] [] [] t37524 = true := by
  dsimp only [t37524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69288_ok]
  decide +kernel
def t37523 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t37523_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,4,5,0,3] [7] [] t37523 = true := by
  decide +kernel
def t37522 : CertTree := (.branch false t69283 [(1,t69284),(2,t69285),(5,t69286),(7,t69287)])
theorem t37522_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,4,0,7,3] [] [] t37522 = true := by
  dsimp only [t37522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69283_ok,t69284_ok,t69285_ok,t69286_ok,t69287_ok]
  decide +kernel
def t37521 : CertTree := (.branch false t69278 [(1,t69279),(2,t69280),(5,t69281),(8,t69282)])
theorem t37521_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,4,7,0,3] [] [] t37521 = true := by
  dsimp only [t37521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69278_ok,t69279_ok,t69280_ok,t69281_ok,t69282_ok]
  decide +kernel
def t37520 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t37520_ok : checkTreeNode 11 72 8 [2,0,0,5,1,7,4,0,0,3] [] [] t37520 = true := by
  decide +kernel
def t37519 : CertTree := (.dual 5000 [(156,p 0xaaa520e548314398818c3162882),(469,p 0xaaa520e3c7314398818c3162882)] [])
theorem t37519_ok : checkTreeNode 11 72 8 [2,0,7,5,1,0,4,0,0,3] [] [] t37519 = true := by
  decide +kernel
def t37518 : CertTree := (.branch false t69273 [(2,t69274),(5,t69275),(7,t69276),(8,t69277)])
theorem t37518_ok : checkTreeNode 11 72 8 [2,7,0,5,1,0,4,0,0,3] [] [] t37518 = true := by
  dsimp only [t37518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69273_ok,t69274_ok,t69275_ok,t69276_ok,t69277_ok]
  decide +kernel
def t37517 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t37517_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,4,0,0,3] [7] [] t37517 = true := by
  decide +kernel
def t37516 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37516_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,4,7,6,3] [] [] t37516 = true := by
  decide +kernel
def t37515 : CertTree := (.advance 4 6 t69272)
theorem t37515_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,4,0,6,3] [] [] t37515 = true := by
  dsimp only [t37515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69272_ok]
  decide +kernel
def t37514 : CertTree := (.advance 3 5 t69271)
theorem t37514_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,4,0,6,3] [] [] t37514 = true := by
  dsimp only [t37514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69271_ok]
  decide +kernel
def t37513 : CertTree := (.conflictDup 0 2 8 10)
theorem t37513_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,4,0,6,3] [] [] t37513 = true := by
  decide +kernel
def t37512 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f1883162882),(1,p 0x54a41c88e628d1483122082),(1,p 0x29081e318a14840e1882)] [])
theorem t37512_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,4,0,6,3] [7] [] t37512 = true := by
  decide +kernel
def t37511 : CertTree := (.conflictDup 6 8 8 10)
theorem t37511_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,4,6,7,3] [] [] t37511 = true := by
  decide +kernel
def t37510 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t37510_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,4,6,0,3] [] [] t37510 = true := by
  decide +kernel
def t37509 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t37509_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,4,6,0,3] [] [] t37509 = true := by
  decide +kernel
def t37508 : CertTree := (.branch false t69267 [(3,t69268),(5,t69269),(8,t69270)])
theorem t37508_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,4,6,0,3] [] [] t37508 = true := by
  dsimp only [t37508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69267_ok,t69268_ok,t69269_ok,t69270_ok]
  decide +kernel
def t37507 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37507_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,4,6,0,3] [7] [] t37507 = true := by
  decide +kernel
def t37506 : CertTree := (.advance 0 2 t69266)
theorem t37506_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,4,0,7,3] [] [] t37506 = true := by
  dsimp only [t37506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69266_ok]
  decide +kernel
def t37505 : CertTree := (.conflictDup 1 3 6 8)
theorem t37505_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,4,7,0,3] [] [] t37505 = true := by
  decide +kernel
def t37504 : CertTree := (.conflictDup 1 3 5 7)
theorem t37504_ok : checkTreeNode 11 72 8 [2,6,5,0,1,7,4,0,0,3] [] [] t37504 = true := by
  decide +kernel
def t37503 : CertTree := (.conflictDup 0 2 3 5)
theorem t37503_ok : checkTreeNode 11 72 8 [2,6,5,7,1,0,4,0,0,3] [] [] t37503 = true := by
  decide +kernel
def t37502 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37502_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,4,0,0,3] [7] [] t37502 = true := by
  decide +kernel
def t37501 : CertTree := (.branch false t69261 [(2,t69262),(3,t69263),(5,t69264),(7,t69265)])
theorem t37501_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,4,0,6,3] [] [] t37501 = true := by
  dsimp only [t37501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69261_ok,t69262_ok,t69263_ok,t69264_ok,t69265_ok]
  decide +kernel
def t37500 : CertTree := (.branch false t69256 [(2,t69257),(3,t69258),(5,t69259),(8,t69260)])
theorem t37500_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,4,6,0,3] [] [] t37500 = true := by
  dsimp only [t37500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69256_ok,t69257_ok,t69258_ok,t69259_ok,t69260_ok]
  decide +kernel
def t37499 : CertTree := (.branch false t69251 [(3,t69252),(5,t69253),(7,t69254),(8,t69255)])
theorem t37499_ok : checkTreeNode 11 72 8 [2,5,6,0,1,0,4,0,0,3] [] [] t37499 = true := by
  dsimp only [t37499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69251_ok,t69252_ok,t69253_ok,t69254_ok,t69255_ok]
  decide +kernel
def t17594 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t17594_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,6,5,3] [] [] t17594 = true := by
  decide +kernel
def t17593 : CertTree := (.dual 9999 [(650,p 0x54a41c520c29052279a2882),(31,p 0x54a41c520c29051e68e1882),(341,p 0x21081638a1082),(836,p 0x842038a1082),(835,p 0x38a1082)] [])
theorem t17593_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,4,0,5,3] [] [] t17593 = true := by
  decide +kernel
def t17592 : CertTree := (.advance 3 5 t37539)
theorem t17592_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,4,0,5,3] [] [] t17592 = true := by
  dsimp only [t17592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37539_ok]
  decide +kernel
def t17591 : CertTree := (.branch false t37534 [(1,t37535),(3,t37536),(5,t37537),(7,t37538)])
theorem t17591_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,4,0,5,3] [] [] t17591 = true := by
  dsimp only [t17591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37534_ok,t37535_ok,t37536_ok,t37537_ok,t37538_ok]
  decide +kernel
def t17590 : CertTree := (.conflictDup 0 2 8 10)
theorem t17590_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,4,0,5,3] [] [] t17590 = true := by
  decide +kernel
def t17589 : CertTree := (.dual 20 [(1,p 0xa94839520c51e6962882),(1,p 0xa9483911cc51a5922082),(1,p 0x14840f18c51638e1882)] [])
theorem t17589_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,0,5,3] [6] [] t17589 = true := by
  decide +kernel
def t17588 : CertTree := (.conflictDup 6 8 8 10)
theorem t17588_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,5,6,3] [] [] t17588 = true := by
  decide +kernel
def t17587 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t17587_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,4,5,0,3] [] [] t17587 = true := by
  decide +kernel
def t17586 : CertTree := (.advance 3 5 t37533)
theorem t17586_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,4,5,0,3] [] [] t17586 = true := by
  dsimp only [t17586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37533_ok]
  decide +kernel
def t17585 : CertTree := (.branch false t37528 [(1,t37529),(3,t37530),(5,t37531),(8,t37532)])
theorem t17585_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,4,5,0,3] [] [] t17585 = true := by
  dsimp only [t17585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37528_ok,t37529_ok,t37530_ok,t37531_ok,t37532_ok]
  decide +kernel
def t17584 : CertTree := (.branch false t37523 [(2,t37524),(3,t37525),(5,t37526),(8,t37527)])
theorem t17584_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,4,5,0,3] [] [] t17584 = true := by
  dsimp only [t17584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37523_ok,t37524_ok,t37525_ok,t37526_ok,t37527_ok]
  decide +kernel
def t17583 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17583_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,5,0,3] [6] [] t17583 = true := by
  decide +kernel
def t17582 : CertTree := (.branch false t37517 [(1,t37518),(2,t37519),(5,t37520),(7,t37521),(8,t37522)])
theorem t17582_ok : checkTreeNode 11 72 7 [2,0,0,5,1,0,4,0,0,3] [] [] t17582 = true := by
  dsimp only [t17582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37517_ok,t37518_ok,t37519_ok,t37520_ok,t37521_ok,t37522_ok]
  decide +kernel
def t17581 : CertTree := (.branch false t37512 [(1,t37513),(3,t37514),(5,t37515),(7,t37516)])
theorem t17581_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,4,0,6,3] [] [] t17581 = true := by
  dsimp only [t17581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37512_ok,t37513_ok,t37514_ok,t37515_ok,t37516_ok]
  decide +kernel
def t17580 : CertTree := (.branch false t37507 [(1,t37508),(3,t37509),(5,t37510),(8,t37511)])
theorem t17580_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,4,6,0,3] [] [] t17580 = true := by
  dsimp only [t17580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37507_ok,t37508_ok,t37509_ok,t37510_ok,t37511_ok]
  decide +kernel
def t17579 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t17579_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,4,0,0,3] [] [] t17579 = true := by
  decide +kernel
def t17578 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t17578_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,4,0,0,3] [] [] t17578 = true := by
  decide +kernel
def t17577 : CertTree := (.branch false t37502 [(3,t37503),(5,t37504),(7,t37505),(8,t37506)])
theorem t17577_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,4,0,0,3] [] [] t17577 = true := by
  dsimp only [t17577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37502_ok,t37503_ok,t37504_ok,t37505_ok,t37506_ok]
  decide +kernel
def t17576 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17576_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,4,0,0,3] [6] [] t17576 = true := by
  decide +kernel
def t17575 : CertTree := (.advance 0 2 t37501)
theorem t17575_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,4,0,6,3] [] [] t17575 = true := by
  dsimp only [t17575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37501_ok]
  decide +kernel
def t17574 : CertTree := (.advance 0 2 t37500)
theorem t17574_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,4,6,0,3] [] [] t17574 = true := by
  dsimp only [t17574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37500_ok]
  decide +kernel
def t17573 : CertTree := (.conflictDup 0 2 4 6)
theorem t17573_ok : checkTreeNode 11 72 7 [2,5,0,0,1,6,4,0,0,3] [] [] t17573 = true := by
  decide +kernel
def t17572 : CertTree := (.conflictDup 0 2 3 5)
theorem t17572_ok : checkTreeNode 11 72 7 [2,5,0,6,1,0,4,0,0,3] [] [] t17572 = true := by
  decide +kernel
def t17571 : CertTree := (.advance 0 2 t37499)
theorem t17571_ok : checkTreeNode 11 72 7 [2,5,6,0,1,0,4,0,0,3] [] [] t17571 = true := by
  dsimp only [t17571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37499_ok]
  decide +kernel
def t17570 : CertTree := (.dual 20 [(1,p 0x1554a41ca90628f34518828c2),(1,p 0x1554a41c88e628d2c418820c2),(1,p 0x54a42078c628b1c318818c2)] [])
theorem t17570_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,4,0,0,3] [6] [] t17570 = true := by
  decide +kernel
def t6239 : CertTree := (.branch false t17589 [(1,t17590),(2,t17591),(3,t17592),(5,t17593),(7,t17594)])
theorem t6239_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,0,5,3] [] [] t6239 = true := by
  dsimp only [t6239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17589_ok,t17590_ok,t17591_ok,t17592_ok,t17593_ok,t17594_ok]
  decide +kernel
def t6238 : CertTree := (.branch false t17583 [(1,t17584),(2,t17585),(3,t17586),(5,t17587),(8,t17588)])
theorem t6238_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,5,0,3] [] [] t6238 = true := by
  dsimp only [t6238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17583_ok,t17584_ok,t17585_ok,t17586_ok,t17587_ok,t17588_ok]
  decide +kernel
def t6237 : CertTree := (.dual 10004 [(702,p 0x1554a41c520c29052279a2882),(44,p 0x1554a41c520c29051e38e1882),(87,p 0x551210710830841438e1882),(1185,p 0xa4a438a1082)] [])
theorem t6237_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,4,0,0,3] [] [] t6237 = true := by
  decide +kernel
def t6236 : CertTree := (.advance 3 5 t17582)
theorem t6236_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,4,0,0,3] [] [] t6236 = true := by
  dsimp only [t6236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17582_ok]
  decide +kernel
def t6235 : CertTree := (.branch false t17576 [(1,t17577),(3,t17578),(5,t17579),(7,t17580),(8,t17581)])
theorem t6235_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,4,0,0,3] [] [] t6235 = true := by
  dsimp only [t6235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17576_ok,t17577_ok,t17578_ok,t17579_ok,t17580_ok,t17581_ok]
  decide +kernel
def t6234 : CertTree := (.branch false t17570 [(2,t17571),(3,t17572),(5,t17573),(7,t17574),(8,t17575)])
theorem t6234_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,4,0,0,3] [] [] t6234 = true := by
  dsimp only [t6234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17570_ok,t17571_ok,t17572_ok,t17573_ok,t17574_ok,t17575_ok]
  decide +kernel
def t6233 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t6233_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,0,0,3] [5] [] t6233 = true := by
  decide +kernel
def t1736 : CertTree := (.conflictDup 0 2 4 6)
theorem t1736_ok : checkTreeNode 11 72 5 [3,2,0,0,1,4,0,0,0,0] [] [] t1736 = true := by
  decide +kernel
def t1735 : CertTree := (.conflictDup 0 2 3 5)
theorem t1735_ok : checkTreeNode 11 72 5 [3,2,0,4,1,0,0,0,0,0] [] [] t1735 = true := by
  decide +kernel
def t1734 : CertTree := (.dual 8 [(1,p 0x5555513c731458a41852082902),(2,p 0x2a9a279a318a),(2,p 0x2a9a239ce)] [])
theorem t1734_ok : checkTreeNode 11 72 5 [3,2,4,0,1,0,0,0,0,0] [] [] t1734 = true := by
  decide +kernel
def t1733 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f34518828c2),(2,p 0xaaaaaa88e628d2c418820c2),(2,p 0xaaaa9e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t1733_ok : checkTreeNode 11 72 5 [3,2,0,0,1,0,0,0,0,0] [4] [] t1733 = true := by
  decide +kernel
def t1730 : CertTree := (.branch false t6233 [(1,t6234),(2,t6235),(3,t6236),(5,t6237),(7,t6238),(8,t6239)])
theorem t1730_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,4,0,0,3] [] [] t1730 = true := by
  dsimp only [t1730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6233_ok,t6234_ok,t6235_ok,t6236_ok,t6237_ok,t6238_ok,t6239_ok]
  decide +kernel
end Pure11L72
