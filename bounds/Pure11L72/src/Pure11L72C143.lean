import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228844 : CertTree := (.conflictDup 2 4 6 9)
theorem t228844_ok : checkTreeNode 11 72 17 [1,6,16,5,3,14,10,2,9,4] [] [] t228844 = true := by
  decide +kernel
def t228843 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228843_ok : checkTreeNode 11 72 17 [1,6,0,5,3,14,10,2,9,4] [16] [] t228843 = true := by
  decide +kernel
def t226441 : CertTree := (.branch false t228843 [(2,t228844)])
theorem t226441_ok : checkTreeNode 11 72 16 [1,6,0,5,3,14,10,2,9,4] [] [] t226441 = true := by
  dsimp only [t226441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228843_ok,t228844_ok]
  decide +kernel
def t221654 : CertTree := (.advance 7 10 t226441)
theorem t221654_ok : checkTreeNode 11 72 15 [1,6,0,5,3,14,10,2,9,4] [] [] t221654 = true := by
  dsimp only [t221654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226441_ok]
  decide +kernel
def t221653 : CertTree := (.conflictDup 1 4 6 10)
theorem t221653_ok : checkTreeNode 11 72 15 [1,6,14,5,3,0,10,2,9,4] [] [] t221653 = true := by
  decide +kernel
def t221652 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t221652_ok : checkTreeNode 11 72 15 [1,6,0,5,3,0,10,2,9,4] [14] [] t221652 = true := by
  decide +kernel
def t210626 : CertTree := (.branch false t221652 [(2,t221653),(5,t221654)])
theorem t210626_ok : checkTreeNode 11 72 14 [1,6,0,5,3,0,10,2,9,4] [] [] t210626 = true := by
  dsimp only [t210626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221652_ok,t221653_ok,t221654_ok]
  decide +kernel
def t210625 : CertTree := (.conflictDup 4 6 7 10)
theorem t210625_ok : checkTreeNode 11 72 14 [1,6,0,5,3,13,9,2,10,4] [] [] t210625 = true := by
  decide +kernel
def t210624 : CertTree := (.conflictDup 0 4 6 10)
theorem t210624_ok : checkTreeNode 11 72 14 [1,6,13,5,3,0,9,2,10,4] [] [] t210624 = true := by
  decide +kernel
def t210623 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t210623_ok : checkTreeNode 11 72 14 [1,6,0,5,3,0,9,2,10,4] [13] [] t210623 = true := by
  decide +kernel
def t210622 : CertTree := (.conflictDup 4 6 7 10)
theorem t210622_ok : checkTreeNode 11 72 14 [1,5,0,8,3,13,7,2,10,4] [] [] t210622 = true := by
  decide +kernel
def t210621 : CertTree := (.conflictDup 0 3 6 9)
theorem t210621_ok : checkTreeNode 11 72 14 [1,5,13,8,3,0,7,2,10,4] [] [] t210621 = true := by
  decide +kernel
def t210620 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210620_ok : checkTreeNode 11 72 14 [1,5,0,8,3,0,7,2,10,4] [13] [] t210620 = true := by
  decide +kernel
def t189240 : CertTree := (.conflictDup 0 3 5 7)
theorem t189240_ok : checkTreeNode 11 72 13 [1,6,10,0,3,5,12,2,9,4] [] [] t189240 = true := by
  decide +kernel
def t189239 : CertTree := (.conflictDup 3 5 7 10)
theorem t189239_ok : checkTreeNode 11 72 13 [1,6,10,12,3,5,0,2,9,4] [] [] t189239 = true := by
  decide +kernel
def t189238 : CertTree := (.dual 10005 [(556,p 0xa94730a39478c41862083102),(555,p 0x78e73073943108),(556,p 0x3c73982908)] [])
theorem t189238_ok : checkTreeNode 11 72 13 [1,6,10,0,3,5,0,2,9,4] [12] [] t189238 = true := by
  decide +kernel
def t189237 : CertTree := (.advance 8 10 t210626)
theorem t189237_ok : checkTreeNode 11 72 13 [1,6,0,5,3,0,10,2,9,4] [] [] t189237 = true := by
  dsimp only [t189237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210626_ok]
  decide +kernel
def t189236 : CertTree := (.branch false t210623 [(2,t210624),(5,t210625)])
theorem t189236_ok : checkTreeNode 11 72 13 [1,6,0,5,3,0,9,2,10,4] [] [] t189236 = true := by
  dsimp only [t189236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210623_ok,t210624_ok,t210625_ok]
  decide +kernel
def t189235 : CertTree := (.conflictDup 3 6 7 10)
theorem t189235_ok : checkTreeNode 11 72 13 [1,6,0,5,3,10,9,2,12,4] [] [] t189235 = true := by
  decide +kernel
def t189234 : CertTree := (.conflictDup 0 3 5 7)
theorem t189234_ok : checkTreeNode 11 72 13 [1,6,12,5,3,10,9,2,0,4] [] [] t189234 = true := by
  decide +kernel
def t189233 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189233_ok : checkTreeNode 11 72 13 [1,6,0,5,3,10,9,2,0,4] [12] [] t189233 = true := by
  decide +kernel
def t189232 : CertTree := (.branch false t210620 [(2,t210621),(5,t210622)])
theorem t189232_ok : checkTreeNode 11 72 13 [1,5,0,8,3,0,7,2,10,4] [] [] t189232 = true := by
  dsimp only [t189232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210620_ok,t210621_ok,t210622_ok]
  decide +kernel
def t189231 : CertTree := (.conflictDup 3 6 6 9)
theorem t189231_ok : checkTreeNode 11 72 13 [1,5,0,8,3,10,7,2,12,4] [] [] t189231 = true := by
  decide +kernel
def t189230 : CertTree := (.conflictDup 1 3 5 7)
theorem t189230_ok : checkTreeNode 11 72 13 [1,5,12,8,3,10,7,2,0,4] [] [] t189230 = true := by
  decide +kernel
def t189229 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189229_ok : checkTreeNode 11 72 13 [1,5,0,8,3,10,7,2,0,4] [12] [] t189229 = true := by
  decide +kernel
def t189228 : CertTree := (.conflictDup 5 7 8 10)
theorem t189228_ok : checkTreeNode 11 72 13 [1,5,8,0,3,7,9,2,12,4] [] [] t189228 = true := by
  decide +kernel
def t189227 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t189227_ok : checkTreeNode 11 72 13 [1,5,8,12,3,7,9,2,0,4] [] [] t189227 = true := by
  decide +kernel
def t189226 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t189226_ok : checkTreeNode 11 72 13 [1,5,8,0,3,7,9,2,0,4] [12] [] t189226 = true := by
  decide +kernel
def t159035 : CertTree := (.branch false t189238 [(3,t189239),(6,t189240)])
theorem t159035_ok : checkTreeNode 11 72 12 [1,6,10,0,3,5,0,2,9,4] [] [] t159035 = true := by
  dsimp only [t159035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189238_ok,t189239_ok,t189240_ok]
  decide +kernel
def t159034 : CertTree := (.conflictDup 1 3 8 10)
theorem t159034_ok : checkTreeNode 11 72 12 [1,6,9,10,3,5,0,2,11,4] [] [] t159034 = true := by
  decide +kernel
def t159033 : CertTree := (.conflictDup 3 5 6 8)
theorem t159033_ok : checkTreeNode 11 72 12 [1,6,9,10,3,5,11,2,0,4] [] [] t159033 = true := by
  decide +kernel
def t159032 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t159032_ok : checkTreeNode 11 72 12 [1,6,9,10,3,5,0,2,0,4] [11] [] t159032 = true := by
  decide +kernel
def t159031 : CertTree := (.advance 6 8 t189237)
theorem t159031_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,10,2,9,4] [] [] t159031 = true := by
  dsimp only [t159031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189237_ok]
  decide +kernel
def t159030 : CertTree := (.advance 7 9 t189236)
theorem t159030_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,9,2,10,4] [] [] t159030 = true := by
  dsimp only [t159030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189236_ok]
  decide +kernel
def t159029 : CertTree := (.branch false t189233 [(2,t189234),(8,t189235)])
theorem t159029_ok : checkTreeNode 11 72 12 [1,6,0,5,3,10,9,2,0,4] [] [] t159029 = true := by
  dsimp only [t159029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189233_ok,t189234_ok,t189235_ok]
  decide +kernel
def t159028 : CertTree := (.conflictDup 4 6 7 10)
theorem t159028_ok : checkTreeNode 11 72 12 [1,5,0,0,3,11,7,2,8,4] [] [] t159028 = true := by
  decide +kernel
def t159027 : CertTree := (.conflictDup 3 5 7 10)
theorem t159027_ok : checkTreeNode 11 72 12 [1,5,0,11,3,0,7,2,8,4] [] [] t159027 = true := by
  decide +kernel
def t159026 : CertTree := (.conflictDup 0 3 6 9)
theorem t159026_ok : checkTreeNode 11 72 12 [1,5,11,0,3,0,7,2,8,4] [] [] t159026 = true := by
  decide +kernel
def t159025 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t159025_ok : checkTreeNode 11 72 12 [1,5,0,0,3,0,7,2,8,4] [11] [] t159025 = true := by
  decide +kernel
def t159024 : CertTree := (.advance 7 9 t189232)
theorem t159024_ok : checkTreeNode 11 72 12 [1,5,0,8,3,0,7,2,10,4] [] [] t159024 = true := by
  dsimp only [t159024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189232_ok]
  decide +kernel
def t159023 : CertTree := (.branch false t189229 [(2,t189230),(8,t189231)])
theorem t159023_ok : checkTreeNode 11 72 12 [1,5,0,8,3,10,7,2,0,4] [] [] t159023 = true := by
  dsimp only [t159023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189229_ok,t189230_ok,t189231_ok]
  decide +kernel
def t159022 : CertTree := (.branch false t189226 [(3,t189227),(8,t189228)])
theorem t159022_ok : checkTreeNode 11 72 12 [1,5,8,0,3,7,9,2,0,4] [] [] t159022 = true := by
  dsimp only [t159022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189226_ok,t189227_ok,t189228_ok]
  decide +kernel
def t122432 : CertTree := (.conflictDup 1 3 8 10)
theorem t122432_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,5,2,10,4] [] [] t122432 = true := by
  decide +kernel
def t122431 : CertTree := (.conflictDup 0 3 5 7)
theorem t122431_ok : checkTreeNode 11 72 11 [1,8,6,0,3,10,5,2,0,4] [] [] t122431 = true := by
  decide +kernel
def t122430 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122430_ok : checkTreeNode 11 72 11 [1,8,6,10,3,0,5,2,0,4] [] [] t122430 = true := by
  decide +kernel
def t122429 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122429_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,5,2,0,4] [10] [] t122429 = true := by
  decide +kernel
def t122428 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t122428_ok : checkTreeNode 11 72 11 [1,0,6,0,3,5,10,2,7,4] [] [] t122428 = true := by
  decide +kernel
def t122427 : CertTree := (.conflictDup 3 5 7 10)
theorem t122427_ok : checkTreeNode 11 72 11 [1,0,6,10,3,5,0,2,7,4] [] [] t122427 = true := by
  decide +kernel
def t122426 : CertTree := (.conflictDup 0 2 8 10)
theorem t122426_ok : checkTreeNode 11 72 11 [1,10,6,0,3,5,0,2,7,4] [] [] t122426 = true := by
  decide +kernel
def t122425 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122425_ok : checkTreeNode 11 72 11 [1,0,6,0,3,5,0,2,7,4] [10] [] t122425 = true := by
  decide +kernel
def t122424 : CertTree := (.conflictDup 5 7 7 10)
theorem t122424_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,10,2,9,4] [] [] t122424 = true := by
  decide +kernel
def t122423 : CertTree := (.conflictDup 3 5 8 10)
theorem t122423_ok : checkTreeNode 11 72 11 [1,6,0,10,3,5,0,2,9,4] [] [] t122423 = true := by
  decide +kernel
def t122422 : CertTree := (.advance 7 9 t159035)
theorem t122422_ok : checkTreeNode 11 72 11 [1,6,10,0,3,5,0,2,9,4] [] [] t122422 = true := by
  dsimp only [t122422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159035_ok]
  decide +kernel
def t122421 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t122421_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,0,2,9,4] [10] [] t122421 = true := by
  decide +kernel
def t122420 : CertTree := (.conflictDup 3 5 7 9)
theorem t122420_ok : checkTreeNode 11 72 11 [1,6,0,9,3,5,0,2,10,4] [] [] t122420 = true := by
  decide +kernel
def t122419 : CertTree := (.conflictDup 3 5 6 8)
theorem t122419_ok : checkTreeNode 11 72 11 [1,6,0,9,3,5,10,2,0,4] [] [] t122419 = true := by
  decide +kernel
def t122418 : CertTree := (.conflictDup 0 3 3 6)
theorem t122418_ok : checkTreeNode 11 72 11 [1,6,10,9,3,5,0,2,0,4] [] [] t122418 = true := by
  decide +kernel
def t122417 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t122417_ok : checkTreeNode 11 72 11 [1,6,0,9,3,5,0,2,0,4] [10] [] t122417 = true := by
  decide +kernel
def t122416 : CertTree := (.conflictDup 0 3 7 10)
theorem t122416_ok : checkTreeNode 11 72 11 [1,6,9,0,3,5,0,2,10,4] [] [] t122416 = true := by
  decide +kernel
def t122415 : CertTree := (.conflictDup 1 3 5 7)
theorem t122415_ok : checkTreeNode 11 72 11 [1,6,9,0,3,5,10,2,0,4] [] [] t122415 = true := by
  decide +kernel
def t122414 : CertTree := (.branch false t159032 [(6,t159033),(8,t159034)])
theorem t122414_ok : checkTreeNode 11 72 11 [1,6,9,10,3,5,0,2,0,4] [] [] t122414 = true := by
  dsimp only [t122414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159032_ok,t159033_ok,t159034_ok]
  decide +kernel
def t122413 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t122413_ok : checkTreeNode 11 72 11 [1,6,9,0,3,5,0,2,0,4] [10] [] t122413 = true := by
  decide +kernel
def t122412 : CertTree := (.advance 7 9 t159031)
theorem t122412_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,10,2,9,4] [] [] t122412 = true := by
  dsimp only [t122412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159031_ok]
  decide +kernel
def t122411 : CertTree := (.conflictDup 4 6 8 10)
theorem t122411_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,0,2,9,4] [] [] t122411 = true := by
  decide +kernel
def t122410 : CertTree := (.conflictDup 2 4 7 10)
theorem t122410_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,0,2,9,4] [] [] t122410 = true := by
  decide +kernel
def t122409 : CertTree := (.dual 4 [(1,p 0x1134631420c6),(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t122409_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,0,2,9,4] [10] [] t122409 = true := by
  decide +kernel
def t122408 : CertTree := (.advance 6 8 t159030)
theorem t122408_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,9,2,10,4] [] [] t122408 = true := by
  dsimp only [t122408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159030_ok]
  decide +kernel
def t122407 : CertTree := (.advance 6 8 t159029)
theorem t122407_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,9,2,0,4] [] [] t122407 = true := by
  dsimp only [t122407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159029_ok]
  decide +kernel
def t122406 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122406_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,9,2,0,4] [] [] t122406 = true := by
  decide +kernel
def t122405 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122405_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,9,2,0,4] [10] [] t122405 = true := by
  decide +kernel
def t122404 : CertTree := (.conflictDup 4 6 7 9)
theorem t122404_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,0,2,10,4] [] [] t122404 = true := by
  decide +kernel
def t122403 : CertTree := (.conflictDup 4 6 6 8)
theorem t122403_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,10,2,0,4] [] [] t122403 = true := by
  decide +kernel
def t122402 : CertTree := (.conflictDup 0 3 3 6)
theorem t122402_ok : checkTreeNode 11 72 11 [1,6,10,5,3,9,0,2,0,4] [] [] t122402 = true := by
  decide +kernel
def t122401 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t122401_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,0,2,0,4] [10] [] t122401 = true := by
  decide +kernel
def t122400 : CertTree := (.conflictDup 1 3 7 9)
theorem t122400_ok : checkTreeNode 11 72 11 [1,7,5,0,3,6,0,2,10,4] [] [] t122400 = true := by
  decide +kernel
def t122399 : CertTree := (.conflictDup 1 3 6 8)
theorem t122399_ok : checkTreeNode 11 72 11 [1,7,5,0,3,6,10,2,0,4] [] [] t122399 = true := by
  decide +kernel
def t122398 : CertTree := (.conflictDup 0 3 3 5)
theorem t122398_ok : checkTreeNode 11 72 11 [1,7,5,10,3,6,0,2,0,4] [] [] t122398 = true := by
  decide +kernel
def t122397 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122397_ok : checkTreeNode 11 72 11 [1,7,5,0,3,6,0,2,0,4] [10] [] t122397 = true := by
  decide +kernel
def t122396 : CertTree := (.branch false t159025 [(2,t159026),(3,t159027),(5,t159028)])
theorem t122396_ok : checkTreeNode 11 72 11 [1,5,0,0,3,0,7,2,8,4] [] [] t122396 = true := by
  dsimp only [t122396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159025_ok,t159026_ok,t159027_ok,t159028_ok]
  decide +kernel
def t122395 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t122395_ok : checkTreeNode 11 72 11 [1,5,0,0,3,8,7,2,10,4] [] [] t122395 = true := by
  decide +kernel
def t122394 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t122394_ok : checkTreeNode 11 72 11 [1,5,0,10,3,8,7,2,0,4] [] [] t122394 = true := by
  decide +kernel
def t122393 : CertTree := (.conflictDup 1 3 5 7)
theorem t122393_ok : checkTreeNode 11 72 11 [1,5,10,0,3,8,7,2,0,4] [] [] t122393 = true := by
  decide +kernel
def t122392 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122392_ok : checkTreeNode 11 72 11 [1,5,0,0,3,8,7,2,0,4] [10] [] t122392 = true := by
  decide +kernel
def t122391 : CertTree := (.advance 3 5 t159024)
theorem t122391_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,7,2,10,4] [] [] t122391 = true := by
  dsimp only [t122391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159024_ok]
  decide +kernel
def t122390 : CertTree := (.advance 3 5 t159023)
theorem t122390_ok : checkTreeNode 11 72 11 [1,5,0,8,3,10,7,2,0,4] [] [] t122390 = true := by
  dsimp only [t122390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159023_ok]
  decide +kernel
def t122389 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t122389_ok : checkTreeNode 11 72 11 [1,5,10,8,3,0,7,2,0,4] [] [] t122389 = true := by
  decide +kernel
def t122388 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122388_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,7,2,0,4] [10] [] t122388 = true := by
  decide +kernel
def t122387 : CertTree := (.conflictDup 0 3 8 10)
theorem t122387_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,7,2,10,4] [] [] t122387 = true := by
  decide +kernel
def t122386 : CertTree := (.conflictDup 1 3 4 6)
theorem t122386_ok : checkTreeNode 11 72 11 [1,5,8,0,3,10,7,2,0,4] [] [] t122386 = true := by
  decide +kernel
def t122385 : CertTree := (.conflictDup 1 3 3 5)
theorem t122385_ok : checkTreeNode 11 72 11 [1,5,8,10,3,0,7,2,0,4] [] [] t122385 = true := by
  decide +kernel
def t122384 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122384_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,7,2,0,4] [10] [] t122384 = true := by
  decide +kernel
def t122383 : CertTree := (.advance 6 8 t159022)
theorem t122383_ok : checkTreeNode 11 72 11 [1,5,8,0,3,7,9,2,0,4] [] [] t122383 = true := by
  dsimp only [t122383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159022_ok]
  decide +kernel
def t83750 : CertTree := (.conflictDup 3 5 7 9)
theorem t83750_ok : checkTreeNode 11 72 10 [1,0,6,8,3,0,5,2,9,4] [] [] t83750 = true := by
  decide +kernel
def t83749 : CertTree := (.conflictDup 2 4 5 7)
theorem t83749_ok : checkTreeNode 11 72 10 [1,0,6,8,3,9,5,2,0,4] [] [] t83749 = true := by
  decide +kernel
def t83748 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4c83143988),(833,p 0x2a5250292722398a),(417,p 0x2a5250252722398a)] [])
theorem t83748_ok : checkTreeNode 11 72 10 [1,9,6,8,3,0,5,2,0,4] [] [] t83748 = true := by
  decide +kernel
def t83747 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t83747_ok : checkTreeNode 11 72 10 [1,0,6,8,3,0,5,2,0,4] [9] [] t83747 = true := by
  decide +kernel
def t83746 : CertTree := (.branch false t122429 [(3,t122430),(5,t122431),(8,t122432)])
theorem t83746_ok : checkTreeNode 11 72 10 [1,8,6,0,3,0,5,2,0,4] [] [] t83746 = true := by
  dsimp only [t83746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122429_ok,t122430_ok,t122431_ok,t122432_ok]
  decide +kernel
def t83745 : CertTree := (.branch false t122425 [(1,t122426),(3,t122427),(6,t122428)])
theorem t83745_ok : checkTreeNode 11 72 10 [1,0,6,0,3,5,0,2,7,4] [] [] t83745 = true := by
  dsimp only [t83745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122425_ok,t122426_ok,t122427_ok,t122428_ok]
  decide +kernel
def t83744 : CertTree := (.branch false t122421 [(2,t122422),(3,t122423),(6,t122424)])
theorem t83744_ok : checkTreeNode 11 72 10 [1,6,0,0,3,5,0,2,9,4] [] [] t83744 = true := by
  dsimp only [t83744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122421_ok,t122422_ok,t122423_ok,t122424_ok]
  decide +kernel
def t83743 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t83743_ok : checkTreeNode 11 72 10 [1,6,0,0,3,5,9,2,0,4] [] [] t83743 = true := by
  decide +kernel
def t83742 : CertTree := (.branch false t122417 [(2,t122418),(6,t122419),(8,t122420)])
theorem t83742_ok : checkTreeNode 11 72 10 [1,6,0,9,3,5,0,2,0,4] [] [] t83742 = true := by
  dsimp only [t83742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122417_ok,t122418_ok,t122419_ok,t122420_ok]
  decide +kernel
def t83741 : CertTree := (.branch false t122413 [(3,t122414),(6,t122415),(8,t122416)])
theorem t83741_ok : checkTreeNode 11 72 10 [1,6,9,0,3,5,0,2,0,4] [] [] t83741 = true := by
  dsimp only [t83741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122413_ok,t122414_ok,t122415_ok,t122416_ok]
  decide +kernel
def t83740 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t83740_ok : checkTreeNode 11 72 10 [1,6,0,0,3,5,0,2,0,4] [9] [] t83740 = true := by
  decide +kernel
def t83739 : CertTree := (.branch false t122409 [(2,t122410),(5,t122411),(6,t122412)])
theorem t83739_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,0,2,9,4] [] [] t83739 = true := by
  dsimp only [t83739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122409_ok,t122410_ok,t122411_ok,t122412_ok]
  decide +kernel
def t83738 : CertTree := (.branch false t122405 [(2,t122406),(5,t122407),(8,t122408)])
theorem t83738_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,9,2,0,4] [] [] t83738 = true := by
  dsimp only [t83738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122405_ok,t122406_ok,t122407_ok,t122408_ok]
  decide +kernel
def t83737 : CertTree := (.branch false t122401 [(2,t122402),(6,t122403),(8,t122404)])
theorem t83737_ok : checkTreeNode 11 72 10 [1,6,0,5,3,9,0,2,0,4] [] [] t83737 = true := by
  dsimp only [t83737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122401_ok,t122402_ok,t122403_ok,t122404_ok]
  decide +kernel
def t83736 : CertTree := (.dual 9999 [(278,p 0x1529282a88e62863103186),(833,p 0xa9494154473143188),(278,p 0xa9494113c73143188),(555,p 0x54a4a079e318a)] [])
theorem t83736_ok : checkTreeNode 11 72 10 [1,6,9,5,3,0,0,2,0,4] [] [] t83736 = true := by
  decide +kernel
def t83735 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t83735_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,0,2,0,4] [9] [] t83735 = true := by
  decide +kernel
def t83734 : CertTree := (.branch false t122397 [(3,t122398),(6,t122399),(8,t122400)])
theorem t83734_ok : checkTreeNode 11 72 10 [1,7,5,0,3,6,0,2,0,4] [] [] t83734 = true := by
  dsimp only [t83734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122397_ok,t122398_ok,t122399_ok,t122400_ok]
  decide +kernel
def t83733 : CertTree := (.conflictDup 1 3 7 9)
theorem t83733_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,8,2,9,4] [] [] t83733 = true := by
  decide +kernel
def t83732 : CertTree := (.conflictDup 0 3 4 6)
theorem t83732_ok : checkTreeNode 11 72 10 [1,6,5,0,3,9,8,2,0,4] [] [] t83732 = true := by
  decide +kernel
def t83731 : CertTree := (.conflictDup 0 3 3 5)
theorem t83731_ok : checkTreeNode 11 72 10 [1,6,5,9,3,0,8,2,0,4] [] [] t83731 = true := by
  decide +kernel
def t83730 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t83730_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,8,2,0,4] [9] [] t83730 = true := by
  decide +kernel
def t83729 : CertTree := (.advance 7 9 t122396)
theorem t83729_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,7,2,8,4] [] [] t83729 = true := by
  dsimp only [t83729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122396_ok]
  decide +kernel
def t83728 : CertTree := (.branch false t122392 [(2,t122393),(3,t122394),(8,t122395)])
theorem t83728_ok : checkTreeNode 11 72 10 [1,5,0,0,3,8,7,2,0,4] [] [] t83728 = true := by
  dsimp only [t83728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122392_ok,t122393_ok,t122394_ok,t122395_ok]
  decide +kernel
def t83727 : CertTree := (.branch false t122388 [(2,t122389),(5,t122390),(8,t122391)])
theorem t83727_ok : checkTreeNode 11 72 10 [1,5,0,8,3,0,7,2,0,4] [] [] t83727 = true := by
  dsimp only [t83727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122388_ok,t122389_ok,t122390_ok,t122391_ok]
  decide +kernel
def t83726 : CertTree := (.branch false t122384 [(3,t122385),(5,t122386),(8,t122387)])
theorem t83726_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,7,2,0,4] [] [] t83726 = true := by
  dsimp only [t83726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122384_ok,t122385_ok,t122386_ok,t122387_ok]
  decide +kernel
def t83725 : CertTree := (.conflictDup 3 5 7 9)
theorem t83725_ok : checkTreeNode 11 72 10 [1,5,0,8,3,7,0,2,9,4] [] [] t83725 = true := by
  decide +kernel
def t83724 : CertTree := (.conflictDup 3 5 6 8)
theorem t83724_ok : checkTreeNode 11 72 10 [1,5,0,8,3,7,9,2,0,4] [] [] t83724 = true := by
  decide +kernel
def t83723 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83723_ok : checkTreeNode 11 72 10 [1,5,9,8,3,7,0,2,0,4] [] [] t83723 = true := by
  decide +kernel
def t83722 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83722_ok : checkTreeNode 11 72 10 [1,5,0,8,3,7,0,2,0,4] [9] [] t83722 = true := by
  decide +kernel
def t83721 : CertTree := (.conflictDup 1 3 8 10)
theorem t83721_ok : checkTreeNode 11 72 10 [1,5,8,0,3,7,0,2,9,4] [] [] t83721 = true := by
  decide +kernel
def t83720 : CertTree := (.advance 4 6 t122383)
theorem t83720_ok : checkTreeNode 11 72 10 [1,5,8,0,3,7,9,2,0,4] [] [] t83720 = true := by
  dsimp only [t83720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122383_ok]
  decide +kernel
def t83719 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83719_ok : checkTreeNode 11 72 10 [1,5,8,9,3,7,0,2,0,4] [] [] t83719 = true := by
  decide +kernel
def t83718 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83718_ok : checkTreeNode 11 72 10 [1,5,8,0,3,7,0,2,0,4] [9] [] t83718 = true := by
  decide +kernel
def t83717 : CertTree := (.conflictDup 4 6 7 9)
theorem t83717_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,0,2,9,4] [] [] t83717 = true := by
  decide +kernel
def t83716 : CertTree := (.conflictDup 4 6 6 8)
theorem t83716_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,9,2,0,4] [] [] t83716 = true := by
  decide +kernel
def t83715 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83715_ok : checkTreeNode 11 72 10 [1,5,9,7,3,8,0,2,0,4] [] [] t83715 = true := by
  decide +kernel
def t83714 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83714_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,0,2,0,4] [9] [] t83714 = true := by
  decide +kernel
def t83713 : CertTree := (.conflictDup 0 3 8 10)
theorem t83713_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,8,2,9,4] [] [] t83713 = true := by
  decide +kernel
def t83712 : CertTree := (.conflictDup 1 3 4 6)
theorem t83712_ok : checkTreeNode 11 72 10 [1,5,7,0,3,9,8,2,0,4] [] [] t83712 = true := by
  decide +kernel
def t83711 : CertTree := (.conflictDup 1 3 3 5)
theorem t83711_ok : checkTreeNode 11 72 10 [1,5,7,9,3,0,8,2,0,4] [] [] t83711 = true := by
  decide +kernel
def t83710 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t83710_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,8,2,0,4] [9] [] t83710 = true := by
  decide +kernel
def t83709 : CertTree := (.conflictDup 0 3 8 10)
theorem t83709_ok : checkTreeNode 11 72 10 [1,5,7,0,3,8,0,2,9,4] [] [] t83709 = true := by
  decide +kernel
def t83708 : CertTree := (.conflictDup 4 6 6 8)
theorem t83708_ok : checkTreeNode 11 72 10 [1,5,7,0,3,8,9,2,0,4] [] [] t83708 = true := by
  decide +kernel
def t83707 : CertTree := (.conflictDup 1 3 3 5)
theorem t83707_ok : checkTreeNode 11 72 10 [1,5,7,9,3,8,0,2,0,4] [] [] t83707 = true := by
  decide +kernel
def t83706 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83706_ok : checkTreeNode 11 72 10 [1,5,7,0,3,8,0,2,0,4] [9] [] t83706 = true := by
  decide +kernel
def t49694 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t49694_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,8,2,5,4] [] [] t49694 = true := by
  decide +kernel
def t49693 : CertTree := (.conflictDup 4 6 7 10)
theorem t49693_ok : checkTreeNode 11 72 9 [1,0,6,0,3,8,0,2,5,4] [] [] t49693 = true := by
  decide +kernel
def t49692 : CertTree := (.conflictDup 3 5 7 10)
theorem t49692_ok : checkTreeNode 11 72 9 [1,0,6,8,3,0,0,2,5,4] [] [] t49692 = true := by
  decide +kernel
def t49691 : CertTree := (.conflictDup 0 2 8 10)
theorem t49691_ok : checkTreeNode 11 72 9 [1,8,6,0,3,0,0,2,5,4] [] [] t49691 = true := by
  decide +kernel
def t49690 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49690_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,0,2,5,4] [8] [] t49690 = true := by
  decide +kernel
def t49689 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t49689_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,5,2,8,4] [] [] t49689 = true := by
  decide +kernel
def t49688 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t49688_ok : checkTreeNode 11 72 9 [1,0,0,6,3,8,5,2,0,4] [] [] t49688 = true := by
  decide +kernel
def t49687 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t49687_ok : checkTreeNode 11 72 9 [1,0,8,6,3,0,5,2,0,4] [] [] t49687 = true := by
  decide +kernel
def t49686 : CertTree := (.conflictDup 0 2 3 5)
theorem t49686_ok : checkTreeNode 11 72 9 [1,8,0,6,3,0,5,2,0,4] [] [] t49686 = true := by
  decide +kernel
def t49685 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t49685_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,5,2,0,4] [8] [] t49685 = true := by
  decide +kernel
def t49684 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t49684_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,5,2,8,4] [] [] t49684 = true := by
  decide +kernel
def t49683 : CertTree := (.dual 10002 [(476,p 0x54a4a0524e29261292911c83162882),(953,p 0x15292814938b14830e1882),(1190,p 0xa1082)] [])
theorem t49683_ok : checkTreeNode 11 72 9 [1,0,6,0,3,8,5,2,0,4] [] [] t49683 = true := by
  decide +kernel
def t49682 : CertTree := (.branch false t83747 [(1,t83748),(5,t83749),(8,t83750)])
theorem t49682_ok : checkTreeNode 11 72 9 [1,0,6,8,3,0,5,2,0,4] [] [] t49682 = true := by
  dsimp only [t49682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83747_ok,t83748_ok,t83749_ok,t83750_ok]
  decide +kernel
def t49681 : CertTree := (.advance 0 2 t83746)
theorem t49681_ok : checkTreeNode 11 72 9 [1,8,6,0,3,0,5,2,0,4] [] [] t49681 = true := by
  dsimp only [t49681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83746_ok]
  decide +kernel
def t49680 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t49680_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,5,2,0,4] [8] [] t49680 = true := by
  decide +kernel
def t49679 : CertTree := (.advance 7 9 t83745)
theorem t49679_ok : checkTreeNode 11 72 9 [1,0,6,0,3,5,0,2,7,4] [] [] t49679 = true := by
  dsimp only [t49679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83745_ok]
  decide +kernel
def t49678 : CertTree := (.branch false t83740 [(2,t83741),(3,t83742),(6,t83743),(8,t83744)])
theorem t49678_ok : checkTreeNode 11 72 9 [1,6,0,0,3,5,0,2,0,4] [] [] t49678 = true := by
  dsimp only [t49678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83740_ok,t83741_ok,t83742_ok,t83743_ok,t83744_ok]
  decide +kernel
def t49677 : CertTree := (.branch false t83735 [(2,t83736),(5,t83737),(6,t83738),(8,t83739)])
theorem t49677_ok : checkTreeNode 11 72 9 [1,6,0,5,3,0,0,2,0,4] [] [] t49677 = true := by
  dsimp only [t49677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83735_ok,t83736_ok,t83737_ok,t83738_ok,t83739_ok]
  decide +kernel
def t49676 : CertTree := (.advance 4 6 t83734)
theorem t49676_ok : checkTreeNode 11 72 9 [1,7,5,0,3,6,0,2,0,4] [] [] t49676 = true := by
  dsimp only [t49676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83734_ok]
  decide +kernel
def t49675 : CertTree := (.conflictDup 0 3 8 10)
theorem t49675_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,0,2,8,4] [] [] t49675 = true := by
  decide +kernel
def t49674 : CertTree := (.branch false t83730 [(3,t83731),(5,t83732),(8,t83733)])
theorem t49674_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,8,2,0,4] [] [] t49674 = true := by
  dsimp only [t49674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83730_ok,t83731_ok,t83732_ok,t83733_ok]
  decide +kernel
def t49673 : CertTree := (.conflictDup 1 3 4 6)
theorem t49673_ok : checkTreeNode 11 72 9 [1,6,5,0,3,8,0,2,0,4] [] [] t49673 = true := by
  decide +kernel
def t49672 : CertTree := (.conflictDup 1 3 3 5)
theorem t49672_ok : checkTreeNode 11 72 9 [1,6,5,8,3,0,0,2,0,4] [] [] t49672 = true := by
  decide +kernel
def t49671 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49671_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,0,2,0,4] [8] [] t49671 = true := by
  decide +kernel
def t49670 : CertTree := (.dual 8 [(2,p 0x78c628b1c318818c2),(1,p 0xd18c51618c6),(1,p 0x1618c6)] [])
theorem t49670_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,8,2,7,4] [] [] t49670 = true := by
  decide +kernel
def t49669 : CertTree := (.conflictDup 4 6 8 10)
theorem t49669_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,0,2,7,4] [] [] t49669 = true := by
  decide +kernel
def t49668 : CertTree := (.conflictDup 3 5 8 10)
theorem t49668_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,0,2,7,4] [] [] t49668 = true := by
  decide +kernel
def t49667 : CertTree := (.conflictDup 1 3 7 10)
theorem t49667_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,0,2,7,4] [] [] t49667 = true := by
  decide +kernel
def t49666 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49666_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,0,2,7,4] [8] [] t49666 = true := by
  decide +kernel
def t49665 : CertTree := (.advance 6 8 t83729)
theorem t49665_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,7,2,8,4] [] [] t49665 = true := by
  dsimp only [t49665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83729_ok]
  decide +kernel
def t49664 : CertTree := (.advance 6 8 t83728)
theorem t49664_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,7,2,0,4] [] [] t49664 = true := by
  dsimp only [t49664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83728_ok]
  decide +kernel
def t49663 : CertTree := (.advance 6 8 t83727)
theorem t49663_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,7,2,0,4] [] [] t49663 = true := by
  dsimp only [t49663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83727_ok]
  decide +kernel
def t49662 : CertTree := (.advance 6 8 t83726)
theorem t49662_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,7,2,0,4] [] [] t49662 = true := by
  dsimp only [t49662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83726_ok]
  decide +kernel
def t49661 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t49661_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,7,2,0,4] [8] [] t49661 = true := by
  decide +kernel
def t49660 : CertTree := (.conflictDup 4 6 7 9)
theorem t49660_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,0,2,8,4] [] [] t49660 = true := by
  decide +kernel
def t49659 : CertTree := (.conflictDup 4 6 6 8)
theorem t49659_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,8,2,0,4] [] [] t49659 = true := by
  decide +kernel
def t49658 : CertTree := (.branch false t83722 [(2,t83723),(6,t83724),(8,t83725)])
theorem t49658_ok : checkTreeNode 11 72 9 [1,5,0,8,3,7,0,2,0,4] [] [] t49658 = true := by
  dsimp only [t49658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83722_ok,t83723_ok,t83724_ok,t83725_ok]
  decide +kernel
def t49657 : CertTree := (.branch false t83718 [(3,t83719),(6,t83720),(8,t83721)])
theorem t49657_ok : checkTreeNode 11 72 9 [1,5,8,0,3,7,0,2,0,4] [] [] t49657 = true := by
  dsimp only [t49657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83718_ok,t83719_ok,t83720_ok,t83721_ok]
  decide +kernel
def t49656 : CertTree := (.dual 10005 [(556,p 0xa94941528e614728f34618830c2),(555,p 0xa94940f1ce60e728d1c318818c2),(556,p 0x54a4a078e730b1c318818c2)] [])
theorem t49656_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,0,2,0,4] [8] [] t49656 = true := by
  decide +kernel
def t49655 : CertTree := (.conflictDup 3 5 7 9)
theorem t49655_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,0,2,8,4] [] [] t49655 = true := by
  decide +kernel
def t49654 : CertTree := (.conflictDup 3 5 6 8)
theorem t49654_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,8,2,0,4] [] [] t49654 = true := by
  decide +kernel
def t49653 : CertTree := (.branch false t83714 [(2,t83715),(6,t83716),(8,t83717)])
theorem t49653_ok : checkTreeNode 11 72 9 [1,5,0,7,3,8,0,2,0,4] [] [] t49653 = true := by
  dsimp only [t49653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83714_ok,t83715_ok,t83716_ok,t83717_ok]
  decide +kernel
def t49652 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t49652_ok : checkTreeNode 11 72 9 [1,5,8,7,3,0,0,2,0,4] [] [] t49652 = true := by
  decide +kernel
def t49651 : CertTree := (.dual 8 [(1,p 0xa94941544731431882c418820c2),(1,p 0x14948f34631418c6)] [])
theorem t49651_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,0,2,0,4] [8] [] t49651 = true := by
  decide +kernel
def t49650 : CertTree := (.conflictDup 1 3 8 10)
theorem t49650_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,0,2,8,4] [] [] t49650 = true := by
  decide +kernel
def t49649 : CertTree := (.branch false t83710 [(3,t83711),(5,t83712),(8,t83713)])
theorem t49649_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,8,2,0,4] [] [] t49649 = true := by
  dsimp only [t49649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83710_ok,t83711_ok,t83712_ok,t83713_ok]
  decide +kernel
def t49648 : CertTree := (.branch false t83706 [(3,t83707),(6,t83708),(8,t83709)])
theorem t49648_ok : checkTreeNode 11 72 9 [1,5,7,0,3,8,0,2,0,4] [] [] t49648 = true := by
  dsimp only [t49648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83706_ok,t83707_ok,t83708_ok,t83709_ok]
  decide +kernel
def t49647 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t49647_ok : checkTreeNode 11 72 9 [1,5,7,8,3,0,0,2,0,4] [] [] t49647 = true := by
  decide +kernel
def t49646 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49646_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,0,2,0,4] [8] [] t49646 = true := by
  decide +kernel
def t25325 : CertTree := (.branch false t49690 [(1,t49691),(3,t49692),(5,t49693),(6,t49694)])
theorem t25325_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,0,2,5,4] [] [] t25325 = true := by
  dsimp only [t25325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49690_ok,t49691_ok,t49692_ok,t49693_ok,t49694_ok]
  decide +kernel
def t25324 : CertTree := (.branch false t49685 [(1,t49686),(2,t49687),(5,t49688),(8,t49689)])
theorem t25324_ok : checkTreeNode 11 72 8 [1,0,0,6,3,0,5,2,0,4] [] [] t25324 = true := by
  dsimp only [t25324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49685_ok,t49686_ok,t49687_ok,t49688_ok,t49689_ok]
  decide +kernel
def t25323 : CertTree := (.branch false t49680 [(1,t49681),(3,t49682),(5,t49683),(8,t49684)])
theorem t25323_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,5,2,0,4] [] [] t25323 = true := by
  dsimp only [t25323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49680_ok,t49681_ok,t49682_ok,t49683_ok,t49684_ok]
  decide +kernel
def t25322 : CertTree := (.conflictDup 3 5 7 9)
theorem t25322_ok : checkTreeNode 11 72 8 [1,0,0,6,3,5,0,2,7,4] [] [] t25322 = true := by
  decide +kernel
def t25321 : CertTree := (.conflictDup 3 5 6 8)
theorem t25321_ok : checkTreeNode 11 72 8 [1,0,0,6,3,5,7,2,0,4] [] [] t25321 = true := by
  decide +kernel
def t25320 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25320_ok : checkTreeNode 11 72 8 [1,0,7,6,3,5,0,2,0,4] [] [] t25320 = true := by
  decide +kernel
def t25319 : CertTree := (.conflictDup 0 2 4 6)
theorem t25319_ok : checkTreeNode 11 72 8 [1,7,0,6,3,5,0,2,0,4] [] [] t25319 = true := by
  decide +kernel
def t25318 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25318_ok : checkTreeNode 11 72 8 [1,0,0,6,3,5,0,2,0,4] [7] [] t25318 = true := by
  decide +kernel
def t25317 : CertTree := (.advance 4 6 t49679)
theorem t25317_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,0,2,7,4] [] [] t25317 = true := by
  dsimp only [t25317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49679_ok]
  decide +kernel
def t25316 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t25316_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,7,2,0,4] [] [] t25316 = true := by
  decide +kernel
def t25315 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25315_ok : checkTreeNode 11 72 8 [1,0,6,7,3,5,0,2,0,4] [] [] t25315 = true := by
  decide +kernel
def t25314 : CertTree := (.conflictDup 0 2 4 6)
theorem t25314_ok : checkTreeNode 11 72 8 [1,7,6,0,3,5,0,2,0,4] [] [] t25314 = true := by
  decide +kernel
def t25313 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25313_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,0,2,0,4] [7] [] t25313 = true := by
  decide +kernel
def t25312 : CertTree := (.advance 4 6 t49678)
theorem t25312_ok : checkTreeNode 11 72 8 [1,6,0,0,3,5,0,2,0,4] [] [] t25312 = true := by
  dsimp only [t25312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49678_ok]
  decide +kernel
def t25311 : CertTree := (.conflictDup 4 6 7 9)
theorem t25311_ok : checkTreeNode 11 72 8 [1,0,0,5,3,6,0,2,7,4] [] [] t25311 = true := by
  decide +kernel
def t25310 : CertTree := (.conflictDup 4 6 6 8)
theorem t25310_ok : checkTreeNode 11 72 8 [1,0,0,5,3,6,7,2,0,4] [] [] t25310 = true := by
  decide +kernel
def t25309 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25309_ok : checkTreeNode 11 72 8 [1,0,7,5,3,6,0,2,0,4] [] [] t25309 = true := by
  decide +kernel
def t25308 : CertTree := (.conflictDup 0 2 3 5)
theorem t25308_ok : checkTreeNode 11 72 8 [1,7,0,5,3,6,0,2,0,4] [] [] t25308 = true := by
  decide +kernel
def t25307 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25307_ok : checkTreeNode 11 72 8 [1,0,0,5,3,6,0,2,0,4] [7] [] t25307 = true := by
  decide +kernel
def t25306 : CertTree := (.advance 3 5 t49677)
theorem t25306_ok : checkTreeNode 11 72 8 [1,6,0,5,3,0,0,2,0,4] [] [] t25306 = true := by
  dsimp only [t25306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49677_ok]
  decide +kernel
def t25305 : CertTree := (.dual 10000 [(1667,p 0x88e628b14830e1882),(555,p 0x1e318a14840a1082),(1111,p 0x14840a1082)] [])
theorem t25305_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,7,2,6,4] [] [] t25305 = true := by
  decide +kernel
def t25304 : CertTree := (.conflictDup 4 6 8 10)
theorem t25304_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,0,2,6,4] [] [] t25304 = true := by
  decide +kernel
def t25303 : CertTree := (.conflictDup 3 5 8 10)
theorem t25303_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,0,2,6,4] [] [] t25303 = true := by
  decide +kernel
def t25302 : CertTree := (.conflictDup 1 3 7 10)
theorem t25302_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,0,2,6,4] [] [] t25302 = true := by
  decide +kernel
def t25301 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25301_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,2,6,4] [7] [] t25301 = true := by
  decide +kernel
def t25300 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t25300_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,6,2,7,4] [] [] t25300 = true := by
  decide +kernel
def t25299 : CertTree := (.dual 10000 [(98,p 0x54a4a0524e29261492911883162882),(588,p 0x2a5250292714930f1883162882),(98,p 0x2a5250292714930f14830e1882),(883,p 0x2a525014840e1882)] [])
theorem t25299_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,6,2,0,4] [] [] t25299 = true := by
  decide +kernel
def t25298 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e448314398818c3162882),(834,p 0x15292814938f18c50e1882)] [])
theorem t25298_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,6,2,0,4] [] [] t25298 = true := by
  decide +kernel
def t25297 : CertTree := (.conflictDup 0 2 6 8)
theorem t25297_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,6,2,0,4] [] [] t25297 = true := by
  decide +kernel
def t25296 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t25296_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,6,2,0,4] [7] [] t25296 = true := by
  decide +kernel
def t25295 : CertTree := (.conflictDup 4 6 7 9)
theorem t25295_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,0,2,7,4] [] [] t25295 = true := by
  decide +kernel
def t25294 : CertTree := (.conflictDup 4 6 6 8)
theorem t25294_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,7,2,0,4] [] [] t25294 = true := by
  decide +kernel
def t25293 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25293_ok : checkTreeNode 11 72 8 [1,0,5,7,3,6,0,2,0,4] [] [] t25293 = true := by
  decide +kernel
def t25292 : CertTree := (.advance 0 2 t49676)
theorem t25292_ok : checkTreeNode 11 72 8 [1,7,5,0,3,6,0,2,0,4] [] [] t25292 = true := by
  dsimp only [t25292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49676_ok]
  decide +kernel
def t25291 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25291_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,0,2,0,4] [7] [] t25291 = true := by
  decide +kernel
def t25290 : CertTree := (.branch false t49671 [(3,t49672),(5,t49673),(6,t49674),(8,t49675)])
theorem t25290_ok : checkTreeNode 11 72 8 [1,6,5,0,3,0,0,2,0,4] [] [] t25290 = true := by
  dsimp only [t25290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49671_ok,t49672_ok,t49673_ok,t49674_ok,t49675_ok]
  decide +kernel
def t25289 : CertTree := (.branch false t49666 [(2,t49667),(3,t49668),(5,t49669),(6,t49670)])
theorem t25289_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,0,2,7,4] [] [] t25289 = true := by
  dsimp only [t25289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49666_ok,t49667_ok,t49668_ok,t49669_ok,t49670_ok]
  decide +kernel
def t25288 : CertTree := (.branch false t49661 [(2,t49662),(3,t49663),(5,t49664),(8,t49665)])
theorem t25288_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,7,2,0,4] [] [] t25288 = true := by
  dsimp only [t25288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49661_ok,t49662_ok,t49663_ok,t49664_ok,t49665_ok]
  decide +kernel
def t25287 : CertTree := (.branch false t49656 [(2,t49657),(3,t49658),(6,t49659),(8,t49660)])
theorem t25287_ok : checkTreeNode 11 72 8 [1,5,0,0,3,7,0,2,0,4] [] [] t25287 = true := by
  dsimp only [t25287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49656_ok,t49657_ok,t49658_ok,t49659_ok,t49660_ok]
  decide +kernel
def t25286 : CertTree := (.branch false t49651 [(2,t49652),(5,t49653),(6,t49654),(8,t49655)])
theorem t25286_ok : checkTreeNode 11 72 8 [1,5,0,7,3,0,0,2,0,4] [] [] t25286 = true := by
  dsimp only [t25286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49651_ok,t49652_ok,t49653_ok,t49654_ok,t49655_ok]
  decide +kernel
def t25285 : CertTree := (.branch false t49646 [(3,t49647),(5,t49648),(6,t49649),(8,t49650)])
theorem t25285_ok : checkTreeNode 11 72 8 [1,5,7,0,3,0,0,2,0,4] [] [] t25285 = true := by
  dsimp only [t25285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49646_ok,t49647_ok,t49648_ok,t49649_ok,t49650_ok]
  decide +kernel
def t25284 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t25284_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,0,2,0,4] [7] [] t25284 = true := by
  decide +kernel
def t10250 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t10250_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,6,2,5,4] [] [] t10250 = true := by
  decide +kernel
def t10249 : CertTree := (.conflictDup 4 6 8 10)
theorem t10249_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,0,2,5,4] [] [] t10249 = true := by
  decide +kernel
def t10248 : CertTree := (.conflictDup 3 5 8 10)
theorem t10248_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,0,2,5,4] [] [] t10248 = true := by
  decide +kernel
def t10247 : CertTree := (.advance 7 9 t25325)
theorem t10247_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,0,2,5,4] [] [] t10247 = true := by
  dsimp only [t10247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25325_ok]
  decide +kernel
def t10246 : CertTree := (.conflictDup 0 2 7 9)
theorem t10246_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,0,2,5,4] [] [] t10246 = true := by
  decide +kernel
def t10245 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t10245_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,0,2,5,4] [6] [] t10245 = true := by
  decide +kernel
def t10244 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t10244_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,5,2,6,4] [] [] t10244 = true := by
  decide +kernel
def t10243 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t10243_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,5,2,0,4] [] [] t10243 = true := by
  decide +kernel
def t10242 : CertTree := (.advance 6 8 t25324)
theorem t10242_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,5,2,0,4] [] [] t10242 = true := by
  dsimp only [t10242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25324_ok]
  decide +kernel
def t10241 : CertTree := (.advance 6 8 t25323)
theorem t10241_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,5,2,0,4] [] [] t10241 = true := by
  dsimp only [t10241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25323_ok]
  decide +kernel
def t10240 : CertTree := (.conflictDup 0 2 6 8)
theorem t10240_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,5,2,0,4] [] [] t10240 = true := by
  decide +kernel
def t10239 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t10239_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,5,2,0,4] [6] [] t10239 = true := by
  decide +kernel
def t10238 : CertTree := (.conflictDup 4 6 7 9)
theorem t10238_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,2,6,4] [] [] t10238 = true := by
  decide +kernel
def t10237 : CertTree := (.conflictDup 4 6 6 8)
theorem t10237_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,6,2,0,4] [] [] t10237 = true := by
  decide +kernel
def t10236 : CertTree := (.branch false t25318 [(1,t25319),(2,t25320),(6,t25321),(8,t25322)])
theorem t10236_ok : checkTreeNode 11 72 7 [1,0,0,6,3,5,0,2,0,4] [] [] t10236 = true := by
  dsimp only [t10236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25318_ok,t25319_ok,t25320_ok,t25321_ok,t25322_ok]
  decide +kernel
def t10235 : CertTree := (.branch false t25313 [(1,t25314),(3,t25315),(6,t25316),(8,t25317)])
theorem t10235_ok : checkTreeNode 11 72 7 [1,0,6,0,3,5,0,2,0,4] [] [] t10235 = true := by
  dsimp only [t10235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25313_ok,t25314_ok,t25315_ok,t25316_ok,t25317_ok]
  decide +kernel
def t10234 : CertTree := (.advance 0 2 t25312)
theorem t10234_ok : checkTreeNode 11 72 7 [1,6,0,0,3,5,0,2,0,4] [] [] t10234 = true := by
  dsimp only [t10234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25312_ok]
  decide +kernel
def t10233 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t10233_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,2,0,4] [6] [] t10233 = true := by
  decide +kernel
def t10232 : CertTree := (.conflictDup 3 5 7 9)
theorem t10232_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,0,2,6,4] [] [] t10232 = true := by
  decide +kernel
def t10231 : CertTree := (.conflictDup 3 5 6 8)
theorem t10231_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,6,2,0,4] [] [] t10231 = true := by
  decide +kernel
def t10230 : CertTree := (.branch false t25307 [(1,t25308),(2,t25309),(6,t25310),(8,t25311)])
theorem t10230_ok : checkTreeNode 11 72 7 [1,0,0,5,3,6,0,2,0,4] [] [] t10230 = true := by
  dsimp only [t10230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25307_ok,t25308_ok,t25309_ok,t25310_ok,t25311_ok]
  decide +kernel
def t10229 : CertTree := (.dual 10 [(1,p 0xa949415448314318818c3162882),(1,p 0x2a525044d18c50a1082)] [])
theorem t10229_ok : checkTreeNode 11 72 7 [1,0,6,5,3,0,0,2,0,4] [] [] t10229 = true := by
  decide +kernel
def t10228 : CertTree := (.advance 0 2 t25306)
theorem t10228_ok : checkTreeNode 11 72 7 [1,6,0,5,3,0,0,2,0,4] [] [] t10228 = true := by
  dsimp only [t10228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25306_ok]
  decide +kernel
def t10227 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t10227_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,0,2,0,4] [6] [] t10227 = true := by
  decide +kernel
def t10226 : CertTree := (.branch false t25301 [(1,t25302),(3,t25303),(5,t25304),(6,t25305)])
theorem t10226_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,2,6,4] [] [] t10226 = true := by
  dsimp only [t10226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25301_ok,t25302_ok,t25303_ok,t25304_ok,t25305_ok]
  decide +kernel
def t10225 : CertTree := (.branch false t25296 [(1,t25297),(3,t25298),(5,t25299),(8,t25300)])
theorem t10225_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,6,2,0,4] [] [] t10225 = true := by
  dsimp only [t10225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25296_ok,t25297_ok,t25298_ok,t25299_ok,t25300_ok]
  decide +kernel
def t10224 : CertTree := (.branch false t25291 [(1,t25292),(3,t25293),(6,t25294),(8,t25295)])
theorem t10224_ok : checkTreeNode 11 72 7 [1,0,5,0,3,6,0,2,0,4] [] [] t10224 = true := by
  dsimp only [t10224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25291_ok,t25292_ok,t25293_ok,t25294_ok,t25295_ok]
  decide +kernel
def t10223 : CertTree := (.dual 10 [(1,p 0xa949415448314318818c3162882),(1,p 0x2a525044d18c50a1082)] [])
theorem t10223_ok : checkTreeNode 11 72 7 [1,0,5,6,3,0,0,2,0,4] [] [] t10223 = true := by
  decide +kernel
def t10222 : CertTree := (.advance 0 2 t25290)
theorem t10222_ok : checkTreeNode 11 72 7 [1,6,5,0,3,0,0,2,0,4] [] [] t10222 = true := by
  dsimp only [t10222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25290_ok]
  decide +kernel
def t10221 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t10221_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,2,0,4] [6] [] t10221 = true := by
  decide +kernel
def t10220 : CertTree := (.branch false t25284 [(2,t25285),(3,t25286),(5,t25287),(6,t25288),(8,t25289)])
theorem t10220_ok : checkTreeNode 11 72 7 [1,5,0,0,3,0,0,2,0,4] [] [] t10220 = true := by
  dsimp only [t10220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25284_ok,t25285_ok,t25286_ok,t25287_ok,t25288_ok,t25289_ok]
  decide +kernel
def t3218 : CertTree := (.branch false t10245 [(1,t10246),(2,t10247),(3,t10248),(5,t10249),(6,t10250)])
theorem t3218_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,2,5,4] [] [] t3218 = true := by
  dsimp only [t3218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10245_ok,t10246_ok,t10247_ok,t10248_ok,t10249_ok,t10250_ok]
  decide +kernel
def t3217 : CertTree := (.branch false t10239 [(1,t10240),(2,t10241),(3,t10242),(5,t10243),(8,t10244)])
theorem t3217_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,5,2,0,4] [] [] t3217 = true := by
  dsimp only [t3217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10239_ok,t10240_ok,t10241_ok,t10242_ok,t10243_ok,t10244_ok]
  decide +kernel
def t3216 : CertTree := (.branch false t10233 [(1,t10234),(2,t10235),(3,t10236),(6,t10237),(8,t10238)])
theorem t3216_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,0,2,0,4] [] [] t3216 = true := by
  dsimp only [t3216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10233_ok,t10234_ok,t10235_ok,t10236_ok,t10237_ok,t10238_ok]
  decide +kernel
def t3215 : CertTree := (.branch false t10227 [(1,t10228),(2,t10229),(5,t10230),(6,t10231),(8,t10232)])
theorem t3215_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,0,2,0,4] [] [] t3215 = true := by
  dsimp only [t3215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10227_ok,t10228_ok,t10229_ok,t10230_ok,t10231_ok,t10232_ok]
  decide +kernel
def t3214 : CertTree := (.branch false t10221 [(1,t10222),(3,t10223),(5,t10224),(6,t10225),(8,t10226)])
theorem t3214_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,0,2,0,4] [] [] t3214 = true := by
  dsimp only [t3214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10221_ok,t10222_ok,t10223_ok,t10224_ok,t10225_ok,t10226_ok]
  decide +kernel
def t3213 : CertTree := (.advance 0 2 t10220)
theorem t3213_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,0,2,0,4] [] [] t3213 = true := by
  dsimp only [t3213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10220_ok]
  decide +kernel
def t3212 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t3212_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,2,0,4] [5] [] t3212 = true := by
  decide +kernel
def t701 : CertTree := (.dual 30 [(1,p 0xaaa525054a39889e6962882),(2,p 0xaaa525054839879a5922082),(2,p 0xaaa52503c739869638e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t701_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,0,2,0,0] [4] [] t701 = true := by
  decide +kernel
def t700 : CertTree := (.branch false t3212 [(1,t3213),(2,t3214),(3,t3215),(5,t3216),(6,t3217),(8,t3218)])
theorem t700_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,0,2,0,4] [] [] t700 = true := by
  dsimp only [t700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3212_ok,t3213_ok,t3214_ok,t3215_ok,t3216_ok,t3217_ok,t3218_ok]
  decide +kernel
end Pure11L72
