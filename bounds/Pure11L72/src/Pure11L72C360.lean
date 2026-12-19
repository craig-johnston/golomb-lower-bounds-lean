import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225656 : CertTree := (.conflictDup 0 3 7 10)
theorem t225656_ok : checkTreeNode 11 72 15 [3,10,9,0,1,4,7,14,6,2] [] [] t225656 = true := by
  decide +kernel
def t225655 : CertTree := (.conflictDup 1 3 3 6)
theorem t225655_ok : checkTreeNode 11 72 15 [3,10,9,14,1,4,7,0,6,2] [] [] t225655 = true := by
  decide +kernel
def t225654 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225654_ok : checkTreeNode 11 72 15 [3,10,9,0,1,4,7,0,6,2] [14] [] t225654 = true := by
  decide +kernel
def t225653 : CertTree := (.conflictDup 1 4 6 10)
theorem t225653_ok : checkTreeNode 11 72 15 [3,7,13,11,1,4,14,9,6,2] [] [] t225653 = true := by
  decide +kernel
def t225652 : CertTree := (.dual 8 [(1,p 0x44839841ca),(2,p 0x39ce)] [])
theorem t225652_ok : checkTreeNode 11 72 15 [3,7,13,11,1,4,0,9,6,2] [14] [] t225652 = true := by
  decide +kernel
def t225651 : CertTree := (.conflictDup 1 5 6 10)
theorem t225651_ok : checkTreeNode 11 72 15 [3,6,13,11,1,4,14,7,8,2] [] [] t225651 = true := by
  decide +kernel
def t225650 : CertTree := (.dual 8 [(1,p 0x44839841ca),(2,p 0x39ce)] [])
theorem t225650_ok : checkTreeNode 11 72 15 [3,6,13,11,1,4,0,7,8,2] [14] [] t225650 = true := by
  decide +kernel
def t219980 : CertTree := (.branch false t225654 [(3,t225655),(7,t225656)])
theorem t219980_ok : checkTreeNode 11 72 14 [3,10,9,0,1,4,7,0,6,2] [] [] t219980 = true := by
  dsimp only [t219980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225654_ok,t225655_ok,t225656_ok]
  decide +kernel
def t219979 : CertTree := (.conflictDup 5 7 7 10)
theorem t219979_ok : checkTreeNode 11 72 14 [3,7,0,11,1,4,13,9,6,2] [] [] t219979 = true := by
  decide +kernel
def t219978 : CertTree := (.branch false t225652 [(6,t225653)])
theorem t219978_ok : checkTreeNode 11 72 14 [3,7,13,11,1,4,0,9,6,2] [] [] t219978 = true := by
  dsimp only [t219978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225652_ok,t225653_ok]
  decide +kernel
def t219977 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t219977_ok : checkTreeNode 11 72 14 [3,7,0,11,1,4,0,9,6,2] [13] [] t219977 = true := by
  decide +kernel
def t219976 : CertTree := (.conflictDup 5 7 7 10)
theorem t219976_ok : checkTreeNode 11 72 14 [3,6,0,11,1,4,13,7,8,2] [] [] t219976 = true := by
  decide +kernel
def t219975 : CertTree := (.branch false t225650 [(6,t225651)])
theorem t219975_ok : checkTreeNode 11 72 14 [3,6,13,11,1,4,0,7,8,2] [] [] t219975 = true := by
  dsimp only [t219975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225650_ok,t225651_ok]
  decide +kernel
def t219974 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t219974_ok : checkTreeNode 11 72 14 [3,6,0,11,1,4,0,7,8,2] [13] [] t219974 = true := by
  decide +kernel
def t207083 : CertTree := (.advance 0 2 t219980)
theorem t207083_ok : checkTreeNode 11 72 13 [3,10,9,0,1,4,7,0,6,2] [] [] t207083 = true := by
  dsimp only [t207083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219980_ok]
  decide +kernel
def t207082 : CertTree := (.branch false t219977 [(2,t219978),(6,t219979)])
theorem t207082_ok : checkTreeNode 11 72 13 [3,7,0,11,1,4,0,9,6,2] [] [] t207082 = true := by
  dsimp only [t207082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219977_ok,t219978_ok,t219979_ok]
  decide +kernel
def t207081 : CertTree := (.conflictDup 4 7 7 10)
theorem t207081_ok : checkTreeNode 11 72 13 [3,7,11,0,1,4,12,9,6,2] [] [] t207081 = true := by
  decide +kernel
def t207080 : CertTree := (.conflictDup 3 6 7 10)
theorem t207080_ok : checkTreeNode 11 72 13 [3,7,11,12,1,4,0,9,6,2] [] [] t207080 = true := by
  decide +kernel
def t207079 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207079_ok : checkTreeNode 11 72 13 [3,7,11,0,1,4,0,9,6,2] [12] [] t207079 = true := by
  decide +kernel
def t207078 : CertTree := (.conflictDup 3 6 7 9)
theorem t207078_ok : checkTreeNode 11 72 13 [3,7,0,12,1,4,9,11,6,2] [] [] t207078 = true := by
  decide +kernel
def t207077 : CertTree := (.conflictDup 1 3 7 10)
theorem t207077_ok : checkTreeNode 11 72 13 [3,7,12,0,1,4,9,11,6,2] [] [] t207077 = true := by
  decide +kernel
def t207076 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t207076_ok : checkTreeNode 11 72 13 [3,7,0,0,1,4,9,11,6,2] [12] [] t207076 = true := by
  decide +kernel
def t207075 : CertTree := (.conflictDup 1 3 7 9)
theorem t207075_ok : checkTreeNode 11 72 13 [3,7,11,0,1,4,9,12,6,2] [] [] t207075 = true := by
  decide +kernel
def t207074 : CertTree := (.conflictDup 3 5 5 7)
theorem t207074_ok : checkTreeNode 11 72 13 [3,7,11,12,1,4,9,0,6,2] [] [] t207074 = true := by
  decide +kernel
def t207073 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t207073_ok : checkTreeNode 11 72 13 [3,7,11,0,1,4,9,0,6,2] [12] [] t207073 = true := by
  decide +kernel
def t207072 : CertTree := (.conflictDup 1 3 6 8)
theorem t207072_ok : checkTreeNode 11 72 13 [3,8,10,0,1,4,12,6,7,2] [] [] t207072 = true := by
  decide +kernel
def t207071 : CertTree := (.conflictDup 3 5 7 9)
theorem t207071_ok : checkTreeNode 11 72 13 [3,8,10,12,1,4,0,6,7,2] [] [] t207071 = true := by
  decide +kernel
def t207070 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207070_ok : checkTreeNode 11 72 13 [3,8,10,0,1,4,0,6,7,2] [12] [] t207070 = true := by
  decide +kernel
def t207069 : CertTree := (.conflictDup 4 7 7 9)
theorem t207069_ok : checkTreeNode 11 72 13 [3,7,6,0,1,4,12,8,9,2] [] [] t207069 = true := by
  decide +kernel
def t207068 : CertTree := (.conflictDup 2 5 7 10)
theorem t207068_ok : checkTreeNode 11 72 13 [3,7,6,12,1,4,0,8,9,2] [] [] t207068 = true := by
  decide +kernel
def t207067 : CertTree := (.dual 3 [(1,p 0x1e39cc1ce5162106)] [])
theorem t207067_ok : checkTreeNode 11 72 13 [3,7,6,0,1,4,0,8,9,2] [12] [] t207067 = true := by
  decide +kernel
def t207066 : CertTree := (.branch false t219974 [(2,t219975),(6,t219976)])
theorem t207066_ok : checkTreeNode 11 72 13 [3,6,0,11,1,4,0,7,8,2] [] [] t207066 = true := by
  dsimp only [t207066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219974_ok,t219975_ok,t219976_ok]
  decide +kernel
def t207065 : CertTree := (.conflictDup 0 3 5 7)
theorem t207065_ok : checkTreeNode 11 72 13 [3,6,7,0,1,4,12,11,8,2] [] [] t207065 = true := by
  decide +kernel
def t207064 : CertTree := (.conflictDup 2 4 7 9)
theorem t207064_ok : checkTreeNode 11 72 13 [3,6,7,12,1,4,0,11,8,2] [] [] t207064 = true := by
  decide +kernel
def t207063 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207063_ok : checkTreeNode 11 72 13 [3,6,7,0,1,4,0,11,8,2] [12] [] t207063 = true := by
  decide +kernel
def t182560 : CertTree := (.conflictDup 5 7 7 10)
theorem t182560_ok : checkTreeNode 11 72 12 [3,9,10,0,1,4,11,7,6,2] [] [] t182560 = true := by
  decide +kernel
def t182559 : CertTree := (.conflictDup 0 2 3 5)
theorem t182559_ok : checkTreeNode 11 72 12 [3,9,10,11,1,4,0,7,6,2] [] [] t182559 = true := by
  decide +kernel
def t182558 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t182558_ok : checkTreeNode 11 72 12 [3,9,10,0,1,4,0,7,6,2] [11] [] t182558 = true := by
  decide +kernel
def t182557 : CertTree := (.advance 4 7 t207083)
theorem t182557_ok : checkTreeNode 11 72 12 [3,10,9,0,1,4,7,0,6,2] [] [] t182557 = true := by
  dsimp only [t182557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207083_ok]
  decide +kernel
def t182556 : CertTree := (.conflictDup 0 3 7 10)
theorem t182556_ok : checkTreeNode 11 72 12 [3,9,7,0,1,4,10,11,6,2] [] [] t182556 = true := by
  decide +kernel
def t182555 : CertTree := (.conflictDup 1 3 3 6)
theorem t182555_ok : checkTreeNode 11 72 12 [3,9,7,11,1,4,10,0,6,2] [] [] t182555 = true := by
  decide +kernel
def t182554 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t182554_ok : checkTreeNode 11 72 12 [3,9,7,0,1,4,10,0,6,2] [11] [] t182554 = true := by
  decide +kernel
def t182553 : CertTree := (.conflictDup 5 7 7 9)
theorem t182553_ok : checkTreeNode 11 72 12 [3,7,0,0,1,4,11,9,6,2] [] [] t182553 = true := by
  decide +kernel
def t182552 : CertTree := (.advance 3 5 t207082)
theorem t182552_ok : checkTreeNode 11 72 12 [3,7,0,11,1,4,0,9,6,2] [] [] t182552 = true := by
  dsimp only [t182552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207082_ok]
  decide +kernel
def t182551 : CertTree := (.branch false t207079 [(3,t207080),(6,t207081)])
theorem t182551_ok : checkTreeNode 11 72 12 [3,7,11,0,1,4,0,9,6,2] [] [] t182551 = true := by
  dsimp only [t182551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207079_ok,t207080_ok,t207081_ok]
  decide +kernel
def t182550 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t182550_ok : checkTreeNode 11 72 12 [3,7,0,0,1,4,0,9,6,2] [11] [] t182550 = true := by
  decide +kernel
def t182549 : CertTree := (.branch false t207076 [(2,t207077),(3,t207078)])
theorem t182549_ok : checkTreeNode 11 72 12 [3,7,0,0,1,4,9,11,6,2] [] [] t182549 = true := by
  dsimp only [t182549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207076_ok,t207077_ok,t207078_ok]
  decide +kernel
def t182548 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t182548_ok : checkTreeNode 11 72 12 [3,7,0,11,1,4,9,0,6,2] [] [] t182548 = true := by
  decide +kernel
def t182547 : CertTree := (.branch false t207073 [(3,t207074),(7,t207075)])
theorem t182547_ok : checkTreeNode 11 72 12 [3,7,11,0,1,4,9,0,6,2] [] [] t182547 = true := by
  dsimp only [t182547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207073_ok,t207074_ok,t207075_ok]
  decide +kernel
def t182546 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182546_ok : checkTreeNode 11 72 12 [3,7,0,0,1,4,9,0,6,2] [11] [] t182546 = true := by
  decide +kernel
def t182545 : CertTree := (.conflictDup 0 3 7 10)
theorem t182545_ok : checkTreeNode 11 72 12 [3,7,9,0,1,4,0,11,6,2] [] [] t182545 = true := by
  decide +kernel
def t182544 : CertTree := (.conflictDup 1 3 4 7)
theorem t182544_ok : checkTreeNode 11 72 12 [3,7,9,0,1,4,11,0,6,2] [] [] t182544 = true := by
  decide +kernel
def t182543 : CertTree := (.conflictDup 1 3 3 6)
theorem t182543_ok : checkTreeNode 11 72 12 [3,7,9,11,1,4,0,0,6,2] [] [] t182543 = true := by
  decide +kernel
def t182542 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t182542_ok : checkTreeNode 11 72 12 [3,7,9,0,1,4,0,0,6,2] [11] [] t182542 = true := by
  decide +kernel
def t182541 : CertTree := (.branch false t207070 [(3,t207071),(6,t207072)])
theorem t182541_ok : checkTreeNode 11 72 12 [3,8,10,0,1,4,0,6,7,2] [] [] t182541 = true := by
  dsimp only [t182541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207070_ok,t207071_ok,t207072_ok]
  decide +kernel
def t182540 : CertTree := (.conflictDup 5 7 7 9)
theorem t182540_ok : checkTreeNode 11 72 12 [3,10,6,0,1,4,11,8,7,2] [] [] t182540 = true := by
  decide +kernel
def t182539 : CertTree := (.conflictDup 2 4 7 10)
theorem t182539_ok : checkTreeNode 11 72 12 [3,10,6,11,1,4,0,8,7,2] [] [] t182539 = true := by
  decide +kernel
def t182538 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t182538_ok : checkTreeNode 11 72 12 [3,10,6,0,1,4,0,8,7,2] [11] [] t182538 = true := by
  decide +kernel
def t182537 : CertTree := (.branch false t207067 [(3,t207068),(6,t207069)])
theorem t182537_ok : checkTreeNode 11 72 12 [3,7,6,0,1,4,0,8,9,2] [] [] t182537 = true := by
  dsimp only [t182537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207067_ok,t207068_ok,t207069_ok]
  decide +kernel
def t182536 : CertTree := (.conflictDup 5 7 7 9)
theorem t182536_ok : checkTreeNode 11 72 12 [3,6,0,0,1,4,11,7,8,2] [] [] t182536 = true := by
  decide +kernel
def t182535 : CertTree := (.advance 3 5 t207066)
theorem t182535_ok : checkTreeNode 11 72 12 [3,6,0,11,1,4,0,7,8,2] [] [] t182535 = true := by
  dsimp only [t182535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207066_ok]
  decide +kernel
def t182534 : CertTree := (.conflictDup 1 3 7 10)
theorem t182534_ok : checkTreeNode 11 72 12 [3,6,11,0,1,4,0,7,8,2] [] [] t182534 = true := by
  decide +kernel
def t182533 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t182533_ok : checkTreeNode 11 72 12 [3,6,0,0,1,4,0,7,8,2] [11] [] t182533 = true := by
  decide +kernel
def t182532 : CertTree := (.branch false t207063 [(3,t207064),(6,t207065)])
theorem t182532_ok : checkTreeNode 11 72 12 [3,6,7,0,1,4,0,11,8,2] [] [] t182532 = true := by
  dsimp only [t182532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207063_ok,t207064_ok,t207065_ok]
  decide +kernel
def t182531 : CertTree := (.conflictDup 0 3 4 7)
theorem t182531_ok : checkTreeNode 11 72 12 [3,6,7,0,1,4,11,0,8,2] [] [] t182531 = true := by
  decide +kernel
def t182530 : CertTree := (.conflictDup 0 3 3 6)
theorem t182530_ok : checkTreeNode 11 72 12 [3,6,7,11,1,4,0,0,8,2] [] [] t182530 = true := by
  decide +kernel
def t182529 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t182529_ok : checkTreeNode 11 72 12 [3,6,7,0,1,4,0,0,8,2] [11] [] t182529 = true := by
  decide +kernel
def t182528 : CertTree := (.conflictDup 0 3 4 7)
theorem t182528_ok : checkTreeNode 11 72 12 [3,6,7,0,1,4,11,8,10,2] [] [] t182528 = true := by
  decide +kernel
def t182527 : CertTree := (.conflictDup 3 5 8 10)
theorem t182527_ok : checkTreeNode 11 72 12 [3,6,7,11,1,4,0,8,10,2] [] [] t182527 = true := by
  decide +kernel
def t182526 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t182526_ok : checkTreeNode 11 72 12 [3,6,7,0,1,4,0,8,10,2] [11] [] t182526 = true := by
  decide +kernel
def t182525 : CertTree := (.conflictDup 1 3 8 10)
theorem t182525_ok : checkTreeNode 11 72 12 [3,6,7,0,1,4,10,8,11,2] [] [] t182525 = true := by
  decide +kernel
def t182524 : CertTree := (.conflictDup 2 4 6 8)
theorem t182524_ok : checkTreeNode 11 72 12 [3,6,7,11,1,4,10,8,0,2] [] [] t182524 = true := by
  decide +kernel
def t182523 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t182523_ok : checkTreeNode 11 72 12 [3,6,7,0,1,4,10,8,0,2] [11] [] t182523 = true := by
  decide +kernel
def t149506 : CertTree := (.conflictDup 4 7 7 10)
theorem t149506_ok : checkTreeNode 11 72 11 [3,0,9,0,1,4,10,7,6,2] [] [] t149506 = true := by
  decide +kernel
def t149505 : CertTree := (.conflictDup 3 6 7 10)
theorem t149505_ok : checkTreeNode 11 72 11 [3,0,9,10,1,4,0,7,6,2] [] [] t149505 = true := by
  decide +kernel
def t149504 : CertTree := (.conflictDup 0 2 7 9)
theorem t149504_ok : checkTreeNode 11 72 11 [3,10,9,0,1,4,0,7,6,2] [] [] t149504 = true := by
  decide +kernel
def t149503 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t149503_ok : checkTreeNode 11 72 11 [3,0,9,0,1,4,0,7,6,2] [10] [] t149503 = true := by
  decide +kernel
def t149502 : CertTree := (.conflictDup 4 7 7 10)
theorem t149502_ok : checkTreeNode 11 72 11 [3,9,0,0,1,4,10,7,6,2] [] [] t149502 = true := by
  decide +kernel
def t149501 : CertTree := (.conflictDup 3 6 7 10)
theorem t149501_ok : checkTreeNode 11 72 11 [3,9,0,10,1,4,0,7,6,2] [] [] t149501 = true := by
  decide +kernel
def t149500 : CertTree := (.branch false t182558 [(3,t182559),(6,t182560)])
theorem t149500_ok : checkTreeNode 11 72 11 [3,9,10,0,1,4,0,7,6,2] [] [] t149500 = true := by
  dsimp only [t149500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182558_ok,t182559_ok,t182560_ok]
  decide +kernel
def t149499 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t149499_ok : checkTreeNode 11 72 11 [3,9,0,0,1,4,0,7,6,2] [10] [] t149499 = true := by
  decide +kernel
def t149498 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149498_ok : checkTreeNode 11 72 11 [3,0,9,0,1,4,7,10,6,2] [] [] t149498 = true := by
  decide +kernel
def t149497 : CertTree := (.conflictDup 3 5 5 7)
theorem t149497_ok : checkTreeNode 11 72 11 [3,0,9,10,1,4,7,0,6,2] [] [] t149497 = true := by
  decide +kernel
def t149496 : CertTree := (.advance 5 7 t182557)
theorem t149496_ok : checkTreeNode 11 72 11 [3,10,9,0,1,4,7,0,6,2] [] [] t149496 = true := by
  dsimp only [t149496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182557_ok]
  decide +kernel
def t149495 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149495_ok : checkTreeNode 11 72 11 [3,0,9,0,1,4,7,0,6,2] [10] [] t149495 = true := by
  decide +kernel
def t149494 : CertTree := (.conflictDup 4 7 7 9)
theorem t149494_ok : checkTreeNode 11 72 11 [3,0,7,0,1,4,10,9,6,2] [] [] t149494 = true := by
  decide +kernel
def t149493 : CertTree := (.conflictDup 2 4 7 10)
theorem t149493_ok : checkTreeNode 11 72 11 [3,0,7,10,1,4,0,9,6,2] [] [] t149493 = true := by
  decide +kernel
def t149492 : CertTree := (.conflictDup 1 3 7 10)
theorem t149492_ok : checkTreeNode 11 72 11 [3,10,7,0,1,4,0,9,6,2] [] [] t149492 = true := by
  decide +kernel
def t149491 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t149491_ok : checkTreeNode 11 72 11 [3,0,7,0,1,4,0,9,6,2] [10] [] t149491 = true := by
  decide +kernel
def t149490 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t149490_ok : checkTreeNode 11 72 11 [3,0,7,0,1,4,9,10,6,2] [] [] t149490 = true := by
  decide +kernel
def t149489 : CertTree := (.dual 9996 [(714,p 0xa94838a418520a25041a3082),(715,p 0x1084)] [])
theorem t149489_ok : checkTreeNode 11 72 11 [3,0,7,10,1,4,9,0,6,2] [] [] t149489 = true := by
  decide +kernel
def t149488 : CertTree := (.conflictDup 0 2 5 7)
theorem t149488_ok : checkTreeNode 11 72 11 [3,10,7,0,1,4,9,0,6,2] [] [] t149488 = true := by
  decide +kernel
def t149487 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149487_ok : checkTreeNode 11 72 11 [3,0,7,0,1,4,9,0,6,2] [10] [] t149487 = true := by
  decide +kernel
def t149486 : CertTree := (.conflictDup 1 3 7 9)
theorem t149486_ok : checkTreeNode 11 72 11 [3,9,7,0,1,4,0,10,6,2] [] [] t149486 = true := by
  decide +kernel
def t149485 : CertTree := (.branch false t182554 [(3,t182555),(7,t182556)])
theorem t149485_ok : checkTreeNode 11 72 11 [3,9,7,0,1,4,10,0,6,2] [] [] t149485 = true := by
  dsimp only [t149485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182554_ok,t182555_ok,t182556_ok]
  decide +kernel
def t149484 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t149484_ok : checkTreeNode 11 72 11 [3,9,7,10,1,4,0,0,6,2] [] [] t149484 = true := by
  decide +kernel
def t149483 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t149483_ok : checkTreeNode 11 72 11 [3,9,7,0,1,4,0,0,6,2] [10] [] t149483 = true := by
  decide +kernel
def t149482 : CertTree := (.branch false t182550 [(2,t182551),(3,t182552),(6,t182553)])
theorem t149482_ok : checkTreeNode 11 72 11 [3,7,0,0,1,4,0,9,6,2] [] [] t149482 = true := by
  dsimp only [t149482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182550_ok,t182551_ok,t182552_ok,t182553_ok]
  decide +kernel
def t149481 : CertTree := (.branch false t182546 [(2,t182547),(3,t182548),(7,t182549)])
theorem t149481_ok : checkTreeNode 11 72 11 [3,7,0,0,1,4,9,0,6,2] [] [] t149481 = true := by
  dsimp only [t149481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182546_ok,t182547_ok,t182548_ok,t182549_ok]
  decide +kernel
def t149480 : CertTree := (.branch false t182542 [(3,t182543),(6,t182544),(7,t182545)])
theorem t149480_ok : checkTreeNode 11 72 11 [3,7,9,0,1,4,0,0,6,2] [] [] t149480 = true := by
  dsimp only [t149480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182542_ok,t182543_ok,t182544_ok,t182545_ok]
  decide +kernel
def t149479 : CertTree := (.conflictDup 4 7 7 10)
theorem t149479_ok : checkTreeNode 11 72 11 [3,0,8,0,1,4,10,6,7,2] [] [] t149479 = true := by
  decide +kernel
def t149478 : CertTree := (.conflictDup 3 6 7 10)
theorem t149478_ok : checkTreeNode 11 72 11 [3,0,8,10,1,4,0,6,7,2] [] [] t149478 = true := by
  decide +kernel
def t149477 : CertTree := (.conflictDup 0 2 7 9)
theorem t149477_ok : checkTreeNode 11 72 11 [3,10,8,0,1,4,0,6,7,2] [] [] t149477 = true := by
  decide +kernel
def t149476 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t149476_ok : checkTreeNode 11 72 11 [3,0,8,0,1,4,0,6,7,2] [10] [] t149476 = true := by
  decide +kernel
def t149475 : CertTree := (.conflictDup 4 7 7 10)
theorem t149475_ok : checkTreeNode 11 72 11 [3,8,0,0,1,4,10,6,7,2] [] [] t149475 = true := by
  decide +kernel
def t149474 : CertTree := (.conflictDup 3 6 7 10)
theorem t149474_ok : checkTreeNode 11 72 11 [3,8,0,10,1,4,0,6,7,2] [] [] t149474 = true := by
  decide +kernel
def t149473 : CertTree := (.advance 0 2 t182541)
theorem t149473_ok : checkTreeNode 11 72 11 [3,8,10,0,1,4,0,6,7,2] [] [] t149473 = true := by
  dsimp only [t149473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182541_ok]
  decide +kernel
def t149472 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t149472_ok : checkTreeNode 11 72 11 [3,8,0,0,1,4,0,6,7,2] [10] [] t149472 = true := by
  decide +kernel
def t149471 : CertTree := (.conflictDup 4 7 7 9)
theorem t149471_ok : checkTreeNode 11 72 11 [3,0,6,0,1,4,10,8,7,2] [] [] t149471 = true := by
  decide +kernel
def t149470 : CertTree := (.conflictDup 2 5 7 10)
theorem t149470_ok : checkTreeNode 11 72 11 [3,0,6,10,1,4,0,8,7,2] [] [] t149470 = true := by
  decide +kernel
def t149469 : CertTree := (.branch false t182538 [(3,t182539),(6,t182540)])
theorem t149469_ok : checkTreeNode 11 72 11 [3,10,6,0,1,4,0,8,7,2] [] [] t149469 = true := by
  dsimp only [t149469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182538_ok,t182539_ok,t182540_ok]
  decide +kernel
def t149468 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t149468_ok : checkTreeNode 11 72 11 [3,0,6,0,1,4,0,8,7,2] [10] [] t149468 = true := by
  decide +kernel
def t149467 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149467_ok : checkTreeNode 11 72 11 [3,0,6,0,1,4,8,10,7,2] [] [] t149467 = true := by
  decide +kernel
def t149466 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t149466_ok : checkTreeNode 11 72 11 [3,0,6,10,1,4,8,0,7,2] [] [] t149466 = true := by
  decide +kernel
def t149465 : CertTree := (.conflictDup 0 2 4 7)
theorem t149465_ok : checkTreeNode 11 72 11 [3,10,6,0,1,4,8,0,7,2] [] [] t149465 = true := by
  decide +kernel
def t149464 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149464_ok : checkTreeNode 11 72 11 [3,0,6,0,1,4,8,0,7,2] [10] [] t149464 = true := by
  decide +kernel
def t149463 : CertTree := (.conflictDup 0 3 7 9)
theorem t149463_ok : checkTreeNode 11 72 11 [3,8,6,0,1,4,0,10,7,2] [] [] t149463 = true := by
  decide +kernel
def t149462 : CertTree := (.conflictDup 1 3 5 7)
theorem t149462_ok : checkTreeNode 11 72 11 [3,8,6,0,1,4,10,0,7,2] [] [] t149462 = true := by
  decide +kernel
def t149461 : CertTree := (.conflictDup 0 2 3 5)
theorem t149461_ok : checkTreeNode 11 72 11 [3,8,6,10,1,4,0,0,7,2] [] [] t149461 = true := by
  decide +kernel
def t149460 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t149460_ok : checkTreeNode 11 72 11 [3,8,6,0,1,4,0,0,7,2] [10] [] t149460 = true := by
  decide +kernel
def t149459 : CertTree := (.advance 8 10 t182537)
theorem t149459_ok : checkTreeNode 11 72 11 [3,7,6,0,1,4,0,8,9,2] [] [] t149459 = true := by
  dsimp only [t149459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182537_ok]
  decide +kernel
def t149458 : CertTree := (.branch false t182533 [(2,t182534),(3,t182535),(6,t182536)])
theorem t149458_ok : checkTreeNode 11 72 11 [3,6,0,0,1,4,0,7,8,2] [] [] t149458 = true := by
  dsimp only [t149458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182533_ok,t182534_ok,t182535_ok,t182536_ok]
  decide +kernel
def t149457 : CertTree := (.conflictDup 0 3 7 9)
theorem t149457_ok : checkTreeNode 11 72 11 [3,6,8,0,1,4,0,7,10,2] [] [] t149457 = true := by
  decide +kernel
def t149456 : CertTree := (.conflictDup 0 3 6 8)
theorem t149456_ok : checkTreeNode 11 72 11 [3,6,8,0,1,4,10,7,0,2] [] [] t149456 = true := by
  decide +kernel
def t149455 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t149455_ok : checkTreeNode 11 72 11 [3,6,8,10,1,4,0,7,0,2] [] [] t149455 = true := by
  decide +kernel
def t149454 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t149454_ok : checkTreeNode 11 72 11 [3,6,8,0,1,4,0,7,0,2] [10] [] t149454 = true := by
  decide +kernel
def t149453 : CertTree := (.branch false t182529 [(3,t182530),(6,t182531),(7,t182532)])
theorem t149453_ok : checkTreeNode 11 72 11 [3,6,7,0,1,4,0,0,8,2] [] [] t149453 = true := by
  dsimp only [t149453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182529_ok,t182530_ok,t182531_ok,t182532_ok]
  decide +kernel
def t149452 : CertTree := (.branch false t182526 [(3,t182527),(6,t182528)])
theorem t149452_ok : checkTreeNode 11 72 11 [3,6,7,0,1,4,0,8,10,2] [] [] t149452 = true := by
  dsimp only [t149452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182526_ok,t182527_ok,t182528_ok]
  decide +kernel
def t149451 : CertTree := (.branch false t182523 [(3,t182524),(8,t182525)])
theorem t149451_ok : checkTreeNode 11 72 11 [3,6,7,0,1,4,10,8,0,2] [] [] t149451 = true := by
  dsimp only [t149451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182523_ok,t182524_ok,t182525_ok]
  decide +kernel
def t149450 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t149450_ok : checkTreeNode 11 72 11 [3,6,7,10,1,4,0,8,0,2] [] [] t149450 = true := by
  decide +kernel
def t149449 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t149449_ok : checkTreeNode 11 72 11 [3,6,7,0,1,4,0,8,0,2] [10] [] t149449 = true := by
  decide +kernel
def t110317 : CertTree := (.conflictDup 5 7 7 9)
theorem t110317_ok : checkTreeNode 11 72 10 [3,0,0,0,1,4,9,7,6,2] [] [] t110317 = true := by
  decide +kernel
def t110316 : CertTree := (.dual 20 [(1,p 0x1528e614728839079a3082),(5,p 0x739c38a1082)] [])
theorem t110316_ok : checkTreeNode 11 72 10 [3,0,0,9,1,4,0,7,6,2] [] [] t110316 = true := by
  decide +kernel
def t110315 : CertTree := (.branch false t149503 [(1,t149504),(3,t149505),(6,t149506)])
theorem t110315_ok : checkTreeNode 11 72 10 [3,0,9,0,1,4,0,7,6,2] [] [] t110315 = true := by
  dsimp only [t110315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149503_ok,t149504_ok,t149505_ok,t149506_ok]
  decide +kernel
def t110314 : CertTree := (.branch false t149499 [(2,t149500),(3,t149501),(6,t149502)])
theorem t110314_ok : checkTreeNode 11 72 10 [3,9,0,0,1,4,0,7,6,2] [] [] t110314 = true := by
  dsimp only [t110314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149499_ok,t149500_ok,t149501_ok,t149502_ok]
  decide +kernel
def t110313 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t110313_ok : checkTreeNode 11 72 10 [3,0,0,0,1,4,0,7,6,2] [9] [] t110313 = true := by
  decide +kernel
def t110312 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t110312_ok : checkTreeNode 11 72 10 [3,0,0,0,1,4,7,9,6,2] [] [] t110312 = true := by
  decide +kernel
def t110311 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t110311_ok : checkTreeNode 11 72 10 [3,0,0,9,1,4,7,0,6,2] [] [] t110311 = true := by
  decide +kernel
def t110310 : CertTree := (.branch false t149495 [(1,t149496),(3,t149497),(7,t149498)])
theorem t110310_ok : checkTreeNode 11 72 10 [3,0,9,0,1,4,7,0,6,2] [] [] t110310 = true := by
  dsimp only [t110310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149495_ok,t149496_ok,t149497_ok,t149498_ok]
  decide +kernel
def t110309 : CertTree := (.conflictDup 0 2 4 7)
theorem t110309_ok : checkTreeNode 11 72 10 [3,9,0,0,1,4,7,0,6,2] [] [] t110309 = true := by
  decide +kernel
def t110308 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t110308_ok : checkTreeNode 11 72 10 [3,0,0,0,1,4,7,0,6,2] [9] [] t110308 = true := by
  decide +kernel
def t110307 : CertTree := (.branch false t149491 [(1,t149492),(3,t149493),(6,t149494)])
theorem t110307_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,0,9,6,2] [] [] t110307 = true := by
  dsimp only [t110307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149491_ok,t149492_ok,t149493_ok,t149494_ok]
  decide +kernel
def t110306 : CertTree := (.branch false t149487 [(1,t149488),(3,t149489),(7,t149490)])
theorem t110306_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,9,0,6,2] [] [] t110306 = true := by
  dsimp only [t110306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149487_ok,t149488_ok,t149489_ok,t149490_ok]
  decide +kernel
def t110305 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t110305_ok : checkTreeNode 11 72 10 [3,0,7,9,1,4,0,0,6,2] [] [] t110305 = true := by
  decide +kernel
def t110304 : CertTree := (.branch false t149483 [(3,t149484),(6,t149485),(7,t149486)])
theorem t110304_ok : checkTreeNode 11 72 10 [3,9,7,0,1,4,0,0,6,2] [] [] t110304 = true := by
  dsimp only [t110304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149483_ok,t149484_ok,t149485_ok,t149486_ok]
  decide +kernel
def t110303 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t110303_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,0,0,6,2] [9] [] t110303 = true := by
  decide +kernel
def t110302 : CertTree := (.advance 0 2 t149482)
theorem t110302_ok : checkTreeNode 11 72 10 [3,7,0,0,1,4,0,9,6,2] [] [] t110302 = true := by
  dsimp only [t110302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149482_ok]
  decide +kernel
def t110301 : CertTree := (.advance 0 2 t149481)
theorem t110301_ok : checkTreeNode 11 72 10 [3,7,0,0,1,4,9,0,6,2] [] [] t110301 = true := by
  dsimp only [t110301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149481_ok]
  decide +kernel
def t110300 : CertTree := (.conflictDup 0 2 3 5)
theorem t110300_ok : checkTreeNode 11 72 10 [3,7,0,9,1,4,0,0,6,2] [] [] t110300 = true := by
  decide +kernel
def t110299 : CertTree := (.advance 0 2 t149480)
theorem t110299_ok : checkTreeNode 11 72 10 [3,7,9,0,1,4,0,0,6,2] [] [] t110299 = true := by
  dsimp only [t110299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149480_ok]
  decide +kernel
def t110298 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t110298_ok : checkTreeNode 11 72 10 [3,7,0,0,1,4,0,0,6,2] [9] [] t110298 = true := by
  decide +kernel
def t110297 : CertTree := (.branch false t149476 [(1,t149477),(3,t149478),(6,t149479)])
theorem t110297_ok : checkTreeNode 11 72 10 [3,0,8,0,1,4,0,6,7,2] [] [] t110297 = true := by
  dsimp only [t110297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149476_ok,t149477_ok,t149478_ok,t149479_ok]
  decide +kernel
def t110296 : CertTree := (.branch false t149472 [(2,t149473),(3,t149474),(6,t149475)])
theorem t110296_ok : checkTreeNode 11 72 10 [3,8,0,0,1,4,0,6,7,2] [] [] t110296 = true := by
  dsimp only [t110296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149472_ok,t149473_ok,t149474_ok,t149475_ok]
  decide +kernel
def t110295 : CertTree := (.conflictDup 4 7 7 9)
theorem t110295_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,9,6,8,2] [] [] t110295 = true := by
  decide +kernel
def t110294 : CertTree := (.conflictDup 3 5 8 10)
theorem t110294_ok : checkTreeNode 11 72 10 [3,0,7,9,1,4,0,6,8,2] [] [] t110294 = true := by
  decide +kernel
def t110293 : CertTree := (.conflictDup 1 3 7 10)
theorem t110293_ok : checkTreeNode 11 72 10 [3,9,7,0,1,4,0,6,8,2] [] [] t110293 = true := by
  decide +kernel
def t110292 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110292_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,0,6,8,2] [9] [] t110292 = true := by
  decide +kernel
def t110291 : CertTree := (.conflictDup 0 2 8 10)
theorem t110291_ok : checkTreeNode 11 72 10 [3,8,7,0,1,4,0,6,9,2] [] [] t110291 = true := by
  decide +kernel
def t110290 : CertTree := (.conflictDup 1 3 6 8)
theorem t110290_ok : checkTreeNode 11 72 10 [3,8,7,0,1,4,9,6,0,2] [] [] t110290 = true := by
  decide +kernel
def t110289 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t110289_ok : checkTreeNode 11 72 10 [3,8,7,9,1,4,0,6,0,2] [] [] t110289 = true := by
  decide +kernel
def t110288 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110288_ok : checkTreeNode 11 72 10 [3,8,7,0,1,4,0,6,0,2] [9] [] t110288 = true := by
  decide +kernel
def t110287 : CertTree := (.conflictDup 1 3 7 9)
theorem t110287_ok : checkTreeNode 11 72 10 [3,7,8,0,1,4,0,6,9,2] [] [] t110287 = true := by
  decide +kernel
def t110286 : CertTree := (.conflictDup 1 3 6 8)
theorem t110286_ok : checkTreeNode 11 72 10 [3,7,8,0,1,4,9,6,0,2] [] [] t110286 = true := by
  decide +kernel
def t110285 : CertTree := (.conflictDup 0 2 3 5)
theorem t110285_ok : checkTreeNode 11 72 10 [3,7,8,9,1,4,0,6,0,2] [] [] t110285 = true := by
  decide +kernel
def t110284 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t110284_ok : checkTreeNode 11 72 10 [3,7,8,0,1,4,0,6,0,2] [9] [] t110284 = true := by
  decide +kernel
def t110283 : CertTree := (.branch false t149468 [(1,t149469),(3,t149470),(6,t149471)])
theorem t110283_ok : checkTreeNode 11 72 10 [3,0,6,0,1,4,0,8,7,2] [] [] t110283 = true := by
  dsimp only [t110283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149468_ok,t149469_ok,t149470_ok,t149471_ok]
  decide +kernel
def t110282 : CertTree := (.branch false t149464 [(1,t149465),(3,t149466),(7,t149467)])
theorem t110282_ok : checkTreeNode 11 72 10 [3,0,6,0,1,4,8,0,7,2] [] [] t110282 = true := by
  dsimp only [t110282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149464_ok,t149465_ok,t149466_ok,t149467_ok]
  decide +kernel
def t110281 : CertTree := (.branch false t149460 [(3,t149461),(6,t149462),(7,t149463)])
theorem t110281_ok : checkTreeNode 11 72 10 [3,8,6,0,1,4,0,0,7,2] [] [] t110281 = true := by
  dsimp only [t110281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149460_ok,t149461_ok,t149462_ok,t149463_ok]
  decide +kernel
def t110280 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t110280_ok : checkTreeNode 11 72 10 [3,0,6,0,1,4,9,7,8,2] [] [] t110280 = true := by
  decide +kernel
def t110279 : CertTree := (.conflictDup 3 5 8 10)
theorem t110279_ok : checkTreeNode 11 72 10 [3,0,6,9,1,4,0,7,8,2] [] [] t110279 = true := by
  decide +kernel
def t110278 : CertTree := (.conflictDup 1 3 7 9)
theorem t110278_ok : checkTreeNode 11 72 10 [3,9,6,0,1,4,0,7,8,2] [] [] t110278 = true := by
  decide +kernel
def t110277 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110277_ok : checkTreeNode 11 72 10 [3,0,6,0,1,4,0,7,8,2] [9] [] t110277 = true := by
  decide +kernel
def t110276 : CertTree := (.conflictDup 0 2 8 10)
theorem t110276_ok : checkTreeNode 11 72 10 [3,8,6,0,1,4,0,7,9,2] [] [] t110276 = true := by
  decide +kernel
def t110275 : CertTree := (.conflictDup 1 3 4 7)
theorem t110275_ok : checkTreeNode 11 72 10 [3,8,6,0,1,4,9,7,0,2] [] [] t110275 = true := by
  decide +kernel
def t110274 : CertTree := (.conflictDup 1 3 3 6)
theorem t110274_ok : checkTreeNode 11 72 10 [3,8,6,9,1,4,0,7,0,2] [] [] t110274 = true := by
  decide +kernel
def t110273 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110273_ok : checkTreeNode 11 72 10 [3,8,6,0,1,4,0,7,0,2] [9] [] t110273 = true := by
  decide +kernel
def t110272 : CertTree := (.advance 0 2 t149459)
theorem t110272_ok : checkTreeNode 11 72 10 [3,7,6,0,1,4,0,8,9,2] [] [] t110272 = true := by
  dsimp only [t110272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149459_ok]
  decide +kernel
def t110271 : CertTree := (.conflictDup 1 3 5 7)
theorem t110271_ok : checkTreeNode 11 72 10 [3,7,6,0,1,4,9,8,0,2] [] [] t110271 = true := by
  decide +kernel
def t110270 : CertTree := (.conflictDup 0 2 3 5)
theorem t110270_ok : checkTreeNode 11 72 10 [3,7,6,9,1,4,0,8,0,2] [] [] t110270 = true := by
  decide +kernel
def t110269 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110269_ok : checkTreeNode 11 72 10 [3,7,6,0,1,4,0,8,0,2] [9] [] t110269 = true := by
  decide +kernel
def t110268 : CertTree := (.advance 8 10 t149458)
theorem t110268_ok : checkTreeNode 11 72 10 [3,6,0,0,1,4,0,7,8,2] [] [] t110268 = true := by
  dsimp only [t110268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149458_ok]
  decide +kernel
def t110267 : CertTree := (.branch false t149454 [(3,t149455),(6,t149456),(8,t149457)])
theorem t110267_ok : checkTreeNode 11 72 10 [3,6,8,0,1,4,0,7,0,2] [] [] t110267 = true := by
  dsimp only [t110267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149454_ok,t149455_ok,t149456_ok,t149457_ok]
  decide +kernel
def t110266 : CertTree := (.advance 8 10 t149453)
theorem t110266_ok : checkTreeNode 11 72 10 [3,6,7,0,1,4,0,0,8,2] [] [] t110266 = true := by
  dsimp only [t110266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149453_ok]
  decide +kernel
def t110265 : CertTree := (.branch false t149449 [(3,t149450),(6,t149451),(8,t149452)])
theorem t110265_ok : checkTreeNode 11 72 10 [3,6,7,0,1,4,0,8,0,2] [] [] t110265 = true := by
  dsimp only [t110265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149449_ok,t149450_ok,t149451_ok,t149452_ok]
  decide +kernel
def t70636 : CertTree := (.branch false t110313 [(1,t110314),(2,t110315),(3,t110316),(6,t110317)])
theorem t70636_ok : checkTreeNode 11 72 9 [3,0,0,0,1,4,0,7,6,2] [] [] t70636 = true := by
  dsimp only [t70636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110313_ok,t110314_ok,t110315_ok,t110316_ok,t110317_ok]
  decide +kernel
def t70635 : CertTree := (.branch false t110308 [(1,t110309),(2,t110310),(3,t110311),(7,t110312)])
theorem t70635_ok : checkTreeNode 11 72 9 [3,0,0,0,1,4,7,0,6,2] [] [] t70635 = true := by
  dsimp only [t70635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110308_ok,t110309_ok,t110310_ok,t110311_ok,t110312_ok]
  decide +kernel
def t70634 : CertTree := (.branch false t110303 [(1,t110304),(3,t110305),(6,t110306),(7,t110307)])
theorem t70634_ok : checkTreeNode 11 72 9 [3,0,7,0,1,4,0,0,6,2] [] [] t70634 = true := by
  dsimp only [t70634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110303_ok,t110304_ok,t110305_ok,t110306_ok,t110307_ok]
  decide +kernel
def t70633 : CertTree := (.branch false t110298 [(2,t110299),(3,t110300),(6,t110301),(7,t110302)])
theorem t70633_ok : checkTreeNode 11 72 9 [3,7,0,0,1,4,0,0,6,2] [] [] t70633 = true := by
  dsimp only [t70633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110298_ok,t110299_ok,t110300_ok,t110301_ok,t110302_ok]
  decide +kernel
def t70632 : CertTree := (.conflictDup 4 7 7 9)
theorem t70632_ok : checkTreeNode 11 72 9 [3,0,0,0,1,4,8,6,7,2] [] [] t70632 = true := by
  decide +kernel
def t70631 : CertTree := (.conflictDup 3 5 8 10)
theorem t70631_ok : checkTreeNode 11 72 9 [3,0,0,8,1,4,0,6,7,2] [] [] t70631 = true := by
  decide +kernel
def t70630 : CertTree := (.advance 8 10 t110297)
theorem t70630_ok : checkTreeNode 11 72 9 [3,0,8,0,1,4,0,6,7,2] [] [] t70630 = true := by
  dsimp only [t70630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110297_ok]
  decide +kernel
def t70629 : CertTree := (.advance 8 10 t110296)
theorem t70629_ok : checkTreeNode 11 72 9 [3,8,0,0,1,4,0,6,7,2] [] [] t70629 = true := by
  dsimp only [t70629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110296_ok]
  decide +kernel
def t70628 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t70628_ok : checkTreeNode 11 72 9 [3,0,0,0,1,4,0,6,7,2] [8] [] t70628 = true := by
  decide +kernel
def t70627 : CertTree := (.branch false t110292 [(1,t110293),(3,t110294),(6,t110295)])
theorem t70627_ok : checkTreeNode 11 72 9 [3,0,7,0,1,4,0,6,8,2] [] [] t70627 = true := by
  dsimp only [t70627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110292_ok,t110293_ok,t110294_ok,t110295_ok]
  decide +kernel
def t70626 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70626_ok : checkTreeNode 11 72 9 [3,0,7,0,1,4,8,6,0,2] [] [] t70626 = true := by
  decide +kernel
def t70625 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t70625_ok : checkTreeNode 11 72 9 [3,0,7,8,1,4,0,6,0,2] [] [] t70625 = true := by
  decide +kernel
def t70624 : CertTree := (.branch false t110288 [(3,t110289),(6,t110290),(8,t110291)])
theorem t70624_ok : checkTreeNode 11 72 9 [3,8,7,0,1,4,0,6,0,2] [] [] t70624 = true := by
  dsimp only [t70624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110288_ok,t110289_ok,t110290_ok,t110291_ok]
  decide +kernel
def t70623 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70623_ok : checkTreeNode 11 72 9 [3,0,7,0,1,4,0,6,0,2] [8] [] t70623 = true := by
  decide +kernel
def t70622 : CertTree := (.conflictDup 0 2 8 10)
theorem t70622_ok : checkTreeNode 11 72 9 [3,7,0,0,1,4,0,6,8,2] [] [] t70622 = true := by
  decide +kernel
def t70621 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t70621_ok : checkTreeNode 11 72 9 [3,7,0,0,1,4,8,6,0,2] [] [] t70621 = true := by
  decide +kernel
def t70620 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t70620_ok : checkTreeNode 11 72 9 [3,7,0,8,1,4,0,6,0,2] [] [] t70620 = true := by
  decide +kernel
def t70619 : CertTree := (.branch false t110284 [(3,t110285),(6,t110286),(8,t110287)])
theorem t70619_ok : checkTreeNode 11 72 9 [3,7,8,0,1,4,0,6,0,2] [] [] t70619 = true := by
  dsimp only [t70619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110284_ok,t110285_ok,t110286_ok,t110287_ok]
  decide +kernel
def t70618 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t70618_ok : checkTreeNode 11 72 9 [3,7,0,0,1,4,0,6,0,2] [8] [] t70618 = true := by
  decide +kernel
def t70617 : CertTree := (.advance 8 10 t110283)
theorem t70617_ok : checkTreeNode 11 72 9 [3,0,6,0,1,4,0,8,7,2] [] [] t70617 = true := by
  dsimp only [t70617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110283_ok]
  decide +kernel
def t70616 : CertTree := (.advance 8 10 t110282)
theorem t70616_ok : checkTreeNode 11 72 9 [3,0,6,0,1,4,8,0,7,2] [] [] t70616 = true := by
  dsimp only [t70616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110282_ok]
  decide +kernel
def t70615 : CertTree := (.conflictDup 3 5 8 10)
theorem t70615_ok : checkTreeNode 11 72 9 [3,0,6,8,1,4,0,0,7,2] [] [] t70615 = true := by
  decide +kernel
def t70614 : CertTree := (.advance 8 10 t110281)
theorem t70614_ok : checkTreeNode 11 72 9 [3,8,6,0,1,4,0,0,7,2] [] [] t70614 = true := by
  dsimp only [t70614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110281_ok]
  decide +kernel
def t70613 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t70613_ok : checkTreeNode 11 72 9 [3,0,6,0,1,4,0,0,7,2] [8] [] t70613 = true := by
  decide +kernel
def t70612 : CertTree := (.branch false t110277 [(1,t110278),(3,t110279),(6,t110280)])
theorem t70612_ok : checkTreeNode 11 72 9 [3,0,6,0,1,4,0,7,8,2] [] [] t70612 = true := by
  dsimp only [t70612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110277_ok,t110278_ok,t110279_ok,t110280_ok]
  decide +kernel
def t70611 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70611_ok : checkTreeNode 11 72 9 [3,0,6,0,1,4,8,7,0,2] [] [] t70611 = true := by
  decide +kernel
def t70610 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t70610_ok : checkTreeNode 11 72 9 [3,0,6,8,1,4,0,7,0,2] [] [] t70610 = true := by
  decide +kernel
def t70609 : CertTree := (.branch false t110273 [(3,t110274),(6,t110275),(8,t110276)])
theorem t70609_ok : checkTreeNode 11 72 9 [3,8,6,0,1,4,0,7,0,2] [] [] t70609 = true := by
  dsimp only [t70609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110273_ok,t110274_ok,t110275_ok,t110276_ok]
  decide +kernel
def t70608 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70608_ok : checkTreeNode 11 72 9 [3,0,6,0,1,4,0,7,0,2] [8] [] t70608 = true := by
  decide +kernel
def t70607 : CertTree := (.conflictDup 0 2 8 10)
theorem t70607_ok : checkTreeNode 11 72 9 [3,7,6,0,1,4,0,0,8,2] [] [] t70607 = true := by
  decide +kernel
def t70606 : CertTree := (.branch false t110269 [(3,t110270),(6,t110271),(8,t110272)])
theorem t70606_ok : checkTreeNode 11 72 9 [3,7,6,0,1,4,0,8,0,2] [] [] t70606 = true := by
  dsimp only [t70606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110269_ok,t110270_ok,t110271_ok,t110272_ok]
  decide +kernel
def t70605 : CertTree := (.conflictDup 1 3 4 7)
theorem t70605_ok : checkTreeNode 11 72 9 [3,7,6,0,1,4,8,0,0,2] [] [] t70605 = true := by
  decide +kernel
def t70604 : CertTree := (.conflictDup 1 3 3 6)
theorem t70604_ok : checkTreeNode 11 72 9 [3,7,6,8,1,4,0,0,0,2] [] [] t70604 = true := by
  decide +kernel
def t70603 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t70603_ok : checkTreeNode 11 72 9 [3,7,6,0,1,4,0,0,0,2] [8] [] t70603 = true := by
  decide +kernel
def t70602 : CertTree := (.advance 0 2 t110268)
theorem t70602_ok : checkTreeNode 11 72 9 [3,6,0,0,1,4,0,7,8,2] [] [] t70602 = true := by
  dsimp only [t70602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110268_ok]
  decide +kernel
def t70601 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t70601_ok : checkTreeNode 11 72 9 [3,6,0,0,1,4,8,7,0,2] [] [] t70601 = true := by
  decide +kernel
def t70600 : CertTree := (.conflictDup 0 2 3 5)
theorem t70600_ok : checkTreeNode 11 72 9 [3,6,0,8,1,4,0,7,0,2] [] [] t70600 = true := by
  decide +kernel
def t70599 : CertTree := (.advance 0 2 t110267)
theorem t70599_ok : checkTreeNode 11 72 9 [3,6,8,0,1,4,0,7,0,2] [] [] t70599 = true := by
  dsimp only [t70599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110267_ok]
  decide +kernel
def t70598 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t70598_ok : checkTreeNode 11 72 9 [3,6,0,0,1,4,0,7,0,2] [8] [] t70598 = true := by
  decide +kernel
def t70597 : CertTree := (.dual 2 [(1,p 0x21081618c6),(1,p 0x842018c6)] [])
theorem t70597_ok : checkTreeNode 11 72 9 [3,6,0,0,1,4,7,0,8,2] [] [] t70597 = true := by
  decide +kernel
def t70596 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t70596_ok : checkTreeNode 11 72 9 [3,6,0,0,1,4,7,8,0,2] [] [] t70596 = true := by
  decide +kernel
def t70595 : CertTree := (.conflictDup 0 2 3 5)
theorem t70595_ok : checkTreeNode 11 72 9 [3,6,0,8,1,4,7,0,0,2] [] [] t70595 = true := by
  decide +kernel
def t70594 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t70594_ok : checkTreeNode 11 72 9 [3,6,8,0,1,4,7,0,0,2] [] [] t70594 = true := by
  decide +kernel
def t70593 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t70593_ok : checkTreeNode 11 72 9 [3,6,0,0,1,4,7,0,0,2] [8] [] t70593 = true := by
  decide +kernel
def t70592 : CertTree := (.advance 0 2 t110266)
theorem t70592_ok : checkTreeNode 11 72 9 [3,6,7,0,1,4,0,0,8,2] [] [] t70592 = true := by
  dsimp only [t70592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110266_ok]
  decide +kernel
def t70591 : CertTree := (.advance 0 2 t110265)
theorem t70591_ok : checkTreeNode 11 72 9 [3,6,7,0,1,4,0,8,0,2] [] [] t70591 = true := by
  dsimp only [t70591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110265_ok]
  decide +kernel
def t70590 : CertTree := (.conflictDup 1 3 4 7)
theorem t70590_ok : checkTreeNode 11 72 9 [3,6,7,0,1,4,8,0,0,2] [] [] t70590 = true := by
  decide +kernel
def t70589 : CertTree := (.conflictDup 1 3 3 6)
theorem t70589_ok : checkTreeNode 11 72 9 [3,6,7,8,1,4,0,0,0,2] [] [] t70589 = true := by
  decide +kernel
def t70588 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t70588_ok : checkTreeNode 11 72 9 [3,6,7,0,1,4,0,0,0,2] [8] [] t70588 = true := by
  decide +kernel
def t38706 : CertTree := (.advance 8 10 t70636)
theorem t38706_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,0,7,6,2] [] [] t38706 = true := by
  dsimp only [t38706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70636_ok]
  decide +kernel
def t38705 : CertTree := (.advance 8 10 t70635)
theorem t38705_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,7,0,6,2] [] [] t38705 = true := by
  dsimp only [t38705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70635_ok]
  decide +kernel
def t38704 : CertTree := (.conflictDup 3 5 8 10)
theorem t38704_ok : checkTreeNode 11 72 8 [3,0,0,7,1,4,0,0,6,2] [] [] t38704 = true := by
  decide +kernel
def t38703 : CertTree := (.advance 8 10 t70634)
theorem t38703_ok : checkTreeNode 11 72 8 [3,0,7,0,1,4,0,0,6,2] [] [] t38703 = true := by
  dsimp only [t38703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70634_ok]
  decide +kernel
def t38702 : CertTree := (.advance 8 10 t70633)
theorem t38702_ok : checkTreeNode 11 72 8 [3,7,0,0,1,4,0,0,6,2] [] [] t38702 = true := by
  dsimp only [t38702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70633_ok]
  decide +kernel
def t38701 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t38701_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,0,0,6,2] [7] [] t38701 = true := by
  decide +kernel
def t38700 : CertTree := (.branch false t70628 [(1,t70629),(2,t70630),(3,t70631),(6,t70632)])
theorem t38700_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,0,6,7,2] [] [] t38700 = true := by
  dsimp only [t38700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70628_ok,t70629_ok,t70630_ok,t70631_ok,t70632_ok]
  decide +kernel
def t38699 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t38699_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,7,6,0,2] [] [] t38699 = true := by
  decide +kernel
def t38698 : CertTree := (.dual 5000 [(278,p 0xa94941528e614728839079a3082),(69,p 0xa94941524e612728839069a3082),(556,p 0x5494a038a1082)] [])
theorem t38698_ok : checkTreeNode 11 72 8 [3,0,0,7,1,4,0,6,0,2] [] [] t38698 = true := by
  decide +kernel
def t38697 : CertTree := (.branch false t70623 [(1,t70624),(3,t70625),(6,t70626),(8,t70627)])
theorem t38697_ok : checkTreeNode 11 72 8 [3,0,7,0,1,4,0,6,0,2] [] [] t38697 = true := by
  dsimp only [t38697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70623_ok,t70624_ok,t70625_ok,t70626_ok,t70627_ok]
  decide +kernel
def t38696 : CertTree := (.branch false t70618 [(2,t70619),(3,t70620),(6,t70621),(8,t70622)])
theorem t38696_ok : checkTreeNode 11 72 8 [3,7,0,0,1,4,0,6,0,2] [] [] t38696 = true := by
  dsimp only [t38696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70618_ok,t70619_ok,t70620_ok,t70621_ok,t70622_ok]
  decide +kernel
def t38695 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t38695_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,0,6,0,2] [7] [] t38695 = true := by
  decide +kernel
def t38694 : CertTree := (.branch false t70613 [(1,t70614),(3,t70615),(6,t70616),(7,t70617)])
theorem t38694_ok : checkTreeNode 11 72 8 [3,0,6,0,1,4,0,0,7,2] [] [] t38694 = true := by
  dsimp only [t38694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70613_ok,t70614_ok,t70615_ok,t70616_ok,t70617_ok]
  decide +kernel
def t38693 : CertTree := (.branch false t70608 [(1,t70609),(3,t70610),(6,t70611),(8,t70612)])
theorem t38693_ok : checkTreeNode 11 72 8 [3,0,6,0,1,4,0,7,0,2] [] [] t38693 = true := by
  dsimp only [t38693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70608_ok,t70609_ok,t70610_ok,t70611_ok,t70612_ok]
  decide +kernel
def t38692 : CertTree := (.dual 9998 [(714,p 0xaaa520e290614828f1c831a3082),(1429,p 0x1521080a1082)] [])
theorem t38692_ok : checkTreeNode 11 72 8 [3,0,6,0,1,4,7,0,0,2] [] [] t38692 = true := by
  decide +kernel
def t38691 : CertTree := (.dual 10000 [(714,p 0xaaaa94730a39439c81ce31a3082),(715,p 0x1525080e1882)] [])
theorem t38691_ok : checkTreeNode 11 72 8 [3,0,6,7,1,4,0,0,0,2] [] [] t38691 = true := by
  decide +kernel
def t38690 : CertTree := (.branch false t70603 [(3,t70604),(6,t70605),(7,t70606),(8,t70607)])
theorem t38690_ok : checkTreeNode 11 72 8 [3,7,6,0,1,4,0,0,0,2] [] [] t38690 = true := by
  dsimp only [t38690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70603_ok,t70604_ok,t70605_ok,t70606_ok,t70607_ok]
  decide +kernel
def t38689 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t38689_ok : checkTreeNode 11 72 8 [3,0,6,0,1,4,0,0,0,2] [7] [] t38689 = true := by
  decide +kernel
def t38688 : CertTree := (.conflictDup 0 2 8 10)
theorem t38688_ok : checkTreeNode 11 72 8 [3,6,0,0,1,4,0,0,7,2] [] [] t38688 = true := by
  decide +kernel
def t38687 : CertTree := (.branch false t70598 [(2,t70599),(3,t70600),(6,t70601),(8,t70602)])
theorem t38687_ok : checkTreeNode 11 72 8 [3,6,0,0,1,4,0,7,0,2] [] [] t38687 = true := by
  dsimp only [t38687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70598_ok,t70599_ok,t70600_ok,t70601_ok,t70602_ok]
  decide +kernel
def t38686 : CertTree := (.branch false t70593 [(2,t70594),(3,t70595),(7,t70596),(8,t70597)])
theorem t38686_ok : checkTreeNode 11 72 8 [3,6,0,0,1,4,7,0,0,2] [] [] t38686 = true := by
  dsimp only [t38686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70593_ok,t70594_ok,t70595_ok,t70596_ok,t70597_ok]
  decide +kernel
def t38685 : CertTree := (.dual 10000 [(769,p 0xaaaa90730839441c834618830c2),(385,p 0x1544739c20c6),(1923,p 0xaa239ce),(385,p 0x2a4210)] [])
theorem t38685_ok : checkTreeNode 11 72 8 [3,6,0,7,1,4,0,0,0,2] [] [] t38685 = true := by
  decide +kernel
def t38684 : CertTree := (.branch false t70588 [(3,t70589),(6,t70590),(7,t70591),(8,t70592)])
theorem t38684_ok : checkTreeNode 11 72 8 [3,6,7,0,1,4,0,0,0,2] [] [] t38684 = true := by
  dsimp only [t38684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70588_ok,t70589_ok,t70590_ok,t70591_ok,t70592_ok]
  decide +kernel
def t38683 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t38683_ok : checkTreeNode 11 72 8 [3,6,0,0,1,4,0,0,0,2] [7] [] t38683 = true := by
  decide +kernel
def t18567 : CertTree := (.branch false t38701 [(1,t38702),(2,t38703),(3,t38704),(6,t38705),(7,t38706)])
theorem t18567_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,0,0,6,2] [] [] t18567 = true := by
  dsimp only [t18567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38701_ok,t38702_ok,t38703_ok,t38704_ok,t38705_ok,t38706_ok]
  decide +kernel
def t18566 : CertTree := (.branch false t38695 [(1,t38696),(2,t38697),(3,t38698),(6,t38699),(8,t38700)])
theorem t18566_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,0,6,0,2] [] [] t18566 = true := by
  dsimp only [t18566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38695_ok,t38696_ok,t38697_ok,t38698_ok,t38699_ok,t38700_ok]
  decide +kernel
def t18565 : CertTree := (.dual 9999 [(650,p 0x1554a41c520c29052279a2882),(31,p 0x1554a41c520c29051e68e1882),(341,p 0x1521081638a1082),(836,p 0x54842038a1082),(835,p 0x94a438a1082)] [])
theorem t18565_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,6,0,0,2] [] [] t18565 = true := by
  decide +kernel
def t18564 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t18564_ok : checkTreeNode 11 72 7 [3,0,0,6,1,4,0,0,0,2] [] [] t18564 = true := by
  decide +kernel
def t18563 : CertTree := (.branch false t38689 [(1,t38690),(3,t38691),(6,t38692),(7,t38693),(8,t38694)])
theorem t18563_ok : checkTreeNode 11 72 7 [3,0,6,0,1,4,0,0,0,2] [] [] t18563 = true := by
  dsimp only [t18563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38689_ok,t38690_ok,t38691_ok,t38692_ok,t38693_ok,t38694_ok]
  decide +kernel
def t18562 : CertTree := (.branch false t38683 [(2,t38684),(3,t38685),(6,t38686),(7,t38687),(8,t38688)])
theorem t18562_ok : checkTreeNode 11 72 7 [3,6,0,0,1,4,0,0,0,2] [] [] t18562 = true := by
  dsimp only [t18562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38683_ok,t38684_ok,t38685_ok,t38686_ok,t38687_ok,t38688_ok]
  decide +kernel
def t18561 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t18561_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,0,0,0,2] [6] [] t18561 = true := by
  decide +kernel
def t6756 : CertTree := (.branch false t18561 [(1,t18562),(2,t18563),(3,t18564),(6,t18565),(7,t18566),(8,t18567)])
theorem t6756_ok : checkTreeNode 11 72 6 [3,0,0,0,1,4,0,0,0,2] [] [] t6756 = true := by
  dsimp only [t6756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18561_ok,t18562_ok,t18563_ok,t18564_ok,t18565_ok,t18566_ok,t18567_ok]
  decide +kernel
def t1929 : CertTree := (.advance 4 6 t6756)
theorem t1929_ok : checkTreeNode 11 72 5 [3,0,0,0,1,4,0,0,0,2] [] [] t1929 = true := by
  dsimp only [t1929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6756_ok]
  decide +kernel
end Pure11L72
