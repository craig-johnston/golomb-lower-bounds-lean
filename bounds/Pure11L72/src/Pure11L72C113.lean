import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221216 : CertTree := (.conflictDup 0 3 7 10)
theorem t221216_ok : checkTreeNode 11 72 15 [1,9,12,7,11,2,4,14,3,5] [] [] t221216 = true := by
  decide +kernel
def t221215 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221215_ok : checkTreeNode 11 72 15 [1,9,12,7,11,2,4,0,3,5] [14] [] t221215 = true := by
  decide +kernel
def t221214 : CertTree := (.conflictDup 0 3 6 8)
theorem t221214_ok : checkTreeNode 11 72 15 [1,11,9,13,4,2,14,7,3,5] [] [] t221214 = true := by
  decide +kernel
def t221213 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221213_ok : checkTreeNode 11 72 15 [1,11,9,13,4,2,0,7,3,5] [14] [] t221213 = true := by
  decide +kernel
def t221212 : CertTree := (.conflictDup 2 4 6 9)
theorem t221212_ok : checkTreeNode 11 72 15 [1,11,9,13,4,2,14,5,3,7] [] [] t221212 = true := by
  decide +kernel
def t221211 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221211_ok : checkTreeNode 11 72 15 [1,11,9,13,4,2,0,5,3,7] [14] [] t221211 = true := by
  decide +kernel
def t209724 : CertTree := (.branch false t221215 [(7,t221216)])
theorem t209724_ok : checkTreeNode 11 72 14 [1,9,12,7,11,2,4,0,3,5] [] [] t209724 = true := by
  dsimp only [t209724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221215_ok,t221216_ok]
  decide +kernel
def t209723 : CertTree := (.conflictDup 5 7 7 10)
theorem t209723_ok : checkTreeNode 11 72 14 [1,11,9,0,4,2,13,7,3,5] [] [] t209723 = true := by
  decide +kernel
def t209722 : CertTree := (.branch false t221213 [(6,t221214)])
theorem t209722_ok : checkTreeNode 11 72 14 [1,11,9,13,4,2,0,7,3,5] [] [] t209722 = true := by
  dsimp only [t209722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221213_ok,t221214_ok]
  decide +kernel
def t209721 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t209721_ok : checkTreeNode 11 72 14 [1,11,9,0,4,2,0,7,3,5] [13] [] t209721 = true := by
  decide +kernel
def t209720 : CertTree := (.conflictDup 5 7 7 10)
theorem t209720_ok : checkTreeNode 11 72 14 [1,11,9,0,4,2,13,5,3,7] [] [] t209720 = true := by
  decide +kernel
def t209719 : CertTree := (.branch false t221211 [(6,t221212)])
theorem t209719_ok : checkTreeNode 11 72 14 [1,11,9,13,4,2,0,5,3,7] [] [] t209719 = true := by
  dsimp only [t209719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221211_ok,t221212_ok]
  decide +kernel
def t209718 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209718_ok : checkTreeNode 11 72 14 [1,11,9,0,4,2,0,5,3,7] [13] [] t209718 = true := by
  decide +kernel
def t187484 : CertTree := (.conflictDup 0 3 7 10)
theorem t187484_ok : checkTreeNode 11 72 13 [1,10,9,7,0,2,4,12,3,5] [] [] t187484 = true := by
  decide +kernel
def t187483 : CertTree := (.conflictDup 1 3 3 5)
theorem t187483_ok : checkTreeNode 11 72 13 [1,10,9,7,12,2,4,0,3,5] [] [] t187483 = true := by
  decide +kernel
def t187482 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187482_ok : checkTreeNode 11 72 13 [1,10,9,7,0,2,4,0,3,5] [12] [] t187482 = true := by
  decide +kernel
def t187481 : CertTree := (.conflictDup 3 6 7 10)
theorem t187481_ok : checkTreeNode 11 72 13 [1,9,0,7,11,2,4,12,3,5] [] [] t187481 = true := by
  decide +kernel
def t187480 : CertTree := (.advance 4 6 t209724)
theorem t187480_ok : checkTreeNode 11 72 13 [1,9,12,7,11,2,4,0,3,5] [] [] t187480 = true := by
  dsimp only [t187480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209724_ok]
  decide +kernel
def t187479 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187479_ok : checkTreeNode 11 72 13 [1,9,0,7,11,2,4,0,3,5] [12] [] t187479 = true := by
  decide +kernel
def t187478 : CertTree := (.conflictDup 1 3 7 10)
theorem t187478_ok : checkTreeNode 11 72 13 [1,9,11,7,0,2,4,12,3,5] [] [] t187478 = true := by
  decide +kernel
def t187477 : CertTree := (.conflictDup 2 4 4 7)
theorem t187477_ok : checkTreeNode 11 72 13 [1,9,11,7,12,2,4,0,3,5] [] [] t187477 = true := by
  decide +kernel
def t187476 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187476_ok : checkTreeNode 11 72 13 [1,9,11,7,0,2,4,0,3,5] [12] [] t187476 = true := by
  decide +kernel
def t187475 : CertTree := (.conflictDup 4 7 7 9)
theorem t187475_ok : checkTreeNode 11 72 13 [1,0,7,10,9,2,4,12,3,5] [] [] t187475 = true := by
  decide +kernel
def t187474 : CertTree := (.conflictDup 1 3 3 5)
theorem t187474_ok : checkTreeNode 11 72 13 [1,12,7,10,9,2,4,0,3,5] [] [] t187474 = true := by
  decide +kernel
def t187473 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187473_ok : checkTreeNode 11 72 13 [1,0,7,10,9,2,4,0,3,5] [12] [] t187473 = true := by
  decide +kernel
def t187472 : CertTree := (.conflictDup 2 4 6 8)
theorem t187472_ok : checkTreeNode 11 72 13 [1,10,7,9,0,2,4,12,3,5] [] [] t187472 = true := by
  decide +kernel
def t187471 : CertTree := (.conflictDup 0 3 4 7)
theorem t187471_ok : checkTreeNode 11 72 13 [1,10,7,9,12,2,4,0,3,5] [] [] t187471 = true := by
  decide +kernel
def t187470 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187470_ok : checkTreeNode 11 72 13 [1,10,7,9,0,2,4,0,3,5] [12] [] t187470 = true := by
  decide +kernel
def t187469 : CertTree := (.conflictDup 1 3 6 8)
theorem t187469_ok : checkTreeNode 11 72 13 [1,9,7,11,0,2,4,12,3,5] [] [] t187469 = true := by
  decide +kernel
def t187468 : CertTree := (.conflictDup 2 4 4 7)
theorem t187468_ok : checkTreeNode 11 72 13 [1,9,7,11,12,2,4,0,3,5] [] [] t187468 = true := by
  decide +kernel
def t187467 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187467_ok : checkTreeNode 11 72 13 [1,9,7,11,0,2,4,0,3,5] [12] [] t187467 = true := by
  decide +kernel
def t187466 : CertTree := (.conflictDup 1 3 6 9)
theorem t187466_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,4,12,3,7] [] [] t187466 = true := by
  decide +kernel
def t187465 : CertTree := (.conflictDup 1 3 3 6)
theorem t187465_ok : checkTreeNode 11 72 13 [1,8,11,5,12,2,4,0,3,7] [] [] t187465 = true := by
  decide +kernel
def t187464 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t187464_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,4,0,3,7] [12] [] t187464 = true := by
  decide +kernel
def t187463 : CertTree := (.conflictDup 2 4 6 8)
theorem t187463_ok : checkTreeNode 11 72 13 [1,8,5,11,0,2,4,12,3,7] [] [] t187463 = true := by
  decide +kernel
def t187462 : CertTree := (.conflictDup 0 3 4 6)
theorem t187462_ok : checkTreeNode 11 72 13 [1,8,5,11,12,2,4,0,3,7] [] [] t187462 = true := by
  decide +kernel
def t187461 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t187461_ok : checkTreeNode 11 72 13 [1,8,5,11,0,2,4,0,3,7] [12] [] t187461 = true := by
  decide +kernel
def t187460 : CertTree := (.branch false t209721 [(3,t209722),(6,t209723)])
theorem t187460_ok : checkTreeNode 11 72 13 [1,11,9,0,4,2,0,7,3,5] [] [] t187460 = true := by
  dsimp only [t187460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209721_ok,t209722_ok,t209723_ok]
  decide +kernel
def t187459 : CertTree := (.conflictDup 5 7 7 9)
theorem t187459_ok : checkTreeNode 11 72 13 [1,9,7,0,4,2,12,11,3,5] [] [] t187459 = true := by
  decide +kernel
def t187458 : CertTree := (.conflictDup 2 4 7 10)
theorem t187458_ok : checkTreeNode 11 72 13 [1,9,7,12,4,2,0,11,3,5] [] [] t187458 = true := by
  decide +kernel
def t187457 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t187457_ok : checkTreeNode 11 72 13 [1,9,7,0,4,2,0,11,3,5] [12] [] t187457 = true := by
  decide +kernel
def t187456 : CertTree := (.branch false t209718 [(3,t209719),(6,t209720)])
theorem t187456_ok : checkTreeNode 11 72 13 [1,11,9,0,4,2,0,5,3,7] [] [] t187456 = true := by
  dsimp only [t187456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209718_ok,t209719_ok,t209720_ok]
  decide +kernel
def t156567 : CertTree := (.branch false t187482 [(4,t187483),(7,t187484)])
theorem t156567_ok : checkTreeNode 11 72 12 [1,10,9,7,0,2,4,0,3,5] [] [] t156567 = true := by
  dsimp only [t156567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187482_ok,t187483_ok,t187484_ok]
  decide +kernel
def t156566 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t156566_ok : checkTreeNode 11 72 12 [1,9,0,7,0,2,4,11,3,5] [] [] t156566 = true := by
  decide +kernel
def t156565 : CertTree := (.branch false t187479 [(2,t187480),(7,t187481)])
theorem t156565_ok : checkTreeNode 11 72 12 [1,9,0,7,11,2,4,0,3,5] [] [] t156565 = true := by
  dsimp only [t156565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187479_ok,t187480_ok,t187481_ok]
  decide +kernel
def t156564 : CertTree := (.branch false t187476 [(4,t187477),(7,t187478)])
theorem t156564_ok : checkTreeNode 11 72 12 [1,9,11,7,0,2,4,0,3,5] [] [] t156564 = true := by
  dsimp only [t156564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187476_ok,t187477_ok,t187478_ok]
  decide +kernel
def t156563 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156563_ok : checkTreeNode 11 72 12 [1,9,0,7,0,2,4,0,3,5] [11] [] t156563 = true := by
  decide +kernel
def t156562 : CertTree := (.branch false t187473 [(1,t187474),(7,t187475)])
theorem t156562_ok : checkTreeNode 11 72 12 [1,0,7,10,9,2,4,0,3,5] [] [] t156562 = true := by
  dsimp only [t156562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187473_ok,t187474_ok,t187475_ok]
  decide +kernel
def t156561 : CertTree := (.branch false t187470 [(4,t187471),(7,t187472)])
theorem t156561_ok : checkTreeNode 11 72 12 [1,10,7,9,0,2,4,0,3,5] [] [] t156561 = true := by
  dsimp only [t156561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187470_ok,t187471_ok,t187472_ok]
  decide +kernel
def t156560 : CertTree := (.conflictDup 0 3 5 8)
theorem t156560_ok : checkTreeNode 11 72 12 [1,9,7,0,0,2,4,11,3,5] [] [] t156560 = true := by
  decide +kernel
def t156559 : CertTree := (.conflictDup 0 3 4 7)
theorem t156559_ok : checkTreeNode 11 72 12 [1,9,7,0,11,2,4,0,3,5] [] [] t156559 = true := by
  decide +kernel
def t156558 : CertTree := (.branch false t187467 [(4,t187468),(7,t187469)])
theorem t156558_ok : checkTreeNode 11 72 12 [1,9,7,11,0,2,4,0,3,5] [] [] t156558 = true := by
  dsimp only [t156558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187467_ok,t187468_ok,t187469_ok]
  decide +kernel
def t156557 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t156557_ok : checkTreeNode 11 72 12 [1,9,7,0,0,2,4,0,3,5] [11] [] t156557 = true := by
  decide +kernel
def t156556 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t156556_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,4,11,3,7] [] [] t156556 = true := by
  decide +kernel
def t156555 : CertTree := (.dual 38 [(2,p 0x15290714830a4144a083c718838c2),(1,p 0xa94838a418420a34418820c2)] [])
theorem t156555_ok : checkTreeNode 11 72 12 [1,8,0,5,11,2,4,0,3,7] [] [] t156555 = true := by
  decide +kernel
def t156554 : CertTree := (.branch false t187464 [(4,t187465),(7,t187466)])
theorem t156554_ok : checkTreeNode 11 72 12 [1,8,11,5,0,2,4,0,3,7] [] [] t156554 = true := by
  dsimp only [t156554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187464_ok,t187465_ok,t187466_ok]
  decide +kernel
def t156553 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t156553_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,4,0,3,7] [11] [] t156553 = true := by
  decide +kernel
def t156552 : CertTree := (.conflictDup 0 3 7 9)
theorem t156552_ok : checkTreeNode 11 72 12 [1,8,5,0,0,2,4,11,3,7] [] [] t156552 = true := by
  decide +kernel
def t156551 : CertTree := (.conflictDup 1 3 4 6)
theorem t156551_ok : checkTreeNode 11 72 12 [1,8,5,0,11,2,4,0,3,7] [] [] t156551 = true := by
  decide +kernel
def t156550 : CertTree := (.branch false t187461 [(4,t187462),(7,t187463)])
theorem t156550_ok : checkTreeNode 11 72 12 [1,8,5,11,0,2,4,0,3,7] [] [] t156550 = true := by
  dsimp only [t156550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187461_ok,t187462_ok,t187463_ok]
  decide +kernel
def t156549 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t156549_ok : checkTreeNode 11 72 12 [1,8,5,0,0,2,4,0,3,7] [11] [] t156549 = true := by
  decide +kernel
def t156548 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t156548_ok : checkTreeNode 11 72 12 [1,0,9,0,4,2,11,7,3,5] [] [] t156548 = true := by
  decide +kernel
def t156547 : CertTree := (.conflictDup 3 5 7 10)
theorem t156547_ok : checkTreeNode 11 72 12 [1,0,9,11,4,2,0,7,3,5] [] [] t156547 = true := by
  decide +kernel
def t156546 : CertTree := (.advance 0 2 t187460)
theorem t156546_ok : checkTreeNode 11 72 12 [1,11,9,0,4,2,0,7,3,5] [] [] t156546 = true := by
  dsimp only [t156546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187460_ok]
  decide +kernel
def t156545 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t156545_ok : checkTreeNode 11 72 12 [1,0,9,0,4,2,0,7,3,5] [11] [] t156545 = true := by
  decide +kernel
def t156544 : CertTree := (.branch false t187457 [(3,t187458),(6,t187459)])
theorem t156544_ok : checkTreeNode 11 72 12 [1,9,7,0,4,2,0,11,3,5] [] [] t156544 = true := by
  dsimp only [t156544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187457_ok,t187458_ok,t187459_ok]
  decide +kernel
def t156543 : CertTree := (.conflictDup 0 3 4 7)
theorem t156543_ok : checkTreeNode 11 72 12 [1,9,7,0,4,2,11,0,3,5] [] [] t156543 = true := by
  decide +kernel
def t156542 : CertTree := (.conflictDup 0 3 3 6)
theorem t156542_ok : checkTreeNode 11 72 12 [1,9,7,11,4,2,0,0,3,5] [] [] t156542 = true := by
  decide +kernel
def t156541 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156541_ok : checkTreeNode 11 72 12 [1,9,7,0,4,2,0,0,3,5] [11] [] t156541 = true := by
  decide +kernel
def t156540 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t156540_ok : checkTreeNode 11 72 12 [1,0,9,0,4,2,11,5,3,7] [] [] t156540 = true := by
  decide +kernel
def t156539 : CertTree := (.conflictDup 3 5 7 10)
theorem t156539_ok : checkTreeNode 11 72 12 [1,0,9,11,4,2,0,5,3,7] [] [] t156539 = true := by
  decide +kernel
def t156538 : CertTree := (.advance 0 2 t187456)
theorem t156538_ok : checkTreeNode 11 72 12 [1,11,9,0,4,2,0,5,3,7] [] [] t156538 = true := by
  dsimp only [t156538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187456_ok]
  decide +kernel
def t156537 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t156537_ok : checkTreeNode 11 72 12 [1,0,9,0,4,2,0,5,3,7] [11] [] t156537 = true := by
  decide +kernel
def t156536 : CertTree := (.conflictDup 0 3 7 9)
theorem t156536_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,0,11,3,7] [] [] t156536 = true := by
  decide +kernel
def t156535 : CertTree := (.conflictDup 1 3 5 7)
theorem t156535_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,11,0,3,7] [] [] t156535 = true := by
  decide +kernel
def t156534 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t156534_ok : checkTreeNode 11 72 12 [1,8,5,11,4,2,0,0,3,7] [] [] t156534 = true := by
  decide +kernel
def t156533 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t156533_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,0,0,3,7] [11] [] t156533 = true := by
  decide +kernel
def t119442 : CertTree := (.conflictDup 2 4 5 8)
theorem t119442_ok : checkTreeNode 11 72 11 [1,0,9,7,0,2,4,10,3,5] [] [] t119442 = true := by
  decide +kernel
def t119441 : CertTree := (.conflictDup 2 4 4 7)
theorem t119441_ok : checkTreeNode 11 72 11 [1,0,9,7,10,2,4,0,3,5] [] [] t119441 = true := by
  decide +kernel
def t119440 : CertTree := (.advance 0 2 t156567)
theorem t119440_ok : checkTreeNode 11 72 11 [1,10,9,7,0,2,4,0,3,5] [] [] t119440 = true := by
  dsimp only [t119440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156567_ok]
  decide +kernel
def t119439 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119439_ok : checkTreeNode 11 72 11 [1,0,9,7,0,2,4,0,3,5] [10] [] t119439 = true := by
  decide +kernel
def t119438 : CertTree := (.branch false t156563 [(2,t156564),(4,t156565),(7,t156566)])
theorem t119438_ok : checkTreeNode 11 72 11 [1,9,0,7,0,2,4,0,3,5] [] [] t119438 = true := by
  dsimp only [t119438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156563_ok,t156564_ok,t156565_ok,t156566_ok]
  decide +kernel
def t119437 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t119437_ok : checkTreeNode 11 72 11 [1,0,7,0,9,2,4,10,3,5] [] [] t119437 = true := by
  decide +kernel
def t119436 : CertTree := (.advance 4 6 t156562)
theorem t119436_ok : checkTreeNode 11 72 11 [1,0,7,10,9,2,4,0,3,5] [] [] t119436 = true := by
  dsimp only [t119436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156562_ok]
  decide +kernel
def t119435 : CertTree := (.conflictDup 0 2 4 6)
theorem t119435_ok : checkTreeNode 11 72 11 [1,10,7,0,9,2,4,0,3,5] [] [] t119435 = true := by
  decide +kernel
def t119434 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t119434_ok : checkTreeNode 11 72 11 [1,0,7,0,9,2,4,0,3,5] [10] [] t119434 = true := by
  decide +kernel
def t119433 : CertTree := (.conflictDup 2 4 5 8)
theorem t119433_ok : checkTreeNode 11 72 11 [1,0,7,9,0,2,4,10,3,5] [] [] t119433 = true := by
  decide +kernel
def t119432 : CertTree := (.conflictDup 2 4 4 7)
theorem t119432_ok : checkTreeNode 11 72 11 [1,0,7,9,10,2,4,0,3,5] [] [] t119432 = true := by
  decide +kernel
def t119431 : CertTree := (.advance 0 2 t156561)
theorem t119431_ok : checkTreeNode 11 72 11 [1,10,7,9,0,2,4,0,3,5] [] [] t119431 = true := by
  dsimp only [t119431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156561_ok]
  decide +kernel
def t119430 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119430_ok : checkTreeNode 11 72 11 [1,0,7,9,0,2,4,0,3,5] [10] [] t119430 = true := by
  decide +kernel
def t119429 : CertTree := (.branch false t156557 [(3,t156558),(4,t156559),(7,t156560)])
theorem t119429_ok : checkTreeNode 11 72 11 [1,9,7,0,0,2,4,0,3,5] [] [] t119429 = true := by
  dsimp only [t119429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156557_ok,t156558_ok,t156559_ok,t156560_ok]
  decide +kernel
def t119428 : CertTree := (.branch false t156553 [(2,t156554),(4,t156555),(7,t156556)])
theorem t119428_ok : checkTreeNode 11 72 11 [1,8,0,5,0,2,4,0,3,7] [] [] t119428 = true := by
  dsimp only [t119428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156553_ok,t156554_ok,t156555_ok,t156556_ok]
  decide +kernel
def t119427 : CertTree := (.branch false t156549 [(3,t156550),(4,t156551),(7,t156552)])
theorem t119427_ok : checkTreeNode 11 72 11 [1,8,5,0,0,2,4,0,3,7] [] [] t119427 = true := by
  dsimp only [t119427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156549_ok,t156550_ok,t156551_ok,t156552_ok]
  decide +kernel
def t119426 : CertTree := (.branch false t156545 [(1,t156546),(3,t156547),(6,t156548)])
theorem t119426_ok : checkTreeNode 11 72 11 [1,0,9,0,4,2,0,7,3,5] [] [] t119426 = true := by
  dsimp only [t119426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156545_ok,t156546_ok,t156547_ok,t156548_ok]
  decide +kernel
def t119425 : CertTree := (.conflictDup 5 7 7 9)
theorem t119425_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,10,9,3,5] [] [] t119425 = true := by
  decide +kernel
def t119424 : CertTree := (.conflictDup 2 4 7 10)
theorem t119424_ok : checkTreeNode 11 72 11 [1,0,7,10,4,2,0,9,3,5] [] [] t119424 = true := by
  decide +kernel
def t119423 : CertTree := (.conflictDup 1 3 7 10)
theorem t119423_ok : checkTreeNode 11 72 11 [1,10,7,0,4,2,0,9,3,5] [] [] t119423 = true := by
  decide +kernel
def t119422 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t119422_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,0,9,3,5] [10] [] t119422 = true := by
  decide +kernel
def t119421 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(833,p 0x14840e1882)] [])
theorem t119421_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,9,10,3,5] [] [] t119421 = true := by
  decide +kernel
def t119420 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t119420_ok : checkTreeNode 11 72 11 [1,0,7,10,4,2,9,0,3,5] [] [] t119420 = true := by
  decide +kernel
def t119419 : CertTree := (.conflictDup 0 2 5 7)
theorem t119419_ok : checkTreeNode 11 72 11 [1,10,7,0,4,2,9,0,3,5] [] [] t119419 = true := by
  decide +kernel
def t119418 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t119418_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,9,0,3,5] [10] [] t119418 = true := by
  decide +kernel
def t119417 : CertTree := (.conflictDup 3 5 7 9)
theorem t119417_ok : checkTreeNode 11 72 11 [1,0,7,9,4,2,0,10,3,5] [] [] t119417 = true := by
  decide +kernel
def t119416 : CertTree := (.conflictDup 2 4 4 7)
theorem t119416_ok : checkTreeNode 11 72 11 [1,0,7,9,4,2,10,0,3,5] [] [] t119416 = true := by
  decide +kernel
def t119415 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t119415_ok : checkTreeNode 11 72 11 [1,10,7,9,4,2,0,0,3,5] [] [] t119415 = true := by
  decide +kernel
def t119414 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t119414_ok : checkTreeNode 11 72 11 [1,0,7,9,4,2,0,0,3,5] [10] [] t119414 = true := by
  decide +kernel
def t119413 : CertTree := (.branch false t156541 [(3,t156542),(6,t156543),(7,t156544)])
theorem t119413_ok : checkTreeNode 11 72 11 [1,9,7,0,4,2,0,0,3,5] [] [] t119413 = true := by
  dsimp only [t119413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156541_ok,t156542_ok,t156543_ok,t156544_ok]
  decide +kernel
def t119412 : CertTree := (.branch false t156537 [(1,t156538),(3,t156539),(6,t156540)])
theorem t119412_ok : checkTreeNode 11 72 11 [1,0,9,0,4,2,0,5,3,7] [] [] t119412 = true := by
  dsimp only [t119412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156537_ok,t156538_ok,t156539_ok,t156540_ok]
  decide +kernel
def t119411 : CertTree := (.branch false t156533 [(3,t156534),(6,t156535),(7,t156536)])
theorem t119411_ok : checkTreeNode 11 72 11 [1,8,5,0,4,2,0,0,3,7] [] [] t119411 = true := by
  dsimp only [t119411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156533_ok,t156534_ok,t156535_ok,t156536_ok]
  decide +kernel
def t81005 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t81005_ok : checkTreeNode 11 72 10 [1,0,0,7,0,2,4,9,3,5] [] [] t81005 = true := by
  decide +kernel
def t81004 : CertTree := (.dual 10000 [(909,p 0x1529071483094147922082),(1818,p 0x38a1082),(455,p 0xa1082)] [])
theorem t81004_ok : checkTreeNode 11 72 10 [1,0,0,7,9,2,4,0,3,5] [] [] t81004 = true := by
  decide +kernel
def t81003 : CertTree := (.branch false t119439 [(1,t119440),(4,t119441),(7,t119442)])
theorem t81003_ok : checkTreeNode 11 72 10 [1,0,9,7,0,2,4,0,3,5] [] [] t81003 = true := by
  dsimp only [t81003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119439_ok,t119440_ok,t119441_ok,t119442_ok]
  decide +kernel
def t81002 : CertTree := (.advance 0 2 t119438)
theorem t81002_ok : checkTreeNode 11 72 10 [1,9,0,7,0,2,4,0,3,5] [] [] t81002 = true := by
  dsimp only [t81002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119438_ok]
  decide +kernel
def t81001 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t81001_ok : checkTreeNode 11 72 10 [1,0,0,7,0,2,4,0,3,5] [9] [] t81001 = true := by
  decide +kernel
def t81000 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t81000_ok : checkTreeNode 11 72 10 [1,0,7,0,0,2,4,9,3,5] [] [] t81000 = true := by
  decide +kernel
def t80999 : CertTree := (.branch false t119434 [(1,t119435),(3,t119436),(7,t119437)])
theorem t80999_ok : checkTreeNode 11 72 10 [1,0,7,0,9,2,4,0,3,5] [] [] t80999 = true := by
  dsimp only [t80999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119434_ok,t119435_ok,t119436_ok,t119437_ok]
  decide +kernel
def t80998 : CertTree := (.branch false t119430 [(1,t119431),(4,t119432),(7,t119433)])
theorem t80998_ok : checkTreeNode 11 72 10 [1,0,7,9,0,2,4,0,3,5] [] [] t80998 = true := by
  dsimp only [t80998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119430_ok,t119431_ok,t119432_ok,t119433_ok]
  decide +kernel
def t80997 : CertTree := (.advance 0 2 t119429)
theorem t80997_ok : checkTreeNode 11 72 10 [1,9,7,0,0,2,4,0,3,5] [] [] t80997 = true := by
  dsimp only [t80997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119429_ok]
  decide +kernel
def t80996 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t80996_ok : checkTreeNode 11 72 10 [1,0,7,0,0,2,4,0,3,5] [9] [] t80996 = true := by
  decide +kernel
def t80995 : CertTree := (.advance 8 10 t119428)
theorem t80995_ok : checkTreeNode 11 72 10 [1,8,0,5,0,2,4,0,3,7] [] [] t80995 = true := by
  dsimp only [t80995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119428_ok]
  decide +kernel
def t80994 : CertTree := (.advance 8 10 t119427)
theorem t80994_ok : checkTreeNode 11 72 10 [1,8,5,0,0,2,4,0,3,7] [] [] t80994 = true := by
  dsimp only [t80994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119427_ok]
  decide +kernel
def t80993 : CertTree := (.conflictDup 1 3 8 10)
theorem t80993_ok : checkTreeNode 11 72 10 [1,7,5,0,0,2,4,0,3,9] [] [] t80993 = true := by
  decide +kernel
def t80992 : CertTree := (.conflictDup 1 3 7 9)
theorem t80992_ok : checkTreeNode 11 72 10 [1,7,5,0,0,2,4,9,3,0] [] [] t80992 = true := by
  decide +kernel
def t80991 : CertTree := (.dual 9998 [(714,p 0xa94a495290714830a41478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t80991_ok : checkTreeNode 11 72 10 [1,7,5,0,9,2,4,0,3,0] [] [] t80991 = true := by
  decide +kernel
def t80990 : CertTree := (.dual 4999 [(156,p 0xa94a49529071483131ca40e51872883942),(469,p 0x1529492a4a0e25061e3148)] [])
theorem t80990_ok : checkTreeNode 11 72 10 [1,7,5,9,0,2,4,0,3,0] [] [] t80990 = true := by
  decide +kernel
def t80989 : CertTree := (.dual 30 [(1,p 0x1529492a520e29062278c41852082902),(2,p 0x1529492a520e21061e68a41842082102),(2,p 0x2a529229081a2908),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t80989_ok : checkTreeNode 11 72 10 [1,7,5,0,0,2,4,0,3,0] [9] [] t80989 = true := by
  decide +kernel
def t80988 : CertTree := (.conflictDup 4 7 7 10)
theorem t80988_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,9,7,3,5] [] [] t80988 = true := by
  decide +kernel
def t80987 : CertTree := (.conflictDup 3 6 7 10)
theorem t80987_ok : checkTreeNode 11 72 10 [1,0,0,9,4,2,0,7,3,5] [] [] t80987 = true := by
  decide +kernel
def t80986 : CertTree := (.advance 7 9 t119426)
theorem t80986_ok : checkTreeNode 11 72 10 [1,0,9,0,4,2,0,7,3,5] [] [] t80986 = true := by
  dsimp only [t80986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119426_ok]
  decide +kernel
def t80985 : CertTree := (.conflictDup 0 2 7 9)
theorem t80985_ok : checkTreeNode 11 72 10 [1,9,0,0,4,2,0,7,3,5] [] [] t80985 = true := by
  decide +kernel
def t80984 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t80984_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,0,7,3,5] [9] [] t80984 = true := by
  decide +kernel
def t80983 : CertTree := (.dual 2 [(1,p 0x3c739848a1082)] [])
theorem t80983_ok : checkTreeNode 11 72 10 [1,0,0,7,4,2,0,9,3,5] [] [] t80983 = true := by
  decide +kernel
def t80982 : CertTree := (.conflictDup 3 5 5 7)
theorem t80982_ok : checkTreeNode 11 72 10 [1,0,0,7,4,2,9,0,3,5] [] [] t80982 = true := by
  decide +kernel
def t80981 : CertTree := (.dual 9998 [(333,p 0x2aa94730a39441c81ce31a3082),(1667,p 0xa9e39cc1ce50e1882)] [])
theorem t80981_ok : checkTreeNode 11 72 10 [1,0,9,7,4,2,0,0,3,5] [] [] t80981 = true := by
  decide +kernel
def t80980 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t80980_ok : checkTreeNode 11 72 10 [1,9,0,7,4,2,0,0,3,5] [] [] t80980 = true := by
  decide +kernel
def t80979 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t80979_ok : checkTreeNode 11 72 10 [1,0,0,7,4,2,0,0,3,5] [9] [] t80979 = true := by
  decide +kernel
def t80978 : CertTree := (.branch false t119422 [(1,t119423),(3,t119424),(6,t119425)])
theorem t80978_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,0,9,3,5] [] [] t80978 = true := by
  dsimp only [t80978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119422_ok,t119423_ok,t119424_ok,t119425_ok]
  decide +kernel
def t80977 : CertTree := (.branch false t119418 [(1,t119419),(3,t119420),(7,t119421)])
theorem t80977_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,9,0,3,5] [] [] t80977 = true := by
  dsimp only [t80977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119418_ok,t119419_ok,t119420_ok,t119421_ok]
  decide +kernel
def t80976 : CertTree := (.branch false t119414 [(1,t119415),(6,t119416),(7,t119417)])
theorem t80976_ok : checkTreeNode 11 72 10 [1,0,7,9,4,2,0,0,3,5] [] [] t80976 = true := by
  dsimp only [t80976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119414_ok,t119415_ok,t119416_ok,t119417_ok]
  decide +kernel
def t80975 : CertTree := (.advance 0 2 t119413)
theorem t80975_ok : checkTreeNode 11 72 10 [1,9,7,0,4,2,0,0,3,5] [] [] t80975 = true := by
  dsimp only [t80975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119413_ok]
  decide +kernel
def t80974 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80974_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,0,0,3,5] [9] [] t80974 = true := by
  decide +kernel
def t80973 : CertTree := (.conflictDup 4 7 7 10)
theorem t80973_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,9,5,3,7] [] [] t80973 = true := by
  decide +kernel
def t80972 : CertTree := (.conflictDup 3 6 7 10)
theorem t80972_ok : checkTreeNode 11 72 10 [1,0,0,9,4,2,0,5,3,7] [] [] t80972 = true := by
  decide +kernel
def t80971 : CertTree := (.advance 8 10 t119412)
theorem t80971_ok : checkTreeNode 11 72 10 [1,0,9,0,4,2,0,5,3,7] [] [] t80971 = true := by
  dsimp only [t80971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119412_ok]
  decide +kernel
def t80970 : CertTree := (.conflictDup 0 2 8 10)
theorem t80970_ok : checkTreeNode 11 72 10 [1,9,0,0,4,2,0,5,3,7] [] [] t80970 = true := by
  decide +kernel
def t80969 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t80969_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,0,5,3,7] [9] [] t80969 = true := by
  decide +kernel
def t80968 : CertTree := (.conflictDup 5 7 7 9)
theorem t80968_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,9,8,3,7] [] [] t80968 = true := by
  decide +kernel
def t80967 : CertTree := (.conflictDup 2 5 7 10)
theorem t80967_ok : checkTreeNode 11 72 10 [1,0,5,9,4,2,0,8,3,7] [] [] t80967 = true := by
  decide +kernel
def t80966 : CertTree := (.conflictDup 0 2 8 10)
theorem t80966_ok : checkTreeNode 11 72 10 [1,9,5,0,4,2,0,8,3,7] [] [] t80966 = true := by
  decide +kernel
def t80965 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80965_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,0,8,3,7] [9] [] t80965 = true := by
  decide +kernel
def t80964 : CertTree := (.advance 8 10 t119411)
theorem t80964_ok : checkTreeNode 11 72 10 [1,8,5,0,4,2,0,0,3,7] [] [] t80964 = true := by
  dsimp only [t80964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119411_ok]
  decide +kernel
def t80963 : CertTree := (.conflictDup 5 7 8 10)
theorem t80963_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,9,7,3,8] [] [] t80963 = true := by
  decide +kernel
def t80962 : CertTree := (.conflictDup 2 5 7 10)
theorem t80962_ok : checkTreeNode 11 72 10 [1,0,5,9,4,2,0,7,3,8] [] [] t80962 = true := by
  decide +kernel
def t80961 : CertTree := (.conflictDup 0 2 7 9)
theorem t80961_ok : checkTreeNode 11 72 10 [1,9,5,0,4,2,0,7,3,8] [] [] t80961 = true := by
  decide +kernel
def t80960 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80960_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,0,7,3,8] [9] [] t80960 = true := by
  decide +kernel
def t47311 : CertTree := (.branch false t81001 [(1,t81002),(2,t81003),(4,t81004),(7,t81005)])
theorem t47311_ok : checkTreeNode 11 72 9 [1,0,0,7,0,2,4,0,3,5] [] [] t47311 = true := by
  dsimp only [t47311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81001_ok,t81002_ok,t81003_ok,t81004_ok,t81005_ok]
  decide +kernel
def t47310 : CertTree := (.branch false t80996 [(1,t80997),(3,t80998),(4,t80999),(7,t81000)])
theorem t47310_ok : checkTreeNode 11 72 9 [1,0,7,0,0,2,4,0,3,5] [] [] t47310 = true := by
  dsimp only [t47310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80996_ok,t80997_ok,t80998_ok,t80999_ok,t81000_ok]
  decide +kernel
def t47309 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t47309_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,4,8,3,7] [] [] t47309 = true := by
  decide +kernel
def t47308 : CertTree := (.conflictDup 4 6 8 10)
theorem t47308_ok : checkTreeNode 11 72 9 [1,0,0,5,8,2,4,0,3,7] [] [] t47308 = true := by
  decide +kernel
def t47307 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t47307_ok : checkTreeNode 11 72 9 [1,0,8,5,0,2,4,0,3,7] [] [] t47307 = true := by
  decide +kernel
def t47306 : CertTree := (.advance 0 2 t80995)
theorem t47306_ok : checkTreeNode 11 72 9 [1,8,0,5,0,2,4,0,3,7] [] [] t47306 = true := by
  dsimp only [t47306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80995_ok]
  decide +kernel
def t47305 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t47305_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,4,0,3,7] [8] [] t47305 = true := by
  decide +kernel
def t47304 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47304_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,4,8,3,7] [] [] t47304 = true := by
  decide +kernel
def t47303 : CertTree := (.conflictDup 4 6 8 10)
theorem t47303_ok : checkTreeNode 11 72 9 [1,0,5,0,8,2,4,0,3,7] [] [] t47303 = true := by
  decide +kernel
def t47302 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t47302_ok : checkTreeNode 11 72 9 [1,0,5,8,0,2,4,0,3,7] [] [] t47302 = true := by
  decide +kernel
def t47301 : CertTree := (.advance 0 2 t80994)
theorem t47301_ok : checkTreeNode 11 72 9 [1,8,5,0,0,2,4,0,3,7] [] [] t47301 = true := by
  dsimp only [t47301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80994_ok]
  decide +kernel
def t47300 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t47300_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,4,0,3,7] [8] [] t47300 = true := by
  decide +kernel
def t47299 : CertTree := (.branch false t80989 [(3,t80990),(4,t80991),(7,t80992),(9,t80993)])
theorem t47299_ok : checkTreeNode 11 72 9 [1,7,5,0,0,2,4,0,3,0] [] [] t47299 = true := by
  dsimp only [t47299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80989_ok,t80990_ok,t80991_ok,t80992_ok,t80993_ok]
  decide +kernel
def t47298 : CertTree := (.branch false t80984 [(1,t80985),(2,t80986),(3,t80987),(6,t80988)])
theorem t47298_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,0,7,3,5] [] [] t47298 = true := by
  dsimp only [t47298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80984_ok,t80985_ok,t80986_ok,t80987_ok,t80988_ok]
  decide +kernel
def t47297 : CertTree := (.branch false t80979 [(1,t80980),(2,t80981),(6,t80982),(7,t80983)])
theorem t47297_ok : checkTreeNode 11 72 9 [1,0,0,7,4,2,0,0,3,5] [] [] t47297 = true := by
  dsimp only [t47297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80979_ok,t80980_ok,t80981_ok,t80982_ok,t80983_ok]
  decide +kernel
def t47296 : CertTree := (.branch false t80974 [(1,t80975),(3,t80976),(6,t80977),(7,t80978)])
theorem t47296_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,0,0,3,5] [] [] t47296 = true := by
  dsimp only [t47296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80974_ok,t80975_ok,t80976_ok,t80977_ok,t80978_ok]
  decide +kernel
def t47295 : CertTree := (.branch false t80969 [(1,t80970),(2,t80971),(3,t80972),(6,t80973)])
theorem t47295_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,0,5,3,7] [] [] t47295 = true := by
  dsimp only [t47295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80969_ok,t80970_ok,t80971_ok,t80972_ok,t80973_ok]
  decide +kernel
def t47294 : CertTree := (.branch false t80965 [(1,t80966),(3,t80967),(6,t80968)])
theorem t47294_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,8,3,7] [] [] t47294 = true := by
  dsimp only [t47294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80965_ok,t80966_ok,t80967_ok,t80968_ok]
  decide +kernel
def t47293 : CertTree := (.conflictDup 5 7 8 10)
theorem t47293_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,8,0,3,7] [] [] t47293 = true := by
  decide +kernel
def t47292 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t47292_ok : checkTreeNode 11 72 9 [1,0,5,8,4,2,0,0,3,7] [] [] t47292 = true := by
  decide +kernel
def t47291 : CertTree := (.advance 0 2 t80964)
theorem t47291_ok : checkTreeNode 11 72 9 [1,8,5,0,4,2,0,0,3,7] [] [] t47291 = true := by
  dsimp only [t47291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80964_ok]
  decide +kernel
def t47290 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47290_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,0,3,7] [8] [] t47290 = true := by
  decide +kernel
def t47289 : CertTree := (.branch false t80960 [(1,t80961),(3,t80962),(6,t80963)])
theorem t47289_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,7,3,8] [] [] t47289 = true := by
  dsimp only [t47289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80960_ok,t80961_ok,t80962_ok,t80963_ok]
  decide +kernel
def t47288 : CertTree := (.conflictDup 5 7 7 9)
theorem t47288_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,8,7,3,0] [] [] t47288 = true := by
  decide +kernel
def t47287 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t47287_ok : checkTreeNode 11 72 9 [1,0,5,8,4,2,0,7,3,0] [] [] t47287 = true := by
  decide +kernel
def t47286 : CertTree := (.dual 9996 [(714,p 0xa94a48a520a94730a39478e41862083102),(715,p 0x2a5292),(3571,p 0x5294)] [])
theorem t47286_ok : checkTreeNode 11 72 9 [1,8,5,0,4,2,0,7,3,0] [] [] t47286 = true := by
  decide +kernel
def t47285 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t47285_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,7,3,0] [8] [] t47285 = true := by
  decide +kernel
def t23746 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t23746_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,4,7,3,5] [] [] t23746 = true := by
  decide +kernel
def t23745 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e7922082),(1667,p 0x1238a1082),(833,p 0x38a1082)] [])
theorem t23745_ok : checkTreeNode 11 72 8 [1,0,0,0,7,2,4,0,3,5] [] [] t23745 = true := by
  decide +kernel
def t23744 : CertTree := (.advance 8 10 t47311)
theorem t23744_ok : checkTreeNode 11 72 8 [1,0,0,7,0,2,4,0,3,5] [] [] t23744 = true := by
  dsimp only [t23744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47311_ok]
  decide +kernel
def t23743 : CertTree := (.advance 8 10 t47310)
theorem t23743_ok : checkTreeNode 11 72 8 [1,0,7,0,0,2,4,0,3,5] [] [] t23743 = true := by
  dsimp only [t23743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47310_ok]
  decide +kernel
def t23742 : CertTree := (.conflictDup 0 2 8 10)
theorem t23742_ok : checkTreeNode 11 72 8 [1,7,0,0,0,2,4,0,3,5] [] [] t23742 = true := by
  decide +kernel
def t23741 : CertTree := (.dual 30 [(1,p 0xa94838a41889e6962882),(2,p 0xa94838841879a5922082),(2,p 0xa42069638e1882),(1,p 0xb10840a1082)] [])
theorem t23741_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,4,0,3,5] [7] [] t23741 = true := by
  decide +kernel
def t23740 : CertTree := (.branch false t47305 [(1,t47306),(2,t47307),(4,t47308),(7,t47309)])
theorem t23740_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,4,0,3,7] [] [] t23740 = true := by
  dsimp only [t23740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47305_ok,t47306_ok,t47307_ok,t47308_ok,t47309_ok]
  decide +kernel
def t23739 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t23739_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,4,7,3,0] [] [] t23739 = true := by
  decide +kernel
def t23738 : CertTree := (.dual 10001 [(159,p 0x54a524a94838a41879e3882),(952,p 0x54a524a94838a4186922082),(1111,p 0x294a0a1082),(2857,p 0x5294)] [])
theorem t23738_ok : checkTreeNode 11 72 8 [1,0,0,5,7,2,4,0,3,0] [] [] t23738 = true := by
  decide +kernel
def t23737 : CertTree := (.dual 10001 [(159,p 0x1529492a520e29061e39481ca31e3882),(952,p 0x1529492a520e29061e394818a3122082),(1111,p 0x294a0a1082),(2857,p 0x5294)] [])
theorem t23737_ok : checkTreeNode 11 72 8 [1,0,7,5,0,2,4,0,3,0] [] [] t23737 = true := by
  decide +kernel
def t23736 : CertTree := (.dual 9999 [(115,p 0x1529492a520e29062641483c718838c2),(1034,p 0x1529492a4a0e25061e394824418820c2),(345,p 0x15294926420e21061e314824418820c2),(5632,p 0x5294)] [])
theorem t23736_ok : checkTreeNode 11 72 8 [1,7,0,5,0,2,4,0,3,0] [] [] t23736 = true := by
  decide +kernel
def t23735 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t23735_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,4,0,3,0] [7] [] t23735 = true := by
  decide +kernel
def t23734 : CertTree := (.branch false t47300 [(1,t47301),(3,t47302),(4,t47303),(7,t47304)])
theorem t23734_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,4,0,3,7] [] [] t23734 = true := by
  dsimp only [t23734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47300_ok,t47301_ok,t47302_ok,t47303_ok,t47304_ok]
  decide +kernel
def t23733 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23733_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,4,7,3,0] [] [] t23733 = true := by
  decide +kernel
def t23732 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t23732_ok : checkTreeNode 11 72 8 [1,0,5,0,7,2,4,0,3,0] [] [] t23732 = true := by
  decide +kernel
def t23731 : CertTree := (.dual 10001 [(159,p 0x1529492a520e29061e39481ca31e3882),(952,p 0x1529492a520e29061e394818a3122082),(1111,p 0x294a0a1082),(2857,p 0x5294)] [])
theorem t23731_ok : checkTreeNode 11 72 8 [1,0,5,7,0,2,4,0,3,0] [] [] t23731 = true := by
  decide +kernel
def t23730 : CertTree := (.advance 0 2 t47299)
theorem t23730_ok : checkTreeNode 11 72 8 [1,7,5,0,0,2,4,0,3,0] [] [] t23730 = true := by
  dsimp only [t23730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47299_ok]
  decide +kernel
def t23729 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23729_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,4,0,3,0] [7] [] t23729 = true := by
  decide +kernel
def t23728 : CertTree := (.advance 8 10 t47298)
theorem t23728_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,7,3,5] [] [] t23728 = true := by
  dsimp only [t23728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47298_ok]
  decide +kernel
def t23727 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e7922082),(1667,p 0x1238a1082),(833,p 0x38a1082)] [])
theorem t23727_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,7,0,3,5] [] [] t23727 = true := by
  decide +kernel
def t23726 : CertTree := (.advance 8 10 t47297)
theorem t23726_ok : checkTreeNode 11 72 8 [1,0,0,7,4,2,0,0,3,5] [] [] t23726 = true := by
  dsimp only [t23726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47297_ok]
  decide +kernel
def t23725 : CertTree := (.advance 8 10 t47296)
theorem t23725_ok : checkTreeNode 11 72 8 [1,0,7,0,4,2,0,0,3,5] [] [] t23725 = true := by
  dsimp only [t23725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47296_ok]
  decide +kernel
def t23724 : CertTree := (.conflictDup 0 2 8 10)
theorem t23724_ok : checkTreeNode 11 72 8 [1,7,0,0,4,2,0,0,3,5] [] [] t23724 = true := by
  decide +kernel
def t23723 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t23723_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,0,3,5] [7] [] t23723 = true := by
  decide +kernel
def t23722 : CertTree := (.advance 7 9 t47295)
theorem t23722_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,5,3,7] [] [] t23722 = true := by
  dsimp only [t23722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47295_ok]
  decide +kernel
def t23721 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t23721_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,7,5,3,0] [] [] t23721 = true := by
  decide +kernel
def t23720 : CertTree := (.dual 10005 [(556,p 0x15294914a41528e614728739069a3082),(555,p 0xa94a48a52078e730739438e1882),(556,p 0x54a52452903c739838e1882),(3333,p 0x5294)] [])
theorem t23720_ok : checkTreeNode 11 72 8 [1,0,0,7,4,2,0,5,3,0] [] [] t23720 = true := by
  decide +kernel
def t23719 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t23719_ok : checkTreeNode 11 72 8 [1,0,7,0,4,2,0,5,3,0] [] [] t23719 = true := by
  decide +kernel
def t23718 : CertTree := (.conflictDup 0 2 7 9)
theorem t23718_ok : checkTreeNode 11 72 8 [1,7,0,0,4,2,0,5,3,0] [] [] t23718 = true := by
  decide +kernel
def t23717 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23717_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,5,3,0] [7] [] t23717 = true := by
  decide +kernel
def t23716 : CertTree := (.branch false t47290 [(1,t47291),(3,t47292),(6,t47293),(7,t47294)])
theorem t23716_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,0,3,7] [] [] t23716 = true := by
  dsimp only [t23716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47290_ok,t47291_ok,t47292_ok,t47293_ok,t47294_ok]
  decide +kernel
def t23715 : CertTree := (.branch false t47285 [(1,t47286),(3,t47287),(6,t47288),(9,t47289)])
theorem t23715_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,7,3,0] [] [] t23715 = true := by
  dsimp only [t23715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47285_ok,t47286_ok,t47287_ok,t47288_ok,t47289_ok]
  decide +kernel
def t23714 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t23714_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,7,0,3,0] [] [] t23714 = true := by
  decide +kernel
def t23713 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t23713_ok : checkTreeNode 11 72 8 [1,0,5,7,4,2,0,0,3,0] [] [] t23713 = true := by
  decide +kernel
def t23712 : CertTree := (.dual 10001 [(625,p 0x1529492aa92730939478c41862083102),(1563,p 0xa94a4933c73982108),(312,p 0xa94a4894202108),(3750,p 0x5294)] [])
theorem t23712_ok : checkTreeNode 11 72 8 [1,7,5,0,4,2,0,0,3,0] [] [] t23712 = true := by
  decide +kernel
def t23711 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23711_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,0,3,0] [7] [] t23711 = true := by
  decide +kernel
def t9310 : CertTree := (.branch false t23741 [(1,t23742),(2,t23743),(3,t23744),(4,t23745),(7,t23746)])
theorem t9310_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,4,0,3,5] [] [] t9310 = true := by
  dsimp only [t9310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23741_ok,t23742_ok,t23743_ok,t23744_ok,t23745_ok,t23746_ok]
  decide +kernel
def t9309 : CertTree := (.branch false t23735 [(1,t23736),(2,t23737),(4,t23738),(7,t23739),(9,t23740)])
theorem t9309_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,4,0,3,0] [] [] t9309 = true := by
  dsimp only [t9309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23735_ok,t23736_ok,t23737_ok,t23738_ok,t23739_ok,t23740_ok]
  decide +kernel
def t9308 : CertTree := (.branch false t23729 [(1,t23730),(3,t23731),(4,t23732),(7,t23733),(9,t23734)])
theorem t9308_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,4,0,3,0] [] [] t9308 = true := by
  dsimp only [t9308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23729_ok,t23730_ok,t23731_ok,t23732_ok,t23733_ok,t23734_ok]
  decide +kernel
def t9307 : CertTree := (.branch false t23723 [(1,t23724),(2,t23725),(3,t23726),(6,t23727),(7,t23728)])
theorem t9307_ok : checkTreeNode 11 72 7 [1,0,0,0,4,2,0,0,3,5] [] [] t9307 = true := by
  dsimp only [t9307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23723_ok,t23724_ok,t23725_ok,t23726_ok,t23727_ok,t23728_ok]
  decide +kernel
def t9306 : CertTree := (.branch false t23717 [(1,t23718),(2,t23719),(3,t23720),(6,t23721),(9,t23722)])
theorem t9306_ok : checkTreeNode 11 72 7 [1,0,0,0,4,2,0,5,3,0] [] [] t9306 = true := by
  dsimp only [t9306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23717_ok,t23718_ok,t23719_ok,t23720_ok,t23721_ok,t23722_ok]
  decide +kernel
def t9305 : CertTree := (.branch false t23711 [(1,t23712),(3,t23713),(6,t23714),(7,t23715),(9,t23716)])
theorem t9305_ok : checkTreeNode 11 72 7 [1,0,5,0,4,2,0,0,3,0] [] [] t9305 = true := by
  dsimp only [t9305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23711_ok,t23712_ok,t23713_ok,t23714_ok,t23715_ok,t23716_ok]
  decide +kernel
def t2841 : CertTree := (.advance 5 7 t9310)
theorem t2841_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,4,0,3,5] [] [] t2841 = true := by
  dsimp only [t2841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9310_ok]
  decide +kernel
def t2840 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t2840_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,4,5,3,0] [] [] t2840 = true := by
  decide +kernel
def t2839 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t2839_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,4,0,3,0] [] [] t2839 = true := by
  decide +kernel
def t2838 : CertTree := (.advance 5 7 t9309)
theorem t2838_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,4,0,3,0] [] [] t2838 = true := by
  dsimp only [t2838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9309_ok]
  decide +kernel
def t2837 : CertTree := (.advance 5 7 t9308)
theorem t2837_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,4,0,3,0] [] [] t2837 = true := by
  dsimp only [t2837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9308_ok]
  decide +kernel
def t2836 : CertTree := (.conflictDup 0 2 5 7)
theorem t2836_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,4,0,3,0] [] [] t2836 = true := by
  decide +kernel
def t2835 : CertTree := (.dual 30 [(1,p 0x54a524a94838a41889e6962882),(2,p 0x54a524a94838841879a5922082),(2,p 0xa94a48a42069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t2835_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,4,0,3,0] [5] [] t2835 = true := by
  decide +kernel
def t2834 : CertTree := (.advance 4 6 t9307)
theorem t2834_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,0,3,5] [] [] t2834 = true := by
  dsimp only [t2834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9307_ok]
  decide +kernel
def t2833 : CertTree := (.advance 4 6 t9306)
theorem t2833_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,5,3,0] [] [] t2833 = true := by
  dsimp only [t2833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9306_ok]
  decide +kernel
def t2832 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t2832_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,5,0,3,0] [] [] t2832 = true := by
  decide +kernel
def t2831 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t2831_ok : checkTreeNode 11 72 6 [1,0,0,5,4,2,0,0,3,0] [] [] t2831 = true := by
  decide +kernel
def t2830 : CertTree := (.advance 4 6 t9305)
theorem t2830_ok : checkTreeNode 11 72 6 [1,0,5,0,4,2,0,0,3,0] [] [] t2830 = true := by
  dsimp only [t2830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9305_ok]
  decide +kernel
def t2829 : CertTree := (.conflictDup 0 2 4 6)
theorem t2829_ok : checkTreeNode 11 72 6 [1,5,0,0,4,2,0,0,3,0] [] [] t2829 = true := by
  decide +kernel
def t2828 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t2828_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,0,3,0] [5] [] t2828 = true := by
  decide +kernel
def t608 : CertTree := (.branch false t2835 [(1,t2836),(2,t2837),(3,t2838),(4,t2839),(7,t2840),(9,t2841)])
theorem t608_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,4,0,3,0] [] [] t608 = true := by
  dsimp only [t608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2835_ok,t2836_ok,t2837_ok,t2838_ok,t2839_ok,t2840_ok,t2841_ok]
  decide +kernel
def t607 : CertTree := (.branch false t2828 [(1,t2829),(2,t2830),(3,t2831),(6,t2832),(7,t2833),(9,t2834)])
theorem t607_ok : checkTreeNode 11 72 5 [1,0,0,0,4,2,0,0,3,0] [] [] t607 = true := by
  dsimp only [t607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2828_ok,t2829_ok,t2830_ok,t2831_ok,t2832_ok,t2833_ok,t2834_ok]
  decide +kernel
end Pure11L72
