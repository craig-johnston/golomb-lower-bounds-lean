import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224068 : CertTree := (.conflictDup 3 6 6 8)
theorem t224068_ok : checkTreeNode 11 72 15 [3,1,0,9,2,8,14,5,7,6] [] [] t224068 = true := by
  decide +kernel
def t224067 : CertTree := (.conflictDup 0 3 7 10)
theorem t224067_ok : checkTreeNode 11 72 15 [3,1,14,9,2,8,0,5,7,6] [] [] t224067 = true := by
  decide +kernel
def t224066 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224066_ok : checkTreeNode 11 72 15 [3,1,0,9,2,8,0,5,7,6] [14] [] t224066 = true := by
  decide +kernel
def t224065 : CertTree := (.conflictDup 3 6 6 8)
theorem t224065_ok : checkTreeNode 11 72 15 [3,1,0,8,2,9,14,5,7,6] [] [] t224065 = true := by
  decide +kernel
def t224064 : CertTree := (.conflictDup 0 3 7 10)
theorem t224064_ok : checkTreeNode 11 72 15 [3,1,14,8,2,9,0,5,7,6] [] [] t224064 = true := by
  decide +kernel
def t224063 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224063_ok : checkTreeNode 11 72 15 [3,1,0,8,2,9,0,5,7,6] [14] [] t224063 = true := by
  decide +kernel
def t215778 : CertTree := (.branch false t224066 [(2,t224067),(6,t224068)])
theorem t215778_ok : checkTreeNode 11 72 14 [3,1,0,9,2,8,0,5,7,6] [] [] t215778 = true := by
  dsimp only [t215778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224066_ok,t224067_ok,t224068_ok]
  decide +kernel
def t215777 : CertTree := (.branch false t224063 [(2,t224064),(6,t224065)])
theorem t215777_ok : checkTreeNode 11 72 14 [3,1,0,8,2,9,0,5,7,6] [] [] t215777 = true := by
  dsimp only [t215777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224063_ok,t224064_ok,t224065_ok]
  decide +kernel
def t199115 : CertTree := (.advance 8 10 t215778)
theorem t199115_ok : checkTreeNode 11 72 13 [3,1,0,9,2,8,0,5,7,6] [] [] t199115 = true := by
  dsimp only [t199115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215778_ok]
  decide +kernel
def t199114 : CertTree := (.advance 8 10 t215777)
theorem t199114_ok : checkTreeNode 11 72 13 [3,1,0,8,2,9,0,5,7,6] [] [] t199114 = true := by
  dsimp only [t199114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215777_ok]
  decide +kernel
def t199113 : CertTree := (.conflictDup 5 7 7 10)
theorem t199113_ok : checkTreeNode 11 72 13 [3,1,7,0,2,12,9,5,10,6] [] [] t199113 = true := by
  decide +kernel
def t199112 : CertTree := (.conflictDup 2 5 7 10)
theorem t199112_ok : checkTreeNode 11 72 13 [3,1,7,12,2,0,9,5,10,6] [] [] t199112 = true := by
  decide +kernel
def t199111 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199111_ok : checkTreeNode 11 72 13 [3,1,7,0,2,0,9,5,10,6] [12] [] t199111 = true := by
  decide +kernel
def t199110 : CertTree := (.conflictDup 4 6 6 8)
theorem t199110_ok : checkTreeNode 11 72 13 [3,1,0,8,2,12,9,5,6,7] [] [] t199110 = true := by
  decide +kernel
def t199109 : CertTree := (.conflictDup 1 3 8 10)
theorem t199109_ok : checkTreeNode 11 72 13 [3,1,12,8,2,0,9,5,6,7] [] [] t199109 = true := by
  decide +kernel
def t199108 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199108_ok : checkTreeNode 11 72 13 [3,1,0,8,2,0,9,5,6,7] [12] [] t199108 = true := by
  decide +kernel
def t171816 : CertTree := (.advance 7 9 t199115)
theorem t171816_ok : checkTreeNode 11 72 12 [3,1,0,9,2,8,0,5,7,6] [] [] t171816 = true := by
  dsimp only [t171816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199115_ok]
  decide +kernel
def t171815 : CertTree := (.conflictDup 4 6 8 10)
theorem t171815_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,9,5,7,6] [] [] t171815 = true := by
  decide +kernel
def t171814 : CertTree := (.conflictDup 1 3 7 9)
theorem t171814_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,9,5,7,6] [] [] t171814 = true := by
  decide +kernel
def t171813 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171813_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,9,5,7,6] [11] [] t171813 = true := by
  decide +kernel
def t171812 : CertTree := (.advance 7 9 t199114)
theorem t171812_ok : checkTreeNode 11 72 12 [3,1,0,8,2,9,0,5,7,6] [] [] t171812 = true := by
  dsimp only [t171812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199114_ok]
  decide +kernel
def t171811 : CertTree := (.conflictDup 4 7 7 10)
theorem t171811_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,7,5,9,6] [] [] t171811 = true := by
  decide +kernel
def t171810 : CertTree := (.conflictDup 0 3 8 10)
theorem t171810_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,7,5,9,6] [] [] t171810 = true := by
  decide +kernel
def t171809 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171809_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,7,5,9,6] [11] [] t171809 = true := by
  decide +kernel
def t171808 : CertTree := (.conflictDup 4 6 7 9)
theorem t171808_ok : checkTreeNode 11 72 12 [3,1,0,7,2,11,10,5,8,6] [] [] t171808 = true := by
  decide +kernel
def t171807 : CertTree := (.conflictDup 1 4 7 10)
theorem t171807_ok : checkTreeNode 11 72 12 [3,1,11,7,2,0,10,5,8,6] [] [] t171807 = true := by
  decide +kernel
def t171806 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171806_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,10,5,8,6] [11] [] t171806 = true := by
  decide +kernel
def t171805 : CertTree := (.branch false t199111 [(3,t199112),(5,t199113)])
theorem t171805_ok : checkTreeNode 11 72 12 [3,1,7,0,2,0,9,5,10,6] [] [] t171805 = true := by
  dsimp only [t171805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199111_ok,t199112_ok,t199113_ok]
  decide +kernel
def t171804 : CertTree := (.branch false t199108 [(2,t199109),(5,t199110)])
theorem t171804_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,9,5,6,7] [] [] t171804 = true := by
  dsimp only [t171804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199108_ok,t199109_ok,t199110_ok]
  decide +kernel
def t136420 : CertTree := (.advance 3 5 t171816)
theorem t136420_ok : checkTreeNode 11 72 11 [3,1,0,9,2,8,0,5,7,6] [] [] t136420 = true := by
  dsimp only [t136420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171816_ok]
  decide +kernel
def t136419 : CertTree := (.branch false t171813 [(2,t171814),(5,t171815)])
theorem t136419_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,9,5,7,6] [] [] t136419 = true := by
  dsimp only [t136419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171813_ok,t171814_ok,t171815_ok]
  decide +kernel
def t136418 : CertTree := (.advance 4 6 t171812)
theorem t136418_ok : checkTreeNode 11 72 11 [3,1,0,8,2,9,0,5,7,6] [] [] t136418 = true := by
  dsimp only [t136418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171812_ok]
  decide +kernel
def t136417 : CertTree := (.conflictDup 4 7 7 10)
theorem t136417_ok : checkTreeNode 11 72 11 [3,1,0,9,2,10,7,5,8,6] [] [] t136417 = true := by
  decide +kernel
def t136416 : CertTree := (.conflictDup 0 3 8 10)
theorem t136416_ok : checkTreeNode 11 72 11 [3,1,10,9,2,0,7,5,8,6] [] [] t136416 = true := by
  decide +kernel
def t136415 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t136415_ok : checkTreeNode 11 72 11 [3,1,0,9,2,0,7,5,8,6] [10] [] t136415 = true := by
  decide +kernel
def t136414 : CertTree := (.branch false t171809 [(2,t171810),(5,t171811)])
theorem t136414_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,7,5,9,6] [] [] t136414 = true := by
  dsimp only [t136414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171809_ok,t171810_ok,t171811_ok]
  decide +kernel
def t136413 : CertTree := (.conflictDup 4 7 7 10)
theorem t136413_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,10,5,8,6] [] [] t136413 = true := by
  decide +kernel
def t136412 : CertTree := (.conflictDup 3 6 7 10)
theorem t136412_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,0,5,8,6] [] [] t136412 = true := by
  decide +kernel
def t136411 : CertTree := (.conflictDup 0 3 8 10)
theorem t136411_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,0,5,8,6] [] [] t136411 = true := by
  decide +kernel
def t136410 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136410_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,0,5,8,6] [10] [] t136410 = true := by
  decide +kernel
def t136409 : CertTree := (.branch false t171806 [(2,t171807),(5,t171808)])
theorem t136409_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,10,5,8,6] [] [] t136409 = true := by
  dsimp only [t136409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171806_ok,t171807_ok,t171808_ok]
  decide +kernel
def t136408 : CertTree := (.conflictDup 3 6 7 10)
theorem t136408_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,0,5,8,6] [] [] t136408 = true := by
  decide +kernel
def t136407 : CertTree := (.conflictDup 0 3 8 10)
theorem t136407_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,0,5,8,6] [] [] t136407 = true := by
  decide +kernel
def t136406 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136406_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,0,5,8,6] [10] [] t136406 = true := by
  decide +kernel
def t136405 : CertTree := (.advance 0 3 t171805)
theorem t136405_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,9,5,10,6] [] [] t136405 = true := by
  dsimp only [t136405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171805_ok]
  decide +kernel
def t136404 : CertTree := (.dual 9 [(1,p 0xa94940a49c68a41852082902),(3,p 0x4a52)] [])
theorem t136404_ok : checkTreeNode 11 72 11 [3,1,7,0,2,10,9,5,0,6] [] [] t136404 = true := by
  decide +kernel
def t136403 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136403_ok : checkTreeNode 11 72 11 [3,1,7,10,2,0,9,5,0,6] [] [] t136403 = true := by
  decide +kernel
def t136402 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136402_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,9,5,0,6] [10] [] t136402 = true := by
  decide +kernel
def t136401 : CertTree := (.advance 7 9 t171804)
theorem t136401_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,9,5,6,7] [] [] t136401 = true := by
  dsimp only [t136401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171804_ok]
  decide +kernel
def t136400 : CertTree := (.conflictDup 4 7 7 10)
theorem t136400_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,10,5,6,8] [] [] t136400 = true := by
  decide +kernel
def t136399 : CertTree := (.conflictDup 3 6 7 10)
theorem t136399_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,0,5,6,8] [] [] t136399 = true := by
  decide +kernel
def t136398 : CertTree := (.conflictDup 0 3 8 10)
theorem t136398_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,0,5,6,8] [] [] t136398 = true := by
  decide +kernel
def t136397 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136397_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,0,5,6,8] [10] [] t136397 = true := by
  decide +kernel
def t136396 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t136396_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,10,5,6,8] [] [] t136396 = true := by
  decide +kernel
def t136395 : CertTree := (.conflictDup 3 6 7 10)
theorem t136395_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,0,5,6,8] [] [] t136395 = true := by
  decide +kernel
def t136394 : CertTree := (.conflictDup 0 3 8 10)
theorem t136394_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,0,5,6,8] [] [] t136394 = true := by
  decide +kernel
def t136393 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136393_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,0,5,6,8] [10] [] t136393 = true := by
  decide +kernel
def t136392 : CertTree := (.conflictDup 5 7 8 10)
theorem t136392_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,10,5,9,7] [] [] t136392 = true := by
  decide +kernel
def t136391 : CertTree := (.dual 9999 [(667,p 0xa94730939441c834618830c2),(166,p 0x990730839439c834618830c2)] [])
theorem t136391_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,0,5,9,7] [] [] t136391 = true := by
  decide +kernel
def t136390 : CertTree := (.conflictDup 0 3 7 9)
theorem t136390_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,0,5,9,7] [] [] t136390 = true := by
  decide +kernel
def t136389 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136389_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,0,5,9,7] [10] [] t136389 = true := by
  decide +kernel
def t97573 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t97573_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,9,5,7,6] [] [] t97573 = true := by
  decide +kernel
def t97572 : CertTree := (.advance 4 6 t136420)
theorem t97572_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,0,5,7,6] [] [] t97572 = true := by
  dsimp only [t97572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136420_ok]
  decide +kernel
def t97571 : CertTree := (.conflictDup 0 3 8 10)
theorem t97571_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,0,5,7,6] [] [] t97571 = true := by
  decide +kernel
def t97570 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97570_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,0,5,7,6] [9] [] t97570 = true := by
  decide +kernel
def t97569 : CertTree := (.advance 3 5 t136419)
theorem t97569_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,9,5,7,6] [] [] t97569 = true := by
  dsimp only [t97569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136419_ok]
  decide +kernel
def t97568 : CertTree := (.advance 3 5 t136418)
theorem t97568_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,0,5,7,6] [] [] t97568 = true := by
  dsimp only [t97568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136418_ok]
  decide +kernel
def t97567 : CertTree := (.conflictDup 0 3 8 10)
theorem t97567_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,0,5,7,6] [] [] t97567 = true := by
  decide +kernel
def t97566 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97566_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,0,5,7,6] [9] [] t97566 = true := by
  decide +kernel
def t97565 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t97565_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,7,5,8,6] [] [] t97565 = true := by
  decide +kernel
def t97564 : CertTree := (.branch false t136415 [(2,t136416),(5,t136417)])
theorem t97564_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,7,5,8,6] [] [] t97564 = true := by
  dsimp only [t97564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136415_ok,t136416_ok,t136417_ok]
  decide +kernel
def t97563 : CertTree := (.conflictDup 0 3 7 9)
theorem t97563_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,7,5,8,6] [] [] t97563 = true := by
  decide +kernel
def t97562 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97562_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,7,5,8,6] [9] [] t97562 = true := by
  decide +kernel
def t97561 : CertTree := (.advance 3 5 t136414)
theorem t97561_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,5,9,6] [] [] t97561 = true := by
  dsimp only [t97561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136414_ok]
  decide +kernel
def t97560 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t97560_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,7,5,0,6] [] [] t97560 = true := by
  decide +kernel
def t97559 : CertTree := (.conflictDup 1 3 3 5)
theorem t97559_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,7,5,0,6] [] [] t97559 = true := by
  decide +kernel
def t97558 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97558_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,5,0,6] [9] [] t97558 = true := by
  decide +kernel
def t97557 : CertTree := (.branch false t136410 [(2,t136411),(3,t136412),(6,t136413)])
theorem t97557_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,0,5,8,6] [] [] t97557 = true := by
  dsimp only [t97557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136410_ok,t136411_ok,t136412_ok,t136413_ok]
  decide +kernel
def t97556 : CertTree := (.branch false t136406 [(2,t136407),(5,t136408),(6,t136409)])
theorem t97556_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,0,5,8,6] [] [] t97556 = true := by
  dsimp only [t97556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136406_ok,t136407_ok,t136408_ok,t136409_ok]
  decide +kernel
def t97555 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t97555_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,0,5,9,6] [] [] t97555 = true := by
  decide +kernel
def t97554 : CertTree := (.branch false t136402 [(3,t136403),(5,t136404),(8,t136405)])
theorem t97554_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,9,5,0,6] [] [] t97554 = true := by
  dsimp only [t97554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136402_ok,t136403_ok,t136404_ok,t136405_ok]
  decide +kernel
def t97553 : CertTree := (.conflictDup 0 3 4 6)
theorem t97553_ok : checkTreeNode 11 72 10 [3,1,7,0,2,9,0,5,0,6] [] [] t97553 = true := by
  decide +kernel
def t97552 : CertTree := (.conflictDup 0 3 3 5)
theorem t97552_ok : checkTreeNode 11 72 10 [3,1,7,9,2,0,0,5,0,6] [] [] t97552 = true := by
  decide +kernel
def t97551 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97551_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,0,5,0,6] [9] [] t97551 = true := by
  decide +kernel
def t97550 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t97550_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,9,5,6,7] [] [] t97550 = true := by
  decide +kernel
def t97549 : CertTree := (.conflictDup 3 5 7 9)
theorem t97549_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,0,5,6,7] [] [] t97549 = true := by
  decide +kernel
def t97548 : CertTree := (.conflictDup 0 3 8 10)
theorem t97548_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,0,5,6,7] [] [] t97548 = true := by
  decide +kernel
def t97547 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97547_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,0,5,6,7] [9] [] t97547 = true := by
  decide +kernel
def t97546 : CertTree := (.advance 3 5 t136401)
theorem t97546_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,9,5,6,7] [] [] t97546 = true := by
  dsimp only [t97546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136401_ok]
  decide +kernel
def t97545 : CertTree := (.conflictDup 4 6 7 9)
theorem t97545_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,0,5,6,7] [] [] t97545 = true := by
  decide +kernel
def t97544 : CertTree := (.conflictDup 0 3 8 10)
theorem t97544_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,0,5,6,7] [] [] t97544 = true := by
  decide +kernel
def t97543 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97543_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,0,5,6,7] [9] [] t97543 = true := by
  decide +kernel
def t97542 : CertTree := (.branch false t136397 [(2,t136398),(3,t136399),(6,t136400)])
theorem t97542_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,0,5,6,8] [] [] t97542 = true := by
  dsimp only [t97542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136397_ok,t136398_ok,t136399_ok,t136400_ok]
  decide +kernel
def t97541 : CertTree := (.branch false t136393 [(2,t136394),(5,t136395),(6,t136396)])
theorem t97541_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,0,5,6,8] [] [] t97541 = true := by
  dsimp only [t97541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136393_ok,t136394_ok,t136395_ok,t136396_ok]
  decide +kernel
def t97540 : CertTree := (.conflictDup 5 7 8 10)
theorem t97540_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,6,5,8,7] [] [] t97540 = true := by
  decide +kernel
def t97539 : CertTree := (.conflictDup 3 5 6 8)
theorem t97539_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,6,5,8,7] [] [] t97539 = true := by
  decide +kernel
def t97538 : CertTree := (.conflictDup 0 3 7 9)
theorem t97538_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,6,5,8,7] [] [] t97538 = true := by
  decide +kernel
def t97537 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97537_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,6,5,8,7] [9] [] t97537 = true := by
  decide +kernel
def t97536 : CertTree := (.branch false t136389 [(2,t136390),(3,t136391),(6,t136392)])
theorem t97536_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,5,9,7] [] [] t97536 = true := by
  dsimp only [t97536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136389_ok,t136390_ok,t136391_ok,t136392_ok]
  decide +kernel
def t97535 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t97535_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,9,5,0,7] [] [] t97535 = true := by
  decide +kernel
def t97534 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t97534_ok : checkTreeNode 11 72 10 [3,1,0,9,2,6,0,5,0,7] [] [] t97534 = true := by
  decide +kernel
def t97533 : CertTree := (.dual 9998 [(769,p 0x54a4a0a92730939478c41862083102),(1539,p 0x94a439ce)] [])
theorem t97533_ok : checkTreeNode 11 72 10 [3,1,9,0,2,6,0,5,0,7] [] [] t97533 = true := by
  decide +kernel
def t97532 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t97532_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,5,0,7] [9] [] t97532 = true := by
  decide +kernel
def t59800 : CertTree := (.conflictDup 6 8 8 10)
theorem t59800_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,8,5,7,6] [] [] t59800 = true := by
  decide +kernel
def t59799 : CertTree := (.branch false t97570 [(2,t97571),(3,t97572),(6,t97573)])
theorem t59799_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,0,5,7,6] [] [] t59799 = true := by
  dsimp only [t59799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97570_ok,t97571_ok,t97572_ok,t97573_ok]
  decide +kernel
def t59798 : CertTree := (.branch false t97566 [(2,t97567),(5,t97568),(6,t97569)])
theorem t59798_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,0,5,7,6] [] [] t59798 = true := by
  dsimp only [t59798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97566_ok,t97567_ok,t97568_ok,t97569_ok]
  decide +kernel
def t59797 : CertTree := (.conflictDup 0 3 7 9)
theorem t59797_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,0,5,7,6] [] [] t59797 = true := by
  decide +kernel
def t59796 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59796_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,0,5,7,6] [8] [] t59796 = true := by
  decide +kernel
def t59795 : CertTree := (.branch false t97562 [(2,t97563),(3,t97564),(5,t97565)])
theorem t59795_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,5,8,6] [] [] t59795 = true := by
  dsimp only [t59795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97562_ok,t97563_ok,t97564_ok,t97565_ok]
  decide +kernel
def t59794 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t59794_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,7,5,0,6] [] [] t59794 = true := by
  decide +kernel
def t59793 : CertTree := (.branch false t97558 [(2,t97559),(5,t97560),(8,t97561)])
theorem t59793_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,7,5,0,6] [] [] t59793 = true := by
  dsimp only [t59793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97558_ok,t97559_ok,t97560_ok,t97561_ok]
  decide +kernel
def t59792 : CertTree := (.conflictDup 0 3 6 8)
theorem t59792_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,7,5,0,6] [] [] t59792 = true := by
  decide +kernel
def t59791 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59791_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,5,0,6] [8] [] t59791 = true := by
  decide +kernel
def t59790 : CertTree := (.advance 4 6 t97557)
theorem t59790_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,5,8,6] [] [] t59790 = true := by
  dsimp only [t59790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97557_ok]
  decide +kernel
def t59789 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t59789_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,8,5,0,6] [] [] t59789 = true := by
  decide +kernel
def t59788 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59788_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,0,5,0,6] [] [] t59788 = true := by
  decide +kernel
def t59787 : CertTree := (.conflictDup 1 3 4 6)
theorem t59787_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,0,5,0,6] [] [] t59787 = true := by
  decide +kernel
def t59786 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t59786_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,5,0,6] [8] [] t59786 = true := by
  decide +kernel
def t59785 : CertTree := (.advance 3 5 t97556)
theorem t59785_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,5,8,6] [] [] t59785 = true := by
  dsimp only [t59785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97556_ok]
  decide +kernel
def t59784 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t59784_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,8,5,0,6] [] [] t59784 = true := by
  decide +kernel
def t59783 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59783_ok : checkTreeNode 11 72 9 [3,1,0,7,2,8,0,5,0,6] [] [] t59783 = true := by
  decide +kernel
def t59782 : CertTree := (.conflictDup 1 3 3 5)
theorem t59782_ok : checkTreeNode 11 72 9 [3,1,8,7,2,0,0,5,0,6] [] [] t59782 = true := by
  decide +kernel
def t59781 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59781_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,5,0,6] [8] [] t59781 = true := by
  decide +kernel
def t59780 : CertTree := (.branch false t97551 [(3,t97552),(5,t97553),(6,t97554),(8,t97555)])
theorem t59780_ok : checkTreeNode 11 72 9 [3,1,7,0,2,0,0,5,0,6] [] [] t59780 = true := by
  dsimp only [t59780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97551_ok,t97552_ok,t97553_ok,t97554_ok,t97555_ok]
  decide +kernel
def t59779 : CertTree := (.conflictDup 6 8 8 10)
theorem t59779_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,8,5,6,7] [] [] t59779 = true := by
  decide +kernel
def t59778 : CertTree := (.branch false t97547 [(2,t97548),(3,t97549),(6,t97550)])
theorem t59778_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,0,5,6,7] [] [] t59778 = true := by
  dsimp only [t59778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97547_ok,t97548_ok,t97549_ok,t97550_ok]
  decide +kernel
def t59777 : CertTree := (.branch false t97543 [(2,t97544),(5,t97545),(6,t97546)])
theorem t59777_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,0,5,6,7] [] [] t59777 = true := by
  dsimp only [t59777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97543_ok,t97544_ok,t97545_ok,t97546_ok]
  decide +kernel
def t59776 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t59776_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,0,5,6,7] [] [] t59776 = true := by
  decide +kernel
def t59775 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59775_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,0,5,6,7] [8] [] t59775 = true := by
  decide +kernel
def t59774 : CertTree := (.advance 4 6 t97542)
theorem t59774_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,5,6,8] [] [] t59774 = true := by
  dsimp only [t59774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97542_ok]
  decide +kernel
def t59773 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t59773_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,8,5,6,0] [] [] t59773 = true := by
  decide +kernel
def t59772 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59772_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,0,5,6,0] [] [] t59772 = true := by
  decide +kernel
def t59771 : CertTree := (.conflictDup 1 3 4 6)
theorem t59771_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,0,5,6,0] [] [] t59771 = true := by
  decide +kernel
def t59770 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t59770_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,5,6,0] [8] [] t59770 = true := by
  decide +kernel
def t59769 : CertTree := (.advance 3 5 t97541)
theorem t59769_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,5,6,8] [] [] t59769 = true := by
  dsimp only [t59769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97541_ok]
  decide +kernel
def t59768 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t59768_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,8,5,6,0] [] [] t59768 = true := by
  decide +kernel
def t59767 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59767_ok : checkTreeNode 11 72 9 [3,1,0,7,2,8,0,5,6,0] [] [] t59767 = true := by
  decide +kernel
def t59766 : CertTree := (.conflictDup 1 3 3 5)
theorem t59766_ok : checkTreeNode 11 72 9 [3,1,8,7,2,0,0,5,6,0] [] [] t59766 = true := by
  decide +kernel
def t59765 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t59765_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,5,6,0] [8] [] t59765 = true := by
  decide +kernel
def t59764 : CertTree := (.branch false t97537 [(2,t97538),(3,t97539),(5,t97540)])
theorem t59764_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,5,8,7] [] [] t59764 = true := by
  dsimp only [t59764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97537_ok,t97538_ok,t97539_ok,t97540_ok]
  decide +kernel
def t59763 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29261492913c718830c2),(2,p 0xa92940b1c318818c2)] [])
theorem t59763_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,6,5,0,7] [] [] t59763 = true := by
  decide +kernel
def t59762 : CertTree := (.dual 10000 [(889,p 0x54a4a0524e4c831441882c518828c2),(222,p 0x54a4a0524e44631431882c518828c2),(2445,p 0x4a52)] [])
theorem t59762_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,6,5,0,7] [] [] t59762 = true := by
  decide +kernel
def t59761 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t59761_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,6,5,0,7] [] [] t59761 = true := by
  decide +kernel
def t59760 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59760_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,5,0,7] [8] [] t59760 = true := by
  decide +kernel
def t59759 : CertTree := (.branch false t97532 [(2,t97533),(3,t97534),(6,t97535),(8,t97536)])
theorem t59759_ok : checkTreeNode 11 72 9 [3,1,0,0,2,6,0,5,0,7] [] [] t59759 = true := by
  dsimp only [t59759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97532_ok,t97533_ok,t97534_ok,t97535_ok,t97536_ok]
  decide +kernel
def t30429 : CertTree := (.branch false t59796 [(2,t59797),(3,t59798),(5,t59799),(6,t59800)])
theorem t30429_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,5,7,6] [] [] t30429 = true := by
  dsimp only [t30429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59796_ok,t59797_ok,t59798_ok,t59799_ok,t59800_ok]
  decide +kernel
def t30428 : CertTree := (.branch false t59791 [(2,t59792),(3,t59793),(5,t59794),(8,t59795)])
theorem t30428_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,7,5,0,6] [] [] t30428 = true := by
  dsimp only [t30428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59791_ok,t59792_ok,t59793_ok,t59794_ok,t59795_ok]
  decide +kernel
def t30427 : CertTree := (.branch false t59786 [(2,t59787),(3,t59788),(6,t59789),(8,t59790)])
theorem t30427_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,0,5,0,6] [] [] t30427 = true := by
  dsimp only [t30427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59786_ok,t59787_ok,t59788_ok,t59789_ok,t59790_ok]
  decide +kernel
def t30426 : CertTree := (.branch false t59781 [(2,t59782),(5,t59783),(6,t59784),(8,t59785)])
theorem t30426_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,0,5,0,6] [] [] t30426 = true := by
  dsimp only [t30426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59781_ok,t59782_ok,t59783_ok,t59784_ok,t59785_ok]
  decide +kernel
def t30425 : CertTree := (.advance 1 3 t59780)
theorem t30425_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,0,5,0,6] [] [] t30425 = true := by
  dsimp only [t30425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59780_ok]
  decide +kernel
def t30424 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t30424_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,5,0,6] [7] [] t30424 = true := by
  decide +kernel
def t30423 : CertTree := (.branch false t59775 [(2,t59776),(3,t59777),(5,t59778),(6,t59779)])
theorem t30423_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,5,6,7] [] [] t30423 = true := by
  dsimp only [t30423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59775_ok,t59776_ok,t59777_ok,t59778_ok,t59779_ok]
  decide +kernel
def t30422 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t30422_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,7,5,6,0] [] [] t30422 = true := by
  decide +kernel
def t30421 : CertTree := (.branch false t59770 [(2,t59771),(3,t59772),(6,t59773),(9,t59774)])
theorem t30421_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,0,5,6,0] [] [] t30421 = true := by
  dsimp only [t30421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59770_ok,t59771_ok,t59772_ok,t59773_ok,t59774_ok]
  decide +kernel
def t30420 : CertTree := (.branch false t59765 [(2,t59766),(5,t59767),(6,t59768),(9,t59769)])
theorem t30420_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,0,5,6,0] [] [] t30420 = true := by
  dsimp only [t30420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59765_ok,t59766_ok,t59767_ok,t59768_ok,t59769_ok]
  decide +kernel
def t30419 : CertTree := (.conflictDup 0 3 7 9)
theorem t30419_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,0,5,6,0] [] [] t30419 = true := by
  decide +kernel
def t30418 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t30418_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,5,6,0] [7] [] t30418 = true := by
  decide +kernel
def t30417 : CertTree := (.branch false t59760 [(2,t59761),(3,t59762),(5,t59763),(8,t59764)])
theorem t30417_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,5,0,7] [] [] t30417 = true := by
  dsimp only [t30417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59760_ok,t59761_ok,t59762_ok,t59763_ok,t59764_ok]
  decide +kernel
def t30416 : CertTree := (.dual 10000 [(667,p 0x15294914a40a51c992628f2c518828c2),(333,p 0x15294914a40a51c890628b2c518828c2),(333,p 0xa94a48a52078e628b1c318818c2)] [])
theorem t30416_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,5,7,0] [] [] t30416 = true := by
  decide +kernel
def t30415 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t30415_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,6,5,0,0] [] [] t30415 = true := by
  decide +kernel
def t30414 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t30414_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,6,5,0,0] [] [] t30414 = true := by
  decide +kernel
def t30413 : CertTree := (.conflictDup 0 3 6 8)
theorem t30413_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,6,5,0,0] [] [] t30413 = true := by
  decide +kernel
def t30412 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t30412_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,5,0,0] [7] [] t30412 = true := by
  decide +kernel
def t30411 : CertTree := (.advance 4 6 t59759)
theorem t30411_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,5,0,7] [] [] t30411 = true := by
  dsimp only [t30411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59759_ok]
  decide +kernel
def t30410 : CertTree := (.dual 10002 [(729,p 0x15294914a41524e612728f34618830c2),(261,p 0x15294914a41320e610728b1c318818c2),(156,p 0xa52839ce1c318818c2),(6146,p 0x5294)] [])
theorem t30410_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,5,7,0] [] [] t30410 = true := by
  decide +kernel
def t30409 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t30409_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,7,5,0,0] [] [] t30409 = true := by
  decide +kernel
def t30408 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t30408_ok : checkTreeNode 11 72 8 [3,1,0,7,2,6,0,5,0,0] [] [] t30408 = true := by
  decide +kernel
def t30407 : CertTree := (.conflictDup 1 3 4 6)
theorem t30407_ok : checkTreeNode 11 72 8 [3,1,7,0,2,6,0,5,0,0] [] [] t30407 = true := by
  decide +kernel
def t30406 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t30406_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,5,0,0] [7] [] t30406 = true := by
  decide +kernel
def t12595 : CertTree := (.branch false t30424 [(2,t30425),(3,t30426),(5,t30427),(6,t30428),(8,t30429)])
theorem t12595_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,5,0,6] [] [] t12595 = true := by
  dsimp only [t12595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30424_ok,t30425_ok,t30426_ok,t30427_ok,t30428_ok,t30429_ok]
  decide +kernel
def t12594 : CertTree := (.branch false t30418 [(2,t30419),(3,t30420),(5,t30421),(6,t30422),(9,t30423)])
theorem t12594_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,5,6,0] [] [] t12594 = true := by
  dsimp only [t12594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30418_ok,t30419_ok,t30420_ok,t30421_ok,t30422_ok,t30423_ok]
  decide +kernel
def t12593 : CertTree := (.branch false t30412 [(2,t30413),(3,t30414),(5,t30415),(8,t30416),(9,t30417)])
theorem t12593_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,6,5,0,0] [] [] t12593 = true := by
  dsimp only [t12593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30412_ok,t30413_ok,t30414_ok,t30415_ok,t30416_ok,t30417_ok]
  decide +kernel
def t12592 : CertTree := (.branch false t30406 [(2,t30407),(3,t30408),(6,t30409),(8,t30410),(9,t30411)])
theorem t12592_ok : checkTreeNode 11 72 7 [3,1,0,0,2,6,0,5,0,0] [] [] t12592 = true := by
  dsimp only [t12592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30406_ok,t30407_ok,t30408_ok,t30409_ok,t30410_ok,t30411_ok]
  decide +kernel
def t12591 : CertTree := (.dual 9999 [(370,p 0x2aa9494154c831441882c518828c2),(741,p 0x2aa94941544731439882c518828c2),(1111,p 0x5494a4318c),(1852,p 0x2a4a52)] [])
theorem t12591_ok : checkTreeNode 11 72 7 [3,1,0,6,2,0,0,5,0,0] [] [] t12591 = true := by
  decide +kernel
def t12590 : CertTree := (.dual 10003 [(870,p 0x2aa94941344731468a41852082902),(1304,p 0x2a99294113463142108),(869,p 0xaa64a503c63182108),(1305,p 0x1525291e318c),(3913,p 0x5294)] [])
theorem t12590_ok : checkTreeNode 11 72 7 [3,1,6,0,2,0,0,5,0,0] [] [] t12590 = true := by
  decide +kernel
def t12589 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t12589_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,5,0,0] [6] [] t12589 = true := by
  decide +kernel
def t4031 : CertTree := (.dual 10002 [(1429,p 0x5554d11ce61a58841842082102),(2857,p 0x55344f1ce6162108),(2857,p 0x154c8420294a)] [])
theorem t4031_ok : checkTreeNode 11 72 6 [3,1,5,0,0,2,0,0,0,0] [] [] t4031 = true := by
  decide +kernel
def t4030 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f34518828c2),(2,p 0xaaaaaa41cc3cd2c418820c2),(2,p 0xaaaa9e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t4030_ok : checkTreeNode 11 72 6 [3,1,0,0,0,2,0,0,0,0] [5] [] t4030 = true := by
  decide +kernel
def t3952 : CertTree := (.branch false t12589 [(2,t12590),(3,t12591),(5,t12592),(6,t12593),(8,t12594),(9,t12595)])
theorem t3952_ok : checkTreeNode 11 72 6 [3,1,0,0,2,0,0,5,0,0] [] [] t3952 = true := by
  dsimp only [t3952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12589_ok,t12590_ok,t12591_ok,t12592_ok,t12593_ok,t12594_ok,t12595_ok]
  decide +kernel
end Pure11L72
