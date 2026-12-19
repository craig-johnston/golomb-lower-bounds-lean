import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222538 : CertTree := (.conflictDup 1 4 6 9)
theorem t222538_ok : checkTreeNode 11 72 15 [1,3,14,8,11,5,12,6,7,2] [10] [] t222538 = true := by
  decide +kernel
def t222537 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222537_ok : checkTreeNode 11 72 15 [1,3,0,8,11,5,12,6,7,2] [14,10] [] t222537 = true := by
  decide +kernel
def t212525 : CertTree := (.branch false t222537 [(2,t222538)])
theorem t212525_ok : checkTreeNode 11 72 14 [1,3,0,8,11,5,12,6,7,2] [10] [] t212525 = true := by
  dsimp only [t212525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222537_ok,t222538_ok]
  decide +kernel
def t192778 : CertTree := (.advance 7 9 t212525)
theorem t192778_ok : checkTreeNode 11 72 13 [1,3,0,8,11,5,12,6,7,2] [10] [] t192778 = true := by
  dsimp only [t192778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212525_ok]
  decide +kernel
def t192777 : CertTree := (.conflictDup 1 3 7 10)
theorem t192777_ok : checkTreeNode 11 72 13 [1,3,12,8,11,5,0,6,7,2] [10] [] t192777 = true := by
  decide +kernel
def t192776 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192776_ok : checkTreeNode 11 72 13 [1,3,0,8,11,5,0,6,7,2] [12,10] [] t192776 = true := by
  decide +kernel
def t192775 : CertTree := (.conflictDup 5 7 8 10)
theorem t192775_ok : checkTreeNode 11 72 13 [1,3,7,0,8,5,9,6,12,2] [] [] t192775 = true := by
  decide +kernel
def t192774 : CertTree := (.conflictDup 3 5 5 8)
theorem t192774_ok : checkTreeNode 11 72 13 [1,3,7,12,8,5,9,6,0,2] [] [] t192774 = true := by
  decide +kernel
def t192773 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192773_ok : checkTreeNode 11 72 13 [1,3,7,0,8,5,9,6,0,2] [12] [] t192773 = true := by
  decide +kernel
def t192772 : CertTree := (.conflictDup 0 4 7 10)
theorem t192772_ok : checkTreeNode 11 72 13 [1,3,7,9,8,5,0,6,12,2] [] [] t192772 = true := by
  decide +kernel
def t192771 : CertTree := (.conflictDup 3 5 5 7)
theorem t192771_ok : checkTreeNode 11 72 13 [1,3,7,9,8,5,12,6,0,2] [] [] t192771 = true := by
  decide +kernel
def t192770 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192770_ok : checkTreeNode 11 72 13 [1,3,7,9,8,5,0,6,0,2] [12] [] t192770 = true := by
  decide +kernel
def t192769 : CertTree := (.conflictDup 4 6 8 10)
theorem t192769_ok : checkTreeNode 11 72 13 [1,3,7,8,9,5,0,6,12,2] [] [] t192769 = true := by
  decide +kernel
def t192768 : CertTree := (.conflictDup 1 4 6 8)
theorem t192768_ok : checkTreeNode 11 72 13 [1,3,7,8,9,5,12,6,0,2] [] [] t192768 = true := by
  decide +kernel
def t192767 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192767_ok : checkTreeNode 11 72 13 [1,3,7,8,9,5,0,6,0,2] [12] [] t192767 = true := by
  decide +kernel
def t163597 : CertTree := (.dual 10002 [(667,p 0x1e314824418820c2),(2000,p 0x1a29481c318818c2)] [])
theorem t163597_ok : checkTreeNode 11 72 12 [1,3,0,8,0,5,11,6,7,2] [10] [] t163597 = true := by
  decide +kernel
def t163596 : CertTree := (.branch false t192776 [(2,t192777),(6,t192778)])
theorem t163596_ok : checkTreeNode 11 72 12 [1,3,0,8,11,5,0,6,7,2] [10] [] t163596 = true := by
  dsimp only [t163596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192776_ok,t192777_ok,t192778_ok]
  decide +kernel
def t163595 : CertTree := (.conflictDup 0 3 7 10)
theorem t163595_ok : checkTreeNode 11 72 12 [1,3,11,8,0,5,0,6,7,2] [10] [] t163595 = true := by
  decide +kernel
def t163594 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163594_ok : checkTreeNode 11 72 12 [1,3,0,8,0,5,0,6,7,2] [11,10] [] t163594 = true := by
  decide +kernel
def t163593 : CertTree := (.conflictDup 4 6 7 10)
theorem t163593_ok : checkTreeNode 11 72 12 [1,3,0,9,11,5,7,6,8,2] [] [] t163593 = true := by
  decide +kernel
def t163592 : CertTree := (.conflictDup 1 3 7 9)
theorem t163592_ok : checkTreeNode 11 72 12 [1,3,11,9,0,5,7,6,8,2] [] [] t163592 = true := by
  decide +kernel
def t163591 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163591_ok : checkTreeNode 11 72 12 [1,3,0,9,0,5,7,6,8,2] [11] [] t163591 = true := by
  decide +kernel
def t163590 : CertTree := (.conflictDup 5 7 7 10)
theorem t163590_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,11,6,8,2] [9] [] t163590 = true := by
  decide +kernel
def t163589 : CertTree := (.conflictDup 4 6 7 10)
theorem t163589_ok : checkTreeNode 11 72 12 [1,3,0,7,11,5,0,6,8,2] [9] [] t163589 = true := by
  decide +kernel
def t163588 : CertTree := (.conflictDup 1 3 7 9)
theorem t163588_ok : checkTreeNode 11 72 12 [1,3,11,7,0,5,0,6,8,2] [9] [] t163588 = true := by
  decide +kernel
def t163587 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163587_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,0,6,8,2] [11,9] [] t163587 = true := by
  decide +kernel
def t163586 : CertTree := (.conflictDup 5 7 7 9)
theorem t163586_ok : checkTreeNode 11 72 12 [1,3,0,7,8,5,11,6,10,2] [9] [] t163586 = true := by
  decide +kernel
def t163585 : CertTree := (.conflictDup 2 4 7 10)
theorem t163585_ok : checkTreeNode 11 72 12 [1,3,11,7,8,5,0,6,10,2] [9] [] t163585 = true := by
  decide +kernel
def t163584 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163584_ok : checkTreeNode 11 72 12 [1,3,0,7,8,5,0,6,10,2] [11,9] [] t163584 = true := by
  decide +kernel
def t163583 : CertTree := (.branch false t192773 [(3,t192774),(8,t192775)])
theorem t163583_ok : checkTreeNode 11 72 12 [1,3,7,0,8,5,9,6,0,2] [] [] t163583 = true := by
  dsimp only [t163583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192773_ok,t192774_ok,t192775_ok]
  decide +kernel
def t163582 : CertTree := (.branch false t192770 [(6,t192771),(8,t192772)])
theorem t163582_ok : checkTreeNode 11 72 12 [1,3,7,9,8,5,0,6,0,2] [] [] t163582 = true := by
  dsimp only [t163582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192770_ok,t192771_ok,t192772_ok]
  decide +kernel
def t163581 : CertTree := (.branch false t192767 [(6,t192768),(8,t192769)])
theorem t163581_ok : checkTreeNode 11 72 12 [1,3,7,8,9,5,0,6,0,2] [] [] t163581 = true := by
  dsimp only [t163581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192767_ok,t192768_ok,t192769_ok]
  decide +kernel
def t127117 : CertTree := (.conflictDup 5 7 7 10)
theorem t127117_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,10,6,7,2] [] [] t127117 = true := by
  decide +kernel
def t127116 : CertTree := (.conflictDup 4 6 7 10)
theorem t127116_ok : checkTreeNode 11 72 11 [1,3,0,8,10,5,0,6,7,2] [] [] t127116 = true := by
  decide +kernel
def t127115 : CertTree := (.conflictDup 1 3 7 9)
theorem t127115_ok : checkTreeNode 11 72 11 [1,3,10,8,0,5,0,6,7,2] [] [] t127115 = true := by
  decide +kernel
def t127114 : CertTree := (.branch false t163594 [(2,t163595),(4,t163596),(6,t163597)])
theorem t127114_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,0,6,7,2] [10] [] t127114 = true := by
  dsimp only [t127114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163594_ok,t163595_ok,t163596_ok,t163597_ok]
  decide +kernel
def t127113 : CertTree := (.branch false t163591 [(2,t163592),(4,t163593)])
theorem t127113_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,7,6,8,2] [] [] t127113 = true := by
  dsimp only [t127113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163591_ok,t163592_ok,t163593_ok]
  decide +kernel
def t127112 : CertTree := (.conflictDup 4 6 7 9)
theorem t127112_ok : checkTreeNode 11 72 11 [1,3,0,8,10,5,7,6,9,2] [] [] t127112 = true := by
  decide +kernel
def t127111 : CertTree := (.conflictDup 0 4 6 9)
theorem t127111_ok : checkTreeNode 11 72 11 [1,3,10,8,0,5,7,6,9,2] [] [] t127111 = true := by
  decide +kernel
def t127110 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127110_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,7,6,9,2] [10] [] t127110 = true := by
  decide +kernel
def t127109 : CertTree := (.conflictDup 5 7 8 10)
theorem t127109_ok : checkTreeNode 11 72 11 [1,3,0,8,9,5,7,6,10,2] [] [] t127109 = true := by
  decide +kernel
def t127108 : CertTree := (.conflictDup 1 3 6 8)
theorem t127108_ok : checkTreeNode 11 72 11 [1,3,10,8,9,5,7,6,0,2] [] [] t127108 = true := by
  decide +kernel
def t127107 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127107_ok : checkTreeNode 11 72 11 [1,3,0,8,9,5,7,6,0,2] [10] [] t127107 = true := by
  decide +kernel
def t127106 : CertTree := (.conflictDup 3 5 7 10)
theorem t127106_ok : checkTreeNode 11 72 11 [1,3,0,10,7,5,8,6,9,2] [] [] t127106 = true := by
  decide +kernel
def t127105 : CertTree := (.conflictDup 0 3 6 8)
theorem t127105_ok : checkTreeNode 11 72 11 [1,3,10,0,7,5,8,6,9,2] [] [] t127105 = true := by
  decide +kernel
def t127104 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t127104_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,8,6,9,2] [10] [] t127104 = true := by
  decide +kernel
def t127103 : CertTree := (.conflictDup 4 6 8 10)
theorem t127103_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,8,6,10,2] [] [] t127103 = true := by
  decide +kernel
def t127102 : CertTree := (.conflictDup 0 3 6 8)
theorem t127102_ok : checkTreeNode 11 72 11 [1,3,10,9,7,5,8,6,0,2] [] [] t127102 = true := by
  decide +kernel
def t127101 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127101_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,8,6,0,2] [10] [] t127101 = true := by
  decide +kernel
def t127100 : CertTree := (.conflictDup 4 6 8 10)
theorem t127100_ok : checkTreeNode 11 72 11 [1,3,0,8,7,5,0,6,10,2] [9] [] t127100 = true := by
  decide +kernel
def t127099 : CertTree := (.conflictDup 3 5 5 7)
theorem t127099_ok : checkTreeNode 11 72 11 [1,3,0,8,7,5,10,6,0,2] [9] [] t127099 = true := by
  decide +kernel
def t127098 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127098_ok : checkTreeNode 11 72 11 [1,3,10,8,7,5,0,6,0,2] [9] [] t127098 = true := by
  decide +kernel
def t127097 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127097_ok : checkTreeNode 11 72 11 [1,3,0,8,7,5,0,6,0,2] [10,9] [] t127097 = true := by
  decide +kernel
def t127096 : CertTree := (.conflictDup 4 6 8 10)
theorem t127096_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,6,10,2] [8] [] t127096 = true := by
  decide +kernel
def t127095 : CertTree := (.conflictDup 3 5 6 8)
theorem t127095_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,10,6,0,2] [8] [] t127095 = true := by
  decide +kernel
def t127094 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127094_ok : checkTreeNode 11 72 11 [1,3,10,9,7,5,0,6,0,2] [8] [] t127094 = true := by
  decide +kernel
def t127093 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127093_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,6,0,2] [10,8] [] t127093 = true := by
  decide +kernel
def t127092 : CertTree := (.branch false t163587 [(2,t163588),(4,t163589),(6,t163590)])
theorem t127092_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,6,8,2] [9] [] t127092 = true := by
  dsimp only [t127092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163587_ok,t163588_ok,t163589_ok,t163590_ok]
  decide +kernel
def t127091 : CertTree := (.conflictDup 3 5 7 10)
theorem t127091_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,8,6,9,2] [] [] t127091 = true := by
  decide +kernel
def t127090 : CertTree := (.conflictDup 2 4 7 10)
theorem t127090_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,8,6,9,2] [] [] t127090 = true := by
  decide +kernel
def t127089 : CertTree := (.dual 8 [(1,p 0x1e314824418820c2),(2,p 0x529418c6)] [])
theorem t127089_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,8,6,9,2] [10] [] t127089 = true := by
  decide +kernel
def t127088 : CertTree := (.branch false t163584 [(2,t163585),(6,t163586)])
theorem t127088_ok : checkTreeNode 11 72 11 [1,3,0,7,8,5,0,6,10,2] [9] [] t127088 = true := by
  dsimp only [t127088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163584_ok,t163585_ok,t163586_ok]
  decide +kernel
def t127087 : CertTree := (.conflictDup 3 5 5 7)
theorem t127087_ok : checkTreeNode 11 72 11 [1,3,0,7,8,5,10,6,0,2] [9] [] t127087 = true := by
  decide +kernel
def t127086 : CertTree := (.conflictDup 1 3 4 6)
theorem t127086_ok : checkTreeNode 11 72 11 [1,3,10,7,8,5,0,6,0,2] [9] [] t127086 = true := by
  decide +kernel
def t127085 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127085_ok : checkTreeNode 11 72 11 [1,3,0,7,8,5,0,6,0,2] [10,9] [] t127085 = true := by
  decide +kernel
def t127084 : CertTree := (.conflictDup 0 3 8 10)
theorem t127084_ok : checkTreeNode 11 72 11 [1,3,8,7,9,5,0,6,10,2] [] [] t127084 = true := by
  decide +kernel
def t127083 : CertTree := (.conflictDup 3 5 6 8)
theorem t127083_ok : checkTreeNode 11 72 11 [1,3,8,7,9,5,10,6,0,2] [] [] t127083 = true := by
  decide +kernel
def t127082 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127082_ok : checkTreeNode 11 72 11 [1,3,8,7,9,5,0,6,0,2] [10] [] t127082 = true := by
  decide +kernel
def t127081 : CertTree := (.conflictDup 5 7 7 9)
theorem t127081_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,10,6,9,2] [8] [] t127081 = true := by
  decide +kernel
def t127080 : CertTree := (.conflictDup 3 5 7 10)
theorem t127080_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,0,6,9,2] [8] [] t127080 = true := by
  decide +kernel
def t127079 : CertTree := (.conflictDup 2 4 7 10)
theorem t127079_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,0,6,9,2] [8] [] t127079 = true := by
  decide +kernel
def t127078 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127078_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,6,9,2] [10,8] [] t127078 = true := by
  decide +kernel
def t127077 : CertTree := (.conflictDup 3 5 7 9)
theorem t127077_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,6,10,2] [8] [] t127077 = true := by
  decide +kernel
def t127076 : CertTree := (.conflictDup 3 5 6 8)
theorem t127076_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,10,6,0,2] [8] [] t127076 = true := by
  decide +kernel
def t127075 : CertTree := (.conflictDup 0 3 4 6)
theorem t127075_ok : checkTreeNode 11 72 11 [1,3,10,7,9,5,0,6,0,2] [8] [] t127075 = true := by
  decide +kernel
def t127074 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127074_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,6,0,2] [10,8] [] t127074 = true := by
  decide +kernel
def t127073 : CertTree := (.advance 0 3 t163583)
theorem t127073_ok : checkTreeNode 11 72 11 [1,3,7,0,8,5,9,6,0,2] [] [] t127073 = true := by
  dsimp only [t127073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163583_ok]
  decide +kernel
def t127072 : CertTree := (.advance 0 3 t163582)
theorem t127072_ok : checkTreeNode 11 72 11 [1,3,7,9,8,5,0,6,0,2] [] [] t127072 = true := by
  dsimp only [t127072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163582_ok]
  decide +kernel
def t127071 : CertTree := (.advance 0 3 t163581)
theorem t127071_ok : checkTreeNode 11 72 11 [1,3,7,8,9,5,0,6,0,2] [] [] t127071 = true := by
  dsimp only [t127071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163581_ok]
  decide +kernel
def t87910 : CertTree := (.branch false t127114 [(2,t127115),(4,t127116),(6,t127117)])
theorem t87910_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,0,6,7,2] [] [] t87910 = true := by
  dsimp only [t87910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127114_ok,t127115_ok,t127116_ok,t127117_ok]
  decide +kernel
def t87909 : CertTree := (.conflictDup 4 6 7 9)
theorem t87909_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,7,6,8,2] [] [] t87909 = true := by
  decide +kernel
def t87908 : CertTree := (.advance 8 10 t127113)
theorem t87908_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,7,6,8,2] [] [] t87908 = true := by
  dsimp only [t87908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127113_ok]
  decide +kernel
def t87907 : CertTree := (.conflictDup 0 3 6 8)
theorem t87907_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,7,6,8,2] [] [] t87907 = true := by
  decide +kernel
def t87906 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t87906_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,7,6,8,2] [9] [] t87906 = true := by
  decide +kernel
def t87905 : CertTree := (.branch false t127110 [(2,t127111),(4,t127112)])
theorem t87905_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,7,6,9,2] [] [] t87905 = true := by
  dsimp only [t87905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127110_ok,t127111_ok,t127112_ok]
  decide +kernel
def t87904 : CertTree := (.branch false t127107 [(2,t127108),(8,t127109)])
theorem t87904_ok : checkTreeNode 11 72 10 [1,3,0,8,9,5,7,6,0,2] [] [] t87904 = true := by
  dsimp only [t87904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127107_ok,t127108_ok,t127109_ok]
  decide +kernel
def t87903 : CertTree := (.conflictDup 0 3 6 8)
theorem t87903_ok : checkTreeNode 11 72 10 [1,3,9,8,0,5,7,6,0,2] [] [] t87903 = true := by
  decide +kernel
def t87902 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t87902_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,7,6,0,2] [9] [] t87902 = true := by
  decide +kernel
def t87901 : CertTree := (.conflictDup 5 7 7 9)
theorem t87901_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,9,6,8,2] [] [] t87901 = true := by
  decide +kernel
def t87900 : CertTree := (.conflictDup 3 5 7 10)
theorem t87900_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,0,6,8,2] [] [] t87900 = true := by
  decide +kernel
def t87899 : CertTree := (.conflictDup 1 3 4 6)
theorem t87899_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,0,6,8,2] [] [] t87899 = true := by
  decide +kernel
def t87898 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t87898_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,6,8,2] [9] [] t87898 = true := by
  decide +kernel
def t87897 : CertTree := (.branch false t127104 [(2,t127105),(3,t127106)])
theorem t87897_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,8,6,9,2] [] [] t87897 = true := by
  dsimp only [t87897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127104_ok,t127105_ok,t127106_ok]
  decide +kernel
def t87896 : CertTree := (.branch false t127101 [(2,t127102),(8,t127103)])
theorem t87896_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,8,6,0,2] [] [] t87896 = true := by
  dsimp only [t87896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127101_ok,t127102_ok,t127103_ok]
  decide +kernel
def t87895 : CertTree := (.conflictDup 0 3 5 7)
theorem t87895_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,8,6,0,2] [] [] t87895 = true := by
  decide +kernel
def t87894 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87894_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,8,6,0,2] [9] [] t87894 = true := by
  decide +kernel
def t87893 : CertTree := (.conflictDup 3 5 7 9)
theorem t87893_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,0,6,9,2] [] [] t87893 = true := by
  decide +kernel
def t87892 : CertTree := (.conflictDup 3 5 6 8)
theorem t87892_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,9,6,0,2] [] [] t87892 = true := by
  decide +kernel
def t87891 : CertTree := (.conflictDup 1 3 4 6)
theorem t87891_ok : checkTreeNode 11 72 10 [1,3,9,8,7,5,0,6,0,2] [] [] t87891 = true := by
  decide +kernel
def t87890 : CertTree := (.branch false t127097 [(2,t127098),(6,t127099),(8,t127100)])
theorem t87890_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,0,6,0,2] [9] [] t87890 = true := by
  dsimp only [t87890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127097_ok,t127098_ok,t127099_ok,t127100_ok]
  decide +kernel
def t87889 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t87889_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,6,9,2] [8] [] t87889 = true := by
  decide +kernel
def t87888 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87888_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,9,6,0,2] [8] [] t87888 = true := by
  decide +kernel
def t87887 : CertTree := (.branch false t127093 [(2,t127094),(6,t127095),(8,t127096)])
theorem t87887_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,0,6,0,2] [8] [] t87887 = true := by
  dsimp only [t87887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127093_ok,t127094_ok,t127095_ok,t127096_ok]
  decide +kernel
def t87886 : CertTree := (.conflictDup 1 3 4 6)
theorem t87886_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,0,6,0,2] [8] [] t87886 = true := by
  decide +kernel
def t87885 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t87885_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,6,0,2] [9,8] [] t87885 = true := by
  decide +kernel
def t87884 : CertTree := (.conflictDup 5 7 7 9)
theorem t87884_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,9,6,8,2] [] [] t87884 = true := by
  decide +kernel
def t87883 : CertTree := (.conflictDup 3 5 7 10)
theorem t87883_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,0,6,8,2] [] [] t87883 = true := by
  decide +kernel
def t87882 : CertTree := (.conflictDup 2 4 7 10)
theorem t87882_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,0,6,8,2] [] [] t87882 = true := by
  decide +kernel
def t87881 : CertTree := (.advance 8 10 t127092)
theorem t87881_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,6,8,2] [9] [] t87881 = true := by
  dsimp only [t87881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127092_ok]
  decide +kernel
def t87880 : CertTree := (.branch false t127089 [(2,t127090),(4,t127091)])
theorem t87880_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,8,6,9,2] [] [] t87880 = true := by
  dsimp only [t87880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127089_ok,t127090_ok,t127091_ok]
  decide +kernel
def t87879 : CertTree := (.conflictDup 4 6 6 8)
theorem t87879_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,8,6,0,2] [] [] t87879 = true := by
  decide +kernel
def t87878 : CertTree := (.conflictDup 1 4 5 8)
theorem t87878_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,8,6,0,2] [] [] t87878 = true := by
  decide +kernel
def t87877 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87877_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,8,6,0,2] [9] [] t87877 = true := by
  decide +kernel
def t87876 : CertTree := (.conflictDup 3 5 7 9)
theorem t87876_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,0,6,9,2] [] [] t87876 = true := by
  decide +kernel
def t87875 : CertTree := (.conflictDup 3 5 6 8)
theorem t87875_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,9,6,0,2] [] [] t87875 = true := by
  decide +kernel
def t87874 : CertTree := (.conflictDup 0 3 4 6)
theorem t87874_ok : checkTreeNode 11 72 10 [1,3,9,7,8,5,0,6,0,2] [] [] t87874 = true := by
  decide +kernel
def t87873 : CertTree := (.branch false t127085 [(2,t127086),(6,t127087),(8,t127088)])
theorem t87873_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,0,6,0,2] [9] [] t87873 = true := by
  dsimp only [t87873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127085_ok,t127086_ok,t127087_ok,t127088_ok]
  decide +kernel
def t87872 : CertTree := (.conflictDup 1 3 8 10)
theorem t87872_ok : checkTreeNode 11 72 10 [1,3,8,7,0,5,0,6,9,2] [] [] t87872 = true := by
  decide +kernel
def t87871 : CertTree := (.conflictDup 2 4 6 8)
theorem t87871_ok : checkTreeNode 11 72 10 [1,3,8,7,0,5,9,6,0,2] [] [] t87871 = true := by
  decide +kernel
def t87870 : CertTree := (.branch false t127082 [(6,t127083),(8,t127084)])
theorem t87870_ok : checkTreeNode 11 72 10 [1,3,8,7,9,5,0,6,0,2] [] [] t87870 = true := by
  dsimp only [t87870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127082_ok,t127083_ok,t127084_ok]
  decide +kernel
def t87869 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87869_ok : checkTreeNode 11 72 10 [1,3,8,7,0,5,0,6,0,2] [9] [] t87869 = true := by
  decide +kernel
def t87868 : CertTree := (.branch false t127078 [(2,t127079),(4,t127080),(6,t127081)])
theorem t87868_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,6,9,2] [8] [] t87868 = true := by
  dsimp only [t87868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127078_ok,t127079_ok,t127080_ok,t127081_ok]
  decide +kernel
def t87867 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87867_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,9,6,0,2] [8] [] t87867 = true := by
  decide +kernel
def t87866 : CertTree := (.branch false t127074 [(2,t127075),(6,t127076),(8,t127077)])
theorem t87866_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,0,6,0,2] [8] [] t87866 = true := by
  dsimp only [t87866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127074_ok,t127075_ok,t127076_ok,t127077_ok]
  decide +kernel
def t87865 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87865_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,0,6,0,2] [8] [] t87865 = true := by
  decide +kernel
def t87864 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t87864_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,6,0,2] [9,8] [] t87864 = true := by
  decide +kernel
def t87863 : CertTree := (.conflictDup 0 3 8 10)
theorem t87863_ok : checkTreeNode 11 72 10 [1,3,7,0,0,5,8,6,9,2] [] [] t87863 = true := by
  decide +kernel
def t87862 : CertTree := (.conflictDup 4 6 6 8)
theorem t87862_ok : checkTreeNode 11 72 10 [1,3,7,0,9,5,8,6,0,2] [] [] t87862 = true := by
  decide +kernel
def t87861 : CertTree := (.conflictDup 1 4 5 8)
theorem t87861_ok : checkTreeNode 11 72 10 [1,3,7,9,0,5,8,6,0,2] [] [] t87861 = true := by
  decide +kernel
def t87860 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t87860_ok : checkTreeNode 11 72 10 [1,3,7,0,0,5,8,6,0,2] [9] [] t87860 = true := by
  decide +kernel
def t87859 : CertTree := (.conflictDup 0 3 8 10)
theorem t87859_ok : checkTreeNode 11 72 10 [1,3,7,0,8,5,0,6,9,2] [] [] t87859 = true := by
  decide +kernel
def t87858 : CertTree := (.advance 1 3 t127073)
theorem t87858_ok : checkTreeNode 11 72 10 [1,3,7,0,8,5,9,6,0,2] [] [] t87858 = true := by
  dsimp only [t87858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127073_ok]
  decide +kernel
def t87857 : CertTree := (.advance 1 3 t127072)
theorem t87857_ok : checkTreeNode 11 72 10 [1,3,7,9,8,5,0,6,0,2] [] [] t87857 = true := by
  dsimp only [t87857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127072_ok]
  decide +kernel
def t87856 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t87856_ok : checkTreeNode 11 72 10 [1,3,7,0,8,5,0,6,0,2] [9] [] t87856 = true := by
  decide +kernel
def t87855 : CertTree := (.conflictDup 0 3 8 10)
theorem t87855_ok : checkTreeNode 11 72 10 [1,3,7,8,0,5,0,6,9,2] [] [] t87855 = true := by
  decide +kernel
def t87854 : CertTree := (.conflictDup 2 4 6 8)
theorem t87854_ok : checkTreeNode 11 72 10 [1,3,7,8,0,5,9,6,0,2] [] [] t87854 = true := by
  decide +kernel
def t87853 : CertTree := (.advance 1 3 t127071)
theorem t87853_ok : checkTreeNode 11 72 10 [1,3,7,8,9,5,0,6,0,2] [] [] t87853 = true := by
  dsimp only [t87853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127071_ok]
  decide +kernel
def t87852 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87852_ok : checkTreeNode 11 72 10 [1,3,7,8,0,5,0,6,0,2] [9] [] t87852 = true := by
  decide +kernel
def t52734 : CertTree := (.conflictDup 5 7 7 9)
theorem t52734_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,8,6,7,2] [] [] t52734 = true := by
  decide +kernel
def t52733 : CertTree := (.conflictDup 4 6 7 9)
theorem t52733_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,0,6,7,2] [] [] t52733 = true := by
  decide +kernel
def t52732 : CertTree := (.advance 8 10 t87910)
theorem t52732_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,0,6,7,2] [] [] t52732 = true := by
  dsimp only [t52732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87910_ok]
  decide +kernel
def t52731 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t52731_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,0,6,7,2] [] [] t52731 = true := by
  decide +kernel
def t52730 : CertTree := (.dual 10000 [(1667,p 0x2239cc34b1c318818c2),(1666,p 0x1e39cc3491c318818c2),(1667,p 0x1ce7162108)] [])
theorem t52730_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,0,6,7,2] [8] [] t52730 = true := by
  decide +kernel
def t52729 : CertTree := (.branch false t87906 [(2,t87907),(3,t87908),(4,t87909)])
theorem t52729_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,7,6,8,2] [] [] t52729 = true := by
  dsimp only [t52729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87906_ok,t87907_ok,t87908_ok,t87909_ok]
  decide +kernel
def t52728 : CertTree := (.conflictDup 4 6 6 8)
theorem t52728_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,7,6,0,2] [] [] t52728 = true := by
  decide +kernel
def t52727 : CertTree := (.branch false t87902 [(2,t87903),(4,t87904),(8,t87905)])
theorem t52727_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,7,6,0,2] [] [] t52727 = true := by
  dsimp only [t52727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87902_ok,t87903_ok,t87904_ok,t87905_ok]
  decide +kernel
def t52726 : CertTree := (.conflictDup 0 3 5 7)
theorem t52726_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,7,6,0,2] [] [] t52726 = true := by
  decide +kernel
def t52725 : CertTree := (.dual 6 [(1,p 0x54a4a0524e44d24418820c2)] [])
theorem t52725_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,7,6,0,2] [8] [] t52725 = true := by
  decide +kernel
def t52724 : CertTree := (.branch false t87898 [(2,t87899),(3,t87900),(6,t87901)])
theorem t52724_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,6,8,2] [] [] t52724 = true := by
  dsimp only [t52724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87898_ok,t87899_ok,t87900_ok,t87901_ok]
  decide +kernel
def t52723 : CertTree := (.branch false t87894 [(2,t87895),(3,t87896),(8,t87897)])
theorem t52723_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,8,6,0,2] [] [] t52723 = true := by
  dsimp only [t52723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87894_ok,t87895_ok,t87896_ok,t87897_ok]
  decide +kernel
def t52722 : CertTree := (.branch false t87890 [(2,t87891),(6,t87892),(8,t87893)])
theorem t52722_ok : checkTreeNode 11 72 9 [1,3,0,8,7,5,0,6,0,2] [] [] t52722 = true := by
  dsimp only [t52722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87890_ok,t87891_ok,t87892_ok,t87893_ok]
  decide +kernel
def t52721 : CertTree := (.conflictDup 0 3 4 6)
theorem t52721_ok : checkTreeNode 11 72 9 [1,3,8,0,7,5,0,6,0,2] [] [] t52721 = true := by
  decide +kernel
def t52720 : CertTree := (.branch false t87885 [(2,t87886),(3,t87887),(6,t87888),(8,t87889)])
theorem t52720_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,6,0,2] [8] [] t52720 = true := by
  dsimp only [t52720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87885_ok,t87886_ok,t87887_ok,t87888_ok,t87889_ok]
  decide +kernel
def t52719 : CertTree := (.branch false t87881 [(2,t87882),(4,t87883),(6,t87884)])
theorem t52719_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,6,8,2] [] [] t52719 = true := by
  dsimp only [t52719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87881_ok,t87882_ok,t87883_ok,t87884_ok]
  decide +kernel
def t52718 : CertTree := (.branch false t87877 [(2,t87878),(4,t87879),(8,t87880)])
theorem t52718_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,8,6,0,2] [] [] t52718 = true := by
  dsimp only [t52718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87877_ok,t87878_ok,t87879_ok,t87880_ok]
  decide +kernel
def t52717 : CertTree := (.branch false t87873 [(2,t87874),(6,t87875),(8,t87876)])
theorem t52717_ok : checkTreeNode 11 72 9 [1,3,0,7,8,5,0,6,0,2] [] [] t52717 = true := by
  dsimp only [t52717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87873_ok,t87874_ok,t87875_ok,t87876_ok]
  decide +kernel
def t52716 : CertTree := (.branch false t87869 [(4,t87870),(6,t87871),(8,t87872)])
theorem t52716_ok : checkTreeNode 11 72 9 [1,3,8,7,0,5,0,6,0,2] [] [] t52716 = true := by
  dsimp only [t52716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87869_ok,t87870_ok,t87871_ok,t87872_ok]
  decide +kernel
def t52715 : CertTree := (.branch false t87864 [(2,t87865),(4,t87866),(6,t87867),(8,t87868)])
theorem t52715_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,6,0,2] [8] [] t52715 = true := by
  dsimp only [t52715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87864_ok,t87865_ok,t87866_ok,t87867_ok,t87868_ok]
  decide +kernel
def t52714 : CertTree := (.conflictDup 1 3 8 10)
theorem t52714_ok : checkTreeNode 11 72 9 [1,3,7,0,0,5,0,6,8,2] [] [] t52714 = true := by
  decide +kernel
def t52713 : CertTree := (.branch false t87860 [(3,t87861),(4,t87862),(8,t87863)])
theorem t52713_ok : checkTreeNode 11 72 9 [1,3,7,0,0,5,8,6,0,2] [] [] t52713 = true := by
  dsimp only [t52713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87860_ok,t87861_ok,t87862_ok,t87863_ok]
  decide +kernel
def t52712 : CertTree := (.branch false t87856 [(3,t87857),(6,t87858),(8,t87859)])
theorem t52712_ok : checkTreeNode 11 72 9 [1,3,7,0,8,5,0,6,0,2] [] [] t52712 = true := by
  dsimp only [t52712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87856_ok,t87857_ok,t87858_ok,t87859_ok]
  decide +kernel
def t52711 : CertTree := (.branch false t87852 [(4,t87853),(6,t87854),(8,t87855)])
theorem t52711_ok : checkTreeNode 11 72 9 [1,3,7,8,0,5,0,6,0,2] [] [] t52711 = true := by
  dsimp only [t52711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87852_ok,t87853_ok,t87854_ok,t87855_ok]
  decide +kernel
def t52710 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t52710_ok : checkTreeNode 11 72 9 [1,3,7,0,0,5,0,6,0,2] [8] [] t52710 = true := by
  decide +kernel
def t26975 : CertTree := (.branch false t52730 [(2,t52731),(3,t52732),(4,t52733),(6,t52734)])
theorem t26975_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,6,7,2] [] [] t26975 = true := by
  dsimp only [t26975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52730_ok,t52731_ok,t52732_ok,t52733_ok,t52734_ok]
  decide +kernel
def t26974 : CertTree := (.branch false t52725 [(2,t52726),(3,t52727),(4,t52728),(8,t52729)])
theorem t26974_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,7,6,0,2] [] [] t26974 = true := by
  dsimp only [t26974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52725_ok,t52726_ok,t52727_ok,t52728_ok,t52729_ok]
  decide +kernel
def t26973 : CertTree := (.branch false t52720 [(2,t52721),(3,t52722),(6,t52723),(8,t52724)])
theorem t26973_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,0,6,0,2] [] [] t26973 = true := by
  dsimp only [t26973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52720_ok,t52721_ok,t52722_ok,t52723_ok,t52724_ok]
  decide +kernel
def t26972 : CertTree := (.branch false t52715 [(2,t52716),(4,t52717),(6,t52718),(8,t52719)])
theorem t26972_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,0,6,0,2] [] [] t26972 = true := by
  dsimp only [t26972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52715_ok,t52716_ok,t52717_ok,t52718_ok,t52719_ok]
  decide +kernel
def t26971 : CertTree := (.branch false t52710 [(3,t52711),(4,t52712),(6,t52713),(8,t52714)])
theorem t26971_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,0,6,0,2] [] [] t26971 = true := by
  dsimp only [t26971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52710_ok,t52711_ok,t52712_ok,t52713_ok,t52714_ok]
  decide +kernel
def t26970 : CertTree := (.dual 4 [(1,p 0x1529282241cc34d24318818c2)] [])
theorem t26970_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,6,0,2] [7] [] t26970 = true := by
  decide +kernel
def t11085 : CertTree := (.branch false t26970 [(2,t26971),(3,t26972),(4,t26973),(6,t26974),(8,t26975)])
theorem t11085_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,6,0,2] [] [] t11085 = true := by
  dsimp only [t11085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26970_ok,t26971_ok,t26972_ok,t26973_ok,t26974_ok,t26975_ok]
  decide +kernel
end Pure11L72
