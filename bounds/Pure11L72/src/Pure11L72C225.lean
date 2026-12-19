import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229548 : CertTree := (.conflictDup 0 5 6 10)
theorem t229548_ok : checkTreeNode 11 72 17 [5,1,8,12,7,3,16,4,11,2] [] [] t229548 = true := by
  decide +kernel
def t229547 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229547_ok : checkTreeNode 11 72 17 [5,1,8,12,7,3,0,4,11,2] [16] [] t229547 = true := by
  decide +kernel
def t227867 : CertTree := (.branch false t229547 [(6,t229548)])
theorem t227867_ok : checkTreeNode 11 72 16 [5,1,8,12,7,3,0,4,11,2] [] [] t227867 = true := by
  dsimp only [t227867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229547_ok,t229548_ok]
  decide +kernel
def t224652 : CertTree := (.advance 7 9 t227867)
theorem t224652_ok : checkTreeNode 11 72 15 [5,1,8,12,7,3,0,4,11,2] [] [] t224652 = true := by
  dsimp only [t224652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227867_ok]
  decide +kernel
def t217306 : CertTree := (.advance 0 3 t224652)
theorem t217306_ok : checkTreeNode 11 72 14 [5,1,8,12,7,3,0,4,11,2] [] [] t217306 = true := by
  dsimp only [t217306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224652_ok]
  decide +kernel
def t202504 : CertTree := (.conflictDup 5 7 7 9)
theorem t202504_ok : checkTreeNode 11 72 13 [6,1,9,0,5,3,12,4,11,2] [] [] t202504 = true := by
  decide +kernel
def t202503 : CertTree := (.conflictDup 3 5 7 10)
theorem t202503_ok : checkTreeNode 11 72 13 [6,1,9,12,5,3,0,4,11,2] [] [] t202503 = true := by
  decide +kernel
def t202502 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202502_ok : checkTreeNode 11 72 13 [6,1,9,0,5,3,0,4,11,2] [12] [] t202502 = true := by
  decide +kernel
def t202501 : CertTree := (.conflictDup 5 7 8 10)
theorem t202501_ok : checkTreeNode 11 72 13 [6,1,9,0,5,3,11,4,12,2] [] [] t202501 = true := by
  decide +kernel
def t202500 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t202500_ok : checkTreeNode 11 72 13 [6,1,9,12,5,3,11,4,0,2] [] [] t202500 = true := by
  decide +kernel
def t202499 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202499_ok : checkTreeNode 11 72 13 [6,1,9,0,5,3,11,4,0,2] [12] [] t202499 = true := by
  decide +kernel
def t202498 : CertTree := (.conflictDup 5 7 7 9)
theorem t202498_ok : checkTreeNode 11 72 13 [8,1,5,0,7,3,12,4,11,2] [] [] t202498 = true := by
  decide +kernel
def t202497 : CertTree := (.conflictDup 2 4 7 10)
theorem t202497_ok : checkTreeNode 11 72 13 [8,1,5,12,7,3,0,4,11,2] [] [] t202497 = true := by
  decide +kernel
def t202496 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202496_ok : checkTreeNode 11 72 13 [8,1,5,0,7,3,0,4,11,2] [12] [] t202496 = true := by
  decide +kernel
def t202495 : CertTree := (.conflictDup 5 7 7 9)
theorem t202495_ok : checkTreeNode 11 72 13 [5,1,8,0,7,3,12,4,11,2] [] [] t202495 = true := by
  decide +kernel
def t202494 : CertTree := (.advance 8 10 t217306)
theorem t202494_ok : checkTreeNode 11 72 13 [5,1,8,12,7,3,0,4,11,2] [] [] t202494 = true := by
  dsimp only [t202494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217306_ok]
  decide +kernel
def t202493 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202493_ok : checkTreeNode 11 72 13 [5,1,8,0,7,3,0,4,11,2] [12] [] t202493 = true := by
  decide +kernel
def t202492 : CertTree := (.conflictDup 0 3 8 10)
theorem t202492_ok : checkTreeNode 11 72 13 [5,1,8,11,7,3,0,4,12,2] [] [] t202492 = true := by
  decide +kernel
def t202491 : CertTree := (.conflictDup 2 4 5 8)
theorem t202491_ok : checkTreeNode 11 72 13 [5,1,8,11,7,3,12,4,0,2] [] [] t202491 = true := by
  decide +kernel
def t202490 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t202490_ok : checkTreeNode 11 72 13 [5,1,8,11,7,3,0,4,0,2] [12] [] t202490 = true := by
  decide +kernel
def t176143 : CertTree := (.branch false t202502 [(3,t202503),(6,t202504)])
theorem t176143_ok : checkTreeNode 11 72 12 [6,1,9,0,5,3,0,4,11,2] [] [] t176143 = true := by
  dsimp only [t176143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202502_ok,t202503_ok,t202504_ok]
  decide +kernel
def t176142 : CertTree := (.branch false t202499 [(3,t202500),(8,t202501)])
theorem t176142_ok : checkTreeNode 11 72 12 [6,1,9,0,5,3,11,4,0,2] [] [] t176142 = true := by
  dsimp only [t176142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202499_ok,t202500_ok,t202501_ok]
  decide +kernel
def t176141 : CertTree := (.conflictDup 0 3 3 5)
theorem t176141_ok : checkTreeNode 11 72 12 [6,1,9,11,5,3,0,4,0,2] [] [] t176141 = true := by
  decide +kernel
def t176140 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t176140_ok : checkTreeNode 11 72 12 [6,1,9,0,5,3,0,4,0,2] [11] [] t176140 = true := by
  decide +kernel
def t176139 : CertTree := (.branch false t202496 [(3,t202497),(6,t202498)])
theorem t176139_ok : checkTreeNode 11 72 12 [8,1,5,0,7,3,0,4,11,2] [] [] t176139 = true := by
  dsimp only [t176139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202496_ok,t202497_ok,t202498_ok]
  decide +kernel
def t176138 : CertTree := (.conflictDup 0 3 5 7)
theorem t176138_ok : checkTreeNode 11 72 12 [8,1,5,0,7,3,11,4,0,2] [] [] t176138 = true := by
  decide +kernel
def t176137 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t176137_ok : checkTreeNode 11 72 12 [8,1,5,11,7,3,0,4,0,2] [] [] t176137 = true := by
  decide +kernel
def t176136 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t176136_ok : checkTreeNode 11 72 12 [8,1,5,0,7,3,0,4,0,2] [11] [] t176136 = true := by
  decide +kernel
def t176135 : CertTree := (.branch false t202493 [(3,t202494),(6,t202495)])
theorem t176135_ok : checkTreeNode 11 72 12 [5,1,8,0,7,3,0,4,11,2] [] [] t176135 = true := by
  dsimp only [t176135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202493_ok,t202494_ok,t202495_ok]
  decide +kernel
def t176134 : CertTree := (.conflictDup 0 3 5 7)
theorem t176134_ok : checkTreeNode 11 72 12 [5,1,8,0,7,3,11,4,0,2] [] [] t176134 = true := by
  decide +kernel
def t176133 : CertTree := (.branch false t202490 [(6,t202491),(8,t202492)])
theorem t176133_ok : checkTreeNode 11 72 12 [5,1,8,11,7,3,0,4,0,2] [] [] t176133 = true := by
  dsimp only [t176133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202490_ok,t202491_ok,t202492_ok]
  decide +kernel
def t176132 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t176132_ok : checkTreeNode 11 72 12 [5,1,8,0,7,3,0,4,0,2] [11] [] t176132 = true := by
  decide +kernel
def t176131 : CertTree := (.conflictDup 0 3 8 10)
theorem t176131_ok : checkTreeNode 11 72 12 [5,1,7,10,9,3,0,4,11,2] [] [] t176131 = true := by
  decide +kernel
def t176130 : CertTree := (.conflictDup 1 4 5 8)
theorem t176130_ok : checkTreeNode 11 72 12 [5,1,7,10,9,3,11,4,0,2] [] [] t176130 = true := by
  decide +kernel
def t176129 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t176129_ok : checkTreeNode 11 72 12 [5,1,7,10,9,3,0,4,0,2] [11] [] t176129 = true := by
  decide +kernel
def t141679 : CertTree := (.conflictDup 5 7 7 9)
theorem t141679_ok : checkTreeNode 11 72 11 [6,1,0,0,5,3,10,4,9,2] [] [] t141679 = true := by
  decide +kernel
def t141678 : CertTree := (.conflictDup 3 5 7 10)
theorem t141678_ok : checkTreeNode 11 72 11 [6,1,0,10,5,3,0,4,9,2] [] [] t141678 = true := by
  decide +kernel
def t141677 : CertTree := (.conflictDup 1 3 8 10)
theorem t141677_ok : checkTreeNode 11 72 11 [6,1,10,0,5,3,0,4,9,2] [] [] t141677 = true := by
  decide +kernel
def t141676 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t141676_ok : checkTreeNode 11 72 11 [6,1,0,0,5,3,0,4,9,2] [10] [] t141676 = true := by
  decide +kernel
def t141675 : CertTree := (.conflictDup 3 5 7 9)
theorem t141675_ok : checkTreeNode 11 72 11 [6,1,0,9,5,3,0,4,10,2] [] [] t141675 = true := by
  decide +kernel
def t141674 : CertTree := (.conflictDup 3 5 6 8)
theorem t141674_ok : checkTreeNode 11 72 11 [6,1,0,9,5,3,10,4,0,2] [] [] t141674 = true := by
  decide +kernel
def t141673 : CertTree := (.conflictDup 0 3 3 6)
theorem t141673_ok : checkTreeNode 11 72 11 [6,1,10,9,5,3,0,4,0,2] [] [] t141673 = true := by
  decide +kernel
def t141672 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141672_ok : checkTreeNode 11 72 11 [6,1,0,9,5,3,0,4,0,2] [10] [] t141672 = true := by
  decide +kernel
def t141671 : CertTree := (.branch false t176140 [(3,t176141),(6,t176142),(8,t176143)])
theorem t141671_ok : checkTreeNode 11 72 11 [6,1,9,0,5,3,0,4,0,2] [] [] t141671 = true := by
  dsimp only [t141671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176140_ok,t176141_ok,t176142_ok,t176143_ok]
  decide +kernel
def t141670 : CertTree := (.branch false t176136 [(3,t176137),(6,t176138),(8,t176139)])
theorem t141670_ok : checkTreeNode 11 72 11 [8,1,5,0,7,3,0,4,0,2] [] [] t141670 = true := by
  dsimp only [t141670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176136_ok,t176137_ok,t176138_ok,t176139_ok]
  decide +kernel
def t141669 : CertTree := (.conflictDup 4 6 8 10)
theorem t141669_ok : checkTreeNode 11 72 11 [7,1,5,0,9,3,0,4,10,2] [] [] t141669 = true := by
  decide +kernel
def t141668 : CertTree := (.conflictDup 0 3 5 7)
theorem t141668_ok : checkTreeNode 11 72 11 [7,1,5,0,9,3,10,4,0,2] [] [] t141668 = true := by
  decide +kernel
def t141667 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t141667_ok : checkTreeNode 11 72 11 [7,1,5,10,9,3,0,4,0,2] [] [] t141667 = true := by
  decide +kernel
def t141666 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t141666_ok : checkTreeNode 11 72 11 [7,1,5,0,9,3,0,4,0,2] [10] [] t141666 = true := by
  decide +kernel
def t141665 : CertTree := (.conflictDup 5 7 7 10)
theorem t141665_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,10,4,7,2] [] [] t141665 = true := by
  decide +kernel
def t141664 : CertTree := (.conflictDup 4 6 7 10)
theorem t141664_ok : checkTreeNode 11 72 11 [5,1,0,8,10,3,0,4,7,2] [] [] t141664 = true := by
  decide +kernel
def t141663 : CertTree := (.conflictDup 1 3 7 9)
theorem t141663_ok : checkTreeNode 11 72 11 [5,1,10,8,0,3,0,4,7,2] [] [] t141663 = true := by
  decide +kernel
def t141662 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t141662_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,0,4,7,2] [10] [] t141662 = true := by
  decide +kernel
def t141661 : CertTree := (.branch false t176132 [(3,t176133),(6,t176134),(8,t176135)])
theorem t141661_ok : checkTreeNode 11 72 11 [5,1,8,0,7,3,0,4,0,2] [] [] t141661 = true := by
  dsimp only [t141661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176132_ok,t176133_ok,t176134_ok,t176135_ok]
  decide +kernel
def t141660 : CertTree := (.conflictDup 4 6 8 10)
theorem t141660_ok : checkTreeNode 11 72 11 [5,1,7,0,9,3,0,4,10,2] [] [] t141660 = true := by
  decide +kernel
def t141659 : CertTree := (.conflictDup 0 3 5 7)
theorem t141659_ok : checkTreeNode 11 72 11 [5,1,7,0,9,3,10,4,0,2] [] [] t141659 = true := by
  decide +kernel
def t141658 : CertTree := (.branch false t176129 [(6,t176130),(8,t176131)])
theorem t141658_ok : checkTreeNode 11 72 11 [5,1,7,10,9,3,0,4,0,2] [] [] t141658 = true := by
  dsimp only [t141658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176129_ok,t176130_ok,t176131_ok]
  decide +kernel
def t141657 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t141657_ok : checkTreeNode 11 72 11 [5,1,7,0,9,3,0,4,0,2] [10] [] t141657 = true := by
  decide +kernel
def t102279 : CertTree := (.branch false t141676 [(2,t141677),(3,t141678),(6,t141679)])
theorem t102279_ok : checkTreeNode 11 72 10 [6,1,0,0,5,3,0,4,9,2] [] [] t102279 = true := by
  dsimp only [t102279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141676_ok,t141677_ok,t141678_ok,t141679_ok]
  decide +kernel
def t102278 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t102278_ok : checkTreeNode 11 72 10 [6,1,0,0,5,3,9,4,0,2] [] [] t102278 = true := by
  decide +kernel
def t102277 : CertTree := (.branch false t141672 [(2,t141673),(6,t141674),(8,t141675)])
theorem t102277_ok : checkTreeNode 11 72 10 [6,1,0,9,5,3,0,4,0,2] [] [] t102277 = true := by
  dsimp only [t102277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141672_ok,t141673_ok,t141674_ok,t141675_ok]
  decide +kernel
def t102276 : CertTree := (.advance 1 3 t141671)
theorem t102276_ok : checkTreeNode 11 72 10 [6,1,9,0,5,3,0,4,0,2] [] [] t102276 = true := by
  dsimp only [t102276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141671_ok]
  decide +kernel
def t102275 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t102275_ok : checkTreeNode 11 72 10 [6,1,0,0,5,3,0,4,0,2] [9] [] t102275 = true := by
  decide +kernel
def t102274 : CertTree := (.conflictDup 5 7 7 9)
theorem t102274_ok : checkTreeNode 11 72 10 [6,1,0,5,0,3,9,4,8,2] [] [] t102274 = true := by
  decide +kernel
def t102273 : CertTree := (.conflictDup 3 5 7 10)
theorem t102273_ok : checkTreeNode 11 72 10 [6,1,0,5,9,3,0,4,8,2] [] [] t102273 = true := by
  decide +kernel
def t102272 : CertTree := (.conflictDup 1 3 8 10)
theorem t102272_ok : checkTreeNode 11 72 10 [6,1,9,5,0,3,0,4,8,2] [] [] t102272 = true := by
  decide +kernel
def t102271 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102271_ok : checkTreeNode 11 72 10 [6,1,0,5,0,3,0,4,8,2] [9] [] t102271 = true := by
  decide +kernel
def t102270 : CertTree := (.conflictDup 5 7 8 10)
theorem t102270_ok : checkTreeNode 11 72 10 [6,1,0,5,0,3,8,4,9,2] [] [] t102270 = true := by
  decide +kernel
def t102269 : CertTree := (.conflictDup 4 6 6 8)
theorem t102269_ok : checkTreeNode 11 72 10 [6,1,0,5,9,3,8,4,0,2] [] [] t102269 = true := by
  decide +kernel
def t102268 : CertTree := (.conflictDup 1 4 5 8)
theorem t102268_ok : checkTreeNode 11 72 10 [6,1,9,5,0,3,8,4,0,2] [] [] t102268 = true := by
  decide +kernel
def t102267 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102267_ok : checkTreeNode 11 72 10 [6,1,0,5,0,3,8,4,0,2] [9] [] t102267 = true := by
  decide +kernel
def t102266 : CertTree := (.conflictDup 4 6 8 10)
theorem t102266_ok : checkTreeNode 11 72 10 [6,1,0,5,8,3,0,4,9,2] [] [] t102266 = true := by
  decide +kernel
def t102265 : CertTree := (.conflictDup 3 5 6 8)
theorem t102265_ok : checkTreeNode 11 72 10 [6,1,0,5,8,3,9,4,0,2] [] [] t102265 = true := by
  decide +kernel
def t102264 : CertTree := (.conflictDup 0 3 3 6)
theorem t102264_ok : checkTreeNode 11 72 10 [6,1,9,5,8,3,0,4,0,2] [] [] t102264 = true := by
  decide +kernel
def t102263 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102263_ok : checkTreeNode 11 72 10 [6,1,0,5,8,3,0,4,0,2] [9] [] t102263 = true := by
  decide +kernel
def t102262 : CertTree := (.advance 4 6 t141670)
theorem t102262_ok : checkTreeNode 11 72 10 [8,1,5,0,7,3,0,4,0,2] [] [] t102262 = true := by
  dsimp only [t102262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141670_ok]
  decide +kernel
def t102261 : CertTree := (.conflictDup 0 3 7 9)
theorem t102261_ok : checkTreeNode 11 72 10 [7,1,5,0,0,3,0,4,9,2] [] [] t102261 = true := by
  decide +kernel
def t102260 : CertTree := (.conflictDup 0 3 6 8)
theorem t102260_ok : checkTreeNode 11 72 10 [7,1,5,0,0,3,9,4,0,2] [] [] t102260 = true := by
  decide +kernel
def t102259 : CertTree := (.branch false t141666 [(3,t141667),(6,t141668),(8,t141669)])
theorem t102259_ok : checkTreeNode 11 72 10 [7,1,5,0,9,3,0,4,0,2] [] [] t102259 = true := by
  dsimp only [t102259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141666_ok,t141667_ok,t141668_ok,t141669_ok]
  decide +kernel
def t102258 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t102258_ok : checkTreeNode 11 72 10 [7,1,5,9,0,3,0,4,0,2] [] [] t102258 = true := by
  decide +kernel
def t102257 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102257_ok : checkTreeNode 11 72 10 [7,1,5,0,0,3,0,4,0,2] [9] [] t102257 = true := by
  decide +kernel
def t102256 : CertTree := (.branch false t141662 [(2,t141663),(4,t141664),(6,t141665)])
theorem t102256_ok : checkTreeNode 11 72 10 [5,1,0,8,0,3,0,4,7,2] [] [] t102256 = true := by
  dsimp only [t102256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141662_ok,t141663_ok,t141664_ok,t141665_ok]
  decide +kernel
def t102255 : CertTree := (.conflictDup 6 8 8 10)
theorem t102255_ok : checkTreeNode 11 72 10 [5,1,0,8,0,3,7,4,9,2] [] [] t102255 = true := by
  decide +kernel
def t102254 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102254_ok : checkTreeNode 11 72 10 [5,1,0,8,9,3,7,4,0,2] [] [] t102254 = true := by
  decide +kernel
def t102253 : CertTree := (.conflictDup 1 3 5 7)
theorem t102253_ok : checkTreeNode 11 72 10 [5,1,9,8,0,3,7,4,0,2] [] [] t102253 = true := by
  decide +kernel
def t102252 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102252_ok : checkTreeNode 11 72 10 [5,1,0,8,0,3,7,4,0,2] [9] [] t102252 = true := by
  decide +kernel
def t102251 : CertTree := (.conflictDup 3 5 7 10)
theorem t102251_ok : checkTreeNode 11 72 10 [5,1,0,8,7,3,0,4,9,2] [] [] t102251 = true := by
  decide +kernel
def t102250 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102250_ok : checkTreeNode 11 72 10 [5,1,0,8,7,3,9,4,0,2] [] [] t102250 = true := by
  decide +kernel
def t102249 : CertTree := (.conflictDup 1 3 4 6)
theorem t102249_ok : checkTreeNode 11 72 10 [5,1,9,8,7,3,0,4,0,2] [] [] t102249 = true := by
  decide +kernel
def t102248 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102248_ok : checkTreeNode 11 72 10 [5,1,0,8,7,3,0,4,0,2] [9] [] t102248 = true := by
  decide +kernel
def t102247 : CertTree := (.advance 4 6 t141661)
theorem t102247_ok : checkTreeNode 11 72 10 [5,1,8,0,7,3,0,4,0,2] [] [] t102247 = true := by
  dsimp only [t102247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141661_ok]
  decide +kernel
def t102246 : CertTree := (.conflictDup 5 7 7 9)
theorem t102246_ok : checkTreeNode 11 72 10 [5,1,0,7,0,3,9,4,8,2] [] [] t102246 = true := by
  decide +kernel
def t102245 : CertTree := (.conflictDup 4 6 7 9)
theorem t102245_ok : checkTreeNode 11 72 10 [5,1,0,7,9,3,0,4,8,2] [] [] t102245 = true := by
  decide +kernel
def t102244 : CertTree := (.conflictDup 1 3 8 10)
theorem t102244_ok : checkTreeNode 11 72 10 [5,1,9,7,0,3,0,4,8,2] [] [] t102244 = true := by
  decide +kernel
def t102243 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102243_ok : checkTreeNode 11 72 10 [5,1,0,7,0,3,0,4,8,2] [9] [] t102243 = true := by
  decide +kernel
def t102242 : CertTree := (.conflictDup 5 7 8 10)
theorem t102242_ok : checkTreeNode 11 72 10 [5,1,0,7,0,3,8,4,9,2] [] [] t102242 = true := by
  decide +kernel
def t102241 : CertTree := (.conflictDup 4 6 6 8)
theorem t102241_ok : checkTreeNode 11 72 10 [5,1,0,7,9,3,8,4,0,2] [] [] t102241 = true := by
  decide +kernel
def t102240 : CertTree := (.conflictDup 0 3 5 8)
theorem t102240_ok : checkTreeNode 11 72 10 [5,1,9,7,0,3,8,4,0,2] [] [] t102240 = true := by
  decide +kernel
def t102239 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102239_ok : checkTreeNode 11 72 10 [5,1,0,7,0,3,8,4,0,2] [9] [] t102239 = true := by
  decide +kernel
def t102238 : CertTree := (.conflictDup 4 6 8 10)
theorem t102238_ok : checkTreeNode 11 72 10 [5,1,0,7,8,3,0,4,9,2] [] [] t102238 = true := by
  decide +kernel
def t102237 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102237_ok : checkTreeNode 11 72 10 [5,1,0,7,8,3,9,4,0,2] [] [] t102237 = true := by
  decide +kernel
def t102236 : CertTree := (.conflictDup 0 3 3 5)
theorem t102236_ok : checkTreeNode 11 72 10 [5,1,9,7,8,3,0,4,0,2] [] [] t102236 = true := by
  decide +kernel
def t102235 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102235_ok : checkTreeNode 11 72 10 [5,1,0,7,8,3,0,4,0,2] [9] [] t102235 = true := by
  decide +kernel
def t102234 : CertTree := (.conflictDup 0 3 7 9)
theorem t102234_ok : checkTreeNode 11 72 10 [5,1,7,0,0,3,0,4,9,2] [] [] t102234 = true := by
  decide +kernel
def t102233 : CertTree := (.conflictDup 0 3 6 8)
theorem t102233_ok : checkTreeNode 11 72 10 [5,1,7,0,0,3,9,4,0,2] [] [] t102233 = true := by
  decide +kernel
def t102232 : CertTree := (.branch false t141657 [(3,t141658),(6,t141659),(8,t141660)])
theorem t102232_ok : checkTreeNode 11 72 10 [5,1,7,0,9,3,0,4,0,2] [] [] t102232 = true := by
  dsimp only [t102232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141657_ok,t141658_ok,t141659_ok,t141660_ok]
  decide +kernel
def t102231 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t102231_ok : checkTreeNode 11 72 10 [5,1,7,9,0,3,0,4,0,2] [] [] t102231 = true := by
  decide +kernel
def t102230 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102230_ok : checkTreeNode 11 72 10 [5,1,7,0,0,3,0,4,0,2] [9] [] t102230 = true := by
  decide +kernel
def t63171 : CertTree := (.conflictDup 5 7 7 10)
theorem t63171_ok : checkTreeNode 11 72 9 [0,1,0,6,0,3,8,4,5,2] [] [] t63171 = true := by
  decide +kernel
def t63170 : CertTree := (.conflictDup 4 6 7 10)
theorem t63170_ok : checkTreeNode 11 72 9 [0,1,0,6,8,3,0,4,5,2] [] [] t63170 = true := by
  decide +kernel
def t63169 : CertTree := (.conflictDup 1 3 7 9)
theorem t63169_ok : checkTreeNode 11 72 9 [0,1,8,6,0,3,0,4,5,2] [] [] t63169 = true := by
  decide +kernel
def t63168 : CertTree := (.conflictDup 0 2 7 9)
theorem t63168_ok : checkTreeNode 11 72 9 [8,1,0,6,0,3,0,4,5,2] [] [] t63168 = true := by
  decide +kernel
def t63167 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63167_ok : checkTreeNode 11 72 9 [0,1,0,6,0,3,0,4,5,2] [8] [] t63167 = true := by
  decide +kernel
def t63166 : CertTree := (.branch false t102275 [(2,t102276),(3,t102277),(6,t102278),(8,t102279)])
theorem t63166_ok : checkTreeNode 11 72 9 [6,1,0,0,5,3,0,4,0,2] [] [] t63166 = true := by
  dsimp only [t63166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102275_ok,t102276_ok,t102277_ok,t102278_ok,t102279_ok]
  decide +kernel
def t63165 : CertTree := (.branch false t102271 [(2,t102272),(4,t102273),(6,t102274)])
theorem t63165_ok : checkTreeNode 11 72 9 [6,1,0,5,0,3,0,4,8,2] [] [] t63165 = true := by
  dsimp only [t63165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102271_ok,t102272_ok,t102273_ok,t102274_ok]
  decide +kernel
def t63164 : CertTree := (.branch false t102267 [(2,t102268),(4,t102269),(8,t102270)])
theorem t63164_ok : checkTreeNode 11 72 9 [6,1,0,5,0,3,8,4,0,2] [] [] t63164 = true := by
  dsimp only [t63164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102267_ok,t102268_ok,t102269_ok,t102270_ok]
  decide +kernel
def t63163 : CertTree := (.branch false t102263 [(2,t102264),(6,t102265),(8,t102266)])
theorem t63163_ok : checkTreeNode 11 72 9 [6,1,0,5,8,3,0,4,0,2] [] [] t63163 = true := by
  dsimp only [t63163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102263_ok,t102264_ok,t102265_ok,t102266_ok]
  decide +kernel
def t63162 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63162_ok : checkTreeNode 11 72 9 [6,1,8,5,0,3,0,4,0,2] [] [] t63162 = true := by
  decide +kernel
def t63161 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63161_ok : checkTreeNode 11 72 9 [6,1,0,5,0,3,0,4,0,2] [8] [] t63161 = true := by
  decide +kernel
def t63160 : CertTree := (.conflictDup 4 6 8 10)
theorem t63160_ok : checkTreeNode 11 72 9 [0,1,5,0,7,3,0,4,8,2] [] [] t63160 = true := by
  decide +kernel
def t63159 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f18830a410b),(2,p 0x15292814938d1483084109),(2,p 0x1529280a4207),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t63159_ok : checkTreeNode 11 72 9 [0,1,5,0,7,3,8,4,0,2] [] [] t63159 = true := by
  decide +kernel
def t63158 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t63158_ok : checkTreeNode 11 72 9 [0,1,5,8,7,3,0,4,0,2] [] [] t63158 = true := by
  decide +kernel
def t63157 : CertTree := (.advance 0 2 t102262)
theorem t63157_ok : checkTreeNode 11 72 9 [8,1,5,0,7,3,0,4,0,2] [] [] t63157 = true := by
  dsimp only [t63157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102262_ok]
  decide +kernel
def t63156 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t63156_ok : checkTreeNode 11 72 9 [0,1,5,0,7,3,0,4,0,2] [8] [] t63156 = true := by
  decide +kernel
def t63155 : CertTree := (.branch false t102257 [(3,t102258),(4,t102259),(6,t102260),(8,t102261)])
theorem t63155_ok : checkTreeNode 11 72 9 [7,1,5,0,0,3,0,4,0,2] [] [] t63155 = true := by
  dsimp only [t63155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102257_ok,t102258_ok,t102259_ok,t102260_ok,t102261_ok]
  decide +kernel
def t63154 : CertTree := (.conflictDup 5 7 7 9)
theorem t63154_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,8,4,7,2] [] [] t63154 = true := by
  decide +kernel
def t63153 : CertTree := (.conflictDup 4 6 7 9)
theorem t63153_ok : checkTreeNode 11 72 9 [5,1,0,0,8,3,0,4,7,2] [] [] t63153 = true := by
  decide +kernel
def t63152 : CertTree := (.advance 8 10 t102256)
theorem t63152_ok : checkTreeNode 11 72 9 [5,1,0,8,0,3,0,4,7,2] [] [] t63152 = true := by
  dsimp only [t63152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102256_ok]
  decide +kernel
def t63151 : CertTree := (.conflictDup 1 3 8 10)
theorem t63151_ok : checkTreeNode 11 72 9 [5,1,8,0,0,3,0,4,7,2] [] [] t63151 = true := by
  decide +kernel
def t63150 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63150_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,0,4,7,2] [8] [] t63150 = true := by
  decide +kernel
def t63149 : CertTree := (.conflictDup 5 7 8 10)
theorem t63149_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,7,4,8,2] [] [] t63149 = true := by
  decide +kernel
def t63148 : CertTree := (.conflictDup 4 6 6 8)
theorem t63148_ok : checkTreeNode 11 72 9 [5,1,0,0,8,3,7,4,0,2] [] [] t63148 = true := by
  decide +kernel
def t63147 : CertTree := (.branch false t102252 [(2,t102253),(4,t102254),(8,t102255)])
theorem t63147_ok : checkTreeNode 11 72 9 [5,1,0,8,0,3,7,4,0,2] [] [] t63147 = true := by
  dsimp only [t63147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102252_ok,t102253_ok,t102254_ok,t102255_ok]
  decide +kernel
def t63146 : CertTree := (.conflictDup 0 3 5 8)
theorem t63146_ok : checkTreeNode 11 72 9 [5,1,8,0,0,3,7,4,0,2] [] [] t63146 = true := by
  decide +kernel
def t63145 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63145_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,7,4,0,2] [8] [] t63145 = true := by
  decide +kernel
def t63144 : CertTree := (.conflictDup 4 6 8 10)
theorem t63144_ok : checkTreeNode 11 72 9 [5,1,0,0,7,3,0,4,8,2] [] [] t63144 = true := by
  decide +kernel
def t63143 : CertTree := (.dual 8 [(1,p 0xa94940d24418818c2),(1,p 0xa94940d1c318818c2)] [])
theorem t63143_ok : checkTreeNode 11 72 9 [5,1,0,0,7,3,8,4,0,2] [] [] t63143 = true := by
  decide +kernel
def t63142 : CertTree := (.branch false t102248 [(2,t102249),(6,t102250),(8,t102251)])
theorem t63142_ok : checkTreeNode 11 72 9 [5,1,0,8,7,3,0,4,0,2] [] [] t63142 = true := by
  dsimp only [t63142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102248_ok,t102249_ok,t102250_ok,t102251_ok]
  decide +kernel
def t63141 : CertTree := (.advance 1 3 t102247)
theorem t63141_ok : checkTreeNode 11 72 9 [5,1,8,0,7,3,0,4,0,2] [] [] t63141 = true := by
  dsimp only [t63141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102247_ok]
  decide +kernel
def t63140 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63140_ok : checkTreeNode 11 72 9 [5,1,0,0,7,3,0,4,0,2] [8] [] t63140 = true := by
  decide +kernel
def t63139 : CertTree := (.branch false t102243 [(2,t102244),(4,t102245),(6,t102246)])
theorem t63139_ok : checkTreeNode 11 72 9 [5,1,0,7,0,3,0,4,8,2] [] [] t63139 = true := by
  dsimp only [t63139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102243_ok,t102244_ok,t102245_ok,t102246_ok]
  decide +kernel
def t63138 : CertTree := (.branch false t102239 [(2,t102240),(4,t102241),(8,t102242)])
theorem t63138_ok : checkTreeNode 11 72 9 [5,1,0,7,0,3,8,4,0,2] [] [] t63138 = true := by
  dsimp only [t63138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102239_ok,t102240_ok,t102241_ok,t102242_ok]
  decide +kernel
def t63137 : CertTree := (.branch false t102235 [(2,t102236),(6,t102237),(8,t102238)])
theorem t63137_ok : checkTreeNode 11 72 9 [5,1,0,7,8,3,0,4,0,2] [] [] t63137 = true := by
  dsimp only [t63137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102235_ok,t102236_ok,t102237_ok,t102238_ok]
  decide +kernel
def t63136 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63136_ok : checkTreeNode 11 72 9 [5,1,8,7,0,3,0,4,0,2] [] [] t63136 = true := by
  decide +kernel
def t63135 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63135_ok : checkTreeNode 11 72 9 [5,1,0,7,0,3,0,4,0,2] [8] [] t63135 = true := by
  decide +kernel
def t63134 : CertTree := (.branch false t102230 [(3,t102231),(4,t102232),(6,t102233),(8,t102234)])
theorem t63134_ok : checkTreeNode 11 72 9 [5,1,7,0,0,3,0,4,0,2] [] [] t63134 = true := by
  dsimp only [t63134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102230_ok,t102231_ok,t102232_ok,t102233_ok,t102234_ok]
  decide +kernel
def t32235 : CertTree := (.branch false t63167 [(0,t63168),(2,t63169),(4,t63170),(6,t63171)])
theorem t32235_ok : checkTreeNode 11 72 8 [0,1,0,6,0,3,0,4,5,2] [] [] t32235 = true := by
  dsimp only [t32235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63167_ok,t63168_ok,t63169_ok,t63170_ok,t63171_ok]
  decide +kernel
def t32234 : CertTree := (.advance 4 6 t63166)
theorem t32234_ok : checkTreeNode 11 72 8 [6,1,0,0,5,3,0,4,0,2] [] [] t32234 = true := by
  dsimp only [t32234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63166_ok]
  decide +kernel
def t32233 : CertTree := (.conflictDup 5 7 7 9)
theorem t32233_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,7,4,6,2] [] [] t32233 = true := by
  decide +kernel
def t32232 : CertTree := (.conflictDup 3 5 7 10)
theorem t32232_ok : checkTreeNode 11 72 8 [0,1,0,5,7,3,0,4,6,2] [] [] t32232 = true := by
  decide +kernel
def t32231 : CertTree := (.conflictDup 1 3 8 10)
theorem t32231_ok : checkTreeNode 11 72 8 [0,1,7,5,0,3,0,4,6,2] [] [] t32231 = true := by
  decide +kernel
def t32230 : CertTree := (.conflictDup 0 2 8 10)
theorem t32230_ok : checkTreeNode 11 72 8 [7,1,0,5,0,3,0,4,6,2] [] [] t32230 = true := by
  decide +kernel
def t32229 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32229_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,0,4,6,2] [7] [] t32229 = true := by
  decide +kernel
def t32228 : CertTree := (.branch false t63161 [(2,t63162),(4,t63163),(6,t63164),(8,t63165)])
theorem t32228_ok : checkTreeNode 11 72 8 [6,1,0,5,0,3,0,4,0,2] [] [] t32228 = true := by
  dsimp only [t32228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63161_ok,t63162_ok,t63163_ok,t63164_ok,t63165_ok]
  decide +kernel
def t32227 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t32227_ok : checkTreeNode 11 72 8 [0,1,5,0,0,3,0,4,7,2] [] [] t32227 = true := by
  decide +kernel
def t32226 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t32226_ok : checkTreeNode 11 72 8 [0,1,5,0,0,3,7,4,0,2] [] [] t32226 = true := by
  decide +kernel
def t32225 : CertTree := (.branch false t63156 [(0,t63157),(3,t63158),(6,t63159),(8,t63160)])
theorem t32225_ok : checkTreeNode 11 72 8 [0,1,5,0,7,3,0,4,0,2] [] [] t32225 = true := by
  dsimp only [t32225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63156_ok,t63157_ok,t63158_ok,t63159_ok,t63160_ok]
  decide +kernel
def t32224 : CertTree := (.dual 9999 [(278,p 0xa94941520e61e314814a30a5109),(833,p 0x54a4a0a90730f18a40a5189),(278,p 0x54a4a0890730d18a40a5189),(555,p 0x2a52503c739868a5207)] [])
theorem t32224_ok : checkTreeNode 11 72 8 [0,1,5,7,0,3,0,4,0,2] [] [] t32224 = true := by
  decide +kernel
def t32223 : CertTree := (.advance 0 2 t63155)
theorem t32223_ok : checkTreeNode 11 72 8 [7,1,5,0,0,3,0,4,0,2] [] [] t32223 = true := by
  dsimp only [t32223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63155_ok]
  decide +kernel
def t32222 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t32222_ok : checkTreeNode 11 72 8 [0,1,5,0,0,3,0,4,0,2] [7] [] t32222 = true := by
  decide +kernel
def t32221 : CertTree := (.branch false t63150 [(2,t63151),(3,t63152),(4,t63153),(6,t63154)])
theorem t32221_ok : checkTreeNode 11 72 8 [5,1,0,0,0,3,0,4,7,2] [] [] t32221 = true := by
  dsimp only [t32221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63150_ok,t63151_ok,t63152_ok,t63153_ok,t63154_ok]
  decide +kernel
def t32220 : CertTree := (.branch false t63145 [(2,t63146),(3,t63147),(4,t63148),(8,t63149)])
theorem t32220_ok : checkTreeNode 11 72 8 [5,1,0,0,0,3,7,4,0,2] [] [] t32220 = true := by
  dsimp only [t32220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63145_ok,t63146_ok,t63147_ok,t63148_ok,t63149_ok]
  decide +kernel
def t32219 : CertTree := (.branch false t63140 [(2,t63141),(3,t63142),(6,t63143),(8,t63144)])
theorem t32219_ok : checkTreeNode 11 72 8 [5,1,0,0,7,3,0,4,0,2] [] [] t32219 = true := by
  dsimp only [t32219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63140_ok,t63141_ok,t63142_ok,t63143_ok,t63144_ok]
  decide +kernel
def t32218 : CertTree := (.branch false t63135 [(2,t63136),(4,t63137),(6,t63138),(8,t63139)])
theorem t32218_ok : checkTreeNode 11 72 8 [5,1,0,7,0,3,0,4,0,2] [] [] t32218 = true := by
  dsimp only [t32218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63135_ok,t63136_ok,t63137_ok,t63138_ok,t63139_ok]
  decide +kernel
def t32217 : CertTree := (.advance 1 3 t63134)
theorem t32217_ok : checkTreeNode 11 72 8 [5,1,7,0,0,3,0,4,0,2] [] [] t32217 = true := by
  dsimp only [t32217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63134_ok]
  decide +kernel
def t32216 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t32216_ok : checkTreeNode 11 72 8 [5,1,0,0,0,3,0,4,0,2] [7] [] t32216 = true := by
  decide +kernel
def t13617 : CertTree := (.conflictDup 5 7 7 9)
theorem t13617_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,6,4,5,2] [] [] t13617 = true := by
  decide +kernel
def t13616 : CertTree := (.conflictDup 4 6 7 9)
theorem t13616_ok : checkTreeNode 11 72 7 [0,1,0,0,6,3,0,4,5,2] [] [] t13616 = true := by
  decide +kernel
def t13615 : CertTree := (.advance 8 10 t32235)
theorem t13615_ok : checkTreeNode 11 72 7 [0,1,0,6,0,3,0,4,5,2] [] [] t13615 = true := by
  dsimp only [t13615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32235_ok]
  decide +kernel
def t13614 : CertTree := (.conflictDup 1 3 8 10)
theorem t13614_ok : checkTreeNode 11 72 7 [0,1,6,0,0,3,0,4,5,2] [] [] t13614 = true := by
  decide +kernel
def t13613 : CertTree := (.conflictDup 0 2 8 10)
theorem t13613_ok : checkTreeNode 11 72 7 [6,1,0,0,0,3,0,4,5,2] [] [] t13613 = true := by
  decide +kernel
def t13612 : CertTree := (.dual 30 [(1,p 0x54a39889e68a310b),(2,p 0x54839879a5883109),(2,p 0x3c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t13612_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,0,4,5,2] [6] [] t13612 = true := by
  decide +kernel
def t13611 : CertTree := (.conflictDup 4 6 8 10)
theorem t13611_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,0,4,6,2] [] [] t13611 = true := by
  decide +kernel
def t13610 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13610_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,6,4,0,2] [] [] t13610 = true := by
  decide +kernel
def t13609 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13609_ok : checkTreeNode 11 72 7 [0,1,0,6,5,3,0,4,0,2] [] [] t13609 = true := by
  decide +kernel
def t13608 : CertTree := (.dual 10000 [(638,p 0xa94941528e614728f18830c410b),(213,p 0xa94941520e610728d18830c410b),(1170,p 0x149485),(3405,p 0x3)] [])
theorem t13608_ok : checkTreeNode 11 72 7 [0,1,6,0,5,3,0,4,0,2] [] [] t13608 = true := by
  decide +kernel
def t13607 : CertTree := (.advance 0 2 t32234)
theorem t13607_ok : checkTreeNode 11 72 7 [6,1,0,0,5,3,0,4,0,2] [] [] t13607 = true := by
  dsimp only [t13607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32234_ok]
  decide +kernel
def t13606 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13606_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,0,4,0,2] [6] [] t13606 = true := by
  decide +kernel
def t13605 : CertTree := (.branch false t32229 [(0,t32230),(2,t32231),(4,t32232),(6,t32233)])
theorem t13605_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,0,4,6,2] [] [] t13605 = true := by
  dsimp only [t13605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32229_ok,t32230_ok,t32231_ok,t32232_ok,t32233_ok]
  decide +kernel
def t13604 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13604_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,6,4,0,2] [] [] t13604 = true := by
  decide +kernel
def t13603 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13603_ok : checkTreeNode 11 72 7 [0,1,0,5,6,3,0,4,0,2] [] [] t13603 = true := by
  decide +kernel
def t13602 : CertTree := (.dual 9999 [(833,p 0xa94941524e61e314818a30a5109),(417,p 0x54a4a0990730d18a40c5189),(208,p 0x54a4a088e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t13602_ok : checkTreeNode 11 72 7 [0,1,6,5,0,3,0,4,0,2] [] [] t13602 = true := by
  decide +kernel
def t13601 : CertTree := (.advance 0 2 t32228)
theorem t13601_ok : checkTreeNode 11 72 7 [6,1,0,5,0,3,0,4,0,2] [] [] t13601 = true := by
  dsimp only [t13601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32228_ok]
  decide +kernel
def t13600 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13600_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,0,4,0,2] [6] [] t13600 = true := by
  decide +kernel
def t13599 : CertTree := (.branch false t32222 [(0,t32223),(3,t32224),(4,t32225),(6,t32226),(8,t32227)])
theorem t13599_ok : checkTreeNode 11 72 7 [0,1,5,0,0,3,0,4,0,2] [] [] t13599 = true := by
  dsimp only [t13599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32222_ok,t32223_ok,t32224_ok,t32225_ok,t32226_ok,t32227_ok]
  decide +kernel
def t13598 : CertTree := (.branch false t32216 [(2,t32217),(3,t32218),(4,t32219),(6,t32220),(8,t32221)])
theorem t13598_ok : checkTreeNode 11 72 7 [5,1,0,0,0,3,0,4,0,2] [] [] t13598 = true := by
  dsimp only [t13598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32216_ok,t32217_ok,t32218_ok,t32219_ok,t32220_ok,t32221_ok]
  decide +kernel
def t4434 : CertTree := (.branch false t13612 [(0,t13613),(2,t13614),(3,t13615),(4,t13616),(6,t13617)])
theorem t4434_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,4,5,2] [] [] t4434 = true := by
  dsimp only [t4434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13612_ok,t13613_ok,t13614_ok,t13615_ok,t13616_ok,t13617_ok]
  decide +kernel
def t4433 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4433_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,5,4,0,2] [] [] t4433 = true := by
  decide +kernel
def t4432 : CertTree := (.branch false t13606 [(0,t13607),(2,t13608),(3,t13609),(6,t13610),(8,t13611)])
theorem t4432_ok : checkTreeNode 11 72 6 [0,1,0,0,5,3,0,4,0,2] [] [] t4432 = true := by
  dsimp only [t4432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13606_ok,t13607_ok,t13608_ok,t13609_ok,t13610_ok,t13611_ok]
  decide +kernel
def t4431 : CertTree := (.branch false t13600 [(0,t13601),(2,t13602),(4,t13603),(6,t13604),(8,t13605)])
theorem t4431_ok : checkTreeNode 11 72 6 [0,1,0,5,0,3,0,4,0,2] [] [] t4431 = true := by
  dsimp only [t4431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13600_ok,t13601_ok,t13602_ok,t13603_ok,t13604_ok,t13605_ok]
  decide +kernel
def t4430 : CertTree := (.advance 1 3 t13599)
theorem t4430_ok : checkTreeNode 11 72 6 [0,1,5,0,0,3,0,4,0,2] [] [] t4430 = true := by
  dsimp only [t4430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13599_ok]
  decide +kernel
def t4429 : CertTree := (.advance 0 2 t13598)
theorem t4429_ok : checkTreeNode 11 72 6 [5,1,0,0,0,3,0,4,0,2] [] [] t4429 = true := by
  dsimp only [t4429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13598_ok]
  decide +kernel
def t4428 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e68a310b),(2,p 0x2a525054839879a5883109),(2,p 0x2a52503c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t4428_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,4,0,2] [5] [] t4428 = true := by
  decide +kernel
def t1110 : CertTree := (.branch false t4428 [(0,t4429),(2,t4430),(3,t4431),(4,t4432),(6,t4433),(8,t4434)])
theorem t1110_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,4,0,2] [] [] t1110 = true := by
  dsimp only [t1110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4428_ok,t4429_ok,t4430_ok,t4431_ok,t4432_ok,t4433_ok,t4434_ok]
  decide +kernel
end Pure11L72
