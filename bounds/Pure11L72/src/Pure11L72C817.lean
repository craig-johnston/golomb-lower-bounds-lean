import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227542 : CertTree := (.conflictDup 3 5 7 10)
theorem t227542_ok : checkTreeNode 11 72 16 [2,1,8,15,6,13,5,7,10,4] [] [] t227542 = true := by
  decide +kernel
def t227541 : CertTree := (.dual 1 [] [])
theorem t227541_ok : checkTreeNode 11 72 16 [2,1,8,0,6,13,5,7,10,4] [15] [] t227541 = true := by
  decide +kernel
def t223989 : CertTree := (.branch false t227541 [(3,t227542)])
theorem t223989_ok : checkTreeNode 11 72 15 [2,1,8,0,6,13,5,7,10,4] [] [] t223989 = true := by
  dsimp only [t223989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227541_ok,t227542_ok]
  decide +kernel
def t223988 : CertTree := (.conflictDup 3 5 7 9)
theorem t223988_ok : checkTreeNode 11 72 15 [2,1,8,14,6,10,5,7,13,4] [] [] t223988 = true := by
  decide +kernel
def t223987 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223987_ok : checkTreeNode 11 72 15 [2,1,8,0,6,10,5,7,13,4] [14] [] t223987 = true := by
  decide +kernel
def t223986 : CertTree := (.conflictDup 0 4 7 10)
theorem t223986_ok : checkTreeNode 11 72 15 [2,1,7,14,6,12,5,11,9,4] [] [] t223986 = true := by
  decide +kernel
def t223985 : CertTree := (.dual 1 [] [])
theorem t223985_ok : checkTreeNode 11 72 15 [2,1,7,0,6,12,5,11,9,4] [14] [] t223985 = true := by
  decide +kernel
def t215604 : CertTree := (.conflictDup 1 5 7 10)
theorem t215604_ok : checkTreeNode 11 72 14 [2,1,9,8,6,0,5,13,7,4] [] [] t215604 = true := by
  decide +kernel
def t215603 : CertTree := (.conflictDup 1 4 5 7)
theorem t215603_ok : checkTreeNode 11 72 14 [2,1,9,8,6,13,5,0,7,4] [] [] t215603 = true := by
  decide +kernel
def t215602 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t215602_ok : checkTreeNode 11 72 14 [2,1,9,8,6,0,5,0,7,4] [13] [] t215602 = true := by
  decide +kernel
def t215601 : CertTree := (.advance 8 10 t223989)
theorem t215601_ok : checkTreeNode 11 72 14 [2,1,8,0,6,13,5,7,10,4] [] [] t215601 = true := by
  dsimp only [t215601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223989_ok]
  decide +kernel
def t215600 : CertTree := (.conflictDup 2 4 7 10)
theorem t215600_ok : checkTreeNode 11 72 14 [2,1,8,13,6,0,5,7,10,4] [] [] t215600 = true := by
  decide +kernel
def t215599 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215599_ok : checkTreeNode 11 72 14 [2,1,8,0,6,0,5,7,10,4] [13] [] t215599 = true := by
  decide +kernel
def t215598 : CertTree := (.branch false t223987 [(3,t223988)])
theorem t215598_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,5,7,13,4] [] [] t215598 = true := by
  dsimp only [t215598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223987_ok,t223988_ok]
  decide +kernel
def t215597 : CertTree := (.conflictDup 1 4 5 8)
theorem t215597_ok : checkTreeNode 11 72 14 [2,1,8,13,6,10,5,7,0,4] [] [] t215597 = true := by
  decide +kernel
def t215596 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215596_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,5,7,0,4] [13] [] t215596 = true := by
  decide +kernel
def t215595 : CertTree := (.conflictDup 2 5 7 10)
theorem t215595_ok : checkTreeNode 11 72 14 [2,1,8,10,6,0,5,7,13,4] [] [] t215595 = true := by
  decide +kernel
def t215594 : CertTree := (.conflictDup 1 5 5 8)
theorem t215594_ok : checkTreeNode 11 72 14 [2,1,8,10,6,13,5,7,0,4] [] [] t215594 = true := by
  decide +kernel
def t215593 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t215593_ok : checkTreeNode 11 72 14 [2,1,8,10,6,0,5,7,0,4] [13] [] t215593 = true := by
  decide +kernel
def t215592 : CertTree := (.branch false t223985 [(3,t223986)])
theorem t215592_ok : checkTreeNode 11 72 14 [2,1,7,0,6,12,5,11,9,4] [] [] t215592 = true := by
  dsimp only [t215592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223985_ok,t223986_ok]
  decide +kernel
def t215591 : CertTree := (.conflictDup 2 4 7 9)
theorem t215591_ok : checkTreeNode 11 72 14 [2,1,7,13,6,12,5,9,11,4] [] [] t215591 = true := by
  decide +kernel
def t215590 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215590_ok : checkTreeNode 11 72 14 [2,1,7,0,6,12,5,9,11,4] [13] [] t215590 = true := by
  decide +kernel
def t198563 : CertTree := (.branch false t215602 [(5,t215603),(7,t215604)])
theorem t198563_ok : checkTreeNode 11 72 13 [2,1,9,8,6,0,5,0,7,4] [] [] t198563 = true := by
  dsimp only [t198563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215602_ok,t215603_ok,t215604_ok]
  decide +kernel
def t198562 : CertTree := (.branch false t215599 [(3,t215600),(5,t215601)])
theorem t198562_ok : checkTreeNode 11 72 13 [2,1,8,0,6,0,5,7,10,4] [] [] t198562 = true := by
  dsimp only [t198562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215599_ok,t215600_ok,t215601_ok]
  decide +kernel
def t198561 : CertTree := (.branch false t215596 [(3,t215597),(8,t215598)])
theorem t198561_ok : checkTreeNode 11 72 13 [2,1,8,0,6,10,5,7,0,4] [] [] t198561 = true := by
  dsimp only [t198561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215596_ok,t215597_ok,t215598_ok]
  decide +kernel
def t198560 : CertTree := (.branch false t215593 [(5,t215594),(8,t215595)])
theorem t198560_ok : checkTreeNode 11 72 13 [2,1,8,10,6,0,5,7,0,4] [] [] t198560 = true := by
  dsimp only [t198560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215593_ok,t215594_ok,t215595_ok]
  decide +kernel
def t198559 : CertTree := (.advance 8 10 t215592)
theorem t198559_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,5,11,9,4] [] [] t198559 = true := by
  dsimp only [t198559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215592_ok]
  decide +kernel
def t198558 : CertTree := (.conflictDup 1 4 7 9)
theorem t198558_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,5,11,9,4] [] [] t198558 = true := by
  decide +kernel
def t198557 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198557_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,5,11,9,4] [12] [] t198557 = true := by
  decide +kernel
def t198556 : CertTree := (.conflictDup 4 6 6 8)
theorem t198556_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,5,12,9,4] [] [] t198556 = true := by
  decide +kernel
def t198555 : CertTree := (.conflictDup 0 4 4 7)
theorem t198555_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,5,0,9,4] [] [] t198555 = true := by
  decide +kernel
def t198554 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t198554_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,5,0,9,4] [12] [] t198554 = true := by
  decide +kernel
def t198553 : CertTree := (.conflictDup 1 5 7 10)
theorem t198553_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,5,12,9,4] [] [] t198553 = true := by
  decide +kernel
def t198552 : CertTree := (.conflictDup 3 5 5 7)
theorem t198552_ok : checkTreeNode 11 72 13 [2,1,7,11,6,12,5,0,9,4] [] [] t198552 = true := by
  decide +kernel
def t198551 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198551_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,5,0,9,4] [12] [] t198551 = true := by
  decide +kernel
def t198550 : CertTree := (.branch false t215590 [(3,t215591)])
theorem t198550_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,5,9,11,4] [] [] t198550 = true := by
  dsimp only [t198550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215590_ok,t215591_ok]
  decide +kernel
def t198549 : CertTree := (.conflictDup 1 4 7 9)
theorem t198549_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,5,9,11,4] [] [] t198549 = true := by
  decide +kernel
def t198548 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198548_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,5,9,11,4] [12] [] t198548 = true := by
  decide +kernel
def t198547 : CertTree := (.conflictDup 5 7 8 10)
theorem t198547_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,5,9,12,4] [] [] t198547 = true := by
  decide +kernel
def t198546 : CertTree := (.conflictDup 2 5 5 8)
theorem t198546_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,5,9,0,4] [] [] t198546 = true := by
  decide +kernel
def t198545 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198545_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,5,9,0,4] [12] [] t198545 = true := by
  decide +kernel
def t198544 : CertTree := (.conflictDup 1 5 7 10)
theorem t198544_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,5,9,12,4] [] [] t198544 = true := by
  decide +kernel
def t198543 : CertTree := (.conflictDup 3 5 5 7)
theorem t198543_ok : checkTreeNode 11 72 13 [2,1,7,11,6,12,5,9,0,4] [] [] t198543 = true := by
  decide +kernel
def t198542 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t198542_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,5,9,0,4] [12] [] t198542 = true := by
  decide +kernel
def t198541 : CertTree := (.conflictDup 6 8 8 10)
theorem t198541_ok : checkTreeNode 11 72 13 [2,1,7,0,6,9,5,11,12,4] [] [] t198541 = true := by
  decide +kernel
def t198540 : CertTree := (.conflictDup 2 5 5 8)
theorem t198540_ok : checkTreeNode 11 72 13 [2,1,7,12,6,9,5,11,0,4] [] [] t198540 = true := by
  decide +kernel
def t198539 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198539_ok : checkTreeNode 11 72 13 [2,1,7,0,6,9,5,11,0,4] [12] [] t198539 = true := by
  decide +kernel
def t171061 : CertTree := (.advance 0 3 t198563)
theorem t171061_ok : checkTreeNode 11 72 12 [2,1,9,8,6,0,5,0,7,4] [] [] t171061 = true := by
  dsimp only [t171061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198563_ok]
  decide +kernel
def t171060 : CertTree := (.advance 6 8 t198562)
theorem t171060_ok : checkTreeNode 11 72 12 [2,1,8,0,6,0,5,7,10,4] [] [] t171060 = true := by
  dsimp only [t171060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198562_ok]
  decide +kernel
def t171059 : CertTree := (.advance 6 8 t198561)
theorem t171059_ok : checkTreeNode 11 72 12 [2,1,8,0,6,10,5,7,0,4] [] [] t171059 = true := by
  dsimp only [t171059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198561_ok]
  decide +kernel
def t171058 : CertTree := (.advance 6 8 t198560)
theorem t171058_ok : checkTreeNode 11 72 12 [2,1,8,10,6,0,5,7,0,4] [] [] t171058 = true := by
  dsimp only [t171058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198560_ok]
  decide +kernel
def t171057 : CertTree := (.branch false t198557 [(3,t198558),(5,t198559)])
theorem t171057_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,5,11,9,4] [] [] t171057 = true := by
  dsimp only [t171057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198557_ok,t198558_ok,t198559_ok]
  decide +kernel
def t171056 : CertTree := (.branch false t198554 [(3,t198555),(7,t198556)])
theorem t171056_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,5,0,9,4] [] [] t171056 = true := by
  dsimp only [t171056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198554_ok,t198555_ok,t198556_ok]
  decide +kernel
def t171055 : CertTree := (.branch false t198551 [(5,t198552),(7,t198553)])
theorem t171055_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,5,0,9,4] [] [] t171055 = true := by
  dsimp only [t171055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198551_ok,t198552_ok,t198553_ok]
  decide +kernel
def t171054 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t171054_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,5,0,9,4] [11] [] t171054 = true := by
  decide +kernel
def t171053 : CertTree := (.branch false t198548 [(3,t198549),(5,t198550)])
theorem t171053_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,5,9,11,4] [] [] t171053 = true := by
  dsimp only [t171053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198548_ok,t198549_ok,t198550_ok]
  decide +kernel
def t171052 : CertTree := (.branch false t198545 [(3,t198546),(8,t198547)])
theorem t171052_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,5,9,0,4] [] [] t171052 = true := by
  dsimp only [t171052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198545_ok,t198546_ok,t198547_ok]
  decide +kernel
def t171051 : CertTree := (.branch false t198542 [(5,t198543),(8,t198544)])
theorem t171051_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,5,9,0,4] [] [] t171051 = true := by
  dsimp only [t171051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198542_ok,t198543_ok,t198544_ok]
  decide +kernel
def t171050 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t171050_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,5,9,0,4] [11] [] t171050 = true := by
  decide +kernel
def t171049 : CertTree := (.conflictDup 4 6 8 10)
theorem t171049_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,5,0,11,4] [] [] t171049 = true := by
  decide +kernel
def t171048 : CertTree := (.branch false t198539 [(3,t198540),(8,t198541)])
theorem t171048_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,5,11,0,4] [] [] t171048 = true := by
  dsimp only [t171048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198539_ok,t198540_ok,t198541_ok]
  decide +kernel
def t171047 : CertTree := (.dual 2 [(1,p 0xaa2420e)] [])
theorem t171047_ok : checkTreeNode 11 72 12 [2,1,7,11,6,9,5,0,0,4] [] [] t171047 = true := by
  decide +kernel
def t171046 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t171046_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,5,0,0,4] [11] [] t171046 = true := by
  decide +kernel
def t171045 : CertTree := (.conflictDup 0 4 7 10)
theorem t171045_ok : checkTreeNode 11 72 12 [2,1,11,6,8,10,5,7,9,4] [] [] t171045 = true := by
  decide +kernel
def t171044 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t171044_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,5,7,9,4] [11] [] t171044 = true := by
  decide +kernel
def t135331 : CertTree := (.conflictDup 3 5 5 8)
theorem t135331_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,5,7,9,4] [] [] t135331 = true := by
  decide +kernel
def t135330 : CertTree := (.conflictDup 0 3 8 10)
theorem t135330_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,5,7,9,4] [] [] t135330 = true := by
  decide +kernel
def t135329 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135329_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,5,7,9,4] [10] [] t135329 = true := by
  decide +kernel
def t135328 : CertTree := (.conflictDup 4 6 8 10)
theorem t135328_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,5,7,10,4] [] [] t135328 = true := by
  decide +kernel
def t135327 : CertTree := (.conflictDup 1 3 5 7)
theorem t135327_ok : checkTreeNode 11 72 11 [2,1,10,9,8,6,5,7,0,4] [] [] t135327 = true := by
  decide +kernel
def t135326 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135326_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,5,7,0,4] [10] [] t135326 = true := by
  decide +kernel
def t135325 : CertTree := (.conflictDup 4 6 7 9)
theorem t135325_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,5,7,9,4] [] [] t135325 = true := by
  decide +kernel
def t135324 : CertTree := (.conflictDup 0 3 8 10)
theorem t135324_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,5,7,9,4] [] [] t135324 = true := by
  decide +kernel
def t135323 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135323_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,5,7,9,4] [10] [] t135323 = true := by
  decide +kernel
def t135322 : CertTree := (.conflictDup 3 5 7 9)
theorem t135322_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,5,7,10,4] [] [] t135322 = true := by
  decide +kernel
def t135321 : CertTree := (.conflictDup 2 4 5 8)
theorem t135321_ok : checkTreeNode 11 72 11 [2,1,10,8,9,6,5,7,0,4] [] [] t135321 = true := by
  decide +kernel
def t135320 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135320_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,5,7,0,4] [10] [] t135320 = true := by
  decide +kernel
def t135319 : CertTree := (.conflictDup 3 5 7 9)
theorem t135319_ok : checkTreeNode 11 72 11 [2,1,0,10,7,6,5,9,8,4] [] [] t135319 = true := by
  decide +kernel
def t135318 : CertTree := (.conflictDup 1 3 5 7)
theorem t135318_ok : checkTreeNode 11 72 11 [2,1,10,0,7,6,5,9,8,4] [] [] t135318 = true := by
  decide +kernel
def t135317 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135317_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,5,9,8,4] [10] [] t135317 = true := by
  decide +kernel
def t135316 : CertTree := (.conflictDup 3 6 7 10)
theorem t135316_ok : checkTreeNode 11 72 11 [2,1,0,9,7,6,5,10,8,4] [] [] t135316 = true := by
  decide +kernel
def t135315 : CertTree := (.conflictDup 1 3 5 7)
theorem t135315_ok : checkTreeNode 11 72 11 [2,1,10,9,7,6,5,0,8,4] [] [] t135315 = true := by
  decide +kernel
def t135314 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t135314_ok : checkTreeNode 11 72 11 [2,1,0,9,7,6,5,0,8,4] [10] [] t135314 = true := by
  decide +kernel
def t135313 : CertTree := (.conflictDup 6 8 8 10)
theorem t135313_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,5,9,10,4] [] [] t135313 = true := by
  decide +kernel
def t135312 : CertTree := (.conflictDup 1 3 5 7)
theorem t135312_ok : checkTreeNode 11 72 11 [2,1,10,8,7,6,5,9,0,4] [] [] t135312 = true := by
  decide +kernel
def t135311 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135311_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,5,9,0,4] [10] [] t135311 = true := by
  decide +kernel
def t135310 : CertTree := (.conflictDup 4 7 7 10)
theorem t135310_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,5,9,8,4] [] [] t135310 = true := by
  decide +kernel
def t135309 : CertTree := (.conflictDup 2 4 7 9)
theorem t135309_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,5,9,8,4] [] [] t135309 = true := by
  decide +kernel
def t135308 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135308_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,5,9,8,4] [10] [] t135308 = true := by
  decide +kernel
def t135307 : CertTree := (.conflictDup 3 6 7 10)
theorem t135307_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,5,10,8,4] [] [] t135307 = true := by
  decide +kernel
def t135306 : CertTree := (.conflictDup 1 3 5 7)
theorem t135306_ok : checkTreeNode 11 72 11 [2,1,10,7,9,6,5,0,8,4] [] [] t135306 = true := by
  decide +kernel
def t135305 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t135305_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,5,0,8,4] [10] [] t135305 = true := by
  decide +kernel
def t135304 : CertTree := (.conflictDup 3 6 7 10)
theorem t135304_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,5,8,10,4] [] [] t135304 = true := by
  decide +kernel
def t135303 : CertTree := (.conflictDup 0 3 6 8)
theorem t135303_ok : checkTreeNode 11 72 11 [2,1,10,7,9,6,5,8,0,4] [] [] t135303 = true := by
  decide +kernel
def t135302 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135302_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,5,8,0,4] [10] [] t135302 = true := by
  decide +kernel
def t135301 : CertTree := (.conflictDup 4 7 7 9)
theorem t135301_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,5,10,9,4] [] [] t135301 = true := by
  decide +kernel
def t135300 : CertTree := (.conflictDup 0 3 8 10)
theorem t135300_ok : checkTreeNode 11 72 11 [2,1,10,7,8,6,5,0,9,4] [] [] t135300 = true := by
  decide +kernel
def t135299 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135299_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,5,0,9,4] [10] [] t135299 = true := by
  decide +kernel
def t135298 : CertTree := (.conflictDup 3 5 6 8)
theorem t135298_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,5,10,7,4] [] [] t135298 = true := by
  decide +kernel
def t135297 : CertTree := (.conflictDup 1 3 8 10)
theorem t135297_ok : checkTreeNode 11 72 11 [2,1,10,9,6,8,5,0,7,4] [] [] t135297 = true := by
  decide +kernel
def t135296 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t135296_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,5,0,7,4] [10] [] t135296 = true := by
  decide +kernel
def t135295 : CertTree := (.advance 8 10 t171061)
theorem t135295_ok : checkTreeNode 11 72 11 [2,1,9,8,6,0,5,0,7,4] [] [] t135295 = true := by
  dsimp only [t135295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171061_ok]
  decide +kernel
def t135294 : CertTree := (.conflictDup 4 6 8 10)
theorem t135294_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,5,7,10,4] [] [] t135294 = true := by
  decide +kernel
def t135293 : CertTree := (.conflictDup 1 4 5 8)
theorem t135293_ok : checkTreeNode 11 72 11 [2,1,10,9,6,8,5,7,0,4] [] [] t135293 = true := by
  decide +kernel
def t135292 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135292_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,5,7,0,4] [10] [] t135292 = true := by
  decide +kernel
def t135291 : CertTree := (.conflictDup 4 6 7 9)
theorem t135291_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,5,7,9,4] [] [] t135291 = true := by
  decide +kernel
def t135290 : CertTree := (.conflictDup 0 3 8 10)
theorem t135290_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,5,7,9,4] [] [] t135290 = true := by
  decide +kernel
def t135289 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135289_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,5,7,9,4] [10] [] t135289 = true := by
  decide +kernel
def t135288 : CertTree := (.advance 0 3 t171060)
theorem t135288_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,5,7,10,4] [] [] t135288 = true := by
  dsimp only [t135288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171060_ok]
  decide +kernel
def t135287 : CertTree := (.advance 0 3 t171059)
theorem t135287_ok : checkTreeNode 11 72 11 [2,1,8,0,6,10,5,7,0,4] [] [] t135287 = true := by
  dsimp only [t135287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171059_ok]
  decide +kernel
def t135286 : CertTree := (.advance 0 3 t171058)
theorem t135286_ok : checkTreeNode 11 72 11 [2,1,8,10,6,0,5,7,0,4] [] [] t135286 = true := by
  dsimp only [t135286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171058_ok]
  decide +kernel
def t135285 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t135285_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,5,7,0,4] [10] [] t135285 = true := by
  decide +kernel
def t135284 : CertTree := (.conflictDup 4 7 7 10)
theorem t135284_ok : checkTreeNode 11 72 11 [2,1,0,7,6,10,5,9,8,4] [] [] t135284 = true := by
  decide +kernel
def t135283 : CertTree := (.conflictDup 2 4 7 9)
theorem t135283_ok : checkTreeNode 11 72 11 [2,1,10,7,6,0,5,9,8,4] [] [] t135283 = true := by
  decide +kernel
def t135282 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t135282_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,5,9,8,4] [10] [] t135282 = true := by
  decide +kernel
def t135281 : CertTree := (.conflictDup 3 6 7 10)
theorem t135281_ok : checkTreeNode 11 72 11 [2,1,0,7,6,9,5,10,8,4] [] [] t135281 = true := by
  decide +kernel
def t135280 : CertTree := (.conflictDup 0 4 4 7)
theorem t135280_ok : checkTreeNode 11 72 11 [2,1,10,7,6,9,5,0,8,4] [] [] t135280 = true := by
  decide +kernel
def t135279 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t135279_ok : checkTreeNode 11 72 11 [2,1,0,7,6,9,5,0,8,4] [10] [] t135279 = true := by
  decide +kernel
def t135278 : CertTree := (.branch false t171054 [(3,t171055),(5,t171056),(7,t171057)])
theorem t135278_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,5,0,9,4] [] [] t135278 = true := by
  dsimp only [t135278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171054_ok,t171055_ok,t171056_ok,t171057_ok]
  decide +kernel
def t135277 : CertTree := (.branch false t171050 [(3,t171051),(5,t171052),(8,t171053)])
theorem t135277_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,5,9,0,4] [] [] t135277 = true := by
  dsimp only [t135277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171050_ok,t171051_ok,t171052_ok,t171053_ok]
  decide +kernel
def t135276 : CertTree := (.branch false t171046 [(3,t171047),(7,t171048),(8,t171049)])
theorem t135276_ok : checkTreeNode 11 72 11 [2,1,7,0,6,9,5,0,0,4] [] [] t135276 = true := by
  dsimp only [t135276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171046_ok,t171047_ok,t171048_ok,t171049_ok]
  decide +kernel
def t135275 : CertTree := (.conflictDup 4 6 7 10)
theorem t135275_ok : checkTreeNode 11 72 11 [2,1,0,6,10,9,5,8,7,4] [] [] t135275 = true := by
  decide +kernel
def t135274 : CertTree := (.conflictDup 1 3 8 10)
theorem t135274_ok : checkTreeNode 11 72 11 [2,1,10,6,0,9,5,8,7,4] [] [] t135274 = true := by
  decide +kernel
def t135273 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135273_ok : checkTreeNode 11 72 11 [2,1,0,6,0,9,5,8,7,4] [10] [] t135273 = true := by
  decide +kernel
def t135272 : CertTree := (.conflictDup 3 5 7 9)
theorem t135272_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,5,9,7,4] [] [] t135272 = true := by
  decide +kernel
def t135271 : CertTree := (.conflictDup 1 3 8 10)
theorem t135271_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,5,9,7,4] [] [] t135271 = true := by
  decide +kernel
def t135270 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135270_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,5,9,7,4] [10] [] t135270 = true := by
  decide +kernel
def t135269 : CertTree := (.conflictDup 4 6 7 9)
theorem t135269_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,5,10,7,4] [] [] t135269 = true := by
  decide +kernel
def t135268 : CertTree := (.conflictDup 1 3 8 10)
theorem t135268_ok : checkTreeNode 11 72 11 [2,1,10,6,9,8,5,0,7,4] [] [] t135268 = true := by
  decide +kernel
def t135267 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t135267_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,5,0,7,4] [10] [] t135267 = true := by
  decide +kernel
def t135266 : CertTree := (.conflictDup 4 6 7 9)
theorem t135266_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,5,7,10,4] [] [] t135266 = true := by
  decide +kernel
def t135265 : CertTree := (.conflictDup 0 3 5 7)
theorem t135265_ok : checkTreeNode 11 72 11 [2,1,10,6,9,8,5,7,0,4] [] [] t135265 = true := by
  decide +kernel
def t135264 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135264_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,5,7,0,4] [10] [] t135264 = true := by
  decide +kernel
def t135263 : CertTree := (.branch false t171044 [(2,t171045)])
theorem t135263_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,5,7,9,4] [] [] t135263 = true := by
  dsimp only [t135263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171044_ok,t171045_ok]
  decide +kernel
def t135262 : CertTree := (.conflictDup 0 3 8 10)
theorem t135262_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,5,7,9,4] [] [] t135262 = true := by
  decide +kernel
def t135261 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135261_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,5,7,9,4] [10] [] t135261 = true := by
  decide +kernel
def t135260 : CertTree := (.conflictDup 3 6 7 10)
theorem t135260_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,5,8,10,4] [] [] t135260 = true := by
  decide +kernel
def t135259 : CertTree := (.conflictDup 0 3 6 8)
theorem t135259_ok : checkTreeNode 11 72 11 [2,1,10,6,9,7,5,8,0,4] [] [] t135259 = true := by
  decide +kernel
def t135258 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135258_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,5,8,0,4] [10] [] t135258 = true := by
  decide +kernel
def t135257 : CertTree := (.conflictDup 4 6 6 8)
theorem t135257_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,5,10,9,4] [] [] t135257 = true := by
  decide +kernel
def t135256 : CertTree := (.conflictDup 0 3 8 10)
theorem t135256_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,5,0,9,4] [] [] t135256 = true := by
  decide +kernel
def t135255 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t135255_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,5,0,9,4] [10] [] t135255 = true := by
  decide +kernel
def t135254 : CertTree := (.conflictDup 4 6 7 9)
theorem t135254_ok : checkTreeNode 11 72 11 [2,1,0,6,7,10,5,9,8,4] [] [] t135254 = true := by
  decide +kernel
def t135253 : CertTree := (.conflictDup 1 4 7 9)
theorem t135253_ok : checkTreeNode 11 72 11 [2,1,10,6,7,0,5,9,8,4] [] [] t135253 = true := by
  decide +kernel
def t135252 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t135252_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,5,9,8,4] [10] [] t135252 = true := by
  decide +kernel
def t135251 : CertTree := (.conflictDup 3 6 7 10)
theorem t135251_ok : checkTreeNode 11 72 11 [2,1,0,6,7,9,5,10,8,4] [] [] t135251 = true := by
  decide +kernel
def t135250 : CertTree := (.conflictDup 2 4 4 6)
theorem t135250_ok : checkTreeNode 11 72 11 [2,1,10,6,7,9,5,0,8,4] [] [] t135250 = true := by
  decide +kernel
def t135249 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t135249_ok : checkTreeNode 11 72 11 [2,1,0,6,7,9,5,0,8,4] [10] [] t135249 = true := by
  decide +kernel
def t96457 : CertTree := (.branch false t135329 [(2,t135330),(3,t135331)])
theorem t96457_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,5,7,9,4] [] [] t96457 = true := by
  dsimp only [t96457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135329_ok,t135330_ok,t135331_ok]
  decide +kernel
def t96456 : CertTree := (.branch false t135326 [(2,t135327),(8,t135328)])
theorem t96456_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,5,7,0,4] [] [] t96456 = true := by
  dsimp only [t96456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135326_ok,t135327_ok,t135328_ok]
  decide +kernel
def t96455 : CertTree := (.conflictDup 0 3 6 8)
theorem t96455_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,5,7,0,4] [] [] t96455 = true := by
  decide +kernel
def t96454 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96454_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,5,7,0,4] [9] [] t96454 = true := by
  decide +kernel
def t96453 : CertTree := (.branch false t135323 [(2,t135324),(4,t135325)])
theorem t96453_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,5,7,9,4] [] [] t96453 = true := by
  dsimp only [t96453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135323_ok,t135324_ok,t135325_ok]
  decide +kernel
def t96452 : CertTree := (.branch false t135320 [(2,t135321),(8,t135322)])
theorem t96452_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,5,7,0,4] [] [] t96452 = true := by
  dsimp only [t96452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135320_ok,t135321_ok,t135322_ok]
  decide +kernel
def t96451 : CertTree := (.conflictDup 0 3 6 8)
theorem t96451_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,5,7,0,4] [] [] t96451 = true := by
  decide +kernel
def t96450 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96450_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,5,7,0,4] [9] [] t96450 = true := by
  decide +kernel
def t96449 : CertTree := (.branch false t135317 [(2,t135318),(3,t135319)])
theorem t96449_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,5,9,8,4] [] [] t96449 = true := by
  dsimp only [t96449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135317_ok,t135318_ok,t135319_ok]
  decide +kernel
def t96448 : CertTree := (.branch false t135314 [(2,t135315),(7,t135316)])
theorem t96448_ok : checkTreeNode 11 72 10 [2,1,0,9,7,6,5,0,8,4] [] [] t96448 = true := by
  dsimp only [t96448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135314_ok,t135315_ok,t135316_ok]
  decide +kernel
def t96447 : CertTree := (.conflictDup 0 3 8 10)
theorem t96447_ok : checkTreeNode 11 72 10 [2,1,9,0,7,6,5,0,8,4] [] [] t96447 = true := by
  decide +kernel
def t96446 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t96446_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,5,0,8,4] [9] [] t96446 = true := by
  decide +kernel
def t96445 : CertTree := (.conflictDup 4 6 8 10)
theorem t96445_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,5,0,9,4] [] [] t96445 = true := by
  decide +kernel
def t96444 : CertTree := (.branch false t135311 [(2,t135312),(8,t135313)])
theorem t96444_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,5,9,0,4] [] [] t96444 = true := by
  dsimp only [t96444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135311_ok,t135312_ok,t135313_ok]
  decide +kernel
def t96443 : CertTree := (.conflictDup 1 4 4 7)
theorem t96443_ok : checkTreeNode 11 72 10 [2,1,9,8,7,6,5,0,0,4] [] [] t96443 = true := by
  decide +kernel
def t96442 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96442_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,5,0,0,4] [9] [] t96442 = true := by
  decide +kernel
def t96441 : CertTree := (.branch false t135308 [(2,t135309),(4,t135310)])
theorem t96441_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,5,9,8,4] [] [] t96441 = true := by
  dsimp only [t96441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135308_ok,t135309_ok,t135310_ok]
  decide +kernel
def t96440 : CertTree := (.branch false t135305 [(2,t135306),(7,t135307)])
theorem t96440_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,5,0,8,4] [] [] t96440 = true := by
  dsimp only [t96440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135305_ok,t135306_ok,t135307_ok]
  decide +kernel
def t96439 : CertTree := (.conflictDup 0 3 8 10)
theorem t96439_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,5,0,8,4] [] [] t96439 = true := by
  decide +kernel
def t96438 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96438_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,5,0,8,4] [9] [] t96438 = true := by
  decide +kernel
def t96437 : CertTree := (.conflictDup 6 8 8 10)
theorem t96437_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,5,8,9,4] [] [] t96437 = true := by
  decide +kernel
def t96436 : CertTree := (.branch false t135302 [(2,t135303),(8,t135304)])
theorem t96436_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,5,8,0,4] [] [] t96436 = true := by
  dsimp only [t96436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135302_ok,t135303_ok,t135304_ok]
  decide +kernel
def t96435 : CertTree := (.conflictDup 0 4 5 8)
theorem t96435_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,5,8,0,4] [] [] t96435 = true := by
  decide +kernel
def t96434 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96434_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,5,8,0,4] [9] [] t96434 = true := by
  decide +kernel
def t96433 : CertTree := (.branch false t135299 [(2,t135300),(7,t135301)])
theorem t96433_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,5,0,9,4] [] [] t96433 = true := by
  dsimp only [t96433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135299_ok,t135300_ok,t135301_ok]
  decide +kernel
def t96432 : CertTree := (.conflictDup 4 6 6 8)
theorem t96432_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,5,9,0,4] [] [] t96432 = true := by
  decide +kernel
def t96431 : CertTree := (.conflictDup 0 4 4 7)
theorem t96431_ok : checkTreeNode 11 72 10 [2,1,9,7,8,6,5,0,0,4] [] [] t96431 = true := by
  decide +kernel
def t96430 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96430_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,5,0,0,4] [9] [] t96430 = true := by
  decide +kernel
def t96429 : CertTree := (.conflictDup 4 6 7 9)
theorem t96429_ok : checkTreeNode 11 72 10 [2,1,0,0,6,9,5,8,7,4] [] [] t96429 = true := by
  decide +kernel
def t96428 : CertTree := (.conflictDup 3 5 7 9)
theorem t96428_ok : checkTreeNode 11 72 10 [2,1,0,9,6,0,5,8,7,4] [] [] t96428 = true := by
  decide +kernel
def t96427 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t96427_ok : checkTreeNode 11 72 10 [2,1,9,0,6,0,5,8,7,4] [] [] t96427 = true := by
  decide +kernel
def t96426 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96426_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,5,8,7,4] [9] [] t96426 = true := by
  decide +kernel
def t96425 : CertTree := (.conflictDup 4 6 6 8)
theorem t96425_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,5,9,7,4] [] [] t96425 = true := by
  decide +kernel
def t96424 : CertTree := (.branch false t135296 [(2,t135297),(7,t135298)])
theorem t96424_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,5,0,7,4] [] [] t96424 = true := by
  dsimp only [t96424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135296_ok,t135297_ok,t135298_ok]
  decide +kernel
def t96423 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t96423_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,5,0,7,4] [] [] t96423 = true := by
  decide +kernel
def t96422 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t96422_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,5,0,7,4] [9] [] t96422 = true := by
  decide +kernel
def t96421 : CertTree := (.conflictDup 3 5 6 8)
theorem t96421_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,9,7,4] [] [] t96421 = true := by
  decide +kernel
def t96420 : CertTree := (.conflictDup 3 5 5 7)
theorem t96420_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,5,0,7,4] [] [] t96420 = true := by
  decide +kernel
def t96419 : CertTree := (.advance 1 3 t135295)
theorem t96419_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,5,0,7,4] [] [] t96419 = true := by
  dsimp only [t96419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135295_ok]
  decide +kernel
def t96418 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96418_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,0,7,4] [9] [] t96418 = true := by
  decide +kernel
def t96417 : CertTree := (.conflictDup 5 7 8 10)
theorem t96417_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,5,7,9,4] [] [] t96417 = true := by
  decide +kernel
def t96416 : CertTree := (.branch false t135292 [(2,t135293),(8,t135294)])
theorem t96416_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,5,7,0,4] [] [] t96416 = true := by
  dsimp only [t96416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135292_ok,t135293_ok,t135294_ok]
  decide +kernel
def t96415 : CertTree := (.conflictDup 0 3 6 8)
theorem t96415_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,5,7,0,4] [] [] t96415 = true := by
  decide +kernel
def t96414 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96414_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,5,7,0,4] [9] [] t96414 = true := by
  decide +kernel
def t96413 : CertTree := (.branch false t135289 [(2,t135290),(5,t135291)])
theorem t96413_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,7,9,4] [] [] t96413 = true := by
  dsimp only [t96413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135289_ok,t135290_ok,t135291_ok]
  decide +kernel
def t96412 : CertTree := (.conflictDup 3 5 5 7)
theorem t96412_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,5,7,0,4] [] [] t96412 = true := by
  decide +kernel
def t96411 : CertTree := (.conflictDup 0 3 6 8)
theorem t96411_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,5,7,0,4] [] [] t96411 = true := by
  decide +kernel
def t96410 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96410_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,7,0,4] [9] [] t96410 = true := by
  decide +kernel
def t96409 : CertTree := (.branch false t135285 [(3,t135286),(5,t135287),(8,t135288)])
theorem t96409_ok : checkTreeNode 11 72 10 [2,1,8,0,6,0,5,7,0,4] [] [] t96409 = true := by
  dsimp only [t96409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135285_ok,t135286_ok,t135287_ok,t135288_ok]
  decide +kernel
def t96408 : CertTree := (.conflictDup 4 6 8 10)
theorem t96408_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,5,0,9,4] [] [] t96408 = true := by
  decide +kernel
def t96407 : CertTree := (.conflictDup 3 5 6 8)
theorem t96407_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,5,9,0,4] [] [] t96407 = true := by
  decide +kernel
def t96406 : CertTree := (.conflictDup 0 3 5 7)
theorem t96406_ok : checkTreeNode 11 72 10 [2,1,9,8,6,7,5,0,0,4] [] [] t96406 = true := by
  decide +kernel
def t96405 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96405_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,5,0,0,4] [9] [] t96405 = true := by
  decide +kernel
def t96404 : CertTree := (.branch false t135282 [(2,t135283),(5,t135284)])
theorem t96404_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,5,9,8,4] [] [] t96404 = true := by
  dsimp only [t96404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135282_ok,t135283_ok,t135284_ok]
  decide +kernel
def t96403 : CertTree := (.branch false t135279 [(2,t135280),(7,t135281)])
theorem t96403_ok : checkTreeNode 11 72 10 [2,1,0,7,6,9,5,0,8,4] [] [] t96403 = true := by
  dsimp only [t96403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135279_ok,t135280_ok,t135281_ok]
  decide +kernel
def t96402 : CertTree := (.conflictDup 0 3 8 10)
theorem t96402_ok : checkTreeNode 11 72 10 [2,1,9,7,6,0,5,0,8,4] [] [] t96402 = true := by
  decide +kernel
def t96401 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96401_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,5,0,8,4] [9] [] t96401 = true := by
  decide +kernel
def t96400 : CertTree := (.advance 0 3 t135278)
theorem t96400_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,5,0,9,4] [] [] t96400 = true := by
  dsimp only [t96400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135278_ok]
  decide +kernel
def t96399 : CertTree := (.advance 0 3 t135277)
theorem t96399_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,5,9,0,4] [] [] t96399 = true := by
  dsimp only [t96399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135277_ok]
  decide +kernel
def t96398 : CertTree := (.advance 0 3 t135276)
theorem t96398_ok : checkTreeNode 11 72 10 [2,1,7,0,6,9,5,0,0,4] [] [] t96398 = true := by
  dsimp only [t96398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135276_ok]
  decide +kernel
def t96397 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t96397_ok : checkTreeNode 11 72 10 [2,1,7,9,6,0,5,0,0,4] [] [] t96397 = true := by
  decide +kernel
def t96396 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t96396_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,5,0,0,4] [9] [] t96396 = true := by
  decide +kernel
def t96395 : CertTree := (.branch false t135273 [(2,t135274),(4,t135275)])
theorem t96395_ok : checkTreeNode 11 72 10 [2,1,0,6,0,9,5,8,7,4] [] [] t96395 = true := by
  dsimp only [t96395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135273_ok,t135274_ok,t135275_ok]
  decide +kernel
def t96394 : CertTree := (.conflictDup 3 5 7 9)
theorem t96394_ok : checkTreeNode 11 72 10 [2,1,0,6,9,0,5,8,7,4] [] [] t96394 = true := by
  decide +kernel
def t96393 : CertTree := (.conflictDup 2 4 7 9)
theorem t96393_ok : checkTreeNode 11 72 10 [2,1,9,6,0,0,5,8,7,4] [] [] t96393 = true := by
  decide +kernel
def t96392 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96392_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,5,8,7,4] [9] [] t96392 = true := by
  decide +kernel
def t96391 : CertTree := (.branch false t135270 [(2,t135271),(4,t135272)])
theorem t96391_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,5,9,7,4] [] [] t96391 = true := by
  dsimp only [t96391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135270_ok,t135271_ok,t135272_ok]
  decide +kernel
def t96390 : CertTree := (.branch false t135267 [(2,t135268),(7,t135269)])
theorem t96390_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,5,0,7,4] [] [] t96390 = true := by
  dsimp only [t96390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135267_ok,t135268_ok,t135269_ok]
  decide +kernel
def t96389 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t96389_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,5,0,7,4] [] [] t96389 = true := by
  decide +kernel
def t96388 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96388_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,5,0,7,4] [9] [] t96388 = true := by
  decide +kernel
def t96387 : CertTree := (.conflictDup 3 5 6 8)
theorem t96387_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,9,7,4] [] [] t96387 = true := by
  decide +kernel
def t96386 : CertTree := (.conflictDup 3 5 5 7)
theorem t96386_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,5,0,7,4] [] [] t96386 = true := by
  decide +kernel
def t96385 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t96385_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,5,0,7,4] [] [] t96385 = true := by
  decide +kernel
def t96384 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96384_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,0,7,4] [9] [] t96384 = true := by
  decide +kernel
def t96383 : CertTree := (.conflictDup 5 7 8 10)
theorem t96383_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,5,7,9,4] [] [] t96383 = true := by
  decide +kernel
def t96382 : CertTree := (.branch false t135264 [(2,t135265),(8,t135266)])
theorem t96382_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,5,7,0,4] [] [] t96382 = true := by
  dsimp only [t96382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135264_ok,t135265_ok,t135266_ok]
  decide +kernel
def t96381 : CertTree := (.conflictDup 0 3 6 8)
theorem t96381_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,5,7,0,4] [] [] t96381 = true := by
  decide +kernel
def t96380 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96380_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,5,7,0,4] [9] [] t96380 = true := by
  decide +kernel
def t96379 : CertTree := (.branch false t135261 [(2,t135262),(5,t135263)])
theorem t96379_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,7,9,4] [] [] t96379 = true := by
  dsimp only [t96379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135261_ok,t135262_ok,t135263_ok]
  decide +kernel
def t96378 : CertTree := (.conflictDup 3 5 5 7)
theorem t96378_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,5,7,0,4] [] [] t96378 = true := by
  decide +kernel
def t96377 : CertTree := (.conflictDup 0 3 6 8)
theorem t96377_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,5,7,0,4] [] [] t96377 = true := by
  decide +kernel
def t96376 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96376_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,7,0,4] [9] [] t96376 = true := by
  decide +kernel
def t96375 : CertTree := (.conflictDup 6 8 8 10)
theorem t96375_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,5,8,9,4] [] [] t96375 = true := by
  decide +kernel
def t96374 : CertTree := (.branch false t135258 [(2,t135259),(8,t135260)])
theorem t96374_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,5,8,0,4] [] [] t96374 = true := by
  dsimp only [t96374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135258_ok,t135259_ok,t135260_ok]
  decide +kernel
def t96373 : CertTree := (.conflictDup 0 3 5 7)
theorem t96373_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,5,8,0,4] [] [] t96373 = true := by
  decide +kernel
def t96372 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96372_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,5,8,0,4] [9] [] t96372 = true := by
  decide +kernel
def t96371 : CertTree := (.branch false t135255 [(2,t135256),(7,t135257)])
theorem t96371_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,5,0,9,4] [] [] t96371 = true := by
  dsimp only [t96371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135255_ok,t135256_ok,t135257_ok]
  decide +kernel
def t96370 : CertTree := (.conflictDup 3 5 6 8)
theorem t96370_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,5,9,0,4] [] [] t96370 = true := by
  decide +kernel
def t96369 : CertTree := (.conflictDup 0 3 5 7)
theorem t96369_ok : checkTreeNode 11 72 10 [2,1,9,6,8,7,5,0,0,4] [] [] t96369 = true := by
  decide +kernel
def t96368 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96368_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,5,0,0,4] [9] [] t96368 = true := by
  decide +kernel
def t96367 : CertTree := (.branch false t135252 [(2,t135253),(5,t135254)])
theorem t96367_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,5,9,8,4] [] [] t96367 = true := by
  dsimp only [t96367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135252_ok,t135253_ok,t135254_ok]
  decide +kernel
def t96366 : CertTree := (.branch false t135249 [(2,t135250),(7,t135251)])
theorem t96366_ok : checkTreeNode 11 72 10 [2,1,0,6,7,9,5,0,8,4] [] [] t96366 = true := by
  dsimp only [t96366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135249_ok,t135250_ok,t135251_ok]
  decide +kernel
def t96365 : CertTree := (.conflictDup 0 3 8 10)
theorem t96365_ok : checkTreeNode 11 72 10 [2,1,9,6,7,0,5,0,8,4] [] [] t96365 = true := by
  decide +kernel
def t96364 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96364_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,5,0,8,4] [9] [] t96364 = true := by
  decide +kernel
def t58920 : CertTree := (.conflictDup 6 8 8 10)
theorem t58920_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,5,7,8,4] [] [] t58920 = true := by
  decide +kernel
def t58919 : CertTree := (.branch false t96454 [(2,t96455),(3,t96456),(8,t96457)])
theorem t58919_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,5,7,0,4] [] [] t58919 = true := by
  dsimp only [t58919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96454_ok,t96455_ok,t96456_ok,t96457_ok]
  decide +kernel
def t58918 : CertTree := (.branch false t96450 [(2,t96451),(4,t96452),(8,t96453)])
theorem t58918_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,5,7,0,4] [] [] t58918 = true := by
  dsimp only [t58918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96450_ok,t96451_ok,t96452_ok,t96453_ok]
  decide +kernel
def t58917 : CertTree := (.conflictDup 0 3 5 7)
theorem t58917_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,5,7,0,4] [] [] t58917 = true := by
  decide +kernel
def t58916 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t58916_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,5,7,0,4] [8] [] t58916 = true := by
  decide +kernel
def t58915 : CertTree := (.branch false t96446 [(2,t96447),(3,t96448),(7,t96449)])
theorem t58915_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,5,0,8,4] [] [] t58915 = true := by
  dsimp only [t58915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96446_ok,t96447_ok,t96448_ok,t96449_ok]
  decide +kernel
def t58914 : CertTree := (.conflictDup 4 6 6 8)
theorem t58914_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,5,8,0,4] [] [] t58914 = true := by
  decide +kernel
def t58913 : CertTree := (.branch false t96442 [(2,t96443),(7,t96444),(8,t96445)])
theorem t58913_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,5,0,0,4] [] [] t58913 = true := by
  dsimp only [t58913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96442_ok,t96443_ok,t96444_ok,t96445_ok]
  decide +kernel
def t58912 : CertTree := (.conflictDup 0 3 5 7)
theorem t58912_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,5,0,0,4] [] [] t58912 = true := by
  decide +kernel
def t58911 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t58911_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,5,0,0,4] [8] [] t58911 = true := by
  decide +kernel
def t58910 : CertTree := (.branch false t96438 [(2,t96439),(4,t96440),(7,t96441)])
theorem t58910_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,5,0,8,4] [] [] t58910 = true := by
  dsimp only [t58910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96438_ok,t96439_ok,t96440_ok,t96441_ok]
  decide +kernel
def t58909 : CertTree := (.branch false t96434 [(2,t96435),(4,t96436),(8,t96437)])
theorem t58909_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,5,8,0,4] [] [] t58909 = true := by
  dsimp only [t58909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96434_ok,t96435_ok,t96436_ok,t96437_ok]
  decide +kernel
def t58908 : CertTree := (.branch false t96430 [(2,t96431),(7,t96432),(8,t96433)])
theorem t58908_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,5,0,0,4] [] [] t58908 = true := by
  dsimp only [t58908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96430_ok,t96431_ok,t96432_ok,t96433_ok]
  decide +kernel
def t58907 : CertTree := (.conflictDup 0 3 5 7)
theorem t58907_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,5,0,0,4] [] [] t58907 = true := by
  decide +kernel
def t58906 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t58906_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,5,0,0,4] [8] [] t58906 = true := by
  decide +kernel
def t58905 : CertTree := (.branch false t96426 [(2,t96427),(3,t96428),(5,t96429)])
theorem t58905_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,8,7,4] [] [] t58905 = true := by
  dsimp only [t58905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96426_ok,t96427_ok,t96428_ok,t96429_ok]
  decide +kernel
def t58904 : CertTree := (.branch false t96422 [(2,t96423),(3,t96424),(7,t96425)])
theorem t58904_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,5,0,7,4] [] [] t58904 = true := by
  dsimp only [t58904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96422_ok,t96423_ok,t96424_ok,t96425_ok]
  decide +kernel
def t58903 : CertTree := (.branch false t96418 [(2,t96419),(5,t96420),(7,t96421)])
theorem t58903_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,5,0,7,4] [] [] t58903 = true := by
  dsimp only [t58903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96418_ok,t96419_ok,t96420_ok,t96421_ok]
  decide +kernel
def t58902 : CertTree := (.conflictDup 0 3 8 10)
theorem t58902_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,5,0,7,4] [] [] t58902 = true := by
  decide +kernel
def t58901 : CertTree := (.dual 50 [(3,p 0x54a41c990628f2c518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0x54841c78e628b1c318818c2),(1,p 0x842078c628b1c318818c2)] [])
theorem t58901_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,0,7,4] [8] [] t58901 = true := by
  decide +kernel
def t58900 : CertTree := (.conflictDup 6 8 8 10)
theorem t58900_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,7,8,4] [] [] t58900 = true := by
  decide +kernel
def t58899 : CertTree := (.branch false t96414 [(2,t96415),(3,t96416),(8,t96417)])
theorem t58899_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,5,7,0,4] [] [] t58899 = true := by
  dsimp only [t58899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96414_ok,t96415_ok,t96416_ok,t96417_ok]
  decide +kernel
def t58898 : CertTree := (.branch false t96410 [(2,t96411),(5,t96412),(8,t96413)])
theorem t58898_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,5,7,0,4] [] [] t58898 = true := by
  dsimp only [t58898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96410_ok,t96411_ok,t96412_ok,t96413_ok]
  decide +kernel
def t58897 : CertTree := (.advance 1 3 t96409)
theorem t58897_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,5,7,0,4] [] [] t58897 = true := by
  dsimp only [t58897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96409_ok]
  decide +kernel
def t58896 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t58896_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,7,0,4] [8] [] t58896 = true := by
  decide +kernel
def t58895 : CertTree := (.conflictDup 5 7 8 10)
theorem t58895_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,5,0,8,4] [] [] t58895 = true := by
  decide +kernel
def t58894 : CertTree := (.conflictDup 4 6 6 8)
theorem t58894_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,5,8,0,4] [] [] t58894 = true := by
  decide +kernel
def t58893 : CertTree := (.branch false t96405 [(2,t96406),(7,t96407),(8,t96408)])
theorem t58893_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,5,0,0,4] [] [] t58893 = true := by
  dsimp only [t58893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96405_ok,t96406_ok,t96407_ok,t96408_ok]
  decide +kernel
def t58892 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t58892_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,5,0,0,4] [] [] t58892 = true := by
  decide +kernel
def t58891 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t58891_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,5,0,0,4] [8] [] t58891 = true := by
  decide +kernel
def t58890 : CertTree := (.branch false t96401 [(2,t96402),(5,t96403),(7,t96404)])
theorem t58890_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,5,0,8,4] [] [] t58890 = true := by
  dsimp only [t58890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96401_ok,t96402_ok,t96403_ok,t96404_ok]
  decide +kernel
def t58889 : CertTree := (.conflictDup 3 5 6 8)
theorem t58889_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,5,8,0,4] [] [] t58889 = true := by
  decide +kernel
def t58888 : CertTree := (.conflictDup 3 5 5 7)
theorem t58888_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,5,0,0,4] [] [] t58888 = true := by
  decide +kernel
def t58887 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t58887_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,5,0,0,4] [] [] t58887 = true := by
  decide +kernel
def t58886 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t58886_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,5,0,0,4] [8] [] t58886 = true := by
  decide +kernel
def t58885 : CertTree := (.branch false t96396 [(3,t96397),(5,t96398),(7,t96399),(8,t96400)])
theorem t58885_ok : checkTreeNode 11 72 9 [2,1,7,0,6,0,5,0,0,4] [] [] t58885 = true := by
  dsimp only [t58885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96396_ok,t96397_ok,t96398_ok,t96399_ok,t96400_ok]
  decide +kernel
def t58884 : CertTree := (.branch false t96392 [(2,t96393),(4,t96394),(5,t96395)])
theorem t58884_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,8,7,4] [] [] t58884 = true := by
  dsimp only [t58884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96392_ok,t96393_ok,t96394_ok,t96395_ok]
  decide +kernel
def t58883 : CertTree := (.branch false t96388 [(2,t96389),(4,t96390),(7,t96391)])
theorem t58883_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,5,0,7,4] [] [] t58883 = true := by
  dsimp only [t58883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96388_ok,t96389_ok,t96390_ok,t96391_ok]
  decide +kernel
def t58882 : CertTree := (.branch false t96384 [(2,t96385),(5,t96386),(7,t96387)])
theorem t58882_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,5,0,7,4] [] [] t58882 = true := by
  dsimp only [t58882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96384_ok,t96385_ok,t96386_ok,t96387_ok]
  decide +kernel
def t58881 : CertTree := (.conflictDup 0 3 8 10)
theorem t58881_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,5,0,7,4] [] [] t58881 = true := by
  decide +kernel
def t58880 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t58880_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,0,7,4] [8] [] t58880 = true := by
  decide +kernel
def t58879 : CertTree := (.conflictDup 6 8 8 10)
theorem t58879_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,7,8,4] [] [] t58879 = true := by
  decide +kernel
def t58878 : CertTree := (.branch false t96380 [(2,t96381),(4,t96382),(8,t96383)])
theorem t58878_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,5,7,0,4] [] [] t58878 = true := by
  dsimp only [t58878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96380_ok,t96381_ok,t96382_ok,t96383_ok]
  decide +kernel
def t58877 : CertTree := (.branch false t96376 [(2,t96377),(5,t96378),(8,t96379)])
theorem t58877_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,5,7,0,4] [] [] t58877 = true := by
  dsimp only [t58877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96376_ok,t96377_ok,t96378_ok,t96379_ok]
  decide +kernel
def t58876 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t58876_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,5,7,0,4] [] [] t58876 = true := by
  decide +kernel
def t58875 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t58875_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,7,0,4] [8] [] t58875 = true := by
  decide +kernel
def t58874 : CertTree := (.conflictDup 5 7 8 10)
theorem t58874_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,5,0,8,4] [] [] t58874 = true := by
  decide +kernel
def t58873 : CertTree := (.branch false t96372 [(2,t96373),(4,t96374),(8,t96375)])
theorem t58873_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,5,8,0,4] [] [] t58873 = true := by
  dsimp only [t58873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96372_ok,t96373_ok,t96374_ok,t96375_ok]
  decide +kernel
def t58872 : CertTree := (.branch false t96368 [(2,t96369),(7,t96370),(8,t96371)])
theorem t58872_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,5,0,0,4] [] [] t58872 = true := by
  dsimp only [t58872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96368_ok,t96369_ok,t96370_ok,t96371_ok]
  decide +kernel
def t58871 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t58871_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,5,0,0,4] [] [] t58871 = true := by
  decide +kernel
def t58870 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t58870_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,5,0,0,4] [8] [] t58870 = true := by
  decide +kernel
def t58869 : CertTree := (.branch false t96364 [(2,t96365),(5,t96366),(7,t96367)])
theorem t58869_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,5,0,8,4] [] [] t58869 = true := by
  dsimp only [t58869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96364_ok,t96365_ok,t96366_ok,t96367_ok]
  decide +kernel
def t58868 : CertTree := (.conflictDup 3 5 6 8)
theorem t58868_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,5,8,0,4] [] [] t58868 = true := by
  decide +kernel
def t58867 : CertTree := (.conflictDup 3 5 5 7)
theorem t58867_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,5,0,0,4] [] [] t58867 = true := by
  decide +kernel
def t58866 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t58866_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,5,0,0,4] [] [] t58866 = true := by
  decide +kernel
def t58865 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t58865_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,5,0,0,4] [8] [] t58865 = true := by
  decide +kernel
def t30023 : CertTree := (.conflictDup 5 7 8 10)
theorem t30023_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,5,0,7,4] [] [] t30023 = true := by
  decide +kernel
def t30022 : CertTree := (.branch false t58916 [(2,t58917),(3,t58918),(4,t58919),(8,t58920)])
theorem t30022_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,5,7,0,4] [] [] t30022 = true := by
  dsimp only [t30022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58916_ok,t58917_ok,t58918_ok,t58919_ok,t58920_ok]
  decide +kernel
def t30021 : CertTree := (.branch false t58911 [(2,t58912),(3,t58913),(7,t58914),(8,t58915)])
theorem t30021_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,5,0,0,4] [] [] t30021 = true := by
  dsimp only [t30021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58911_ok,t58912_ok,t58913_ok,t58914_ok,t58915_ok]
  decide +kernel
def t30020 : CertTree := (.branch false t58906 [(2,t58907),(4,t58908),(7,t58909),(8,t58910)])
theorem t30020_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,5,0,0,4] [] [] t30020 = true := by
  dsimp only [t30020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58906_ok,t58907_ok,t58908_ok,t58909_ok,t58910_ok]
  decide +kernel
def t30019 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t30019_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,5,0,0,4] [] [] t30019 = true := by
  decide +kernel
def t30018 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t30018_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,5,0,0,4] [7] [] t30018 = true := by
  decide +kernel
def t30017 : CertTree := (.branch false t58901 [(2,t58902),(3,t58903),(5,t58904),(7,t58905)])
theorem t30017_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,0,7,4] [] [] t30017 = true := by
  dsimp only [t30017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58901_ok,t58902_ok,t58903_ok,t58904_ok,t58905_ok]
  decide +kernel
def t30016 : CertTree := (.branch false t58896 [(2,t58897),(3,t58898),(5,t58899),(8,t58900)])
theorem t30016_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,7,0,4] [] [] t30016 = true := by
  dsimp only [t30016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58896_ok,t58897_ok,t58898_ok,t58899_ok,t58900_ok]
  decide +kernel
def t30015 : CertTree := (.branch false t58891 [(2,t58892),(3,t58893),(7,t58894),(8,t58895)])
theorem t30015_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,5,0,0,4] [] [] t30015 = true := by
  dsimp only [t30015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58891_ok,t58892_ok,t58893_ok,t58894_ok,t58895_ok]
  decide +kernel
def t30014 : CertTree := (.branch false t58886 [(2,t58887),(5,t58888),(7,t58889),(8,t58890)])
theorem t30014_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,5,0,0,4] [] [] t30014 = true := by
  dsimp only [t30014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58886_ok,t58887_ok,t58888_ok,t58889_ok,t58890_ok]
  decide +kernel
def t30013 : CertTree := (.advance 1 3 t58885)
theorem t30013_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,5,0,0,4] [] [] t30013 = true := by
  dsimp only [t30013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58885_ok]
  decide +kernel
def t30012 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30012_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,0,0,4] [7] [] t30012 = true := by
  decide +kernel
def t30011 : CertTree := (.branch false t58880 [(2,t58881),(4,t58882),(5,t58883),(7,t58884)])
theorem t30011_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,0,7,4] [] [] t30011 = true := by
  dsimp only [t30011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58880_ok,t58881_ok,t58882_ok,t58883_ok,t58884_ok]
  decide +kernel
def t30010 : CertTree := (.branch false t58875 [(2,t58876),(4,t58877),(5,t58878),(8,t58879)])
theorem t30010_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,7,0,4] [] [] t30010 = true := by
  dsimp only [t30010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58875_ok,t58876_ok,t58877_ok,t58878_ok,t58879_ok]
  decide +kernel
def t30009 : CertTree := (.branch false t58870 [(2,t58871),(4,t58872),(7,t58873),(8,t58874)])
theorem t30009_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,5,0,0,4] [] [] t30009 = true := by
  dsimp only [t30009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58870_ok,t58871_ok,t58872_ok,t58873_ok,t58874_ok]
  decide +kernel
def t30008 : CertTree := (.branch false t58865 [(2,t58866),(5,t58867),(7,t58868),(8,t58869)])
theorem t30008_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,5,0,0,4] [] [] t30008 = true := by
  dsimp only [t30008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58865_ok,t58866_ok,t58867_ok,t58868_ok,t58869_ok]
  decide +kernel
def t30007 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t30007_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,5,0,0,4] [] [] t30007 = true := by
  decide +kernel
def t30006 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30006_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,0,0,4] [7] [] t30006 = true := by
  decide +kernel
def t12365 : CertTree := (.branch false t30018 [(2,t30019),(3,t30020),(4,t30021),(7,t30022),(8,t30023)])
theorem t12365_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,5,0,0,4] [] [] t12365 = true := by
  dsimp only [t12365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30018_ok,t30019_ok,t30020_ok,t30021_ok,t30022_ok,t30023_ok]
  decide +kernel
def t12364 : CertTree := (.branch false t30012 [(2,t30013),(3,t30014),(5,t30015),(7,t30016),(8,t30017)])
theorem t12364_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,5,0,0,4] [] [] t12364 = true := by
  dsimp only [t12364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30012_ok,t30013_ok,t30014_ok,t30015_ok,t30016_ok,t30017_ok]
  decide +kernel
def t12363 : CertTree := (.branch false t30006 [(2,t30007),(4,t30008),(5,t30009),(7,t30010),(8,t30011)])
theorem t12363_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,5,0,0,4] [] [] t12363 = true := by
  dsimp only [t12363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30006_ok,t30007_ok,t30008_ok,t30009_ok,t30010_ok,t30011_ok]
  decide +kernel
end Pure11L72
