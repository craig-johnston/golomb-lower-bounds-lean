import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224807 : CertTree := (.conflictDup 3 6 6 9)
theorem t224807_ok : checkTreeNode 11 72 15 [2,0,1,10,7,6,14,4,5,3] [] [] t224807 = true := by
  decide +kernel
def t224806 : CertTree := (.conflictDup 0 3 3 5)
theorem t224806_ok : checkTreeNode 11 72 15 [2,14,1,10,7,6,0,4,5,3] [] [] t224806 = true := by
  decide +kernel
def t224805 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t224805_ok : checkTreeNode 11 72 15 [2,0,1,10,7,6,0,4,5,3] [14] [] t224805 = true := by
  decide +kernel
def t224804 : CertTree := (.conflictDup 3 6 6 9)
theorem t224804_ok : checkTreeNode 11 72 15 [2,0,1,10,6,7,14,4,5,3] [] [] t224804 = true := by
  decide +kernel
def t224803 : CertTree := (.conflictDup 0 2 3 5)
theorem t224803_ok : checkTreeNode 11 72 15 [2,14,1,10,6,7,0,4,5,3] [] [] t224803 = true := by
  decide +kernel
def t224802 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t224802_ok : checkTreeNode 11 72 15 [2,0,1,10,6,7,0,4,5,3] [14] [] t224802 = true := by
  decide +kernel
def t224801 : CertTree := (.conflictDup 2 4 8 10)
theorem t224801_ok : checkTreeNode 11 72 15 [2,7,1,14,6,5,13,4,12,3] [] [] t224801 = true := by
  decide +kernel
def t224800 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224800_ok : checkTreeNode 11 72 15 [2,7,1,0,6,5,13,4,12,3] [14] [] t224800 = true := by
  decide +kernel
def t217752 : CertTree := (.branch false t224805 [(1,t224806),(6,t224807)])
theorem t217752_ok : checkTreeNode 11 72 14 [2,0,1,10,7,6,0,4,5,3] [] [] t217752 = true := by
  dsimp only [t217752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224805_ok,t224806_ok,t224807_ok]
  decide +kernel
def t217751 : CertTree := (.branch false t224802 [(1,t224803),(6,t224804)])
theorem t217751_ok : checkTreeNode 11 72 14 [2,0,1,10,6,7,0,4,5,3] [] [] t217751 = true := by
  dsimp only [t217751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224802_ok,t224803_ok,t224804_ok]
  decide +kernel
def t217750 : CertTree := (.branch false t224800 [(3,t224801)])
theorem t217750_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,13,4,12,3] [] [] t217750 = true := by
  dsimp only [t217750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224800_ok,t224801_ok]
  decide +kernel
def t217749 : CertTree := (.conflictDup 3 5 7 10)
theorem t217749_ok : checkTreeNode 11 72 14 [2,7,1,13,6,5,0,4,12,3] [] [] t217749 = true := by
  decide +kernel
def t217748 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t217748_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,0,4,12,3] [13] [] t217748 = true := by
  decide +kernel
def t217747 : CertTree := (.conflictDup 6 8 8 10)
theorem t217747_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,12,4,13,3] [] [] t217747 = true := by
  decide +kernel
def t217746 : CertTree := (.conflictDup 1 4 5 8)
theorem t217746_ok : checkTreeNode 11 72 14 [2,7,1,13,6,5,12,4,0,3] [] [] t217746 = true := by
  decide +kernel
def t217745 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217745_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,12,4,0,3] [13] [] t217745 = true := by
  decide +kernel
def t217744 : CertTree := (.conflictDup 5 7 7 10)
theorem t217744_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,13,4,12,3] [] [] t217744 = true := by
  decide +kernel
def t217743 : CertTree := (.conflictDup 2 5 7 10)
theorem t217743_ok : checkTreeNode 11 72 14 [2,7,1,13,5,6,0,4,12,3] [] [] t217743 = true := by
  decide +kernel
def t217742 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t217742_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,0,4,12,3] [13] [] t217742 = true := by
  decide +kernel
def t217741 : CertTree := (.conflictDup 6 8 8 10)
theorem t217741_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,12,4,13,3] [] [] t217741 = true := by
  decide +kernel
def t217740 : CertTree := (.conflictDup 3 5 5 7)
theorem t217740_ok : checkTreeNode 11 72 14 [2,7,1,13,5,6,12,4,0,3] [] [] t217740 = true := by
  decide +kernel
def t217739 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217739_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,12,4,0,3] [13] [] t217739 = true := by
  decide +kernel
def t203338 : CertTree := (.advance 4 6 t217752)
theorem t203338_ok : checkTreeNode 11 72 13 [2,0,1,10,7,6,0,4,5,3] [] [] t203338 = true := by
  dsimp only [t203338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217752_ok]
  decide +kernel
def t203337 : CertTree := (.advance 4 6 t217751)
theorem t203337_ok : checkTreeNode 11 72 13 [2,0,1,10,6,7,0,4,5,3] [] [] t203337 = true := by
  dsimp only [t203337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217751_ok]
  decide +kernel
def t203336 : CertTree := (.conflictDup 4 6 6 8)
theorem t203336_ok : checkTreeNode 11 72 13 [2,0,1,7,11,5,12,4,6,3] [] [] t203336 = true := by
  decide +kernel
def t203335 : CertTree := (.conflictDup 1 3 7 10)
theorem t203335_ok : checkTreeNode 11 72 13 [2,12,1,7,11,5,0,4,6,3] [] [] t203335 = true := by
  decide +kernel
def t203334 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203334_ok : checkTreeNode 11 72 13 [2,0,1,7,11,5,0,4,6,3] [12] [] t203334 = true := by
  decide +kernel
def t203333 : CertTree := (.branch false t217748 [(3,t217749),(6,t217750)])
theorem t203333_ok : checkTreeNode 11 72 13 [2,7,1,0,6,5,0,4,12,3] [] [] t203333 = true := by
  dsimp only [t203333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217748_ok,t217749_ok,t217750_ok]
  decide +kernel
def t203332 : CertTree := (.branch false t217745 [(3,t217746),(8,t217747)])
theorem t203332_ok : checkTreeNode 11 72 13 [2,7,1,0,6,5,12,4,0,3] [] [] t203332 = true := by
  dsimp only [t203332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217745_ok,t217746_ok,t217747_ok]
  decide +kernel
def t203331 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(1666,p 0xa4a439ce)] [])
theorem t203331_ok : checkTreeNode 11 72 13 [2,7,1,12,6,5,0,4,0,3] [] [] t203331 = true := by
  decide +kernel
def t203330 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t203330_ok : checkTreeNode 11 72 13 [2,7,1,0,6,5,0,4,0,3] [12] [] t203330 = true := by
  decide +kernel
def t203329 : CertTree := (.conflictDup 5 7 8 10)
theorem t203329_ok : checkTreeNode 11 72 13 [2,6,1,0,11,5,10,4,12,3] [] [] t203329 = true := by
  decide +kernel
def t203328 : CertTree := (.conflictDup 1 4 5 8)
theorem t203328_ok : checkTreeNode 11 72 13 [2,6,1,12,11,5,10,4,0,3] [] [] t203328 = true := by
  decide +kernel
def t203327 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203327_ok : checkTreeNode 11 72 13 [2,6,1,0,11,5,10,4,0,3] [12] [] t203327 = true := by
  decide +kernel
def t203326 : CertTree := (.branch false t217742 [(3,t217743),(6,t217744)])
theorem t203326_ok : checkTreeNode 11 72 13 [2,7,1,0,5,6,0,4,12,3] [] [] t203326 = true := by
  dsimp only [t203326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217742_ok,t217743_ok,t217744_ok]
  decide +kernel
def t203325 : CertTree := (.branch false t217739 [(3,t217740),(8,t217741)])
theorem t203325_ok : checkTreeNode 11 72 13 [2,7,1,0,5,6,12,4,0,3] [] [] t203325 = true := by
  dsimp only [t203325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217739_ok,t217740_ok,t217741_ok]
  decide +kernel
def t203324 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203324_ok : checkTreeNode 11 72 13 [2,7,1,12,5,6,0,4,0,3] [] [] t203324 = true := by
  decide +kernel
def t203323 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t203323_ok : checkTreeNode 11 72 13 [2,7,1,0,5,6,0,4,0,3] [12] [] t203323 = true := by
  decide +kernel
def t203322 : CertTree := (.conflictDup 4 6 7 9)
theorem t203322_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,10,4,12,3] [] [] t203322 = true := by
  decide +kernel
def t203321 : CertTree := (.conflictDup 0 4 5 7)
theorem t203321_ok : checkTreeNode 11 72 13 [2,6,1,12,5,11,10,4,0,3] [] [] t203321 = true := by
  decide +kernel
def t203320 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203320_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,10,4,0,3] [12] [] t203320 = true := by
  decide +kernel
def t203319 : CertTree := (.conflictDup 6 8 8 10)
theorem t203319_ok : checkTreeNode 11 72 13 [2,5,1,0,10,9,11,4,12,3] [] [] t203319 = true := by
  decide +kernel
def t203318 : CertTree := (.conflictDup 0 4 5 7)
theorem t203318_ok : checkTreeNode 11 72 13 [2,5,1,12,10,9,11,4,0,3] [] [] t203318 = true := by
  decide +kernel
def t203317 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203317_ok : checkTreeNode 11 72 13 [2,5,1,0,10,9,11,4,0,3] [12] [] t203317 = true := by
  decide +kernel
def t203316 : CertTree := (.conflictDup 6 8 8 10)
theorem t203316_ok : checkTreeNode 11 72 13 [2,5,1,0,9,10,11,4,12,3] [] [] t203316 = true := by
  decide +kernel
def t203315 : CertTree := (.conflictDup 3 5 5 7)
theorem t203315_ok : checkTreeNode 11 72 13 [2,5,1,12,9,10,11,4,0,3] [] [] t203315 = true := by
  decide +kernel
def t203314 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203314_ok : checkTreeNode 11 72 13 [2,5,1,0,9,10,11,4,0,3] [12] [] t203314 = true := by
  decide +kernel
def t177262 : CertTree := (.advance 7 10 t203338)
theorem t177262_ok : checkTreeNode 11 72 12 [2,0,1,10,7,6,0,4,5,3] [] [] t177262 = true := by
  dsimp only [t177262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203338_ok]
  decide +kernel
def t177261 : CertTree := (.advance 7 10 t203337)
theorem t177261_ok : checkTreeNode 11 72 12 [2,0,1,10,6,7,0,4,5,3] [] [] t177261 = true := by
  dsimp only [t177261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203337_ok]
  decide +kernel
def t177260 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t177260_ok : checkTreeNode 11 72 12 [2,0,1,7,0,5,11,4,6,3] [] [] t177260 = true := by
  decide +kernel
def t177259 : CertTree := (.branch false t203334 [(1,t203335),(6,t203336)])
theorem t177259_ok : checkTreeNode 11 72 12 [2,0,1,7,11,5,0,4,6,3] [] [] t177259 = true := by
  dsimp only [t177259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203334_ok,t203335_ok,t203336_ok]
  decide +kernel
def t177258 : CertTree := (.conflictDup 0 2 7 10)
theorem t177258_ok : checkTreeNode 11 72 12 [2,11,1,7,0,5,0,4,6,3] [] [] t177258 = true := by
  decide +kernel
def t177257 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t177257_ok : checkTreeNode 11 72 12 [2,0,1,7,0,5,0,4,6,3] [11] [] t177257 = true := by
  decide +kernel
def t177256 : CertTree := (.branch false t203330 [(3,t203331),(6,t203332),(8,t203333)])
theorem t177256_ok : checkTreeNode 11 72 12 [2,7,1,0,6,5,0,4,0,3] [] [] t177256 = true := by
  dsimp only [t177256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203330_ok,t203331_ok,t203332_ok,t203333_ok]
  decide +kernel
def t177255 : CertTree := (.conflictDup 6 8 8 10)
theorem t177255_ok : checkTreeNode 11 72 12 [2,6,1,0,0,5,10,4,11,3] [] [] t177255 = true := by
  decide +kernel
def t177254 : CertTree := (.branch false t203327 [(3,t203328),(8,t203329)])
theorem t177254_ok : checkTreeNode 11 72 12 [2,6,1,0,11,5,10,4,0,3] [] [] t177254 = true := by
  dsimp only [t177254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203327_ok,t203328_ok,t203329_ok]
  decide +kernel
def t177253 : CertTree := (.dual 10000 [(3333,p 0x5494a0314a),(3334,p 0x294a)] [])
theorem t177253_ok : checkTreeNode 11 72 12 [2,6,1,11,0,5,10,4,0,3] [] [] t177253 = true := by
  decide +kernel
def t177252 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t177252_ok : checkTreeNode 11 72 12 [2,6,1,0,0,5,10,4,0,3] [11] [] t177252 = true := by
  decide +kernel
def t177251 : CertTree := (.conflictDup 4 6 7 9)
theorem t177251_ok : checkTreeNode 11 72 12 [2,6,1,0,10,5,0,4,11,3] [] [] t177251 = true := by
  decide +kernel
def t177250 : CertTree := (.conflictDup 4 6 6 8)
theorem t177250_ok : checkTreeNode 11 72 12 [2,6,1,0,10,5,11,4,0,3] [] [] t177250 = true := by
  decide +kernel
def t177249 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t177249_ok : checkTreeNode 11 72 12 [2,6,1,11,10,5,0,4,0,3] [] [] t177249 = true := by
  decide +kernel
def t177248 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177248_ok : checkTreeNode 11 72 12 [2,6,1,0,10,5,0,4,0,3] [11] [] t177248 = true := by
  decide +kernel
def t177247 : CertTree := (.branch false t203323 [(3,t203324),(6,t203325),(8,t203326)])
theorem t177247_ok : checkTreeNode 11 72 12 [2,7,1,0,5,6,0,4,0,3] [] [] t177247 = true := by
  dsimp only [t177247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203323_ok,t203324_ok,t203325_ok,t203326_ok]
  decide +kernel
def t177246 : CertTree := (.conflictDup 6 8 8 10)
theorem t177246_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,10,4,11,3] [] [] t177246 = true := by
  decide +kernel
def t177245 : CertTree := (.branch false t203320 [(3,t203321),(8,t203322)])
theorem t177245_ok : checkTreeNode 11 72 12 [2,6,1,0,5,11,10,4,0,3] [] [] t177245 = true := by
  dsimp only [t177245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203320_ok,t203321_ok,t203322_ok]
  decide +kernel
def t177244 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177244_ok : checkTreeNode 11 72 12 [2,6,1,11,5,0,10,4,0,3] [] [] t177244 = true := by
  decide +kernel
def t177243 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177243_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,10,4,0,3] [11] [] t177243 = true := by
  decide +kernel
def t177242 : CertTree := (.conflictDup 4 6 7 9)
theorem t177242_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,0,4,11,3] [] [] t177242 = true := by
  decide +kernel
def t177241 : CertTree := (.conflictDup 4 6 6 8)
theorem t177241_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,11,4,0,3] [] [] t177241 = true := by
  decide +kernel
def t177240 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177240_ok : checkTreeNode 11 72 12 [2,6,1,11,5,10,0,4,0,3] [] [] t177240 = true := by
  decide +kernel
def t177239 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177239_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,0,4,0,3] [11] [] t177239 = true := by
  decide +kernel
def t177238 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t177238_ok : checkTreeNode 11 72 12 [2,5,1,0,10,9,0,4,11,3] [] [] t177238 = true := by
  decide +kernel
def t177237 : CertTree := (.branch false t203317 [(3,t203318),(8,t203319)])
theorem t177237_ok : checkTreeNode 11 72 12 [2,5,1,0,10,9,11,4,0,3] [] [] t177237 = true := by
  dsimp only [t177237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203317_ok,t203318_ok,t203319_ok]
  decide +kernel
def t177236 : CertTree := (.conflictDup 0 4 4 6)
theorem t177236_ok : checkTreeNode 11 72 12 [2,5,1,11,10,9,0,4,0,3] [] [] t177236 = true := by
  decide +kernel
def t177235 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177235_ok : checkTreeNode 11 72 12 [2,5,1,0,10,9,0,4,0,3] [11] [] t177235 = true := by
  decide +kernel
def t177234 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t177234_ok : checkTreeNode 11 72 12 [2,5,1,0,9,10,0,4,11,3] [] [] t177234 = true := by
  decide +kernel
def t177233 : CertTree := (.branch false t203314 [(3,t203315),(8,t203316)])
theorem t177233_ok : checkTreeNode 11 72 12 [2,5,1,0,9,10,11,4,0,3] [] [] t177233 = true := by
  dsimp only [t177233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203314_ok,t203315_ok,t203316_ok]
  decide +kernel
def t177232 : CertTree := (.conflictDup 0 4 4 6)
theorem t177232_ok : checkTreeNode 11 72 12 [2,5,1,11,9,10,0,4,0,3] [] [] t177232 = true := by
  decide +kernel
def t177231 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177231_ok : checkTreeNode 11 72 12 [2,5,1,0,9,10,0,4,0,3] [11] [] t177231 = true := by
  decide +kernel
def t142861 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142861_ok : checkTreeNode 11 72 11 [2,0,1,0,7,6,10,4,5,3] [] [] t142861 = true := by
  decide +kernel
def t142860 : CertTree := (.advance 2 4 t177262)
theorem t142860_ok : checkTreeNode 11 72 11 [2,0,1,10,7,6,0,4,5,3] [] [] t142860 = true := by
  dsimp only [t142860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177262_ok]
  decide +kernel
def t142859 : CertTree := (.conflictDup 0 2 7 10)
theorem t142859_ok : checkTreeNode 11 72 11 [2,10,1,0,7,6,0,4,5,3] [] [] t142859 = true := by
  decide +kernel
def t142858 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142858_ok : checkTreeNode 11 72 11 [2,0,1,0,7,6,0,4,5,3] [10] [] t142858 = true := by
  decide +kernel
def t142857 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142857_ok : checkTreeNode 11 72 11 [2,0,1,0,6,7,10,4,5,3] [] [] t142857 = true := by
  decide +kernel
def t142856 : CertTree := (.advance 2 4 t177261)
theorem t142856_ok : checkTreeNode 11 72 11 [2,0,1,10,6,7,0,4,5,3] [] [] t142856 = true := by
  dsimp only [t142856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177261_ok]
  decide +kernel
def t142855 : CertTree := (.conflictDup 0 2 7 10)
theorem t142855_ok : checkTreeNode 11 72 11 [2,10,1,0,6,7,0,4,5,3] [] [] t142855 = true := by
  decide +kernel
def t142854 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142854_ok : checkTreeNode 11 72 11 [2,0,1,0,6,7,0,4,5,3] [10] [] t142854 = true := by
  decide +kernel
def t142853 : CertTree := (.branch false t177257 [(1,t177258),(4,t177259),(6,t177260)])
theorem t142853_ok : checkTreeNode 11 72 11 [2,0,1,7,0,5,0,4,6,3] [] [] t142853 = true := by
  dsimp only [t142853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177257_ok,t177258_ok,t177259_ok,t177260_ok]
  decide +kernel
def t142852 : CertTree := (.advance 4 6 t177256)
theorem t142852_ok : checkTreeNode 11 72 11 [2,7,1,0,6,5,0,4,0,3] [] [] t142852 = true := by
  dsimp only [t142852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177256_ok]
  decide +kernel
def t142851 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t142851_ok : checkTreeNode 11 72 11 [2,6,1,0,0,5,0,4,10,3] [] [] t142851 = true := by
  decide +kernel
def t142850 : CertTree := (.branch false t177252 [(3,t177253),(4,t177254),(8,t177255)])
theorem t142850_ok : checkTreeNode 11 72 11 [2,6,1,0,0,5,10,4,0,3] [] [] t142850 = true := by
  dsimp only [t142850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177252_ok,t177253_ok,t177254_ok,t177255_ok]
  decide +kernel
def t142849 : CertTree := (.branch false t177248 [(3,t177249),(6,t177250),(8,t177251)])
theorem t142849_ok : checkTreeNode 11 72 11 [2,6,1,0,10,5,0,4,0,3] [] [] t142849 = true := by
  dsimp only [t142849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177248_ok,t177249_ok,t177250_ok,t177251_ok]
  decide +kernel
def t142848 : CertTree := (.dual 10000 [(769,p 0x2a525044839878c520628c2944),(385,p 0xa94941120e61a2948),(961,p 0x2a5250448398314a),(385,p 0x2a52503c7398314a)] [])
theorem t142848_ok : checkTreeNode 11 72 11 [2,6,1,10,0,5,0,4,0,3] [] [] t142848 = true := by
  decide +kernel
def t142847 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t142847_ok : checkTreeNode 11 72 11 [2,6,1,0,0,5,0,4,0,3] [10] [] t142847 = true := by
  decide +kernel
def t142846 : CertTree := (.advance 4 6 t177247)
theorem t142846_ok : checkTreeNode 11 72 11 [2,7,1,0,5,6,0,4,0,3] [] [] t142846 = true := by
  dsimp only [t142846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177247_ok]
  decide +kernel
def t142845 : CertTree := (.dual 2 [(1,p 0x44d18c5122106)] [])
theorem t142845_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,0,4,10,3] [] [] t142845 = true := by
  decide +kernel
def t142844 : CertTree := (.branch false t177243 [(3,t177244),(5,t177245),(8,t177246)])
theorem t142844_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,10,4,0,3] [] [] t142844 = true := by
  dsimp only [t142844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177243_ok,t177244_ok,t177245_ok,t177246_ok]
  decide +kernel
def t142843 : CertTree := (.branch false t177239 [(3,t177240),(6,t177241),(8,t177242)])
theorem t142843_ok : checkTreeNode 11 72 11 [2,6,1,0,5,10,0,4,0,3] [] [] t142843 = true := by
  dsimp only [t142843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177239_ok,t177240_ok,t177241_ok,t177242_ok]
  decide +kernel
def t142842 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t142842_ok : checkTreeNode 11 72 11 [2,6,1,10,5,0,0,4,0,3] [] [] t142842 = true := by
  decide +kernel
def t142841 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142841_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,0,4,0,3] [10] [] t142841 = true := by
  decide +kernel
def t142840 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t142840_ok : checkTreeNode 11 72 11 [2,5,1,0,0,9,0,4,10,3] [] [] t142840 = true := by
  decide +kernel
def t142839 : CertTree := (.dual 10 [(1,p 0x1529281a58a41842082102),(2,p 0x5494a05922106)] [])
theorem t142839_ok : checkTreeNode 11 72 11 [2,5,1,0,0,9,10,4,0,3] [] [] t142839 = true := by
  decide +kernel
def t142838 : CertTree := (.branch false t177235 [(3,t177236),(6,t177237),(8,t177238)])
theorem t142838_ok : checkTreeNode 11 72 11 [2,5,1,0,10,9,0,4,0,3] [] [] t142838 = true := by
  dsimp only [t142838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177235_ok,t177236_ok,t177237_ok,t177238_ok]
  decide +kernel
def t142837 : CertTree := (.dual 8 [(1,p 0x1529282239cc3452902946),(1,p 0x5252447398314a),(2,p 0x12948739c294a)] [])
theorem t142837_ok : checkTreeNode 11 72 11 [2,5,1,10,0,9,0,4,0,3] [] [] t142837 = true := by
  decide +kernel
def t142836 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t142836_ok : checkTreeNode 11 72 11 [2,5,1,0,0,9,0,4,0,3] [10] [] t142836 = true := by
  decide +kernel
def t142835 : CertTree := (.dual 8 [(1,p 0x113c631458a41842082102),(1,p 0x44f18c5122106),(2,p 0x1e318c)] [])
theorem t142835_ok : checkTreeNode 11 72 11 [2,5,1,0,9,0,0,4,10,3] [] [] t142835 = true := by
  decide +kernel
def t142834 : CertTree := (.dual 10 [(1,p 0x2a525044631458a41842082102),(2,p 0x2a4a5018c6122106)] [])
theorem t142834_ok : checkTreeNode 11 72 11 [2,5,1,0,9,0,10,4,0,3] [] [] t142834 = true := by
  decide +kernel
def t142833 : CertTree := (.branch false t177231 [(3,t177232),(6,t177233),(8,t177234)])
theorem t142833_ok : checkTreeNode 11 72 11 [2,5,1,0,9,10,0,4,0,3] [] [] t142833 = true := by
  dsimp only [t142833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177231_ok,t177232_ok,t177233_ok,t177234_ok]
  decide +kernel
def t142832 : CertTree := (.dual 8 [(1,p 0x54a4a089e318a),(1,p 0xa4a489e318a),(2,p 0x25291e318c)] [])
theorem t142832_ok : checkTreeNode 11 72 11 [2,5,1,10,9,0,0,4,0,3] [] [] t142832 = true := by
  decide +kernel
def t142831 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142831_ok : checkTreeNode 11 72 11 [2,5,1,0,9,0,0,4,0,3] [10] [] t142831 = true := by
  decide +kernel
def t103413 : CertTree := (.branch false t142858 [(1,t142859),(3,t142860),(6,t142861)])
theorem t103413_ok : checkTreeNode 11 72 10 [2,0,1,0,7,6,0,4,5,3] [] [] t103413 = true := by
  dsimp only [t103413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142858_ok,t142859_ok,t142860_ok,t142861_ok]
  decide +kernel
def t103412 : CertTree := (.branch false t142854 [(1,t142855),(3,t142856),(6,t142857)])
theorem t103412_ok : checkTreeNode 11 72 10 [2,0,1,0,6,7,0,4,5,3] [] [] t103412 = true := by
  dsimp only [t103412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142854_ok,t142855_ok,t142856_ok,t142857_ok]
  decide +kernel
def t103411 : CertTree := (.advance 7 9 t142853)
theorem t103411_ok : checkTreeNode 11 72 10 [2,0,1,7,0,5,0,4,6,3] [] [] t103411 = true := by
  dsimp only [t103411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142853_ok]
  decide +kernel
def t103410 : CertTree := (.advance 0 3 t142852)
theorem t103410_ok : checkTreeNode 11 72 10 [2,7,1,0,6,5,0,4,0,3] [] [] t103410 = true := by
  dsimp only [t103410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142852_ok]
  decide +kernel
def t103409 : CertTree := (.branch false t142847 [(3,t142848),(4,t142849),(6,t142850),(8,t142851)])
theorem t103409_ok : checkTreeNode 11 72 10 [2,6,1,0,0,5,0,4,0,3] [] [] t103409 = true := by
  dsimp only [t103409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142847_ok,t142848_ok,t142849_ok,t142850_ok,t142851_ok]
  decide +kernel
def t103408 : CertTree := (.advance 0 3 t142846)
theorem t103408_ok : checkTreeNode 11 72 10 [2,7,1,0,5,6,0,4,0,3] [] [] t103408 = true := by
  dsimp only [t103408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142846_ok]
  decide +kernel
def t103407 : CertTree := (.branch false t142841 [(3,t142842),(5,t142843),(6,t142844),(8,t142845)])
theorem t103407_ok : checkTreeNode 11 72 10 [2,6,1,0,5,0,0,4,0,3] [] [] t103407 = true := by
  dsimp only [t103407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142841_ok,t142842_ok,t142843_ok,t142844_ok,t142845_ok]
  decide +kernel
def t103406 : CertTree := (.dual 8 [(1,p 0x2279a58a41842082102),(1,p 0x89e6922106),(2,p 0x79a294a)] [])
theorem t103406_ok : checkTreeNode 11 72 10 [2,5,1,0,0,0,0,4,9,3] [] [] t103406 = true := by
  decide +kernel
def t103405 : CertTree := (.dual 4 [(1,p 0x1525281a5922106),(1,p 0x25291a5922106),(2,p 0x1a294a)] [])
theorem t103405_ok : checkTreeNode 11 72 10 [2,5,1,0,0,0,9,4,0,3] [] [] t103405 = true := by
  decide +kernel
def t103404 : CertTree := (.branch false t142836 [(3,t142837),(4,t142838),(6,t142839),(8,t142840)])
theorem t103404_ok : checkTreeNode 11 72 10 [2,5,1,0,0,9,0,4,0,3] [] [] t103404 = true := by
  dsimp only [t103404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142836_ok,t142837_ok,t142838_ok,t142839_ok,t142840_ok]
  decide +kernel
def t103403 : CertTree := (.branch false t142831 [(3,t142832),(5,t142833),(6,t142834),(8,t142835)])
theorem t103403_ok : checkTreeNode 11 72 10 [2,5,1,0,9,0,0,4,0,3] [] [] t103403 = true := by
  dsimp only [t103403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142831_ok,t142832_ok,t142833_ok,t142834_ok,t142835_ok]
  decide +kernel
def t103402 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t103402_ok : checkTreeNode 11 72 10 [2,5,1,9,0,0,0,4,0,3] [] [] t103402 = true := by
  decide +kernel
def t103401 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t103401_ok : checkTreeNode 11 72 10 [2,5,1,0,0,0,0,4,0,3] [9] [] t103401 = true := by
  decide +kernel
def t64233 : CertTree := (.advance 7 9 t103413)
theorem t64233_ok : checkTreeNode 11 72 9 [2,0,1,0,7,6,0,4,5,3] [] [] t64233 = true := by
  dsimp only [t64233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103413_ok]
  decide +kernel
def t64232 : CertTree := (.advance 7 9 t103412)
theorem t64232_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,0,4,5,3] [] [] t64232 = true := by
  dsimp only [t64232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103412_ok]
  decide +kernel
def t64231 : CertTree := (.conflictDup 5 7 7 10)
theorem t64231_ok : checkTreeNode 11 72 9 [2,0,1,0,7,5,8,4,6,3] [] [] t64231 = true := by
  decide +kernel
def t64230 : CertTree := (.conflictDup 2 4 8 10)
theorem t64230_ok : checkTreeNode 11 72 9 [2,0,1,8,7,5,0,4,6,3] [] [] t64230 = true := by
  decide +kernel
def t64229 : CertTree := (.conflictDup 1 3 8 10)
theorem t64229_ok : checkTreeNode 11 72 9 [2,8,1,0,7,5,0,4,6,3] [] [] t64229 = true := by
  decide +kernel
def t64228 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64228_ok : checkTreeNode 11 72 9 [2,0,1,0,7,5,0,4,6,3] [8] [] t64228 = true := by
  decide +kernel
def t64227 : CertTree := (.advance 8 10 t103411)
theorem t64227_ok : checkTreeNode 11 72 9 [2,0,1,7,0,5,0,4,6,3] [] [] t64227 = true := by
  dsimp only [t64227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103411_ok]
  decide +kernel
def t64226 : CertTree := (.advance 0 2 t103410)
theorem t64226_ok : checkTreeNode 11 72 9 [2,7,1,0,6,5,0,4,0,3] [] [] t64226 = true := by
  dsimp only [t64226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103410_ok]
  decide +kernel
def t64225 : CertTree := (.advance 0 3 t103409)
theorem t64225_ok : checkTreeNode 11 72 9 [2,6,1,0,0,5,0,4,0,3] [] [] t64225 = true := by
  dsimp only [t64225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103409_ok]
  decide +kernel
def t64224 : CertTree := (.conflictDup 4 6 6 8)
theorem t64224_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,8,4,6,3] [] [] t64224 = true := by
  decide +kernel
def t64223 : CertTree := (.conflictDup 2 4 8 10)
theorem t64223_ok : checkTreeNode 11 72 9 [2,0,1,8,5,7,0,4,6,3] [] [] t64223 = true := by
  decide +kernel
def t64222 : CertTree := (.conflictDup 1 3 8 10)
theorem t64222_ok : checkTreeNode 11 72 9 [2,8,1,0,5,7,0,4,6,3] [] [] t64222 = true := by
  decide +kernel
def t64221 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64221_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,0,4,6,3] [8] [] t64221 = true := by
  decide +kernel
def t64220 : CertTree := (.advance 0 2 t103408)
theorem t64220_ok : checkTreeNode 11 72 9 [2,7,1,0,5,6,0,4,0,3] [] [] t64220 = true := by
  dsimp only [t64220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103408_ok]
  decide +kernel
def t64219 : CertTree := (.advance 0 3 t103407)
theorem t64219_ok : checkTreeNode 11 72 9 [2,6,1,0,5,0,0,4,0,3] [] [] t64219 = true := by
  dsimp only [t64219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103407_ok]
  decide +kernel
def t64218 : CertTree := (.branch false t103401 [(3,t103402),(4,t103403),(5,t103404),(6,t103405),(8,t103406)])
theorem t64218_ok : checkTreeNode 11 72 9 [2,5,1,0,0,0,0,4,0,3] [] [] t64218 = true := by
  dsimp only [t64218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103401_ok,t103402_ok,t103403_ok,t103404_ok,t103405_ok,t103406_ok]
  decide +kernel
def t33244 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t33244_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,7,4,5,3] [] [] t33244 = true := by
  decide +kernel
def t33243 : CertTree := (.advance 8 10 t64233)
theorem t33243_ok : checkTreeNode 11 72 8 [2,0,1,0,7,6,0,4,5,3] [] [] t33243 = true := by
  dsimp only [t33243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64233_ok]
  decide +kernel
def t33242 : CertTree := (.conflictDup 2 4 8 10)
theorem t33242_ok : checkTreeNode 11 72 8 [2,0,1,7,0,6,0,4,5,3] [] [] t33242 = true := by
  decide +kernel
def t33241 : CertTree := (.conflictDup 1 3 8 10)
theorem t33241_ok : checkTreeNode 11 72 8 [2,7,1,0,0,6,0,4,5,3] [] [] t33241 = true := by
  decide +kernel
def t33240 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33240_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,0,4,5,3] [7] [] t33240 = true := by
  decide +kernel
def t33239 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33239_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,7,4,5,3] [] [] t33239 = true := by
  decide +kernel
def t33238 : CertTree := (.advance 8 10 t64232)
theorem t33238_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,0,4,5,3] [] [] t33238 = true := by
  dsimp only [t33238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64232_ok]
  decide +kernel
def t33237 : CertTree := (.conflictDup 2 4 8 10)
theorem t33237_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,0,4,5,3] [] [] t33237 = true := by
  decide +kernel
def t33236 : CertTree := (.conflictDup 1 3 8 10)
theorem t33236_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,0,4,5,3] [] [] t33236 = true := by
  decide +kernel
def t33235 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33235_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,0,4,5,3] [7] [] t33235 = true := by
  decide +kernel
def t33234 : CertTree := (.conflictDup 5 7 7 9)
theorem t33234_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,5,4,7,3] [] [] t33234 = true := by
  decide +kernel
def t33233 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t33233_ok : checkTreeNode 11 72 8 [2,0,1,0,7,6,5,4,0,3] [] [] t33233 = true := by
  decide +kernel
def t33232 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t33232_ok : checkTreeNode 11 72 8 [2,0,1,7,0,6,5,4,0,3] [] [] t33232 = true := by
  decide +kernel
def t33231 : CertTree := (.conflictDup 0 2 6 8)
theorem t33231_ok : checkTreeNode 11 72 8 [2,7,1,0,0,6,5,4,0,3] [] [] t33231 = true := by
  decide +kernel
def t33230 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33230_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,5,4,0,3] [7] [] t33230 = true := by
  decide +kernel
def t33229 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33229_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,5,4,7,3] [] [] t33229 = true := by
  decide +kernel
def t33228 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t33228_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,5,4,0,3] [] [] t33228 = true := by
  decide +kernel
def t33227 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t33227_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,5,4,0,3] [] [] t33227 = true := by
  decide +kernel
def t33226 : CertTree := (.conflictDup 0 2 6 8)
theorem t33226_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,5,4,0,3] [] [] t33226 = true := by
  decide +kernel
def t33225 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t33225_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,5,4,0,3] [7] [] t33225 = true := by
  decide +kernel
def t33224 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t33224_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,7,4,6,3] [] [] t33224 = true := by
  decide +kernel
def t33223 : CertTree := (.branch false t64228 [(1,t64229),(3,t64230),(6,t64231)])
theorem t33223_ok : checkTreeNode 11 72 8 [2,0,1,0,7,5,0,4,6,3] [] [] t33223 = true := by
  dsimp only [t33223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64228_ok,t64229_ok,t64230_ok,t64231_ok]
  decide +kernel
def t33222 : CertTree := (.advance 2 4 t64227)
theorem t33222_ok : checkTreeNode 11 72 8 [2,0,1,7,0,5,0,4,6,3] [] [] t33222 = true := by
  dsimp only [t33222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64227_ok]
  decide +kernel
def t33221 : CertTree := (.conflictDup 0 2 8 10)
theorem t33221_ok : checkTreeNode 11 72 8 [2,7,1,0,0,5,0,4,6,3] [] [] t33221 = true := by
  decide +kernel
def t33220 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33220_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,0,4,6,3] [7] [] t33220 = true := by
  decide +kernel
def t33219 : CertTree := (.conflictDup 6 8 8 10)
theorem t33219_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,6,4,7,3] [] [] t33219 = true := by
  decide +kernel
def t33218 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t33218_ok : checkTreeNode 11 72 8 [2,0,1,0,7,5,6,4,0,3] [] [] t33218 = true := by
  decide +kernel
def t33217 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t33217_ok : checkTreeNode 11 72 8 [2,0,1,7,0,5,6,4,0,3] [] [] t33217 = true := by
  decide +kernel
def t33216 : CertTree := (.conflictDup 0 3 6 8)
theorem t33216_ok : checkTreeNode 11 72 8 [2,7,1,0,0,5,6,4,0,3] [] [] t33216 = true := by
  decide +kernel
def t33215 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33215_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,6,4,0,3] [7] [] t33215 = true := by
  decide +kernel
def t33214 : CertTree := (.conflictDup 4 6 7 9)
theorem t33214_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,0,4,7,3] [] [] t33214 = true := by
  decide +kernel
def t33213 : CertTree := (.conflictDup 4 6 6 8)
theorem t33213_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,7,4,0,3] [] [] t33213 = true := by
  decide +kernel
def t33212 : CertTree := (.dual 16 [(2,p 0x1529282a41cc1ce5122082),(1,p 0xa94940f1ce60e1882)] [])
theorem t33212_ok : checkTreeNode 11 72 8 [2,0,1,7,6,5,0,4,0,3] [] [] t33212 = true := by
  decide +kernel
def t33211 : CertTree := (.advance 1 3 t64226)
theorem t33211_ok : checkTreeNode 11 72 8 [2,7,1,0,6,5,0,4,0,3] [] [] t33211 = true := by
  dsimp only [t33211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64226_ok]
  decide +kernel
def t33210 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33210_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,0,4,0,3] [7] [] t33210 = true := by
  decide +kernel
def t33209 : CertTree := (.advance 0 2 t64225)
theorem t33209_ok : checkTreeNode 11 72 8 [2,6,1,0,0,5,0,4,0,3] [] [] t33209 = true := by
  dsimp only [t33209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64225_ok]
  decide +kernel
def t33208 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33208_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,7,4,6,3] [] [] t33208 = true := by
  decide +kernel
def t33207 : CertTree := (.branch false t64221 [(1,t64222),(3,t64223),(6,t64224)])
theorem t33207_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,0,4,6,3] [] [] t33207 = true := by
  dsimp only [t33207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64221_ok,t64222_ok,t64223_ok,t64224_ok]
  decide +kernel
def t33206 : CertTree := (.conflictDup 2 5 7 10)
theorem t33206_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,0,4,6,3] [] [] t33206 = true := by
  decide +kernel
def t33205 : CertTree := (.conflictDup 0 2 8 10)
theorem t33205_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,0,4,6,3] [] [] t33205 = true := by
  decide +kernel
def t33204 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33204_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,0,4,6,3] [7] [] t33204 = true := by
  decide +kernel
def t33203 : CertTree := (.conflictDup 6 8 8 10)
theorem t33203_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,6,4,7,3] [] [] t33203 = true := by
  decide +kernel
def t33202 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t33202_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,6,4,0,3] [] [] t33202 = true := by
  decide +kernel
def t33201 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t33201_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,6,4,0,3] [] [] t33201 = true := by
  decide +kernel
def t33200 : CertTree := (.conflictDup 0 3 6 8)
theorem t33200_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,6,4,0,3] [] [] t33200 = true := by
  decide +kernel
def t33199 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t33199_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,6,4,0,3] [7] [] t33199 = true := by
  decide +kernel
def t33198 : CertTree := (.conflictDup 4 6 7 9)
theorem t33198_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,0,4,7,3] [] [] t33198 = true := by
  decide +kernel
def t33197 : CertTree := (.conflictDup 4 6 6 8)
theorem t33197_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,7,4,0,3] [] [] t33197 = true := by
  decide +kernel
def t33196 : CertTree := (.dual 16 [(2,p 0x1529282a41cc1ce5122082),(1,p 0xa94940f1ce60e1882)] [])
theorem t33196_ok : checkTreeNode 11 72 8 [2,0,1,7,5,6,0,4,0,3] [] [] t33196 = true := by
  decide +kernel
def t33195 : CertTree := (.advance 1 3 t64220)
theorem t33195_ok : checkTreeNode 11 72 8 [2,7,1,0,5,6,0,4,0,3] [] [] t33195 = true := by
  dsimp only [t33195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64220_ok]
  decide +kernel
def t33194 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33194_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,0,4,0,3] [7] [] t33194 = true := by
  decide +kernel
def t33193 : CertTree := (.advance 0 2 t64219)
theorem t33193_ok : checkTreeNode 11 72 8 [2,6,1,0,5,0,0,4,0,3] [] [] t33193 = true := by
  dsimp only [t33193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64219_ok]
  decide +kernel
def t33192 : CertTree := (.advance 0 3 t64218)
theorem t33192_ok : checkTreeNode 11 72 8 [2,5,1,0,0,0,0,4,0,3] [] [] t33192 = true := by
  dsimp only [t33192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64218_ok]
  decide +kernel
def t14340 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14340_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,6,4,5,3] [] [] t14340 = true := by
  decide +kernel
def t14339 : CertTree := (.branch false t33240 [(1,t33241),(3,t33242),(4,t33243),(6,t33244)])
theorem t14339_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,0,4,5,3] [] [] t14339 = true := by
  dsimp only [t14339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33240_ok,t33241_ok,t33242_ok,t33243_ok,t33244_ok]
  decide +kernel
def t14338 : CertTree := (.branch false t33235 [(1,t33236),(3,t33237),(5,t33238),(6,t33239)])
theorem t14338_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,0,4,5,3] [] [] t14338 = true := by
  dsimp only [t14338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33235_ok,t33236_ok,t33237_ok,t33238_ok,t33239_ok]
  decide +kernel
def t14337 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t14337_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,0,4,5,3] [] [] t14337 = true := by
  decide +kernel
def t14336 : CertTree := (.conflictDup 0 2 8 10)
theorem t14336_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,0,4,5,3] [] [] t14336 = true := by
  decide +kernel
def t14335 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14335_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,0,4,5,3] [6] [] t14335 = true := by
  decide +kernel
def t14334 : CertTree := (.conflictDup 6 8 8 10)
theorem t14334_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,5,4,6,3] [] [] t14334 = true := by
  decide +kernel
def t14333 : CertTree := (.branch false t33230 [(1,t33231),(3,t33232),(4,t33233),(8,t33234)])
theorem t14333_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,5,4,0,3] [] [] t14333 = true := by
  dsimp only [t14333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33230_ok,t33231_ok,t33232_ok,t33233_ok,t33234_ok]
  decide +kernel
def t14332 : CertTree := (.branch false t33225 [(1,t33226),(3,t33227),(5,t33228),(8,t33229)])
theorem t14332_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,5,4,0,3] [] [] t14332 = true := by
  dsimp only [t14332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33225_ok,t33226_ok,t33227_ok,t33228_ok,t33229_ok]
  decide +kernel
def t14331 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t14331_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,5,4,0,3] [] [] t14331 = true := by
  decide +kernel
def t14330 : CertTree := (.conflictDup 0 3 6 8)
theorem t14330_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,5,4,0,3] [] [] t14330 = true := by
  decide +kernel
def t14329 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t14329_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,5,4,0,3] [6] [] t14329 = true := by
  decide +kernel
def t14328 : CertTree := (.branch false t33220 [(1,t33221),(3,t33222),(4,t33223),(6,t33224)])
theorem t14328_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,4,6,3] [] [] t14328 = true := by
  dsimp only [t14328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33220_ok,t33221_ok,t33222_ok,t33223_ok,t33224_ok]
  decide +kernel
def t14327 : CertTree := (.branch false t33215 [(1,t33216),(3,t33217),(4,t33218),(8,t33219)])
theorem t14327_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,6,4,0,3] [] [] t14327 = true := by
  dsimp only [t14327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33215_ok,t33216_ok,t33217_ok,t33218_ok,t33219_ok]
  decide +kernel
def t14326 : CertTree := (.branch false t33210 [(1,t33211),(3,t33212),(6,t33213),(8,t33214)])
theorem t14326_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,0,4,0,3] [] [] t14326 = true := by
  dsimp only [t14326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33210_ok,t33211_ok,t33212_ok,t33213_ok,t33214_ok]
  decide +kernel
def t14325 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14325_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,0,4,0,3] [] [] t14325 = true := by
  decide +kernel
def t14324 : CertTree := (.advance 1 3 t33209)
theorem t14324_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,0,4,0,3] [] [] t14324 = true := by
  dsimp only [t14324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33209_ok]
  decide +kernel
def t14323 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14323_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,4,0,3] [6] [] t14323 = true := by
  decide +kernel
def t14322 : CertTree := (.branch false t33204 [(1,t33205),(3,t33206),(5,t33207),(6,t33208)])
theorem t14322_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,4,6,3] [] [] t14322 = true := by
  dsimp only [t14322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33204_ok,t33205_ok,t33206_ok,t33207_ok,t33208_ok]
  decide +kernel
def t14321 : CertTree := (.branch false t33199 [(1,t33200),(3,t33201),(5,t33202),(8,t33203)])
theorem t14321_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,6,4,0,3] [] [] t14321 = true := by
  dsimp only [t14321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33199_ok,t33200_ok,t33201_ok,t33202_ok,t33203_ok]
  decide +kernel
def t14320 : CertTree := (.branch false t33194 [(1,t33195),(3,t33196),(6,t33197),(8,t33198)])
theorem t14320_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,0,4,0,3] [] [] t14320 = true := by
  dsimp only [t14320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33194_ok,t33195_ok,t33196_ok,t33197_ok,t33198_ok]
  decide +kernel
def t14319 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14319_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,0,4,0,3] [] [] t14319 = true := by
  decide +kernel
def t14318 : CertTree := (.advance 1 3 t33193)
theorem t14318_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,0,4,0,3] [] [] t14318 = true := by
  dsimp only [t14318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33193_ok]
  decide +kernel
def t14317 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14317_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,4,0,3] [6] [] t14317 = true := by
  decide +kernel
def t14316 : CertTree := (.advance 0 2 t33192)
theorem t14316_ok : checkTreeNode 11 72 7 [2,5,1,0,0,0,0,4,0,3] [] [] t14316 = true := by
  dsimp only [t14316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33192_ok]
  decide +kernel
def t4702 : CertTree := (.branch false t14335 [(1,t14336),(3,t14337),(4,t14338),(5,t14339),(6,t14340)])
theorem t4702_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,4,5,3] [] [] t4702 = true := by
  dsimp only [t4702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14335_ok,t14336_ok,t14337_ok,t14338_ok,t14339_ok,t14340_ok]
  decide +kernel
def t4701 : CertTree := (.branch false t14329 [(1,t14330),(3,t14331),(4,t14332),(5,t14333),(8,t14334)])
theorem t4701_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,5,4,0,3] [] [] t4701 = true := by
  dsimp only [t4701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14329_ok,t14330_ok,t14331_ok,t14332_ok,t14333_ok,t14334_ok]
  decide +kernel
def t4700 : CertTree := (.branch false t14323 [(1,t14324),(3,t14325),(4,t14326),(6,t14327),(8,t14328)])
theorem t4700_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,0,4,0,3] [] [] t4700 = true := by
  dsimp only [t4700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14323_ok,t14324_ok,t14325_ok,t14326_ok,t14327_ok,t14328_ok]
  decide +kernel
def t4699 : CertTree := (.branch false t14317 [(1,t14318),(3,t14319),(5,t14320),(6,t14321),(8,t14322)])
theorem t4699_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,0,4,0,3] [] [] t4699 = true := by
  dsimp only [t4699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14317_ok,t14318_ok,t14319_ok,t14320_ok,t14321_ok,t14322_ok]
  decide +kernel
def t4698 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t4698_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,0,4,0,3] [] [] t4698 = true := by
  decide +kernel
def t4697 : CertTree := (.advance 1 3 t14316)
theorem t4697_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,0,4,0,3] [] [] t4697 = true := by
  dsimp only [t4697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14316_ok]
  decide +kernel
def t4696 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t4696_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,4,0,3] [5] [] t4696 = true := by
  decide +kernel
def t1186 : CertTree := (.dual 30 [(1,p 0x555555548314398818c3162882),(2,p 0x2aaaaaa2398a18c4122082),(2,p 0x155553cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t1186_ok : checkTreeNode 11 72 5 [3,0,1,4,2,0,0,0,0,0] [] [] t1186 = true := by
  decide +kernel
def t1185 : CertTree := (.dual 10 [(1,p 0x5555533c731468c41852082902),(4,p 0xaa689e318c),(1,p 0x5494a439ce),(2,p 0x5294)] [])
theorem t1185_ok : checkTreeNode 11 72 5 [3,4,1,0,2,0,0,0,0,0] [] [] t1185 = true := by
  decide +kernel
def t1184 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f1883162882),(2,p 0xaaaaaa88e628d1483122082),(2,p 0x2aaaa79e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t1184_ok : checkTreeNode 11 72 5 [3,0,1,0,2,0,0,0,0,0] [4] [] t1184 = true := by
  decide +kernel
def t1182 : CertTree := (.branch false t4696 [(1,t4697),(3,t4698),(4,t4699),(5,t4700),(6,t4701),(8,t4702)])
theorem t1182_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,4,0,3] [] [] t1182 = true := by
  dsimp only [t1182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4696_ok,t4697_ok,t4698_ok,t4699_ok,t4700_ok,t4701_ok,t4702_ok]
  decide +kernel
end Pure11L72
