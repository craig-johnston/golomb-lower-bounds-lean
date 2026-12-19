import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225835 : CertTree := (.conflictDup 1 5 6 10)
theorem t225835_ok : checkTreeNode 11 72 16 [1,2,9,7,14,6,4,15,8,5] [] [] t225835 = true := by
  decide +kernel
def t225834 : CertTree := (.dual 1 [] [])
theorem t225834_ok : checkTreeNode 11 72 16 [1,2,9,7,14,6,4,0,8,5] [15] [] t225834 = true := by
  decide +kernel
def t220361 : CertTree := (.conflictDup 1 4 5 9)
theorem t220361_ok : checkTreeNode 11 72 15 [1,2,14,9,12,6,4,7,8,5] [] [] t220361 = true := by
  decide +kernel
def t220360 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220360_ok : checkTreeNode 11 72 15 [1,2,0,9,12,6,4,7,8,5] [14] [] t220360 = true := by
  decide +kernel
def t220359 : CertTree := (.conflictDup 1 4 6 8)
theorem t220359_ok : checkTreeNode 11 72 15 [1,2,9,7,0,6,4,14,8,5] [] [] t220359 = true := by
  decide +kernel
def t220358 : CertTree := (.branch false t225834 [(7,t225835)])
theorem t220358_ok : checkTreeNode 11 72 15 [1,2,9,7,14,6,4,0,8,5] [] [] t220358 = true := by
  dsimp only [t220358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225834_ok,t225835_ok]
  decide +kernel
def t220357 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t220357_ok : checkTreeNode 11 72 15 [1,2,9,7,0,6,4,0,8,5] [14] [] t220357 = true := by
  decide +kernel
def t220356 : CertTree := (.conflictDup 4 6 6 9)
theorem t220356_ok : checkTreeNode 11 72 15 [1,2,8,0,6,14,4,9,7,5] [] [] t220356 = true := by
  decide +kernel
def t220355 : CertTree := (.conflictDup 0 4 6 10)
theorem t220355_ok : checkTreeNode 11 72 15 [1,2,8,14,6,0,4,9,7,5] [] [] t220355 = true := by
  decide +kernel
def t220354 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t220354_ok : checkTreeNode 11 72 15 [1,2,8,0,6,0,4,9,7,5] [14] [] t220354 = true := by
  decide +kernel
def t220353 : CertTree := (.conflictDup 0 4 7 10)
theorem t220353_ok : checkTreeNode 11 72 15 [1,2,7,14,6,12,4,11,8,5] [] [] t220353 = true := by
  decide +kernel
def t220352 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220352_ok : checkTreeNode 11 72 15 [1,2,7,0,6,12,4,11,8,5] [14] [] t220352 = true := by
  decide +kernel
def t220351 : CertTree := (.conflictDup 3 5 7 9)
theorem t220351_ok : checkTreeNode 11 72 15 [1,2,7,14,6,11,4,12,8,5] [] [] t220351 = true := by
  decide +kernel
def t220350 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220350_ok : checkTreeNode 11 72 15 [1,2,7,0,6,11,4,12,8,5] [14] [] t220350 = true := by
  decide +kernel
def t207754 : CertTree := (.branch false t220360 [(2,t220361)])
theorem t207754_ok : checkTreeNode 11 72 14 [1,2,0,9,12,6,4,7,8,5] [] [] t207754 = true := by
  dsimp only [t207754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220360_ok,t220361_ok]
  decide +kernel
def t207753 : CertTree := (.branch false t220357 [(4,t220358),(7,t220359)])
theorem t207753_ok : checkTreeNode 11 72 14 [1,2,9,7,0,6,4,0,8,5] [] [] t207753 = true := by
  dsimp only [t207753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220357_ok,t220358_ok,t220359_ok]
  decide +kernel
def t207752 : CertTree := (.branch false t220354 [(3,t220355),(5,t220356)])
theorem t207752_ok : checkTreeNode 11 72 14 [1,2,8,0,6,0,4,9,7,5] [] [] t207752 = true := by
  dsimp only [t207752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220354_ok,t220355_ok,t220356_ok]
  decide +kernel
def t207751 : CertTree := (.conflictDup 1 5 7 10)
theorem t207751_ok : checkTreeNode 11 72 14 [1,2,8,9,6,0,4,13,7,5] [] [] t207751 = true := by
  decide +kernel
def t207750 : CertTree := (.conflictDup 2 4 5 7)
theorem t207750_ok : checkTreeNode 11 72 14 [1,2,8,9,6,13,4,0,7,5] [] [] t207750 = true := by
  decide +kernel
def t207749 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207749_ok : checkTreeNode 11 72 14 [1,2,8,9,6,0,4,0,7,5] [13] [] t207749 = true := by
  decide +kernel
def t207748 : CertTree := (.branch false t220352 [(3,t220353)])
theorem t207748_ok : checkTreeNode 11 72 14 [1,2,7,0,6,12,4,11,8,5] [] [] t207748 = true := by
  dsimp only [t207748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220352_ok,t220353_ok]
  decide +kernel
def t207747 : CertTree := (.branch false t220350 [(3,t220351)])
theorem t207747_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,4,12,8,5] [] [] t207747 = true := by
  dsimp only [t207747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220350_ok,t220351_ok]
  decide +kernel
def t207746 : CertTree := (.conflictDup 4 6 7 9)
theorem t207746_ok : checkTreeNode 11 72 14 [1,2,7,0,6,13,4,8,11,5] [] [] t207746 = true := by
  decide +kernel
def t207745 : CertTree := (.conflictDup 3 5 7 9)
theorem t207745_ok : checkTreeNode 11 72 14 [1,2,7,13,6,0,4,8,11,5] [] [] t207745 = true := by
  decide +kernel
def t207744 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207744_ok : checkTreeNode 11 72 14 [1,2,7,0,6,0,4,8,11,5] [13] [] t207744 = true := by
  decide +kernel
def t207743 : CertTree := (.conflictDup 4 7 7 9)
theorem t207743_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,4,8,13,5] [] [] t207743 = true := by
  decide +kernel
def t207742 : CertTree := (.conflictDup 0 4 5 8)
theorem t207742_ok : checkTreeNode 11 72 14 [1,2,7,13,6,11,4,8,0,5] [] [] t207742 = true := by
  decide +kernel
def t207741 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207741_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,4,8,0,5] [13] [] t207741 = true := by
  decide +kernel
def t207740 : CertTree := (.conflictDup 2 4 8 10)
theorem t207740_ok : checkTreeNode 11 72 14 [1,2,7,11,6,0,4,8,13,5] [] [] t207740 = true := by
  decide +kernel
def t207739 : CertTree := (.conflictDup 3 5 5 7)
theorem t207739_ok : checkTreeNode 11 72 14 [1,2,7,11,6,13,4,8,0,5] [] [] t207739 = true := by
  decide +kernel
def t207738 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t207738_ok : checkTreeNode 11 72 14 [1,2,7,11,6,0,4,8,0,5] [13] [] t207738 = true := by
  decide +kernel
def t183605 : CertTree := (.conflictDup 4 6 7 10)
theorem t183605_ok : checkTreeNode 11 72 13 [1,2,0,9,12,7,4,6,8,5] [] [] t183605 = true := by
  decide +kernel
def t183604 : CertTree := (.conflictDup 1 3 7 9)
theorem t183604_ok : checkTreeNode 11 72 13 [1,2,12,9,0,7,4,6,8,5] [] [] t183604 = true := by
  decide +kernel
def t183603 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183603_ok : checkTreeNode 11 72 13 [1,2,0,9,0,7,4,6,8,5] [12] [] t183603 = true := by
  decide +kernel
def t183602 : CertTree := (.conflictDup 3 5 7 10)
theorem t183602_ok : checkTreeNode 11 72 13 [1,2,0,8,12,7,4,6,9,5] [] [] t183602 = true := by
  decide +kernel
def t183601 : CertTree := (.conflictDup 1 3 8 10)
theorem t183601_ok : checkTreeNode 11 72 13 [1,2,12,8,0,7,4,6,9,5] [] [] t183601 = true := by
  decide +kernel
def t183600 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183600_ok : checkTreeNode 11 72 13 [1,2,0,8,0,7,4,6,9,5] [12] [] t183600 = true := by
  decide +kernel
def t183599 : CertTree := (.conflictDup 2 4 7 10)
theorem t183599_ok : checkTreeNode 11 72 13 [1,2,12,7,9,11,4,6,8,5] [] [] t183599 = true := by
  decide +kernel
def t183598 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183598_ok : checkTreeNode 11 72 13 [1,2,0,7,9,11,4,6,8,5] [12] [] t183598 = true := by
  decide +kernel
def t183597 : CertTree := (.advance 8 10 t207754)
theorem t183597_ok : checkTreeNode 11 72 13 [1,2,0,9,12,6,4,7,8,5] [] [] t183597 = true := by
  dsimp only [t183597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207754_ok]
  decide +kernel
def t183596 : CertTree := (.conflictDup 0 3 7 9)
theorem t183596_ok : checkTreeNode 11 72 13 [1,2,12,9,0,6,4,7,8,5] [] [] t183596 = true := by
  decide +kernel
def t183595 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183595_ok : checkTreeNode 11 72 13 [1,2,0,9,0,6,4,7,8,5] [12] [] t183595 = true := by
  decide +kernel
def t183594 : CertTree := (.conflictDup 3 5 6 9)
theorem t183594_ok : checkTreeNode 11 72 13 [1,2,0,8,12,6,4,7,9,5] [] [] t183594 = true := by
  decide +kernel
def t183593 : CertTree := (.conflictDup 1 3 8 10)
theorem t183593_ok : checkTreeNode 11 72 13 [1,2,12,8,0,6,4,7,9,5] [] [] t183593 = true := by
  decide +kernel
def t183592 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183592_ok : checkTreeNode 11 72 13 [1,2,0,8,0,6,4,7,9,5] [12] [] t183592 = true := by
  decide +kernel
def t183591 : CertTree := (.advance 8 10 t207753)
theorem t183591_ok : checkTreeNode 11 72 13 [1,2,9,7,0,6,4,0,8,5] [] [] t183591 = true := by
  dsimp only [t183591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207753_ok]
  decide +kernel
def t183590 : CertTree := (.advance 6 8 t207752)
theorem t183590_ok : checkTreeNode 11 72 13 [1,2,8,0,6,0,4,9,7,5] [] [] t183590 = true := by
  dsimp only [t183590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207752_ok]
  decide +kernel
def t183589 : CertTree := (.branch false t207749 [(5,t207750),(7,t207751)])
theorem t183589_ok : checkTreeNode 11 72 13 [1,2,8,9,6,0,4,0,7,5] [] [] t183589 = true := by
  dsimp only [t183589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207749_ok,t207750_ok,t207751_ok]
  decide +kernel
def t183588 : CertTree := (.advance 8 10 t207748)
theorem t183588_ok : checkTreeNode 11 72 13 [1,2,7,0,6,12,4,11,8,5] [] [] t183588 = true := by
  dsimp only [t183588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207748_ok]
  decide +kernel
def t183587 : CertTree := (.conflictDup 2 4 7 9)
theorem t183587_ok : checkTreeNode 11 72 13 [1,2,7,12,6,0,4,11,8,5] [] [] t183587 = true := by
  decide +kernel
def t183586 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183586_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,4,11,8,5] [12] [] t183586 = true := by
  decide +kernel
def t183585 : CertTree := (.advance 8 10 t207747)
theorem t183585_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,4,12,8,5] [] [] t183585 = true := by
  dsimp only [t183585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207747_ok]
  decide +kernel
def t183584 : CertTree := (.conflictDup 1 4 4 7)
theorem t183584_ok : checkTreeNode 11 72 13 [1,2,7,12,6,11,4,0,8,5] [] [] t183584 = true := by
  decide +kernel
def t183583 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t183583_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,4,0,8,5] [12] [] t183583 = true := by
  decide +kernel
def t183582 : CertTree := (.conflictDup 1 4 7 9)
theorem t183582_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,4,12,8,5] [] [] t183582 = true := by
  decide +kernel
def t183581 : CertTree := (.conflictDup 2 4 4 6)
theorem t183581_ok : checkTreeNode 11 72 13 [1,2,7,11,6,12,4,0,8,5] [] [] t183581 = true := by
  decide +kernel
def t183580 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183580_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,4,0,8,5] [12] [] t183580 = true := by
  decide +kernel
def t183579 : CertTree := (.branch false t207744 [(3,t207745),(5,t207746)])
theorem t183579_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,4,8,11,5] [] [] t183579 = true := by
  dsimp only [t183579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207744_ok,t207745_ok,t207746_ok]
  decide +kernel
def t183578 : CertTree := (.branch false t207741 [(3,t207742),(8,t207743)])
theorem t183578_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,4,8,0,5] [] [] t183578 = true := by
  dsimp only [t183578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207741_ok,t207742_ok,t207743_ok]
  decide +kernel
def t183577 : CertTree := (.branch false t207738 [(5,t207739),(8,t207740)])
theorem t183577_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,4,8,0,5] [] [] t183577 = true := by
  dsimp only [t183577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207738_ok,t207739_ok,t207740_ok]
  decide +kernel
def t151247 : CertTree := (.branch false t183603 [(2,t183604),(4,t183605)])
theorem t151247_ok : checkTreeNode 11 72 12 [1,2,0,9,0,7,4,6,8,5] [] [] t151247 = true := by
  dsimp only [t151247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183603_ok,t183604_ok,t183605_ok]
  decide +kernel
def t151246 : CertTree := (.branch false t183600 [(2,t183601),(4,t183602)])
theorem t151246_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,4,6,9,5] [] [] t151246 = true := by
  dsimp only [t151246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183600_ok,t183601_ok,t183602_ok]
  decide +kernel
def t151245 : CertTree := (.conflictDup 4 6 6 9)
theorem t151245_ok : checkTreeNode 11 72 12 [1,2,0,9,7,11,4,6,8,5] [] [] t151245 = true := by
  decide +kernel
def t151244 : CertTree := (.conflictDup 1 3 8 10)
theorem t151244_ok : checkTreeNode 11 72 12 [1,2,11,9,7,0,4,6,8,5] [] [] t151244 = true := by
  decide +kernel
def t151243 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151243_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,4,6,8,5] [11] [] t151243 = true := by
  decide +kernel
def t151242 : CertTree := (.conflictDup 3 5 8 10)
theorem t151242_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,4,6,11,5] [] [] t151242 = true := by
  decide +kernel
def t151241 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t151241_ok : checkTreeNode 11 72 12 [1,2,11,9,7,8,4,6,0,5] [] [] t151241 = true := by
  decide +kernel
def t151240 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151240_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,4,6,0,5] [11] [] t151240 = true := by
  decide +kernel
def t151239 : CertTree := (.conflictDup 4 6 8 10)
theorem t151239_ok : checkTreeNode 11 72 12 [1,2,0,8,7,9,4,6,11,5] [] [] t151239 = true := by
  decide +kernel
def t151238 : CertTree := (.conflictDup 2 4 5 8)
theorem t151238_ok : checkTreeNode 11 72 12 [1,2,11,8,7,9,4,6,0,5] [] [] t151238 = true := by
  decide +kernel
def t151237 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151237_ok : checkTreeNode 11 72 12 [1,2,0,8,7,9,4,6,0,5] [11] [] t151237 = true := by
  decide +kernel
def t151236 : CertTree := (.branch false t183598 [(2,t183599)])
theorem t151236_ok : checkTreeNode 11 72 12 [1,2,0,7,9,11,4,6,8,5] [] [] t151236 = true := by
  dsimp only [t151236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183598_ok,t183599_ok]
  decide +kernel
def t151235 : CertTree := (.conflictDup 1 3 8 10)
theorem t151235_ok : checkTreeNode 11 72 12 [1,2,11,7,9,0,4,6,8,5] [] [] t151235 = true := by
  decide +kernel
def t151234 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151234_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,4,6,8,5] [11] [] t151234 = true := by
  decide +kernel
def t151233 : CertTree := (.conflictDup 4 6 6 9)
theorem t151233_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,4,6,9,5] [] [] t151233 = true := by
  decide +kernel
def t151232 : CertTree := (.conflictDup 0 3 8 10)
theorem t151232_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,4,6,9,5] [] [] t151232 = true := by
  decide +kernel
def t151231 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151231_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,4,6,9,5] [11] [] t151231 = true := by
  decide +kernel
def t151230 : CertTree := (.conflictDup 3 5 8 10)
theorem t151230_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,4,6,11,5] [] [] t151230 = true := by
  decide +kernel
def t151229 : CertTree := (.conflictDup 2 4 5 8)
theorem t151229_ok : checkTreeNode 11 72 12 [1,2,11,7,9,8,4,6,0,5] [] [] t151229 = true := by
  decide +kernel
def t151228 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151228_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,4,6,0,5] [11] [] t151228 = true := by
  decide +kernel
def t151227 : CertTree := (.conflictDup 4 6 7 9)
theorem t151227_ok : checkTreeNode 11 72 12 [1,2,0,7,8,9,4,6,11,5] [] [] t151227 = true := by
  decide +kernel
def t151226 : CertTree := (.conflictDup 1 3 5 7)
theorem t151226_ok : checkTreeNode 11 72 12 [1,2,11,7,8,9,4,6,0,5] [] [] t151226 = true := by
  decide +kernel
def t151225 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151225_ok : checkTreeNode 11 72 12 [1,2,0,7,8,9,4,6,0,5] [11] [] t151225 = true := by
  decide +kernel
def t151224 : CertTree := (.conflictDup 3 6 6 10)
theorem t151224_ok : checkTreeNode 11 72 12 [1,2,0,11,8,6,4,9,7,5] [] [] t151224 = true := by
  decide +kernel
def t151223 : CertTree := (.conflictDup 1 3 6 8)
theorem t151223_ok : checkTreeNode 11 72 12 [1,2,11,0,8,6,4,9,7,5] [] [] t151223 = true := by
  decide +kernel
def t151222 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151222_ok : checkTreeNode 11 72 12 [1,2,0,0,8,6,4,9,7,5] [11] [] t151222 = true := by
  decide +kernel
def t151221 : CertTree := (.conflictDup 3 6 7 10)
theorem t151221_ok : checkTreeNode 11 72 12 [1,2,0,9,8,6,4,11,7,5] [] [] t151221 = true := by
  decide +kernel
def t151220 : CertTree := (.conflictDup 0 3 4 6)
theorem t151220_ok : checkTreeNode 11 72 12 [1,2,11,9,8,6,4,0,7,5] [] [] t151220 = true := by
  decide +kernel
def t151219 : CertTree := (.dual 11 [(1,p 0x54a41c420c24418818c2),(2,p 0x22420e1c318818c2)] [])
theorem t151219_ok : checkTreeNode 11 72 12 [1,2,0,9,8,6,4,0,7,5] [11] [] t151219 = true := by
  decide +kernel
def t151218 : CertTree := (.conflictDup 4 7 7 10)
theorem t151218_ok : checkTreeNode 11 72 12 [1,2,0,8,11,6,4,9,7,5] [] [] t151218 = true := by
  decide +kernel
def t151217 : CertTree := (.conflictDup 1 4 7 10)
theorem t151217_ok : checkTreeNode 11 72 12 [1,2,11,8,0,6,4,9,7,5] [] [] t151217 = true := by
  decide +kernel
def t151216 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151216_ok : checkTreeNode 11 72 12 [1,2,0,8,0,6,4,9,7,5] [11] [] t151216 = true := by
  decide +kernel
def t151215 : CertTree := (.conflictDup 3 6 7 10)
theorem t151215_ok : checkTreeNode 11 72 12 [1,2,0,8,9,6,4,11,7,5] [] [] t151215 = true := by
  decide +kernel
def t151214 : CertTree := (.conflictDup 2 4 4 7)
theorem t151214_ok : checkTreeNode 11 72 12 [1,2,11,8,9,6,4,0,7,5] [] [] t151214 = true := by
  decide +kernel
def t151213 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(714,p 0xe18c4)] [])
theorem t151213_ok : checkTreeNode 11 72 12 [1,2,0,8,9,6,4,0,7,5] [11] [] t151213 = true := by
  decide +kernel
def t151212 : CertTree := (.branch false t183595 [(2,t183596),(4,t183597)])
theorem t151212_ok : checkTreeNode 11 72 12 [1,2,0,9,0,6,4,7,8,5] [] [] t151212 = true := by
  dsimp only [t151212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183595_ok,t183596_ok,t183597_ok]
  decide +kernel
def t151211 : CertTree := (.branch false t183592 [(2,t183593),(4,t183594)])
theorem t151211_ok : checkTreeNode 11 72 12 [1,2,0,8,0,6,4,7,9,5] [] [] t151211 = true := by
  dsimp only [t151211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183592_ok,t183593_ok,t183594_ok]
  decide +kernel
def t151210 : CertTree := (.conflictDup 3 5 8 10)
theorem t151210_ok : checkTreeNode 11 72 12 [1,2,0,9,7,6,4,8,11,5] [] [] t151210 = true := by
  decide +kernel
def t151209 : CertTree := (.conflictDup 1 3 4 6)
theorem t151209_ok : checkTreeNode 11 72 12 [1,2,11,9,7,6,4,8,0,5] [] [] t151209 = true := by
  decide +kernel
def t151208 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151208_ok : checkTreeNode 11 72 12 [1,2,0,9,7,6,4,8,0,5] [11] [] t151208 = true := by
  decide +kernel
def t151207 : CertTree := (.conflictDup 3 7 7 10)
theorem t151207_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,4,11,9,5] [] [] t151207 = true := by
  decide +kernel
def t151206 : CertTree := (.conflictDup 0 3 8 10)
theorem t151206_ok : checkTreeNode 11 72 12 [1,2,11,8,7,6,4,0,9,5] [] [] t151206 = true := by
  decide +kernel
def t151205 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151205_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,4,0,9,5] [11] [] t151205 = true := by
  decide +kernel
def t151204 : CertTree := (.conflictDup 4 7 7 9)
theorem t151204_ok : checkTreeNode 11 72 12 [1,2,0,7,9,6,4,11,8,5] [] [] t151204 = true := by
  decide +kernel
def t151203 : CertTree := (.conflictDup 1 3 8 10)
theorem t151203_ok : checkTreeNode 11 72 12 [1,2,11,7,9,6,4,0,8,5] [] [] t151203 = true := by
  decide +kernel
def t151202 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(714,p 0xe18c4)] [])
theorem t151202_ok : checkTreeNode 11 72 12 [1,2,0,7,9,6,4,0,8,5] [11] [] t151202 = true := by
  decide +kernel
def t151201 : CertTree := (.advance 0 3 t183591)
theorem t151201_ok : checkTreeNode 11 72 12 [1,2,9,7,0,6,4,0,8,5] [] [] t151201 = true := by
  dsimp only [t151201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183591_ok]
  decide +kernel
def t151200 : CertTree := (.conflictDup 4 6 7 9)
theorem t151200_ok : checkTreeNode 11 72 12 [1,2,0,7,11,6,4,8,9,5] [] [] t151200 = true := by
  decide +kernel
def t151199 : CertTree := (.conflictDup 0 3 8 10)
theorem t151199_ok : checkTreeNode 11 72 12 [1,2,11,7,0,6,4,8,9,5] [] [] t151199 = true := by
  decide +kernel
def t151198 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151198_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,4,8,9,5] [11] [] t151198 = true := by
  decide +kernel
def t151197 : CertTree := (.conflictDup 3 5 8 10)
theorem t151197_ok : checkTreeNode 11 72 12 [1,2,0,7,9,6,4,8,11,5] [] [] t151197 = true := by
  decide +kernel
def t151196 : CertTree := (.conflictDup 2 4 5 8)
theorem t151196_ok : checkTreeNode 11 72 12 [1,2,11,7,9,6,4,8,0,5] [] [] t151196 = true := by
  decide +kernel
def t151195 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151195_ok : checkTreeNode 11 72 12 [1,2,0,7,9,6,4,8,0,5] [11] [] t151195 = true := by
  decide +kernel
def t151194 : CertTree := (.conflictDup 3 7 7 10)
theorem t151194_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,4,9,11,5] [] [] t151194 = true := by
  decide +kernel
def t151193 : CertTree := (.conflictDup 1 3 6 8)
theorem t151193_ok : checkTreeNode 11 72 12 [1,2,11,7,8,6,4,9,0,5] [] [] t151193 = true := by
  decide +kernel
def t151192 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151192_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,4,9,0,5] [11] [] t151192 = true := by
  decide +kernel
def t151191 : CertTree := (.advance 8 10 t183590)
theorem t151191_ok : checkTreeNode 11 72 12 [1,2,8,0,6,0,4,9,7,5] [] [] t151191 = true := by
  dsimp only [t151191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183590_ok]
  decide +kernel
def t151190 : CertTree := (.advance 8 10 t183589)
theorem t151190_ok : checkTreeNode 11 72 12 [1,2,8,9,6,0,4,0,7,5] [] [] t151190 = true := by
  dsimp only [t151190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183589_ok]
  decide +kernel
def t151189 : CertTree := (.branch false t183586 [(3,t183587),(5,t183588)])
theorem t151189_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,4,11,8,5] [] [] t151189 = true := by
  dsimp only [t151189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183586_ok,t183587_ok,t183588_ok]
  decide +kernel
def t151188 : CertTree := (.branch false t183583 [(3,t183584),(7,t183585)])
theorem t151188_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,4,0,8,5] [] [] t151188 = true := by
  dsimp only [t151188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183583_ok,t183584_ok,t183585_ok]
  decide +kernel
def t151187 : CertTree := (.branch false t183580 [(5,t183581),(7,t183582)])
theorem t151187_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,4,0,8,5] [] [] t151187 = true := by
  dsimp only [t151187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183580_ok,t183581_ok,t183582_ok]
  decide +kernel
def t151186 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t151186_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,4,0,8,5] [11] [] t151186 = true := by
  decide +kernel
def t151185 : CertTree := (.advance 6 8 t183579)
theorem t151185_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,4,8,11,5] [] [] t151185 = true := by
  dsimp only [t151185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183579_ok]
  decide +kernel
def t151184 : CertTree := (.advance 6 8 t183578)
theorem t151184_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,4,8,0,5] [] [] t151184 = true := by
  dsimp only [t151184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183578_ok]
  decide +kernel
def t151183 : CertTree := (.advance 6 8 t183577)
theorem t151183_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,4,8,0,5] [] [] t151183 = true := by
  dsimp only [t151183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183577_ok]
  decide +kernel
def t151182 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t151182_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,4,8,0,5] [11] [] t151182 = true := by
  decide +kernel
def t112703 : CertTree := (.advance 5 7 t151247)
theorem t112703_ok : checkTreeNode 11 72 11 [1,2,0,9,0,7,4,6,8,5] [] [] t112703 = true := by
  dsimp only [t112703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151247_ok]
  decide +kernel
def t112702 : CertTree := (.advance 5 7 t151246)
theorem t112702_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,4,6,9,5] [] [] t112702 = true := by
  dsimp only [t112702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151246_ok]
  decide +kernel
def t112701 : CertTree := (.branch false t151243 [(2,t151244),(5,t151245)])
theorem t112701_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,4,6,8,5] [] [] t112701 = true := by
  dsimp only [t112701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151243_ok,t151244_ok,t151245_ok]
  decide +kernel
def t112700 : CertTree := (.branch false t151240 [(2,t151241),(8,t151242)])
theorem t112700_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,4,6,0,5] [] [] t112700 = true := by
  dsimp only [t112700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151240_ok,t151241_ok,t151242_ok]
  decide +kernel
def t112699 : CertTree := (.branch false t151237 [(2,t151238),(8,t151239)])
theorem t112699_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,4,6,0,5] [] [] t112699 = true := by
  dsimp only [t112699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151237_ok,t151238_ok,t151239_ok]
  decide +kernel
def t112698 : CertTree := (.branch false t151234 [(2,t151235),(5,t151236)])
theorem t112698_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,4,6,8,5] [] [] t112698 = true := by
  dsimp only [t112698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151234_ok,t151235_ok,t151236_ok]
  decide +kernel
def t112697 : CertTree := (.branch false t151231 [(2,t151232),(4,t151233)])
theorem t112697_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,4,6,9,5] [] [] t112697 = true := by
  dsimp only [t112697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151231_ok,t151232_ok,t151233_ok]
  decide +kernel
def t112696 : CertTree := (.branch false t151228 [(2,t151229),(8,t151230)])
theorem t112696_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,4,6,0,5] [] [] t112696 = true := by
  dsimp only [t112696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151228_ok,t151229_ok,t151230_ok]
  decide +kernel
def t112695 : CertTree := (.branch false t151225 [(2,t151226),(8,t151227)])
theorem t112695_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,4,6,0,5] [] [] t112695 = true := by
  dsimp only [t112695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151225_ok,t151226_ok,t151227_ok]
  decide +kernel
def t112694 : CertTree := (.branch false t151222 [(2,t151223),(3,t151224)])
theorem t112694_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,4,9,7,5] [] [] t112694 = true := by
  dsimp only [t112694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151222_ok,t151223_ok,t151224_ok]
  decide +kernel
def t112693 : CertTree := (.branch false t151219 [(2,t151220),(7,t151221)])
theorem t112693_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,4,0,7,5] [] [] t112693 = true := by
  dsimp only [t112693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151219_ok,t151220_ok,t151221_ok]
  decide +kernel
def t112692 : CertTree := (.branch false t151216 [(2,t151217),(4,t151218)])
theorem t112692_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,4,9,7,5] [] [] t112692 = true := by
  dsimp only [t112692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151216_ok,t151217_ok,t151218_ok]
  decide +kernel
def t112691 : CertTree := (.branch false t151213 [(2,t151214),(7,t151215)])
theorem t112691_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,4,0,7,5] [] [] t112691 = true := by
  dsimp only [t112691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151213_ok,t151214_ok,t151215_ok]
  decide +kernel
def t112690 : CertTree := (.advance 6 8 t151212)
theorem t112690_ok : checkTreeNode 11 72 11 [1,2,0,9,0,6,4,7,8,5] [] [] t112690 = true := by
  dsimp only [t112690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151212_ok]
  decide +kernel
def t112689 : CertTree := (.advance 6 8 t151211)
theorem t112689_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,4,7,9,5] [] [] t112689 = true := by
  dsimp only [t112689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151211_ok]
  decide +kernel
def t112688 : CertTree := (.branch false t151208 [(2,t151209),(8,t151210)])
theorem t112688_ok : checkTreeNode 11 72 11 [1,2,0,9,7,6,4,8,0,5] [] [] t112688 = true := by
  dsimp only [t112688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151208_ok,t151209_ok,t151210_ok]
  decide +kernel
def t112687 : CertTree := (.branch false t151205 [(2,t151206),(7,t151207)])
theorem t112687_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,4,0,9,5] [] [] t112687 = true := by
  dsimp only [t112687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151205_ok,t151206_ok,t151207_ok]
  decide +kernel
def t112686 : CertTree := (.branch false t151202 [(2,t151203),(7,t151204)])
theorem t112686_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,4,0,8,5] [] [] t112686 = true := by
  dsimp only [t112686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151202_ok,t151203_ok,t151204_ok]
  decide +kernel
def t112685 : CertTree := (.advance 1 3 t151201)
theorem t112685_ok : checkTreeNode 11 72 11 [1,2,9,7,0,6,4,0,8,5] [] [] t112685 = true := by
  dsimp only [t112685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151201_ok]
  decide +kernel
def t112684 : CertTree := (.branch false t151198 [(2,t151199),(4,t151200)])
theorem t112684_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,4,8,9,5] [] [] t112684 = true := by
  dsimp only [t112684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151198_ok,t151199_ok,t151200_ok]
  decide +kernel
def t112683 : CertTree := (.branch false t151195 [(2,t151196),(8,t151197)])
theorem t112683_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,4,8,0,5] [] [] t112683 = true := by
  dsimp only [t112683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151195_ok,t151196_ok,t151197_ok]
  decide +kernel
def t112682 : CertTree := (.branch false t151192 [(2,t151193),(8,t151194)])
theorem t112682_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,4,9,0,5] [] [] t112682 = true := by
  dsimp only [t112682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151192_ok,t151193_ok,t151194_ok]
  decide +kernel
def t112681 : CertTree := (.conflictDup 4 6 7 9)
theorem t112681_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,4,9,7,5] [] [] t112681 = true := by
  decide +kernel
def t112680 : CertTree := (.conflictDup 1 3 8 10)
theorem t112680_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,4,9,7,5] [] [] t112680 = true := by
  decide +kernel
def t112679 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112679_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,4,9,7,5] [10] [] t112679 = true := by
  decide +kernel
def t112678 : CertTree := (.conflictDup 3 5 6 8)
theorem t112678_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,4,10,7,5] [] [] t112678 = true := by
  decide +kernel
def t112677 : CertTree := (.conflictDup 1 3 8 10)
theorem t112677_ok : checkTreeNode 11 72 11 [1,2,10,8,6,9,4,0,7,5] [] [] t112677 = true := by
  decide +kernel
def t112676 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112676_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,4,0,7,5] [10] [] t112676 = true := by
  decide +kernel
def t112675 : CertTree := (.advance 0 3 t151191)
theorem t112675_ok : checkTreeNode 11 72 11 [1,2,8,0,6,0,4,9,7,5] [] [] t112675 = true := by
  dsimp only [t112675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151191_ok]
  decide +kernel
def t112674 : CertTree := (.advance 0 3 t151190)
theorem t112674_ok : checkTreeNode 11 72 11 [1,2,8,9,6,0,4,0,7,5] [] [] t112674 = true := by
  dsimp only [t112674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151190_ok]
  decide +kernel
def t112673 : CertTree := (.conflictDup 3 5 8 10)
theorem t112673_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,4,7,10,5] [] [] t112673 = true := by
  decide +kernel
def t112672 : CertTree := (.conflictDup 2 4 5 8)
theorem t112672_ok : checkTreeNode 11 72 11 [1,2,10,9,6,8,4,7,0,5] [] [] t112672 = true := by
  decide +kernel
def t112671 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112671_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,4,7,0,5] [10] [] t112671 = true := by
  decide +kernel
def t112670 : CertTree := (.conflictDup 4 6 8 10)
theorem t112670_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,4,7,10,5] [] [] t112670 = true := by
  decide +kernel
def t112669 : CertTree := (.conflictDup 1 4 5 8)
theorem t112669_ok : checkTreeNode 11 72 11 [1,2,10,8,6,9,4,7,0,5] [] [] t112669 = true := by
  decide +kernel
def t112668 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112668_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,4,7,0,5] [10] [] t112668 = true := by
  decide +kernel
def t112667 : CertTree := (.conflictDup 3 5 8 10)
theorem t112667_ok : checkTreeNode 11 72 11 [1,2,0,9,6,7,4,8,10,5] [] [] t112667 = true := by
  decide +kernel
def t112666 : CertTree := (.conflictDup 1 3 6 8)
theorem t112666_ok : checkTreeNode 11 72 11 [1,2,10,9,6,7,4,8,0,5] [] [] t112666 = true := by
  decide +kernel
def t112665 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112665_ok : checkTreeNode 11 72 11 [1,2,0,9,6,7,4,8,0,5] [10] [] t112665 = true := by
  decide +kernel
def t112664 : CertTree := (.conflictDup 5 7 8 10)
theorem t112664_ok : checkTreeNode 11 72 11 [1,2,0,7,6,10,4,8,9,5] [] [] t112664 = true := by
  decide +kernel
def t112663 : CertTree := (.conflictDup 2 4 7 9)
theorem t112663_ok : checkTreeNode 11 72 11 [1,2,10,7,6,0,4,8,9,5] [] [] t112663 = true := by
  decide +kernel
def t112662 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112662_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,4,8,9,5] [10] [] t112662 = true := by
  decide +kernel
def t112661 : CertTree := (.branch false t151186 [(3,t151187),(5,t151188),(7,t151189)])
theorem t112661_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,4,0,8,5] [] [] t112661 = true := by
  dsimp only [t112661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151186_ok,t151187_ok,t151188_ok,t151189_ok]
  decide +kernel
def t112660 : CertTree := (.branch false t151182 [(3,t151183),(5,t151184),(8,t151185)])
theorem t112660_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,4,8,0,5] [] [] t112660 = true := by
  dsimp only [t112660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151182_ok,t151183_ok,t151184_ok,t151185_ok]
  decide +kernel
def t73471 : CertTree := (.conflictDup 5 7 7 9)
theorem t73471_ok : checkTreeNode 11 72 10 [1,2,0,0,8,9,4,6,7,5] [] [] t73471 = true := by
  decide +kernel
def t73470 : CertTree := (.conflictDup 3 5 6 9)
theorem t73470_ok : checkTreeNode 11 72 10 [1,2,0,9,8,0,4,6,7,5] [] [] t73470 = true := by
  decide +kernel
def t73469 : CertTree := (.conflictDup 0 3 8 10)
theorem t73469_ok : checkTreeNode 11 72 10 [1,2,9,0,8,0,4,6,7,5] [] [] t73469 = true := by
  decide +kernel
def t73468 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73468_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,4,6,7,5] [9] [] t73468 = true := by
  decide +kernel
def t73467 : CertTree := (.conflictDup 5 7 7 9)
theorem t73467_ok : checkTreeNode 11 72 10 [1,2,0,8,0,9,4,6,7,5] [] [] t73467 = true := by
  decide +kernel
def t73466 : CertTree := (.conflictDup 3 5 6 9)
theorem t73466_ok : checkTreeNode 11 72 10 [1,2,0,8,9,0,4,6,7,5] [] [] t73466 = true := by
  decide +kernel
def t73465 : CertTree := (.conflictDup 0 3 8 10)
theorem t73465_ok : checkTreeNode 11 72 10 [1,2,9,8,0,0,4,6,7,5] [] [] t73465 = true := by
  decide +kernel
def t73464 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73464_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,4,6,7,5] [9] [] t73464 = true := by
  decide +kernel
def t73463 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t73463_ok : checkTreeNode 11 72 10 [1,2,0,0,9,7,4,6,8,5] [] [] t73463 = true := by
  decide +kernel
def t73462 : CertTree := (.advance 6 8 t112703)
theorem t73462_ok : checkTreeNode 11 72 10 [1,2,0,9,0,7,4,6,8,5] [] [] t73462 = true := by
  dsimp only [t73462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112703_ok]
  decide +kernel
def t73461 : CertTree := (.conflictDup 1 3 5 7)
theorem t73461_ok : checkTreeNode 11 72 10 [1,2,9,0,0,7,4,6,8,5] [] [] t73461 = true := by
  decide +kernel
def t73460 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t73460_ok : checkTreeNode 11 72 10 [1,2,0,0,0,7,4,6,8,5] [9] [] t73460 = true := by
  decide +kernel
def t73459 : CertTree := (.conflictDup 4 6 7 9)
theorem t73459_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,4,6,9,5] [] [] t73459 = true := by
  decide +kernel
def t73458 : CertTree := (.conflictDup 3 5 5 8)
theorem t73458_ok : checkTreeNode 11 72 10 [1,2,0,9,8,7,4,6,0,5] [] [] t73458 = true := by
  decide +kernel
def t73457 : CertTree := (.conflictDup 1 3 5 7)
theorem t73457_ok : checkTreeNode 11 72 10 [1,2,9,0,8,7,4,6,0,5] [] [] t73457 = true := by
  decide +kernel
def t73456 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73456_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,4,6,0,5] [9] [] t73456 = true := by
  decide +kernel
def t73455 : CertTree := (.advance 6 8 t112702)
theorem t73455_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,4,6,9,5] [] [] t73455 = true := by
  dsimp only [t73455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112702_ok]
  decide +kernel
def t73454 : CertTree := (.conflictDup 3 5 5 8)
theorem t73454_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,4,6,0,5] [] [] t73454 = true := by
  decide +kernel
def t73453 : CertTree := (.conflictDup 2 4 5 8)
theorem t73453_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,4,6,0,5] [] [] t73453 = true := by
  decide +kernel
def t73452 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73452_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,4,6,0,5] [9] [] t73452 = true := by
  decide +kernel
def t73451 : CertTree := (.conflictDup 5 7 8 10)
theorem t73451_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,4,6,8,5] [] [] t73451 = true := by
  decide +kernel
def t73450 : CertTree := (.advance 6 8 t112701)
theorem t73450_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,4,6,8,5] [] [] t73450 = true := by
  dsimp only [t73450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112701_ok]
  decide +kernel
def t73449 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t73449_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,4,6,8,5] [] [] t73449 = true := by
  decide +kernel
def t73448 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73448_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,4,6,8,5] [9] [] t73448 = true := by
  decide +kernel
def t73447 : CertTree := (.conflictDup 4 6 7 9)
theorem t73447_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,4,6,9,5] [] [] t73447 = true := by
  decide +kernel
def t73446 : CertTree := (.advance 6 8 t112700)
theorem t73446_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,4,6,0,5] [] [] t73446 = true := by
  dsimp only [t73446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112700_ok]
  decide +kernel
def t73445 : CertTree := (.conflictDup 0 3 5 7)
theorem t73445_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,4,6,0,5] [] [] t73445 = true := by
  decide +kernel
def t73444 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73444_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,4,6,0,5] [9] [] t73444 = true := by
  decide +kernel
def t73443 : CertTree := (.conflictDup 3 5 7 9)
theorem t73443_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,4,6,9,5] [] [] t73443 = true := by
  decide +kernel
def t73442 : CertTree := (.advance 6 8 t112699)
theorem t73442_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,4,6,0,5] [] [] t73442 = true := by
  dsimp only [t73442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112699_ok]
  decide +kernel
def t73441 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t73441_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,4,6,0,5] [] [] t73441 = true := by
  decide +kernel
def t73440 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73440_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,4,6,0,5] [9] [] t73440 = true := by
  decide +kernel
def t73439 : CertTree := (.conflictDup 5 7 8 10)
theorem t73439_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,4,6,8,5] [] [] t73439 = true := by
  decide +kernel
def t73438 : CertTree := (.advance 6 8 t112698)
theorem t73438_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,4,6,8,5] [] [] t73438 = true := by
  dsimp only [t73438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112698_ok]
  decide +kernel
def t73437 : CertTree := (.conflictDup 0 4 7 10)
theorem t73437_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,4,6,8,5] [] [] t73437 = true := by
  decide +kernel
def t73436 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73436_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,4,6,8,5] [9] [] t73436 = true := by
  decide +kernel
def t73435 : CertTree := (.advance 6 8 t112697)
theorem t73435_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,4,6,9,5] [] [] t73435 = true := by
  dsimp only [t73435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112697_ok]
  decide +kernel
def t73434 : CertTree := (.advance 6 8 t112696)
theorem t73434_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,4,6,0,5] [] [] t73434 = true := by
  dsimp only [t73434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112696_ok]
  decide +kernel
def t73433 : CertTree := (.conflictDup 1 4 5 8)
theorem t73433_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,4,6,0,5] [] [] t73433 = true := by
  decide +kernel
def t73432 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73432_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,4,6,0,5] [9] [] t73432 = true := by
  decide +kernel
def t73431 : CertTree := (.conflictDup 3 5 7 9)
theorem t73431_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,4,6,9,5] [] [] t73431 = true := by
  decide +kernel
def t73430 : CertTree := (.advance 6 8 t112695)
theorem t73430_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,4,6,0,5] [] [] t73430 = true := by
  dsimp only [t73430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112695_ok]
  decide +kernel
def t73429 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t73429_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,4,6,0,5] [] [] t73429 = true := by
  decide +kernel
def t73428 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73428_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,4,6,0,5] [9] [] t73428 = true := by
  decide +kernel
def t73427 : CertTree := (.advance 5 7 t112694)
theorem t73427_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,4,9,7,5] [] [] t73427 = true := by
  dsimp only [t73427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112694_ok]
  decide +kernel
def t73426 : CertTree := (.advance 5 7 t112693)
theorem t73426_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,4,0,7,5] [] [] t73426 = true := by
  dsimp only [t73426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112693_ok]
  decide +kernel
def t73425 : CertTree := (.conflictDup 0 3 8 10)
theorem t73425_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,4,0,7,5] [] [] t73425 = true := by
  decide +kernel
def t73424 : CertTree := (.dual 9999 [(294,p 0x2a520e29061482913c718830c2),(294,p 0x2a520e290614828f34618828c2),(883,p 0x990838b1c318818c2)] [])
theorem t73424_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,4,0,7,5] [9] [] t73424 = true := by
  decide +kernel
def t73423 : CertTree := (.advance 5 7 t112692)
theorem t73423_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,4,9,7,5] [] [] t73423 = true := by
  dsimp only [t73423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112692_ok]
  decide +kernel
def t73422 : CertTree := (.advance 5 7 t112691)
theorem t73422_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,4,0,7,5] [] [] t73422 = true := by
  dsimp only [t73422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112691_ok]
  decide +kernel
def t73421 : CertTree := (.conflictDup 0 3 8 10)
theorem t73421_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,4,0,7,5] [] [] t73421 = true := by
  decide +kernel
def t73420 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t73420_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,4,0,7,5] [9] [] t73420 = true := by
  decide +kernel
def t73419 : CertTree := (.conflictDup 4 6 7 9)
theorem t73419_ok : checkTreeNode 11 72 10 [1,2,0,0,9,6,4,7,8,5] [] [] t73419 = true := by
  decide +kernel
def t73418 : CertTree := (.advance 5 7 t112690)
theorem t73418_ok : checkTreeNode 11 72 10 [1,2,0,9,0,6,4,7,8,5] [] [] t73418 = true := by
  dsimp only [t73418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112690_ok]
  decide +kernel
def t73417 : CertTree := (.conflictDup 1 3 6 8)
theorem t73417_ok : checkTreeNode 11 72 10 [1,2,9,0,0,6,4,7,8,5] [] [] t73417 = true := by
  decide +kernel
def t73416 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t73416_ok : checkTreeNode 11 72 10 [1,2,0,0,0,6,4,7,8,5] [9] [] t73416 = true := by
  decide +kernel
def t73415 : CertTree := (.conflictDup 4 6 8 10)
theorem t73415_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,4,7,9,5] [] [] t73415 = true := by
  decide +kernel
def t73414 : CertTree := (.conflictDup 3 5 5 8)
theorem t73414_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,4,7,0,5] [] [] t73414 = true := by
  decide +kernel
def t73413 : CertTree := (.conflictDup 1 3 6 8)
theorem t73413_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,4,7,0,5] [] [] t73413 = true := by
  decide +kernel
def t73412 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73412_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,4,7,0,5] [9] [] t73412 = true := by
  decide +kernel
def t73411 : CertTree := (.advance 5 7 t112689)
theorem t73411_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,4,7,9,5] [] [] t73411 = true := by
  dsimp only [t73411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112689_ok]
  decide +kernel
def t73410 : CertTree := (.conflictDup 3 5 5 8)
theorem t73410_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,4,7,0,5] [] [] t73410 = true := by
  decide +kernel
def t73409 : CertTree := (.conflictDup 1 3 6 8)
theorem t73409_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,4,7,0,5] [] [] t73409 = true := by
  decide +kernel
def t73408 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73408_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,4,7,0,5] [9] [] t73408 = true := by
  decide +kernel
def t73407 : CertTree := (.conflictDup 4 7 7 9)
theorem t73407_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,4,8,9,5] [] [] t73407 = true := by
  decide +kernel
def t73406 : CertTree := (.advance 5 7 t112688)
theorem t73406_ok : checkTreeNode 11 72 10 [1,2,0,9,7,6,4,8,0,5] [] [] t73406 = true := by
  dsimp only [t73406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112688_ok]
  decide +kernel
def t73405 : CertTree := (.conflictDup 0 3 6 8)
theorem t73405_ok : checkTreeNode 11 72 10 [1,2,9,0,7,6,4,8,0,5] [] [] t73405 = true := by
  decide +kernel
def t73404 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73404_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,4,8,0,5] [9] [] t73404 = true := by
  decide +kernel
def t73403 : CertTree := (.advance 5 7 t112687)
theorem t73403_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,4,0,9,5] [] [] t73403 = true := by
  dsimp only [t73403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112687_ok]
  decide +kernel
def t73402 : CertTree := (.conflictDup 4 6 6 8)
theorem t73402_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,4,9,0,5] [] [] t73402 = true := by
  decide +kernel
def t73401 : CertTree := (.conflictDup 2 4 4 7)
theorem t73401_ok : checkTreeNode 11 72 10 [1,2,9,8,7,6,4,0,0,5] [] [] t73401 = true := by
  decide +kernel
def t73400 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73400_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,4,0,0,5] [9] [] t73400 = true := by
  decide +kernel
def t73399 : CertTree := (.conflictDup 6 8 8 10)
theorem t73399_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,4,9,8,5] [] [] t73399 = true := by
  decide +kernel
def t73398 : CertTree := (.advance 5 7 t112686)
theorem t73398_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,4,0,8,5] [] [] t73398 = true := by
  dsimp only [t73398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112686_ok]
  decide +kernel
def t73397 : CertTree := (.advance 5 7 t112685)
theorem t73397_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,4,0,8,5] [] [] t73397 = true := by
  dsimp only [t73397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112685_ok]
  decide +kernel
def t73396 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t73396_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,4,0,8,5] [9] [] t73396 = true := by
  decide +kernel
def t73395 : CertTree := (.advance 5 7 t112684)
theorem t73395_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,4,8,9,5] [] [] t73395 = true := by
  dsimp only [t73395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112684_ok]
  decide +kernel
def t73394 : CertTree := (.advance 5 7 t112683)
theorem t73394_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,4,8,0,5] [] [] t73394 = true := by
  dsimp only [t73394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112683_ok]
  decide +kernel
def t73393 : CertTree := (.conflictDup 0 3 6 8)
theorem t73393_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,4,8,0,5] [] [] t73393 = true := by
  decide +kernel
def t73392 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73392_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,4,8,0,5] [9] [] t73392 = true := by
  decide +kernel
def t73391 : CertTree := (.conflictDup 4 6 8 10)
theorem t73391_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,4,0,9,5] [] [] t73391 = true := by
  decide +kernel
def t73390 : CertTree := (.advance 5 7 t112682)
theorem t73390_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,4,9,0,5] [] [] t73390 = true := by
  dsimp only [t73390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112682_ok]
  decide +kernel
def t73389 : CertTree := (.conflictDup 1 4 4 7)
theorem t73389_ok : checkTreeNode 11 72 10 [1,2,9,7,8,6,4,0,0,5] [] [] t73389 = true := by
  decide +kernel
def t73388 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73388_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,4,0,0,5] [9] [] t73388 = true := by
  decide +kernel
def t73387 : CertTree := (.branch false t112679 [(2,t112680),(5,t112681)])
theorem t73387_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,9,7,5] [] [] t73387 = true := by
  dsimp only [t73387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112679_ok,t112680_ok,t112681_ok]
  decide +kernel
def t73386 : CertTree := (.branch false t112676 [(2,t112677),(7,t112678)])
theorem t73386_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,4,0,7,5] [] [] t73386 = true := by
  dsimp only [t73386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112676_ok,t112677_ok,t112678_ok]
  decide +kernel
def t73385 : CertTree := (.conflictDup 0 3 8 10)
theorem t73385_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,4,0,7,5] [] [] t73385 = true := by
  decide +kernel
def t73384 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t73384_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,0,7,5] [9] [] t73384 = true := by
  decide +kernel
def t73383 : CertTree := (.advance 1 3 t112675)
theorem t73383_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,4,9,7,5] [] [] t73383 = true := by
  dsimp only [t73383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112675_ok]
  decide +kernel
def t73382 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t73382_ok : checkTreeNode 11 72 10 [1,2,8,0,6,9,4,0,7,5] [] [] t73382 = true := by
  decide +kernel
def t73381 : CertTree := (.advance 1 3 t112674)
theorem t73381_ok : checkTreeNode 11 72 10 [1,2,8,9,6,0,4,0,7,5] [] [] t73381 = true := by
  dsimp only [t73381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112674_ok]
  decide +kernel
def t73380 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t73380_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,4,0,7,5] [9] [] t73380 = true := by
  decide +kernel
def t73379 : CertTree := (.conflictDup 5 7 8 10)
theorem t73379_ok : checkTreeNode 11 72 10 [1,2,0,0,6,9,4,7,8,5] [] [] t73379 = true := by
  decide +kernel
def t73378 : CertTree := (.conflictDup 3 5 7 9)
theorem t73378_ok : checkTreeNode 11 72 10 [1,2,0,9,6,0,4,7,8,5] [] [] t73378 = true := by
  decide +kernel
def t73377 : CertTree := (.conflictDup 1 3 6 8)
theorem t73377_ok : checkTreeNode 11 72 10 [1,2,9,0,6,0,4,7,8,5] [] [] t73377 = true := by
  decide +kernel
def t73376 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73376_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,4,7,8,5] [9] [] t73376 = true := by
  decide +kernel
def t73375 : CertTree := (.conflictDup 4 6 8 10)
theorem t73375_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,4,7,9,5] [] [] t73375 = true := by
  decide +kernel
def t73374 : CertTree := (.branch false t112671 [(2,t112672),(8,t112673)])
theorem t73374_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,4,7,0,5] [] [] t73374 = true := by
  dsimp only [t73374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112671_ok,t112672_ok,t112673_ok]
  decide +kernel
def t73373 : CertTree := (.conflictDup 1 3 6 8)
theorem t73373_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,4,7,0,5] [] [] t73373 = true := by
  decide +kernel
def t73372 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73372_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,4,7,0,5] [9] [] t73372 = true := by
  decide +kernel
def t73371 : CertTree := (.conflictDup 3 5 8 10)
theorem t73371_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,7,9,5] [] [] t73371 = true := by
  decide +kernel
def t73370 : CertTree := (.branch false t112668 [(2,t112669),(8,t112670)])
theorem t73370_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,4,7,0,5] [] [] t73370 = true := by
  dsimp only [t73370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112668_ok,t112669_ok,t112670_ok]
  decide +kernel
def t73369 : CertTree := (.conflictDup 1 3 6 8)
theorem t73369_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,4,7,0,5] [] [] t73369 = true := by
  decide +kernel
def t73368 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73368_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,7,0,5] [9] [] t73368 = true := by
  decide +kernel
def t73367 : CertTree := (.conflictDup 4 7 7 9)
theorem t73367_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,4,8,9,5] [] [] t73367 = true := by
  decide +kernel
def t73366 : CertTree := (.branch false t112665 [(2,t112666),(8,t112667)])
theorem t73366_ok : checkTreeNode 11 72 10 [1,2,0,9,6,7,4,8,0,5] [] [] t73366 = true := by
  dsimp only [t73366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112665_ok,t112666_ok,t112667_ok]
  decide +kernel
def t73365 : CertTree := (.conflictDup 0 3 6 8)
theorem t73365_ok : checkTreeNode 11 72 10 [1,2,9,0,6,7,4,8,0,5] [] [] t73365 = true := by
  decide +kernel
def t73364 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73364_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,4,8,0,5] [9] [] t73364 = true := by
  decide +kernel
def t73363 : CertTree := (.conflictDup 3 5 8 10)
theorem t73363_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,4,0,9,5] [] [] t73363 = true := by
  decide +kernel
def t73362 : CertTree := (.conflictDup 4 6 6 8)
theorem t73362_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,4,9,0,5] [] [] t73362 = true := by
  decide +kernel
def t73361 : CertTree := (.conflictDup 1 3 5 7)
theorem t73361_ok : checkTreeNode 11 72 10 [1,2,9,8,6,7,4,0,0,5] [] [] t73361 = true := by
  decide +kernel
def t73360 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73360_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,4,0,0,5] [9] [] t73360 = true := by
  decide +kernel
def t73359 : CertTree := (.branch false t112662 [(2,t112663),(5,t112664)])
theorem t73359_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,4,8,9,5] [] [] t73359 = true := by
  dsimp only [t73359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112662_ok,t112663_ok,t112664_ok]
  decide +kernel
def t73358 : CertTree := (.conflictDup 3 5 5 7)
theorem t73358_ok : checkTreeNode 11 72 10 [1,2,0,7,6,9,4,8,0,5] [] [] t73358 = true := by
  decide +kernel
def t73357 : CertTree := (.conflictDup 0 3 6 8)
theorem t73357_ok : checkTreeNode 11 72 10 [1,2,9,7,6,0,4,8,0,5] [] [] t73357 = true := by
  decide +kernel
def t73356 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73356_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,4,8,0,5] [9] [] t73356 = true := by
  decide +kernel
def t73355 : CertTree := (.conflictDup 4 6 8 10)
theorem t73355_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,4,0,9,5] [] [] t73355 = true := by
  decide +kernel
def t73354 : CertTree := (.conflictDup 3 5 6 8)
theorem t73354_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,4,9,0,5] [] [] t73354 = true := by
  decide +kernel
def t73353 : CertTree := (.conflictDup 0 3 5 7)
theorem t73353_ok : checkTreeNode 11 72 10 [1,2,9,7,6,8,4,0,0,5] [] [] t73353 = true := by
  decide +kernel
def t73352 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73352_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,4,0,0,5] [9] [] t73352 = true := by
  decide +kernel
def t73351 : CertTree := (.advance 0 3 t112661)
theorem t73351_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,4,0,8,5] [] [] t73351 = true := by
  dsimp only [t73351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112661_ok]
  decide +kernel
def t73350 : CertTree := (.advance 0 3 t112660)
theorem t73350_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,4,8,0,5] [] [] t73350 = true := by
  dsimp only [t73350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112660_ok]
  decide +kernel
def t41054 : CertTree := (.conflictDup 5 7 8 10)
theorem t41054_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,4,6,7,5] [] [] t41054 = true := by
  decide +kernel
def t41053 : CertTree := (.branch false t73468 [(2,t73469),(3,t73470),(5,t73471)])
theorem t41053_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,4,6,7,5] [] [] t41053 = true := by
  dsimp only [t41053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73468_ok,t73469_ok,t73470_ok,t73471_ok]
  decide +kernel
def t41052 : CertTree := (.branch false t73464 [(2,t73465),(4,t73466),(5,t73467)])
theorem t41052_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,4,6,7,5] [] [] t41052 = true := by
  dsimp only [t41052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73464_ok,t73465_ok,t73466_ok,t73467_ok]
  decide +kernel
def t41051 : CertTree := (.conflictDup 1 3 6 8)
theorem t41051_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,4,6,7,5] [] [] t41051 = true := by
  decide +kernel
def t41050 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t41050_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,4,6,7,5] [8] [] t41050 = true := by
  decide +kernel
def t41049 : CertTree := (.branch false t73460 [(2,t73461),(3,t73462),(4,t73463)])
theorem t41049_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,4,6,8,5] [] [] t41049 = true := by
  dsimp only [t41049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73460_ok,t73461_ok,t73462_ok,t73463_ok]
  decide +kernel
def t41048 : CertTree := (.branch false t73456 [(2,t73457),(3,t73458),(8,t73459)])
theorem t41048_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,4,6,0,5] [] [] t41048 = true := by
  dsimp only [t41048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73456_ok,t73457_ok,t73458_ok,t73459_ok]
  decide +kernel
def t41047 : CertTree := (.branch false t73452 [(2,t73453),(4,t73454),(8,t73455)])
theorem t41047_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,4,6,0,5] [] [] t41047 = true := by
  dsimp only [t41047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73452_ok,t73453_ok,t73454_ok,t73455_ok]
  decide +kernel
def t41046 : CertTree := (.conflictDup 1 3 6 8)
theorem t41046_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,4,6,0,5] [] [] t41046 = true := by
  decide +kernel
def t41045 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t41045_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,4,6,0,5] [8] [] t41045 = true := by
  decide +kernel
def t41044 : CertTree := (.branch false t73448 [(2,t73449),(3,t73450),(5,t73451)])
theorem t41044_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,6,8,5] [] [] t41044 = true := by
  dsimp only [t41044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73448_ok,t73449_ok,t73450_ok,t73451_ok]
  decide +kernel
def t41043 : CertTree := (.branch false t73444 [(2,t73445),(3,t73446),(8,t73447)])
theorem t41043_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,4,6,0,5] [] [] t41043 = true := by
  dsimp only [t41043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73444_ok,t73445_ok,t73446_ok,t73447_ok]
  decide +kernel
def t41042 : CertTree := (.branch false t73440 [(2,t73441),(5,t73442),(8,t73443)])
theorem t41042_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,4,6,0,5] [] [] t41042 = true := by
  dsimp only [t41042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73440_ok,t73441_ok,t73442_ok,t73443_ok]
  decide +kernel
def t41041 : CertTree := (.conflictDup 1 3 6 8)
theorem t41041_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,4,6,0,5] [] [] t41041 = true := by
  decide +kernel
def t41040 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41040_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,6,0,5] [8] [] t41040 = true := by
  decide +kernel
def t41039 : CertTree := (.branch false t73436 [(2,t73437),(4,t73438),(5,t73439)])
theorem t41039_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,6,8,5] [] [] t41039 = true := by
  dsimp only [t41039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73436_ok,t73437_ok,t73438_ok,t73439_ok]
  decide +kernel
def t41038 : CertTree := (.branch false t73432 [(2,t73433),(4,t73434),(8,t73435)])
theorem t41038_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,4,6,0,5] [] [] t41038 = true := by
  dsimp only [t41038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73432_ok,t73433_ok,t73434_ok,t73435_ok]
  decide +kernel
def t41037 : CertTree := (.branch false t73428 [(2,t73429),(5,t73430),(8,t73431)])
theorem t41037_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,4,6,0,5] [] [] t41037 = true := by
  dsimp only [t41037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73428_ok,t73429_ok,t73430_ok,t73431_ok]
  decide +kernel
def t41036 : CertTree := (.conflictDup 1 3 6 8)
theorem t41036_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,4,6,0,5] [] [] t41036 = true := by
  decide +kernel
def t41035 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t41035_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,6,0,5] [8] [] t41035 = true := by
  decide +kernel
def t41034 : CertTree := (.conflictDup 6 8 8 10)
theorem t41034_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,4,8,7,5] [] [] t41034 = true := by
  decide +kernel
def t41033 : CertTree := (.branch false t73424 [(2,t73425),(3,t73426),(7,t73427)])
theorem t41033_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,4,0,7,5] [] [] t41033 = true := by
  dsimp only [t41033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73424_ok,t73425_ok,t73426_ok,t73427_ok]
  decide +kernel
def t41032 : CertTree := (.branch false t73420 [(2,t73421),(4,t73422),(7,t73423)])
theorem t41032_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,4,0,7,5] [] [] t41032 = true := by
  dsimp only [t41032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73420_ok,t73421_ok,t73422_ok,t73423_ok]
  decide +kernel
def t41031 : CertTree := (.conflictDup 1 3 5 7)
theorem t41031_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,4,0,7,5] [] [] t41031 = true := by
  decide +kernel
def t41030 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x842069218c6)] [])
theorem t41030_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,4,0,7,5] [8] [] t41030 = true := by
  decide +kernel
def t41029 : CertTree := (.branch false t73416 [(2,t73417),(3,t73418),(4,t73419)])
theorem t41029_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,4,7,8,5] [] [] t41029 = true := by
  dsimp only [t41029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73416_ok,t73417_ok,t73418_ok,t73419_ok]
  decide +kernel
def t41028 : CertTree := (.branch false t73412 [(2,t73413),(3,t73414),(8,t73415)])
theorem t41028_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,4,7,0,5] [] [] t41028 = true := by
  dsimp only [t41028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73412_ok,t73413_ok,t73414_ok,t73415_ok]
  decide +kernel
def t41027 : CertTree := (.branch false t73408 [(2,t73409),(4,t73410),(8,t73411)])
theorem t41027_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,4,7,0,5] [] [] t41027 = true := by
  dsimp only [t41027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73408_ok,t73409_ok,t73410_ok,t73411_ok]
  decide +kernel
def t41026 : CertTree := (.conflictDup 0 3 6 8)
theorem t41026_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,4,7,0,5] [] [] t41026 = true := by
  decide +kernel
def t41025 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t41025_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,4,7,0,5] [8] [] t41025 = true := by
  decide +kernel
def t41024 : CertTree := (.conflictDup 4 6 8 10)
theorem t41024_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,4,0,8,5] [] [] t41024 = true := by
  decide +kernel
def t41023 : CertTree := (.branch false t73404 [(2,t73405),(3,t73406),(8,t73407)])
theorem t41023_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,4,8,0,5] [] [] t41023 = true := by
  dsimp only [t41023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73404_ok,t73405_ok,t73406_ok,t73407_ok]
  decide +kernel
def t41022 : CertTree := (.branch false t73400 [(2,t73401),(7,t73402),(8,t73403)])
theorem t41022_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,4,0,0,5] [] [] t41022 = true := by
  dsimp only [t41022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73400_ok,t73401_ok,t73402_ok,t73403_ok]
  decide +kernel
def t41021 : CertTree := (.conflictDup 1 3 5 7)
theorem t41021_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,4,0,0,5] [] [] t41021 = true := by
  decide +kernel
def t41020 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t41020_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,4,0,0,5] [8] [] t41020 = true := by
  decide +kernel
def t41019 : CertTree := (.branch false t73396 [(2,t73397),(4,t73398),(7,t73399)])
theorem t41019_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,4,0,8,5] [] [] t41019 = true := by
  dsimp only [t41019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73396_ok,t73397_ok,t73398_ok,t73399_ok]
  decide +kernel
def t41018 : CertTree := (.branch false t73392 [(2,t73393),(4,t73394),(8,t73395)])
theorem t41018_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,4,8,0,5] [] [] t41018 = true := by
  dsimp only [t41018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73392_ok,t73393_ok,t73394_ok,t73395_ok]
  decide +kernel
def t41017 : CertTree := (.branch false t73388 [(2,t73389),(7,t73390),(8,t73391)])
theorem t41017_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,4,0,0,5] [] [] t41017 = true := by
  dsimp only [t41017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73388_ok,t73389_ok,t73390_ok,t73391_ok]
  decide +kernel
def t41016 : CertTree := (.conflictDup 1 3 5 7)
theorem t41016_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,4,0,0,5] [] [] t41016 = true := by
  decide +kernel
def t41015 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t41015_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,4,0,0,5] [8] [] t41015 = true := by
  decide +kernel
def t41014 : CertTree := (.conflictDup 6 8 8 10)
theorem t41014_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,8,7,5] [] [] t41014 = true := by
  decide +kernel
def t41013 : CertTree := (.conflictDup 5 7 8 10)
theorem t41013_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,4,0,7,5] [] [] t41013 = true := by
  decide +kernel
def t41012 : CertTree := (.branch false t73384 [(2,t73385),(5,t73386),(7,t73387)])
theorem t41012_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,4,0,7,5] [] [] t41012 = true := by
  dsimp only [t41012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73384_ok,t73385_ok,t73386_ok,t73387_ok]
  decide +kernel
def t41011 : CertTree := (.branch false t73380 [(3,t73381),(5,t73382),(7,t73383)])
theorem t41011_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,4,0,7,5] [] [] t41011 = true := by
  dsimp only [t41011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73380_ok,t73381_ok,t73382_ok,t73383_ok]
  decide +kernel
def t41010 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] [])
theorem t41010_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,0,7,5] [8] [] t41010 = true := by
  decide +kernel
def t41009 : CertTree := (.branch false t73376 [(2,t73377),(3,t73378),(5,t73379)])
theorem t41009_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,7,8,5] [] [] t41009 = true := by
  dsimp only [t41009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73376_ok,t73377_ok,t73378_ok,t73379_ok]
  decide +kernel
def t41008 : CertTree := (.branch false t73372 [(2,t73373),(3,t73374),(8,t73375)])
theorem t41008_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,4,7,0,5] [] [] t41008 = true := by
  dsimp only [t41008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73372_ok,t73373_ok,t73374_ok,t73375_ok]
  decide +kernel
def t41007 : CertTree := (.branch false t73368 [(2,t73369),(5,t73370),(8,t73371)])
theorem t41007_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,4,7,0,5] [] [] t41007 = true := by
  dsimp only [t41007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73368_ok,t73369_ok,t73370_ok,t73371_ok]
  decide +kernel
def t41006 : CertTree := (.conflictDup 0 3 6 8)
theorem t41006_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,4,7,0,5] [] [] t41006 = true := by
  decide +kernel
def t41005 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41005_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,7,0,5] [8] [] t41005 = true := by
  decide +kernel
def t41004 : CertTree := (.conflictDup 4 6 8 10)
theorem t41004_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,4,0,8,5] [] [] t41004 = true := by
  decide +kernel
def t41003 : CertTree := (.branch false t73364 [(2,t73365),(3,t73366),(8,t73367)])
theorem t41003_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,4,8,0,5] [] [] t41003 = true := by
  dsimp only [t41003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73364_ok,t73365_ok,t73366_ok,t73367_ok]
  decide +kernel
def t41002 : CertTree := (.branch false t73360 [(2,t73361),(7,t73362),(8,t73363)])
theorem t41002_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,4,0,0,5] [] [] t41002 = true := by
  dsimp only [t41002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73360_ok,t73361_ok,t73362_ok,t73363_ok]
  decide +kernel
def t41001 : CertTree := (.conflictDup 0 3 5 7)
theorem t41001_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,4,0,0,5] [] [] t41001 = true := by
  decide +kernel
def t41000 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t41000_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,4,0,0,5] [8] [] t41000 = true := by
  decide +kernel
def t40999 : CertTree := (.conflictDup 3 5 8 10)
theorem t40999_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,4,0,8,5] [] [] t40999 = true := by
  decide +kernel
def t40998 : CertTree := (.branch false t73356 [(2,t73357),(5,t73358),(8,t73359)])
theorem t40998_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,4,8,0,5] [] [] t40998 = true := by
  dsimp only [t40998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73356_ok,t73357_ok,t73358_ok,t73359_ok]
  decide +kernel
def t40997 : CertTree := (.branch false t73352 [(2,t73353),(7,t73354),(8,t73355)])
theorem t40997_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,4,0,0,5] [] [] t40997 = true := by
  dsimp only [t40997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73352_ok,t73353_ok,t73354_ok,t73355_ok]
  decide +kernel
def t40996 : CertTree := (.dual 10001 [(333,p 0xaaa520e4473143988),(1000,p 0xaaa520e4473143188),(334,p 0xaa2420e3c73143188)] [])
theorem t40996_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,4,0,0,5] [] [] t40996 = true := by
  decide +kernel
def t40995 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t40995_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,4,0,0,5] [8] [] t40995 = true := by
  decide +kernel
def t40994 : CertTree := (.advance 1 3 t73351)
theorem t40994_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,4,0,8,5] [] [] t40994 = true := by
  dsimp only [t40994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73351_ok]
  decide +kernel
def t40993 : CertTree := (.advance 1 3 t73350)
theorem t40993_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,4,8,0,5] [] [] t40993 = true := by
  dsimp only [t40993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73350_ok]
  decide +kernel
def t40992 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t40992_ok : checkTreeNode 11 72 9 [1,2,7,0,6,8,4,0,0,5] [] [] t40992 = true := by
  decide +kernel
def t40991 : CertTree := (.dual 8 [(1,p 0x55521071e318a),(1,p 0x55121071e318a),(2,p 0x4c8420318c)] [])
theorem t40991_ok : checkTreeNode 11 72 9 [1,2,7,8,6,0,4,0,0,5] [] [] t40991 = true := by
  decide +kernel
def t40990 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t40990_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,4,0,0,5] [8] [] t40990 = true := by
  decide +kernel
def t19685 : CertTree := (.branch false t41050 [(2,t41051),(3,t41052),(4,t41053),(5,t41054)])
theorem t19685_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,6,7,5] [] [] t19685 = true := by
  dsimp only [t19685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41050_ok,t41051_ok,t41052_ok,t41053_ok,t41054_ok]
  decide +kernel
def t19684 : CertTree := (.branch false t41045 [(2,t41046),(3,t41047),(4,t41048),(8,t41049)])
theorem t19684_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,4,6,0,5] [] [] t19684 = true := by
  dsimp only [t19684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41045_ok,t41046_ok,t41047_ok,t41048_ok,t41049_ok]
  decide +kernel
def t19683 : CertTree := (.branch false t41040 [(2,t41041),(3,t41042),(5,t41043),(8,t41044)])
theorem t19683_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,4,6,0,5] [] [] t19683 = true := by
  dsimp only [t19683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41040_ok,t41041_ok,t41042_ok,t41043_ok,t41044_ok]
  decide +kernel
def t19682 : CertTree := (.branch false t41035 [(2,t41036),(4,t41037),(5,t41038),(8,t41039)])
theorem t19682_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,4,6,0,5] [] [] t19682 = true := by
  dsimp only [t19682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41035_ok,t41036_ok,t41037_ok,t41038_ok,t41039_ok]
  decide +kernel
def t19681 : CertTree := (.conflictDup 0 3 6 8)
theorem t19681_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,4,6,0,5] [] [] t19681 = true := by
  decide +kernel
def t19680 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t19680_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,6,0,5] [7] [] t19680 = true := by
  decide +kernel
def t19679 : CertTree := (.branch false t41030 [(2,t41031),(3,t41032),(4,t41033),(7,t41034)])
theorem t19679_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,4,0,7,5] [] [] t19679 = true := by
  dsimp only [t19679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41030_ok,t41031_ok,t41032_ok,t41033_ok,t41034_ok]
  decide +kernel
def t19678 : CertTree := (.branch false t41025 [(2,t41026),(3,t41027),(4,t41028),(8,t41029)])
theorem t19678_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,4,7,0,5] [] [] t19678 = true := by
  dsimp only [t19678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41025_ok,t41026_ok,t41027_ok,t41028_ok,t41029_ok]
  decide +kernel
def t19677 : CertTree := (.branch false t41020 [(2,t41021),(3,t41022),(7,t41023),(8,t41024)])
theorem t19677_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,4,0,0,5] [] [] t19677 = true := by
  dsimp only [t19677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41020_ok,t41021_ok,t41022_ok,t41023_ok,t41024_ok]
  decide +kernel
def t19676 : CertTree := (.branch false t41015 [(2,t41016),(4,t41017),(7,t41018),(8,t41019)])
theorem t19676_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,4,0,0,5] [] [] t19676 = true := by
  dsimp only [t19676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41015_ok,t41016_ok,t41017_ok,t41018_ok,t41019_ok]
  decide +kernel
def t19675 : CertTree := (.conflictDup 0 3 5 7)
theorem t19675_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,4,0,0,5] [] [] t19675 = true := by
  decide +kernel
def t19674 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t19674_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,4,0,0,5] [7] [] t19674 = true := by
  decide +kernel
def t19673 : CertTree := (.branch false t41010 [(2,t41011),(3,t41012),(5,t41013),(7,t41014)])
theorem t19673_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,0,7,5] [] [] t19673 = true := by
  dsimp only [t19673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41010_ok,t41011_ok,t41012_ok,t41013_ok,t41014_ok]
  decide +kernel
def t19672 : CertTree := (.branch false t41005 [(2,t41006),(3,t41007),(5,t41008),(8,t41009)])
theorem t19672_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,7,0,5] [] [] t19672 = true := by
  dsimp only [t19672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41005_ok,t41006_ok,t41007_ok,t41008_ok,t41009_ok]
  decide +kernel
def t19671 : CertTree := (.branch false t41000 [(2,t41001),(3,t41002),(7,t41003),(8,t41004)])
theorem t19671_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,4,0,0,5] [] [] t19671 = true := by
  dsimp only [t19671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41000_ok,t41001_ok,t41002_ok,t41003_ok,t41004_ok]
  decide +kernel
def t19670 : CertTree := (.branch false t40995 [(2,t40996),(5,t40997),(7,t40998),(8,t40999)])
theorem t19670_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,4,0,0,5] [] [] t19670 = true := by
  dsimp only [t19670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40995_ok,t40996_ok,t40997_ok,t40998_ok,t40999_ok]
  decide +kernel
def t19669 : CertTree := (.branch false t40990 [(3,t40991),(5,t40992),(7,t40993),(8,t40994)])
theorem t19669_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,4,0,0,5] [] [] t19669 = true := by
  dsimp only [t19669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40990_ok,t40991_ok,t40992_ok,t40993_ok,t40994_ok]
  decide +kernel
def t19668 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t19668_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,0,0,5] [7] [] t19668 = true := by
  decide +kernel
def t7085 : CertTree := (.branch false t19680 [(2,t19681),(3,t19682),(4,t19683),(5,t19684),(8,t19685)])
theorem t7085_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,6,0,5] [] [] t7085 = true := by
  dsimp only [t7085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19680_ok,t19681_ok,t19682_ok,t19683_ok,t19684_ok,t19685_ok]
  decide +kernel
def t7084 : CertTree := (.branch false t19674 [(2,t19675),(3,t19676),(4,t19677),(7,t19678),(8,t19679)])
theorem t7084_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,4,0,0,5] [] [] t7084 = true := by
  dsimp only [t7084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19674_ok,t19675_ok,t19676_ok,t19677_ok,t19678_ok,t19679_ok]
  decide +kernel
def t7083 : CertTree := (.branch false t19668 [(2,t19669),(3,t19670),(5,t19671),(7,t19672),(8,t19673)])
theorem t7083_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,4,0,0,5] [] [] t7083 = true := by
  dsimp only [t7083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19668_ok,t19669_ok,t19670_ok,t19671_ok,t19672_ok,t19673_ok]
  decide +kernel
end Pure11L72
