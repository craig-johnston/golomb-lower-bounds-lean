import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224799 : CertTree := (.conflictDup 1 5 7 10)
theorem t224799_ok : checkTreeNode 11 72 15 [2,6,1,14,4,11,5,12,10,3] [] [] t224799 = true := by
  decide +kernel
def t224798 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224798_ok : checkTreeNode 11 72 15 [2,6,1,0,4,11,5,12,10,3] [14] [] t224798 = true := by
  decide +kernel
def t217738 : CertTree := (.conflictDup 4 6 7 9)
theorem t217738_ok : checkTreeNode 11 72 14 [2,7,1,0,4,13,6,5,12,3] [] [] t217738 = true := by
  decide +kernel
def t217737 : CertTree := (.conflictDup 3 5 7 9)
theorem t217737_ok : checkTreeNode 11 72 14 [2,7,1,13,4,0,6,5,12,3] [] [] t217737 = true := by
  decide +kernel
def t217736 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217736_ok : checkTreeNode 11 72 14 [2,7,1,0,4,0,6,5,12,3] [13] [] t217736 = true := by
  decide +kernel
def t217735 : CertTree := (.conflictDup 4 6 8 10)
theorem t217735_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,6,5,13,3] [] [] t217735 = true := by
  decide +kernel
def t217734 : CertTree := (.conflictDup 0 4 5 8)
theorem t217734_ok : checkTreeNode 11 72 14 [2,7,1,13,4,12,6,5,0,3] [] [] t217734 = true := by
  decide +kernel
def t217733 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217733_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,6,5,0,3] [13] [] t217733 = true := by
  decide +kernel
def t217732 : CertTree := (.conflictDup 1 4 7 10)
theorem t217732_ok : checkTreeNode 11 72 14 [2,6,1,13,4,10,11,5,12,3] [] [] t217732 = true := by
  decide +kernel
def t217731 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t217731_ok : checkTreeNode 11 72 14 [2,6,1,0,4,10,11,5,12,3] [13] [] t217731 = true := by
  decide +kernel
def t217730 : CertTree := (.conflictDup 5 7 7 9)
theorem t217730_ok : checkTreeNode 11 72 14 [2,7,1,0,4,13,5,6,12,3] [] [] t217730 = true := by
  decide +kernel
def t217729 : CertTree := (.conflictDup 1 4 7 10)
theorem t217729_ok : checkTreeNode 11 72 14 [2,7,1,13,4,0,5,6,12,3] [] [] t217729 = true := by
  decide +kernel
def t217728 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217728_ok : checkTreeNode 11 72 14 [2,7,1,0,4,0,5,6,12,3] [13] [] t217728 = true := by
  decide +kernel
def t217727 : CertTree := (.conflictDup 4 6 8 10)
theorem t217727_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,5,6,13,3] [] [] t217727 = true := by
  decide +kernel
def t217726 : CertTree := (.conflictDup 0 4 5 8)
theorem t217726_ok : checkTreeNode 11 72 14 [2,7,1,13,4,12,5,6,0,3] [] [] t217726 = true := by
  decide +kernel
def t217725 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217725_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,5,6,0,3] [13] [] t217725 = true := by
  decide +kernel
def t217724 : CertTree := (.branch false t224798 [(3,t224799)])
theorem t217724_ok : checkTreeNode 11 72 14 [2,6,1,0,4,11,5,12,10,3] [] [] t217724 = true := by
  dsimp only [t217724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224798_ok,t224799_ok]
  decide +kernel
def t203301 : CertTree := (.branch false t217736 [(3,t217737),(5,t217738)])
theorem t203301_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,6,5,12,3] [] [] t203301 = true := by
  dsimp only [t203301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217736_ok,t217737_ok,t217738_ok]
  decide +kernel
def t203300 : CertTree := (.branch false t217733 [(3,t217734),(8,t217735)])
theorem t203300_ok : checkTreeNode 11 72 13 [2,7,1,0,4,12,6,5,0,3] [] [] t203300 = true := by
  dsimp only [t203300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217733_ok,t217734_ok,t217735_ok]
  decide +kernel
def t203299 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t203299_ok : checkTreeNode 11 72 13 [2,7,1,12,4,0,6,5,0,3] [] [] t203299 = true := by
  decide +kernel
def t203298 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203298_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,6,5,0,3] [12] [] t203298 = true := by
  decide +kernel
def t203297 : CertTree := (.conflictDup 4 6 6 8)
theorem t203297_ok : checkTreeNode 11 72 13 [2,6,1,0,4,12,11,5,10,3] [] [] t203297 = true := by
  decide +kernel
def t203296 : CertTree := (.conflictDup 2 4 8 10)
theorem t203296_ok : checkTreeNode 11 72 13 [2,6,1,12,4,0,11,5,10,3] [] [] t203296 = true := by
  decide +kernel
def t203295 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203295_ok : checkTreeNode 11 72 13 [2,6,1,0,4,0,11,5,10,3] [12] [] t203295 = true := by
  decide +kernel
def t203294 : CertTree := (.conflictDup 4 6 7 9)
theorem t203294_ok : checkTreeNode 11 72 13 [2,6,1,0,4,12,10,5,11,3] [] [] t203294 = true := by
  decide +kernel
def t203293 : CertTree := (.conflictDup 1 4 7 10)
theorem t203293_ok : checkTreeNode 11 72 13 [2,6,1,12,4,0,10,5,11,3] [] [] t203293 = true := by
  decide +kernel
def t203292 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203292_ok : checkTreeNode 11 72 13 [2,6,1,0,4,0,10,5,11,3] [12] [] t203292 = true := by
  decide +kernel
def t203291 : CertTree := (.branch false t217731 [(3,t217732)])
theorem t203291_ok : checkTreeNode 11 72 13 [2,6,1,0,4,10,11,5,12,3] [] [] t203291 = true := by
  dsimp only [t203291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217731_ok,t217732_ok]
  decide +kernel
def t203290 : CertTree := (.conflictDup 3 5 6 8)
theorem t203290_ok : checkTreeNode 11 72 13 [2,6,1,12,4,10,11,5,0,3] [] [] t203290 = true := by
  decide +kernel
def t203289 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203289_ok : checkTreeNode 11 72 13 [2,6,1,0,4,10,11,5,0,3] [12] [] t203289 = true := by
  decide +kernel
def t203288 : CertTree := (.branch false t217728 [(3,t217729),(5,t217730)])
theorem t203288_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,5,6,12,3] [] [] t203288 = true := by
  dsimp only [t203288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217728_ok,t217729_ok,t217730_ok]
  decide +kernel
def t203287 : CertTree := (.branch false t217725 [(3,t217726),(8,t217727)])
theorem t203287_ok : checkTreeNode 11 72 13 [2,7,1,0,4,12,5,6,0,3] [] [] t203287 = true := by
  dsimp only [t203287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217725_ok,t217726_ok,t217727_ok]
  decide +kernel
def t203286 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t203286_ok : checkTreeNode 11 72 13 [2,7,1,12,4,0,5,6,0,3] [] [] t203286 = true := by
  decide +kernel
def t203285 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203285_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,5,6,0,3] [12] [] t203285 = true := by
  decide +kernel
def t203284 : CertTree := (.conflictDup 4 7 7 9)
theorem t203284_ok : checkTreeNode 11 72 13 [2,6,1,0,4,12,5,11,10,3] [] [] t203284 = true := by
  decide +kernel
def t203283 : CertTree := (.conflictDup 2 4 8 10)
theorem t203283_ok : checkTreeNode 11 72 13 [2,6,1,12,4,0,5,11,10,3] [] [] t203283 = true := by
  decide +kernel
def t203282 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203282_ok : checkTreeNode 11 72 13 [2,6,1,0,4,0,5,11,10,3] [12] [] t203282 = true := by
  decide +kernel
def t203281 : CertTree := (.advance 8 10 t217724)
theorem t203281_ok : checkTreeNode 11 72 13 [2,6,1,0,4,11,5,12,10,3] [] [] t203281 = true := by
  dsimp only [t203281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217724_ok]
  decide +kernel
def t203280 : CertTree := (.conflictDup 2 4 8 10)
theorem t203280_ok : checkTreeNode 11 72 13 [2,6,1,12,4,11,5,0,10,3] [] [] t203280 = true := by
  decide +kernel
def t203279 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t203279_ok : checkTreeNode 11 72 13 [2,6,1,0,4,11,5,0,10,3] [12] [] t203279 = true := by
  decide +kernel
def t203278 : CertTree := (.conflictDup 4 7 7 9)
theorem t203278_ok : checkTreeNode 11 72 13 [2,6,1,0,4,12,5,10,11,3] [] [] t203278 = true := by
  decide +kernel
def t203277 : CertTree := (.conflictDup 0 4 7 9)
theorem t203277_ok : checkTreeNode 11 72 13 [2,6,1,12,4,0,5,10,11,3] [] [] t203277 = true := by
  decide +kernel
def t203276 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203276_ok : checkTreeNode 11 72 13 [2,6,1,0,4,0,5,10,11,3] [12] [] t203276 = true := by
  decide +kernel
def t203275 : CertTree := (.conflictDup 5 7 8 10)
theorem t203275_ok : checkTreeNode 11 72 13 [2,6,1,0,4,10,5,11,12,3] [] [] t203275 = true := by
  decide +kernel
def t203274 : CertTree := (.conflictDup 3 5 6 8)
theorem t203274_ok : checkTreeNode 11 72 13 [2,6,1,12,4,10,5,11,0,3] [] [] t203274 = true := by
  decide +kernel
def t203273 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203273_ok : checkTreeNode 11 72 13 [2,6,1,0,4,10,5,11,0,3] [12] [] t203273 = true := by
  decide +kernel
def t177200 : CertTree := (.branch false t203298 [(3,t203299),(5,t203300),(8,t203301)])
theorem t177200_ok : checkTreeNode 11 72 12 [2,7,1,0,4,0,6,5,0,3] [] [] t177200 = true := by
  dsimp only [t177200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203298_ok,t203299_ok,t203300_ok,t203301_ok]
  decide +kernel
def t177199 : CertTree := (.branch false t203295 [(3,t203296),(5,t203297)])
theorem t177199_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,11,5,10,3] [] [] t177199 = true := by
  dsimp only [t177199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203295_ok,t203296_ok,t203297_ok]
  decide +kernel
def t177198 : CertTree := (.conflictDup 4 6 7 9)
theorem t177198_ok : checkTreeNode 11 72 12 [2,6,1,0,4,11,0,5,10,3] [] [] t177198 = true := by
  decide +kernel
def t177197 : CertTree := (.conflictDup 1 4 7 10)
theorem t177197_ok : checkTreeNode 11 72 12 [2,6,1,11,4,0,0,5,10,3] [] [] t177197 = true := by
  decide +kernel
def t177196 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t177196_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,0,5,10,3] [11] [] t177196 = true := by
  decide +kernel
def t177195 : CertTree := (.branch false t203292 [(3,t203293),(5,t203294)])
theorem t177195_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,10,5,11,3] [] [] t177195 = true := by
  dsimp only [t177195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203292_ok,t203293_ok,t203294_ok]
  decide +kernel
def t177194 : CertTree := (.conflictDup 4 6 6 8)
theorem t177194_ok : checkTreeNode 11 72 12 [2,6,1,0,4,11,10,5,0,3] [] [] t177194 = true := by
  decide +kernel
def t177193 : CertTree := (.conflictDup 3 5 6 8)
theorem t177193_ok : checkTreeNode 11 72 12 [2,6,1,11,4,0,10,5,0,3] [] [] t177193 = true := by
  decide +kernel
def t177192 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177192_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,10,5,0,3] [11] [] t177192 = true := by
  decide +kernel
def t177191 : CertTree := (.conflictDup 4 6 8 10)
theorem t177191_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,0,5,11,3] [] [] t177191 = true := by
  decide +kernel
def t177190 : CertTree := (.branch false t203289 [(3,t203290),(8,t203291)])
theorem t177190_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,11,5,0,3] [] [] t177190 = true := by
  dsimp only [t177190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203289_ok,t203290_ok,t203291_ok]
  decide +kernel
def t177189 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177189_ok : checkTreeNode 11 72 12 [2,6,1,11,4,10,0,5,0,3] [] [] t177189 = true := by
  decide +kernel
def t177188 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177188_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,0,5,0,3] [11] [] t177188 = true := by
  decide +kernel
def t177187 : CertTree := (.branch false t203285 [(3,t203286),(5,t203287),(8,t203288)])
theorem t177187_ok : checkTreeNode 11 72 12 [2,7,1,0,4,0,5,6,0,3] [] [] t177187 = true := by
  dsimp only [t177187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203285_ok,t203286_ok,t203287_ok,t203288_ok]
  decide +kernel
def t177186 : CertTree := (.branch false t203282 [(3,t203283),(5,t203284)])
theorem t177186_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,5,11,10,3] [] [] t177186 = true := by
  dsimp only [t177186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203282_ok,t203283_ok,t203284_ok]
  decide +kernel
def t177185 : CertTree := (.branch false t203279 [(3,t203280),(7,t203281)])
theorem t177185_ok : checkTreeNode 11 72 12 [2,6,1,0,4,11,5,0,10,3] [] [] t177185 = true := by
  dsimp only [t177185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203279_ok,t203280_ok,t203281_ok]
  decide +kernel
def t177184 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t177184_ok : checkTreeNode 11 72 12 [2,6,1,11,4,0,5,0,10,3] [] [] t177184 = true := by
  decide +kernel
def t177183 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t177183_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,5,0,10,3] [11] [] t177183 = true := by
  decide +kernel
def t177182 : CertTree := (.branch false t203276 [(3,t203277),(5,t203278)])
theorem t177182_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,5,10,11,3] [] [] t177182 = true := by
  dsimp only [t177182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203276_ok,t203277_ok,t203278_ok]
  decide +kernel
def t177181 : CertTree := (.conflictDup 4 6 6 8)
theorem t177181_ok : checkTreeNode 11 72 12 [2,6,1,0,4,11,5,10,0,3] [] [] t177181 = true := by
  decide +kernel
def t177180 : CertTree := (.conflictDup 3 5 6 8)
theorem t177180_ok : checkTreeNode 11 72 12 [2,6,1,11,4,0,5,10,0,3] [] [] t177180 = true := by
  decide +kernel
def t177179 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177179_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,5,10,0,3] [11] [] t177179 = true := by
  decide +kernel
def t177178 : CertTree := (.conflictDup 4 6 8 10)
theorem t177178_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,5,0,11,3] [] [] t177178 = true := by
  decide +kernel
def t177177 : CertTree := (.branch false t203273 [(3,t203274),(8,t203275)])
theorem t177177_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,5,11,0,3] [] [] t177177 = true := by
  dsimp only [t177177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203273_ok,t203274_ok,t203275_ok]
  decide +kernel
def t177176 : CertTree := (.conflictDup 3 5 5 7)
theorem t177176_ok : checkTreeNode 11 72 12 [2,6,1,11,4,10,5,0,0,3] [] [] t177176 = true := by
  decide +kernel
def t177175 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t177175_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,5,0,0,3] [11] [] t177175 = true := by
  decide +kernel
def t142780 : CertTree := (.advance 6 8 t177200)
theorem t142780_ok : checkTreeNode 11 72 11 [2,7,1,0,4,0,6,5,0,3] [] [] t142780 = true := by
  dsimp only [t142780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177200_ok]
  decide +kernel
def t142779 : CertTree := (.branch false t177196 [(3,t177197),(5,t177198),(6,t177199)])
theorem t142779_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,0,5,10,3] [] [] t142779 = true := by
  dsimp only [t142779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177196_ok,t177197_ok,t177198_ok,t177199_ok]
  decide +kernel
def t142778 : CertTree := (.branch false t177192 [(3,t177193),(5,t177194),(8,t177195)])
theorem t142778_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,10,5,0,3] [] [] t142778 = true := by
  dsimp only [t142778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177192_ok,t177193_ok,t177194_ok,t177195_ok]
  decide +kernel
def t142777 : CertTree := (.branch false t177188 [(3,t177189),(6,t177190),(8,t177191)])
theorem t142777_ok : checkTreeNode 11 72 11 [2,6,1,0,4,10,0,5,0,3] [] [] t142777 = true := by
  dsimp only [t142777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177188_ok,t177189_ok,t177190_ok,t177191_ok]
  decide +kernel
def t142776 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t142776_ok : checkTreeNode 11 72 11 [2,6,1,10,4,0,0,5,0,3] [] [] t142776 = true := by
  decide +kernel
def t142775 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142775_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,0,5,0,3] [10] [] t142775 = true := by
  decide +kernel
def t142774 : CertTree := (.advance 6 8 t177187)
theorem t142774_ok : checkTreeNode 11 72 11 [2,7,1,0,4,0,5,6,0,3] [] [] t142774 = true := by
  dsimp only [t142774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177187_ok]
  decide +kernel
def t142773 : CertTree := (.branch false t177183 [(3,t177184),(5,t177185),(7,t177186)])
theorem t142773_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,5,0,10,3] [] [] t142773 = true := by
  dsimp only [t142773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177183_ok,t177184_ok,t177185_ok,t177186_ok]
  decide +kernel
def t142772 : CertTree := (.branch false t177179 [(3,t177180),(5,t177181),(8,t177182)])
theorem t142772_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,5,10,0,3] [] [] t142772 = true := by
  dsimp only [t142772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177179_ok,t177180_ok,t177181_ok,t177182_ok]
  decide +kernel
def t142771 : CertTree := (.branch false t177175 [(3,t177176),(7,t177177),(8,t177178)])
theorem t142771_ok : checkTreeNode 11 72 11 [2,6,1,0,4,10,5,0,0,3] [] [] t142771 = true := by
  dsimp only [t142771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177175_ok,t177176_ok,t177177_ok,t177178_ok]
  decide +kernel
def t142770 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t142770_ok : checkTreeNode 11 72 11 [2,6,1,10,4,0,5,0,0,3] [] [] t142770 = true := by
  decide +kernel
def t142769 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t142769_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,5,0,0,3] [10] [] t142769 = true := by
  decide +kernel
def t103344 : CertTree := (.conflictDup 4 7 7 10)
theorem t103344_ok : checkTreeNode 11 72 10 [2,0,1,0,4,7,6,9,5,3] [] [] t103344 = true := by
  decide +kernel
def t103343 : CertTree := (.conflictDup 3 5 5 7)
theorem t103343_ok : checkTreeNode 11 72 10 [2,0,1,9,4,7,6,0,5,3] [] [] t103343 = true := by
  decide +kernel
def t103342 : CertTree := (.conflictDup 0 2 4 6)
theorem t103342_ok : checkTreeNode 11 72 10 [2,9,1,0,4,7,6,0,5,3] [] [] t103342 = true := by
  decide +kernel
def t103341 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103341_ok : checkTreeNode 11 72 10 [2,0,1,0,4,7,6,0,5,3] [9] [] t103341 = true := by
  decide +kernel
def t103340 : CertTree := (.conflictDup 5 7 7 10)
theorem t103340_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,9,7,5,3] [] [] t103340 = true := by
  decide +kernel
def t103339 : CertTree := (.conflictDup 2 4 4 6)
theorem t103339_ok : checkTreeNode 11 72 10 [2,0,1,9,4,6,0,7,5,3] [] [] t103339 = true := by
  decide +kernel
def t103338 : CertTree := (.conflictDup 0 3 7 9)
theorem t103338_ok : checkTreeNode 11 72 10 [2,9,1,0,4,6,0,7,5,3] [] [] t103338 = true := by
  decide +kernel
def t103337 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103337_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,0,7,5,3] [9] [] t103337 = true := by
  decide +kernel
def t103336 : CertTree := (.conflictDup 4 7 7 10)
theorem t103336_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,7,9,5,3] [] [] t103336 = true := by
  decide +kernel
def t103335 : CertTree := (.conflictDup 3 5 5 7)
theorem t103335_ok : checkTreeNode 11 72 10 [2,0,1,9,4,6,7,0,5,3] [] [] t103335 = true := by
  decide +kernel
def t103334 : CertTree := (.conflictDup 1 3 4 6)
theorem t103334_ok : checkTreeNode 11 72 10 [2,9,1,0,4,6,7,0,5,3] [] [] t103334 = true := by
  decide +kernel
def t103333 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103333_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,7,0,5,3] [9] [] t103333 = true := by
  decide +kernel
def t103332 : CertTree := (.advance 0 3 t142780)
theorem t103332_ok : checkTreeNode 11 72 10 [2,7,1,0,4,0,6,5,0,3] [] [] t103332 = true := by
  dsimp only [t103332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142780_ok]
  decide +kernel
def t103331 : CertTree := (.branch false t142775 [(3,t142776),(5,t142777),(6,t142778),(8,t142779)])
theorem t103331_ok : checkTreeNode 11 72 10 [2,6,1,0,4,0,0,5,0,3] [] [] t103331 = true := by
  dsimp only [t103331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142775_ok,t142776_ok,t142777_ok,t142778_ok,t142779_ok]
  decide +kernel
def t103330 : CertTree := (.advance 0 3 t142774)
theorem t103330_ok : checkTreeNode 11 72 10 [2,7,1,0,4,0,5,6,0,3] [] [] t103330 = true := by
  dsimp only [t103330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142774_ok]
  decide +kernel
def t103329 : CertTree := (.branch false t142769 [(3,t142770),(5,t142771),(7,t142772),(8,t142773)])
theorem t103329_ok : checkTreeNode 11 72 10 [2,6,1,0,4,0,5,0,0,3] [] [] t103329 = true := by
  dsimp only [t103329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142769_ok,t142770_ok,t142771_ok,t142772_ok,t142773_ok]
  decide +kernel
def t64154 : CertTree := (.branch false t103341 [(1,t103342),(3,t103343),(7,t103344)])
theorem t64154_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,6,0,5,3] [] [] t64154 = true := by
  dsimp only [t64154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103341_ok,t103342_ok,t103343_ok,t103344_ok]
  decide +kernel
def t64153 : CertTree := (.branch false t103337 [(1,t103338),(3,t103339),(6,t103340)])
theorem t64153_ok : checkTreeNode 11 72 9 [2,0,1,0,4,6,0,7,5,3] [] [] t64153 = true := by
  dsimp only [t64153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103337_ok,t103338_ok,t103339_ok,t103340_ok]
  decide +kernel
def t64152 : CertTree := (.branch false t103333 [(1,t103334),(3,t103335),(7,t103336)])
theorem t64152_ok : checkTreeNode 11 72 9 [2,0,1,0,4,6,7,0,5,3] [] [] t64152 = true := by
  dsimp only [t64152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103333_ok,t103334_ok,t103335_ok,t103336_ok]
  decide +kernel
def t64151 : CertTree := (.advance 0 2 t103332)
theorem t64151_ok : checkTreeNode 11 72 9 [2,7,1,0,4,0,6,5,0,3] [] [] t64151 = true := by
  dsimp only [t64151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103332_ok]
  decide +kernel
def t64150 : CertTree := (.advance 0 3 t103331)
theorem t64150_ok : checkTreeNode 11 72 9 [2,6,1,0,4,0,0,5,0,3] [] [] t64150 = true := by
  dsimp only [t64150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103331_ok]
  decide +kernel
def t64149 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t64149_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,5,8,6,3] [] [] t64149 = true := by
  decide +kernel
def t64148 : CertTree := (.conflictDup 2 4 8 10)
theorem t64148_ok : checkTreeNode 11 72 9 [2,0,1,8,4,7,5,0,6,3] [] [] t64148 = true := by
  decide +kernel
def t64147 : CertTree := (.conflictDup 1 3 8 10)
theorem t64147_ok : checkTreeNode 11 72 9 [2,8,1,0,4,7,5,0,6,3] [] [] t64147 = true := by
  decide +kernel
def t64146 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64146_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,5,0,6,3] [8] [] t64146 = true := by
  decide +kernel
def t64145 : CertTree := (.advance 0 2 t103330)
theorem t64145_ok : checkTreeNode 11 72 9 [2,7,1,0,4,0,5,6,0,3] [] [] t64145 = true := by
  dsimp only [t64145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103330_ok]
  decide +kernel
def t64144 : CertTree := (.advance 0 3 t103329)
theorem t64144_ok : checkTreeNode 11 72 9 [2,6,1,0,4,0,5,0,0,3] [] [] t64144 = true := by
  dsimp only [t64144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103329_ok]
  decide +kernel
def t64143 : CertTree := (.conflictDup 5 7 7 9)
theorem t64143_ok : checkTreeNode 11 72 9 [2,0,1,0,4,5,8,6,7,3] [] [] t64143 = true := by
  decide +kernel
def t64142 : CertTree := (.conflictDup 2 5 7 9)
theorem t64142_ok : checkTreeNode 11 72 9 [2,0,1,8,4,5,0,6,7,3] [] [] t64142 = true := by
  decide +kernel
def t64141 : CertTree := (.conflictDup 0 2 8 10)
theorem t64141_ok : checkTreeNode 11 72 9 [2,8,1,0,4,5,0,6,7,3] [] [] t64141 = true := by
  decide +kernel
def t64140 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64140_ok : checkTreeNode 11 72 9 [2,0,1,0,4,5,0,6,7,3] [8] [] t64140 = true := by
  decide +kernel
def t64139 : CertTree := (.conflictDup 4 7 7 9)
theorem t64139_ok : checkTreeNode 11 72 9 [2,0,1,0,4,5,6,8,7,3] [] [] t64139 = true := by
  decide +kernel
def t64138 : CertTree := (.conflictDup 2 4 4 6)
theorem t64138_ok : checkTreeNode 11 72 9 [2,0,1,8,4,5,6,0,7,3] [] [] t64138 = true := by
  decide +kernel
def t64137 : CertTree := (.conflictDup 0 2 8 10)
theorem t64137_ok : checkTreeNode 11 72 9 [2,8,1,0,4,5,6,0,7,3] [] [] t64137 = true := by
  decide +kernel
def t64136 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64136_ok : checkTreeNode 11 72 9 [2,0,1,0,4,5,6,0,7,3] [8] [] t64136 = true := by
  decide +kernel
def t33077 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t33077_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,7,6,5,3] [] [] t33077 = true := by
  decide +kernel
def t33076 : CertTree := (.conflictDup 4 6 7 9)
theorem t33076_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,0,6,5,3] [] [] t33076 = true := by
  decide +kernel
def t33075 : CertTree := (.conflictDup 2 4 8 10)
theorem t33075_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,0,6,5,3] [] [] t33075 = true := by
  decide +kernel
def t33074 : CertTree := (.conflictDup 1 3 8 10)
theorem t33074_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,0,6,5,3] [] [] t33074 = true := by
  decide +kernel
def t33073 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33073_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,0,6,5,3] [7] [] t33073 = true := by
  decide +kernel
def t33072 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t33072_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,6,7,5,3] [] [] t33072 = true := by
  decide +kernel
def t33071 : CertTree := (.advance 8 10 t64154)
theorem t33071_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,6,0,5,3] [] [] t33071 = true := by
  dsimp only [t33071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64154_ok]
  decide +kernel
def t33070 : CertTree := (.conflictDup 2 4 8 10)
theorem t33070_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,6,0,5,3] [] [] t33070 = true := by
  decide +kernel
def t33069 : CertTree := (.conflictDup 1 3 8 10)
theorem t33069_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,6,0,5,3] [] [] t33069 = true := by
  decide +kernel
def t33068 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33068_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,6,0,5,3] [7] [] t33068 = true := by
  decide +kernel
def t33067 : CertTree := (.advance 8 10 t64153)
theorem t33067_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,7,5,3] [] [] t33067 = true := by
  dsimp only [t33067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64153_ok]
  decide +kernel
def t33066 : CertTree := (.advance 8 10 t64152)
theorem t33066_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,7,0,5,3] [] [] t33066 = true := by
  dsimp only [t33066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64152_ok]
  decide +kernel
def t33065 : CertTree := (.conflictDup 2 4 8 10)
theorem t33065_ok : checkTreeNode 11 72 8 [2,0,1,7,4,6,0,0,5,3] [] [] t33065 = true := by
  decide +kernel
def t33064 : CertTree := (.conflictDup 1 3 8 10)
theorem t33064_ok : checkTreeNode 11 72 8 [2,7,1,0,4,6,0,0,5,3] [] [] t33064 = true := by
  decide +kernel
def t33063 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33063_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,0,5,3] [7] [] t33063 = true := by
  decide +kernel
def t33062 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t33062_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,7,5,6,3] [] [] t33062 = true := by
  decide +kernel
def t33061 : CertTree := (.conflictDup 4 6 7 9)
theorem t33061_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,0,5,6,3] [] [] t33061 = true := by
  decide +kernel
def t33060 : CertTree := (.conflictDup 3 5 7 9)
theorem t33060_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,0,5,6,3] [] [] t33060 = true := by
  decide +kernel
def t33059 : CertTree := (.conflictDup 0 2 8 10)
theorem t33059_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,0,5,6,3] [] [] t33059 = true := by
  decide +kernel
def t33058 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33058_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,0,5,6,3] [7] [] t33058 = true := by
  decide +kernel
def t33057 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t33057_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,6,5,7,3] [] [] t33057 = true := by
  decide +kernel
def t33056 : CertTree := (.conflictDup 4 6 6 8)
theorem t33056_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,6,5,0,3] [] [] t33056 = true := by
  decide +kernel
def t33055 : CertTree := (.conflictDup 3 5 6 8)
theorem t33055_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,6,5,0,3] [] [] t33055 = true := by
  decide +kernel
def t33054 : CertTree := (.advance 1 3 t64151)
theorem t33054_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,6,5,0,3] [] [] t33054 = true := by
  dsimp only [t33054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64151_ok]
  decide +kernel
def t33053 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t33053_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,6,5,0,3] [7] [] t33053 = true := by
  decide +kernel
def t33052 : CertTree := (.conflictDup 4 6 8 10)
theorem t33052_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,5,7,3] [] [] t33052 = true := by
  decide +kernel
def t33051 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t33051_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,7,5,0,3] [] [] t33051 = true := by
  decide +kernel
def t33050 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33050_ok : checkTreeNode 11 72 8 [2,0,1,7,4,6,0,5,0,3] [] [] t33050 = true := by
  decide +kernel
def t33049 : CertTree := (.conflictDup 0 3 4 6)
theorem t33049_ok : checkTreeNode 11 72 8 [2,7,1,0,4,6,0,5,0,3] [] [] t33049 = true := by
  decide +kernel
def t33048 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33048_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,5,0,3] [7] [] t33048 = true := by
  decide +kernel
def t33047 : CertTree := (.advance 0 2 t64150)
theorem t33047_ok : checkTreeNode 11 72 8 [2,6,1,0,4,0,0,5,0,3] [] [] t33047 = true := by
  dsimp only [t33047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64150_ok]
  decide +kernel
def t33046 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t33046_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,5,7,6,3] [] [] t33046 = true := by
  decide +kernel
def t33045 : CertTree := (.branch false t64146 [(1,t64147),(3,t64148),(7,t64149)])
theorem t33045_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,5,0,6,3] [] [] t33045 = true := by
  dsimp only [t33045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64146_ok,t64147_ok,t64148_ok,t64149_ok]
  decide +kernel
def t33044 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33044_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,5,0,6,3] [] [] t33044 = true := by
  decide +kernel
def t33043 : CertTree := (.conflictDup 0 2 8 10)
theorem t33043_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,5,0,6,3] [] [] t33043 = true := by
  decide +kernel
def t33042 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33042_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,5,0,6,3] [7] [] t33042 = true := by
  decide +kernel
def t33041 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t33041_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,5,6,7,3] [] [] t33041 = true := by
  decide +kernel
def t33040 : CertTree := (.conflictDup 4 6 6 8)
theorem t33040_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,5,6,0,3] [] [] t33040 = true := by
  decide +kernel
def t33039 : CertTree := (.conflictDup 3 5 6 8)
theorem t33039_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,5,6,0,3] [] [] t33039 = true := by
  decide +kernel
def t33038 : CertTree := (.advance 1 3 t64145)
theorem t33038_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,5,6,0,3] [] [] t33038 = true := by
  dsimp only [t33038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64145_ok]
  decide +kernel
def t33037 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t33037_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,5,6,0,3] [7] [] t33037 = true := by
  decide +kernel
def t33036 : CertTree := (.conflictDup 4 6 8 10)
theorem t33036_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,5,0,7,3] [] [] t33036 = true := by
  decide +kernel
def t33035 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t33035_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,5,7,0,3] [] [] t33035 = true := by
  decide +kernel
def t33034 : CertTree := (.conflictDup 3 5 5 7)
theorem t33034_ok : checkTreeNode 11 72 8 [2,0,1,7,4,6,5,0,0,3] [] [] t33034 = true := by
  decide +kernel
def t33033 : CertTree := (.conflictDup 0 3 4 6)
theorem t33033_ok : checkTreeNode 11 72 8 [2,7,1,0,4,6,5,0,0,3] [] [] t33033 = true := by
  decide +kernel
def t33032 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t33032_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,5,0,0,3] [7] [] t33032 = true := by
  decide +kernel
def t33031 : CertTree := (.advance 0 2 t64144)
theorem t33031_ok : checkTreeNode 11 72 8 [2,6,1,0,4,0,5,0,0,3] [] [] t33031 = true := by
  dsimp only [t33031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64144_ok]
  decide +kernel
def t33030 : CertTree := (.branch false t64140 [(1,t64141),(3,t64142),(6,t64143)])
theorem t33030_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,0,6,7,3] [] [] t33030 = true := by
  dsimp only [t33030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64140_ok,t64141_ok,t64142_ok,t64143_ok]
  decide +kernel
def t33029 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t33029_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,7,6,0,3] [] [] t33029 = true := by
  decide +kernel
def t33028 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33028_ok : checkTreeNode 11 72 8 [2,0,1,7,4,5,0,6,0,3] [] [] t33028 = true := by
  decide +kernel
def t33027 : CertTree := (.conflictDup 0 2 4 6)
theorem t33027_ok : checkTreeNode 11 72 8 [2,7,1,0,4,5,0,6,0,3] [] [] t33027 = true := by
  decide +kernel
def t33026 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33026_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,0,6,0,3] [7] [] t33026 = true := by
  decide +kernel
def t33025 : CertTree := (.branch false t64136 [(1,t64137),(3,t64138),(7,t64139)])
theorem t33025_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,6,0,7,3] [] [] t33025 = true := by
  dsimp only [t33025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64136_ok,t64137_ok,t64138_ok,t64139_ok]
  decide +kernel
def t33024 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t33024_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,6,7,0,3] [] [] t33024 = true := by
  decide +kernel
def t33023 : CertTree := (.conflictDup 3 5 5 7)
theorem t33023_ok : checkTreeNode 11 72 8 [2,0,1,7,4,5,6,0,0,3] [] [] t33023 = true := by
  decide +kernel
def t33022 : CertTree := (.conflictDup 0 2 4 6)
theorem t33022_ok : checkTreeNode 11 72 8 [2,7,1,0,4,5,6,0,0,3] [] [] t33022 = true := by
  decide +kernel
def t33021 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t33021_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,6,0,0,3] [7] [] t33021 = true := by
  decide +kernel
def t14265 : CertTree := (.branch false t33073 [(1,t33074),(3,t33075),(5,t33076),(6,t33077)])
theorem t14265_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,6,5,3] [] [] t14265 = true := by
  dsimp only [t14265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33073_ok,t33074_ok,t33075_ok,t33076_ok,t33077_ok]
  decide +kernel
def t14264 : CertTree := (.branch false t33068 [(1,t33069),(3,t33070),(5,t33071),(7,t33072)])
theorem t14264_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,6,0,5,3] [] [] t14264 = true := by
  dsimp only [t14264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33068_ok,t33069_ok,t33070_ok,t33071_ok,t33072_ok]
  decide +kernel
def t14263 : CertTree := (.branch false t33063 [(1,t33064),(3,t33065),(6,t33066),(7,t33067)])
theorem t14263_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,0,0,5,3] [] [] t14263 = true := by
  dsimp only [t14263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33063_ok,t33064_ok,t33065_ok,t33066_ok,t33067_ok]
  decide +kernel
def t14262 : CertTree := (.dual 10000 [(156,p 0x5554c831439881cc3162882),(1094,p 0x555447314318818c3162882),(312,p 0x2a79a318a),(313,p 0x39ce)] [])
theorem t14262_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,0,0,5,3] [] [] t14262 = true := by
  decide +kernel
def t14261 : CertTree := (.conflictDup 0 2 8 10)
theorem t14261_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,0,0,5,3] [] [] t14261 = true := by
  decide +kernel
def t14260 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14260_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,0,5,3] [6] [] t14260 = true := by
  decide +kernel
def t14259 : CertTree := (.branch false t33058 [(1,t33059),(3,t33060),(5,t33061),(6,t33062)])
theorem t14259_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,5,6,3] [] [] t14259 = true := by
  dsimp only [t14259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33058_ok,t33059_ok,t33060_ok,t33061_ok,t33062_ok]
  decide +kernel
def t14258 : CertTree := (.branch false t33053 [(1,t33054),(3,t33055),(5,t33056),(8,t33057)])
theorem t14258_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,6,5,0,3] [] [] t14258 = true := by
  dsimp only [t14258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33053_ok,t33054_ok,t33055_ok,t33056_ok,t33057_ok]
  decide +kernel
def t14257 : CertTree := (.branch false t33048 [(1,t33049),(3,t33050),(6,t33051),(8,t33052)])
theorem t14257_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,0,5,0,3] [] [] t14257 = true := by
  dsimp only [t14257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33048_ok,t33049_ok,t33050_ok,t33051_ok,t33052_ok]
  decide +kernel
def t14256 : CertTree := (.dual 40 [(2,p 0xa949415548314398818c3162882),(3,p 0xa9494153c7314318818c3162882),(6,p 0x4a52)] [])
theorem t14256_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,0,5,0,3] [] [] t14256 = true := by
  decide +kernel
def t14255 : CertTree := (.advance 1 3 t33047)
theorem t14255_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,0,5,0,3] [] [] t14255 = true := by
  dsimp only [t14255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33047_ok]
  decide +kernel
def t14254 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14254_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,5,0,3] [6] [] t14254 = true := by
  decide +kernel
def t14253 : CertTree := (.branch false t33042 [(1,t33043),(3,t33044),(5,t33045),(7,t33046)])
theorem t14253_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,5,0,6,3] [] [] t14253 = true := by
  dsimp only [t14253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33042_ok,t33043_ok,t33044_ok,t33045_ok,t33046_ok]
  decide +kernel
def t14252 : CertTree := (.branch false t33037 [(1,t33038),(3,t33039),(5,t33040),(8,t33041)])
theorem t14252_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,5,6,0,3] [] [] t14252 = true := by
  dsimp only [t14252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33037_ok,t33038_ok,t33039_ok,t33040_ok,t33041_ok]
  decide +kernel
def t14251 : CertTree := (.branch false t33032 [(1,t33033),(3,t33034),(7,t33035),(8,t33036)])
theorem t14251_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,5,0,0,3] [] [] t14251 = true := by
  dsimp only [t14251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33032_ok,t33033_ok,t33034_ok,t33035_ok,t33036_ok]
  decide +kernel
def t14250 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(2,p 0x4a52)] [])
theorem t14250_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,5,0,0,3] [] [] t14250 = true := by
  decide +kernel
def t14249 : CertTree := (.advance 1 3 t33031)
theorem t14249_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,5,0,0,3] [] [] t14249 = true := by
  dsimp only [t14249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33031_ok]
  decide +kernel
def t14248 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14248_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,5,0,0,3] [6] [] t14248 = true := by
  decide +kernel
def t14247 : CertTree := (.conflictDup 4 6 8 10)
theorem t14247_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,0,6,3] [] [] t14247 = true := by
  decide +kernel
def t14246 : CertTree := (.branch false t33026 [(1,t33027),(3,t33028),(6,t33029),(8,t33030)])
theorem t14246_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,6,0,3] [] [] t14246 = true := by
  dsimp only [t14246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33026_ok,t33027_ok,t33028_ok,t33029_ok,t33030_ok]
  decide +kernel
def t14245 : CertTree := (.branch false t33021 [(1,t33022),(3,t33023),(7,t33024),(8,t33025)])
theorem t14245_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,6,0,0,3] [] [] t14245 = true := by
  dsimp only [t14245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33021_ok,t33022_ok,t33023_ok,t33024_ok,t33025_ok]
  decide +kernel
def t14244 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t14244_ok : checkTreeNode 11 72 7 [2,0,1,6,4,5,0,0,0,3] [] [] t14244 = true := by
  decide +kernel
def t14243 : CertTree := (.conflictDup 0 3 4 6)
theorem t14243_ok : checkTreeNode 11 72 7 [2,6,1,0,4,5,0,0,0,3] [] [] t14243 = true := by
  decide +kernel
def t14242 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t14242_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,0,0,3] [6] [] t14242 = true := by
  decide +kernel
def t4681 : CertTree := (.branch false t14260 [(1,t14261),(3,t14262),(5,t14263),(6,t14264),(7,t14265)])
theorem t4681_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,0,5,3] [] [] t4681 = true := by
  dsimp only [t4681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14260_ok,t14261_ok,t14262_ok,t14263_ok,t14264_ok,t14265_ok]
  decide +kernel
def t4680 : CertTree := (.branch false t14254 [(1,t14255),(3,t14256),(5,t14257),(6,t14258),(8,t14259)])
theorem t4680_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,5,0,3] [] [] t4680 = true := by
  dsimp only [t4680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14254_ok,t14255_ok,t14256_ok,t14257_ok,t14258_ok,t14259_ok]
  decide +kernel
def t4679 : CertTree := (.branch false t14248 [(1,t14249),(3,t14250),(5,t14251),(7,t14252),(8,t14253)])
theorem t4679_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,5,0,0,3] [] [] t4679 = true := by
  dsimp only [t4679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14248_ok,t14249_ok,t14250_ok,t14251_ok,t14252_ok,t14253_ok]
  decide +kernel
def t4678 : CertTree := (.branch false t14242 [(1,t14243),(3,t14244),(6,t14245),(7,t14246),(8,t14247)])
theorem t4678_ok : checkTreeNode 11 72 6 [2,0,1,0,4,5,0,0,0,3] [] [] t4678 = true := by
  dsimp only [t4678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14242_ok,t14243_ok,t14244_ok,t14245_ok,t14246_ok,t14247_ok]
  decide +kernel
def t4677 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t4677_ok : checkTreeNode 11 72 6 [2,0,1,5,4,0,0,0,0,3] [] [] t4677 = true := by
  decide +kernel
def t4676 : CertTree := (.dual 8 [(1,p 0x155513c731458a41852082902),(4,p 0x2689e318c)] [])
theorem t4676_ok : checkTreeNode 11 72 6 [2,5,1,0,4,0,0,0,0,3] [] [] t4676 = true := by
  decide +kernel
def t4675 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t4675_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,0,0,3] [5] [] t4675 = true := by
  decide +kernel
def t1179 : CertTree := (.branch false t4675 [(1,t4676),(3,t4677),(5,t4678),(6,t4679),(7,t4680),(8,t4681)])
theorem t1179_ok : checkTreeNode 11 72 5 [2,0,1,0,4,0,0,0,0,3] [] [] t1179 = true := by
  dsimp only [t1179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4675_ok,t4676_ok,t4677_ok,t4678_ok,t4679_ok,t4680_ok,t4681_ok]
  decide +kernel
end Pure11L72
