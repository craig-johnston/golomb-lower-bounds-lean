import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211227 : CertTree := (.conflictDup 3 5 8 11)
theorem t211227_ok : checkTreeNode 12 85 20 [1,9,3,19,4,11,6,8,16,2,5] [] [] t211227 = true := by
  decide +kernel
def t211226 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211226_ok : checkTreeNode 12 85 20 [1,9,3,0,4,11,6,8,16,2,5] [19] [] t211226 = true := by
  decide +kernel
def t211147 : CertTree := (.branch false t211226 [(3,t211227)])
theorem t211147_ok : checkTreeNode 12 85 19 [1,9,3,0,4,11,6,8,16,2,5] [] [] t211147 = true := by
  dsimp only [t211147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211226_ok,t211227_ok]
  decide +kernel
def t210968 : CertTree := (.advance 8 10 t211147)
theorem t210968_ok : checkTreeNode 12 85 18 [1,9,3,0,4,11,6,8,16,2,5] [] [] t210968 = true := by
  dsimp only [t210968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211147_ok]
  decide +kernel
def t210356 : CertTree := (.conflictDup 4 7 8 11)
theorem t210356_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,8,6,16,2,5] [] [] t210356 = true := by
  decide +kernel
def t210355 : CertTree := (.conflictDup 2 4 5 7)
theorem t210355_ok : checkTreeNode 12 85 17 [1,9,3,16,4,11,8,6,0,2,5] [] [] t210355 = true := by
  decide +kernel
def t210354 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210354_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,8,6,0,2,5] [16] [] t210354 = true := by
  decide +kernel
def t210353 : CertTree := (.conflictDup 5 8 8 11)
theorem t210353_ok : checkTreeNode 12 85 17 [1,10,3,0,4,8,9,6,16,2,5] [] [] t210353 = true := by
  decide +kernel
def t210352 : CertTree := (.conflictDup 2 5 5 8)
theorem t210352_ok : checkTreeNode 12 85 17 [1,10,3,16,4,8,9,6,0,2,5] [] [] t210352 = true := by
  decide +kernel
def t210351 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210351_ok : checkTreeNode 12 85 17 [1,10,3,0,4,8,9,6,0,2,5] [16] [] t210351 = true := by
  decide +kernel
def t210350 : CertTree := (.advance 5 7 t210968)
theorem t210350_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,6,8,16,2,5] [] [] t210350 = true := by
  dsimp only [t210350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210968_ok]
  decide +kernel
def t210349 : CertTree := (.conflictDup 0 4 4 8)
theorem t210349_ok : checkTreeNode 12 85 17 [1,9,3,16,4,11,6,8,0,2,5] [] [] t210349 = true := by
  decide +kernel
def t210348 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210348_ok : checkTreeNode 12 85 17 [1,9,3,0,4,11,6,8,0,2,5] [16] [] t210348 = true := by
  decide +kernel
def t208738 : CertTree := (.branch false t210354 [(3,t210355),(8,t210356)])
theorem t208738_ok : checkTreeNode 12 85 16 [1,9,3,0,4,11,8,6,0,2,5] [] [] t208738 = true := by
  dsimp only [t208738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210354_ok,t210355_ok,t210356_ok]
  decide +kernel
def t208737 : CertTree := (.branch false t210351 [(3,t210352),(8,t210353)])
theorem t208737_ok : checkTreeNode 12 85 16 [1,10,3,0,4,8,9,6,0,2,5] [] [] t208737 = true := by
  dsimp only [t208737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210351_ok,t210352_ok,t210353_ok]
  decide +kernel
def t208736 : CertTree := (.branch false t210348 [(3,t210349),(8,t210350)])
theorem t208736_ok : checkTreeNode 12 85 16 [1,9,3,0,4,11,6,8,0,2,5] [] [] t208736 = true := by
  dsimp only [t208736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210348_ok,t210349_ok,t210350_ok]
  decide +kernel
def t203230 : CertTree := (.advance 4 6 t208738)
theorem t203230_ok : checkTreeNode 12 85 15 [1,9,3,0,4,11,8,6,0,2,5] [] [] t203230 = true := by
  dsimp only [t203230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208738_ok]
  decide +kernel
def t203229 : CertTree := (.advance 6 8 t208737)
theorem t203229_ok : checkTreeNode 12 85 15 [1,10,3,0,4,8,9,6,0,2,5] [] [] t203229 = true := by
  dsimp only [t203229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208737_ok]
  decide +kernel
def t203228 : CertTree := (.advance 4 6 t208736)
theorem t203228_ok : checkTreeNode 12 85 15 [1,9,3,0,4,11,6,8,0,2,5] [] [] t203228 = true := by
  dsimp only [t203228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208736_ok]
  decide +kernel
def t203227 : CertTree := (.conflictDup 5 7 8 11)
theorem t203227_ok : checkTreeNode 12 85 15 [1,8,3,0,4,14,6,10,13,2,5] [] [] t203227 = true := by
  decide +kernel
def t203226 : CertTree := (.conflictDup 0 5 7 11)
theorem t203226_ok : checkTreeNode 12 85 15 [1,8,3,14,4,0,6,10,13,2,5] [] [] t203226 = true := by
  decide +kernel
def t203225 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203225_ok : checkTreeNode 12 85 15 [1,8,3,0,4,0,6,10,13,2,5] [14] [] t203225 = true := by
  decide +kernel
def t203224 : CertTree := (.conflictDup 6 8 8 10)
theorem t203224_ok : checkTreeNode 12 85 15 [1,8,3,0,4,13,6,10,14,2,5] [] [] t203224 = true := by
  decide +kernel
def t203223 : CertTree := (.conflictDup 1 5 5 8)
theorem t203223_ok : checkTreeNode 12 85 15 [1,8,3,14,4,13,6,10,0,2,5] [] [] t203223 = true := by
  decide +kernel
def t203222 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203222_ok : checkTreeNode 12 85 15 [1,8,3,0,4,13,6,10,0,2,5] [14] [] t203222 = true := by
  decide +kernel
def t190456 : CertTree := (.advance 6 8 t203230)
theorem t190456_ok : checkTreeNode 12 85 14 [1,9,3,0,4,11,8,6,0,2,5] [] [] t190456 = true := by
  dsimp only [t190456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203230_ok]
  decide +kernel
def t190455 : CertTree := (.advance 0 3 t203229)
theorem t190455_ok : checkTreeNode 12 85 14 [1,10,3,0,4,8,9,6,0,2,5] [] [] t190455 = true := by
  dsimp only [t190455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203229_ok]
  decide +kernel
def t190454 : CertTree := (.advance 6 8 t203228)
theorem t190454_ok : checkTreeNode 12 85 14 [1,9,3,0,4,11,6,8,0,2,5] [] [] t190454 = true := by
  dsimp only [t190454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203228_ok]
  decide +kernel
def t190453 : CertTree := (.branch false t203225 [(3,t203226),(5,t203227)])
theorem t190453_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,6,10,13,2,5] [] [] t190453 = true := by
  dsimp only [t190453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203225_ok,t203226_ok,t203227_ok]
  decide +kernel
def t190452 : CertTree := (.branch false t203222 [(3,t203223),(8,t203224)])
theorem t190452_ok : checkTreeNode 12 85 14 [1,8,3,0,4,13,6,10,0,2,5] [] [] t190452 = true := by
  dsimp only [t190452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203222_ok,t203223_ok,t203224_ok]
  decide +kernel
def t190451 : CertTree := (.conflictDup 2 4 6 8)
theorem t190451_ok : checkTreeNode 12 85 14 [1,8,3,13,4,0,6,10,0,2,5] [] [] t190451 = true := by
  decide +kernel
def t190450 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190450_ok : checkTreeNode 12 85 14 [1,8,3,0,4,0,6,10,0,2,5] [13] [] t190450 = true := by
  decide +kernel
def t165153 : CertTree := (.advance 0 3 t190456)
theorem t165153_ok : checkTreeNode 12 85 13 [1,9,3,0,4,11,8,6,0,2,5] [] [] t165153 = true := by
  dsimp only [t165153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190456_ok]
  decide +kernel
def t165152 : CertTree := (.advance 1 3 t190455)
theorem t165152_ok : checkTreeNode 12 85 13 [1,10,3,0,4,8,9,6,0,2,5] [] [] t165152 = true := by
  dsimp only [t165152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190455_ok]
  decide +kernel
def t165151 : CertTree := (.advance 0 3 t190454)
theorem t165151_ok : checkTreeNode 12 85 13 [1,9,3,0,4,11,6,8,0,2,5] [] [] t165151 = true := by
  dsimp only [t165151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190454_ok]
  decide +kernel
def t165150 : CertTree := (.branch false t190450 [(3,t190451),(5,t190452),(8,t190453)])
theorem t165150_ok : checkTreeNode 12 85 13 [1,8,3,0,4,0,6,10,0,2,5] [] [] t165150 = true := by
  dsimp only [t165150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190450_ok,t190451_ok,t190452_ok,t190453_ok]
  decide +kernel
def t128338 : CertTree := (.conflictDup 0 3 8 10)
theorem t128338_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,8,6,11,2,5] [] [] t128338 = true := by
  decide +kernel
def t128337 : CertTree := (.advance 1 3 t165153)
theorem t128337_ok : checkTreeNode 12 85 12 [1,9,3,0,4,11,8,6,0,2,5] [] [] t128337 = true := by
  dsimp only [t128337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165153_ok]
  decide +kernel
def t128336 : CertTree := (.conflictDup 2 4 6 8)
theorem t128336_ok : checkTreeNode 12 85 12 [1,9,3,11,4,0,8,6,0,2,5] [] [] t128336 = true := by
  decide +kernel
def t128335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128335_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,8,6,0,2,5] [11] [] t128335 = true := by
  decide +kernel
def t128334 : CertTree := (.advance 4 6 t165152)
theorem t128334_ok : checkTreeNode 12 85 12 [1,10,3,0,4,8,9,6,0,2,5] [] [] t128334 = true := by
  dsimp only [t128334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165152_ok]
  decide +kernel
def t128333 : CertTree := (.conflictDup 0 3 8 10)
theorem t128333_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,6,8,11,2,5] [] [] t128333 = true := by
  decide +kernel
def t128332 : CertTree := (.advance 1 3 t165151)
theorem t128332_ok : checkTreeNode 12 85 12 [1,9,3,0,4,11,6,8,0,2,5] [] [] t128332 = true := by
  dsimp only [t128332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165151_ok]
  decide +kernel
def t128331 : CertTree := (.conflictDup 2 4 6 8)
theorem t128331_ok : checkTreeNode 12 85 12 [1,9,3,11,4,0,6,8,0,2,5] [] [] t128331 = true := by
  decide +kernel
def t128330 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128330_ok : checkTreeNode 12 85 12 [1,9,3,0,4,0,6,8,0,2,5] [11] [] t128330 = true := by
  decide +kernel
def t128329 : CertTree := (.advance 0 3 t165150)
theorem t128329_ok : checkTreeNode 12 85 12 [1,8,3,0,4,0,6,10,0,2,5] [] [] t128329 = true := by
  dsimp only [t128329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165150_ok]
  decide +kernel
def t90903 : CertTree := (.conflictDup 5 7 8 11)
theorem t90903_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,8,6,10,2,5] [] [] t90903 = true := by
  decide +kernel
def t90902 : CertTree := (.conflictDup 3 5 6 8)
theorem t90902_ok : checkTreeNode 12 85 11 [1,0,3,10,4,9,8,6,0,2,5] [] [] t90902 = true := by
  decide +kernel
def t90901 : CertTree := (.conflictDup 0 3 6 8)
theorem t90901_ok : checkTreeNode 12 85 11 [1,10,3,0,4,9,8,6,0,2,5] [] [] t90901 = true := by
  decide +kernel
def t90900 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90900_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,8,6,0,2,5] [10] [] t90900 = true := by
  decide +kernel
def t90899 : CertTree := (.branch false t128335 [(3,t128336),(5,t128337),(8,t128338)])
theorem t90899_ok : checkTreeNode 12 85 11 [1,9,3,0,4,0,8,6,0,2,5] [] [] t90899 = true := by
  dsimp only [t90899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128335_ok,t128336_ok,t128337_ok,t128338_ok]
  decide +kernel
def t90898 : CertTree := (.conflictDup 5 7 8 11)
theorem t90898_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,9,6,10,2,5] [] [] t90898 = true := by
  decide +kernel
def t90897 : CertTree := (.conflictDup 2 5 5 7)
theorem t90897_ok : checkTreeNode 12 85 11 [1,0,3,10,4,8,9,6,0,2,5] [] [] t90897 = true := by
  decide +kernel
def t90896 : CertTree := (.advance 0 2 t128334)
theorem t90896_ok : checkTreeNode 12 85 11 [1,10,3,0,4,8,9,6,0,2,5] [] [] t90896 = true := by
  dsimp only [t90896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128334_ok]
  decide +kernel
def t90895 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90895_ok : checkTreeNode 12 85 11 [1,0,3,0,4,8,9,6,0,2,5] [10] [] t90895 = true := by
  decide +kernel
def t90894 : CertTree := (.conflictDup 0 3 8 10)
theorem t90894_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,0,6,10,2,5] [] [] t90894 = true := by
  decide +kernel
def t90893 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831468a41852082902),(2,p 0x318c)] [])
theorem t90893_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,10,6,0,2,5] [] [] t90893 = true := by
  decide +kernel
def t90892 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468c41852082902),(2,p 0x94a439ce)] [])
theorem t90892_ok : checkTreeNode 12 85 11 [1,8,3,0,4,10,0,6,0,2,5] [] [] t90892 = true := by
  decide +kernel
def t90891 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t90891_ok : checkTreeNode 12 85 11 [1,8,3,10,4,0,0,6,0,2,5] [] [] t90891 = true := by
  decide +kernel
def t90890 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t90890_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,0,6,0,2,5] [10] [] t90890 = true := by
  decide +kernel
def t90889 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t90889_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,6,8,10,2,5] [] [] t90889 = true := by
  decide +kernel
def t90888 : CertTree := (.conflictDup 3 5 6 8)
theorem t90888_ok : checkTreeNode 12 85 11 [1,0,3,10,4,9,6,8,0,2,5] [] [] t90888 = true := by
  decide +kernel
def t90887 : CertTree := (.conflictDup 0 3 6 8)
theorem t90887_ok : checkTreeNode 12 85 11 [1,10,3,0,4,9,6,8,0,2,5] [] [] t90887 = true := by
  decide +kernel
def t90886 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90886_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,6,8,0,2,5] [10] [] t90886 = true := by
  decide +kernel
def t90885 : CertTree := (.branch false t128330 [(3,t128331),(5,t128332),(8,t128333)])
theorem t90885_ok : checkTreeNode 12 85 11 [1,9,3,0,4,0,6,8,0,2,5] [] [] t90885 = true := by
  dsimp only [t90885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128330_ok,t128331_ok,t128332_ok,t128333_ok]
  decide +kernel
def t90884 : CertTree := (.conflictDup 0 3 8 10)
theorem t90884_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,6,0,10,2,5] [] [] t90884 = true := by
  decide +kernel
def t90883 : CertTree := (.advance 1 3 t128329)
theorem t90883_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,6,10,0,2,5] [] [] t90883 = true := by
  dsimp only [t90883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128329_ok]
  decide +kernel
def t90882 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t90882_ok : checkTreeNode 12 85 11 [1,8,3,0,4,10,6,0,0,2,5] [] [] t90882 = true := by
  decide +kernel
def t90881 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t90881_ok : checkTreeNode 12 85 11 [1,8,3,10,4,0,6,0,0,2,5] [] [] t90881 = true := by
  decide +kernel
def t90880 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t90880_ok : checkTreeNode 12 85 11 [1,8,3,0,4,0,6,0,0,2,5] [10] [] t90880 = true := by
  decide +kernel
def t54591 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54591_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,8,6,9,2,5] [] [] t54591 = true := by
  decide +kernel
def t54590 : CertTree := (.branch false t90900 [(1,t90901),(3,t90902),(8,t90903)])
theorem t54590_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,8,6,0,2,5] [] [] t54590 = true := by
  dsimp only [t54590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90900_ok,t90901_ok,t90902_ok,t90903_ok]
  decide +kernel
def t54589 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t54589_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,8,6,0,2,5] [] [] t54589 = true := by
  decide +kernel
def t54588 : CertTree := (.advance 0 2 t90899)
theorem t54588_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,8,6,0,2,5] [] [] t54588 = true := by
  dsimp only [t54588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90899_ok]
  decide +kernel
def t54587 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54587_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,8,6,0,2,5] [9] [] t54587 = true := by
  decide +kernel
def t54586 : CertTree := (.dual 10001 [(263,p 0x1724e610728f1883162882),(790,p 0x1320e60e728d1483122082),(789,p 0x2239cc14840e1882)] [])
theorem t54586_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,0,6,9,2,5] [] [] t54586 = true := by
  decide +kernel
def t54585 : CertTree := (.branch false t90895 [(1,t90896),(3,t90897),(8,t90898)])
theorem t54585_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,9,6,0,2,5] [] [] t54585 = true := by
  dsimp only [t54585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90895_ok,t90896_ok,t90897_ok,t90898_ok]
  decide +kernel
def t54584 : CertTree := (.conflictDup 2 4 4 6)
theorem t54584_ok : checkTreeNode 12 85 10 [1,0,3,9,4,8,0,6,0,2,5] [] [] t54584 = true := by
  decide +kernel
def t54583 : CertTree := (.conflictDup 1 3 4 6)
theorem t54583_ok : checkTreeNode 12 85 10 [1,9,3,0,4,8,0,6,0,2,5] [] [] t54583 = true := by
  decide +kernel
def t54582 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54582_ok : checkTreeNode 12 85 10 [1,0,3,0,4,8,0,6,0,2,5] [9] [] t54582 = true := by
  decide +kernel
def t54581 : CertTree := (.branch false t90890 [(3,t90891),(5,t90892),(6,t90893),(8,t90894)])
theorem t54581_ok : checkTreeNode 12 85 10 [1,8,3,0,4,0,0,6,0,2,5] [] [] t54581 = true := by
  dsimp only [t54581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90890_ok,t90891_ok,t90892_ok,t90893_ok,t90894_ok]
  decide +kernel
def t54580 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54580_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,6,8,9,2,5] [] [] t54580 = true := by
  decide +kernel
def t54579 : CertTree := (.branch false t90886 [(1,t90887),(3,t90888),(8,t90889)])
theorem t54579_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,6,8,0,2,5] [] [] t54579 = true := by
  dsimp only [t54579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90886_ok,t90887_ok,t90888_ok,t90889_ok]
  decide +kernel
def t54578 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t54578_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,6,8,0,2,5] [] [] t54578 = true := by
  decide +kernel
def t54577 : CertTree := (.advance 0 2 t90885)
theorem t54577_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,6,8,0,2,5] [] [] t54577 = true := by
  dsimp only [t54577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90885_ok]
  decide +kernel
def t54576 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54576_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,6,8,0,2,5] [9] [] t54576 = true := by
  decide +kernel
def t54575 : CertTree := (.branch false t90880 [(3,t90881),(5,t90882),(7,t90883),(8,t90884)])
theorem t54575_ok : checkTreeNode 12 85 10 [1,8,3,0,4,0,6,0,0,2,5] [] [] t54575 = true := by
  dsimp only [t54575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90880_ok,t90881_ok,t90882_ok,t90883_ok,t90884_ok]
  decide +kernel
def t54574 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t54574_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,0,8,9,2,5] [] [] t54574 = true := by
  decide +kernel
def t54573 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t54573_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,9,8,0,2,5] [] [] t54573 = true := by
  decide +kernel
def t54572 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54572_ok : checkTreeNode 12 85 10 [1,0,3,9,4,6,0,8,0,2,5] [] [] t54572 = true := by
  decide +kernel
def t54571 : CertTree := (.conflictDup 0 2 4 6)
theorem t54571_ok : checkTreeNode 12 85 10 [1,9,3,0,4,6,0,8,0,2,5] [] [] t54571 = true := by
  decide +kernel
def t54570 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54570_ok : checkTreeNode 12 85 10 [1,0,3,0,4,6,0,8,0,2,5] [9] [] t54570 = true := by
  decide +kernel
def t29099 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t29099_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,0,6,8,2,5] [] [] t29099 = true := by
  decide +kernel
def t29098 : CertTree := (.branch false t54587 [(1,t54588),(3,t54589),(5,t54590),(8,t54591)])
theorem t29098_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,8,6,0,2,5] [] [] t29098 = true := by
  dsimp only [t29098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54587_ok,t54588_ok,t54589_ok,t54590_ok,t54591_ok]
  decide +kernel
def t29097 : CertTree := (.branch false t54582 [(1,t54583),(3,t54584),(6,t54585),(8,t54586)])
theorem t29097_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,0,6,0,2,5] [] [] t29097 = true := by
  dsimp only [t29097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54582_ok,t54583_ok,t54584_ok,t54585_ok,t54586_ok]
  decide +kernel
def t29096 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t29096_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,0,6,0,2,5] [] [] t29096 = true := by
  decide +kernel
def t29095 : CertTree := (.advance 0 2 t54581)
theorem t29095_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,0,6,0,2,5] [] [] t29095 = true := by
  dsimp only [t29095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54581_ok]
  decide +kernel
def t29094 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29094_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,0,6,0,2,5] [8] [] t29094 = true := by
  decide +kernel
def t29093 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t29093_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,0,8,2,5] [] [] t29093 = true := by
  decide +kernel
def t29092 : CertTree := (.branch false t54576 [(1,t54577),(3,t54578),(5,t54579),(8,t54580)])
theorem t29092_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,8,0,2,5] [] [] t29092 = true := by
  dsimp only [t29092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54576_ok,t54577_ok,t54578_ok,t54579_ok,t54580_ok]
  decide +kernel
def t29091 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29091_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,6,0,0,2,5] [] [] t29091 = true := by
  decide +kernel
def t29090 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t29090_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,6,0,0,2,5] [] [] t29090 = true := by
  decide +kernel
def t29089 : CertTree := (.advance 0 2 t54575)
theorem t29089_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,6,0,0,2,5] [] [] t29089 = true := by
  dsimp only [t29089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54575_ok]
  decide +kernel
def t29088 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29088_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,6,0,0,2,5] [8] [] t29088 = true := by
  decide +kernel
def t29087 : CertTree := (.conflictDup 4 6 8 10)
theorem t29087_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,0,8,2,5] [] [] t29087 = true := by
  decide +kernel
def t29086 : CertTree := (.branch false t54570 [(1,t54571),(3,t54572),(6,t54573),(8,t54574)])
theorem t29086_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,8,0,2,5] [] [] t29086 = true := by
  dsimp only [t29086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54570_ok,t54571_ok,t54572_ok,t54573_ok,t54574_ok]
  decide +kernel
def t29085 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482911c831a3082),(208,p 0x5d5210710830b10830e1882),(1042,p 0x2e890838b10830e1882),(208,p 0x21080e1882)] [])
theorem t29085_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,8,0,0,2,5] [] [] t29085 = true := by
  decide +kernel
def t29084 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29084_ok : checkTreeNode 12 85 9 [1,0,3,8,4,6,0,0,0,2,5] [] [] t29084 = true := by
  decide +kernel
def t29083 : CertTree := (.dual 10000 [(769,p 0x5d544739858841842082102),(1539,p 0x5513c73982108),(1538,p 0x1544739c2108),(3077,p 0x44739c2108)] [])
theorem t29083_ok : checkTreeNode 12 85 9 [1,8,3,0,4,6,0,0,0,2,5] [] [] t29083 = true := by
  decide +kernel
def t29082 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29082_ok : checkTreeNode 12 85 9 [1,0,3,0,4,6,0,0,0,2,5] [8] [] t29082 = true := by
  decide +kernel
def t14807 : CertTree := (.branch false t29094 [(1,t29095),(3,t29096),(5,t29097),(6,t29098),(8,t29099)])
theorem t14807_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,0,6,0,2,5] [] [] t14807 = true := by
  dsimp only [t14807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29094_ok,t29095_ok,t29096_ok,t29097_ok,t29098_ok,t29099_ok]
  decide +kernel
def t14806 : CertTree := (.branch false t29088 [(1,t29089),(3,t29090),(5,t29091),(7,t29092),(8,t29093)])
theorem t14806_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,6,0,0,2,5] [] [] t14806 = true := by
  dsimp only [t14806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29088_ok,t29089_ok,t29090_ok,t29091_ok,t29092_ok,t29093_ok]
  decide +kernel
def t14805 : CertTree := (.branch false t29082 [(1,t29083),(3,t29084),(6,t29085),(7,t29086),(8,t29087)])
theorem t14805_ok : checkTreeNode 12 85 8 [1,0,3,0,4,6,0,0,0,2,5] [] [] t14805 = true := by
  dsimp only [t14805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29082_ok,t29083_ok,t29084_ok,t29085_ok,t29086_ok,t29087_ok]
  decide +kernel
def t14804 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14804_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,0,7,2,6] [] [] t14804 = true := by
  decide +kernel
def t14803 : CertTree := (.dual 10001 [(811,p 0xb96940b49c990628f1883162882),(270,p 0xb96940949c890628b14830e1882),(135,p 0xd18c50a1082),(1081,p 0xa1082)] [])
theorem t14803_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,7,0,2,6] [] [] t14803 = true := by
  decide +kernel
def t14802 : CertTree := (.dual 10000 [(117,p 0xbae5a0e250610828f1c83162882),(430,p 0xbae5a0e250610828f1883162882),(117,p 0xbae5a0e210610828f1883162882),(78,p 0x5d72d0710830b1483122082),(860,p 0x2e890838910830e1882),(195,p 0x26890838910830e1882)] [])
theorem t14802_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,5,0,0,2,6] [] [] t14802 = true := by
  decide +kernel
def t14801 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t14801_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,5,0,0,2,6] [] [] t14801 = true := by
  decide +kernel
def t14800 : CertTree := (.conflictDup 0 2 9 11)
theorem t14800_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,5,0,0,2,6] [] [] t14800 = true := by
  decide +kernel
def t14799 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14799_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,0,0,2,6] [7] [] t14799 = true := by
  decide +kernel
def t6898 : CertTree := (.dual 10000 [(526,p 0xba678e628d14830e1882),(658,p 0xba678e628b14830e1882),(263,p 0xa9e78e628b14830e1882),(527,p 0x99e78e628b14830e1882),(263,p 0x99e78c628b14830e1882),(263,p 0x2679e318a14840e1882)] [])
theorem t6898_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,0,6,2,5] [] [] t6898 = true := by
  decide +kernel
def t6897 : CertTree := (.advance 9 11 t14807)
theorem t6897_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,6,0,2,5] [] [] t6897 = true := by
  dsimp only [t6897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14807_ok]
  decide +kernel
def t6896 : CertTree := (.advance 9 11 t14806)
theorem t6896_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,6,0,0,2,5] [] [] t6896 = true := by
  dsimp only [t6896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14806_ok]
  decide +kernel
def t6895 : CertTree := (.advance 9 11 t14805)
theorem t6895_ok : checkTreeNode 12 85 7 [1,0,3,0,4,6,0,0,0,2,5] [] [] t6895 = true := by
  dsimp only [t6895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14805_ok]
  decide +kernel
def t6894 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t6894_ok : checkTreeNode 12 85 7 [1,0,3,6,4,0,0,0,0,2,5] [] [] t6894 = true := by
  decide +kernel
def t6893 : CertTree := (.conflictDup 0 2 9 11)
theorem t6893_ok : checkTreeNode 12 85 7 [1,6,3,0,4,0,0,0,0,2,5] [] [] t6893 = true := by
  decide +kernel
def t6892 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t6892_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,0,0,0,2,5] [6] [] t6892 = true := by
  decide +kernel
def t6891 : CertTree := (.branch false t14799 [(1,t14800),(3,t14801),(5,t14802),(7,t14803),(8,t14804)])
theorem t6891_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,0,0,2,6] [] [] t6891 = true := by
  dsimp only [t6891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14799_ok,t14800_ok,t14801_ok,t14802_ok,t14803_ok,t14804_ok]
  decide +kernel
def t6890 : CertTree := (.dual 10000 [(117,p 0x5cb5a85ad25cb41c990628f1c83162882),(430,p 0x5cb5a85ad25cb41c990628f1883162882),(117,p 0x5cb5a85ad25cb41c890628f1883162882),(78,p 0x5cb5a85ad25cb41c88e628b1483122082),(860,p 0x5cb5a85ad244841c78c628910830e1882),(195,p 0xb96b51121070e630910830e1882),(3203,p 0x5ad6)] [])
theorem t6890_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,0,6,2,0] [] [] t6890 = true := by
  decide +kernel
def t6889 : CertTree := (.dual 10000 [(345,p 0x5cb5a8b96940b49c890628d1883162882),(345,p 0x5cb5a8b96940a49c890628d1483162882),(689,p 0x2e5ad45cb4a0890628d14830e1882),(1724,p 0xb5ac1084),(2414,p 0x5ad6)] [])
theorem t6889_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,6,0,2,0] [] [] t6889 = true := by
  decide +kernel
def t6888 : CertTree := (.dual 9998 [(294,p 0x5cb5a8bae5a0e29061482911c831a3082),(294,p 0x5cb5a8bae520e250612828f18831a3082),(294,p 0x5cb5a8ba6420e18840e1882),(294,p 0x172d6a2e4a1018840e1882),(883,p 0xb96b51321080a1082),(882,p 0x5ad6)] [])
theorem t6888_ok : checkTreeNode 12 85 7 [1,0,3,0,4,6,5,0,0,2,0] [] [] t6888 = true := by
  decide +kernel
def t6887 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4c8314398818c3162882),(1,p 0x2e5ad45d7250722398a18c4122082),(2,p 0x2e5ad45d7210722398a18c4122082),(3,p 0x172d6a2e890838f18c50e1882),(1,p 0x5cb5a8421018c60a1082),(15,p 0x5ad6)] [])
theorem t6887_ok : checkTreeNode 12 85 7 [1,0,3,6,4,0,5,0,0,2,0] [] [] t6887 = true := by
  decide +kernel
def t6886 : CertTree := (.dual 10000 [(106,p 0x5cb5a8bae5a0e5cb31489041872083902),(639,p 0x5cb5a8bae5a0e44831478a41852082902),(851,p 0x5cb5a8ba2420e3c63142908),(106,p 0x5cb5a84a52),(3298,p 0x5ad6)] [])
theorem t6886_ok : checkTreeNode 12 85 7 [1,6,3,0,4,0,5,0,0,2,0] [] [] t6886 = true := by
  decide +kernel
def t6885 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f1883162882),(1,p 0xb96b5175c941c88e628d1483122082),(2,p 0xb96b5175c841c88e628d1083122082),(3,p 0x2e5ad45d121071e318a14840e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t6885_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,0,0,2,0] [6] [] t6885 = true := by
  decide +kernel
def t2587 : CertTree := (.branch false t6892 [(1,t6893),(3,t6894),(5,t6895),(6,t6896),(7,t6897),(8,t6898)])
theorem t2587_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,0,0,2,5] [] [] t2587 = true := by
  dsimp only [t2587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6892_ok,t6893_ok,t6894_ok,t6895_ok,t6896_ok,t6897_ok,t6898_ok]
  decide +kernel
def t2586 : CertTree := (.dual 4 [(1,p 0xb96b50b5a4aa278e628b14830e1882)] [])
theorem t2586_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,0,5,2,0] [] [] t2586 = true := by
  decide +kernel
def t2585 : CertTree := (.dual 10002 [(759,p 0xb96b5172d282a890628d1883162882),(103,p 0xb96b5172d282a88e628b1483122082),(586,p 0xb96b51729282288e628b10830e1882),(35,p 0x2e5ad45ca4a089a318a10840e1882),(207,p 0x2e5ad43cd18c50e1882)] [])
theorem t2585_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,5,0,2,0] [] [] t2585 = true := by
  decide +kernel
def t2584 : CertTree := (.branch false t6885 [(1,t6886),(3,t6887),(5,t6888),(7,t6889),(8,t6890),(10,t6891)])
theorem t2584_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,5,0,0,2,0] [] [] t2584 = true := by
  dsimp only [t2584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6885_ok,t6886_ok,t6887_ok,t6888_ok,t6889_ok,t6890_ok,t6891_ok]
  decide +kernel
def t2583 : CertTree := (.dual 9999 [(387,p 0xb96b5175d728e614728f1c831a3082),(458,p 0xb96b5175d120e610728d1883122082),(176,p 0xb96b5175511ce60e728b14830e1882),(71,p 0x5cb5a8aa278e730b10830e1882),(598,p 0x2e5ad45511ce70e1882)] [])
theorem t2583_ok : checkTreeNode 12 85 6 [1,0,3,0,4,5,0,0,0,2,0] [] [] t2583 = true := by
  decide +kernel
def t2582 : CertTree := (.dual 48 [(2,p 0xb96b5175d74c8314398818c3162882),(1,p 0x5cb5a8bae9a2398a18c4122082),(2,p 0x5cb5a8bae8a2398a18c4122082),(3,p 0x2e5ad45d144f18c50e1882),(1,p 0x2e5ad444f18c60a1082),(15,p 0x5ad6)] [])
theorem t2582_ok : checkTreeNode 12 85 6 [1,0,3,5,4,0,0,0,0,2,0] [] [] t2582 = true := by
  decide +kernel
def t2581 : CertTree := (.dual 10000 [(296,p 0xb96b5175d74c831478c41862083102),(18,p 0xb96b5175d74c831478c41852082902),(191,p 0xb96b5175d544731468c41852082902),(105,p 0xb96b5175d144731468c41852082902),(191,p 0xb96b5175d144731458a41852082902),(1464,p 0x2e5ad45513c63182108),(313,p 0x172d6a2a89e318c),(1464,p 0x5cb5a889e318c)] [])
theorem t2581_ok : checkTreeNode 12 85 6 [1,5,3,0,4,0,0,0,0,2,0] [] [] t2581 = true := by
  decide +kernel
def t2580 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f1883162882),(1,p 0x172d6a2eba688e628d1483122082),(2,p 0x172d6a2eba288e628d1083122082),(3,p 0x5cb5a8ba289e318a14840e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2580_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,0,0,2,0] [5] [] t2580 = true := by
  decide +kernel
def t796 : CertTree := (.branch false t2580 [(1,t2581),(3,t2582),(5,t2583),(6,t2584),(7,t2585),(8,t2586),(10,t2587)])
theorem t796_ok : checkTreeNode 12 85 5 [1,0,3,0,4,0,0,0,0,2,0] [] [] t796 = true := by
  dsimp only [t796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2580_ok,t2581_ok,t2582_ok,t2583_ok,t2584_ok,t2585_ok,t2586_ok,t2587_ok]
  decide +kernel
end Pure12L85
