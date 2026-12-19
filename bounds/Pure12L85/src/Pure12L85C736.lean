import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208044 : CertTree := (.conflictDup 0 3 8 10)
theorem t208044_ok : checkTreeNode 12 85 15 [4,7,6,0,1,9,12,8,14,3,2] [] [] t208044 = true := by
  decide +kernel
def t208043 : CertTree := (.conflictDup 2 4 6 8)
theorem t208043_ok : checkTreeNode 12 85 15 [4,7,6,14,1,9,12,8,0,3,2] [] [] t208043 = true := by
  decide +kernel
def t208042 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208042_ok : checkTreeNode 12 85 15 [4,7,6,0,1,9,12,8,0,3,2] [14] [] t208042 = true := by
  decide +kernel
def t208041 : CertTree := (.conflictDup 0 3 8 10)
theorem t208041_ok : checkTreeNode 12 85 15 [4,7,6,0,1,8,12,10,14,3,2] [] [] t208041 = true := by
  decide +kernel
def t208040 : CertTree := (.conflictDup 2 4 5 7)
theorem t208040_ok : checkTreeNode 12 85 15 [4,7,6,14,1,8,12,10,0,3,2] [] [] t208040 = true := by
  decide +kernel
def t208039 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208039_ok : checkTreeNode 12 85 15 [4,7,6,0,1,8,12,10,0,3,2] [14] [] t208039 = true := by
  decide +kernel
def t201416 : CertTree := (.conflictDup 0 3 8 11)
theorem t201416_ok : checkTreeNode 12 85 14 [4,8,6,0,1,10,9,7,13,3,2] [] [] t201416 = true := by
  decide +kernel
def t201415 : CertTree := (.conflictDup 2 4 5 7)
theorem t201415_ok : checkTreeNode 12 85 14 [4,8,6,13,1,10,9,7,0,3,2] [] [] t201415 = true := by
  decide +kernel
def t201414 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201414_ok : checkTreeNode 12 85 14 [4,8,6,0,1,10,9,7,0,3,2] [13] [] t201414 = true := by
  decide +kernel
def t201413 : CertTree := (.branch false t208042 [(3,t208043),(8,t208044)])
theorem t201413_ok : checkTreeNode 12 85 14 [4,7,6,0,1,9,12,8,0,3,2] [] [] t201413 = true := by
  dsimp only [t201413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208042_ok,t208043_ok,t208044_ok]
  decide +kernel
def t201412 : CertTree := (.branch false t208039 [(3,t208040),(8,t208041)])
theorem t201412_ok : checkTreeNode 12 85 14 [4,7,6,0,1,8,12,10,0,3,2] [] [] t201412 = true := by
  dsimp only [t201412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208039_ok,t208040_ok,t208041_ok]
  decide +kernel
def t186116 : CertTree := (.branch false t201414 [(3,t201415),(8,t201416)])
theorem t186116_ok : checkTreeNode 12 85 13 [4,8,6,0,1,10,9,7,0,3,2] [] [] t186116 = true := by
  dsimp only [t186116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201414_ok,t201415_ok,t201416_ok]
  decide +kernel
def t186115 : CertTree := (.conflictDup 5 7 8 11)
theorem t186115_ok : checkTreeNode 12 85 13 [4,9,6,0,1,7,10,11,12,3,2] [] [] t186115 = true := by
  decide +kernel
def t186114 : CertTree := (.conflictDup 1 5 5 8)
theorem t186114_ok : checkTreeNode 12 85 13 [4,9,6,12,1,7,10,11,0,3,2] [] [] t186114 = true := by
  decide +kernel
def t186113 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t186113_ok : checkTreeNode 12 85 13 [4,9,6,0,1,7,10,11,0,3,2] [12] [] t186113 = true := by
  decide +kernel
def t186112 : CertTree := (.conflictDup 0 3 8 11)
theorem t186112_ok : checkTreeNode 12 85 13 [4,7,6,0,1,9,0,8,12,3,2] [] [] t186112 = true := by
  decide +kernel
def t186111 : CertTree := (.advance 1 3 t201413)
theorem t186111_ok : checkTreeNode 12 85 13 [4,7,6,0,1,9,12,8,0,3,2] [] [] t186111 = true := by
  dsimp only [t186111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201413_ok]
  decide +kernel
def t186110 : CertTree := (.conflictDup 1 3 3 5)
theorem t186110_ok : checkTreeNode 12 85 13 [4,7,6,12,1,9,0,8,0,3,2] [] [] t186110 = true := by
  decide +kernel
def t186109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186109_ok : checkTreeNode 12 85 13 [4,7,6,0,1,9,0,8,0,3,2] [12] [] t186109 = true := by
  decide +kernel
def t186108 : CertTree := (.conflictDup 0 3 8 11)
theorem t186108_ok : checkTreeNode 12 85 13 [4,7,6,0,1,8,0,10,12,3,2] [] [] t186108 = true := by
  decide +kernel
def t186107 : CertTree := (.advance 1 3 t201412)
theorem t186107_ok : checkTreeNode 12 85 13 [4,7,6,0,1,8,12,10,0,3,2] [] [] t186107 = true := by
  dsimp only [t186107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201412_ok]
  decide +kernel
def t186106 : CertTree := (.conflictDup 1 3 3 5)
theorem t186106_ok : checkTreeNode 12 85 13 [4,7,6,12,1,8,0,10,0,3,2] [] [] t186106 = true := by
  decide +kernel
def t186105 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186105_ok : checkTreeNode 12 85 13 [4,7,6,0,1,8,0,10,0,3,2] [12] [] t186105 = true := by
  decide +kernel
def t157279 : CertTree := (.conflictDup 0 3 7 9)
theorem t157279_ok : checkTreeNode 12 85 12 [4,8,9,0,1,6,0,10,11,3,2] [] [] t157279 = true := by
  decide +kernel
def t157278 : CertTree := (.conflictDup 0 3 6 8)
theorem t157278_ok : checkTreeNode 12 85 12 [4,8,9,0,1,6,11,10,0,3,2] [] [] t157278 = true := by
  decide +kernel
def t157277 : CertTree := (.conflictDup 0 2 3 5)
theorem t157277_ok : checkTreeNode 12 85 12 [4,8,9,11,1,6,0,10,0,3,2] [] [] t157277 = true := by
  decide +kernel
def t157276 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157276_ok : checkTreeNode 12 85 12 [4,8,9,0,1,6,0,10,0,3,2] [11] [] t157276 = true := by
  decide +kernel
def t157275 : CertTree := (.advance 0 2 t186116)
theorem t157275_ok : checkTreeNode 12 85 12 [4,8,6,0,1,10,9,7,0,3,2] [] [] t157275 = true := by
  dsimp only [t157275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186116_ok]
  decide +kernel
def t157274 : CertTree := (.conflictDup 1 3 8 10)
theorem t157274_ok : checkTreeNode 12 85 12 [4,8,6,0,1,9,0,7,11,3,2] [] [] t157274 = true := by
  decide +kernel
def t157273 : CertTree := (.conflictDup 0 3 6 8)
theorem t157273_ok : checkTreeNode 12 85 12 [4,8,6,0,1,9,11,7,0,3,2] [] [] t157273 = true := by
  decide +kernel
def t157272 : CertTree := (.conflictDup 0 2 3 5)
theorem t157272_ok : checkTreeNode 12 85 12 [4,8,6,11,1,9,0,7,0,3,2] [] [] t157272 = true := by
  decide +kernel
def t157271 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157271_ok : checkTreeNode 12 85 12 [4,8,6,0,1,9,0,7,0,3,2] [11] [] t157271 = true := by
  decide +kernel
def t157270 : CertTree := (.dual 5 [(1,p 0x2239cc1ce51a2906)] [])
theorem t157270_ok : checkTreeNode 12 85 12 [4,9,6,0,1,7,0,10,11,3,2] [] [] t157270 = true := by
  decide +kernel
def t157269 : CertTree := (.conflictDup 0 3 4 7)
theorem t157269_ok : checkTreeNode 12 85 12 [4,9,6,0,1,7,11,10,0,3,2] [] [] t157269 = true := by
  decide +kernel
def t157268 : CertTree := (.conflictDup 0 3 3 6)
theorem t157268_ok : checkTreeNode 12 85 12 [4,9,6,11,1,7,0,10,0,3,2] [] [] t157268 = true := by
  decide +kernel
def t157267 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157267_ok : checkTreeNode 12 85 12 [4,9,6,0,1,7,0,10,0,3,2] [11] [] t157267 = true := by
  decide +kernel
def t157266 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t157266_ok : checkTreeNode 12 85 12 [4,9,6,0,1,7,10,0,11,3,2] [] [] t157266 = true := by
  decide +kernel
def t157265 : CertTree := (.branch false t186113 [(3,t186114),(8,t186115)])
theorem t157265_ok : checkTreeNode 12 85 12 [4,9,6,0,1,7,10,11,0,3,2] [] [] t157265 = true := by
  dsimp only [t157265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186113_ok,t186114_ok,t186115_ok]
  decide +kernel
def t157264 : CertTree := (.conflictDup 2 4 5 7)
theorem t157264_ok : checkTreeNode 12 85 12 [4,9,6,11,1,7,10,0,0,3,2] [] [] t157264 = true := by
  decide +kernel
def t157263 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t157263_ok : checkTreeNode 12 85 12 [4,9,6,0,1,7,10,0,0,3,2] [11] [] t157263 = true := by
  decide +kernel
def t157262 : CertTree := (.branch false t186109 [(3,t186110),(6,t186111),(8,t186112)])
theorem t157262_ok : checkTreeNode 12 85 12 [4,7,6,0,1,9,0,8,0,3,2] [] [] t157262 = true := by
  dsimp only [t157262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186109_ok,t186110_ok,t186111_ok,t186112_ok]
  decide +kernel
def t157261 : CertTree := (.branch false t186105 [(3,t186106),(6,t186107),(8,t186108)])
theorem t157261_ok : checkTreeNode 12 85 12 [4,7,6,0,1,8,0,10,0,3,2] [] [] t157261 = true := by
  dsimp only [t157261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186105_ok,t186106_ok,t186107_ok,t186108_ok]
  decide +kernel
def t117340 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t117340_ok : checkTreeNode 12 85 11 [4,7,9,0,1,0,6,8,10,3,2] [] [] t117340 = true := by
  decide +kernel
def t117339 : CertTree := (.conflictDup 1 3 5 7)
theorem t117339_ok : checkTreeNode 12 85 11 [4,7,9,0,1,10,6,8,0,3,2] [] [] t117339 = true := by
  decide +kernel
def t117338 : CertTree := (.conflictDup 0 2 3 5)
theorem t117338_ok : checkTreeNode 12 85 11 [4,7,9,10,1,0,6,8,0,3,2] [] [] t117338 = true := by
  decide +kernel
def t117337 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117337_ok : checkTreeNode 12 85 11 [4,7,9,0,1,0,6,8,0,3,2] [10] [] t117337 = true := by
  decide +kernel
def t117336 : CertTree := (.conflictDup 0 3 7 9)
theorem t117336_ok : checkTreeNode 12 85 11 [4,7,8,0,1,0,6,10,9,3,2] [] [] t117336 = true := by
  decide +kernel
def t117335 : CertTree := (.conflictDup 0 2 4 6)
theorem t117335_ok : checkTreeNode 12 85 11 [4,7,8,0,1,10,6,0,9,3,2] [] [] t117335 = true := by
  decide +kernel
def t117334 : CertTree := (.conflictDup 0 2 3 5)
theorem t117334_ok : checkTreeNode 12 85 11 [4,7,8,10,1,0,6,0,9,3,2] [] [] t117334 = true := by
  decide +kernel
def t117333 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117333_ok : checkTreeNode 12 85 11 [4,7,8,0,1,0,6,0,9,3,2] [10] [] t117333 = true := by
  decide +kernel
def t117332 : CertTree := (.dual 10001 [(1429,p 0xaa239cc1ce51a2906),(1428,p 0x2278e73073942908)] [])
theorem t117332_ok : checkTreeNode 12 85 11 [4,8,9,0,1,6,0,0,10,3,2] [] [] t117332 = true := by
  decide +kernel
def t117331 : CertTree := (.branch false t157276 [(3,t157277),(6,t157278),(8,t157279)])
theorem t117331_ok : checkTreeNode 12 85 11 [4,8,9,0,1,6,0,10,0,3,2] [] [] t117331 = true := by
  dsimp only [t117331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157276_ok,t157277_ok,t157278_ok,t157279_ok]
  decide +kernel
def t117330 : CertTree := (.conflictDup 1 3 4 7)
theorem t117330_ok : checkTreeNode 12 85 11 [4,8,9,0,1,6,10,0,0,3,2] [] [] t117330 = true := by
  decide +kernel
def t117329 : CertTree := (.conflictDup 1 3 3 6)
theorem t117329_ok : checkTreeNode 12 85 11 [4,8,9,10,1,6,0,0,0,3,2] [] [] t117329 = true := by
  decide +kernel
def t117328 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t117328_ok : checkTreeNode 12 85 11 [4,8,9,0,1,6,0,0,0,3,2] [10] [] t117328 = true := by
  decide +kernel
def t117327 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t117327_ok : checkTreeNode 12 85 11 [4,8,6,0,1,0,9,7,10,3,2] [] [] t117327 = true := by
  decide +kernel
def t117326 : CertTree := (.advance 4 6 t157275)
theorem t117326_ok : checkTreeNode 12 85 11 [4,8,6,0,1,10,9,7,0,3,2] [] [] t117326 = true := by
  dsimp only [t117326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157275_ok]
  decide +kernel
def t117325 : CertTree := (.conflictDup 2 4 6 8)
theorem t117325_ok : checkTreeNode 12 85 11 [4,8,6,10,1,0,9,7,0,3,2] [] [] t117325 = true := by
  decide +kernel
def t117324 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117324_ok : checkTreeNode 12 85 11 [4,8,6,0,1,0,9,7,0,3,2] [10] [] t117324 = true := by
  decide +kernel
def t117323 : CertTree := (.branch false t157271 [(3,t157272),(6,t157273),(8,t157274)])
theorem t117323_ok : checkTreeNode 12 85 11 [4,8,6,0,1,9,0,7,0,3,2] [] [] t117323 = true := by
  dsimp only [t117323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157271_ok,t157272_ok,t157273_ok,t157274_ok]
  decide +kernel
def t117322 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t117322_ok : checkTreeNode 12 85 11 [4,8,6,0,1,0,7,9,10,3,2] [] [] t117322 = true := by
  decide +kernel
def t117321 : CertTree := (.conflictDup 0 3 4 7)
theorem t117321_ok : checkTreeNode 12 85 11 [4,8,6,0,1,10,7,9,0,3,2] [] [] t117321 = true := by
  decide +kernel
def t117320 : CertTree := (.conflictDup 2 4 6 8)
theorem t117320_ok : checkTreeNode 12 85 11 [4,8,6,10,1,0,7,9,0,3,2] [] [] t117320 = true := by
  decide +kernel
def t117319 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117319_ok : checkTreeNode 12 85 11 [4,8,6,0,1,0,7,9,0,3,2] [10] [] t117319 = true := by
  decide +kernel
def t117318 : CertTree := (.conflictDup 1 3 8 11)
theorem t117318_ok : checkTreeNode 12 85 11 [4,9,6,0,1,7,0,0,10,3,2] [] [] t117318 = true := by
  decide +kernel
def t117317 : CertTree := (.branch false t157267 [(3,t157268),(6,t157269),(8,t157270)])
theorem t117317_ok : checkTreeNode 12 85 11 [4,9,6,0,1,7,0,10,0,3,2] [] [] t117317 = true := by
  dsimp only [t117317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157267_ok,t157268_ok,t157269_ok,t157270_ok]
  decide +kernel
def t117316 : CertTree := (.branch false t157263 [(3,t157264),(7,t157265),(8,t157266)])
theorem t117316_ok : checkTreeNode 12 85 11 [4,9,6,0,1,7,10,0,0,3,2] [] [] t117316 = true := by
  dsimp only [t117316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157263_ok,t157264_ok,t157265_ok,t157266_ok]
  decide +kernel
def t117315 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t117315_ok : checkTreeNode 12 85 11 [4,9,6,10,1,7,0,0,0,3,2] [] [] t117315 = true := by
  decide +kernel
def t117314 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t117314_ok : checkTreeNode 12 85 11 [4,9,6,0,1,7,0,0,0,3,2] [10] [] t117314 = true := by
  decide +kernel
def t117313 : CertTree := (.advance 0 2 t157262)
theorem t117313_ok : checkTreeNode 12 85 11 [4,7,6,0,1,9,0,8,0,3,2] [] [] t117313 = true := by
  dsimp only [t117313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157262_ok]
  decide +kernel
def t117312 : CertTree := (.conflictDup 1 3 8 10)
theorem t117312_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,0,0,10,3,2] [] [] t117312 = true := by
  decide +kernel
def t117311 : CertTree := (.advance 0 2 t157261)
theorem t117311_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,0,10,0,3,2] [] [] t117311 = true := by
  dsimp only [t117311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157261_ok]
  decide +kernel
def t117310 : CertTree := (.dual 10000 [(1111,p 0x5d121071a2906),(2222,p 0x1744841c2908),(3334,p 0x4210)] [])
theorem t117310_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,10,0,0,3,2] [] [] t117310 = true := by
  decide +kernel
def t117309 : CertTree := (.conflictDup 0 2 3 5)
theorem t117309_ok : checkTreeNode 12 85 11 [4,7,6,10,1,8,0,0,0,3,2] [] [] t117309 = true := by
  decide +kernel
def t117308 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t117308_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,0,0,0,3,2] [10] [] t117308 = true := by
  decide +kernel
def t78439 : CertTree := (.conflictDup 0 2 8 10)
theorem t78439_ok : checkTreeNode 12 85 10 [4,8,7,0,1,0,6,0,9,3,2] [] [] t78439 = true := by
  decide +kernel
def t78438 : CertTree := (.conflictDup 1 3 6 8)
theorem t78438_ok : checkTreeNode 12 85 10 [4,8,7,0,1,0,6,9,0,3,2] [] [] t78438 = true := by
  decide +kernel
def t78437 : CertTree := (.conflictDup 1 3 5 7)
theorem t78437_ok : checkTreeNode 12 85 10 [4,8,7,0,1,9,6,0,0,3,2] [] [] t78437 = true := by
  decide +kernel
def t78436 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78436_ok : checkTreeNode 12 85 10 [4,8,7,9,1,0,6,0,0,3,2] [] [] t78436 = true := by
  decide +kernel
def t78435 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78435_ok : checkTreeNode 12 85 10 [4,8,7,0,1,0,6,0,0,3,2] [9] [] t78435 = true := by
  decide +kernel
def t78434 : CertTree := (.conflictDup 6 8 8 11)
theorem t78434_ok : checkTreeNode 12 85 10 [4,7,0,0,1,0,6,8,9,3,2] [] [] t78434 = true := by
  decide +kernel
def t78433 : CertTree := (.dual 9999 [(351,p 0x5cb4a05a4e2d261692913c618830c2),(263,p 0xb96940d34518818c2),(526,p 0xb96940d2c318818c2)] [])
theorem t78433_ok : checkTreeNode 12 85 10 [4,7,0,0,1,9,6,8,0,3,2] [] [] t78433 = true := by
  decide +kernel
def t78432 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e44831439882c518828c2),(555,p 0x5cb4a04a4e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t78432_ok : checkTreeNode 12 85 10 [4,7,0,9,1,0,6,8,0,3,2] [] [] t78432 = true := by
  decide +kernel
def t78431 : CertTree := (.branch false t117337 [(3,t117338),(5,t117339),(8,t117340)])
theorem t78431_ok : checkTreeNode 12 85 10 [4,7,9,0,1,0,6,8,0,3,2] [] [] t78431 = true := by
  dsimp only [t78431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117337_ok,t117338_ok,t117339_ok,t117340_ok]
  decide +kernel
def t78430 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78430_ok : checkTreeNode 12 85 10 [4,7,0,0,1,0,6,8,0,3,2] [9] [] t78430 = true := by
  decide +kernel
def t78429 : CertTree := (.branch false t117333 [(3,t117334),(5,t117335),(7,t117336)])
theorem t78429_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,6,0,9,3,2] [] [] t78429 = true := by
  dsimp only [t78429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117333_ok,t117334_ok,t117335_ok,t117336_ok]
  decide +kernel
def t78428 : CertTree := (.conflictDup 1 3 6 8)
theorem t78428_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,6,9,0,3,2] [] [] t78428 = true := by
  decide +kernel
def t78427 : CertTree := (.conflictDup 1 3 5 7)
theorem t78427_ok : checkTreeNode 12 85 10 [4,7,8,0,1,9,6,0,0,3,2] [] [] t78427 = true := by
  decide +kernel
def t78426 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78426_ok : checkTreeNode 12 85 10 [4,7,8,9,1,0,6,0,0,3,2] [] [] t78426 = true := by
  decide +kernel
def t78425 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78425_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,6,0,0,3,2] [9] [] t78425 = true := by
  decide +kernel
def t78424 : CertTree := (.conflictDup 0 2 8 10)
theorem t78424_ok : checkTreeNode 12 85 10 [4,8,0,0,1,6,0,0,9,3,2] [] [] t78424 = true := by
  decide +kernel
def t78423 : CertTree := (.dual 10000 [(351,p 0xb9694172ce61672913c618830c2),(263,p 0xb96941120e610728d34518818c2),(526,p 0xb9694111ce60e728d2c318818c2)] [])
theorem t78423_ok : checkTreeNode 12 85 10 [4,8,0,0,1,6,0,9,0,3,2] [] [] t78423 = true := by
  decide +kernel
def t78422 : CertTree := (.dual 9997 [(370,p 0xbae5a0e2d061682913c618830c2),(1482,p 0x2e890838d1c318818c2),(741,p 0x842018c6)] [])
theorem t78422_ok : checkTreeNode 12 85 10 [4,8,0,0,1,6,9,0,0,3,2] [] [] t78422 = true := by
  decide +kernel
def t78421 : CertTree := (.dual 9998 [(476,p 0xbaeb94730839441c834618830c2),(476,p 0xbae890730739439c834518820c2),(953,p 0xaa239ce)] [])
theorem t78421_ok : checkTreeNode 12 85 10 [4,8,0,9,1,6,0,0,0,3,2] [] [] t78421 = true := by
  decide +kernel
def t78420 : CertTree := (.branch false t117328 [(3,t117329),(6,t117330),(7,t117331),(8,t117332)])
theorem t78420_ok : checkTreeNode 12 85 10 [4,8,9,0,1,6,0,0,0,3,2] [] [] t78420 = true := by
  dsimp only [t78420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117328_ok,t117329_ok,t117330_ok,t117331_ok,t117332_ok]
  decide +kernel
def t78419 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78419_ok : checkTreeNode 12 85 10 [4,8,0,0,1,6,0,0,0,3,2] [9] [] t78419 = true := by
  decide +kernel
def t78418 : CertTree := (.conflictDup 1 3 8 11)
theorem t78418_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,0,7,9,3,2] [] [] t78418 = true := by
  decide +kernel
def t78417 : CertTree := (.branch false t117324 [(3,t117325),(5,t117326),(8,t117327)])
theorem t78417_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,9,7,0,3,2] [] [] t78417 = true := by
  dsimp only [t78417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117324_ok,t117325_ok,t117326_ok,t117327_ok]
  decide +kernel
def t78416 : CertTree := (.advance 4 6 t117323)
theorem t78416_ok : checkTreeNode 12 85 10 [4,8,6,0,1,9,0,7,0,3,2] [] [] t78416 = true := by
  dsimp only [t78416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117323_ok]
  decide +kernel
def t78415 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78415_ok : checkTreeNode 12 85 10 [4,8,6,9,1,0,0,7,0,3,2] [] [] t78415 = true := by
  decide +kernel
def t78414 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78414_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,0,7,0,3,2] [9] [] t78414 = true := by
  decide +kernel
def t78413 : CertTree := (.conflictDup 1 3 8 11)
theorem t78413_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,7,0,9,3,2] [] [] t78413 = true := by
  decide +kernel
def t78412 : CertTree := (.branch false t117319 [(3,t117320),(5,t117321),(8,t117322)])
theorem t78412_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,7,9,0,3,2] [] [] t78412 = true := by
  dsimp only [t78412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117319_ok,t117320_ok,t117321_ok,t117322_ok]
  decide +kernel
def t78411 : CertTree := (.dual 10006 [(417,p 0x5d72d0716830b41489041872083902),(1250,p 0x1744841c2908)] [])
theorem t78411_ok : checkTreeNode 12 85 10 [4,8,6,0,1,9,7,0,0,3,2] [] [] t78411 = true := by
  decide +kernel
def t78410 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78410_ok : checkTreeNode 12 85 10 [4,8,6,9,1,0,7,0,0,3,2] [] [] t78410 = true := by
  decide +kernel
def t78409 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78409_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,7,0,0,3,2] [9] [] t78409 = true := by
  decide +kernel
def t78408 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(833,p 0x133c739839ca14840e1882)] [])
theorem t78408_ok : checkTreeNode 12 85 10 [4,0,6,0,1,7,0,0,9,3,2] [] [] t78408 = true := by
  decide +kernel
def t78407 : CertTree := (.dual 10006 [(417,p 0xb9694172ce61672911c831a3082),(625,p 0xb9694111ce60e728d18830e1882)] [])
theorem t78407_ok : checkTreeNode 12 85 10 [4,0,6,0,1,7,0,9,0,3,2] [] [] t78407 = true := by
  decide +kernel
def t78406 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061682911c831e3082),(159,p 0x2e890838d14830e1882),(794,p 0xba2420e14840e1882)] [])
theorem t78406_ok : checkTreeNode 12 85 10 [4,0,6,0,1,7,9,0,0,3,2] [] [] t78406 = true := by
  decide +kernel
def t78405 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t78405_ok : checkTreeNode 12 85 10 [4,0,6,9,1,7,0,0,0,3,2] [] [] t78405 = true := by
  decide +kernel
def t78404 : CertTree := (.branch false t117314 [(3,t117315),(6,t117316),(7,t117317),(8,t117318)])
theorem t78404_ok : checkTreeNode 12 85 10 [4,9,6,0,1,7,0,0,0,3,2] [] [] t78404 = true := by
  dsimp only [t78404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117314_ok,t117315_ok,t117316_ok,t117317_ok,t117318_ok]
  decide +kernel
def t78403 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t78403_ok : checkTreeNode 12 85 10 [4,0,6,0,1,7,0,0,0,3,2] [9] [] t78403 = true := by
  decide +kernel
def t78402 : CertTree := (.conflictDup 0 3 7 9)
theorem t78402_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,0,8,9,3,2] [] [] t78402 = true := by
  decide +kernel
def t78401 : CertTree := (.conflictDup 0 3 6 8)
theorem t78401_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,9,8,0,3,2] [] [] t78401 = true := by
  decide +kernel
def t78400 : CertTree := (.advance 4 6 t117313)
theorem t78400_ok : checkTreeNode 12 85 10 [4,7,6,0,1,9,0,8,0,3,2] [] [] t78400 = true := by
  dsimp only [t78400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117313_ok]
  decide +kernel
def t78399 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78399_ok : checkTreeNode 12 85 10 [4,7,6,9,1,0,0,8,0,3,2] [] [] t78399 = true := by
  decide +kernel
def t78398 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78398_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,0,8,0,3,2] [9] [] t78398 = true := by
  decide +kernel
def t78397 : CertTree := (.dual 10001 [(1667,p 0xb90838f1cc5162906),(1666,p 0x42103463142908)] [])
theorem t78397_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,8,0,9,3,2] [] [] t78397 = true := by
  decide +kernel
def t78396 : CertTree := (.conflictDup 0 3 6 8)
theorem t78396_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,8,9,0,3,2] [] [] t78396 = true := by
  decide +kernel
def t78395 : CertTree := (.conflictDup 0 3 5 7)
theorem t78395_ok : checkTreeNode 12 85 10 [4,7,6,0,1,9,8,0,0,3,2] [] [] t78395 = true := by
  decide +kernel
def t78394 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78394_ok : checkTreeNode 12 85 10 [4,7,6,9,1,0,8,0,0,3,2] [] [] t78394 = true := by
  decide +kernel
def t78393 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78393_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,8,0,0,3,2] [9] [] t78393 = true := by
  decide +kernel
def t78392 : CertTree := (.branch false t117308 [(3,t117309),(6,t117310),(7,t117311),(8,t117312)])
theorem t78392_ok : checkTreeNode 12 85 10 [4,7,6,0,1,8,0,0,0,3,2] [] [] t78392 = true := by
  dsimp only [t78392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117308_ok,t117309_ok,t117310_ok,t117311_ok,t117312_ok]
  decide +kernel
def t42628 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t42628_ok : checkTreeNode 12 85 9 [4,0,0,0,1,0,6,8,7,3,2] [] [] t42628 = true := by
  decide +kernel
def t42627 : CertTree := (.dual 41 [(2,p 0x5cb41c5a0c2d052679e3082),(1,p 0x1121071a38e1882),(1,p 0x1121071638e1882),(1,p 0x21081638a1082)] [])
theorem t42627_ok : checkTreeNode 12 85 9 [4,0,0,0,1,8,6,0,7,3,2] [] [] t42627 = true := by
  decide +kernel
def t42626 : CertTree := (.dual 5001 [(484,p 0x5cb41c89062873106962882),(161,p 0x42103c731438a1082)] [])
theorem t42626_ok : checkTreeNode 12 85 9 [4,0,0,8,1,0,6,0,7,3,2] [] [] t42626 = true := by
  decide +kernel
def t42625 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42625_ok : checkTreeNode 12 85 9 [4,0,8,0,1,0,6,0,7,3,2] [] [] t42625 = true := by
  decide +kernel
def t42624 : CertTree := (.conflictDup 0 2 8 11)
theorem t42624_ok : checkTreeNode 12 85 9 [4,8,0,0,1,0,6,0,7,3,2] [] [] t42624 = true := by
  decide +kernel
def t42623 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42623_ok : checkTreeNode 12 85 9 [4,0,0,0,1,0,6,0,7,3,2] [8] [] t42623 = true := by
  decide +kernel
def t42622 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42622_ok : checkTreeNode 12 85 9 [4,0,7,0,1,0,6,0,8,3,2] [] [] t42622 = true := by
  decide +kernel
def t42621 : CertTree := (.dual 16 [(1,p 0xb96940b49c890628f1883162882),(1,p 0xb96940949c890628d14830e1882)] [])
theorem t42621_ok : checkTreeNode 12 85 9 [4,0,7,0,1,0,6,8,0,3,2] [] [] t42621 = true := by
  decide +kernel
def t42620 : CertTree := (.dual 41 [(2,p 0xbae5a0e2d061682931c831e3082),(1,p 0xba2420e18840e1882),(1,p 0xba2420e14840e1882),(1,p 0x2e421014840a1082)] [])
theorem t42620_ok : checkTreeNode 12 85 9 [4,0,7,0,1,8,6,0,0,3,2] [] [] t42620 = true := by
  decide +kernel
def t42619 : CertTree := (.dual 10002 [(531,p 0xbae5a0e4c8314398818c3162882),(439,p 0xbae4a0e447314398818c3162882),(151,p 0x1729081a318a18c40a1082),(19,p 0x1725081a318a18c40a1082),(15,p 0x1525081a318a18c40a1082),(19,p 0x1521081a318a18c40a1082),(351,p 0x2a421018c60a1082),(195,p 0x421018c60a1082),(20,p 0x18c60a1082),(351,p 0xa1082)] [])
theorem t42619_ok : checkTreeNode 12 85 9 [4,0,7,8,1,0,6,0,0,3,2] [] [] t42619 = true := by
  decide +kernel
def t42618 : CertTree := (.branch false t78435 [(3,t78436),(5,t78437),(7,t78438),(8,t78439)])
theorem t42618_ok : checkTreeNode 12 85 9 [4,8,7,0,1,0,6,0,0,3,2] [] [] t42618 = true := by
  dsimp only [t42618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78435_ok,t78436_ok,t78437_ok,t78438_ok,t78439_ok]
  decide +kernel
def t42617 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42617_ok : checkTreeNode 12 85 9 [4,0,7,0,1,0,6,0,0,3,2] [8] [] t42617 = true := by
  decide +kernel
def t42616 : CertTree := (.conflictDup 0 2 8 10)
theorem t42616_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,6,0,8,3,2] [] [] t42616 = true := by
  decide +kernel
def t42615 : CertTree := (.branch false t78430 [(2,t78431),(3,t78432),(5,t78433),(8,t78434)])
theorem t42615_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,6,8,0,3,2] [] [] t42615 = true := by
  dsimp only [t42615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78430_ok,t78431_ok,t78432_ok,t78433_ok,t78434_ok]
  decide +kernel
def t42614 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061682913c718838c2),(953,p 0x2e890838b1c318818c2)] [])
theorem t42614_ok : checkTreeNode 12 85 9 [4,7,0,0,1,8,6,0,0,3,2] [] [] t42614 = true := by
  decide +kernel
def t42613 : CertTree := (.dual 10004 [(938,p 0xbae5a0e448314398834518828c2),(78,p 0xba2420e3c731431882c318818c2),(234,p 0x1744841c78e628631018c6),(625,p 0x4a52)] [])
theorem t42613_ok : checkTreeNode 12 85 9 [4,7,0,8,1,0,6,0,0,3,2] [] [] t42613 = true := by
  decide +kernel
def t42612 : CertTree := (.branch false t78425 [(3,t78426),(5,t78427),(7,t78428),(8,t78429)])
theorem t42612_ok : checkTreeNode 12 85 9 [4,7,8,0,1,0,6,0,0,3,2] [] [] t42612 = true := by
  dsimp only [t42612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78425_ok,t78426_ok,t78427_ok,t78428_ok,t78429_ok]
  decide +kernel
def t42611 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42611_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,6,0,0,3,2] [8] [] t42611 = true := by
  decide +kernel
def t42610 : CertTree := (.dual 10001 [(417,p 0xba241cc20e51a58e1882),(416,p 0xba239cc1ce51a58e1882),(417,p 0xaa239cc1ce51a58e1882),(417,p 0xaa239cc1ce51a38e1882),(833,p 0x99e39cc1ce51a38e1882)] [])
theorem t42610_ok : checkTreeNode 12 85 9 [4,0,0,0,1,6,0,0,8,3,2] [] [] t42610 = true := by
  decide +kernel
def t42609 : CertTree := (.dual 10004 [(152,p 0x172d282e59cc2ce52279a3082),(454,p 0x172d282e49cc24e51e69a2882),(455,p 0x172d282239cc1ce51a58e1882)] [])
theorem t42609_ok : checkTreeNode 12 85 9 [4,0,0,0,1,6,0,8,0,3,2] [] [] t42609 = true := by
  decide +kernel
def t42608 : CertTree := (.dual 41 [(2,p 0x175cb41c5a0c2d052679e3082),(1,p 0x5d121071a38e1882),(1,p 0x5d121071638e1882),(1,p 0x1721081638a1082)] [])
theorem t42608_ok : checkTreeNode 12 85 9 [4,0,0,0,1,6,8,0,0,3,2] [] [] t42608 = true := by
  decide +kernel
def t42607 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t42607_ok : checkTreeNode 12 85 9 [4,0,0,8,1,6,0,0,0,3,2] [] [] t42607 = true := by
  decide +kernel
def t42606 : CertTree := (.dual 9995 [(333,p 0x175d72ce61672911c831a3082),(1000,p 0x175511ce60e728d14830e1882)] [])
theorem t42606_ok : checkTreeNode 12 85 9 [4,0,8,0,1,6,0,0,0,3,2] [] [] t42606 = true := by
  decide +kernel
def t42605 : CertTree := (.branch false t78419 [(2,t78420),(3,t78421),(6,t78422),(7,t78423),(8,t78424)])
theorem t42605_ok : checkTreeNode 12 85 9 [4,8,0,0,1,6,0,0,0,3,2] [] [] t42605 = true := by
  dsimp only [t42605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78419_ok,t78420_ok,t78421_ok,t78422_ok,t78423_ok,t78424_ok]
  decide +kernel
def t42604 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t42604_ok : checkTreeNode 12 85 9 [4,0,0,0,1,6,0,0,0,3,2] [8] [] t42604 = true := by
  decide +kernel
def t42603 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42603_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,0,7,8,3,2] [] [] t42603 = true := by
  decide +kernel
def t42602 : CertTree := (.dual 16 [(1,p 0xb96940b49c890628f1883162882),(1,p 0xb96940949c890628d14830e1882)] [])
theorem t42602_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,8,7,0,3,2] [] [] t42602 = true := by
  decide +kernel
def t42601 : CertTree := (.dual 25 [(1,p 0xb96941320e610728d1883162882),(3,p 0xb96941120e610728d14830e1882),(5,p 0x1084)] [])
theorem t42601_ok : checkTreeNode 12 85 9 [4,0,6,0,1,8,0,7,0,3,2] [] [] t42601 = true := by
  decide +kernel
def t42600 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t42600_ok : checkTreeNode 12 85 9 [4,0,6,8,1,0,0,7,0,3,2] [] [] t42600 = true := by
  decide +kernel
def t42599 : CertTree := (.branch false t78414 [(3,t78415),(5,t78416),(6,t78417),(8,t78418)])
theorem t42599_ok : checkTreeNode 12 85 9 [4,8,6,0,1,0,0,7,0,3,2] [] [] t42599 = true := by
  dsimp only [t42599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78414_ok,t78415_ok,t78416_ok,t78417_ok,t78418_ok]
  decide +kernel
def t42598 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42598_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,0,7,0,3,2] [8] [] t42598 = true := by
  decide +kernel
def t42597 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42597_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,7,0,8,3,2] [] [] t42597 = true := by
  decide +kernel
def t42596 : CertTree := (.dual 16 [(1,p 0xb96940b49c890628f1883162882),(1,p 0xb96940949c890628d14830e1882)] [])
theorem t42596_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,7,8,0,3,2] [] [] t42596 = true := by
  decide +kernel
def t42595 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t42595_ok : checkTreeNode 12 85 9 [4,0,6,0,1,8,7,0,0,3,2] [] [] t42595 = true := by
  decide +kernel
def t42594 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42594_ok : checkTreeNode 12 85 9 [4,0,6,8,1,0,7,0,0,3,2] [] [] t42594 = true := by
  decide +kernel
def t42593 : CertTree := (.branch false t78409 [(3,t78410),(5,t78411),(7,t78412),(8,t78413)])
theorem t42593_ok : checkTreeNode 12 85 9 [4,8,6,0,1,0,7,0,0,3,2] [] [] t42593 = true := by
  dsimp only [t42593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78409_ok,t78410_ok,t78411_ok,t78412_ok,t78413_ok]
  decide +kernel
def t42592 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42592_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,7,0,0,3,2] [8] [] t42592 = true := by
  decide +kernel
def t42591 : CertTree := (.branch false t78403 [(1,t78404),(3,t78405),(6,t78406),(7,t78407),(8,t78408)])
theorem t42591_ok : checkTreeNode 12 85 9 [4,0,6,0,1,7,0,0,0,3,2] [] [] t42591 = true := by
  dsimp only [t42591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78403_ok,t78404_ok,t78405_ok,t78406_ok,t78407_ok,t78408_ok]
  decide +kernel
def t42590 : CertTree := (.conflictDup 1 3 8 11)
theorem t42590_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,0,0,8,3,2] [] [] t42590 = true := by
  decide +kernel
def t42589 : CertTree := (.branch false t78398 [(3,t78399),(5,t78400),(6,t78401),(8,t78402)])
theorem t42589_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,0,8,0,3,2] [] [] t42589 = true := by
  dsimp only [t42589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78398_ok,t78399_ok,t78400_ok,t78401_ok,t78402_ok]
  decide +kernel
def t42588 : CertTree := (.branch false t78393 [(3,t78394),(5,t78395),(7,t78396),(8,t78397)])
theorem t42588_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,8,0,0,3,2] [] [] t42588 = true := by
  dsimp only [t42588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78393_ok,t78394_ok,t78395_ok,t78396_ok,t78397_ok]
  decide +kernel
def t42587 : CertTree := (.advance 4 6 t78392)
theorem t42587_ok : checkTreeNode 12 85 9 [4,7,6,0,1,8,0,0,0,3,2] [] [] t42587 = true := by
  dsimp only [t42587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78392_ok]
  decide +kernel
def t42586 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t42586_ok : checkTreeNode 12 85 9 [4,7,6,8,1,0,0,0,0,3,2] [] [] t42586 = true := by
  decide +kernel
def t42585 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42585_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,0,0,0,3,2] [8] [] t42585 = true := by
  decide +kernel
def t21360 : CertTree := (.branch false t42623 [(1,t42624),(2,t42625),(3,t42626),(5,t42627),(7,t42628)])
theorem t21360_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,6,0,7,3,2] [] [] t21360 = true := by
  dsimp only [t21360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42623_ok,t42624_ok,t42625_ok,t42626_ok,t42627_ok,t42628_ok]
  decide +kernel
def t21359 : CertTree := (.dual 10001 [(741,p 0x172d2816939320c51e6962882),(370,p 0x172d2812939120c51a58e1882)] [])
theorem t21359_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,6,7,0,3,2] [] [] t21359 = true := by
  decide +kernel
def t21358 : CertTree := (.dual 10006 [(385,p 0x175cb41c5a0c2d052289e3882),(77,p 0x175c941c420c21051e58e1882),(76,p 0x5d121071e38e1882),(1000,p 0x5d121071638e1882),(77,p 0x5d121071638e1082),(77,p 0x5d121071638a1082)] [])
theorem t21358_ok : checkTreeNode 12 85 8 [4,0,0,0,1,7,6,0,0,3,2] [] [] t21358 = true := by
  decide +kernel
def t21357 : CertTree := (.dual 10004 [(48,p 0x175cb41cb96628931079e3882),(914,p 0x175cb41c89062873106962882),(144,p 0xb4a478e628631038a1082),(577,p 0x94a41084)] [])
theorem t21357_ok : checkTreeNode 12 85 8 [4,0,0,7,1,0,6,0,0,3,2] [] [] t21357 = true := by
  decide +kernel
def t21356 : CertTree := (.branch false t42617 [(1,t42618),(3,t42619),(5,t42620),(7,t42621),(8,t42622)])
theorem t21356_ok : checkTreeNode 12 85 8 [4,0,7,0,1,0,6,0,0,3,2] [] [] t21356 = true := by
  dsimp only [t21356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42617_ok,t42618_ok,t42619_ok,t42620_ok,t42621_ok,t42622_ok]
  decide +kernel
def t21355 : CertTree := (.branch false t42611 [(2,t42612),(3,t42613),(5,t42614),(7,t42615),(8,t42616)])
theorem t21355_ok : checkTreeNode 12 85 8 [4,7,0,0,1,0,6,0,0,3,2] [] [] t21355 = true := by
  dsimp only [t21355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42611_ok,t42612_ok,t42613_ok,t42614_ok,t42615_ok,t42616_ok]
  decide +kernel
def t21354 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21354_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,6,0,0,3,2] [7] [] t21354 = true := by
  decide +kernel
def t21353 : CertTree := (.branch false t42604 [(1,t42605),(2,t42606),(3,t42607),(6,t42608),(7,t42609),(8,t42610)])
theorem t21353_ok : checkTreeNode 12 85 8 [4,0,0,0,1,6,0,0,0,3,2] [] [] t21353 = true := by
  dsimp only [t21353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42604_ok,t42605_ok,t42606_ok,t42607_ok,t42608_ok,t42609_ok,t42610_ok]
  decide +kernel
def t21352 : CertTree := (.dual 16 [(3,p 0xba278e628b14830e1882),(1,p 0x89e78e628b14830e1882)] [])
theorem t21352_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,0,0,7,3,2] [] [] t21352 = true := by
  decide +kernel
def t21351 : CertTree := (.branch false t42598 [(1,t42599),(3,t42600),(5,t42601),(6,t42602),(8,t42603)])
theorem t21351_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,0,7,0,3,2] [] [] t21351 = true := by
  dsimp only [t21351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42598_ok,t42599_ok,t42600_ok,t42601_ok,t42602_ok,t42603_ok]
  decide +kernel
def t21350 : CertTree := (.branch false t42592 [(1,t42593),(3,t42594),(5,t42595),(7,t42596),(8,t42597)])
theorem t21350_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,7,0,0,3,2] [] [] t21350 = true := by
  dsimp only [t21350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42592_ok,t42593_ok,t42594_ok,t42595_ok,t42596_ok,t42597_ok]
  decide +kernel
def t21349 : CertTree := (.advance 4 6 t42591)
theorem t21349_ok : checkTreeNode 12 85 8 [4,0,6,0,1,7,0,0,0,3,2] [] [] t21349 = true := by
  dsimp only [t21349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42591_ok]
  decide +kernel
def t21348 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t21348_ok : checkTreeNode 12 85 8 [4,0,6,7,1,0,0,0,0,3,2] [] [] t21348 = true := by
  decide +kernel
def t21347 : CertTree := (.branch false t42585 [(3,t42586),(5,t42587),(6,t42588),(7,t42589),(8,t42590)])
theorem t21347_ok : checkTreeNode 12 85 8 [4,7,6,0,1,0,0,0,0,3,2] [] [] t21347 = true := by
  dsimp only [t21347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42585_ok,t42586_ok,t42587_ok,t42588_ok,t42589_ok,t42590_ok]
  decide +kernel
def t21346 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t21346_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,0,0,0,3,2] [7] [] t21346 = true := by
  decide +kernel
def t10226 : CertTree := (.branch false t21354 [(1,t21355),(2,t21356),(3,t21357),(5,t21358),(7,t21359),(8,t21360)])
theorem t10226_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,6,0,0,3,2] [] [] t10226 = true := by
  dsimp only [t10226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21354_ok,t21355_ok,t21356_ok,t21357_ok,t21358_ok,t21359_ok,t21360_ok]
  decide +kernel
def t10225 : CertTree := (.advance 4 6 t21353)
theorem t10225_ok : checkTreeNode 12 85 7 [4,0,0,0,1,6,0,0,0,3,2] [] [] t10225 = true := by
  dsimp only [t10225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21353_ok]
  decide +kernel
def t10224 : CertTree := (.dual 9999 [(952,p 0x2ebae89062873106962882),(477,p 0x1744f34631438a1082),(1428,p 0x1084)] [])
theorem t10224_ok : checkTreeNode 12 85 7 [4,0,0,6,1,0,0,0,0,3,2] [] [] t10224 = true := by
  decide +kernel
def t10223 : CertTree := (.branch false t21346 [(1,t21347),(3,t21348),(5,t21349),(6,t21350),(7,t21351),(8,t21352)])
theorem t10223_ok : checkTreeNode 12 85 7 [4,0,6,0,1,0,0,0,0,3,2] [] [] t10223 = true := by
  dsimp only [t10223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21346_ok,t21347_ok,t21348_ok,t21349_ok,t21350_ok,t21351_ok,t21352_ok]
  decide +kernel
end Pure12L85
