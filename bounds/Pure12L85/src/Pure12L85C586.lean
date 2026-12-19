import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211168 : CertTree := (.conflictDup 3 5 8 11)
theorem t211168_ok : checkTreeNode 12 85 19 [1,4,6,18,3,13,9,8,7,12,2] [] [] t211168 = true := by
  decide +kernel
def t211167 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211167_ok : checkTreeNode 12 85 19 [1,4,6,0,3,13,9,8,7,12,2] [18] [] t211167 = true := by
  decide +kernel
def t211023 : CertTree := (.branch false t211167 [(3,t211168)])
theorem t211023_ok : checkTreeNode 12 85 18 [1,4,6,0,3,13,9,8,7,12,2] [] [] t211023 = true := by
  dsimp only [t211023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211167_ok,t211168_ok]
  decide +kernel
def t210569 : CertTree := (.advance 6 8 t211023)
theorem t210569_ok : checkTreeNode 12 85 17 [1,4,6,0,3,13,9,8,7,12,2] [] [] t210569 = true := by
  dsimp only [t210569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211023_ok]
  decide +kernel
def t209248 : CertTree := (.advance 4 6 t210569)
theorem t209248_ok : checkTreeNode 12 85 16 [1,4,6,0,3,13,9,8,7,12,2] [] [] t209248 = true := by
  dsimp only [t209248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210569_ok]
  decide +kernel
def t205121 : CertTree := (.advance 7 9 t209248)
theorem t205121_ok : checkTreeNode 12 85 15 [1,4,6,0,3,13,9,8,7,12,2] [] [] t205121 = true := by
  dsimp only [t205121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209248_ok]
  decide +kernel
def t205120 : CertTree := (.conflictDup 6 8 8 10)
theorem t205120_ok : checkTreeNode 12 85 15 [1,4,6,0,3,9,7,14,8,13,2] [] [] t205120 = true := by
  decide +kernel
def t205119 : CertTree := (.conflictDup 2 5 8 11)
theorem t205119_ok : checkTreeNode 12 85 15 [1,4,6,14,3,9,7,0,8,13,2] [] [] t205119 = true := by
  decide +kernel
def t205118 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t205118_ok : checkTreeNode 12 85 15 [1,4,6,0,3,9,7,0,8,13,2] [14] [] t205118 = true := by
  decide +kernel
def t205117 : CertTree := (.conflictDup 5 7 9 11)
theorem t205117_ok : checkTreeNode 12 85 15 [1,4,6,0,3,9,7,13,8,14,2] [] [] t205117 = true := by
  decide +kernel
def t205116 : CertTree := (.conflictDup 0 5 6 9)
theorem t205116_ok : checkTreeNode 12 85 15 [1,4,6,14,3,9,7,13,8,0,2] [] [] t205116 = true := by
  decide +kernel
def t205115 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t205115_ok : checkTreeNode 12 85 15 [1,4,6,0,3,9,7,13,8,0,2] [14] [] t205115 = true := by
  decide +kernel
def t194271 : CertTree := (.advance 9 11 t205121)
theorem t194271_ok : checkTreeNode 12 85 14 [1,4,6,0,3,13,9,8,7,12,2] [] [] t194271 = true := by
  dsimp only [t194271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205121_ok]
  decide +kernel
def t194270 : CertTree := (.conflictDup 2 4 8 10)
theorem t194270_ok : checkTreeNode 12 85 14 [1,4,6,13,3,0,9,8,7,12,2] [] [] t194270 = true := by
  decide +kernel
def t194269 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194269_ok : checkTreeNode 12 85 14 [1,4,6,0,3,0,9,8,7,12,2] [13] [] t194269 = true := by
  decide +kernel
def t194268 : CertTree := (.conflictDup 5 7 8 11)
theorem t194268_ok : checkTreeNode 12 85 14 [1,4,6,0,3,13,8,9,7,12,2] [] [] t194268 = true := by
  decide +kernel
def t194267 : CertTree := (.conflictDup 2 4 8 10)
theorem t194267_ok : checkTreeNode 12 85 14 [1,4,6,13,3,0,8,9,7,12,2] [] [] t194267 = true := by
  decide +kernel
def t194266 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194266_ok : checkTreeNode 12 85 14 [1,4,6,0,3,0,8,9,7,12,2] [13] [] t194266 = true := by
  decide +kernel
def t194265 : CertTree := (.conflictDup 4 6 9 11)
theorem t194265_ok : checkTreeNode 12 85 14 [1,4,6,0,3,12,8,9,7,13,2] [] [] t194265 = true := by
  decide +kernel
def t194264 : CertTree := (.conflictDup 3 5 7 9)
theorem t194264_ok : checkTreeNode 12 85 14 [1,4,6,13,3,12,8,9,7,0,2] [] [] t194264 = true := by
  decide +kernel
def t194263 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t194263_ok : checkTreeNode 12 85 14 [1,4,6,0,3,12,8,9,7,0,2] [13] [] t194263 = true := by
  decide +kernel
def t194262 : CertTree := (.conflictDup 4 7 8 10)
theorem t194262_ok : checkTreeNode 12 85 14 [1,4,6,0,3,9,8,0,7,13,2] [] [] t194262 = true := by
  decide +kernel
def t194261 : CertTree := (.conflictDup 4 7 7 9)
theorem t194261_ok : checkTreeNode 12 85 14 [1,4,6,0,3,9,8,13,7,0,2] [] [] t194261 = true := by
  decide +kernel
def t194260 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t194260_ok : checkTreeNode 12 85 14 [1,4,6,13,3,9,8,0,7,0,2] [] [] t194260 = true := by
  decide +kernel
def t194259 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t194259_ok : checkTreeNode 12 85 14 [1,4,6,0,3,9,8,0,7,0,2] [13] [] t194259 = true := by
  decide +kernel
def t194258 : CertTree := (.conflictDup 5 7 8 11)
theorem t194258_ok : checkTreeNode 12 85 14 [1,4,6,0,3,13,9,7,8,12,2] [] [] t194258 = true := by
  decide +kernel
def t194257 : CertTree := (.conflictDup 2 5 8 11)
theorem t194257_ok : checkTreeNode 12 85 14 [1,4,6,13,3,0,9,7,8,12,2] [] [] t194257 = true := by
  decide +kernel
def t194256 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194256_ok : checkTreeNode 12 85 14 [1,4,6,0,3,0,9,7,8,12,2] [13] [] t194256 = true := by
  decide +kernel
def t194255 : CertTree := (.conflictDup 5 7 8 10)
theorem t194255_ok : checkTreeNode 12 85 14 [1,4,6,0,3,13,8,7,9,12,2] [] [] t194255 = true := by
  decide +kernel
def t194254 : CertTree := (.conflictDup 1 4 8 11)
theorem t194254_ok : checkTreeNode 12 85 14 [1,4,6,13,3,0,8,7,9,12,2] [] [] t194254 = true := by
  decide +kernel
def t194253 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194253_ok : checkTreeNode 12 85 14 [1,4,6,0,3,0,8,7,9,12,2] [13] [] t194253 = true := by
  decide +kernel
def t194252 : CertTree := (.conflictDup 5 7 8 10)
theorem t194252_ok : checkTreeNode 12 85 14 [1,4,6,0,3,13,7,9,8,12,2] [] [] t194252 = true := by
  decide +kernel
def t194251 : CertTree := (.conflictDup 2 5 8 11)
theorem t194251_ok : checkTreeNode 12 85 14 [1,4,6,13,3,0,7,9,8,12,2] [] [] t194251 = true := by
  decide +kernel
def t194250 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194250_ok : checkTreeNode 12 85 14 [1,4,6,0,3,0,7,9,8,12,2] [13] [] t194250 = true := by
  decide +kernel
def t194249 : CertTree := (.conflictDup 4 6 9 11)
theorem t194249_ok : checkTreeNode 12 85 14 [1,4,6,0,3,12,7,9,8,13,2] [] [] t194249 = true := by
  decide +kernel
def t194248 : CertTree := (.conflictDup 0 4 6 9)
theorem t194248_ok : checkTreeNode 12 85 14 [1,4,6,13,3,12,7,9,8,0,2] [] [] t194248 = true := by
  decide +kernel
def t194247 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t194247_ok : checkTreeNode 12 85 14 [1,4,6,0,3,12,7,9,8,0,2] [13] [] t194247 = true := by
  decide +kernel
def t194246 : CertTree := (.branch false t205118 [(3,t205119),(7,t205120)])
theorem t194246_ok : checkTreeNode 12 85 14 [1,4,6,0,3,9,7,0,8,13,2] [] [] t194246 = true := by
  dsimp only [t194246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205118_ok,t205119_ok,t205120_ok]
  decide +kernel
def t194245 : CertTree := (.branch false t205115 [(3,t205116),(9,t205117)])
theorem t194245_ok : checkTreeNode 12 85 14 [1,4,6,0,3,9,7,13,8,0,2] [] [] t194245 = true := by
  dsimp only [t194245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205115_ok,t205116_ok,t205117_ok]
  decide +kernel
def t194244 : CertTree := (.conflictDup 3 5 5 7)
theorem t194244_ok : checkTreeNode 12 85 14 [1,4,6,13,3,9,7,0,8,0,2] [] [] t194244 = true := by
  decide +kernel
def t194243 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t194243_ok : checkTreeNode 12 85 14 [1,4,6,0,3,9,7,0,8,0,2] [13] [] t194243 = true := by
  decide +kernel
def t194242 : CertTree := (.conflictDup 4 7 8 11)
theorem t194242_ok : checkTreeNode 12 85 14 [1,4,6,0,3,13,7,8,9,12,2] [] [] t194242 = true := by
  decide +kernel
def t194241 : CertTree := (.conflictDup 1 4 8 11)
theorem t194241_ok : checkTreeNode 12 85 14 [1,4,6,13,3,0,7,8,9,12,2] [] [] t194241 = true := by
  decide +kernel
def t194240 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194240_ok : checkTreeNode 12 85 14 [1,4,6,0,3,0,7,8,9,12,2] [13] [] t194240 = true := by
  decide +kernel
def t172620 : CertTree := (.branch false t194269 [(3,t194270),(5,t194271)])
theorem t172620_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,9,8,7,12,2] [] [] t172620 = true := by
  dsimp only [t172620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194269_ok,t194270_ok,t194271_ok]
  decide +kernel
def t172619 : CertTree := (.conflictDup 4 6 7 9)
theorem t172619_ok : checkTreeNode 12 85 13 [1,4,6,0,3,12,9,8,7,0,2] [] [] t172619 = true := by
  decide +kernel
def t172618 : CertTree := (.conflictDup 3 5 7 9)
theorem t172618_ok : checkTreeNode 12 85 13 [1,4,6,12,3,0,9,8,7,0,2] [] [] t172618 = true := by
  decide +kernel
def t172617 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172617_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,9,8,7,0,2] [12] [] t172617 = true := by
  decide +kernel
def t172616 : CertTree := (.branch false t194266 [(3,t194267),(5,t194268)])
theorem t172616_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,8,9,7,12,2] [] [] t172616 = true := by
  dsimp only [t172616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194266_ok,t194267_ok,t194268_ok]
  decide +kernel
def t172615 : CertTree := (.branch false t194263 [(3,t194264),(9,t194265)])
theorem t172615_ok : checkTreeNode 12 85 13 [1,4,6,0,3,12,8,9,7,0,2] [] [] t172615 = true := by
  dsimp only [t172615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194263_ok,t194264_ok,t194265_ok]
  decide +kernel
def t172614 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c99062873103186),(3,p 0x5cb5245a904473143188),(3,p 0x172d491e318a),(1,p 0xb528318c)] [])
theorem t172614_ok : checkTreeNode 12 85 13 [1,4,6,12,3,0,8,9,7,0,2] [] [] t172614 = true := by
  decide +kernel
def t172613 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172613_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,8,9,7,0,2] [12] [] t172613 = true := by
  decide +kernel
def t172612 : CertTree := (.branch false t194259 [(3,t194260),(7,t194261),(9,t194262)])
theorem t172612_ok : checkTreeNode 12 85 13 [1,4,6,0,3,9,8,0,7,0,2] [] [] t172612 = true := by
  dsimp only [t172612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194259_ok,t194260_ok,t194261_ok,t194262_ok]
  decide +kernel
def t172611 : CertTree := (.branch false t194256 [(3,t194257),(5,t194258)])
theorem t172611_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,9,7,8,12,2] [] [] t172611 = true := by
  dsimp only [t172611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194256_ok,t194257_ok,t194258_ok]
  decide +kernel
def t172610 : CertTree := (.conflictDup 4 6 7 9)
theorem t172610_ok : checkTreeNode 12 85 13 [1,4,6,0,3,12,9,7,8,0,2] [] [] t172610 = true := by
  decide +kernel
def t172609 : CertTree := (.conflictDup 3 5 7 9)
theorem t172609_ok : checkTreeNode 12 85 13 [1,4,6,12,3,0,9,7,8,0,2] [] [] t172609 = true := by
  decide +kernel
def t172608 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172608_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,9,7,8,0,2] [12] [] t172608 = true := by
  decide +kernel
def t172607 : CertTree := (.branch false t194253 [(3,t194254),(5,t194255)])
theorem t172607_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,8,7,9,12,2] [] [] t172607 = true := by
  dsimp only [t172607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194253_ok,t194254_ok,t194255_ok]
  decide +kernel
def t172606 : CertTree := (.conflictDup 4 6 6 8)
theorem t172606_ok : checkTreeNode 12 85 13 [1,4,6,0,3,12,8,7,9,0,2] [] [] t172606 = true := by
  decide +kernel
def t172605 : CertTree := (.conflictDup 3 5 6 8)
theorem t172605_ok : checkTreeNode 12 85 13 [1,4,6,12,3,0,8,7,9,0,2] [] [] t172605 = true := by
  decide +kernel
def t172604 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172604_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,8,7,9,0,2] [12] [] t172604 = true := by
  decide +kernel
def t172603 : CertTree := (.branch false t194250 [(3,t194251),(5,t194252)])
theorem t172603_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,7,9,8,12,2] [] [] t172603 = true := by
  dsimp only [t172603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194250_ok,t194251_ok,t194252_ok]
  decide +kernel
def t172602 : CertTree := (.branch false t194247 [(3,t194248),(9,t194249)])
theorem t172602_ok : checkTreeNode 12 85 13 [1,4,6,0,3,12,7,9,8,0,2] [] [] t172602 = true := by
  dsimp only [t172602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194247_ok,t194248_ok,t194249_ok]
  decide +kernel
def t172601 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c99062873103186),(3,p 0x5cb5245a904473143188),(3,p 0x172d491e318a),(1,p 0xb528318c)] [])
theorem t172601_ok : checkTreeNode 12 85 13 [1,4,6,12,3,0,7,9,8,0,2] [] [] t172601 = true := by
  decide +kernel
def t172600 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172600_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,7,9,8,0,2] [12] [] t172600 = true := by
  decide +kernel
def t172599 : CertTree := (.branch false t194243 [(3,t194244),(7,t194245),(9,t194246)])
theorem t172599_ok : checkTreeNode 12 85 13 [1,4,6,0,3,9,7,0,8,0,2] [] [] t172599 = true := by
  dsimp only [t172599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194243_ok,t194244_ok,t194245_ok,t194246_ok]
  decide +kernel
def t172598 : CertTree := (.branch false t194240 [(3,t194241),(5,t194242)])
theorem t172598_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,7,8,9,12,2] [] [] t172598 = true := by
  dsimp only [t172598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194240_ok,t194241_ok,t194242_ok]
  decide +kernel
def t172597 : CertTree := (.conflictDup 4 6 6 8)
theorem t172597_ok : checkTreeNode 12 85 13 [1,4,6,0,3,12,7,8,9,0,2] [] [] t172597 = true := by
  decide +kernel
def t172596 : CertTree := (.conflictDup 3 5 6 8)
theorem t172596_ok : checkTreeNode 12 85 13 [1,4,6,12,3,0,7,8,9,0,2] [] [] t172596 = true := by
  decide +kernel
def t172595 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172595_ok : checkTreeNode 12 85 13 [1,4,6,0,3,0,7,8,9,0,2] [12] [] t172595 = true := by
  decide +kernel
def t138279 : CertTree := (.branch false t172617 [(3,t172618),(5,t172619),(9,t172620)])
theorem t138279_ok : checkTreeNode 12 85 12 [1,4,6,0,3,0,9,8,7,0,2] [] [] t138279 = true := by
  dsimp only [t138279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172617_ok,t172618_ok,t172619_ok,t172620_ok]
  decide +kernel
def t138278 : CertTree := (.branch false t172613 [(3,t172614),(5,t172615),(9,t172616)])
theorem t138278_ok : checkTreeNode 12 85 12 [1,4,6,0,3,0,8,9,7,0,2] [] [] t138278 = true := by
  dsimp only [t138278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172613_ok,t172614_ok,t172615_ok,t172616_ok]
  decide +kernel
def t138277 : CertTree := (.advance 4 6 t172612)
theorem t138277_ok : checkTreeNode 12 85 12 [1,4,6,0,3,9,8,0,7,0,2] [] [] t138277 = true := by
  dsimp only [t138277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172612_ok]
  decide +kernel
def t138276 : CertTree := (.branch false t172608 [(3,t172609),(5,t172610),(9,t172611)])
theorem t138276_ok : checkTreeNode 12 85 12 [1,4,6,0,3,0,9,7,8,0,2] [] [] t138276 = true := by
  dsimp only [t138276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172608_ok,t172609_ok,t172610_ok,t172611_ok]
  decide +kernel
def t138275 : CertTree := (.branch false t172604 [(3,t172605),(5,t172606),(9,t172607)])
theorem t138275_ok : checkTreeNode 12 85 12 [1,4,6,0,3,0,8,7,9,0,2] [] [] t138275 = true := by
  dsimp only [t138275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172604_ok,t172605_ok,t172606_ok,t172607_ok]
  decide +kernel
def t138274 : CertTree := (.branch false t172600 [(3,t172601),(5,t172602),(9,t172603)])
theorem t138274_ok : checkTreeNode 12 85 12 [1,4,6,0,3,0,7,9,8,0,2] [] [] t138274 = true := by
  dsimp only [t138274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172600_ok,t172601_ok,t172602_ok,t172603_ok]
  decide +kernel
def t138273 : CertTree := (.advance 4 6 t172599)
theorem t138273_ok : checkTreeNode 12 85 12 [1,4,6,0,3,9,7,0,8,0,2] [] [] t138273 = true := by
  dsimp only [t138273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172599_ok]
  decide +kernel
def t138272 : CertTree := (.branch false t172595 [(3,t172596),(5,t172597),(9,t172598)])
theorem t138272_ok : checkTreeNode 12 85 12 [1,4,6,0,3,0,7,8,9,0,2] [] [] t138272 = true := by
  dsimp only [t138272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172595_ok,t172596_ok,t172597_ok,t172598_ok]
  decide +kernel
def t99645 : CertTree := (.advance 0 3 t138279)
theorem t99645_ok : checkTreeNode 12 85 11 [1,4,6,0,3,0,9,8,7,0,2] [] [] t99645 = true := by
  dsimp only [t99645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138279_ok]
  decide +kernel
def t99644 : CertTree := (.advance 0 3 t138278)
theorem t99644_ok : checkTreeNode 12 85 11 [1,4,6,0,3,0,8,9,7,0,2] [] [] t99644 = true := by
  dsimp only [t99644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138278_ok]
  decide +kernel
def t99643 : CertTree := (.advance 0 3 t138277)
theorem t99643_ok : checkTreeNode 12 85 11 [1,4,6,0,3,9,8,0,7,0,2] [] [] t99643 = true := by
  dsimp only [t99643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138277_ok]
  decide +kernel
def t99642 : CertTree := (.advance 0 3 t138276)
theorem t99642_ok : checkTreeNode 12 85 11 [1,4,6,0,3,0,9,7,8,0,2] [] [] t99642 = true := by
  dsimp only [t99642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138276_ok]
  decide +kernel
def t99641 : CertTree := (.advance 0 3 t138275)
theorem t99641_ok : checkTreeNode 12 85 11 [1,4,6,0,3,0,8,7,9,0,2] [] [] t99641 = true := by
  dsimp only [t99641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138275_ok]
  decide +kernel
def t99640 : CertTree := (.advance 0 3 t138274)
theorem t99640_ok : checkTreeNode 12 85 11 [1,4,6,0,3,0,7,9,8,0,2] [] [] t99640 = true := by
  dsimp only [t99640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138274_ok]
  decide +kernel
def t99639 : CertTree := (.advance 0 3 t138273)
theorem t99639_ok : checkTreeNode 12 85 11 [1,4,6,0,3,9,7,0,8,0,2] [] [] t99639 = true := by
  dsimp only [t99639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138273_ok]
  decide +kernel
def t99638 : CertTree := (.advance 0 3 t138272)
theorem t99638_ok : checkTreeNode 12 85 11 [1,4,6,0,3,0,7,8,9,0,2] [] [] t99638 = true := by
  dsimp only [t99638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138272_ok]
  decide +kernel
def t61743 : CertTree := (.conflictDup 0 3 9 11)
theorem t61743_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,0,8,7,9,2] [] [] t61743 = true := by
  decide +kernel
def t61742 : CertTree := (.advance 1 3 t99645)
theorem t61742_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,9,8,7,0,2] [] [] t61742 = true := by
  dsimp only [t61742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99645_ok]
  decide +kernel
def t61741 : CertTree := (.dual 9998 [(714,p 0xb96a48b520992730839468c41852082902),(2857,p 0x16a50739c2108),(1429,p 0x39ce)] [])
theorem t61741_ok : checkTreeNode 12 85 10 [1,4,6,0,3,9,0,8,7,0,2] [] [] t61741 = true := by
  decide +kernel
def t61740 : CertTree := (.conflictDup 2 4 7 9)
theorem t61740_ok : checkTreeNode 12 85 10 [1,4,6,9,3,0,0,8,7,0,2] [] [] t61740 = true := by
  decide +kernel
def t61739 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t61739_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,0,8,7,0,2] [9] [] t61739 = true := by
  decide +kernel
def t61738 : CertTree := (.conflictDup 0 3 9 11)
theorem t61738_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,8,0,7,9,2] [] [] t61738 = true := by
  decide +kernel
def t61737 : CertTree := (.advance 1 3 t99644)
theorem t61737_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,8,9,7,0,2] [] [] t61737 = true := by
  dsimp only [t61737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99644_ok]
  decide +kernel
def t61736 : CertTree := (.advance 1 3 t99643)
theorem t61736_ok : checkTreeNode 12 85 10 [1,4,6,0,3,9,8,0,7,0,2] [] [] t61736 = true := by
  dsimp only [t61736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99643_ok]
  decide +kernel
def t61735 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61735_ok : checkTreeNode 12 85 10 [1,4,6,9,3,0,8,0,7,0,2] [] [] t61735 = true := by
  decide +kernel
def t61734 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t61734_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,8,0,7,0,2] [9] [] t61734 = true := by
  decide +kernel
def t61733 : CertTree := (.conflictDup 0 3 9 11)
theorem t61733_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,0,7,8,9,2] [] [] t61733 = true := by
  decide +kernel
def t61732 : CertTree := (.advance 1 3 t99642)
theorem t61732_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,9,7,8,0,2] [] [] t61732 = true := by
  dsimp only [t61732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99642_ok]
  decide +kernel
def t61731 : CertTree := (.dual 9998 [(714,p 0xb96a48b520992730839468c41852082902),(2857,p 0x16a50739c2108),(1429,p 0x39ce)] [])
theorem t61731_ok : checkTreeNode 12 85 10 [1,4,6,0,3,9,0,7,8,0,2] [] [] t61731 = true := by
  decide +kernel
def t61730 : CertTree := (.conflictDup 2 4 7 9)
theorem t61730_ok : checkTreeNode 12 85 10 [1,4,6,9,3,0,0,7,8,0,2] [] [] t61730 = true := by
  decide +kernel
def t61729 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t61729_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,0,7,8,0,2] [9] [] t61729 = true := by
  decide +kernel
def t61728 : CertTree := (.conflictDup 0 3 9 11)
theorem t61728_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,8,7,0,9,2] [] [] t61728 = true := by
  decide +kernel
def t61727 : CertTree := (.advance 1 3 t99641)
theorem t61727_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,8,7,9,0,2] [] [] t61727 = true := by
  dsimp only [t61727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99641_ok]
  decide +kernel
def t61726 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t61726_ok : checkTreeNode 12 85 10 [1,4,6,0,3,9,8,7,0,0,2] [] [] t61726 = true := by
  decide +kernel
def t61725 : CertTree := (.conflictDup 2 4 6 8)
theorem t61725_ok : checkTreeNode 12 85 10 [1,4,6,9,3,0,8,7,0,0,2] [] [] t61725 = true := by
  decide +kernel
def t61724 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t61724_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,8,7,0,0,2] [9] [] t61724 = true := by
  decide +kernel
def t61723 : CertTree := (.conflictDup 0 3 9 11)
theorem t61723_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,7,0,8,9,2] [] [] t61723 = true := by
  decide +kernel
def t61722 : CertTree := (.advance 1 3 t99640)
theorem t61722_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,7,9,8,0,2] [] [] t61722 = true := by
  dsimp only [t61722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99640_ok]
  decide +kernel
def t61721 : CertTree := (.advance 1 3 t99639)
theorem t61721_ok : checkTreeNode 12 85 10 [1,4,6,0,3,9,7,0,8,0,2] [] [] t61721 = true := by
  dsimp only [t61721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99639_ok]
  decide +kernel
def t61720 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61720_ok : checkTreeNode 12 85 10 [1,4,6,9,3,0,7,0,8,0,2] [] [] t61720 = true := by
  decide +kernel
def t61719 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t61719_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,7,0,8,0,2] [9] [] t61719 = true := by
  decide +kernel
def t61718 : CertTree := (.conflictDup 0 3 9 11)
theorem t61718_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,7,8,0,9,2] [] [] t61718 = true := by
  decide +kernel
def t61717 : CertTree := (.advance 1 3 t99638)
theorem t61717_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,7,8,9,0,2] [] [] t61717 = true := by
  dsimp only [t61717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99638_ok]
  decide +kernel
def t61716 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t61716_ok : checkTreeNode 12 85 10 [1,4,6,0,3,9,7,8,0,0,2] [] [] t61716 = true := by
  decide +kernel
def t61715 : CertTree := (.conflictDup 2 4 6 8)
theorem t61715_ok : checkTreeNode 12 85 10 [1,4,6,9,3,0,7,8,0,0,2] [] [] t61715 = true := by
  decide +kernel
def t61714 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t61714_ok : checkTreeNode 12 85 10 [1,4,6,0,3,0,7,8,0,0,2] [9] [] t61714 = true := by
  decide +kernel
def t32795 : CertTree := (.conflictDup 1 3 9 11)
theorem t32795_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,0,0,7,8,2] [] [] t32795 = true := by
  decide +kernel
def t32794 : CertTree := (.branch false t61739 [(3,t61740),(5,t61741),(6,t61742),(9,t61743)])
theorem t32794_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,0,8,7,0,2] [] [] t32794 = true := by
  dsimp only [t32794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61739_ok,t61740_ok,t61741_ok,t61742_ok,t61743_ok]
  decide +kernel
def t32793 : CertTree := (.branch false t61734 [(3,t61735),(5,t61736),(7,t61737),(9,t61738)])
theorem t32793_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,8,0,7,0,2] [] [] t32793 = true := by
  dsimp only [t32793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61734_ok,t61735_ok,t61736_ok,t61737_ok,t61738_ok]
  decide +kernel
def t32792 : CertTree := (.conflictDup 0 3 4 6)
theorem t32792_ok : checkTreeNode 12 85 9 [1,4,6,0,3,8,0,0,7,0,2] [] [] t32792 = true := by
  decide +kernel
def t32791 : CertTree := (.conflictDup 0 3 3 5)
theorem t32791_ok : checkTreeNode 12 85 9 [1,4,6,8,3,0,0,0,7,0,2] [] [] t32791 = true := by
  decide +kernel
def t32790 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t32790_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,0,0,7,0,2] [8] [] t32790 = true := by
  decide +kernel
def t32789 : CertTree := (.conflictDup 1 3 9 11)
theorem t32789_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,0,7,0,8,2] [] [] t32789 = true := by
  decide +kernel
def t32788 : CertTree := (.branch false t61729 [(3,t61730),(5,t61731),(6,t61732),(9,t61733)])
theorem t32788_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,0,7,8,0,2] [] [] t32788 = true := by
  dsimp only [t32788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61729_ok,t61730_ok,t61731_ok,t61732_ok,t61733_ok]
  decide +kernel
def t32787 : CertTree := (.branch false t61724 [(3,t61725),(5,t61726),(8,t61727),(9,t61728)])
theorem t32787_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,8,7,0,0,2] [] [] t32787 = true := by
  dsimp only [t32787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61724_ok,t61725_ok,t61726_ok,t61727_ok,t61728_ok]
  decide +kernel
def t32786 : CertTree := (.conflictDup 0 3 4 6)
theorem t32786_ok : checkTreeNode 12 85 9 [1,4,6,0,3,8,0,7,0,0,2] [] [] t32786 = true := by
  decide +kernel
def t32785 : CertTree := (.conflictDup 0 3 3 5)
theorem t32785_ok : checkTreeNode 12 85 9 [1,4,6,8,3,0,0,7,0,0,2] [] [] t32785 = true := by
  decide +kernel
def t32784 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t32784_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,0,7,0,0,2] [8] [] t32784 = true := by
  decide +kernel
def t32783 : CertTree := (.conflictDup 1 3 9 11)
theorem t32783_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,7,0,0,8,2] [] [] t32783 = true := by
  decide +kernel
def t32782 : CertTree := (.branch false t61719 [(3,t61720),(5,t61721),(7,t61722),(9,t61723)])
theorem t32782_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,7,0,8,0,2] [] [] t32782 = true := by
  dsimp only [t32782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61719_ok,t61720_ok,t61721_ok,t61722_ok,t61723_ok]
  decide +kernel
def t32781 : CertTree := (.branch false t61714 [(3,t61715),(5,t61716),(8,t61717),(9,t61718)])
theorem t32781_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,7,8,0,0,2] [] [] t32781 = true := by
  dsimp only [t32781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61714_ok,t61715_ok,t61716_ok,t61717_ok,t61718_ok]
  decide +kernel
def t32780 : CertTree := (.conflictDup 0 3 4 6)
theorem t32780_ok : checkTreeNode 12 85 9 [1,4,6,0,3,8,7,0,0,0,2] [] [] t32780 = true := by
  decide +kernel
def t32779 : CertTree := (.conflictDup 0 3 3 5)
theorem t32779_ok : checkTreeNode 12 85 9 [1,4,6,8,3,0,7,0,0,0,2] [] [] t32779 = true := by
  decide +kernel
def t32778 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t32778_ok : checkTreeNode 12 85 9 [1,4,6,0,3,0,7,0,0,0,2] [8] [] t32778 = true := by
  decide +kernel
def t16444 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t16444_ok : checkTreeNode 12 85 8 [1,4,6,0,3,0,0,0,0,7,2] [] [] t16444 = true := by
  decide +kernel
def t16443 : CertTree := (.branch false t32790 [(3,t32791),(5,t32792),(6,t32793),(7,t32794),(9,t32795)])
theorem t16443_ok : checkTreeNode 12 85 8 [1,4,6,0,3,0,0,0,7,0,2] [] [] t16443 = true := by
  dsimp only [t16443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32790_ok,t32791_ok,t32792_ok,t32793_ok,t32794_ok,t32795_ok]
  decide +kernel
def t16442 : CertTree := (.branch false t32784 [(3,t32785),(5,t32786),(6,t32787),(8,t32788),(9,t32789)])
theorem t16442_ok : checkTreeNode 12 85 8 [1,4,6,0,3,0,0,7,0,0,2] [] [] t16442 = true := by
  dsimp only [t16442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32784_ok,t32785_ok,t32786_ok,t32787_ok,t32788_ok,t32789_ok]
  decide +kernel
def t16441 : CertTree := (.branch false t32778 [(3,t32779),(5,t32780),(7,t32781),(8,t32782),(9,t32783)])
theorem t16441_ok : checkTreeNode 12 85 8 [1,4,6,0,3,0,7,0,0,0,2] [] [] t16441 = true := by
  dsimp only [t16441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32778_ok,t32779_ok,t32780_ok,t32781_ok,t32782_ok,t32783_ok]
  decide +kernel
def t16440 : CertTree := (.conflictDup 1 3 4 6)
theorem t16440_ok : checkTreeNode 12 85 8 [1,4,6,0,3,7,0,0,0,0,2] [] [] t16440 = true := by
  decide +kernel
def t16439 : CertTree := (.conflictDup 1 3 3 5)
theorem t16439_ok : checkTreeNode 12 85 8 [1,4,6,7,3,0,0,0,0,0,2] [] [] t16439 = true := by
  decide +kernel
def t16438 : CertTree := (.dual 48 [(2,p 0x5d75d74c831478c41852082902),(1,p 0x5d75d344731468a41842082102),(2,p 0x5d75d144731468841842082102),(3,p 0x5d74513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t16438_ok : checkTreeNode 12 85 8 [1,4,6,0,3,0,0,0,0,0,2] [7] [] t16438 = true := by
  decide +kernel
def t7619 : CertTree := (.branch false t16438 [(3,t16439),(5,t16440),(6,t16441),(7,t16442),(8,t16443),(9,t16444)])
theorem t7619_ok : checkTreeNode 12 85 7 [1,4,6,0,3,0,0,0,0,0,2] [] [] t7619 = true := by
  dsimp only [t7619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16438_ok,t16439_ok,t16440_ok,t16441_ok,t16442_ok,t16443_ok,t16444_ok]
  decide +kernel
end Pure12L85
