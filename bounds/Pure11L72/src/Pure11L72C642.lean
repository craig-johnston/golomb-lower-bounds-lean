import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220474 : CertTree := (.conflictDup 5 8 8 10)
theorem t220474_ok : checkTreeNode 11 72 15 [1,2,8,9,0,6,7,5,14,4] [] [] t220474 = true := by
  decide +kernel
def t220473 : CertTree := (.conflictDup 0 4 4 6)
theorem t220473_ok : checkTreeNode 11 72 15 [1,2,8,9,14,6,7,5,0,4] [] [] t220473 = true := by
  decide +kernel
def t220472 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t220472_ok : checkTreeNode 11 72 15 [1,2,8,9,0,6,7,5,0,4] [14] [] t220472 = true := by
  decide +kernel
def t208013 : CertTree := (.branch false t220472 [(4,t220473),(8,t220474)])
theorem t208013_ok : checkTreeNode 11 72 14 [1,2,8,9,0,6,7,5,0,4] [] [] t208013 = true := by
  dsimp only [t208013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220472_ok,t220473_ok,t220474_ok]
  decide +kernel
def t208012 : CertTree := (.conflictDup 2 4 7 10)
theorem t208012_ok : checkTreeNode 11 72 14 [1,2,7,13,8,6,12,5,11,4] [] [] t208012 = true := by
  decide +kernel
def t208011 : CertTree := (.dual 3 [(1,p 0x24420c2104)] [])
theorem t208011_ok : checkTreeNode 11 72 14 [1,2,7,0,8,6,12,5,11,4] [13] [] t208011 = true := by
  decide +kernel
def t208010 : CertTree := (.conflictDup 4 7 7 10)
theorem t208010_ok : checkTreeNode 11 72 14 [1,2,8,0,6,9,7,5,13,4] [] [] t208010 = true := by
  decide +kernel
def t208009 : CertTree := (.conflictDup 2 4 5 8)
theorem t208009_ok : checkTreeNode 11 72 14 [1,2,8,13,6,9,7,5,0,4] [] [] t208009 = true := by
  decide +kernel
def t208008 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208008_ok : checkTreeNode 11 72 14 [1,2,8,0,6,9,7,5,0,4] [13] [] t208008 = true := by
  decide +kernel
def t208007 : CertTree := (.conflictDup 2 4 8 10)
theorem t208007_ok : checkTreeNode 11 72 14 [1,2,8,9,6,0,7,5,13,4] [] [] t208007 = true := by
  decide +kernel
def t208006 : CertTree := (.conflictDup 1 5 5 8)
theorem t208006_ok : checkTreeNode 11 72 14 [1,2,8,9,6,13,7,5,0,4] [] [] t208006 = true := by
  decide +kernel
def t208005 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t208005_ok : checkTreeNode 11 72 14 [1,2,8,9,6,0,7,5,0,4] [13] [] t208005 = true := by
  decide +kernel
def t208004 : CertTree := (.conflictDup 2 6 6 10)
theorem t208004_ok : checkTreeNode 11 72 14 [1,2,7,12,6,8,13,5,11,4] [] [] t208004 = true := by
  decide +kernel
def t208003 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t208003_ok : checkTreeNode 11 72 14 [1,2,7,12,6,8,0,5,11,4] [13] [] t208003 = true := by
  decide +kernel
def t184331 : CertTree := (.advance 5 7 t208013)
theorem t184331_ok : checkTreeNode 11 72 13 [1,2,8,9,0,6,7,5,0,4] [] [] t184331 = true := by
  dsimp only [t184331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208013_ok]
  decide +kernel
def t184330 : CertTree := (.dual 4 [(4,p 0x2108)] [])
theorem t184330_ok : checkTreeNode 11 72 13 [1,2,8,0,7,6,9,5,12,4] [] [] t184330 = true := by
  decide +kernel
def t184329 : CertTree := (.conflictDup 2 4 5 8)
theorem t184329_ok : checkTreeNode 11 72 13 [1,2,8,12,7,6,9,5,0,4] [] [] t184329 = true := by
  decide +kernel
def t184328 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184328_ok : checkTreeNode 11 72 13 [1,2,8,0,7,6,9,5,0,4] [12] [] t184328 = true := by
  decide +kernel
def t184327 : CertTree := (.conflictDup 3 5 8 10)
theorem t184327_ok : checkTreeNode 11 72 13 [1,2,8,9,7,6,0,5,12,4] [] [] t184327 = true := by
  decide +kernel
def t184326 : CertTree := (.conflictDup 2 4 6 8)
theorem t184326_ok : checkTreeNode 11 72 13 [1,2,8,9,7,6,12,5,0,4] [] [] t184326 = true := by
  decide +kernel
def t184325 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184325_ok : checkTreeNode 11 72 13 [1,2,8,9,7,6,0,5,0,4] [12] [] t184325 = true := by
  decide +kernel
def t184324 : CertTree := (.conflictDup 4 6 7 9)
theorem t184324_ok : checkTreeNode 11 72 13 [1,2,7,0,11,6,8,5,12,4] [] [] t184324 = true := by
  decide +kernel
def t184323 : CertTree := (.conflictDup 2 4 5 8)
theorem t184323_ok : checkTreeNode 11 72 13 [1,2,7,12,11,6,8,5,0,4] [] [] t184323 = true := by
  decide +kernel
def t184322 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184322_ok : checkTreeNode 11 72 13 [1,2,7,0,11,6,8,5,0,4] [12] [] t184322 = true := by
  decide +kernel
def t184321 : CertTree := (.conflictDup 0 4 7 10)
theorem t184321_ok : checkTreeNode 11 72 13 [1,2,7,11,0,6,8,5,12,4] [] [] t184321 = true := by
  decide +kernel
def t184320 : CertTree := (.conflictDup 2 4 4 6)
theorem t184320_ok : checkTreeNode 11 72 13 [1,2,7,11,12,6,8,5,0,4] [] [] t184320 = true := by
  decide +kernel
def t184319 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t184319_ok : checkTreeNode 11 72 13 [1,2,7,11,0,6,8,5,0,4] [12] [] t184319 = true := by
  decide +kernel
def t184318 : CertTree := (.branch false t208011 [(3,t208012)])
theorem t184318_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,12,5,11,4] [] [] t184318 = true := by
  dsimp only [t184318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208011_ok,t208012_ok]
  decide +kernel
def t184317 : CertTree := (.conflictDup 3 5 7 10)
theorem t184317_ok : checkTreeNode 11 72 13 [1,2,7,12,8,6,0,5,11,4] [] [] t184317 = true := by
  decide +kernel
def t184316 : CertTree := (.dual 8 [(1,p 0xa90730739468a41842082102),(1,p 0x739c2108)] [])
theorem t184316_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,0,5,11,4] [12] [] t184316 = true := by
  decide +kernel
def t184315 : CertTree := (.conflictDup 6 8 8 10)
theorem t184315_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,11,5,12,4] [] [] t184315 = true := by
  decide +kernel
def t184314 : CertTree := (.conflictDup 0 4 5 8)
theorem t184314_ok : checkTreeNode 11 72 13 [1,2,7,12,8,6,11,5,0,4] [] [] t184314 = true := by
  decide +kernel
def t184313 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184313_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,11,5,0,4] [12] [] t184313 = true := by
  decide +kernel
def t184312 : CertTree := (.conflictDup 0 4 7 10)
theorem t184312_ok : checkTreeNode 11 72 13 [1,2,7,11,8,6,0,5,12,4] [] [] t184312 = true := by
  decide +kernel
def t184311 : CertTree := (.conflictDup 2 4 5 7)
theorem t184311_ok : checkTreeNode 11 72 13 [1,2,7,11,8,6,12,5,0,4] [] [] t184311 = true := by
  decide +kernel
def t184310 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184310_ok : checkTreeNode 11 72 13 [1,2,7,11,8,6,0,5,0,4] [12] [] t184310 = true := by
  decide +kernel
def t184309 : CertTree := (.branch false t208008 [(3,t208009),(8,t208010)])
theorem t184309_ok : checkTreeNode 11 72 13 [1,2,8,0,6,9,7,5,0,4] [] [] t184309 = true := by
  dsimp only [t184309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208008_ok,t208009_ok,t208010_ok]
  decide +kernel
def t184308 : CertTree := (.branch false t208005 [(5,t208006),(8,t208007)])
theorem t184308_ok : checkTreeNode 11 72 13 [1,2,8,9,6,0,7,5,0,4] [] [] t184308 = true := by
  dsimp only [t184308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208005_ok,t208006_ok,t208007_ok]
  decide +kernel
def t184307 : CertTree := (.conflictDup 5 7 8 10)
theorem t184307_ok : checkTreeNode 11 72 13 [1,2,8,0,6,7,9,5,12,4] [] [] t184307 = true := by
  decide +kernel
def t184306 : CertTree := (.conflictDup 1 4 4 7)
theorem t184306_ok : checkTreeNode 11 72 13 [1,2,8,12,6,7,9,5,0,4] [] [] t184306 = true := by
  decide +kernel
def t184305 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184305_ok : checkTreeNode 11 72 13 [1,2,8,0,6,7,9,5,0,4] [12] [] t184305 = true := by
  decide +kernel
def t184304 : CertTree := (.conflictDup 5 7 7 10)
theorem t184304_ok : checkTreeNode 11 72 13 [1,2,7,0,6,12,8,5,11,4] [] [] t184304 = true := by
  decide +kernel
def t184303 : CertTree := (.conflictDup 0 5 6 10)
theorem t184303_ok : checkTreeNode 11 72 13 [1,2,7,12,6,0,8,5,11,4] [] [] t184303 = true := by
  decide +kernel
def t184302 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184302_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,8,5,11,4] [12] [] t184302 = true := by
  decide +kernel
def t184301 : CertTree := (.conflictDup 4 6 7 9)
theorem t184301_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,8,5,12,4] [] [] t184301 = true := by
  decide +kernel
def t184300 : CertTree := (.conflictDup 2 4 5 7)
theorem t184300_ok : checkTreeNode 11 72 13 [1,2,7,12,6,11,8,5,0,4] [] [] t184300 = true := by
  decide +kernel
def t184299 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184299_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,8,5,0,4] [12] [] t184299 = true := by
  decide +kernel
def t184298 : CertTree := (.conflictDup 0 4 7 10)
theorem t184298_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,8,5,12,4] [] [] t184298 = true := by
  decide +kernel
def t184297 : CertTree := (.conflictDup 1 4 5 7)
theorem t184297_ok : checkTreeNode 11 72 13 [1,2,7,11,6,12,8,5,0,4] [] [] t184297 = true := by
  decide +kernel
def t184296 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t184296_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,8,5,0,4] [12] [] t184296 = true := by
  decide +kernel
def t184295 : CertTree := (.conflictDup 5 7 7 10)
theorem t184295_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,12,5,11,4] [] [] t184295 = true := by
  decide +kernel
def t184294 : CertTree := (.branch false t208003 [(6,t208004)])
theorem t184294_ok : checkTreeNode 11 72 13 [1,2,7,12,6,8,0,5,11,4] [] [] t184294 = true := by
  dsimp only [t184294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208003_ok,t208004_ok]
  decide +kernel
def t184293 : CertTree := (.dual 8 [(1,p 0xa90730739468a41842082102),(1,p 0x739c2108)] [])
theorem t184293_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,0,5,11,4] [12] [] t184293 = true := by
  decide +kernel
def t184292 : CertTree := (.conflictDup 6 8 8 10)
theorem t184292_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,11,5,12,4] [] [] t184292 = true := by
  decide +kernel
def t184291 : CertTree := (.conflictDup 2 4 5 7)
theorem t184291_ok : checkTreeNode 11 72 13 [1,2,7,12,6,8,11,5,0,4] [] [] t184291 = true := by
  decide +kernel
def t184290 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t184290_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,11,5,0,4] [12] [] t184290 = true := by
  decide +kernel
def t184289 : CertTree := (.conflictDup 0 4 7 10)
theorem t184289_ok : checkTreeNode 11 72 13 [1,2,7,11,6,8,0,5,12,4] [] [] t184289 = true := by
  decide +kernel
def t184288 : CertTree := (.conflictDup 3 5 6 8)
theorem t184288_ok : checkTreeNode 11 72 13 [1,2,7,11,6,8,12,5,0,4] [] [] t184288 = true := by
  decide +kernel
def t184287 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184287_ok : checkTreeNode 11 72 13 [1,2,7,11,6,8,0,5,0,4] [12] [] t184287 = true := by
  decide +kernel
def t152261 : CertTree := (.advance 6 8 t184331)
theorem t152261_ok : checkTreeNode 11 72 12 [1,2,8,9,0,6,7,5,0,4] [] [] t152261 = true := by
  dsimp only [t152261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184331_ok]
  decide +kernel
def t152260 : CertTree := (.branch false t184328 [(3,t184329),(8,t184330)])
theorem t152260_ok : checkTreeNode 11 72 12 [1,2,8,0,7,6,9,5,0,4] [] [] t152260 = true := by
  dsimp only [t152260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184328_ok,t184329_ok,t184330_ok]
  decide +kernel
def t152259 : CertTree := (.branch false t184325 [(6,t184326),(8,t184327)])
theorem t152259_ok : checkTreeNode 11 72 12 [1,2,8,9,7,6,0,5,0,4] [] [] t152259 = true := by
  dsimp only [t152259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184325_ok,t184326_ok,t184327_ok]
  decide +kernel
def t152258 : CertTree := (.dual 4 [(1,p 0xd24420c2104),(1,p 0x1a2108)] [])
theorem t152258_ok : checkTreeNode 11 72 12 [1,2,7,0,0,6,8,5,11,4] [] [] t152258 = true := by
  decide +kernel
def t152257 : CertTree := (.branch false t184322 [(3,t184323),(8,t184324)])
theorem t152257_ok : checkTreeNode 11 72 12 [1,2,7,0,11,6,8,5,0,4] [] [] t152257 = true := by
  dsimp only [t152257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184322_ok,t184323_ok,t184324_ok]
  decide +kernel
def t152256 : CertTree := (.branch false t184319 [(4,t184320),(8,t184321)])
theorem t152256_ok : checkTreeNode 11 72 12 [1,2,7,11,0,6,8,5,0,4] [] [] t152256 = true := by
  dsimp only [t152256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184319_ok,t184320_ok,t184321_ok]
  decide +kernel
def t152255 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152255_ok : checkTreeNode 11 72 12 [1,2,7,0,0,6,8,5,0,4] [11] [] t152255 = true := by
  decide +kernel
def t152254 : CertTree := (.branch false t184316 [(3,t184317),(6,t184318)])
theorem t152254_ok : checkTreeNode 11 72 12 [1,2,7,0,8,6,0,5,11,4] [] [] t152254 = true := by
  dsimp only [t152254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184316_ok,t184317_ok,t184318_ok]
  decide +kernel
def t152253 : CertTree := (.branch false t184313 [(3,t184314),(8,t184315)])
theorem t152253_ok : checkTreeNode 11 72 12 [1,2,7,0,8,6,11,5,0,4] [] [] t152253 = true := by
  dsimp only [t152253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184313_ok,t184314_ok,t184315_ok]
  decide +kernel
def t152252 : CertTree := (.branch false t184310 [(6,t184311),(8,t184312)])
theorem t152252_ok : checkTreeNode 11 72 12 [1,2,7,11,8,6,0,5,0,4] [] [] t152252 = true := by
  dsimp only [t152252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184310_ok,t184311_ok,t184312_ok]
  decide +kernel
def t152251 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152251_ok : checkTreeNode 11 72 12 [1,2,7,0,8,6,0,5,0,4] [11] [] t152251 = true := by
  decide +kernel
def t152250 : CertTree := (.conflictDup 2 4 8 10)
theorem t152250_ok : checkTreeNode 11 72 12 [1,2,7,8,0,6,0,5,11,4] [] [] t152250 = true := by
  decide +kernel
def t152249 : CertTree := (.conflictDup 1 4 5 7)
theorem t152249_ok : checkTreeNode 11 72 12 [1,2,7,8,0,6,11,5,0,4] [] [] t152249 = true := by
  decide +kernel
def t152248 : CertTree := (.conflictDup 1 4 4 6)
theorem t152248_ok : checkTreeNode 11 72 12 [1,2,7,8,11,6,0,5,0,4] [] [] t152248 = true := by
  decide +kernel
def t152247 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t152247_ok : checkTreeNode 11 72 12 [1,2,7,8,0,6,0,5,0,4] [11] [] t152247 = true := by
  decide +kernel
def t152246 : CertTree := (.advance 6 8 t184309)
theorem t152246_ok : checkTreeNode 11 72 12 [1,2,8,0,6,9,7,5,0,4] [] [] t152246 = true := by
  dsimp only [t152246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184309_ok]
  decide +kernel
def t152245 : CertTree := (.advance 6 8 t184308)
theorem t152245_ok : checkTreeNode 11 72 12 [1,2,8,9,6,0,7,5,0,4] [] [] t152245 = true := by
  dsimp only [t152245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184308_ok]
  decide +kernel
def t152244 : CertTree := (.branch false t184305 [(3,t184306),(8,t184307)])
theorem t152244_ok : checkTreeNode 11 72 12 [1,2,8,0,6,7,9,5,0,4] [] [] t152244 = true := by
  dsimp only [t152244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184305_ok,t184306_ok,t184307_ok]
  decide +kernel
def t152243 : CertTree := (.branch false t184302 [(3,t184303),(5,t184304)])
theorem t152243_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,8,5,11,4] [] [] t152243 = true := by
  dsimp only [t152243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184302_ok,t184303_ok,t184304_ok]
  decide +kernel
def t152242 : CertTree := (.branch false t184299 [(3,t184300),(8,t184301)])
theorem t152242_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,8,5,0,4] [] [] t152242 = true := by
  dsimp only [t152242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184299_ok,t184300_ok,t184301_ok]
  decide +kernel
def t152241 : CertTree := (.branch false t184296 [(5,t184297),(8,t184298)])
theorem t152241_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,8,5,0,4] [] [] t152241 = true := by
  dsimp only [t152241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184296_ok,t184297_ok,t184298_ok]
  decide +kernel
def t152240 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152240_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,8,5,0,4] [11] [] t152240 = true := by
  decide +kernel
def t152239 : CertTree := (.branch false t184293 [(3,t184294),(6,t184295)])
theorem t152239_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,0,5,11,4] [] [] t152239 = true := by
  dsimp only [t152239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184293_ok,t184294_ok,t184295_ok]
  decide +kernel
def t152238 : CertTree := (.branch false t184290 [(3,t184291),(8,t184292)])
theorem t152238_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,11,5,0,4] [] [] t152238 = true := by
  dsimp only [t152238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184290_ok,t184291_ok,t184292_ok]
  decide +kernel
def t152237 : CertTree := (.branch false t184287 [(6,t184288),(8,t184289)])
theorem t152237_ok : checkTreeNode 11 72 12 [1,2,7,11,6,8,0,5,0,4] [] [] t152237 = true := by
  dsimp only [t152237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184287_ok,t184288_ok,t184289_ok]
  decide +kernel
def t152236 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152236_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,0,5,0,4] [11] [] t152236 = true := by
  decide +kernel
def t114216 : CertTree := (.conflictDup 3 5 5 8)
theorem t114216_ok : checkTreeNode 11 72 11 [1,2,0,10,9,6,8,5,7,4] [] [] t114216 = true := by
  decide +kernel
def t114215 : CertTree := (.conflictDup 1 3 7 9)
theorem t114215_ok : checkTreeNode 11 72 11 [1,2,10,0,9,6,8,5,7,4] [] [] t114215 = true := by
  decide +kernel
def t114214 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t114214_ok : checkTreeNode 11 72 11 [1,2,0,0,9,6,8,5,7,4] [10] [] t114214 = true := by
  decide +kernel
def t114213 : CertTree := (.conflictDup 4 6 7 10)
theorem t114213_ok : checkTreeNode 11 72 11 [1,2,0,9,10,6,8,5,7,4] [] [] t114213 = true := by
  decide +kernel
def t114212 : CertTree := (.conflictDup 1 3 7 9)
theorem t114212_ok : checkTreeNode 11 72 11 [1,2,10,9,0,6,8,5,7,4] [] [] t114212 = true := by
  decide +kernel
def t114211 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114211_ok : checkTreeNode 11 72 11 [1,2,0,9,0,6,8,5,7,4] [10] [] t114211 = true := by
  decide +kernel
def t114210 : CertTree := (.conflictDup 5 7 7 10)
theorem t114210_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,10,5,7,4] [] [] t114210 = true := by
  decide +kernel
def t114209 : CertTree := (.conflictDup 1 3 7 9)
theorem t114209_ok : checkTreeNode 11 72 11 [1,2,10,9,8,6,0,5,7,4] [] [] t114209 = true := by
  decide +kernel
def t114208 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t114208_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,0,5,7,4] [10] [] t114208 = true := by
  decide +kernel
def t114207 : CertTree := (.conflictDup 4 6 7 10)
theorem t114207_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,9,5,7,4] [] [] t114207 = true := by
  decide +kernel
def t114206 : CertTree := (.conflictDup 1 3 7 9)
theorem t114206_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,9,5,7,4] [] [] t114206 = true := by
  decide +kernel
def t114205 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114205_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,9,5,7,4] [10] [] t114205 = true := by
  decide +kernel
def t114204 : CertTree := (.conflictDup 5 7 7 10)
theorem t114204_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,10,5,7,4] [] [] t114204 = true := by
  decide +kernel
def t114203 : CertTree := (.conflictDup 1 3 7 9)
theorem t114203_ok : checkTreeNode 11 72 11 [1,2,10,8,9,6,0,5,7,4] [] [] t114203 = true := by
  decide +kernel
def t114202 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t114202_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,0,5,7,4] [10] [] t114202 = true := by
  decide +kernel
def t114201 : CertTree := (.conflictDup 4 6 8 10)
theorem t114201_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,7,5,10,4] [] [] t114201 = true := by
  decide +kernel
def t114200 : CertTree := (.conflictDup 1 3 6 8)
theorem t114200_ok : checkTreeNode 11 72 11 [1,2,10,9,8,6,7,5,0,4] [] [] t114200 = true := by
  decide +kernel
def t114199 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114199_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,7,5,0,4] [10] [] t114199 = true := by
  decide +kernel
def t114198 : CertTree := (.conflictDup 4 6 7 9)
theorem t114198_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,7,5,10,4] [] [] t114198 = true := by
  decide +kernel
def t114197 : CertTree := (.conflictDup 1 3 6 8)
theorem t114197_ok : checkTreeNode 11 72 11 [1,2,10,8,9,6,7,5,0,4] [] [] t114197 = true := by
  decide +kernel
def t114196 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114196_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,7,5,0,4] [10] [] t114196 = true := by
  decide +kernel
def t114195 : CertTree := (.advance 0 3 t152261)
theorem t114195_ok : checkTreeNode 11 72 11 [1,2,8,9,0,6,7,5,0,4] [] [] t114195 = true := by
  dsimp only [t114195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152261_ok]
  decide +kernel
def t114194 : CertTree := (.conflictDup 1 4 7 10)
theorem t114194_ok : checkTreeNode 11 72 11 [1,2,9,8,7,6,0,5,10,4] [] [] t114194 = true := by
  decide +kernel
def t114193 : CertTree := (.conflictDup 3 5 6 8)
theorem t114193_ok : checkTreeNode 11 72 11 [1,2,9,8,7,6,10,5,0,4] [] [] t114193 = true := by
  decide +kernel
def t114192 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t114192_ok : checkTreeNode 11 72 11 [1,2,9,8,7,6,0,5,0,4] [10] [] t114192 = true := by
  decide +kernel
def t114191 : CertTree := (.advance 0 3 t152260)
theorem t114191_ok : checkTreeNode 11 72 11 [1,2,8,0,7,6,9,5,0,4] [] [] t114191 = true := by
  dsimp only [t114191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152260_ok]
  decide +kernel
def t114190 : CertTree := (.advance 0 3 t152259)
theorem t114190_ok : checkTreeNode 11 72 11 [1,2,8,9,7,6,0,5,0,4] [] [] t114190 = true := by
  dsimp only [t114190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152259_ok]
  decide +kernel
def t114189 : CertTree := (.conflictDup 3 5 7 10)
theorem t114189_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,9,5,8,4] [] [] t114189 = true := by
  decide +kernel
def t114188 : CertTree := (.conflictDup 1 3 8 10)
theorem t114188_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,9,5,8,4] [] [] t114188 = true := by
  decide +kernel
def t114187 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114187_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,9,5,8,4] [10] [] t114187 = true := by
  decide +kernel
def t114186 : CertTree := (.conflictDup 4 6 6 8)
theorem t114186_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,10,5,8,4] [] [] t114186 = true := by
  decide +kernel
def t114185 : CertTree := (.conflictDup 1 3 8 10)
theorem t114185_ok : checkTreeNode 11 72 11 [1,2,10,7,9,6,0,5,8,4] [] [] t114185 = true := by
  decide +kernel
def t114184 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t114184_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,0,5,8,4] [10] [] t114184 = true := by
  decide +kernel
def t114183 : CertTree := (.conflictDup 5 7 8 10)
theorem t114183_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,8,5,10,4] [] [] t114183 = true := by
  decide +kernel
def t114182 : CertTree := (.conflictDup 0 3 6 8)
theorem t114182_ok : checkTreeNode 11 72 11 [1,2,10,7,9,6,8,5,0,4] [] [] t114182 = true := by
  decide +kernel
def t114181 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114181_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,8,5,0,4] [10] [] t114181 = true := by
  decide +kernel
def t114180 : CertTree := (.branch false t152255 [(3,t152256),(4,t152257),(8,t152258)])
theorem t114180_ok : checkTreeNode 11 72 11 [1,2,7,0,0,6,8,5,0,4] [] [] t114180 = true := by
  dsimp only [t114180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152255_ok,t152256_ok,t152257_ok,t152258_ok]
  decide +kernel
def t114179 : CertTree := (.branch false t152251 [(3,t152252),(6,t152253),(8,t152254)])
theorem t114179_ok : checkTreeNode 11 72 11 [1,2,7,0,8,6,0,5,0,4] [] [] t114179 = true := by
  dsimp only [t114179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152251_ok,t152252_ok,t152253_ok,t152254_ok]
  decide +kernel
def t114178 : CertTree := (.branch false t152247 [(4,t152248),(6,t152249),(8,t152250)])
theorem t114178_ok : checkTreeNode 11 72 11 [1,2,7,8,0,6,0,5,0,4] [] [] t114178 = true := by
  dsimp only [t114178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152247_ok,t152248_ok,t152249_ok,t152250_ok]
  decide +kernel
def t114177 : CertTree := (.conflictDup 3 5 7 10)
theorem t114177_ok : checkTreeNode 11 72 11 [1,2,0,10,6,9,8,5,7,4] [] [] t114177 = true := by
  decide +kernel
def t114176 : CertTree := (.conflictDup 1 3 7 9)
theorem t114176_ok : checkTreeNode 11 72 11 [1,2,10,0,6,9,8,5,7,4] [] [] t114176 = true := by
  decide +kernel
def t114175 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t114175_ok : checkTreeNode 11 72 11 [1,2,0,0,6,9,8,5,7,4] [10] [] t114175 = true := by
  decide +kernel
def t114174 : CertTree := (.conflictDup 4 6 7 10)
theorem t114174_ok : checkTreeNode 11 72 11 [1,2,0,9,6,10,8,5,7,4] [] [] t114174 = true := by
  decide +kernel
def t114173 : CertTree := (.conflictDup 1 3 7 9)
theorem t114173_ok : checkTreeNode 11 72 11 [1,2,10,9,6,0,8,5,7,4] [] [] t114173 = true := by
  decide +kernel
def t114172 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114172_ok : checkTreeNode 11 72 11 [1,2,0,9,6,0,8,5,7,4] [10] [] t114172 = true := by
  decide +kernel
def t114171 : CertTree := (.conflictDup 3 5 6 8)
theorem t114171_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,10,5,7,4] [] [] t114171 = true := by
  decide +kernel
def t114170 : CertTree := (.conflictDup 1 3 7 9)
theorem t114170_ok : checkTreeNode 11 72 11 [1,2,10,9,6,8,0,5,7,4] [] [] t114170 = true := by
  decide +kernel
def t114169 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t114169_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,0,5,7,4] [10] [] t114169 = true := by
  decide +kernel
def t114168 : CertTree := (.conflictDup 4 6 6 8)
theorem t114168_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,10,5,7,4] [] [] t114168 = true := by
  decide +kernel
def t114167 : CertTree := (.conflictDup 1 3 7 9)
theorem t114167_ok : checkTreeNode 11 72 11 [1,2,10,8,6,9,0,5,7,4] [] [] t114167 = true := by
  decide +kernel
def t114166 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t114166_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,0,5,7,4] [10] [] t114166 = true := by
  decide +kernel
def t114165 : CertTree := (.conflictDup 3 5 8 10)
theorem t114165_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,7,5,10,4] [] [] t114165 = true := by
  decide +kernel
def t114164 : CertTree := (.conflictDup 1 3 6 8)
theorem t114164_ok : checkTreeNode 11 72 11 [1,2,10,8,6,9,7,5,0,4] [] [] t114164 = true := by
  decide +kernel
def t114163 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114163_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,7,5,0,4] [10] [] t114163 = true := by
  decide +kernel
def t114162 : CertTree := (.advance 0 3 t152246)
theorem t114162_ok : checkTreeNode 11 72 11 [1,2,8,0,6,9,7,5,0,4] [] [] t114162 = true := by
  dsimp only [t114162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152246_ok]
  decide +kernel
def t114161 : CertTree := (.advance 0 3 t152245)
theorem t114161_ok : checkTreeNode 11 72 11 [1,2,8,9,6,0,7,5,0,4] [] [] t114161 = true := by
  dsimp only [t114161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152245_ok]
  decide +kernel
def t114160 : CertTree := (.advance 0 3 t152244)
theorem t114160_ok : checkTreeNode 11 72 11 [1,2,8,0,6,7,9,5,0,4] [] [] t114160 = true := by
  dsimp only [t114160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152244_ok]
  decide +kernel
def t114159 : CertTree := (.branch false t152240 [(3,t152241),(5,t152242),(8,t152243)])
theorem t114159_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,8,5,0,4] [] [] t114159 = true := by
  dsimp only [t114159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152240_ok,t152241_ok,t152242_ok,t152243_ok]
  decide +kernel
def t114158 : CertTree := (.branch false t152236 [(3,t152237),(6,t152238),(8,t152239)])
theorem t114158_ok : checkTreeNode 11 72 11 [1,2,7,0,6,8,0,5,0,4] [] [] t114158 = true := by
  dsimp only [t114158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152236_ok,t152237_ok,t152238_ok,t152239_ok]
  decide +kernel
def t75449 : CertTree := (.branch false t114214 [(2,t114215),(3,t114216)])
theorem t75449_ok : checkTreeNode 11 72 10 [1,2,0,0,9,6,8,5,7,4] [] [] t75449 = true := by
  dsimp only [t75449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114214_ok,t114215_ok,t114216_ok]
  decide +kernel
def t75448 : CertTree := (.branch false t114211 [(2,t114212),(4,t114213)])
theorem t75448_ok : checkTreeNode 11 72 10 [1,2,0,9,0,6,8,5,7,4] [] [] t75448 = true := by
  dsimp only [t75448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114211_ok,t114212_ok,t114213_ok]
  decide +kernel
def t75447 : CertTree := (.conflictDup 1 3 8 10)
theorem t75447_ok : checkTreeNode 11 72 10 [1,2,9,0,0,6,8,5,7,4] [] [] t75447 = true := by
  decide +kernel
def t75446 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t75446_ok : checkTreeNode 11 72 10 [1,2,0,0,0,6,8,5,7,4] [9] [] t75446 = true := by
  decide +kernel
def t75445 : CertTree := (.conflictDup 4 6 6 8)
theorem t75445_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,9,5,7,4] [] [] t75445 = true := by
  decide +kernel
def t75444 : CertTree := (.branch false t114208 [(2,t114209),(6,t114210)])
theorem t75444_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,0,5,7,4] [] [] t75444 = true := by
  dsimp only [t75444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114208_ok,t114209_ok,t114210_ok]
  decide +kernel
def t75443 : CertTree := (.conflictDup 1 3 8 10)
theorem t75443_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,0,5,7,4] [] [] t75443 = true := by
  decide +kernel
def t75442 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t75442_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,0,5,7,4] [9] [] t75442 = true := by
  decide +kernel
def t75441 : CertTree := (.branch false t114205 [(2,t114206),(4,t114207)])
theorem t75441_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,9,5,7,4] [] [] t75441 = true := by
  dsimp only [t75441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114205_ok,t114206_ok,t114207_ok]
  decide +kernel
def t75440 : CertTree := (.branch false t114202 [(2,t114203),(6,t114204)])
theorem t75440_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,0,5,7,4] [] [] t75440 = true := by
  dsimp only [t75440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114202_ok,t114203_ok,t114204_ok]
  decide +kernel
def t75439 : CertTree := (.conflictDup 1 3 8 10)
theorem t75439_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,0,5,7,4] [] [] t75439 = true := by
  decide +kernel
def t75438 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75438_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,0,5,7,4] [9] [] t75438 = true := by
  decide +kernel
def t75437 : CertTree := (.conflictDup 5 7 8 10)
theorem t75437_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,7,5,9,4] [] [] t75437 = true := by
  decide +kernel
def t75436 : CertTree := (.branch false t114199 [(2,t114200),(8,t114201)])
theorem t75436_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,7,5,0,4] [] [] t75436 = true := by
  dsimp only [t75436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114199_ok,t114200_ok,t114201_ok]
  decide +kernel
def t75435 : CertTree := (.conflictDup 0 3 6 8)
theorem t75435_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,7,5,0,4] [] [] t75435 = true := by
  decide +kernel
def t75434 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75434_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,7,5,0,4] [9] [] t75434 = true := by
  decide +kernel
def t75433 : CertTree := (.conflictDup 5 7 8 10)
theorem t75433_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,7,5,9,4] [] [] t75433 = true := by
  decide +kernel
def t75432 : CertTree := (.branch false t114196 [(2,t114197),(8,t114198)])
theorem t75432_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,7,5,0,4] [] [] t75432 = true := by
  dsimp only [t75432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114196_ok,t114197_ok,t114198_ok]
  decide +kernel
def t75431 : CertTree := (.conflictDup 0 3 6 8)
theorem t75431_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,7,5,0,4] [] [] t75431 = true := by
  decide +kernel
def t75430 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75430_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,7,5,0,4] [9] [] t75430 = true := by
  decide +kernel
def t75429 : CertTree := (.conflictDup 5 7 8 10)
theorem t75429_ok : checkTreeNode 11 72 10 [1,2,8,0,0,6,7,5,9,4] [] [] t75429 = true := by
  decide +kernel
def t75428 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t75428_ok : checkTreeNode 11 72 10 [1,2,8,0,9,6,7,5,0,4] [] [] t75428 = true := by
  decide +kernel
def t75427 : CertTree := (.advance 1 3 t114195)
theorem t75427_ok : checkTreeNode 11 72 10 [1,2,8,9,0,6,7,5,0,4] [] [] t75427 = true := by
  dsimp only [t75427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114195_ok]
  decide +kernel
def t75426 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t75426_ok : checkTreeNode 11 72 10 [1,2,8,0,0,6,7,5,0,4] [9] [] t75426 = true := by
  decide +kernel
def t75425 : CertTree := (.conflictDup 4 6 8 10)
theorem t75425_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,5,9,4] [] [] t75425 = true := by
  decide +kernel
def t75424 : CertTree := (.conflictDup 3 5 5 7)
theorem t75424_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,9,5,0,4] [] [] t75424 = true := by
  decide +kernel
def t75423 : CertTree := (.branch false t114192 [(6,t114193),(8,t114194)])
theorem t75423_ok : checkTreeNode 11 72 10 [1,2,9,8,7,6,0,5,0,4] [] [] t75423 = true := by
  dsimp only [t75423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114192_ok,t114193_ok,t114194_ok]
  decide +kernel
def t75422 : CertTree := (.dual 16 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x2a525044839839ca24418820c2)] [])
theorem t75422_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,5,0,4] [9] [] t75422 = true := by
  decide +kernel
def t75421 : CertTree := (.conflictDup 4 6 8 10)
theorem t75421_ok : checkTreeNode 11 72 10 [1,2,8,0,7,6,0,5,9,4] [] [] t75421 = true := by
  decide +kernel
def t75420 : CertTree := (.advance 1 3 t114191)
theorem t75420_ok : checkTreeNode 11 72 10 [1,2,8,0,7,6,9,5,0,4] [] [] t75420 = true := by
  dsimp only [t75420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114191_ok]
  decide +kernel
def t75419 : CertTree := (.advance 1 3 t114190)
theorem t75419_ok : checkTreeNode 11 72 10 [1,2,8,9,7,6,0,5,0,4] [] [] t75419 = true := by
  dsimp only [t75419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114190_ok]
  decide +kernel
def t75418 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t75418_ok : checkTreeNode 11 72 10 [1,2,8,0,7,6,0,5,0,4] [9] [] t75418 = true := by
  decide +kernel
def t75417 : CertTree := (.branch false t114187 [(2,t114188),(4,t114189)])
theorem t75417_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,9,5,8,4] [] [] t75417 = true := by
  dsimp only [t75417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114187_ok,t114188_ok,t114189_ok]
  decide +kernel
def t75416 : CertTree := (.branch false t114184 [(2,t114185),(6,t114186)])
theorem t75416_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,0,5,8,4] [] [] t75416 = true := by
  dsimp only [t75416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114184_ok,t114185_ok,t114186_ok]
  decide +kernel
def t75415 : CertTree := (.conflictDup 0 3 8 10)
theorem t75415_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,0,5,8,4] [] [] t75415 = true := by
  decide +kernel
def t75414 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75414_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,0,5,8,4] [9] [] t75414 = true := by
  decide +kernel
def t75413 : CertTree := (.conflictDup 6 8 8 10)
theorem t75413_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,8,5,9,4] [] [] t75413 = true := by
  decide +kernel
def t75412 : CertTree := (.branch false t114181 [(2,t114182),(8,t114183)])
theorem t75412_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,8,5,0,4] [] [] t75412 = true := by
  dsimp only [t75412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114181_ok,t114182_ok,t114183_ok]
  decide +kernel
def t75411 : CertTree := (.conflictDup 0 4 5 8)
theorem t75411_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,8,5,0,4] [] [] t75411 = true := by
  decide +kernel
def t75410 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75410_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,8,5,0,4] [9] [] t75410 = true := by
  decide +kernel
def t75409 : CertTree := (.conflictDup 4 6 7 9)
theorem t75409_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,5,9,4] [] [] t75409 = true := by
  decide +kernel
def t75408 : CertTree := (.conflictDup 4 6 6 8)
theorem t75408_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,9,5,0,4] [] [] t75408 = true := by
  decide +kernel
def t75407 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t75407_ok : checkTreeNode 11 72 10 [1,2,9,7,8,6,0,5,0,4] [] [] t75407 = true := by
  decide +kernel
def t75406 : CertTree := (.dual 10000 [(769,p 0x54a4a0a94730839439c834518828c2),(385,p 0x1529282241cc24418820c2)] [])
theorem t75406_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,5,0,4] [9] [] t75406 = true := by
  decide +kernel
def t75405 : CertTree := (.conflictDup 0 4 7 10)
theorem t75405_ok : checkTreeNode 11 72 10 [1,2,8,7,0,6,0,5,9,4] [] [] t75405 = true := by
  decide +kernel
def t75404 : CertTree := (.conflictDup 2 4 5 7)
theorem t75404_ok : checkTreeNode 11 72 10 [1,2,8,7,0,6,9,5,0,4] [] [] t75404 = true := by
  decide +kernel
def t75403 : CertTree := (.conflictDup 2 4 4 6)
theorem t75403_ok : checkTreeNode 11 72 10 [1,2,8,7,9,6,0,5,0,4] [] [] t75403 = true := by
  decide +kernel
def t75402 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t75402_ok : checkTreeNode 11 72 10 [1,2,8,7,0,6,0,5,0,4] [9] [] t75402 = true := by
  decide +kernel
def t75401 : CertTree := (.advance 0 3 t114180)
theorem t75401_ok : checkTreeNode 11 72 10 [1,2,7,0,0,6,8,5,0,4] [] [] t75401 = true := by
  dsimp only [t75401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114180_ok]
  decide +kernel
def t75400 : CertTree := (.advance 0 3 t114179)
theorem t75400_ok : checkTreeNode 11 72 10 [1,2,7,0,8,6,0,5,0,4] [] [] t75400 = true := by
  dsimp only [t75400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114179_ok]
  decide +kernel
def t75399 : CertTree := (.advance 0 3 t114178)
theorem t75399_ok : checkTreeNode 11 72 10 [1,2,7,8,0,6,0,5,0,4] [] [] t75399 = true := by
  dsimp only [t75399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114178_ok]
  decide +kernel
def t75398 : CertTree := (.branch false t114175 [(2,t114176),(3,t114177)])
theorem t75398_ok : checkTreeNode 11 72 10 [1,2,0,0,6,9,8,5,7,4] [] [] t75398 = true := by
  dsimp only [t75398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114175_ok,t114176_ok,t114177_ok]
  decide +kernel
def t75397 : CertTree := (.branch false t114172 [(2,t114173),(5,t114174)])
theorem t75397_ok : checkTreeNode 11 72 10 [1,2,0,9,6,0,8,5,7,4] [] [] t75397 = true := by
  dsimp only [t75397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114172_ok,t114173_ok,t114174_ok]
  decide +kernel
def t75396 : CertTree := (.conflictDup 1 3 8 10)
theorem t75396_ok : checkTreeNode 11 72 10 [1,2,9,0,6,0,8,5,7,4] [] [] t75396 = true := by
  decide +kernel
def t75395 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75395_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,8,5,7,4] [9] [] t75395 = true := by
  decide +kernel
def t75394 : CertTree := (.conflictDup 4 6 6 8)
theorem t75394_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,9,5,7,4] [] [] t75394 = true := by
  decide +kernel
def t75393 : CertTree := (.branch false t114169 [(2,t114170),(6,t114171)])
theorem t75393_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,0,5,7,4] [] [] t75393 = true := by
  dsimp only [t75393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114169_ok,t114170_ok,t114171_ok]
  decide +kernel
def t75392 : CertTree := (.conflictDup 1 3 8 10)
theorem t75392_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,0,5,7,4] [] [] t75392 = true := by
  decide +kernel
def t75391 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t75391_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,0,5,7,4] [9] [] t75391 = true := by
  decide +kernel
def t75390 : CertTree := (.conflictDup 3 5 6 8)
theorem t75390_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,9,5,7,4] [] [] t75390 = true := by
  decide +kernel
def t75389 : CertTree := (.branch false t114166 [(2,t114167),(6,t114168)])
theorem t75389_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,0,5,7,4] [] [] t75389 = true := by
  dsimp only [t75389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114166_ok,t114167_ok,t114168_ok]
  decide +kernel
def t75388 : CertTree := (.conflictDup 1 3 8 10)
theorem t75388_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,0,5,7,4] [] [] t75388 = true := by
  decide +kernel
def t75387 : CertTree := (.dual 10000 [(455,p 0x154c6314318824418820c2),(227,p 0x13446314318824418820c2),(454,p 0x13446314318824418818c2),(1591,p 0x44d18c50e18c4),(228,p 0x3cd18c50e18c4),(227,p 0x318c)] [])
theorem t75387_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,0,5,7,4] [9] [] t75387 = true := by
  decide +kernel
def t75386 : CertTree := (.conflictDup 4 6 7 9)
theorem t75386_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,7,5,9,4] [] [] t75386 = true := by
  decide +kernel
def t75385 : CertTree := (.conflictDup 3 5 5 7)
theorem t75385_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,7,5,0,4] [] [] t75385 = true := by
  decide +kernel
def t75384 : CertTree := (.conflictDup 0 3 6 8)
theorem t75384_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,7,5,0,4] [] [] t75384 = true := by
  decide +kernel
def t75383 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t75383_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,7,5,0,4] [9] [] t75383 = true := by
  decide +kernel
def t75382 : CertTree := (.conflictDup 3 5 7 9)
theorem t75382_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,7,5,9,4] [] [] t75382 = true := by
  decide +kernel
def t75381 : CertTree := (.branch false t114163 [(2,t114164),(8,t114165)])
theorem t75381_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,7,5,0,4] [] [] t75381 = true := by
  dsimp only [t75381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114163_ok,t114164_ok,t114165_ok]
  decide +kernel
def t75380 : CertTree := (.conflictDup 0 3 6 8)
theorem t75380_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,7,5,0,4] [] [] t75380 = true := by
  decide +kernel
def t75379 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75379_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,7,5,0,4] [9] [] t75379 = true := by
  decide +kernel
def t75378 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t75378_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,7,5,9,4] [] [] t75378 = true := by
  decide +kernel
def t75377 : CertTree := (.advance 1 3 t114162)
theorem t75377_ok : checkTreeNode 11 72 10 [1,2,8,0,6,9,7,5,0,4] [] [] t75377 = true := by
  dsimp only [t75377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114162_ok]
  decide +kernel
def t75376 : CertTree := (.advance 1 3 t114161)
theorem t75376_ok : checkTreeNode 11 72 10 [1,2,8,9,6,0,7,5,0,4] [] [] t75376 = true := by
  dsimp only [t75376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114161_ok]
  decide +kernel
def t75375 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t75375_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,7,5,0,4] [9] [] t75375 = true := by
  decide +kernel
def t75374 : CertTree := (.conflictDup 4 6 8 10)
theorem t75374_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,5,9,4] [] [] t75374 = true := by
  decide +kernel
def t75373 : CertTree := (.conflictDup 3 5 6 8)
theorem t75373_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,9,5,0,4] [] [] t75373 = true := by
  decide +kernel
def t75372 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t75372_ok : checkTreeNode 11 72 10 [1,2,9,8,6,7,0,5,0,4] [] [] t75372 = true := by
  decide +kernel
def t75371 : CertTree := (.dual 9 [(1,p 0x54a4a0a90730839439c82c518828c2)] [])
theorem t75371_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,5,0,4] [9] [] t75371 = true := by
  decide +kernel
def t75370 : CertTree := (.conflictDup 4 6 8 10)
theorem t75370_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,0,5,9,4] [] [] t75370 = true := by
  decide +kernel
def t75369 : CertTree := (.advance 1 3 t114160)
theorem t75369_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,9,5,0,4] [] [] t75369 = true := by
  dsimp only [t75369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114160_ok]
  decide +kernel
def t75368 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca),(1,p 0x4a52)] [])
theorem t75368_ok : checkTreeNode 11 72 10 [1,2,8,9,6,7,0,5,0,4] [] [] t75368 = true := by
  decide +kernel
def t75367 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t75367_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,0,5,0,4] [9] [] t75367 = true := by
  decide +kernel
def t75366 : CertTree := (.conflictDup 3 5 8 10)
theorem t75366_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,5,9,4] [] [] t75366 = true := by
  decide +kernel
def t75365 : CertTree := (.conflictDup 4 6 6 8)
theorem t75365_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,9,5,0,4] [] [] t75365 = true := by
  decide +kernel
def t75364 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca),(1,p 0x4a52)] [])
theorem t75364_ok : checkTreeNode 11 72 10 [1,2,9,7,6,8,0,5,0,4] [] [] t75364 = true := by
  decide +kernel
def t75363 : CertTree := (.dual 9 [(1,p 0x54a4a0a90730839439c82c518828c2)] [])
theorem t75363_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,5,0,4] [9] [] t75363 = true := by
  decide +kernel
def t75362 : CertTree := (.advance 0 3 t114159)
theorem t75362_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,8,5,0,4] [] [] t75362 = true := by
  dsimp only [t75362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114159_ok]
  decide +kernel
def t75361 : CertTree := (.advance 0 3 t114158)
theorem t75361_ok : checkTreeNode 11 72 10 [1,2,7,0,6,8,0,5,0,4] [] [] t75361 = true := by
  dsimp only [t75361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114158_ok]
  decide +kernel
def t42464 : CertTree := (.branch false t75446 [(2,t75447),(3,t75448),(4,t75449)])
theorem t42464_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,8,5,7,4] [] [] t42464 = true := by
  dsimp only [t42464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75446_ok,t75447_ok,t75448_ok,t75449_ok]
  decide +kernel
def t42463 : CertTree := (.branch false t75442 [(2,t75443),(3,t75444),(6,t75445)])
theorem t42463_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,0,5,7,4] [] [] t42463 = true := by
  dsimp only [t42463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75442_ok,t75443_ok,t75444_ok,t75445_ok]
  decide +kernel
def t42462 : CertTree := (.branch false t75438 [(2,t75439),(4,t75440),(6,t75441)])
theorem t42462_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,0,5,7,4] [] [] t42462 = true := by
  dsimp only [t42462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75438_ok,t75439_ok,t75440_ok,t75441_ok]
  decide +kernel
def t42461 : CertTree := (.conflictDup 0 3 8 10)
theorem t42461_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,0,5,7,4] [] [] t42461 = true := by
  decide +kernel
def t42460 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t42460_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,0,5,7,4] [8] [] t42460 = true := by
  decide +kernel
def t42459 : CertTree := (.conflictDup 6 8 8 10)
theorem t42459_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,5,8,4] [] [] t42459 = true := by
  decide +kernel
def t42458 : CertTree := (.branch false t75434 [(2,t75435),(3,t75436),(8,t75437)])
theorem t42458_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,7,5,0,4] [] [] t42458 = true := by
  dsimp only [t42458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75434_ok,t75435_ok,t75436_ok,t75437_ok]
  decide +kernel
def t42457 : CertTree := (.branch false t75430 [(2,t75431),(4,t75432),(8,t75433)])
theorem t42457_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,7,5,0,4] [] [] t42457 = true := by
  dsimp only [t42457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75430_ok,t75431_ok,t75432_ok,t75433_ok]
  decide +kernel
def t42456 : CertTree := (.branch false t75426 [(3,t75427),(4,t75428),(8,t75429)])
theorem t42456_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,7,5,0,4] [] [] t42456 = true := by
  dsimp only [t42456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75426_ok,t75427_ok,t75428_ok,t75429_ok]
  decide +kernel
def t42455 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t42455_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,5,0,4] [8] [] t42455 = true := by
  decide +kernel
def t42454 : CertTree := (.conflictDup 4 6 7 9)
theorem t42454_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,5,8,4] [] [] t42454 = true := by
  decide +kernel
def t42453 : CertTree := (.conflictDup 4 6 6 8)
theorem t42453_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,8,5,0,4] [] [] t42453 = true := by
  decide +kernel
def t42452 : CertTree := (.branch false t75422 [(2,t75423),(6,t75424),(8,t75425)])
theorem t42452_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,0,5,0,4] [] [] t42452 = true := by
  dsimp only [t42452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75422_ok,t75423_ok,t75424_ok,t75425_ok]
  decide +kernel
def t42451 : CertTree := (.branch false t75418 [(3,t75419),(6,t75420),(8,t75421)])
theorem t42451_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,0,5,0,4] [] [] t42451 = true := by
  dsimp only [t42451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75418_ok,t75419_ok,t75420_ok,t75421_ok]
  decide +kernel
def t42450 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t42450_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,5,0,4] [8] [] t42450 = true := by
  decide +kernel
def t42449 : CertTree := (.branch false t75414 [(2,t75415),(4,t75416),(6,t75417)])
theorem t42449_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,5,8,4] [] [] t42449 = true := by
  dsimp only [t42449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75414_ok,t75415_ok,t75416_ok,t75417_ok]
  decide +kernel
def t42448 : CertTree := (.branch false t75410 [(2,t75411),(4,t75412),(8,t75413)])
theorem t42448_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,8,5,0,4] [] [] t42448 = true := by
  dsimp only [t42448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75410_ok,t75411_ok,t75412_ok,t75413_ok]
  decide +kernel
def t42447 : CertTree := (.branch false t75406 [(2,t75407),(6,t75408),(8,t75409)])
theorem t42447_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,0,5,0,4] [] [] t42447 = true := by
  dsimp only [t42447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75406_ok,t75407_ok,t75408_ok,t75409_ok]
  decide +kernel
def t42446 : CertTree := (.branch false t75402 [(4,t75403),(6,t75404),(8,t75405)])
theorem t42446_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,0,5,0,4] [] [] t42446 = true := by
  dsimp only [t42446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75402_ok,t75403_ok,t75404_ok,t75405_ok]
  decide +kernel
def t42445 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t42445_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,5,0,4] [8] [] t42445 = true := by
  decide +kernel
def t42444 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t42444_ok : checkTreeNode 11 72 9 [1,2,7,0,0,6,0,5,8,4] [] [] t42444 = true := by
  decide +kernel
def t42443 : CertTree := (.advance 1 3 t75401)
theorem t42443_ok : checkTreeNode 11 72 9 [1,2,7,0,0,6,8,5,0,4] [] [] t42443 = true := by
  dsimp only [t42443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75401_ok]
  decide +kernel
def t42442 : CertTree := (.advance 1 3 t75400)
theorem t42442_ok : checkTreeNode 11 72 9 [1,2,7,0,8,6,0,5,0,4] [] [] t42442 = true := by
  dsimp only [t42442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75400_ok]
  decide +kernel
def t42441 : CertTree := (.advance 1 3 t75399)
theorem t42441_ok : checkTreeNode 11 72 9 [1,2,7,8,0,6,0,5,0,4] [] [] t42441 = true := by
  dsimp only [t42441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75399_ok]
  decide +kernel
def t42440 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t42440_ok : checkTreeNode 11 72 9 [1,2,7,0,0,6,0,5,0,4] [8] [] t42440 = true := by
  decide +kernel
def t42439 : CertTree := (.branch false t75395 [(2,t75396),(3,t75397),(5,t75398)])
theorem t42439_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,8,5,7,4] [] [] t42439 = true := by
  dsimp only [t42439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75395_ok,t75396_ok,t75397_ok,t75398_ok]
  decide +kernel
def t42438 : CertTree := (.branch false t75391 [(2,t75392),(3,t75393),(6,t75394)])
theorem t42438_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,0,5,7,4] [] [] t42438 = true := by
  dsimp only [t42438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75391_ok,t75392_ok,t75393_ok,t75394_ok]
  decide +kernel
def t42437 : CertTree := (.branch false t75387 [(2,t75388),(5,t75389),(6,t75390)])
theorem t42437_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,0,5,7,4] [] [] t42437 = true := by
  dsimp only [t42437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75387_ok,t75388_ok,t75389_ok,t75390_ok]
  decide +kernel
def t42436 : CertTree := (.conflictDup 0 3 8 10)
theorem t42436_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,0,5,7,4] [] [] t42436 = true := by
  decide +kernel
def t42435 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t42435_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,0,5,7,4] [8] [] t42435 = true := by
  decide +kernel
def t42434 : CertTree := (.conflictDup 6 8 8 10)
theorem t42434_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,5,8,4] [] [] t42434 = true := by
  decide +kernel
def t42433 : CertTree := (.branch false t75383 [(2,t75384),(3,t75385),(8,t75386)])
theorem t42433_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,7,5,0,4] [] [] t42433 = true := by
  dsimp only [t42433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75383_ok,t75384_ok,t75385_ok,t75386_ok]
  decide +kernel
def t42432 : CertTree := (.branch false t75379 [(2,t75380),(5,t75381),(8,t75382)])
theorem t42432_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,7,5,0,4] [] [] t42432 = true := by
  dsimp only [t42432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75379_ok,t75380_ok,t75381_ok,t75382_ok]
  decide +kernel
def t42431 : CertTree := (.branch false t75375 [(3,t75376),(5,t75377),(8,t75378)])
theorem t42431_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,7,5,0,4] [] [] t42431 = true := by
  dsimp only [t42431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75375_ok,t75376_ok,t75377_ok,t75378_ok]
  decide +kernel
def t42430 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t42430_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,5,0,4] [8] [] t42430 = true := by
  decide +kernel
def t42429 : CertTree := (.conflictDup 4 6 7 9)
theorem t42429_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,5,8,4] [] [] t42429 = true := by
  decide +kernel
def t42428 : CertTree := (.conflictDup 4 6 6 8)
theorem t42428_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,8,5,0,4] [] [] t42428 = true := by
  decide +kernel
def t42427 : CertTree := (.branch false t75371 [(2,t75372),(6,t75373),(8,t75374)])
theorem t42427_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,0,5,0,4] [] [] t42427 = true := by
  dsimp only [t42427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75371_ok,t75372_ok,t75373_ok,t75374_ok]
  decide +kernel
def t42426 : CertTree := (.branch false t75367 [(3,t75368),(6,t75369),(8,t75370)])
theorem t42426_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,0,5,0,4] [] [] t42426 = true := by
  dsimp only [t42426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75367_ok,t75368_ok,t75369_ok,t75370_ok]
  decide +kernel
def t42425 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t42425_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,5,0,4] [8] [] t42425 = true := by
  decide +kernel
def t42424 : CertTree := (.conflictDup 3 5 7 9)
theorem t42424_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,5,8,4] [] [] t42424 = true := by
  decide +kernel
def t42423 : CertTree := (.conflictDup 3 5 6 8)
theorem t42423_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,8,5,0,4] [] [] t42423 = true := by
  decide +kernel
def t42422 : CertTree := (.branch false t75363 [(2,t75364),(6,t75365),(8,t75366)])
theorem t42422_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,0,5,0,4] [] [] t42422 = true := by
  dsimp only [t42422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75363_ok,t75364_ok,t75365_ok,t75366_ok]
  decide +kernel
def t42421 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t42421_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,0,5,0,4] [] [] t42421 = true := by
  decide +kernel
def t42420 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t42420_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,5,0,4] [8] [] t42420 = true := by
  decide +kernel
def t42419 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t42419_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,0,5,8,4] [] [] t42419 = true := by
  decide +kernel
def t42418 : CertTree := (.advance 1 3 t75362)
theorem t42418_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,8,5,0,4] [] [] t42418 = true := by
  dsimp only [t42418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75362_ok]
  decide +kernel
def t42417 : CertTree := (.advance 1 3 t75361)
theorem t42417_ok : checkTreeNode 11 72 9 [1,2,7,0,6,8,0,5,0,4] [] [] t42417 = true := by
  dsimp only [t42417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75361_ok]
  decide +kernel
def t42416 : CertTree := (.dual 8 [(1,p 0x54a4a089e318a),(1,p 0xa4a489e318a),(2,p 0x25291e318c)] [])
theorem t42416_ok : checkTreeNode 11 72 9 [1,2,7,8,6,0,0,5,0,4] [] [] t42416 = true := by
  decide +kernel
def t42415 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t42415_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,0,5,0,4] [8] [] t42415 = true := by
  decide +kernel
def t20207 : CertTree := (.branch false t42460 [(2,t42461),(3,t42462),(4,t42463),(6,t42464)])
theorem t20207_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,5,7,4] [] [] t20207 = true := by
  dsimp only [t20207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42460_ok,t42461_ok,t42462_ok,t42463_ok,t42464_ok]
  decide +kernel
def t20206 : CertTree := (.branch false t42455 [(2,t42456),(3,t42457),(4,t42458),(8,t42459)])
theorem t20206_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,7,5,0,4] [] [] t20206 = true := by
  dsimp only [t20206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42455_ok,t42456_ok,t42457_ok,t42458_ok,t42459_ok]
  decide +kernel
def t20205 : CertTree := (.branch false t42450 [(2,t42451),(3,t42452),(6,t42453),(8,t42454)])
theorem t20205_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,0,5,0,4] [] [] t20205 = true := by
  dsimp only [t20205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42450_ok,t42451_ok,t42452_ok,t42453_ok,t42454_ok]
  decide +kernel
def t20204 : CertTree := (.branch false t42445 [(2,t42446),(4,t42447),(6,t42448),(8,t42449)])
theorem t20204_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,0,5,0,4] [] [] t20204 = true := by
  dsimp only [t20204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42445_ok,t42446_ok,t42447_ok,t42448_ok,t42449_ok]
  decide +kernel
def t20203 : CertTree := (.branch false t42440 [(3,t42441),(4,t42442),(6,t42443),(8,t42444)])
theorem t20203_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,0,5,0,4] [] [] t20203 = true := by
  dsimp only [t20203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42440_ok,t42441_ok,t42442_ok,t42443_ok,t42444_ok]
  decide +kernel
def t20202 : CertTree := (.dual 9 [(1,p 0x1529282641cc3cd24418820c2),(1,p 0x1529282239cc34d1c318818c2)] [])
theorem t20202_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,5,0,4] [7] [] t20202 = true := by
  decide +kernel
def t20201 : CertTree := (.branch false t42435 [(2,t42436),(3,t42437),(5,t42438),(6,t42439)])
theorem t20201_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,5,7,4] [] [] t20201 = true := by
  dsimp only [t20201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42435_ok,t42436_ok,t42437_ok,t42438_ok,t42439_ok]
  decide +kernel
def t20200 : CertTree := (.branch false t42430 [(2,t42431),(3,t42432),(5,t42433),(8,t42434)])
theorem t20200_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,7,5,0,4] [] [] t20200 = true := by
  dsimp only [t20200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42430_ok,t42431_ok,t42432_ok,t42433_ok,t42434_ok]
  decide +kernel
def t20199 : CertTree := (.branch false t42425 [(2,t42426),(3,t42427),(6,t42428),(8,t42429)])
theorem t20199_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,0,5,0,4] [] [] t20199 = true := by
  dsimp only [t20199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42425_ok,t42426_ok,t42427_ok,t42428_ok,t42429_ok]
  decide +kernel
def t20198 : CertTree := (.branch false t42420 [(2,t42421),(5,t42422),(6,t42423),(8,t42424)])
theorem t20198_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,0,5,0,4] [] [] t20198 = true := by
  dsimp only [t20198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42420_ok,t42421_ok,t42422_ok,t42423_ok,t42424_ok]
  decide +kernel
def t20197 : CertTree := (.branch false t42415 [(3,t42416),(5,t42417),(6,t42418),(8,t42419)])
theorem t20197_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,0,5,0,4] [] [] t20197 = true := by
  dsimp only [t20197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42415_ok,t42416_ok,t42417_ok,t42418_ok,t42419_ok]
  decide +kernel
def t20196 : CertTree := (.dual 10 [(1,p 0x1529282a88e628d2c418820c2),(1,p 0x1529282278c628d1c318818c2)] [])
theorem t20196_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,5,0,4] [7] [] t20196 = true := by
  decide +kernel
def t7203 : CertTree := (.branch false t20202 [(2,t20203),(3,t20204),(4,t20205),(6,t20206),(8,t20207)])
theorem t7203_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,0,5,0,4] [] [] t7203 = true := by
  dsimp only [t7203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20202_ok,t20203_ok,t20204_ok,t20205_ok,t20206_ok,t20207_ok]
  decide +kernel
def t7202 : CertTree := (.branch false t20196 [(2,t20197),(3,t20198),(5,t20199),(6,t20200),(8,t20201)])
theorem t7202_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,0,5,0,4] [] [] t7202 = true := by
  dsimp only [t7202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20196_ok,t20197_ok,t20198_ok,t20199_ok,t20200_ok,t20201_ok]
  decide +kernel
end Pure11L72
