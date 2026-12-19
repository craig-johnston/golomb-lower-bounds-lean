import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207439 : CertTree := (.conflictDup 6 8 8 11)
theorem t207439_ok : checkTreeNode 12 85 15 [3,1,8,0,6,7,11,10,5,14,2] [] [] t207439 = true := by
  decide +kernel
def t207438 : CertTree := (.conflictDup 0 4 6 9)
theorem t207438_ok : checkTreeNode 12 85 15 [3,1,8,14,6,7,11,10,5,0,2] [] [] t207438 = true := by
  decide +kernel
def t207437 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t207437_ok : checkTreeNode 12 85 15 [3,1,8,0,6,7,11,10,5,0,2] [14] [] t207437 = true := by
  decide +kernel
def t207436 : CertTree := (.conflictDup 7 9 9 11)
theorem t207436_ok : checkTreeNode 12 85 15 [3,1,8,0,6,7,10,11,5,14,2] [] [] t207436 = true := by
  decide +kernel
def t207435 : CertTree := (.conflictDup 0 4 6 9)
theorem t207435_ok : checkTreeNode 12 85 15 [3,1,8,14,6,7,10,11,5,0,2] [] [] t207435 = true := by
  decide +kernel
def t207434 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t207434_ok : checkTreeNode 12 85 15 [3,1,8,0,6,7,10,11,5,0,2] [14] [] t207434 = true := by
  decide +kernel
def t207433 : CertTree := (.conflictDup 3 5 8 11)
theorem t207433_ok : checkTreeNode 12 85 15 [3,1,7,14,6,10,9,12,5,13,2] [] [] t207433 = true := by
  decide +kernel
def t207432 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t207432_ok : checkTreeNode 12 85 15 [3,1,7,0,6,10,9,12,5,13,2] [14] [] t207432 = true := by
  decide +kernel
def t200243 : CertTree := (.conflictDup 3 6 7 11)
theorem t200243_ok : checkTreeNode 12 85 14 [3,1,0,11,6,10,8,13,5,7,2] [] [] t200243 = true := by
  decide +kernel
def t200242 : CertTree := (.conflictDup 1 3 8 11)
theorem t200242_ok : checkTreeNode 12 85 14 [3,1,13,11,6,10,8,0,5,7,2] [] [] t200242 = true := by
  decide +kernel
def t200241 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200241_ok : checkTreeNode 12 85 14 [3,1,0,11,6,10,8,0,5,7,2] [13] [] t200241 = true := by
  decide +kernel
def t200240 : CertTree := (.conflictDup 3 6 7 11)
theorem t200240_ok : checkTreeNode 12 85 14 [3,1,0,10,6,11,8,13,5,7,2] [] [] t200240 = true := by
  decide +kernel
def t200239 : CertTree := (.conflictDup 1 3 8 11)
theorem t200239_ok : checkTreeNode 12 85 14 [3,1,13,10,6,11,8,0,5,7,2] [] [] t200239 = true := by
  decide +kernel
def t200238 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200238_ok : checkTreeNode 12 85 14 [3,1,0,10,6,11,8,0,5,7,2] [13] [] t200238 = true := by
  decide +kernel
def t200237 : CertTree := (.branch false t207437 [(3,t207438),(9,t207439)])
theorem t200237_ok : checkTreeNode 12 85 14 [3,1,8,0,6,7,11,10,5,0,2] [] [] t200237 = true := by
  dsimp only [t200237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207437_ok,t207438_ok,t207439_ok]
  decide +kernel
def t200236 : CertTree := (.branch false t207434 [(3,t207435),(9,t207436)])
theorem t200236_ok : checkTreeNode 12 85 14 [3,1,8,0,6,7,10,11,5,0,2] [] [] t200236 = true := by
  dsimp only [t200236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207434_ok,t207435_ok,t207436_ok]
  decide +kernel
def t200235 : CertTree := (.conflictDup 7 9 9 11)
theorem t200235_ok : checkTreeNode 12 85 14 [3,1,7,0,6,12,9,10,5,13,2] [] [] t200235 = true := by
  decide +kernel
def t200234 : CertTree := (.conflictDup 0 4 6 9)
theorem t200234_ok : checkTreeNode 12 85 14 [3,1,7,13,6,12,9,10,5,0,2] [] [] t200234 = true := by
  decide +kernel
def t200233 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t200233_ok : checkTreeNode 12 85 14 [3,1,7,0,6,12,9,10,5,0,2] [13] [] t200233 = true := by
  decide +kernel
def t200232 : CertTree := (.branch false t207432 [(3,t207433)])
theorem t200232_ok : checkTreeNode 12 85 14 [3,1,7,0,6,10,9,12,5,13,2] [] [] t200232 = true := by
  dsimp only [t200232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207432_ok,t207433_ok]
  decide +kernel
def t200231 : CertTree := (.conflictDup 2 5 6 9)
theorem t200231_ok : checkTreeNode 12 85 14 [3,1,7,13,6,10,9,12,5,0,2] [] [] t200231 = true := by
  decide +kernel
def t200230 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t200230_ok : checkTreeNode 12 85 14 [3,1,7,0,6,10,9,12,5,0,2] [13] [] t200230 = true := by
  decide +kernel
def t200229 : CertTree := (.conflictDup 4 6 9 11)
theorem t200229_ok : checkTreeNode 12 85 14 [3,1,7,0,6,9,10,12,5,13,2] [] [] t200229 = true := by
  decide +kernel
def t200228 : CertTree := (.conflictDup 1 5 6 9)
theorem t200228_ok : checkTreeNode 12 85 14 [3,1,7,13,6,9,10,12,5,0,2] [] [] t200228 = true := by
  decide +kernel
def t200227 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t200227_ok : checkTreeNode 12 85 14 [3,1,7,0,6,9,10,12,5,0,2] [13] [] t200227 = true := by
  decide +kernel
def t183328 : CertTree := (.branch false t200241 [(2,t200242),(7,t200243)])
theorem t183328_ok : checkTreeNode 12 85 13 [3,1,0,11,6,10,8,0,5,7,2] [] [] t183328 = true := by
  dsimp only [t183328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200241_ok,t200242_ok,t200243_ok]
  decide +kernel
def t183327 : CertTree := (.branch false t200238 [(2,t200239),(7,t200240)])
theorem t183327_ok : checkTreeNode 12 85 13 [3,1,0,10,6,11,8,0,5,7,2] [] [] t183327 = true := by
  dsimp only [t183327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200238_ok,t200239_ok,t200240_ok]
  decide +kernel
def t183326 : CertTree := (.advance 4 6 t200237)
theorem t183326_ok : checkTreeNode 12 85 13 [3,1,8,0,6,7,11,10,5,0,2] [] [] t183326 = true := by
  dsimp only [t183326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200237_ok]
  decide +kernel
def t183325 : CertTree := (.advance 4 6 t200236)
theorem t183325_ok : checkTreeNode 12 85 13 [3,1,8,0,6,7,10,11,5,0,2] [] [] t183325 = true := by
  dsimp only [t183325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200236_ok]
  decide +kernel
def t183324 : CertTree := (.conflictDup 4 7 7 11)
theorem t183324_ok : checkTreeNode 12 85 13 [3,1,0,7,6,12,8,10,5,9,2] [] [] t183324 = true := by
  decide +kernel
def t183323 : CertTree := (.conflictDup 0 3 8 11)
theorem t183323_ok : checkTreeNode 12 85 13 [3,1,12,7,6,0,8,10,5,9,2] [] [] t183323 = true := by
  decide +kernel
def t183322 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183322_ok : checkTreeNode 12 85 13 [3,1,0,7,6,0,8,10,5,9,2] [12] [] t183322 = true := by
  decide +kernel
def t183321 : CertTree := (.conflictDup 6 8 8 11)
theorem t183321_ok : checkTreeNode 12 85 13 [3,1,7,0,6,0,9,10,5,12,2] [] [] t183321 = true := by
  decide +kernel
def t183320 : CertTree := (.branch false t200233 [(3,t200234),(9,t200235)])
theorem t183320_ok : checkTreeNode 12 85 13 [3,1,7,0,6,12,9,10,5,0,2] [] [] t183320 = true := by
  dsimp only [t183320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200233_ok,t200234_ok,t200235_ok]
  decide +kernel
def t183319 : CertTree := (.conflictDup 2 4 6 8)
theorem t183319_ok : checkTreeNode 12 85 13 [3,1,7,12,6,0,9,10,5,0,2] [] [] t183319 = true := by
  decide +kernel
def t183318 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t183318_ok : checkTreeNode 12 85 13 [3,1,7,0,6,0,9,10,5,0,2] [12] [] t183318 = true := by
  decide +kernel
def t183317 : CertTree := (.conflictDup 5 7 8 11)
theorem t183317_ok : checkTreeNode 12 85 13 [3,1,7,0,6,10,9,0,5,12,2] [] [] t183317 = true := by
  decide +kernel
def t183316 : CertTree := (.branch false t200230 [(3,t200231),(9,t200232)])
theorem t183316_ok : checkTreeNode 12 85 13 [3,1,7,0,6,10,9,12,5,0,2] [] [] t183316 = true := by
  dsimp only [t183316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200230_ok,t200231_ok,t200232_ok]
  decide +kernel
def t183315 : CertTree := (.conflictDup 2 4 5 7)
theorem t183315_ok : checkTreeNode 12 85 13 [3,1,7,12,6,10,9,0,5,0,2] [] [] t183315 = true := by
  decide +kernel
def t183314 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t183314_ok : checkTreeNode 12 85 13 [3,1,7,0,6,10,9,0,5,0,2] [12] [] t183314 = true := by
  decide +kernel
def t183313 : CertTree := (.conflictDup 5 7 8 11)
theorem t183313_ok : checkTreeNode 12 85 13 [3,1,7,0,6,9,10,0,5,12,2] [] [] t183313 = true := by
  decide +kernel
def t183312 : CertTree := (.branch false t200227 [(3,t200228),(9,t200229)])
theorem t183312_ok : checkTreeNode 12 85 13 [3,1,7,0,6,9,10,12,5,0,2] [] [] t183312 = true := by
  dsimp only [t183312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200227_ok,t200228_ok,t200229_ok]
  decide +kernel
def t183311 : CertTree := (.conflictDup 2 4 5 7)
theorem t183311_ok : checkTreeNode 12 85 13 [3,1,7,12,6,9,10,0,5,0,2] [] [] t183311 = true := by
  decide +kernel
def t183310 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t183310_ok : checkTreeNode 12 85 13 [3,1,7,0,6,9,10,0,5,0,2] [12] [] t183310 = true := by
  decide +kernel
def t153370 : CertTree := (.conflictDup 4 6 7 9)
theorem t153370_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,11,5,7,2] [] [] t153370 = true := by
  decide +kernel
def t153369 : CertTree := (.advance 8 10 t183328)
theorem t153369_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,8,0,5,7,2] [] [] t153369 = true := by
  dsimp only [t153369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183328_ok]
  decide +kernel
def t153368 : CertTree := (.conflictDup 1 3 8 10)
theorem t153368_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,8,0,5,7,2] [] [] t153368 = true := by
  decide +kernel
def t153367 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t153367_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,0,5,7,2] [11] [] t153367 = true := by
  decide +kernel
def t153366 : CertTree := (.conflictDup 3 5 7 9)
theorem t153366_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,11,5,7,2] [] [] t153366 = true := by
  decide +kernel
def t153365 : CertTree := (.advance 8 10 t183327)
theorem t153365_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,8,0,5,7,2] [] [] t153365 = true := by
  dsimp only [t153365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183327_ok]
  decide +kernel
def t153364 : CertTree := (.conflictDup 1 3 8 10)
theorem t153364_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,8,0,5,7,2] [] [] t153364 = true := by
  decide +kernel
def t153363 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153363_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,0,5,7,2] [11] [] t153363 = true := by
  decide +kernel
def t153362 : CertTree := (.conflictDup 0 3 9 11)
theorem t153362_ok : checkTreeNode 12 85 12 [3,1,9,0,6,8,0,7,5,11,2] [] [] t153362 = true := by
  decide +kernel
def t153361 : CertTree := (.dual 10000 [(1111,p 0xb96a48b52068a41852082902),(1667,p 0x5a94)] [])
theorem t153361_ok : checkTreeNode 12 85 12 [3,1,9,0,6,8,11,7,5,0,2] [] [] t153361 = true := by
  decide +kernel
def t153360 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t153360_ok : checkTreeNode 12 85 12 [3,1,9,11,6,8,0,7,5,0,2] [] [] t153360 = true := by
  decide +kernel
def t153359 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t153359_ok : checkTreeNode 12 85 12 [3,1,9,0,6,8,0,7,5,0,2] [11] [] t153359 = true := by
  decide +kernel
def t153358 : CertTree := (.conflictDup 0 3 9 11)
theorem t153358_ok : checkTreeNode 12 85 12 [3,1,9,0,6,8,7,0,5,11,2] [] [] t153358 = true := by
  decide +kernel
def t153357 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c78c41862082902),(2,p 0x5cb5242908)] [])
theorem t153357_ok : checkTreeNode 12 85 12 [3,1,9,0,6,8,7,11,5,0,2] [] [] t153357 = true := by
  decide +kernel
def t153356 : CertTree := (.conflictDup 1 4 4 7)
theorem t153356_ok : checkTreeNode 12 85 12 [3,1,9,11,6,8,7,0,5,0,2] [] [] t153356 = true := by
  decide +kernel
def t153355 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t153355_ok : checkTreeNode 12 85 12 [3,1,9,0,6,8,7,0,5,0,2] [11] [] t153355 = true := by
  decide +kernel
def t153354 : CertTree := (.dual 9999 [(833,p 0x44831458a41852082902),(1667,p 0x3c63142908)] [])
theorem t153354_ok : checkTreeNode 12 85 12 [3,1,8,0,6,0,7,10,5,11,2] [] [] t153354 = true := by
  decide +kernel
def t153353 : CertTree := (.conflictDup 4 6 6 8)
theorem t153353_ok : checkTreeNode 12 85 12 [3,1,8,0,6,11,7,10,5,0,2] [] [] t153353 = true := by
  decide +kernel
def t153352 : CertTree := (.conflictDup 3 5 6 8)
theorem t153352_ok : checkTreeNode 12 85 12 [3,1,8,11,6,0,7,10,5,0,2] [] [] t153352 = true := by
  decide +kernel
def t153351 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t153351_ok : checkTreeNode 12 85 12 [3,1,8,0,6,0,7,10,5,0,2] [11] [] t153351 = true := by
  decide +kernel
def t153350 : CertTree := (.conflictDup 4 6 8 10)
theorem t153350_ok : checkTreeNode 12 85 12 [3,1,8,0,6,10,7,0,5,11,2] [] [] t153350 = true := by
  decide +kernel
def t153349 : CertTree := (.conflictDup 4 6 7 9)
theorem t153349_ok : checkTreeNode 12 85 12 [3,1,8,0,6,10,7,11,5,0,2] [] [] t153349 = true := by
  decide +kernel
def t153348 : CertTree := (.conflictDup 3 5 5 7)
theorem t153348_ok : checkTreeNode 12 85 12 [3,1,8,11,6,10,7,0,5,0,2] [] [] t153348 = true := by
  decide +kernel
def t153347 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t153347_ok : checkTreeNode 12 85 12 [3,1,8,0,6,10,7,0,5,0,2] [11] [] t153347 = true := by
  decide +kernel
def t153346 : CertTree := (.conflictDup 5 7 7 9)
theorem t153346_ok : checkTreeNode 12 85 12 [3,1,0,8,6,7,9,11,5,10,2] [] [] t153346 = true := by
  decide +kernel
def t153345 : CertTree := (.conflictDup 1 3 9 11)
theorem t153345_ok : checkTreeNode 12 85 12 [3,1,11,8,6,7,9,0,5,10,2] [] [] t153345 = true := by
  decide +kernel
def t153344 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t153344_ok : checkTreeNode 12 85 12 [3,1,0,8,6,7,9,0,5,10,2] [11] [] t153344 = true := by
  decide +kernel
def t153343 : CertTree := (.conflictDup 4 6 9 11)
theorem t153343_ok : checkTreeNode 12 85 12 [3,1,8,0,6,7,0,10,5,11,2] [] [] t153343 = true := by
  decide +kernel
def t153342 : CertTree := (.advance 0 3 t183326)
theorem t153342_ok : checkTreeNode 12 85 12 [3,1,8,0,6,7,11,10,5,0,2] [] [] t153342 = true := by
  dsimp only [t153342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183326_ok]
  decide +kernel
def t153341 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t153341_ok : checkTreeNode 12 85 12 [3,1,8,11,6,7,0,10,5,0,2] [] [] t153341 = true := by
  decide +kernel
def t153340 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t153340_ok : checkTreeNode 12 85 12 [3,1,8,0,6,7,0,10,5,0,2] [11] [] t153340 = true := by
  decide +kernel
def t153339 : CertTree := (.conflictDup 4 6 9 11)
theorem t153339_ok : checkTreeNode 12 85 12 [3,1,8,0,6,7,10,0,5,11,2] [] [] t153339 = true := by
  decide +kernel
def t153338 : CertTree := (.advance 0 3 t183325)
theorem t153338_ok : checkTreeNode 12 85 12 [3,1,8,0,6,7,10,11,5,0,2] [] [] t153338 = true := by
  dsimp only [t153338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183325_ok]
  decide +kernel
def t153337 : CertTree := (.conflictDup 3 5 5 7)
theorem t153337_ok : checkTreeNode 12 85 12 [3,1,8,11,6,7,10,0,5,0,2] [] [] t153337 = true := by
  decide +kernel
def t153336 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t153336_ok : checkTreeNode 12 85 12 [3,1,8,0,6,7,10,0,5,0,2] [11] [] t153336 = true := by
  decide +kernel
def t153335 : CertTree := (.branch false t183322 [(2,t183323),(5,t183324)])
theorem t153335_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,8,10,5,9,2] [] [] t153335 = true := by
  dsimp only [t153335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183322_ok,t183323_ok,t183324_ok]
  decide +kernel
def t153334 : CertTree := (.branch false t183318 [(3,t183319),(5,t183320),(9,t183321)])
theorem t153334_ok : checkTreeNode 12 85 12 [3,1,7,0,6,0,9,10,5,0,2] [] [] t153334 = true := by
  dsimp only [t153334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183318_ok,t183319_ok,t183320_ok,t183321_ok]
  decide +kernel
def t153333 : CertTree := (.branch false t183314 [(3,t183315),(7,t183316),(9,t183317)])
theorem t153333_ok : checkTreeNode 12 85 12 [3,1,7,0,6,10,9,0,5,0,2] [] [] t153333 = true := by
  dsimp only [t153333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183314_ok,t183315_ok,t183316_ok,t183317_ok]
  decide +kernel
def t153332 : CertTree := (.branch false t183310 [(3,t183311),(7,t183312),(9,t183313)])
theorem t153332_ok : checkTreeNode 12 85 12 [3,1,7,0,6,9,10,0,5,0,2] [] [] t153332 = true := by
  dsimp only [t153332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183310_ok,t183311_ok,t183312_ok,t183313_ok]
  decide +kernel
def t113745 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t113745_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,10,5,7,2] [] [] t113745 = true := by
  decide +kernel
def t113744 : CertTree := (.branch false t153367 [(2,t153368),(3,t153369),(7,t153370)])
theorem t113744_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,8,0,5,7,2] [] [] t113744 = true := by
  dsimp only [t113744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153367_ok,t153368_ok,t153369_ok,t153370_ok]
  decide +kernel
def t113743 : CertTree := (.branch false t153363 [(2,t153364),(5,t153365),(7,t153366)])
theorem t113743_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,8,0,5,7,2] [] [] t113743 = true := by
  dsimp only [t113743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153363_ok,t153364_ok,t153365_ok,t153366_ok]
  decide +kernel
def t113742 : CertTree := (.conflictDup 0 3 8 11)
theorem t113742_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,8,0,5,7,2] [] [] t113742 = true := by
  decide +kernel
def t113741 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113741_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,0,5,7,2] [10] [] t113741 = true := by
  decide +kernel
def t113740 : CertTree := (.conflictDup 7 9 9 11)
theorem t113740_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,7,5,10,2] [] [] t113740 = true := by
  decide +kernel
def t113739 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113739_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,10,7,5,0,2] [] [] t113739 = true := by
  decide +kernel
def t113738 : CertTree := (.conflictDup 0 3 4 6)
theorem t113738_ok : checkTreeNode 12 85 11 [3,1,10,9,6,8,0,7,5,0,2] [] [] t113738 = true := by
  decide +kernel
def t113737 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113737_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,7,5,0,2] [10] [] t113737 = true := by
  decide +kernel
def t113736 : CertTree := (.branch false t153359 [(3,t153360),(6,t153361),(9,t153362)])
theorem t113736_ok : checkTreeNode 12 85 11 [3,1,9,0,6,8,0,7,5,0,2] [] [] t113736 = true := by
  dsimp only [t113736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153359_ok,t153360_ok,t153361_ok,t153362_ok]
  decide +kernel
def t113735 : CertTree := (.conflictDup 7 9 9 11)
theorem t113735_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,7,5,10,2] [] [] t113735 = true := by
  decide +kernel
def t113734 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113734_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,10,7,5,0,2] [] [] t113734 = true := by
  decide +kernel
def t113733 : CertTree := (.conflictDup 0 3 3 5)
theorem t113733_ok : checkTreeNode 12 85 11 [3,1,10,8,6,9,0,7,5,0,2] [] [] t113733 = true := by
  decide +kernel
def t113732 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113732_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,7,5,0,2] [10] [] t113732 = true := by
  decide +kernel
def t113731 : CertTree := (.branch false t153355 [(3,t153356),(7,t153357),(9,t153358)])
theorem t113731_ok : checkTreeNode 12 85 11 [3,1,9,0,6,8,7,0,5,0,2] [] [] t113731 = true := by
  dsimp only [t113731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153355_ok,t153356_ok,t153357_ok,t153358_ok]
  decide +kernel
def t113730 : CertTree := (.conflictDup 4 6 8 10)
theorem t113730_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,7,0,5,10,2] [] [] t113730 = true := by
  decide +kernel
def t113729 : CertTree := (.conflictDup 4 6 7 9)
theorem t113729_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,7,10,5,0,2] [] [] t113729 = true := by
  decide +kernel
def t113728 : CertTree := (.conflictDup 0 4 4 7)
theorem t113728_ok : checkTreeNode 12 85 11 [3,1,10,8,6,9,7,0,5,0,2] [] [] t113728 = true := by
  decide +kernel
def t113727 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113727_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,7,0,5,0,2] [10] [] t113727 = true := by
  decide +kernel
def t113726 : CertTree := (.conflictDup 0 3 9 11)
theorem t113726_ok : checkTreeNode 12 85 11 [3,1,8,0,6,0,7,0,5,10,2] [] [] t113726 = true := by
  decide +kernel
def t113725 : CertTree := (.branch false t153351 [(3,t153352),(5,t153353),(9,t153354)])
theorem t113725_ok : checkTreeNode 12 85 11 [3,1,8,0,6,0,7,10,5,0,2] [] [] t113725 = true := by
  dsimp only [t113725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153351_ok,t153352_ok,t153353_ok,t153354_ok]
  decide +kernel
def t113724 : CertTree := (.branch false t153347 [(3,t153348),(7,t153349),(9,t153350)])
theorem t113724_ok : checkTreeNode 12 85 11 [3,1,8,0,6,10,7,0,5,0,2] [] [] t113724 = true := by
  dsimp only [t113724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153347_ok,t153348_ok,t153349_ok,t153350_ok]
  decide +kernel
def t113723 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t113723_ok : checkTreeNode 12 85 11 [3,1,8,10,6,0,7,0,5,0,2] [] [] t113723 = true := by
  decide +kernel
def t113722 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t113722_ok : checkTreeNode 12 85 11 [3,1,8,0,6,0,7,0,5,0,2] [10] [] t113722 = true := by
  decide +kernel
def t113721 : CertTree := (.conflictDup 5 7 7 9)
theorem t113721_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,8,10,5,9,2] [] [] t113721 = true := by
  decide +kernel
def t113720 : CertTree := (.conflictDup 3 5 8 11)
theorem t113720_ok : checkTreeNode 12 85 11 [3,1,0,10,6,7,8,0,5,9,2] [] [] t113720 = true := by
  decide +kernel
def t113719 : CertTree := (.conflictDup 1 3 9 11)
theorem t113719_ok : checkTreeNode 12 85 11 [3,1,10,0,6,7,8,0,5,9,2] [] [] t113719 = true := by
  decide +kernel
def t113718 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113718_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,8,0,5,9,2] [10] [] t113718 = true := by
  decide +kernel
def t113717 : CertTree := (.branch false t153344 [(2,t153345),(7,t153346)])
theorem t113717_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,9,0,5,10,2] [] [] t113717 = true := by
  dsimp only [t113717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153344_ok,t153345_ok,t153346_ok]
  decide +kernel
def t113716 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113716_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,9,10,5,0,2] [] [] t113716 = true := by
  decide +kernel
def t113715 : CertTree := (.conflictDup 0 4 4 7)
theorem t113715_ok : checkTreeNode 12 85 11 [3,1,10,8,6,7,9,0,5,0,2] [] [] t113715 = true := by
  decide +kernel
def t113714 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113714_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,9,0,5,0,2] [10] [] t113714 = true := by
  decide +kernel
def t113713 : CertTree := (.conflictDup 0 3 9 11)
theorem t113713_ok : checkTreeNode 12 85 11 [3,1,8,0,6,7,0,0,5,10,2] [] [] t113713 = true := by
  decide +kernel
def t113712 : CertTree := (.branch false t153340 [(3,t153341),(6,t153342),(9,t153343)])
theorem t113712_ok : checkTreeNode 12 85 11 [3,1,8,0,6,7,0,10,5,0,2] [] [] t113712 = true := by
  dsimp only [t113712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153340_ok,t153341_ok,t153342_ok,t153343_ok]
  decide +kernel
def t113711 : CertTree := (.branch false t153336 [(3,t153337),(7,t153338),(9,t153339)])
theorem t113711_ok : checkTreeNode 12 85 11 [3,1,8,0,6,7,10,0,5,0,2] [] [] t113711 = true := by
  dsimp only [t113711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153336_ok,t153337_ok,t153338_ok,t153339_ok]
  decide +kernel
def t113710 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t113710_ok : checkTreeNode 12 85 11 [3,1,8,10,6,7,0,0,5,0,2] [] [] t113710 = true := by
  decide +kernel
def t113709 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t113709_ok : checkTreeNode 12 85 11 [3,1,8,0,6,7,0,0,5,0,2] [10] [] t113709 = true := by
  decide +kernel
def t113708 : CertTree := (.advance 9 11 t153335)
theorem t113708_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,8,10,5,9,2] [] [] t113708 = true := by
  dsimp only [t113708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153335_ok]
  decide +kernel
def t113707 : CertTree := (.conflictDup 4 6 8 11)
theorem t113707_ok : checkTreeNode 12 85 11 [3,1,0,7,6,10,8,0,5,9,2] [] [] t113707 = true := by
  decide +kernel
def t113706 : CertTree := (.conflictDup 1 3 9 11)
theorem t113706_ok : checkTreeNode 12 85 11 [3,1,10,7,6,0,8,0,5,9,2] [] [] t113706 = true := by
  decide +kernel
def t113705 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113705_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,8,0,5,9,2] [10] [] t113705 = true := by
  decide +kernel
def t113704 : CertTree := (.conflictDup 5 7 8 11)
theorem t113704_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,8,0,5,10,2] [] [] t113704 = true := by
  decide +kernel
def t113703 : CertTree := (.conflictDup 4 6 7 9)
theorem t113703_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,8,10,5,0,2] [] [] t113703 = true := by
  decide +kernel
def t113702 : CertTree := (.conflictDup 2 4 5 7)
theorem t113702_ok : checkTreeNode 12 85 11 [3,1,10,7,6,9,8,0,5,0,2] [] [] t113702 = true := by
  decide +kernel
def t113701 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113701_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,8,0,5,0,2] [10] [] t113701 = true := by
  decide +kernel
def t113700 : CertTree := (.conflictDup 5 7 8 11)
theorem t113700_ok : checkTreeNode 12 85 11 [3,1,0,7,6,8,9,0,5,10,2] [] [] t113700 = true := by
  decide +kernel
def t113699 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113699_ok : checkTreeNode 12 85 11 [3,1,0,7,6,8,9,10,5,0,2] [] [] t113699 = true := by
  decide +kernel
def t113698 : CertTree := (.conflictDup 2 4 5 7)
theorem t113698_ok : checkTreeNode 12 85 11 [3,1,10,7,6,8,9,0,5,0,2] [] [] t113698 = true := by
  decide +kernel
def t113697 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113697_ok : checkTreeNode 12 85 11 [3,1,0,7,6,8,9,0,5,0,2] [10] [] t113697 = true := by
  decide +kernel
def t113696 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t113696_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,9,0,5,10,2] [] [] t113696 = true := by
  decide +kernel
def t113695 : CertTree := (.advance 0 3 t153334)
theorem t113695_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,9,10,5,0,2] [] [] t113695 = true := by
  dsimp only [t113695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153334_ok]
  decide +kernel
def t113694 : CertTree := (.advance 0 3 t153333)
theorem t113694_ok : checkTreeNode 12 85 11 [3,1,7,0,6,10,9,0,5,0,2] [] [] t113694 = true := by
  dsimp only [t113694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153333_ok]
  decide +kernel
def t113693 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t113693_ok : checkTreeNode 12 85 11 [3,1,7,10,6,0,9,0,5,0,2] [] [] t113693 = true := by
  decide +kernel
def t113692 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t113692_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,9,0,5,0,2] [10] [] t113692 = true := by
  decide +kernel
def t113691 : CertTree := (.conflictDup 4 6 8 10)
theorem t113691_ok : checkTreeNode 12 85 11 [3,1,7,0,6,9,0,0,5,10,2] [] [] t113691 = true := by
  decide +kernel
def t113690 : CertTree := (.conflictDup 4 6 7 9)
theorem t113690_ok : checkTreeNode 12 85 11 [3,1,7,0,6,9,0,10,5,0,2] [] [] t113690 = true := by
  decide +kernel
def t113689 : CertTree := (.advance 0 3 t153332)
theorem t113689_ok : checkTreeNode 12 85 11 [3,1,7,0,6,9,10,0,5,0,2] [] [] t113689 = true := by
  dsimp only [t113689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153332_ok]
  decide +kernel
def t113688 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t113688_ok : checkTreeNode 12 85 11 [3,1,7,10,6,9,0,0,5,0,2] [] [] t113688 = true := by
  decide +kernel
def t113687 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t113687_ok : checkTreeNode 12 85 11 [3,1,7,0,6,9,0,0,5,0,2] [10] [] t113687 = true := by
  decide +kernel
def t74887 : CertTree := (.branch false t113741 [(2,t113742),(3,t113743),(5,t113744),(7,t113745)])
theorem t74887_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,0,5,7,2] [] [] t74887 = true := by
  dsimp only [t74887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113741_ok,t113742_ok,t113743_ok,t113744_ok,t113745_ok]
  decide +kernel
def t74886 : CertTree := (.conflictDup 4 6 8 10)
theorem t74886_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,7,5,9,2] [] [] t74886 = true := by
  decide +kernel
def t74885 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74885_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,9,7,5,0,2] [] [] t74885 = true := by
  decide +kernel
def t74884 : CertTree := (.branch false t113737 [(2,t113738),(6,t113739),(9,t113740)])
theorem t74884_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,0,7,5,0,2] [] [] t74884 = true := by
  dsimp only [t74884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113737_ok,t113738_ok,t113739_ok,t113740_ok]
  decide +kernel
def t74883 : CertTree := (.advance 1 3 t113736)
theorem t74883_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,0,7,5,0,2] [] [] t74883 = true := by
  dsimp only [t74883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113736_ok]
  decide +kernel
def t74882 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74882_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,7,5,0,2] [9] [] t74882 = true := by
  decide +kernel
def t74881 : CertTree := (.conflictDup 3 5 8 10)
theorem t74881_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,7,5,9,2] [] [] t74881 = true := by
  decide +kernel
def t74880 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t74880_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,9,7,5,0,2] [] [] t74880 = true := by
  decide +kernel
def t74879 : CertTree := (.branch false t113732 [(2,t113733),(6,t113734),(9,t113735)])
theorem t74879_ok : checkTreeNode 12 85 10 [3,1,0,8,6,9,0,7,5,0,2] [] [] t74879 = true := by
  dsimp only [t74879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113732_ok,t113733_ok,t113734_ok,t113735_ok]
  decide +kernel
def t74878 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t74878_ok : checkTreeNode 12 85 10 [3,1,9,8,6,0,0,7,5,0,2] [] [] t74878 = true := by
  decide +kernel
def t74877 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t74877_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,7,5,0,2] [9] [] t74877 = true := by
  decide +kernel
def t74876 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t74876_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,7,9,5,8,2] [] [] t74876 = true := by
  decide +kernel
def t74875 : CertTree := (.conflictDup 4 6 8 11)
theorem t74875_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,7,0,5,8,2] [] [] t74875 = true := by
  decide +kernel
def t74874 : CertTree := (.conflictDup 3 5 8 11)
theorem t74874_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,7,0,5,8,2] [] [] t74874 = true := by
  decide +kernel
def t74873 : CertTree := (.conflictDup 1 3 9 11)
theorem t74873_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,7,0,5,8,2] [] [] t74873 = true := by
  decide +kernel
def t74872 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t74872_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,7,0,5,8,2] [9] [] t74872 = true := by
  decide +kernel
def t74871 : CertTree := (.conflictDup 4 6 8 10)
theorem t74871_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,7,0,5,9,2] [] [] t74871 = true := by
  decide +kernel
def t74870 : CertTree := (.conflictDup 4 6 7 9)
theorem t74870_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,7,9,5,0,2] [] [] t74870 = true := by
  decide +kernel
def t74869 : CertTree := (.conflictDup 3 5 5 7)
theorem t74869_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,7,0,5,0,2] [] [] t74869 = true := by
  decide +kernel
def t74868 : CertTree := (.advance 1 3 t113731)
theorem t74868_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,7,0,5,0,2] [] [] t74868 = true := by
  dsimp only [t74868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113731_ok]
  decide +kernel
def t74867 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74867_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,7,0,5,0,2] [9] [] t74867 = true := by
  decide +kernel
def t74866 : CertTree := (.conflictDup 3 5 8 10)
theorem t74866_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,7,0,5,9,2] [] [] t74866 = true := by
  decide +kernel
def t74865 : CertTree := (.conflictDup 3 5 7 9)
theorem t74865_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,7,9,5,0,2] [] [] t74865 = true := by
  decide +kernel
def t74864 : CertTree := (.branch false t113727 [(2,t113728),(7,t113729),(9,t113730)])
theorem t74864_ok : checkTreeNode 12 85 10 [3,1,0,8,6,9,7,0,5,0,2] [] [] t74864 = true := by
  dsimp only [t74864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113727_ok,t113728_ok,t113729_ok,t113730_ok]
  decide +kernel
def t74863 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74863_ok : checkTreeNode 12 85 10 [3,1,9,8,6,0,7,0,5,0,2] [] [] t74863 = true := by
  decide +kernel
def t74862 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74862_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,7,0,5,0,2] [9] [] t74862 = true := by
  decide +kernel
def t74861 : CertTree := (.branch false t113722 [(3,t113723),(5,t113724),(7,t113725),(9,t113726)])
theorem t74861_ok : checkTreeNode 12 85 10 [3,1,8,0,6,0,7,0,5,0,2] [] [] t74861 = true := by
  dsimp only [t74861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113722_ok,t113723_ok,t113724_ok,t113725_ok,t113726_ok]
  decide +kernel
def t74860 : CertTree := (.branch false t113718 [(2,t113719),(3,t113720),(7,t113721)])
theorem t74860_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,8,0,5,9,2] [] [] t74860 = true := by
  dsimp only [t74860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113718_ok,t113719_ok,t113720_ok,t113721_ok]
  decide +kernel
def t74859 : CertTree := (.dual 10000 [(417,p 0x2e5a922d4816a38f34518828c2),(416,p 0x2e5a922d4816a38f2c518820c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t74859_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,8,9,5,0,2] [] [] t74859 = true := by
  decide +kernel
def t74858 : CertTree := (.conflictDup 3 5 5 7)
theorem t74858_ok : checkTreeNode 12 85 10 [3,1,0,9,6,7,8,0,5,0,2] [] [] t74858 = true := by
  decide +kernel
def t74857 : CertTree := (.conflictDup 0 3 4 6)
theorem t74857_ok : checkTreeNode 12 85 10 [3,1,9,0,6,7,8,0,5,0,2] [] [] t74857 = true := by
  decide +kernel
def t74856 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74856_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,8,0,5,0,2] [9] [] t74856 = true := by
  decide +kernel
def t74855 : CertTree := (.conflictDup 3 5 8 10)
theorem t74855_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,0,0,5,9,2] [] [] t74855 = true := by
  decide +kernel
def t74854 : CertTree := (.conflictDup 3 5 7 9)
theorem t74854_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,0,9,5,0,2] [] [] t74854 = true := by
  decide +kernel
def t74853 : CertTree := (.branch false t113714 [(2,t113715),(7,t113716),(9,t113717)])
theorem t74853_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,9,0,5,0,2] [] [] t74853 = true := by
  dsimp only [t74853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113714_ok,t113715_ok,t113716_ok,t113717_ok]
  decide +kernel
def t74852 : CertTree := (.conflictDup 0 3 4 6)
theorem t74852_ok : checkTreeNode 12 85 10 [3,1,9,8,6,7,0,0,5,0,2] [] [] t74852 = true := by
  decide +kernel
def t74851 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74851_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,0,0,5,0,2] [9] [] t74851 = true := by
  decide +kernel
def t74850 : CertTree := (.branch false t113709 [(3,t113710),(6,t113711),(7,t113712),(9,t113713)])
theorem t74850_ok : checkTreeNode 12 85 10 [3,1,8,0,6,7,0,0,5,0,2] [] [] t74850 = true := by
  dsimp only [t74850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113709_ok,t113710_ok,t113711_ok,t113712_ok,t113713_ok]
  decide +kernel
def t74849 : CertTree := (.branch false t113705 [(2,t113706),(5,t113707),(7,t113708)])
theorem t74849_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,8,0,5,9,2] [] [] t74849 = true := by
  dsimp only [t74849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113705_ok,t113706_ok,t113707_ok,t113708_ok]
  decide +kernel
def t74848 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t74848_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,8,9,5,0,2] [] [] t74848 = true := by
  decide +kernel
def t74847 : CertTree := (.branch false t113701 [(2,t113702),(7,t113703),(9,t113704)])
theorem t74847_ok : checkTreeNode 12 85 10 [3,1,0,7,6,9,8,0,5,0,2] [] [] t74847 = true := by
  dsimp only [t74847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113701_ok,t113702_ok,t113703_ok,t113704_ok]
  decide +kernel
def t74846 : CertTree := (.conflictDup 0 3 3 5)
theorem t74846_ok : checkTreeNode 12 85 10 [3,1,9,7,6,0,8,0,5,0,2] [] [] t74846 = true := by
  decide +kernel
def t74845 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74845_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,8,0,5,0,2] [9] [] t74845 = true := by
  decide +kernel
def t74844 : CertTree := (.conflictDup 4 6 8 10)
theorem t74844_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,0,0,5,9,2] [] [] t74844 = true := by
  decide +kernel
def t74843 : CertTree := (.conflictDup 4 6 7 9)
theorem t74843_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,0,9,5,0,2] [] [] t74843 = true := by
  decide +kernel
def t74842 : CertTree := (.branch false t113697 [(2,t113698),(7,t113699),(9,t113700)])
theorem t74842_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,9,0,5,0,2] [] [] t74842 = true := by
  dsimp only [t74842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113697_ok,t113698_ok,t113699_ok,t113700_ok]
  decide +kernel
def t74841 : CertTree := (.conflictDup 0 3 3 5)
theorem t74841_ok : checkTreeNode 12 85 10 [3,1,9,7,6,8,0,0,5,0,2] [] [] t74841 = true := by
  decide +kernel
def t74840 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74840_ok : checkTreeNode 12 85 10 [3,1,0,7,6,8,0,0,5,0,2] [9] [] t74840 = true := by
  decide +kernel
def t74839 : CertTree := (.conflictDup 0 3 9 11)
theorem t74839_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,0,0,5,9,2] [] [] t74839 = true := by
  decide +kernel
def t74838 : CertTree := (.dual 9998 [(833,p 0x172d4916a41344731468a41852082902),(2500,p 0x5a943c63182108),(2500,p 0x1e318c)] [])
theorem t74838_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,0,9,5,0,2] [] [] t74838 = true := by
  decide +kernel
def t74837 : CertTree := (.branch false t113692 [(3,t113693),(5,t113694),(7,t113695),(9,t113696)])
theorem t74837_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,9,0,5,0,2] [] [] t74837 = true := by
  dsimp only [t74837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113692_ok,t113693_ok,t113694_ok,t113695_ok,t113696_ok]
  decide +kernel
def t74836 : CertTree := (.branch false t113687 [(3,t113688),(6,t113689),(7,t113690),(9,t113691)])
theorem t74836_ok : checkTreeNode 12 85 10 [3,1,7,0,6,9,0,0,5,0,2] [] [] t74836 = true := by
  dsimp only [t74836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113687_ok,t113688_ok,t113689_ok,t113690_ok,t113691_ok]
  decide +kernel
def t74835 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t74835_ok : checkTreeNode 12 85 10 [3,1,7,9,6,0,0,0,5,0,2] [] [] t74835 = true := by
  decide +kernel
def t74834 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t74834_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,0,0,5,0,2] [9] [] t74834 = true := by
  decide +kernel
def t40299 : CertTree := (.dual 10001 [(1429,p 0x2268c628b1c318818c2),(2857,p 0xf34631458e18c4),(1428,p 0x3c63182108)] [])
theorem t40299_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,8,5,7,2] [] [] t40299 = true := by
  decide +kernel
def t40298 : CertTree := (.advance 9 11 t74887)
theorem t40298_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,8,0,5,7,2] [] [] t40298 = true := by
  dsimp only [t40298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74887_ok]
  decide +kernel
def t40297 : CertTree := (.conflictDup 4 6 8 11)
theorem t40297_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,0,0,5,7,2] [] [] t40297 = true := by
  decide +kernel
def t40296 : CertTree := (.conflictDup 3 5 8 11)
theorem t40296_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,0,0,5,7,2] [] [] t40296 = true := by
  decide +kernel
def t40295 : CertTree := (.conflictDup 1 3 9 11)
theorem t40295_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,0,0,5,7,2] [] [] t40295 = true := by
  decide +kernel
def t40294 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t40294_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,0,5,7,2] [8] [] t40294 = true := by
  decide +kernel
def t40293 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t40293_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,7,5,8,2] [] [] t40293 = true := by
  decide +kernel
def t40292 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40292_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,8,7,5,0,2] [] [] t40292 = true := by
  decide +kernel
def t40291 : CertTree := (.branch false t74882 [(2,t74883),(3,t74884),(6,t74885),(9,t74886)])
theorem t40291_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,0,7,5,0,2] [] [] t40291 = true := by
  dsimp only [t40291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74882_ok,t74883_ok,t74884_ok,t74885_ok,t74886_ok]
  decide +kernel
def t40290 : CertTree := (.branch false t74877 [(2,t74878),(5,t74879),(6,t74880),(9,t74881)])
theorem t40290_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,0,7,5,0,2] [] [] t40290 = true := by
  dsimp only [t40290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74877_ok,t74878_ok,t74879_ok,t74880_ok,t74881_ok]
  decide +kernel
def t40289 : CertTree := (.conflictDup 0 3 7 9)
theorem t40289_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,0,7,5,0,2] [] [] t40289 = true := by
  decide +kernel
def t40288 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t40288_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,7,5,0,2] [8] [] t40288 = true := by
  decide +kernel
def t40287 : CertTree := (.branch false t74872 [(2,t74873),(3,t74874),(5,t74875),(7,t74876)])
theorem t40287_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,7,0,5,8,2] [] [] t40287 = true := by
  dsimp only [t40287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74872_ok,t74873_ok,t74874_ok,t74875_ok,t74876_ok]
  decide +kernel
def t40286 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40286_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,7,8,5,0,2] [] [] t40286 = true := by
  decide +kernel
def t40285 : CertTree := (.branch false t74867 [(2,t74868),(3,t74869),(7,t74870),(9,t74871)])
theorem t40285_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,7,0,5,0,2] [] [] t40285 = true := by
  dsimp only [t40285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74867_ok,t74868_ok,t74869_ok,t74870_ok,t74871_ok]
  decide +kernel
def t40284 : CertTree := (.branch false t74862 [(2,t74863),(5,t74864),(7,t74865),(9,t74866)])
theorem t40284_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,7,0,5,0,2] [] [] t40284 = true := by
  dsimp only [t40284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74862_ok,t74863_ok,t74864_ok,t74865_ok,t74866_ok]
  decide +kernel
def t40283 : CertTree := (.advance 1 3 t74861)
theorem t40283_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,7,0,5,0,2] [] [] t40283 = true := by
  dsimp only [t40283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74861_ok]
  decide +kernel
def t40282 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40282_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,7,0,5,0,2] [8] [] t40282 = true := by
  decide +kernel
def t40281 : CertTree := (.conflictDup 4 6 8 10)
theorem t40281_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,0,0,5,8,2] [] [] t40281 = true := by
  decide +kernel
def t40280 : CertTree := (.conflictDup 4 6 7 9)
theorem t40280_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,0,8,5,0,2] [] [] t40280 = true := by
  decide +kernel
def t40279 : CertTree := (.branch false t74856 [(2,t74857),(3,t74858),(7,t74859),(9,t74860)])
theorem t40279_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,8,0,5,0,2] [] [] t40279 = true := by
  dsimp only [t40279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74856_ok,t74857_ok,t74858_ok,t74859_ok,t74860_ok]
  decide +kernel
def t40278 : CertTree := (.branch false t74851 [(2,t74852),(6,t74853),(7,t74854),(9,t74855)])
theorem t40278_ok : checkTreeNode 12 85 9 [3,1,0,8,6,7,0,0,5,0,2] [] [] t40278 = true := by
  dsimp only [t40278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74851_ok,t74852_ok,t74853_ok,t74854_ok,t74855_ok]
  decide +kernel
def t40277 : CertTree := (.advance 1 3 t74850)
theorem t40277_ok : checkTreeNode 12 85 9 [3,1,8,0,6,7,0,0,5,0,2] [] [] t40277 = true := by
  dsimp only [t40277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74850_ok]
  decide +kernel
def t40276 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t40276_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,0,0,5,0,2] [8] [] t40276 = true := by
  decide +kernel
def t40275 : CertTree := (.conflictDup 3 5 8 10)
theorem t40275_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,0,0,5,8,2] [] [] t40275 = true := by
  decide +kernel
def t40274 : CertTree := (.conflictDup 3 5 7 9)
theorem t40274_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,0,8,5,0,2] [] [] t40274 = true := by
  decide +kernel
def t40273 : CertTree := (.branch false t74845 [(2,t74846),(5,t74847),(7,t74848),(9,t74849)])
theorem t40273_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,8,0,5,0,2] [] [] t40273 = true := by
  dsimp only [t40273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74845_ok,t74846_ok,t74847_ok,t74848_ok,t74849_ok]
  decide +kernel
def t40272 : CertTree := (.branch false t74840 [(2,t74841),(6,t74842),(7,t74843),(9,t74844)])
theorem t40272_ok : checkTreeNode 12 85 9 [3,1,0,7,6,8,0,0,5,0,2] [] [] t40272 = true := by
  dsimp only [t40272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74840_ok,t74841_ok,t74842_ok,t74843_ok,t74844_ok]
  decide +kernel
def t40271 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t40271_ok : checkTreeNode 12 85 9 [3,1,8,7,6,0,0,0,5,0,2] [] [] t40271 = true := by
  decide +kernel
def t40270 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t40270_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,0,0,5,0,2] [8] [] t40270 = true := by
  decide +kernel
def t40269 : CertTree := (.branch false t74834 [(3,t74835),(5,t74836),(6,t74837),(7,t74838),(9,t74839)])
theorem t40269_ok : checkTreeNode 12 85 9 [3,1,7,0,6,0,0,0,5,0,2] [] [] t40269 = true := by
  dsimp only [t40269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74834_ok,t74835_ok,t74836_ok,t74837_ok,t74838_ok,t74839_ok]
  decide +kernel
def t19832 : CertTree := (.branch false t40294 [(2,t40295),(3,t40296),(5,t40297),(6,t40298),(7,t40299)])
theorem t19832_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,0,0,5,7,2] [] [] t19832 = true := by
  dsimp only [t19832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40294_ok,t40295_ok,t40296_ok,t40297_ok,t40298_ok,t40299_ok]
  decide +kernel
def t19831 : CertTree := (.branch false t40288 [(2,t40289),(3,t40290),(5,t40291),(6,t40292),(9,t40293)])
theorem t19831_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,0,7,5,0,2] [] [] t19831 = true := by
  dsimp only [t19831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40288_ok,t40289_ok,t40290_ok,t40291_ok,t40292_ok,t40293_ok]
  decide +kernel
def t19830 : CertTree := (.branch false t40282 [(2,t40283),(3,t40284),(5,t40285),(7,t40286),(9,t40287)])
theorem t19830_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,7,0,5,0,2] [] [] t19830 = true := by
  dsimp only [t19830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40282_ok,t40283_ok,t40284_ok,t40285_ok,t40286_ok,t40287_ok]
  decide +kernel
def t19829 : CertTree := (.branch false t40276 [(2,t40277),(3,t40278),(6,t40279),(7,t40280),(9,t40281)])
theorem t19829_ok : checkTreeNode 12 85 8 [3,1,0,0,6,7,0,0,5,0,2] [] [] t19829 = true := by
  dsimp only [t19829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40276_ok,t40277_ok,t40278_ok,t40279_ok,t40280_ok,t40281_ok]
  decide +kernel
def t19828 : CertTree := (.branch false t40270 [(2,t40271),(5,t40272),(6,t40273),(7,t40274),(9,t40275)])
theorem t19828_ok : checkTreeNode 12 85 8 [3,1,0,7,6,0,0,0,5,0,2] [] [] t19828 = true := by
  dsimp only [t19828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40270_ok,t40271_ok,t40272_ok,t40273_ok,t40274_ok,t40275_ok]
  decide +kernel
def t19827 : CertTree := (.advance 1 3 t40269)
theorem t19827_ok : checkTreeNode 12 85 8 [3,1,7,0,6,0,0,0,5,0,2] [] [] t19827 = true := by
  dsimp only [t19827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40269_ok]
  decide +kernel
def t19826 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19826_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,0,0,5,0,2] [7] [] t19826 = true := by
  decide +kernel
def t9092 : CertTree := (.branch false t19826 [(2,t19827),(3,t19828),(5,t19829),(6,t19830),(7,t19831),(9,t19832)])
theorem t9092_ok : checkTreeNode 12 85 7 [3,1,0,0,6,0,0,0,5,0,2] [] [] t9092 = true := by
  dsimp only [t9092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19826_ok,t19827_ok,t19828_ok,t19829_ok,t19830_ok,t19831_ok,t19832_ok]
  decide +kernel
end Pure12L85
