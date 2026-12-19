import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208134 : CertTree := (.conflictDup 3 6 6 8)
theorem t208134_ok : checkTreeNode 12 85 16 [1,2,0,10,4,9,8,15,7,5,6] [] [] t208134 = true := by
  decide +kernel
def t208133 : CertTree := (.conflictDup 0 3 8 11)
theorem t208133_ok : checkTreeNode 12 85 16 [1,2,15,10,4,9,8,0,7,5,6] [] [] t208133 = true := by
  decide +kernel
def t208132 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208132_ok : checkTreeNode 12 85 16 [1,2,0,10,4,9,8,0,7,5,6] [15] [] t208132 = true := by
  decide +kernel
def t201625 : CertTree := (.branch false t208132 [(2,t208133),(7,t208134)])
theorem t201625_ok : checkTreeNode 12 85 15 [1,2,0,10,4,9,8,0,7,5,6] [] [] t201625 = true := by
  dsimp only [t201625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208132_ok,t208133_ok,t208134_ok]
  decide +kernel
def t186574 : CertTree := (.advance 3 5 t201625)
theorem t186574_ok : checkTreeNode 12 85 14 [1,2,0,10,4,9,8,0,7,5,6] [] [] t186574 = true := by
  dsimp only [t186574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201625_ok]
  decide +kernel
def t157735 : CertTree := (.advance 4 6 t186574)
theorem t157735_ok : checkTreeNode 12 85 13 [1,2,0,10,4,9,8,0,7,5,6] [] [] t157735 = true := by
  dsimp only [t157735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186574_ok]
  decide +kernel
def t117768 : CertTree := (.advance 8 10 t157735)
theorem t117768_ok : checkTreeNode 12 85 12 [1,2,0,10,4,9,8,0,7,5,6] [] [] t117768 = true := by
  dsimp only [t117768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157735_ok]
  decide +kernel
def t117767 : CertTree := (.conflictDup 4 7 8 11)
theorem t117767_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,11,8,9,5,7] [] [] t117767 = true := by
  decide +kernel
def t117766 : CertTree := (.conflictDup 3 6 8 11)
theorem t117766_ok : checkTreeNode 12 85 12 [1,2,0,11,4,6,0,8,9,5,7] [] [] t117766 = true := by
  decide +kernel
def t117765 : CertTree := (.conflictDup 0 3 8 10)
theorem t117765_ok : checkTreeNode 12 85 12 [1,2,11,0,4,6,0,8,9,5,7] [] [] t117765 = true := by
  decide +kernel
def t117764 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117764_ok : checkTreeNode 12 85 12 [1,2,0,0,4,6,0,8,9,5,7] [11] [] t117764 = true := by
  decide +kernel
def t79325 : CertTree := (.conflictDup 6 8 8 11)
theorem t79325_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,10,8,7,5,6] [] [] t79325 = true := by
  decide +kernel
def t79324 : CertTree := (.dual 9999 [(769,p 0x54739839ca2c518828c2),(3077,p 0x739c18c6),(2308,p 0x39ce)] [])
theorem t79324_ok : checkTreeNode 12 85 11 [1,2,0,9,4,10,0,8,7,5,6] [] [] t79324 = true := by
  decide +kernel
def t79323 : CertTree := (.conflictDup 1 3 8 10)
theorem t79323_ok : checkTreeNode 12 85 11 [1,2,10,9,4,0,0,8,7,5,6] [] [] t79323 = true := by
  decide +kernel
def t79322 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79322_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,0,8,7,5,6] [10] [] t79322 = true := by
  decide +kernel
def t79321 : CertTree := (.conflictDup 6 8 8 11)
theorem t79321_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,10,7,5,6] [] [] t79321 = true := by
  decide +kernel
def t79320 : CertTree := (.advance 9 11 t117768)
theorem t79320_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,8,0,7,5,6] [] [] t79320 = true := by
  dsimp only [t79320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117768_ok]
  decide +kernel
def t79319 : CertTree := (.conflictDup 1 3 8 10)
theorem t79319_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,8,0,7,5,6] [] [] t79319 = true := by
  decide +kernel
def t79318 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79318_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,0,7,5,6] [10] [] t79318 = true := by
  decide +kernel
def t79317 : CertTree := (.conflictDup 6 8 8 11)
theorem t79317_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,8,10,7,5,6] [] [] t79317 = true := by
  decide +kernel
def t79316 : CertTree := (.conflictDup 5 7 8 11)
theorem t79316_ok : checkTreeNode 12 85 11 [1,2,0,9,4,10,8,0,7,5,6] [] [] t79316 = true := by
  decide +kernel
def t79315 : CertTree := (.conflictDup 1 3 8 10)
theorem t79315_ok : checkTreeNode 12 85 11 [1,2,10,9,4,0,8,0,7,5,6] [] [] t79315 = true := by
  decide +kernel
def t79314 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79314_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,8,0,7,5,6] [10] [] t79314 = true := by
  decide +kernel
def t79313 : CertTree := (.conflictDup 4 7 8 11)
theorem t79313_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,7,10,5,6] [] [] t79313 = true := by
  decide +kernel
def t79312 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79312_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,8,7,0,5,6] [] [] t79312 = true := by
  decide +kernel
def t79311 : CertTree := (.conflictDup 0 3 4 6)
theorem t79311_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,8,7,0,5,6] [] [] t79311 = true := by
  decide +kernel
def t79310 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79310_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,7,0,5,6] [10] [] t79310 = true := by
  decide +kernel
def t79309 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t79309_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,10,7,9,5,6] [] [] t79309 = true := by
  decide +kernel
def t79308 : CertTree := (.conflictDup 3 5 8 10)
theorem t79308_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,0,7,9,5,6] [] [] t79308 = true := by
  decide +kernel
def t79307 : CertTree := (.conflictDup 1 3 4 6)
theorem t79307_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,0,7,9,5,6] [] [] t79307 = true := by
  decide +kernel
def t79306 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79306_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,0,7,9,5,6] [10] [] t79306 = true := by
  decide +kernel
def t79305 : CertTree := (.conflictDup 4 7 8 11)
theorem t79305_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,9,7,10,5,6] [] [] t79305 = true := by
  decide +kernel
def t79304 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79304_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,9,7,0,5,6] [] [] t79304 = true := by
  decide +kernel
def t79303 : CertTree := (.conflictDup 1 3 4 6)
theorem t79303_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,9,7,0,5,6] [] [] t79303 = true := by
  decide +kernel
def t79302 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79302_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,9,7,0,5,6] [10] [] t79302 = true := by
  decide +kernel
def t79301 : CertTree := (.conflictDup 3 6 8 11)
theorem t79301_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,0,7,10,5,6] [] [] t79301 = true := by
  decide +kernel
def t79300 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79300_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,10,7,0,5,6] [] [] t79300 = true := by
  decide +kernel
def t79299 : CertTree := (.conflictDup 1 3 4 6)
theorem t79299_ok : checkTreeNode 12 85 11 [1,2,10,9,4,8,0,7,0,5,6] [] [] t79299 = true := by
  decide +kernel
def t79298 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79298_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,0,7,0,5,6] [10] [] t79298 = true := by
  decide +kernel
def t79297 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79297_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,10,7,9,5,6] [] [] t79297 = true := by
  decide +kernel
def t79296 : CertTree := (.conflictDup 4 6 8 10)
theorem t79296_ok : checkTreeNode 12 85 11 [1,2,0,8,4,10,0,7,9,5,6] [] [] t79296 = true := by
  decide +kernel
def t79295 : CertTree := (.conflictDup 1 4 8 11)
theorem t79295_ok : checkTreeNode 12 85 11 [1,2,10,8,4,0,0,7,9,5,6] [] [] t79295 = true := by
  decide +kernel
def t79294 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79294_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,0,7,9,5,6] [10] [] t79294 = true := by
  decide +kernel
def t79293 : CertTree := (.conflictDup 3 6 8 11)
theorem t79293_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,0,7,10,5,6] [] [] t79293 = true := by
  decide +kernel
def t79292 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79292_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,10,7,0,5,6] [] [] t79292 = true := by
  decide +kernel
def t79291 : CertTree := (.conflictDup 0 3 4 6)
theorem t79291_ok : checkTreeNode 12 85 11 [1,2,10,8,4,9,0,7,0,5,6] [] [] t79291 = true := by
  decide +kernel
def t79290 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79290_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,0,7,0,5,6] [10] [] t79290 = true := by
  decide +kernel
def t79289 : CertTree := (.conflictDup 6 8 8 10)
theorem t79289_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,7,8,10,5,6] [] [] t79289 = true := by
  decide +kernel
def t79288 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79288_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,7,8,0,5,6] [] [] t79288 = true := by
  decide +kernel
def t79287 : CertTree := (.conflictDup 0 3 4 6)
theorem t79287_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,7,8,0,5,6] [] [] t79287 = true := by
  decide +kernel
def t79286 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79286_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,7,8,0,5,6] [10] [] t79286 = true := by
  decide +kernel
def t79285 : CertTree := (.conflictDup 5 7 8 10)
theorem t79285_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,7,9,10,5,6] [] [] t79285 = true := by
  decide +kernel
def t79284 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79284_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,7,9,0,5,6] [] [] t79284 = true := by
  decide +kernel
def t79283 : CertTree := (.conflictDup 1 3 4 6)
theorem t79283_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,7,9,0,5,6] [] [] t79283 = true := by
  decide +kernel
def t79282 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79282_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,7,9,0,5,6] [10] [] t79282 = true := by
  decide +kernel
def t79281 : CertTree := (.conflictDup 3 6 8 11)
theorem t79281_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,7,0,10,5,6] [] [] t79281 = true := by
  decide +kernel
def t79280 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79280_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,7,10,0,5,6] [] [] t79280 = true := by
  decide +kernel
def t79279 : CertTree := (.conflictDup 2 4 4 7)
theorem t79279_ok : checkTreeNode 12 85 11 [1,2,10,9,4,8,7,0,0,5,6] [] [] t79279 = true := by
  decide +kernel
def t79278 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79278_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,7,0,0,5,6] [10] [] t79278 = true := by
  decide +kernel
def t79277 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79277_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,7,10,9,5,6] [] [] t79277 = true := by
  decide +kernel
def t79276 : CertTree := (.conflictDup 4 6 8 10)
theorem t79276_ok : checkTreeNode 12 85 11 [1,2,0,8,4,10,7,0,9,5,6] [] [] t79276 = true := by
  decide +kernel
def t79275 : CertTree := (.conflictDup 1 4 8 11)
theorem t79275_ok : checkTreeNode 12 85 11 [1,2,10,8,4,0,7,0,9,5,6] [] [] t79275 = true := by
  decide +kernel
def t79274 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79274_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,7,0,9,5,6] [10] [] t79274 = true := by
  decide +kernel
def t79273 : CertTree := (.conflictDup 3 6 8 11)
theorem t79273_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,7,0,10,5,6] [] [] t79273 = true := by
  decide +kernel
def t79272 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79272_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,7,10,0,5,6] [] [] t79272 = true := by
  decide +kernel
def t79271 : CertTree := (.conflictDup 1 4 4 7)
theorem t79271_ok : checkTreeNode 12 85 11 [1,2,10,8,4,9,7,0,0,5,6] [] [] t79271 = true := by
  decide +kernel
def t79270 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79270_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,7,0,0,5,6] [10] [] t79270 = true := by
  decide +kernel
def t79269 : CertTree := (.branch false t117764 [(2,t117765),(3,t117766),(6,t117767)])
theorem t79269_ok : checkTreeNode 12 85 11 [1,2,0,0,4,6,0,8,9,5,7] [] [] t79269 = true := by
  dsimp only [t79269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117764_ok,t117765_ok,t117766_ok,t117767_ok]
  decide +kernel
def t43385 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t43385_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,9,8,7,5,6] [] [] t43385 = true := by
  decide +kernel
def t43384 : CertTree := (.dual 3 [(1,p 0x88e730d1c318818c2)] [])
theorem t43384_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,0,8,7,5,6] [] [] t43384 = true := by
  decide +kernel
def t43383 : CertTree := (.branch false t79322 [(2,t79323),(5,t79324),(6,t79325)])
theorem t43383_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,0,8,7,5,6] [] [] t43383 = true := by
  dsimp only [t43383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79322_ok,t79323_ok,t79324_ok,t79325_ok]
  decide +kernel
def t43382 : CertTree := (.conflictDup 1 3 9 11)
theorem t43382_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,0,8,7,5,6] [] [] t43382 = true := by
  decide +kernel
def t43381 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t43381_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,0,8,7,5,6] [9] [] t43381 = true := by
  decide +kernel
def t43380 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t43380_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,9,7,5,6] [] [] t43380 = true := by
  decide +kernel
def t43379 : CertTree := (.branch false t79318 [(2,t79319),(3,t79320),(7,t79321)])
theorem t43379_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,0,7,5,6] [] [] t43379 = true := by
  dsimp only [t43379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79318_ok,t79319_ok,t79320_ok,t79321_ok]
  decide +kernel
def t43378 : CertTree := (.branch false t79314 [(2,t79315),(5,t79316),(7,t79317)])
theorem t43378_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,0,7,5,6] [] [] t43378 = true := by
  dsimp only [t43378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79314_ok,t79315_ok,t79316_ok,t79317_ok]
  decide +kernel
def t43377 : CertTree := (.conflictDup 1 3 9 11)
theorem t43377_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,0,7,5,6] [] [] t43377 = true := by
  decide +kernel
def t43376 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43376_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,0,7,5,6] [9] [] t43376 = true := by
  decide +kernel
def t43375 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t43375_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,9,7,8,5,6] [] [] t43375 = true := by
  decide +kernel
def t43374 : CertTree := (.conflictDup 4 6 8 10)
theorem t43374_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,0,7,8,5,6] [] [] t43374 = true := by
  decide +kernel
def t43373 : CertTree := (.conflictDup 3 5 8 10)
theorem t43373_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,0,7,8,5,6] [] [] t43373 = true := by
  decide +kernel
def t43372 : CertTree := (.conflictDup 1 3 9 11)
theorem t43372_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,0,7,8,5,6] [] [] t43372 = true := by
  decide +kernel
def t43371 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t43371_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,0,7,8,5,6] [9] [] t43371 = true := by
  decide +kernel
def t43370 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t43370_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,7,9,5,6] [] [] t43370 = true := by
  decide +kernel
def t43369 : CertTree := (.branch false t79310 [(2,t79311),(3,t79312),(8,t79313)])
theorem t43369_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,7,0,5,6] [] [] t43369 = true := by
  dsimp only [t43369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79310_ok,t79311_ok,t79312_ok,t79313_ok]
  decide +kernel
def t43368 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43368_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,7,0,5,6] [] [] t43368 = true := by
  decide +kernel
def t43367 : CertTree := (.conflictDup 1 3 9 11)
theorem t43367_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,7,0,5,6] [] [] t43367 = true := by
  decide +kernel
def t43366 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43366_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,7,0,5,6] [9] [] t43366 = true := by
  decide +kernel
def t43365 : CertTree := (.branch false t79306 [(2,t79307),(3,t79308),(6,t79309)])
theorem t43365_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,7,9,5,6] [] [] t43365 = true := by
  dsimp only [t43365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79306_ok,t79307_ok,t79308_ok,t79309_ok]
  decide +kernel
def t43364 : CertTree := (.branch false t79302 [(2,t79303),(3,t79304),(8,t79305)])
theorem t43364_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,9,7,0,5,6] [] [] t43364 = true := by
  dsimp only [t43364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79302_ok,t79303_ok,t79304_ok,t79305_ok]
  decide +kernel
def t43363 : CertTree := (.branch false t79298 [(2,t79299),(6,t79300),(8,t79301)])
theorem t43363_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,0,7,0,5,6] [] [] t43363 = true := by
  dsimp only [t43363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79298_ok,t79299_ok,t79300_ok,t79301_ok]
  decide +kernel
def t43362 : CertTree := (.conflictDup 1 3 9 11)
theorem t43362_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,0,7,0,5,6] [] [] t43362 = true := by
  decide +kernel
def t43361 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43361_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,7,0,5,6] [9] [] t43361 = true := by
  decide +kernel
def t43360 : CertTree := (.branch false t79294 [(2,t79295),(5,t79296),(6,t79297)])
theorem t43360_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,0,7,9,5,6] [] [] t43360 = true := by
  dsimp only [t43360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79294_ok,t79295_ok,t79296_ok,t79297_ok]
  decide +kernel
def t43359 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43359_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,9,7,0,5,6] [] [] t43359 = true := by
  decide +kernel
def t43358 : CertTree := (.branch false t79290 [(2,t79291),(6,t79292),(8,t79293)])
theorem t43358_ok : checkTreeNode 12 85 10 [1,2,0,8,4,9,0,7,0,5,6] [] [] t43358 = true := by
  dsimp only [t43358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79290_ok,t79291_ok,t79292_ok,t79293_ok]
  decide +kernel
def t43357 : CertTree := (.conflictDup 1 3 9 11)
theorem t43357_ok : checkTreeNode 12 85 10 [1,2,9,8,4,0,0,7,0,5,6] [] [] t43357 = true := by
  decide +kernel
def t43356 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t43356_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,0,7,0,5,6] [9] [] t43356 = true := by
  decide +kernel
def t43355 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t43355_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,9,8,5,6] [] [] t43355 = true := by
  decide +kernel
def t43354 : CertTree := (.conflictDup 4 6 8 10)
theorem t43354_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,7,0,8,5,6] [] [] t43354 = true := by
  decide +kernel
def t43353 : CertTree := (.conflictDup 3 5 8 10)
theorem t43353_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,7,0,8,5,6] [] [] t43353 = true := by
  decide +kernel
def t43352 : CertTree := (.conflictDup 1 3 9 11)
theorem t43352_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,7,0,8,5,6] [] [] t43352 = true := by
  decide +kernel
def t43351 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43351_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,0,8,5,6] [9] [] t43351 = true := by
  decide +kernel
def t43350 : CertTree := (.dual 5001 [(104,p 0xa92628f2c518828c2),(417,p 0x990628d2c518828c2),(104,p 0x88e628b1c318818c2)] [])
theorem t43350_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,8,9,5,6] [] [] t43350 = true := by
  decide +kernel
def t43349 : CertTree := (.branch false t79286 [(2,t79287),(3,t79288),(8,t79289)])
theorem t43349_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,7,8,0,5,6] [] [] t43349 = true := by
  dsimp only [t43349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79286_ok,t79287_ok,t79288_ok,t79289_ok]
  decide +kernel
def t43348 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43348_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,7,8,0,5,6] [] [] t43348 = true := by
  decide +kernel
def t43347 : CertTree := (.conflictDup 1 3 9 11)
theorem t43347_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,7,8,0,5,6] [] [] t43347 = true := by
  decide +kernel
def t43346 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43346_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,8,0,5,6] [9] [] t43346 = true := by
  decide +kernel
def t43345 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t43345_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,0,9,5,6] [] [] t43345 = true := by
  decide +kernel
def t43344 : CertTree := (.branch false t79282 [(2,t79283),(3,t79284),(8,t79285)])
theorem t43344_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,9,0,5,6] [] [] t43344 = true := by
  dsimp only [t43344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79282_ok,t79283_ok,t79284_ok,t79285_ok]
  decide +kernel
def t43343 : CertTree := (.branch false t79278 [(2,t79279),(7,t79280),(8,t79281)])
theorem t43343_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,7,0,0,5,6] [] [] t43343 = true := by
  dsimp only [t43343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79278_ok,t79279_ok,t79280_ok,t79281_ok]
  decide +kernel
def t43342 : CertTree := (.conflictDup 1 3 9 11)
theorem t43342_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,7,0,0,5,6] [] [] t43342 = true := by
  decide +kernel
def t43341 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t43341_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,0,0,5,6] [9] [] t43341 = true := by
  decide +kernel
def t43340 : CertTree := (.branch false t79274 [(2,t79275),(5,t79276),(7,t79277)])
theorem t43340_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,0,9,5,6] [] [] t43340 = true := by
  dsimp only [t43340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79274_ok,t79275_ok,t79276_ok,t79277_ok]
  decide +kernel
def t43339 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43339_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,9,0,5,6] [] [] t43339 = true := by
  decide +kernel
def t43338 : CertTree := (.branch false t79270 [(2,t79271),(7,t79272),(8,t79273)])
theorem t43338_ok : checkTreeNode 12 85 10 [1,2,0,8,4,9,7,0,0,5,6] [] [] t43338 = true := by
  dsimp only [t43338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79270_ok,t79271_ok,t79272_ok,t79273_ok]
  decide +kernel
def t43337 : CertTree := (.conflictDup 1 3 9 11)
theorem t43337_ok : checkTreeNode 12 85 10 [1,2,9,8,4,0,7,0,0,5,6] [] [] t43337 = true := by
  decide +kernel
def t43336 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t43336_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,0,0,5,6] [9] [] t43336 = true := by
  decide +kernel
def t43335 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43335_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,9,6,5,7] [] [] t43335 = true := by
  decide +kernel
def t43334 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t43334_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,0,6,5,7] [] [] t43334 = true := by
  decide +kernel
def t43333 : CertTree := (.dual 9 [(1,p 0x2e520e44831439882c518828c2)] [])
theorem t43333_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,0,6,5,7] [] [] t43333 = true := by
  decide +kernel
def t43332 : CertTree := (.conflictDup 0 3 9 11)
theorem t43332_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,0,6,5,7] [] [] t43332 = true := by
  decide +kernel
def t43331 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43331_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,0,6,5,7] [9] [] t43331 = true := by
  decide +kernel
def t43330 : CertTree := (.advance 4 6 t79269)
theorem t43330_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,8,9,5,7] [] [] t43330 = true := by
  dsimp only [t43330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79269_ok]
  decide +kernel
def t43329 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43329_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,9,8,0,5,7] [] [] t43329 = true := by
  decide +kernel
def t43328 : CertTree := (.dual 10000 [(521,p 0x5cb4a0b96730939441c834618830c2),(312,p 0x5cb4a0890730839439c834618830c2),(1355,p 0x4a52)] [])
theorem t43328_ok : checkTreeNode 12 85 10 [1,2,0,9,4,6,0,8,0,5,7] [] [] t43328 = true := by
  decide +kernel
def t43327 : CertTree := (.conflictDup 0 3 9 11)
theorem t43327_ok : checkTreeNode 12 85 10 [1,2,9,0,4,6,0,8,0,5,7] [] [] t43327 = true := by
  decide +kernel
def t43326 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43326_ok : checkTreeNode 12 85 10 [1,2,0,0,4,6,0,8,0,5,7] [9] [] t43326 = true := by
  decide +kernel
def t21842 : CertTree := (.branch false t43381 [(2,t43382),(3,t43383),(5,t43384),(6,t43385)])
theorem t21842_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,8,7,5,6] [] [] t21842 = true := by
  dsimp only [t21842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43381_ok,t43382_ok,t43383_ok,t43384_ok,t43385_ok]
  decide +kernel
def t21841 : CertTree := (.branch false t43376 [(2,t43377),(3,t43378),(5,t43379),(7,t43380)])
theorem t21841_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,0,7,5,6] [] [] t21841 = true := by
  dsimp only [t21841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43376_ok,t43377_ok,t43378_ok,t43379_ok,t43380_ok]
  decide +kernel
def t21840 : CertTree := (.conflictDup 4 6 8 10)
theorem t21840_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,0,7,5,6] [] [] t21840 = true := by
  decide +kernel
def t21839 : CertTree := (.conflictDup 3 5 8 10)
theorem t21839_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,0,7,5,6] [] [] t21839 = true := by
  decide +kernel
def t21838 : CertTree := (.conflictDup 0 3 9 11)
theorem t21838_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,0,7,5,6] [] [] t21838 = true := by
  decide +kernel
def t21837 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21837_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,0,7,5,6] [8] [] t21837 = true := by
  decide +kernel
def t21836 : CertTree := (.branch false t43371 [(2,t43372),(3,t43373),(5,t43374),(6,t43375)])
theorem t21836_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,7,8,5,6] [] [] t21836 = true := by
  dsimp only [t21836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43371_ok,t43372_ok,t43373_ok,t43374_ok,t43375_ok]
  decide +kernel
def t21835 : CertTree := (.branch false t43366 [(2,t43367),(3,t43368),(5,t43369),(8,t43370)])
theorem t21835_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,7,0,5,6] [] [] t21835 = true := by
  dsimp only [t21835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43366_ok,t43367_ok,t43368_ok,t43369_ok,t43370_ok]
  decide +kernel
def t21834 : CertTree := (.branch false t43361 [(2,t43362),(3,t43363),(6,t43364),(8,t43365)])
theorem t21834_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,7,0,5,6] [] [] t21834 = true := by
  dsimp only [t21834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43361_ok,t43362_ok,t43363_ok,t43364_ok,t43365_ok]
  decide +kernel
def t21833 : CertTree := (.branch false t43356 [(2,t43357),(5,t43358),(6,t43359),(8,t43360)])
theorem t21833_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,7,0,5,6] [] [] t21833 = true := by
  dsimp only [t21833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43356_ok,t43357_ok,t43358_ok,t43359_ok,t43360_ok]
  decide +kernel
def t21832 : CertTree := (.conflictDup 0 3 9 11)
theorem t21832_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,7,0,5,6] [] [] t21832 = true := by
  decide +kernel
def t21831 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t21831_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,7,0,5,6] [8] [] t21831 = true := by
  decide +kernel
def t21830 : CertTree := (.branch false t43351 [(2,t43352),(3,t43353),(5,t43354),(7,t43355)])
theorem t21830_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,8,5,6] [] [] t21830 = true := by
  dsimp only [t21830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43351_ok,t43352_ok,t43353_ok,t43354_ok,t43355_ok]
  decide +kernel
def t21829 : CertTree := (.branch false t43346 [(2,t43347),(3,t43348),(5,t43349),(8,t43350)])
theorem t21829_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,8,0,5,6] [] [] t21829 = true := by
  dsimp only [t21829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43346_ok,t43347_ok,t43348_ok,t43349_ok,t43350_ok]
  decide +kernel
def t21828 : CertTree := (.branch false t43341 [(2,t43342),(3,t43343),(7,t43344),(8,t43345)])
theorem t21828_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,7,0,0,5,6] [] [] t21828 = true := by
  dsimp only [t21828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43341_ok,t43342_ok,t43343_ok,t43344_ok,t43345_ok]
  decide +kernel
def t21827 : CertTree := (.branch false t43336 [(2,t43337),(5,t43338),(7,t43339),(8,t43340)])
theorem t21827_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,7,0,0,5,6] [] [] t21827 = true := by
  dsimp only [t21827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43336_ok,t43337_ok,t43338_ok,t43339_ok,t43340_ok]
  decide +kernel
def t21826 : CertTree := (.conflictDup 0 3 9 11)
theorem t21826_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,7,0,0,5,6] [] [] t21826 = true := by
  decide +kernel
def t21825 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t21825_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,0,5,6] [8] [] t21825 = true := by
  decide +kernel
def t21824 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t21824_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,8,6,5,7] [] [] t21824 = true := by
  decide +kernel
def t21823 : CertTree := (.branch false t43331 [(2,t43332),(3,t43333),(5,t43334),(7,t43335)])
theorem t21823_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,0,6,5,7] [] [] t21823 = true := by
  dsimp only [t21823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43331_ok,t43332_ok,t43333_ok,t43334_ok,t43335_ok]
  decide +kernel
def t21822 : CertTree := (.conflictDup 4 6 9 11)
theorem t21822_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,0,6,5,7] [] [] t21822 = true := by
  decide +kernel
def t21821 : CertTree := (.conflictDup 3 5 9 11)
theorem t21821_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,0,6,5,7] [] [] t21821 = true := by
  decide +kernel
def t21820 : CertTree := (.conflictDup 0 3 8 10)
theorem t21820_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,0,6,5,7] [] [] t21820 = true := by
  decide +kernel
def t21819 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21819_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,0,6,5,7] [8] [] t21819 = true := by
  decide +kernel
def t21818 : CertTree := (.dual 10001 [(159,p 0x2ea94629134618830c2),(793,p 0x2a890628d2c518828c2),(318,p 0x2278e628b1c318818c2)] [])
theorem t21818_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,6,8,5,7] [] [] t21818 = true := by
  decide +kernel
def t21817 : CertTree := (.dual 10001 [(159,p 0xb96940b49ca94629134618830c2),(793,p 0xb96940a49c890628d2c518828c2),(318,p 0x5ca4a078e628b1c318818c2)] [])
theorem t21817_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,6,0,5,7] [] [] t21817 = true := by
  decide +kernel
def t21816 : CertTree := (.conflictDup 4 6 9 11)
theorem t21816_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,6,0,5,7] [] [] t21816 = true := by
  decide +kernel
def t21815 : CertTree := (.conflictDup 3 5 9 11)
theorem t21815_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,6,0,5,7] [] [] t21815 = true := by
  decide +kernel
def t21814 : CertTree := (.dual 10000 [(1111,p 0xb96941344831468a41852082902),(222,p 0x5494a089e398a),(445,p 0x5494a079a318a),(222,p 0x94a479a318a)] [])
theorem t21814_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,6,0,5,7] [] [] t21814 = true := by
  decide +kernel
def t21813 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t21813_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,6,0,5,7] [8] [] t21813 = true := by
  decide +kernel
def t21812 : CertTree := (.dual 10003 [(417,p 0x5d524e610728f34618830c2),(1250,p 0x5511ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] [])
theorem t21812_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,0,8,5,7] [] [] t21812 = true := by
  decide +kernel
def t21811 : CertTree := (.branch false t43326 [(2,t43327),(3,t43328),(6,t43329),(8,t43330)])
theorem t21811_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,8,0,5,7] [] [] t21811 = true := by
  dsimp only [t21811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43326_ok,t43327_ok,t43328_ok,t43329_ok,t43330_ok]
  decide +kernel
def t21810 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d061482933c718838c2),(1250,p 0x2e890838b1c318818c2)] [])
theorem t21810_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,8,0,0,5,7] [] [] t21810 = true := by
  decide +kernel
def t21809 : CertTree := (.conflictDup 3 5 9 11)
theorem t21809_ok : checkTreeNode 12 85 9 [1,2,0,8,4,6,0,0,0,5,7] [] [] t21809 = true := by
  decide +kernel
def t21808 : CertTree := (.conflictDup 1 3 4 6)
theorem t21808_ok : checkTreeNode 12 85 9 [1,2,8,0,4,6,0,0,0,5,7] [] [] t21808 = true := by
  decide +kernel
def t21807 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t21807_ok : checkTreeNode 12 85 9 [1,2,0,0,4,6,0,0,0,5,7] [8] [] t21807 = true := by
  decide +kernel
def t10566 : CertTree := (.branch false t21837 [(2,t21838),(3,t21839),(5,t21840),(6,t21841),(7,t21842)])
theorem t10566_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,7,5,6] [] [] t10566 = true := by
  dsimp only [t10566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21837_ok,t21838_ok,t21839_ok,t21840_ok,t21841_ok,t21842_ok]
  decide +kernel
def t10565 : CertTree := (.branch false t21831 [(2,t21832),(3,t21833),(5,t21834),(6,t21835),(8,t21836)])
theorem t10565_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,7,0,5,6] [] [] t10565 = true := by
  dsimp only [t10565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21831_ok,t21832_ok,t21833_ok,t21834_ok,t21835_ok,t21836_ok]
  decide +kernel
def t10564 : CertTree := (.branch false t21825 [(2,t21826),(3,t21827),(5,t21828),(7,t21829),(8,t21830)])
theorem t10564_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,0,0,5,6] [] [] t10564 = true := by
  dsimp only [t10564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21825_ok,t21826_ok,t21827_ok,t21828_ok,t21829_ok,t21830_ok]
  decide +kernel
def t10563 : CertTree := (.conflictDup 4 6 9 11)
theorem t10563_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,0,0,5,6] [] [] t10563 = true := by
  decide +kernel
def t10562 : CertTree := (.conflictDup 3 5 9 11)
theorem t10562_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,0,0,5,6] [] [] t10562 = true := by
  decide +kernel
def t10561 : CertTree := (.dual 10002 [(556,p 0x175d544831468a41852082902),(555,p 0x174d13c731468a41852082902),(3333,p 0x2689e318c)] [])
theorem t10561_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,0,0,5,6] [] [] t10561 = true := by
  decide +kernel
def t10560 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t10560_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,0,5,6] [7] [] t10560 = true := by
  decide +kernel
def t10559 : CertTree := (.branch false t21819 [(2,t21820),(3,t21821),(5,t21822),(6,t21823),(7,t21824)])
theorem t10559_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,6,5,7] [] [] t10559 = true := by
  dsimp only [t10559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21819_ok,t21820_ok,t21821_ok,t21822_ok,t21823_ok,t21824_ok]
  decide +kernel
def t10558 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t10558_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,7,6,5,0] [] [] t10558 = true := by
  decide +kernel
def t10557 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c990628f2c518828c2),(834,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t10557_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,0,6,5,0] [] [] t10557 = true := by
  decide +kernel
def t10556 : CertTree := (.conflictDup 4 6 8 10)
theorem t10556_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,0,6,5,0] [] [] t10556 = true := by
  decide +kernel
def t10555 : CertTree := (.conflictDup 3 5 8 10)
theorem t10555_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,0,6,5,0] [] [] t10555 = true := by
  decide +kernel
def t10554 : CertTree := (.dual 10000 [(64,p 0x5cb5a85ad25d344731468c41852082902),(1019,p 0x5cb5a85ad25d344731468a41842082102),(63,p 0x5cb5a85ad24d344731468a41842082102),(128,p 0x5cb5a85ad24d144731458841842082102),(382,p 0x5cb5a85ad24513c63142908),(382,p 0x2e5ad444f3463142108),(64,p 0x2d6b2279a318a),(382,p 0xb5ac89e318c),(2739,p 0x5ad6)] [])
theorem t10554_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,0,6,5,0] [] [] t10554 = true := by
  decide +kernel
def t10553 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a4ba688e628d2c418820c2),(2,p 0xb96b50b5a4ba288e628d24418820c2),(3,p 0xb96b50b5a48a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t10553_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,6,5,0] [7] [] t10553 = true := by
  decide +kernel
def t10552 : CertTree := (.branch false t21813 [(2,t21814),(3,t21815),(5,t21816),(6,t21817),(8,t21818)])
theorem t10552_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,6,0,5,7] [] [] t10552 = true := by
  dsimp only [t10552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21813_ok,t21814_ok,t21815_ok,t21816_ok,t21817_ok,t21818_ok]
  decide +kernel
def t10551 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t10551_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,6,7,5,0] [] [] t10551 = true := by
  decide +kernel
def t10550 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96940a49c890628d2c518820c2),(454,p 0x5cb5a8b96940949c890628d2c518820c2),(455,p 0x5cb5a8b96940949c890628d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t10550_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,6,0,5,0] [] [] t10550 = true := by
  decide +kernel
def t10549 : CertTree := (.dual 9998 [(649,p 0x5cb5a8b96941728e614728f34618830c2),(130,p 0x5cb5a8b96941320e610728d34618830c2),(650,p 0x16b5894a418c6)] [])
theorem t10549_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,6,0,5,0] [] [] t10549 = true := by
  decide +kernel
def t10548 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831431882c518820c2),(454,p 0x5cb5a8b96941344831431882c518820c2),(455,p 0x5cb5a8b969413448314318824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t10548_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,6,0,5,0] [] [] t10548 = true := by
  decide +kernel
def t10547 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831468a41852082102),(454,p 0x5cb5a8b96941344831468a41852082102),(455,p 0x5cb5a8b96941344831468841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t10547_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,6,0,5,0] [] [] t10547 = true := by
  decide +kernel
def t10546 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e990628f34518828c2),(1,p 0xb96b5172d282688e628d2c418820c2),(2,p 0xb96b5172d282288e628d24418820c2),(3,p 0x2e5ad42d292278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t10546_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,6,0,5,0] [7] [] t10546 = true := by
  decide +kernel
def t10545 : CertTree := (.branch false t21807 [(2,t21808),(3,t21809),(6,t21810),(7,t21811),(8,t21812)])
theorem t10545_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,0,0,5,7] [] [] t10545 = true := by
  dsimp only [t10545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21807_ok,t21808_ok,t21809_ok,t21810_ok,t21811_ok,t21812_ok]
  decide +kernel
def t10544 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t10544_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,0,7,5,0] [] [] t10544 = true := by
  decide +kernel
def t10543 : CertTree := (.dual 9998 [(649,p 0x5cb5a8b96941728e614728f34618830c2),(130,p 0x5cb5a8b96941320e610728d34618830c2),(650,p 0x16b5894a418c6)] [])
theorem t10543_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,7,0,5,0] [] [] t10543 = true := by
  decide +kernel
def t10542 : CertTree := (.dual 9997 [(294,p 0x5cb5a8bae5a0e29061482913c618830c2),(294,p 0x5cb5a8bae520e250612828f34618830c2),(294,p 0x172d6a2e990838d1c318818c2),(294,p 0x5cb5a8b92840d1c318818c2),(883,p 0x2e5ad44c842018c6),(882,p 0x5ad6)] [])
theorem t10542_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,7,0,0,5,0] [] [] t10542 = true := by
  decide +kernel
def t10541 : CertTree := (.dual 9997 [(294,p 0x5cb5a8baeb94730a39441c83c618830c2),(294,p 0x5cb5a8baea92730939439c834618830c2),(294,p 0x2e5ad45d344739839ca1c318818c2),(294,p 0x2e5ad45d33c739839ca1c318818c2),(883,p 0x2e5ad44c842018c6),(882,p 0x5ad6)] [])
theorem t10541_ok : checkTreeNode 12 85 8 [1,2,0,7,4,6,0,0,0,5,0] [] [] t10541 = true := by
  decide +kernel
def t10540 : CertTree := (.conflictDup 0 3 4 6)
theorem t10540_ok : checkTreeNode 12 85 8 [1,2,7,0,4,6,0,0,0,5,0] [] [] t10540 = true := by
  decide +kernel
def t10539 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t10539_ok : checkTreeNode 12 85 8 [1,2,0,0,4,6,0,0,0,5,0] [7] [] t10539 = true := by
  decide +kernel
def t4315 : CertTree := (.branch false t10560 [(2,t10561),(3,t10562),(5,t10563),(6,t10564),(7,t10565),(8,t10566)])
theorem t4315_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,0,5,6] [] [] t4315 = true := by
  dsimp only [t4315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10560_ok,t10561_ok,t10562_ok,t10563_ok,t10564_ok,t10565_ok,t10566_ok]
  decide +kernel
def t4314 : CertTree := (.branch false t10553 [(2,t10554),(3,t10555),(5,t10556),(6,t10557),(7,t10558),(10,t10559)])
theorem t4314_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,6,5,0] [] [] t4314 = true := by
  dsimp only [t4314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10553_ok,t10554_ok,t10555_ok,t10556_ok,t10557_ok,t10558_ok,t10559_ok]
  decide +kernel
def t4313 : CertTree := (.branch false t10546 [(2,t10547),(3,t10548),(5,t10549),(6,t10550),(8,t10551),(10,t10552)])
theorem t4313_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,6,0,5,0] [] [] t4313 = true := by
  dsimp only [t4313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10546_ok,t10547_ok,t10548_ok,t10549_ok,t10550_ok,t10551_ok,t10552_ok]
  decide +kernel
def t4312 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2)] [])
theorem t4312_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,6,0,0,5,0] [] [] t4312 = true := by
  decide +kernel
def t4311 : CertTree := (.branch false t10539 [(2,t10540),(3,t10541),(6,t10542),(7,t10543),(8,t10544),(10,t10545)])
theorem t4311_ok : checkTreeNode 12 85 7 [1,2,0,0,4,6,0,0,0,5,0] [] [] t4311 = true := by
  dsimp only [t4311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10539_ok,t10540_ok,t10541_ok,t10542_ok,t10543_ok,t10544_ok,t10545_ok]
  decide +kernel
def t4310 : CertTree := (.dual 10001 [(72,p 0xb96b5175d74c8314398834618830c2),(653,p 0xb96b5175d74c8314398834518828c2),(72,p 0xb96b5175d5447314398834518828c2),(145,p 0xb96b5175d33c731439882c518828c2),(580,p 0xb96b51544f34631418c6)] [])
theorem t4310_ok : checkTreeNode 12 85 7 [1,2,0,6,4,0,0,0,0,5,0] [] [] t4310 = true := by
  decide +kernel
def t4309 : CertTree := (.dual 10000 [(468,p 0xb96b5175d74c831478c41852082902),(292,p 0xb96b51755144731468a41852082902),(1345,p 0xb96b51544f3463142108),(877,p 0x2e5ad44d13c63182108),(293,p 0x5cb5a89a239ce),(877,p 0x172d6a2239ce)] [])
theorem t4309_ok : checkTreeNode 12 85 7 [1,2,6,0,4,0,0,0,0,5,0] [] [] t4309 = true := by
  decide +kernel
def t4308 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t4308_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,0,5,0] [6] [] t4308 = true := by
  decide +kernel
def t1521 : CertTree := (.dual 40 [(2,p 0x175d75d320e61e68a41852082902),(1,p 0x175d75d320e61e68a41842082102),(3,p 0x175d74d120e61e58841842082102),(1,p 0x5d74d3447398314a),(4,p 0x175d344739c294a)] [])
theorem t1521_ok : checkTreeNode 12 85 6 [1,2,5,0,0,4,0,0,0,0,0] [] [] t1521 = true := by
  decide +kernel
def t1520 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f34518828c2),(1,p 0x2ebaeba641cc3cd2c418820c2),(2,p 0x2ebaeba241cc3cd24418820c2),(3,p 0x2ebae8a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t1520_ok : checkTreeNode 12 85 6 [1,2,0,0,0,4,0,0,0,0,0] [5] [] t1520 = true := by
  decide +kernel
def t1518 : CertTree := (.branch false t4308 [(2,t4309),(3,t4310),(5,t4311),(6,t4312),(7,t4313),(8,t4314),(10,t4315)])
theorem t1518_ok : checkTreeNode 12 85 6 [1,2,0,0,4,0,0,0,0,5,0] [] [] t1518 = true := by
  dsimp only [t1518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4308_ok,t4309_ok,t4310_ok,t4311_ok,t4312_ok,t4313_ok,t4314_ok,t4315_ok]
  decide +kernel
end Pure12L85
