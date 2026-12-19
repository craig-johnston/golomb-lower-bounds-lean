import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210269 : CertTree := (.conflictDup 1 5 7 11)
theorem t210269_ok : checkTreeNode 12 85 17 [1,5,9,16,2,8,11,12,13,4,3] [] [] t210269 = true := by
  decide +kernel
def t210268 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210268_ok : checkTreeNode 12 85 17 [1,5,9,0,2,8,11,12,13,4,3] [16] [] t210268 = true := by
  decide +kernel
def t210267 : CertTree := (.conflictDup 1 5 7 11)
theorem t210267_ok : checkTreeNode 12 85 17 [1,5,8,16,2,10,11,9,15,4,3] [] [] t210267 = true := by
  decide +kernel
def t210266 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210266_ok : checkTreeNode 12 85 17 [1,5,8,0,2,10,11,9,15,4,3] [16] [] t210266 = true := by
  decide +kernel
def t208444 : CertTree := (.branch false t210268 [(3,t210269)])
theorem t208444_ok : checkTreeNode 12 85 16 [1,5,9,0,2,8,11,12,13,4,3] [] [] t208444 = true := by
  dsimp only [t208444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210268_ok,t210269_ok]
  decide +kernel
def t208443 : CertTree := (.branch false t210266 [(3,t210267)])
theorem t208443_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,11,9,15,4,3] [] [] t208443 = true := by
  dsimp only [t208443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210266_ok,t210267_ok]
  decide +kernel
def t208442 : CertTree := (.conflictDup 1 5 5 8)
theorem t208442_ok : checkTreeNode 12 85 16 [1,5,8,15,2,10,11,9,0,4,3] [] [] t208442 = true := by
  decide +kernel
def t208441 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208441_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,11,9,0,4,3] [15] [] t208441 = true := by
  decide +kernel
def t208440 : CertTree := (.conflictDup 5 7 8 10)
theorem t208440_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,9,11,15,4,3] [] [] t208440 = true := by
  decide +kernel
def t208439 : CertTree := (.conflictDup 1 5 5 8)
theorem t208439_ok : checkTreeNode 12 85 16 [1,5,8,15,2,10,9,11,0,4,3] [] [] t208439 = true := by
  decide +kernel
def t208438 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208438_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,9,11,0,4,3] [15] [] t208438 = true := by
  decide +kernel
def t202277 : CertTree := (.conflictDup 3 6 8 11)
theorem t202277_ok : checkTreeNode 12 85 15 [1,5,12,11,2,8,0,9,14,4,3] [] [] t202277 = true := by
  decide +kernel
def t202276 : CertTree := (.conflictDup 2 4 6 8)
theorem t202276_ok : checkTreeNode 12 85 15 [1,5,12,11,2,8,14,9,0,4,3] [] [] t202276 = true := by
  decide +kernel
def t202275 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202275_ok : checkTreeNode 12 85 15 [1,5,12,11,2,8,0,9,0,4,3] [14] [] t202275 = true := by
  decide +kernel
def t202274 : CertTree := (.advance 0 3 t208444)
theorem t202274_ok : checkTreeNode 12 85 15 [1,5,9,0,2,8,11,12,13,4,3] [] [] t202274 = true := by
  dsimp only [t202274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208444_ok]
  decide +kernel
def t202273 : CertTree := (.conflictDup 1 3 8 11)
theorem t202273_ok : checkTreeNode 12 85 15 [1,5,14,8,2,13,11,9,12,4,3] [] [] t202273 = true := by
  decide +kernel
def t202272 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t202272_ok : checkTreeNode 12 85 15 [1,5,0,8,2,13,11,9,12,4,3] [14] [] t202272 = true := by
  decide +kernel
def t202271 : CertTree := (.conflictDup 3 7 7 10)
theorem t202271_ok : checkTreeNode 12 85 15 [1,5,0,8,2,11,9,14,12,4,3] [] [] t202271 = true := by
  decide +kernel
def t202270 : CertTree := (.conflictDup 1 3 8 11)
theorem t202270_ok : checkTreeNode 12 85 15 [1,5,14,8,2,11,9,0,12,4,3] [] [] t202270 = true := by
  decide +kernel
def t202269 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202269_ok : checkTreeNode 12 85 15 [1,5,0,8,2,11,9,0,12,4,3] [14] [] t202269 = true := by
  decide +kernel
def t202268 : CertTree := (.branch false t208441 [(3,t208442),(8,t208443)])
theorem t202268_ok : checkTreeNode 12 85 15 [1,5,8,0,2,10,11,9,0,4,3] [] [] t202268 = true := by
  dsimp only [t202268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208441_ok,t208442_ok,t208443_ok]
  decide +kernel
def t202267 : CertTree := (.branch false t208438 [(3,t208439),(8,t208440)])
theorem t202267_ok : checkTreeNode 12 85 15 [1,5,8,0,2,10,9,11,0,4,3] [] [] t202267 = true := by
  dsimp only [t202267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208438_ok,t208439_ok,t208440_ok]
  decide +kernel
def t188311 : CertTree := (.conflictDup 3 6 6 8)
theorem t188311_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,13,9,11,4,3] [] [] t188311 = true := by
  decide +kernel
def t188310 : CertTree := (.conflictDup 1 3 8 11)
theorem t188310_ok : checkTreeNode 12 85 14 [1,5,13,12,2,8,0,9,11,4,3] [] [] t188310 = true := by
  decide +kernel
def t188309 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188309_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,0,9,11,4,3] [13] [] t188309 = true := by
  decide +kernel
def t188308 : CertTree := (.conflictDup 6 8 8 11)
theorem t188308_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,11,9,13,4,3] [] [] t188308 = true := by
  decide +kernel
def t188307 : CertTree := (.conflictDup 0 3 5 7)
theorem t188307_ok : checkTreeNode 12 85 14 [1,5,13,12,2,8,11,9,0,4,3] [] [] t188307 = true := by
  decide +kernel
def t188306 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188306_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,11,9,0,4,3] [13] [] t188306 = true := by
  decide +kernel
def t188305 : CertTree := (.conflictDup 6 8 8 11)
theorem t188305_ok : checkTreeNode 12 85 14 [1,5,12,0,2,8,11,9,13,4,3] [] [] t188305 = true := by
  decide +kernel
def t188304 : CertTree := (.conflictDup 1 4 4 8)
theorem t188304_ok : checkTreeNode 12 85 14 [1,5,12,13,2,8,11,9,0,4,3] [] [] t188304 = true := by
  decide +kernel
def t188303 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188303_ok : checkTreeNode 12 85 14 [1,5,12,0,2,8,11,9,0,4,3] [13] [] t188303 = true := by
  decide +kernel
def t188302 : CertTree := (.branch false t202275 [(6,t202276),(8,t202277)])
theorem t188302_ok : checkTreeNode 12 85 14 [1,5,12,11,2,8,0,9,0,4,3] [] [] t188302 = true := by
  dsimp only [t188302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202275_ok,t202276_ok,t202277_ok]
  decide +kernel
def t188301 : CertTree := (.conflictDup 5 7 8 11)
theorem t188301_ok : checkTreeNode 12 85 14 [1,5,11,0,2,8,12,9,13,4,3] [] [] t188301 = true := by
  decide +kernel
def t188300 : CertTree := (.conflictDup 1 4 5 8)
theorem t188300_ok : checkTreeNode 12 85 14 [1,5,11,13,2,8,12,9,0,4,3] [] [] t188300 = true := by
  decide +kernel
def t188299 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188299_ok : checkTreeNode 12 85 14 [1,5,11,0,2,8,12,9,0,4,3] [13] [] t188299 = true := by
  decide +kernel
def t188298 : CertTree := (.conflictDup 0 3 8 10)
theorem t188298_ok : checkTreeNode 12 85 14 [1,5,11,12,2,8,0,9,13,4,3] [] [] t188298 = true := by
  decide +kernel
def t188297 : CertTree := (.conflictDup 3 6 6 8)
theorem t188297_ok : checkTreeNode 12 85 14 [1,5,11,12,2,8,13,9,0,4,3] [] [] t188297 = true := by
  decide +kernel
def t188296 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188296_ok : checkTreeNode 12 85 14 [1,5,11,12,2,8,0,9,0,4,3] [13] [] t188296 = true := by
  decide +kernel
def t188295 : CertTree := (.conflictDup 3 5 8 10)
theorem t188295_ok : checkTreeNode 12 85 14 [1,5,0,13,2,8,9,12,11,4,3] [] [] t188295 = true := by
  decide +kernel
def t188294 : CertTree := (.conflictDup 1 3 8 11)
theorem t188294_ok : checkTreeNode 12 85 14 [1,5,13,0,2,8,9,12,11,4,3] [] [] t188294 = true := by
  decide +kernel
def t188293 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t188293_ok : checkTreeNode 12 85 14 [1,5,0,0,2,8,9,12,11,4,3] [13] [] t188293 = true := by
  decide +kernel
def t188292 : CertTree := (.conflictDup 3 7 7 11)
theorem t188292_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,9,13,11,4,3] [] [] t188292 = true := by
  decide +kernel
def t188291 : CertTree := (.conflictDup 1 3 8 11)
theorem t188291_ok : checkTreeNode 12 85 14 [1,5,13,12,2,8,9,0,11,4,3] [] [] t188291 = true := by
  decide +kernel
def t188290 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188290_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,9,0,11,4,3] [13] [] t188290 = true := by
  decide +kernel
def t188289 : CertTree := (.conflictDup 6 8 8 11)
theorem t188289_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,9,11,13,4,3] [] [] t188289 = true := by
  decide +kernel
def t188288 : CertTree := (.conflictDup 1 4 4 8)
theorem t188288_ok : checkTreeNode 12 85 14 [1,5,13,12,2,8,9,11,0,4,3] [] [] t188288 = true := by
  decide +kernel
def t188287 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188287_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,9,11,0,4,3] [13] [] t188287 = true := by
  decide +kernel
def t188286 : CertTree := (.conflictDup 5 7 8 11)
theorem t188286_ok : checkTreeNode 12 85 14 [1,5,9,0,2,8,12,11,13,4,3] [] [] t188286 = true := by
  decide +kernel
def t188285 : CertTree := (.conflictDup 3 6 6 8)
theorem t188285_ok : checkTreeNode 12 85 14 [1,5,9,13,2,8,12,11,0,4,3] [] [] t188285 = true := by
  decide +kernel
def t188284 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188284_ok : checkTreeNode 12 85 14 [1,5,9,0,2,8,12,11,0,4,3] [13] [] t188284 = true := by
  decide +kernel
def t188283 : CertTree := (.advance 1 3 t202274)
theorem t188283_ok : checkTreeNode 12 85 14 [1,5,9,0,2,8,11,12,13,4,3] [] [] t188283 = true := by
  dsimp only [t188283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202274_ok]
  decide +kernel
def t188282 : CertTree := (.conflictDup 3 6 6 8)
theorem t188282_ok : checkTreeNode 12 85 14 [1,5,9,13,2,8,11,12,0,4,3] [] [] t188282 = true := by
  decide +kernel
def t188281 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188281_ok : checkTreeNode 12 85 14 [1,5,9,0,2,8,11,12,0,4,3] [13] [] t188281 = true := by
  decide +kernel
def t188280 : CertTree := (.conflictDup 4 6 8 10)
theorem t188280_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,12,9,11,4,3] [] [] t188280 = true := by
  decide +kernel
def t188279 : CertTree := (.conflictDup 1 3 8 11)
theorem t188279_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,12,9,11,4,3] [] [] t188279 = true := by
  decide +kernel
def t188278 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188278_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,12,9,11,4,3] [13] [] t188278 = true := by
  decide +kernel
def t188277 : CertTree := (.conflictDup 4 7 7 11)
theorem t188277_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,13,9,11,4,3] [] [] t188277 = true := by
  decide +kernel
def t188276 : CertTree := (.conflictDup 1 3 8 11)
theorem t188276_ok : checkTreeNode 12 85 14 [1,5,13,8,2,12,0,9,11,4,3] [] [] t188276 = true := by
  decide +kernel
def t188275 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188275_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,0,9,11,4,3] [13] [] t188275 = true := by
  decide +kernel
def t188274 : CertTree := (.branch false t202272 [(2,t202273)])
theorem t188274_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,11,9,12,4,3] [] [] t188274 = true := by
  dsimp only [t188274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202272_ok,t202273_ok]
  decide +kernel
def t188273 : CertTree := (.conflictDup 0 3 8 11)
theorem t188273_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,11,9,12,4,3] [] [] t188273 = true := by
  decide +kernel
def t188272 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188272_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,11,9,12,4,3] [13] [] t188272 = true := by
  decide +kernel
def t188271 : CertTree := (.conflictDup 6 8 8 11)
theorem t188271_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,11,9,13,4,3] [] [] t188271 = true := by
  decide +kernel
def t188270 : CertTree := (.conflictDup 2 5 5 7)
theorem t188270_ok : checkTreeNode 12 85 14 [1,5,13,8,2,12,11,9,0,4,3] [] [] t188270 = true := by
  decide +kernel
def t188269 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188269_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,11,9,0,4,3] [13] [] t188269 = true := by
  decide +kernel
def t188268 : CertTree := (.conflictDup 4 6 8 10)
theorem t188268_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,9,12,11,4,3] [] [] t188268 = true := by
  decide +kernel
def t188267 : CertTree := (.conflictDup 1 3 8 11)
theorem t188267_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,9,12,11,4,3] [] [] t188267 = true := by
  decide +kernel
def t188266 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188266_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,9,12,11,4,3] [13] [] t188266 = true := by
  decide +kernel
def t188265 : CertTree := (.conflictDup 3 7 7 11)
theorem t188265_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,9,13,11,4,3] [] [] t188265 = true := by
  decide +kernel
def t188264 : CertTree := (.conflictDup 1 3 8 11)
theorem t188264_ok : checkTreeNode 12 85 14 [1,5,13,8,2,12,9,0,11,4,3] [] [] t188264 = true := by
  decide +kernel
def t188263 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188263_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,9,0,11,4,3] [13] [] t188263 = true := by
  decide +kernel
def t188262 : CertTree := (.conflictDup 3 6 7 9)
theorem t188262_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,9,11,12,4,3] [] [] t188262 = true := by
  decide +kernel
def t188261 : CertTree := (.conflictDup 0 3 8 11)
theorem t188261_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,9,11,12,4,3] [] [] t188261 = true := by
  decide +kernel
def t188260 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188260_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,9,11,12,4,3] [13] [] t188260 = true := by
  decide +kernel
def t188259 : CertTree := (.conflictDup 6 8 8 11)
theorem t188259_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,9,11,13,4,3] [] [] t188259 = true := by
  decide +kernel
def t188258 : CertTree := (.conflictDup 2 4 5 7)
theorem t188258_ok : checkTreeNode 12 85 14 [1,5,13,8,2,12,9,11,0,4,3] [] [] t188258 = true := by
  decide +kernel
def t188257 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188257_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,9,11,0,4,3] [13] [] t188257 = true := by
  decide +kernel
def t188256 : CertTree := (.branch false t202269 [(2,t202270),(7,t202271)])
theorem t188256_ok : checkTreeNode 12 85 14 [1,5,0,8,2,11,9,0,12,4,3] [] [] t188256 = true := by
  dsimp only [t188256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202269_ok,t202270_ok,t202271_ok]
  decide +kernel
def t188255 : CertTree := (.advance 0 3 t202268)
theorem t188255_ok : checkTreeNode 12 85 14 [1,5,8,0,2,10,11,9,0,4,3] [] [] t188255 = true := by
  dsimp only [t188255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202268_ok]
  decide +kernel
def t188254 : CertTree := (.advance 0 3 t202267)
theorem t188254_ok : checkTreeNode 12 85 14 [1,5,8,0,2,10,9,11,0,4,3] [] [] t188254 = true := by
  dsimp only [t188254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202267_ok]
  decide +kernel
def t161207 : CertTree := (.conflictDup 5 7 7 9)
theorem t161207_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,12,11,9,4,3] [] [] t161207 = true := by
  decide +kernel
def t161206 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t161206_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,0,11,9,4,3] [] [] t161206 = true := by
  decide +kernel
def t161205 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t161205_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,0,11,9,4,3] [] [] t161205 = true := by
  decide +kernel
def t161204 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161204_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,0,11,9,4,3] [12] [] t161204 = true := by
  decide +kernel
def t161203 : CertTree := (.conflictDup 4 7 7 9)
theorem t161203_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,11,12,9,4,3] [] [] t161203 = true := by
  decide +kernel
def t161202 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t161202_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,11,0,9,4,3] [] [] t161202 = true := by
  decide +kernel
def t161201 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t161201_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,11,0,9,4,3] [] [] t161201 = true := by
  decide +kernel
def t161200 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t161200_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,11,0,9,4,3] [12] [] t161200 = true := by
  decide +kernel
def t161199 : CertTree := (.conflictDup 5 7 7 9)
theorem t161199_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,12,9,11,4,3] [] [] t161199 = true := by
  decide +kernel
def t161198 : CertTree := (.branch false t188309 [(2,t188310),(6,t188311)])
theorem t161198_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,0,9,11,4,3] [] [] t161198 = true := by
  dsimp only [t161198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188309_ok,t188310_ok,t188311_ok]
  decide +kernel
def t161197 : CertTree := (.conflictDup 0 3 8 11)
theorem t161197_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,0,9,11,4,3] [] [] t161197 = true := by
  decide +kernel
def t161196 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161196_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,0,9,11,4,3] [12] [] t161196 = true := by
  decide +kernel
def t161195 : CertTree := (.conflictDup 5 7 8 11)
theorem t161195_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,11,9,12,4,3] [] [] t161195 = true := by
  decide +kernel
def t161194 : CertTree := (.branch false t188306 [(2,t188307),(8,t188308)])
theorem t161194_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,11,9,0,4,3] [] [] t161194 = true := by
  dsimp only [t161194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188306_ok,t188307_ok,t188308_ok]
  decide +kernel
def t161193 : CertTree := (.branch false t188303 [(3,t188304),(8,t188305)])
theorem t161193_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,11,9,0,4,3] [] [] t161193 = true := by
  dsimp only [t161193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188303_ok,t188304_ok,t188305_ok]
  decide +kernel
def t161192 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161192_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,11,9,0,4,3] [12] [] t161192 = true := by
  decide +kernel
def t161191 : CertTree := (.conflictDup 3 6 7 9)
theorem t161191_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,0,9,12,4,3] [] [] t161191 = true := by
  decide +kernel
def t161190 : CertTree := (.conflictDup 3 6 6 8)
theorem t161190_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,12,9,0,4,3] [] [] t161190 = true := by
  decide +kernel
def t161189 : CertTree := (.advance 3 5 t188302)
theorem t161189_ok : checkTreeNode 12 85 13 [1,5,12,11,2,8,0,9,0,4,3] [] [] t161189 = true := by
  dsimp only [t161189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188302_ok]
  decide +kernel
def t161188 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161188_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,0,9,0,4,3] [12] [] t161188 = true := by
  decide +kernel
def t161187 : CertTree := (.conflictDup 1 3 8 10)
theorem t161187_ok : checkTreeNode 12 85 13 [1,5,11,0,2,8,0,9,12,4,3] [] [] t161187 = true := by
  decide +kernel
def t161186 : CertTree := (.branch false t188299 [(3,t188300),(8,t188301)])
theorem t161186_ok : checkTreeNode 12 85 13 [1,5,11,0,2,8,12,9,0,4,3] [] [] t161186 = true := by
  dsimp only [t161186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188299_ok,t188300_ok,t188301_ok]
  decide +kernel
def t161185 : CertTree := (.branch false t188296 [(6,t188297),(8,t188298)])
theorem t161185_ok : checkTreeNode 12 85 13 [1,5,11,12,2,8,0,9,0,4,3] [] [] t161185 = true := by
  dsimp only [t161185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188296_ok,t188297_ok,t188298_ok]
  decide +kernel
def t161184 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161184_ok : checkTreeNode 12 85 13 [1,5,11,0,2,8,0,9,0,4,3] [12] [] t161184 = true := by
  decide +kernel
def t161183 : CertTree := (.branch false t188293 [(2,t188294),(3,t188295)])
theorem t161183_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,12,11,4,3] [] [] t161183 = true := by
  dsimp only [t161183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188293_ok,t188294_ok,t188295_ok]
  decide +kernel
def t161182 : CertTree := (.branch false t188290 [(2,t188291),(7,t188292)])
theorem t161182_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,9,0,11,4,3] [] [] t161182 = true := by
  dsimp only [t161182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188290_ok,t188291_ok,t188292_ok]
  decide +kernel
def t161181 : CertTree := (.conflictDup 0 3 8 11)
theorem t161181_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,9,0,11,4,3] [] [] t161181 = true := by
  decide +kernel
def t161180 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t161180_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,0,11,4,3] [12] [] t161180 = true := by
  decide +kernel
def t161179 : CertTree := (.conflictDup 4 7 8 11)
theorem t161179_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,11,12,4,3] [] [] t161179 = true := by
  decide +kernel
def t161178 : CertTree := (.branch false t188287 [(2,t188288),(8,t188289)])
theorem t161178_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,9,11,0,4,3] [] [] t161178 = true := by
  dsimp only [t161178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188287_ok,t188288_ok,t188289_ok]
  decide +kernel
def t161177 : CertTree := (.conflictDup 1 3 5 7)
theorem t161177_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,9,11,0,4,3] [] [] t161177 = true := by
  decide +kernel
def t161176 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161176_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,11,0,4,3] [12] [] t161176 = true := by
  decide +kernel
def t161175 : CertTree := (.conflictDup 4 7 8 11)
theorem t161175_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,9,0,12,4,3] [] [] t161175 = true := by
  decide +kernel
def t161174 : CertTree := (.conflictDup 3 6 6 8)
theorem t161174_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,9,12,0,4,3] [] [] t161174 = true := by
  decide +kernel
def t161173 : CertTree := (.conflictDup 1 3 5 7)
theorem t161173_ok : checkTreeNode 12 85 13 [1,5,12,11,2,8,9,0,0,4,3] [] [] t161173 = true := by
  decide +kernel
def t161172 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t161172_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,9,0,0,4,3] [12] [] t161172 = true := by
  decide +kernel
def t161171 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t161171_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,0,11,12,4,3] [] [] t161171 = true := by
  decide +kernel
def t161170 : CertTree := (.branch false t188284 [(3,t188285),(8,t188286)])
theorem t161170_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,12,11,0,4,3] [] [] t161170 = true := by
  dsimp only [t161170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188284_ok,t188285_ok,t188286_ok]
  decide +kernel
def t161169 : CertTree := (.conflictDup 1 3 3 5)
theorem t161169_ok : checkTreeNode 12 85 13 [1,5,9,12,2,8,0,11,0,4,3] [] [] t161169 = true := by
  decide +kernel
def t161168 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161168_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,0,11,0,4,3] [12] [] t161168 = true := by
  decide +kernel
def t161167 : CertTree := (.conflictDup 5 7 8 11)
theorem t161167_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,11,0,12,4,3] [] [] t161167 = true := by
  decide +kernel
def t161166 : CertTree := (.branch false t188281 [(3,t188282),(8,t188283)])
theorem t161166_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,11,12,0,4,3] [] [] t161166 = true := by
  dsimp only [t161166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188281_ok,t188282_ok,t188283_ok]
  decide +kernel
def t161165 : CertTree := (.conflictDup 2 4 4 7)
theorem t161165_ok : checkTreeNode 12 85 13 [1,5,9,12,2,8,11,0,0,4,3] [] [] t161165 = true := by
  decide +kernel
def t161164 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t161164_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,11,0,0,4,3] [12] [] t161164 = true := by
  decide +kernel
def t161163 : CertTree := (.branch false t188278 [(2,t188279),(5,t188280)])
theorem t161163_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,12,9,11,4,3] [] [] t161163 = true := by
  dsimp only [t161163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188278_ok,t188279_ok,t188280_ok]
  decide +kernel
def t161162 : CertTree := (.branch false t188275 [(2,t188276),(6,t188277)])
theorem t161162_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,0,9,11,4,3] [] [] t161162 = true := by
  dsimp only [t161162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188275_ok,t188276_ok,t188277_ok]
  decide +kernel
def t161161 : CertTree := (.conflictDup 0 3 8 11)
theorem t161161_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,0,9,11,4,3] [] [] t161161 = true := by
  decide +kernel
def t161160 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t161160_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,0,9,11,4,3] [12] [] t161160 = true := by
  decide +kernel
def t161159 : CertTree := (.branch false t188272 [(2,t188273),(5,t188274)])
theorem t161159_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,11,9,12,4,3] [] [] t161159 = true := by
  dsimp only [t161159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188272_ok,t188273_ok,t188274_ok]
  decide +kernel
def t161158 : CertTree := (.branch false t188269 [(2,t188270),(8,t188271)])
theorem t161158_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,11,9,0,4,3] [] [] t161158 = true := by
  dsimp only [t161158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188269_ok,t188270_ok,t188271_ok]
  decide +kernel
def t161157 : CertTree := (.conflictDup 2 4 6 8)
theorem t161157_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,11,9,0,4,3] [] [] t161157 = true := by
  decide +kernel
def t161156 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t161156_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,11,9,0,4,3] [12] [] t161156 = true := by
  decide +kernel
def t161155 : CertTree := (.conflictDup 3 6 7 9)
theorem t161155_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,0,9,12,4,3] [] [] t161155 = true := by
  decide +kernel
def t161154 : CertTree := (.conflictDup 3 6 6 8)
theorem t161154_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,12,9,0,4,3] [] [] t161154 = true := by
  decide +kernel
def t161153 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161153_ok : checkTreeNode 12 85 13 [1,5,12,8,2,11,0,9,0,4,3] [] [] t161153 = true := by
  decide +kernel
def t161152 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161152_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,0,9,0,4,3] [12] [] t161152 = true := by
  decide +kernel
def t161151 : CertTree := (.branch false t188266 [(2,t188267),(5,t188268)])
theorem t161151_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,12,11,4,3] [] [] t161151 = true := by
  dsimp only [t161151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188266_ok,t188267_ok,t188268_ok]
  decide +kernel
def t161150 : CertTree := (.branch false t188263 [(2,t188264),(7,t188265)])
theorem t161150_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,9,0,11,4,3] [] [] t161150 = true := by
  dsimp only [t161150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188263_ok,t188264_ok,t188265_ok]
  decide +kernel
def t161149 : CertTree := (.conflictDup 0 3 8 11)
theorem t161149_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,9,0,11,4,3] [] [] t161149 = true := by
  decide +kernel
def t161148 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t161148_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,0,11,4,3] [12] [] t161148 = true := by
  decide +kernel
def t161147 : CertTree := (.branch false t188260 [(2,t188261),(5,t188262)])
theorem t161147_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,11,12,4,3] [] [] t161147 = true := by
  dsimp only [t161147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188260_ok,t188261_ok,t188262_ok]
  decide +kernel
def t161146 : CertTree := (.branch false t188257 [(2,t188258),(8,t188259)])
theorem t161146_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,9,11,0,4,3] [] [] t161146 = true := by
  dsimp only [t161146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188257_ok,t188258_ok,t188259_ok]
  decide +kernel
def t161145 : CertTree := (.conflictDup 2 4 6 8)
theorem t161145_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,9,11,0,4,3] [] [] t161145 = true := by
  decide +kernel
def t161144 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t161144_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,11,0,4,3] [12] [] t161144 = true := by
  decide +kernel
def t161143 : CertTree := (.advance 4 6 t188256)
theorem t161143_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,9,0,12,4,3] [] [] t161143 = true := by
  dsimp only [t161143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188256_ok]
  decide +kernel
def t161142 : CertTree := (.conflictDup 3 6 6 8)
theorem t161142_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,9,12,0,4,3] [] [] t161142 = true := by
  decide +kernel
def t161141 : CertTree := (.conflictDup 2 4 5 7)
theorem t161141_ok : checkTreeNode 12 85 13 [1,5,12,8,2,11,9,0,0,4,3] [] [] t161141 = true := by
  decide +kernel
def t161140 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t161140_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,9,0,0,4,3] [12] [] t161140 = true := by
  decide +kernel
def t161139 : CertTree := (.conflictDup 4 7 7 10)
theorem t161139_ok : checkTreeNode 12 85 13 [1,5,8,0,2,12,10,9,11,4,3] [] [] t161139 = true := by
  decide +kernel
def t161138 : CertTree := (.conflictDup 1 5 7 11)
theorem t161138_ok : checkTreeNode 12 85 13 [1,5,8,12,2,0,10,9,11,4,3] [] [] t161138 = true := by
  decide +kernel
def t161137 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t161137_ok : checkTreeNode 12 85 13 [1,5,8,0,2,0,10,9,11,4,3] [12] [] t161137 = true := by
  decide +kernel
def t161136 : CertTree := (.advance 1 3 t188255)
theorem t161136_ok : checkTreeNode 12 85 13 [1,5,8,0,2,10,11,9,0,4,3] [] [] t161136 = true := by
  dsimp only [t161136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188255_ok]
  decide +kernel
def t161135 : CertTree := (.conflictDup 5 7 7 9)
theorem t161135_ok : checkTreeNode 12 85 13 [1,5,8,0,2,12,9,10,11,4,3] [] [] t161135 = true := by
  decide +kernel
def t161134 : CertTree := (.conflictDup 0 5 7 11)
theorem t161134_ok : checkTreeNode 12 85 13 [1,5,8,12,2,0,9,10,11,4,3] [] [] t161134 = true := by
  decide +kernel
def t161133 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t161133_ok : checkTreeNode 12 85 13 [1,5,8,0,2,0,9,10,11,4,3] [12] [] t161133 = true := by
  decide +kernel
def t161132 : CertTree := (.advance 1 3 t188254)
theorem t161132_ok : checkTreeNode 12 85 13 [1,5,8,0,2,10,9,11,0,4,3] [] [] t161132 = true := by
  dsimp only [t161132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188254_ok]
  decide +kernel
def t122945 : CertTree := (.branch false t161204 [(2,t161205),(3,t161206),(6,t161207)])
theorem t122945_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,11,9,4,3] [] [] t122945 = true := by
  dsimp only [t122945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161204_ok,t161205_ok,t161206_ok,t161207_ok]
  decide +kernel
def t122944 : CertTree := (.branch false t161200 [(2,t161201),(3,t161202),(7,t161203)])
theorem t122944_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,11,0,9,4,3] [] [] t122944 = true := by
  dsimp only [t122944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161200_ok,t161201_ok,t161202_ok,t161203_ok]
  decide +kernel
def t122943 : CertTree := (.conflictDup 3 5 8 10)
theorem t122943_ok : checkTreeNode 12 85 12 [1,5,0,11,2,8,0,0,9,4,3] [] [] t122943 = true := by
  decide +kernel
def t122942 : CertTree := (.conflictDup 1 3 8 11)
theorem t122942_ok : checkTreeNode 12 85 12 [1,5,11,0,2,8,0,0,9,4,3] [] [] t122942 = true := by
  decide +kernel
def t122941 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t122941_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,0,9,4,3] [11] [] t122941 = true := by
  decide +kernel
def t122940 : CertTree := (.branch false t161196 [(2,t161197),(3,t161198),(6,t161199)])
theorem t122940_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,9,11,4,3] [] [] t122940 = true := by
  dsimp only [t122940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161196_ok,t161197_ok,t161198_ok,t161199_ok]
  decide +kernel
def t122939 : CertTree := (.branch false t161192 [(2,t161193),(3,t161194),(8,t161195)])
theorem t122939_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,11,9,0,4,3] [] [] t122939 = true := by
  dsimp only [t122939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161192_ok,t161193_ok,t161194_ok,t161195_ok]
  decide +kernel
def t122938 : CertTree := (.branch false t161188 [(2,t161189),(6,t161190),(8,t161191)])
theorem t122938_ok : checkTreeNode 12 85 12 [1,5,0,11,2,8,0,9,0,4,3] [] [] t122938 = true := by
  dsimp only [t122938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161188_ok,t161189_ok,t161190_ok,t161191_ok]
  decide +kernel
def t122937 : CertTree := (.branch false t161184 [(3,t161185),(6,t161186),(8,t161187)])
theorem t122937_ok : checkTreeNode 12 85 12 [1,5,11,0,2,8,0,9,0,4,3] [] [] t122937 = true := by
  dsimp only [t122937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161184_ok,t161185_ok,t161186_ok,t161187_ok]
  decide +kernel
def t122936 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122936_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,9,0,4,3] [11] [] t122936 = true := by
  decide +kernel
def t122935 : CertTree := (.branch false t161180 [(2,t161181),(3,t161182),(7,t161183)])
theorem t122935_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,9,0,11,4,3] [] [] t122935 = true := by
  dsimp only [t122935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161180_ok,t161181_ok,t161182_ok,t161183_ok]
  decide +kernel
def t122934 : CertTree := (.branch false t161176 [(2,t161177),(3,t161178),(8,t161179)])
theorem t122934_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,9,11,0,4,3] [] [] t122934 = true := by
  dsimp only [t122934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161176_ok,t161177_ok,t161178_ok,t161179_ok]
  decide +kernel
def t122933 : CertTree := (.branch false t161172 [(2,t161173),(7,t161174),(8,t161175)])
theorem t122933_ok : checkTreeNode 12 85 12 [1,5,0,11,2,8,9,0,0,4,3] [] [] t122933 = true := by
  dsimp only [t122933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161172_ok,t161173_ok,t161174_ok,t161175_ok]
  decide +kernel
def t122932 : CertTree := (.conflictDup 0 3 5 7)
theorem t122932_ok : checkTreeNode 12 85 12 [1,5,11,0,2,8,9,0,0,4,3] [] [] t122932 = true := by
  decide +kernel
def t122931 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t122931_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,9,0,0,4,3] [11] [] t122931 = true := by
  decide +kernel
def t122930 : CertTree := (.conflictDup 0 3 8 10)
theorem t122930_ok : checkTreeNode 12 85 12 [1,5,9,0,2,8,0,0,11,4,3] [] [] t122930 = true := by
  decide +kernel
def t122929 : CertTree := (.branch false t161168 [(3,t161169),(6,t161170),(8,t161171)])
theorem t122929_ok : checkTreeNode 12 85 12 [1,5,9,0,2,8,0,11,0,4,3] [] [] t122929 = true := by
  dsimp only [t122929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161168_ok,t161169_ok,t161170_ok,t161171_ok]
  decide +kernel
def t122928 : CertTree := (.branch false t161164 [(3,t161165),(7,t161166),(8,t161167)])
theorem t122928_ok : checkTreeNode 12 85 12 [1,5,9,0,2,8,11,0,0,4,3] [] [] t122928 = true := by
  dsimp only [t122928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161164_ok,t161165_ok,t161166_ok,t161167_ok]
  decide +kernel
def t122927 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t122927_ok : checkTreeNode 12 85 12 [1,5,9,11,2,8,0,0,0,4,3] [] [] t122927 = true := by
  decide +kernel
def t122926 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t122926_ok : checkTreeNode 12 85 12 [1,5,9,0,2,8,0,0,0,4,3] [11] [] t122926 = true := by
  decide +kernel
def t122925 : CertTree := (.branch false t161160 [(2,t161161),(5,t161162),(6,t161163)])
theorem t122925_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,0,9,11,4,3] [] [] t122925 = true := by
  dsimp only [t122925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161160_ok,t161161_ok,t161162_ok,t161163_ok]
  decide +kernel
def t122924 : CertTree := (.branch false t161156 [(2,t161157),(5,t161158),(8,t161159)])
theorem t122924_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,11,9,0,4,3] [] [] t122924 = true := by
  dsimp only [t122924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161156_ok,t161157_ok,t161158_ok,t161159_ok]
  decide +kernel
def t122923 : CertTree := (.branch false t161152 [(2,t161153),(6,t161154),(8,t161155)])
theorem t122923_ok : checkTreeNode 12 85 12 [1,5,0,8,2,11,0,9,0,4,3] [] [] t122923 = true := by
  dsimp only [t122923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161152_ok,t161153_ok,t161154_ok,t161155_ok]
  decide +kernel
def t122922 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t122922_ok : checkTreeNode 12 85 12 [1,5,11,8,2,0,0,9,0,4,3] [] [] t122922 = true := by
  decide +kernel
def t122921 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122921_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,0,9,0,4,3] [11] [] t122921 = true := by
  decide +kernel
def t122920 : CertTree := (.branch false t161148 [(2,t161149),(5,t161150),(7,t161151)])
theorem t122920_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,9,0,11,4,3] [] [] t122920 = true := by
  dsimp only [t122920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161148_ok,t161149_ok,t161150_ok,t161151_ok]
  decide +kernel
def t122919 : CertTree := (.branch false t161144 [(2,t161145),(5,t161146),(8,t161147)])
theorem t122919_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,9,11,0,4,3] [] [] t122919 = true := by
  dsimp only [t122919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161144_ok,t161145_ok,t161146_ok,t161147_ok]
  decide +kernel
def t122918 : CertTree := (.branch false t161140 [(2,t161141),(7,t161142),(8,t161143)])
theorem t122918_ok : checkTreeNode 12 85 12 [1,5,0,8,2,11,9,0,0,4,3] [] [] t122918 = true := by
  dsimp only [t122918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161140_ok,t161141_ok,t161142_ok,t161143_ok]
  decide +kernel
def t122917 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t122917_ok : checkTreeNode 12 85 12 [1,5,11,8,2,0,9,0,0,4,3] [] [] t122917 = true := by
  decide +kernel
def t122916 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122916_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,9,0,0,4,3] [11] [] t122916 = true := by
  decide +kernel
def t122915 : CertTree := (.branch false t161137 [(3,t161138),(5,t161139)])
theorem t122915_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,10,9,11,4,3] [] [] t122915 = true := by
  dsimp only [t122915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161137_ok,t161138_ok,t161139_ok]
  decide +kernel
def t122914 : CertTree := (.conflictDup 1 3 4 6)
theorem t122914_ok : checkTreeNode 12 85 12 [1,5,8,0,2,11,10,9,0,4,3] [] [] t122914 = true := by
  decide +kernel
def t122913 : CertTree := (.conflictDup 2 4 6 8)
theorem t122913_ok : checkTreeNode 12 85 12 [1,5,8,11,2,0,10,9,0,4,3] [] [] t122913 = true := by
  decide +kernel
def t122912 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122912_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,10,9,0,4,3] [11] [] t122912 = true := by
  decide +kernel
def t122911 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t122911_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,0,9,11,4,3] [] [] t122911 = true := by
  decide +kernel
def t122910 : CertTree := (.advance 4 6 t161136)
theorem t122910_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,11,9,0,4,3] [] [] t122910 = true := by
  dsimp only [t122910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161136_ok]
  decide +kernel
def t122909 : CertTree := (.conflictDup 1 3 3 5)
theorem t122909_ok : checkTreeNode 12 85 12 [1,5,8,11,2,10,0,9,0,4,3] [] [] t122909 = true := by
  decide +kernel
def t122908 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122908_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,0,9,0,4,3] [11] [] t122908 = true := by
  decide +kernel
def t122907 : CertTree := (.branch false t161133 [(3,t161134),(5,t161135)])
theorem t122907_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,9,10,11,4,3] [] [] t122907 = true := by
  dsimp only [t122907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161133_ok,t161134_ok,t161135_ok]
  decide +kernel
def t122906 : CertTree := (.conflictDup 1 3 4 6)
theorem t122906_ok : checkTreeNode 12 85 12 [1,5,8,0,2,11,9,10,0,4,3] [] [] t122906 = true := by
  decide +kernel
def t122905 : CertTree := (.conflictDup 2 4 6 8)
theorem t122905_ok : checkTreeNode 12 85 12 [1,5,8,11,2,0,9,10,0,4,3] [] [] t122905 = true := by
  decide +kernel
def t122904 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122904_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,9,10,0,4,3] [11] [] t122904 = true := by
  decide +kernel
def t122903 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t122903_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,9,0,11,4,3] [] [] t122903 = true := by
  decide +kernel
def t122902 : CertTree := (.advance 4 6 t161132)
theorem t122902_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,9,11,0,4,3] [] [] t122902 = true := by
  dsimp only [t122902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161132_ok]
  decide +kernel
def t122901 : CertTree := (.conflictDup 2 4 5 7)
theorem t122901_ok : checkTreeNode 12 85 12 [1,5,8,11,2,10,9,0,0,4,3] [] [] t122901 = true := by
  decide +kernel
def t122900 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t122900_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,9,0,0,4,3] [11] [] t122900 = true := by
  decide +kernel
def t85894 : CertTree := (.branch false t122941 [(2,t122942),(3,t122943),(6,t122944),(7,t122945)])
theorem t85894_ok : checkTreeNode 12 85 11 [1,5,0,0,2,8,0,0,9,4,3] [] [] t85894 = true := by
  dsimp only [t85894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122941_ok,t122942_ok,t122943_ok,t122944_ok,t122945_ok]
  decide +kernel
def t85893 : CertTree := (.branch false t122936 [(2,t122937),(3,t122938),(6,t122939),(8,t122940)])
theorem t85893_ok : checkTreeNode 12 85 11 [1,5,0,0,2,8,0,9,0,4,3] [] [] t85893 = true := by
  dsimp only [t85893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122936_ok,t122937_ok,t122938_ok,t122939_ok,t122940_ok]
  decide +kernel
def t85892 : CertTree := (.branch false t122931 [(2,t122932),(3,t122933),(7,t122934),(8,t122935)])
theorem t85892_ok : checkTreeNode 12 85 11 [1,5,0,0,2,8,9,0,0,4,3] [] [] t85892 = true := by
  dsimp only [t85892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122931_ok,t122932_ok,t122933_ok,t122934_ok,t122935_ok]
  decide +kernel
def t85891 : CertTree := (.branch false t122926 [(3,t122927),(6,t122928),(7,t122929),(8,t122930)])
theorem t85891_ok : checkTreeNode 12 85 11 [1,5,9,0,2,8,0,0,0,4,3] [] [] t85891 = true := by
  dsimp only [t85891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122926_ok,t122927_ok,t122928_ok,t122929_ok,t122930_ok]
  decide +kernel
def t85890 : CertTree := (.branch false t122921 [(2,t122922),(5,t122923),(6,t122924),(8,t122925)])
theorem t85890_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,0,9,0,4,3] [] [] t85890 = true := by
  dsimp only [t85890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122921_ok,t122922_ok,t122923_ok,t122924_ok,t122925_ok]
  decide +kernel
def t85889 : CertTree := (.branch false t122916 [(2,t122917),(5,t122918),(7,t122919),(8,t122920)])
theorem t85889_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,9,0,0,4,3] [] [] t85889 = true := by
  dsimp only [t85889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122916_ok,t122917_ok,t122918_ok,t122919_ok,t122920_ok]
  decide +kernel
def t85888 : CertTree := (.conflictDup 0 3 8 10)
theorem t85888_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,0,9,10,4,3] [] [] t85888 = true := by
  decide +kernel
def t85887 : CertTree := (.branch false t122912 [(3,t122913),(5,t122914),(8,t122915)])
theorem t85887_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,10,9,0,4,3] [] [] t85887 = true := by
  dsimp only [t85887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122912_ok,t122913_ok,t122914_ok,t122915_ok]
  decide +kernel
def t85886 : CertTree := (.branch false t122908 [(3,t122909),(6,t122910),(8,t122911)])
theorem t85886_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,0,9,0,4,3] [] [] t85886 = true := by
  dsimp only [t85886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122908_ok,t122909_ok,t122910_ok,t122911_ok]
  decide +kernel
def t85885 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t85885_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,0,9,0,4,3] [] [] t85885 = true := by
  decide +kernel
def t85884 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85884_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,0,9,0,4,3] [10] [] t85884 = true := by
  decide +kernel
def t85883 : CertTree := (.conflictDup 0 3 8 10)
theorem t85883_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,9,0,10,4,3] [] [] t85883 = true := by
  decide +kernel
def t85882 : CertTree := (.branch false t122904 [(3,t122905),(5,t122906),(8,t122907)])
theorem t85882_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,9,10,0,4,3] [] [] t85882 = true := by
  dsimp only [t85882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122904_ok,t122905_ok,t122906_ok,t122907_ok]
  decide +kernel
def t85881 : CertTree := (.branch false t122900 [(3,t122901),(7,t122902),(8,t122903)])
theorem t85881_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,9,0,0,4,3] [] [] t85881 = true := by
  dsimp only [t85881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122900_ok,t122901_ok,t122902_ok,t122903_ok]
  decide +kernel
def t85880 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t85880_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,9,0,0,4,3] [] [] t85880 = true := by
  decide +kernel
def t85879 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85879_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,9,0,0,4,3] [10] [] t85879 = true := by
  decide +kernel
def t50080 : CertTree := (.advance 4 6 t85894)
theorem t50080_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,0,9,4,3] [] [] t50080 = true := by
  dsimp only [t50080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85894_ok]
  decide +kernel
def t50079 : CertTree := (.advance 4 6 t85893)
theorem t50079_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,9,0,4,3] [] [] t50079 = true := by
  dsimp only [t50079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85893_ok]
  decide +kernel
def t50078 : CertTree := (.advance 4 6 t85892)
theorem t50078_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,9,0,0,4,3] [] [] t50078 = true := by
  dsimp only [t50078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85892_ok]
  decide +kernel
def t50077 : CertTree := (.dual 9998 [(588,p 0xbae990730839439c834618830c2),(2941,p 0x1544739c18c6),(2353,p 0x2239ce)] [])
theorem t50077_ok : checkTreeNode 12 85 10 [1,5,0,9,2,8,0,0,0,4,3] [] [] t50077 = true := by
  decide +kernel
def t50076 : CertTree := (.advance 4 6 t85891)
theorem t50076_ok : checkTreeNode 12 85 10 [1,5,9,0,2,8,0,0,0,4,3] [] [] t50076 = true := by
  dsimp only [t50076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85891_ok]
  decide +kernel
def t50075 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t50075_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,0,0,4,3] [9] [] t50075 = true := by
  decide +kernel
def t50074 : CertTree := (.dual 9999 [(769,p 0x5d33c731431882c518828c2),(3077,p 0x44f34631418c6),(2308,p 0x2239ce),(769,p 0x39ce)] [])
theorem t50074_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,0,9,4,3] [] [] t50074 = true := by
  decide +kernel
def t50073 : CertTree := (.advance 3 5 t85890)
theorem t50073_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,9,0,4,3] [] [] t50073 = true := by
  dsimp only [t50073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85890_ok]
  decide +kernel
def t50072 : CertTree := (.advance 3 5 t85889)
theorem t50072_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,9,0,0,4,3] [] [] t50072 = true := by
  dsimp only [t50072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85889_ok]
  decide +kernel
def t50071 : CertTree := (.dual 9998 [(833,p 0xbae990730839439c834618830c2),(3334,p 0x9a239ce)] [])
theorem t50071_ok : checkTreeNode 12 85 10 [1,5,0,8,2,9,0,0,0,4,3] [] [] t50071 = true := by
  decide +kernel
def t50070 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t50070_ok : checkTreeNode 12 85 10 [1,5,9,8,2,0,0,0,0,4,3] [] [] t50070 = true := by
  decide +kernel
def t50069 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t50069_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,0,0,4,3] [9] [] t50069 = true := by
  decide +kernel
def t50068 : CertTree := (.conflictDup 1 3 8 10)
theorem t50068_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,0,9,4,3] [] [] t50068 = true := by
  decide +kernel
def t50067 : CertTree := (.branch false t85884 [(3,t85885),(5,t85886),(6,t85887),(8,t85888)])
theorem t50067_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,9,0,4,3] [] [] t50067 = true := by
  dsimp only [t50067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85884_ok,t85885_ok,t85886_ok,t85887_ok,t85888_ok]
  decide +kernel
def t50066 : CertTree := (.branch false t85879 [(3,t85880),(5,t85881),(7,t85882),(8,t85883)])
theorem t50066_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,9,0,0,4,3] [] [] t50066 = true := by
  dsimp only [t50066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85879_ok,t85880_ok,t85881_ok,t85882_ok,t85883_ok]
  decide +kernel
def t50065 : CertTree := (.dual 10000 [(3333,p 0x1544739c2908),(3334,p 0x1344739c2108),(3333,p 0x2239ce)] [])
theorem t50065_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,0,0,0,4,3] [] [] t50065 = true := by
  decide +kernel
def t50064 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t50064_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,0,0,0,4,3] [] [] t50064 = true := by
  decide +kernel
def t50063 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t50063_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,0,0,4,3] [9] [] t50063 = true := by
  decide +kernel
def t25999 : CertTree := (.branch false t50075 [(2,t50076),(3,t50077),(6,t50078),(7,t50079),(8,t50080)])
theorem t25999_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,0,0,4,3] [] [] t25999 = true := by
  dsimp only [t25999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50075_ok,t50076_ok,t50077_ok,t50078_ok,t50079_ok,t50080_ok]
  decide +kernel
def t25998 : CertTree := (.branch false t50069 [(2,t50070),(5,t50071),(6,t50072),(7,t50073),(8,t50074)])
theorem t25998_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,0,0,4,3] [] [] t25998 = true := by
  dsimp only [t25998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50069_ok,t50070_ok,t50071_ok,t50072_ok,t50073_ok,t50074_ok]
  decide +kernel
def t25997 : CertTree := (.branch false t50063 [(3,t50064),(5,t50065),(6,t50066),(7,t50067),(8,t50068)])
theorem t25997_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,0,0,4,3] [] [] t25997 = true := by
  dsimp only [t25997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50063_ok,t50064_ok,t50065_ok,t50066_ok,t50067_ok,t50068_ok]
  decide +kernel
end Pure12L85
