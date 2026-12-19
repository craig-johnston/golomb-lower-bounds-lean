import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210298 : CertTree := (.conflictDup 5 7 8 11)
theorem t210298_ok : checkTreeNode 12 85 17 [1,5,9,0,3,7,16,2,11,8,4] [] [] t210298 = true := by
  decide +kernel
def t210297 : CertTree := (.conflictDup 3 5 8 10)
theorem t210297_ok : checkTreeNode 12 85 17 [1,5,9,16,3,7,0,2,11,8,4] [] [] t210297 = true := by
  decide +kernel
def t210296 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210296_ok : checkTreeNode 12 85 17 [1,5,9,0,3,7,0,2,11,8,4] [16] [] t210296 = true := by
  decide +kernel
def t208611 : CertTree := (.branch false t210296 [(3,t210297),(6,t210298)])
theorem t208611_ok : checkTreeNode 12 85 16 [1,5,9,0,3,7,0,2,11,8,4] [] [] t208611 = true := by
  dsimp only [t208611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210296_ok,t210297_ok,t210298_ok]
  decide +kernel
def t202859 : CertTree := (.advance 0 3 t208611)
theorem t202859_ok : checkTreeNode 12 85 15 [1,5,9,0,3,7,0,2,11,8,4] [] [] t202859 = true := by
  dsimp only [t202859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208611_ok]
  decide +kernel
def t189590 : CertTree := (.conflictDup 5 8 8 11)
theorem t189590_ok : checkTreeNode 12 85 14 [1,6,11,0,3,12,8,2,13,5,4] [] [] t189590 = true := by
  decide +kernel
def t189589 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a)] [])
theorem t189589_ok : checkTreeNode 12 85 14 [1,6,11,13,3,12,8,2,0,5,4] [] [] t189589 = true := by
  decide +kernel
def t189588 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189588_ok : checkTreeNode 12 85 14 [1,6,11,0,3,12,8,2,0,5,4] [13] [] t189588 = true := by
  decide +kernel
def t189587 : CertTree := (.conflictDup 5 8 8 11)
theorem t189587_ok : checkTreeNode 12 85 14 [1,6,10,0,3,8,12,2,13,5,4] [] [] t189587 = true := by
  decide +kernel
def t189586 : CertTree := (.conflictDup 2 4 4 7)
theorem t189586_ok : checkTreeNode 12 85 14 [1,6,10,13,3,8,12,2,0,5,4] [] [] t189586 = true := by
  decide +kernel
def t189585 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189585_ok : checkTreeNode 12 85 14 [1,6,10,0,3,8,12,2,0,5,4] [13] [] t189585 = true := by
  decide +kernel
def t189584 : CertTree := (.conflictDup 4 7 7 11)
theorem t189584_ok : checkTreeNode 12 85 14 [1,5,0,0,3,7,13,2,9,8,4] [] [] t189584 = true := by
  decide +kernel
def t189583 : CertTree := (.conflictDup 3 6 7 11)
theorem t189583_ok : checkTreeNode 12 85 14 [1,5,0,13,3,7,0,2,9,8,4] [] [] t189583 = true := by
  decide +kernel
def t189582 : CertTree := (.conflictDup 0 3 7 10)
theorem t189582_ok : checkTreeNode 12 85 14 [1,5,13,0,3,7,0,2,9,8,4] [] [] t189582 = true := by
  decide +kernel
def t189581 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t189581_ok : checkTreeNode 12 85 14 [1,5,0,0,3,7,0,2,9,8,4] [13] [] t189581 = true := by
  decide +kernel
def t189580 : CertTree := (.advance 1 3 t202859)
theorem t189580_ok : checkTreeNode 12 85 14 [1,5,9,0,3,7,0,2,11,8,4] [] [] t189580 = true := by
  dsimp only [t189580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202859_ok]
  decide +kernel
def t163221 : CertTree := (.conflictDup 1 3 8 10)
theorem t163221_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,8,2,12,5,4] [] [] t163221 = true := by
  decide +kernel
def t163220 : CertTree := (.branch false t189588 [(3,t189589),(8,t189590)])
theorem t163220_ok : checkTreeNode 12 85 13 [1,6,11,0,3,12,8,2,0,5,4] [] [] t163220 = true := by
  dsimp only [t163220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189588_ok,t189589_ok,t189590_ok]
  decide +kernel
def t163219 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t163219_ok : checkTreeNode 12 85 13 [1,6,11,12,3,0,8,2,0,5,4] [] [] t163219 = true := by
  decide +kernel
def t163218 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163218_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,8,2,0,5,4] [12] [] t163218 = true := by
  decide +kernel
def t163217 : CertTree := (.conflictDup 3 6 8 11)
theorem t163217_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,2,12,5,4] [] [] t163217 = true := by
  decide +kernel
def t163216 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163216_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,12,2,0,5,4] [] [] t163216 = true := by
  decide +kernel
def t163215 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t163215_ok : checkTreeNode 12 85 13 [1,6,12,10,3,8,0,2,0,5,4] [] [] t163215 = true := by
  decide +kernel
def t163214 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163214_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,2,0,5,4] [12] [] t163214 = true := by
  decide +kernel
def t163213 : CertTree := (.conflictDup 0 3 8 10)
theorem t163213_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,2,12,5,4] [] [] t163213 = true := by
  decide +kernel
def t163212 : CertTree := (.branch false t189585 [(3,t189586),(8,t189587)])
theorem t163212_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,12,2,0,5,4] [] [] t163212 = true := by
  dsimp only [t163212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189585_ok,t189586_ok,t189587_ok]
  decide +kernel
def t163211 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t163211_ok : checkTreeNode 12 85 13 [1,6,10,12,3,8,0,2,0,5,4] [] [] t163211 = true := by
  decide +kernel
def t163210 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163210_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,2,0,5,4] [12] [] t163210 = true := by
  decide +kernel
def t163209 : CertTree := (.conflictDup 3 6 8 11)
theorem t163209_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,0,2,12,5,4] [] [] t163209 = true := by
  decide +kernel
def t163208 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163208_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,12,2,0,5,4] [] [] t163208 = true := by
  decide +kernel
def t163207 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t163207_ok : checkTreeNode 12 85 13 [1,6,12,8,3,10,0,2,0,5,4] [] [] t163207 = true := by
  decide +kernel
def t163206 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163206_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,0,2,0,5,4] [12] [] t163206 = true := by
  decide +kernel
def t163205 : CertTree := (.branch false t189581 [(2,t189582),(3,t189583),(6,t189584)])
theorem t163205_ok : checkTreeNode 12 85 13 [1,5,0,0,3,7,0,2,9,8,4] [] [] t163205 = true := by
  dsimp only [t163205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189581_ok,t189582_ok,t189583_ok,t189584_ok]
  decide +kernel
def t163204 : CertTree := (.advance 7 9 t189580)
theorem t163204_ok : checkTreeNode 12 85 13 [1,5,9,0,3,7,0,2,11,8,4] [] [] t163204 = true := by
  dsimp only [t163204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189580_ok]
  decide +kernel
def t125300 : CertTree := (.conflictDup 1 3 7 9)
theorem t125300_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,10,2,11,5,4] [] [] t125300 = true := by
  decide +kernel
def t125299 : CertTree := (.conflictDup 0 3 4 6)
theorem t125299_ok : checkTreeNode 12 85 12 [1,7,6,0,3,11,10,2,0,5,4] [] [] t125299 = true := by
  decide +kernel
def t125298 : CertTree := (.conflictDup 0 3 3 5)
theorem t125298_ok : checkTreeNode 12 85 12 [1,7,6,11,3,0,10,2,0,5,4] [] [] t125298 = true := by
  decide +kernel
def t125297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125297_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,10,2,0,5,4] [11] [] t125297 = true := by
  decide +kernel
def t125296 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125296_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,8,2,11,5,4] [] [] t125296 = true := by
  decide +kernel
def t125295 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e292612929134518828c2)] [])
theorem t125295_ok : checkTreeNode 12 85 12 [1,6,0,0,3,11,8,2,0,5,4] [] [] t125295 = true := by
  decide +kernel
def t125294 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t125294_ok : checkTreeNode 12 85 12 [1,6,0,11,3,0,8,2,0,5,4] [] [] t125294 = true := by
  decide +kernel
def t125293 : CertTree := (.branch false t163218 [(3,t163219),(5,t163220),(8,t163221)])
theorem t125293_ok : checkTreeNode 12 85 12 [1,6,11,0,3,0,8,2,0,5,4] [] [] t125293 = true := by
  dsimp only [t125293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163218_ok,t163219_ok,t163220_ok,t163221_ok]
  decide +kernel
def t125292 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125292_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,8,2,0,5,4] [11] [] t125292 = true := by
  decide +kernel
def t125291 : CertTree := (.branch false t163214 [(2,t163215),(6,t163216),(8,t163217)])
theorem t125291_ok : checkTreeNode 12 85 12 [1,6,0,10,3,8,0,2,0,5,4] [] [] t125291 = true := by
  dsimp only [t125291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163214_ok,t163215_ok,t163216_ok,t163217_ok]
  decide +kernel
def t125290 : CertTree := (.branch false t163210 [(3,t163211),(6,t163212),(8,t163213)])
theorem t125290_ok : checkTreeNode 12 85 12 [1,6,10,0,3,8,0,2,0,5,4] [] [] t125290 = true := by
  dsimp only [t125290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163210_ok,t163211_ok,t163212_ok,t163213_ok]
  decide +kernel
def t125289 : CertTree := (.branch false t163206 [(2,t163207),(6,t163208),(8,t163209)])
theorem t125289_ok : checkTreeNode 12 85 12 [1,6,0,8,3,10,0,2,0,5,4] [] [] t125289 = true := by
  dsimp only [t125289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163206_ok,t163207_ok,t163208_ok,t163209_ok]
  decide +kernel
def t125288 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t125288_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,10,2,11,5,4] [] [] t125288 = true := by
  decide +kernel
def t125287 : CertTree := (.conflictDup 1 3 4 6)
theorem t125287_ok : checkTreeNode 12 85 12 [1,6,8,0,3,11,10,2,0,5,4] [] [] t125287 = true := by
  decide +kernel
def t125286 : CertTree := (.conflictDup 1 3 3 5)
theorem t125286_ok : checkTreeNode 12 85 12 [1,6,8,11,3,0,10,2,0,5,4] [] [] t125286 = true := by
  decide +kernel
def t125285 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125285_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,10,2,0,5,4] [11] [] t125285 = true := by
  decide +kernel
def t125284 : CertTree := (.conflictDup 4 6 7 9)
theorem t125284_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,2,11,5,4] [] [] t125284 = true := by
  decide +kernel
def t125283 : CertTree := (.conflictDup 4 6 6 8)
theorem t125283_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,11,2,0,5,4] [] [] t125283 = true := by
  decide +kernel
def t125282 : CertTree := (.conflictDup 1 3 3 5)
theorem t125282_ok : checkTreeNode 12 85 12 [1,6,8,11,3,10,0,2,0,5,4] [] [] t125282 = true := by
  decide +kernel
def t125281 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125281_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,2,0,5,4] [11] [] t125281 = true := by
  decide +kernel
def t125280 : CertTree := (.advance 9 11 t163205)
theorem t125280_ok : checkTreeNode 12 85 12 [1,5,0,0,3,7,0,2,9,8,4] [] [] t125280 = true := by
  dsimp only [t125280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163205_ok]
  decide +kernel
def t125279 : CertTree := (.advance 9 11 t163204)
theorem t125279_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,0,2,11,8,4] [] [] t125279 = true := by
  dsimp only [t125279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163204_ok]
  decide +kernel
def t125278 : CertTree := (.dual 2 [(1,p 0x4c94a02908)] [])
theorem t125278_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,11,2,0,8,4] [] [] t125278 = true := by
  decide +kernel
def t125277 : CertTree := (.conflictDup 1 3 3 5)
theorem t125277_ok : checkTreeNode 12 85 12 [1,5,9,11,3,7,0,2,0,8,4] [] [] t125277 = true := by
  decide +kernel
def t125276 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125276_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,0,2,0,8,4] [11] [] t125276 = true := by
  decide +kernel
def t88471 : CertTree := (.dual 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] [])
theorem t88471_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,0,2,10,5,4] [] [] t88471 = true := by
  decide +kernel
def t88470 : CertTree := (.branch false t125297 [(3,t125298),(5,t125299),(8,t125300)])
theorem t88470_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,10,2,0,5,4] [] [] t88470 = true := by
  dsimp only [t88470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125297_ok,t125298_ok,t125299_ok,t125300_ok]
  decide +kernel
def t88469 : CertTree := (.conflictDup 1 3 4 6)
theorem t88469_ok : checkTreeNode 12 85 11 [1,7,6,0,3,10,0,2,0,5,4] [] [] t88469 = true := by
  decide +kernel
def t88468 : CertTree := (.conflictDup 1 3 3 5)
theorem t88468_ok : checkTreeNode 12 85 11 [1,7,6,10,3,0,0,2,0,5,4] [] [] t88468 = true := by
  decide +kernel
def t88467 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88467_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,0,2,0,5,4] [10] [] t88467 = true := by
  decide +kernel
def t88466 : CertTree := (.branch false t125292 [(2,t125293),(3,t125294),(5,t125295),(8,t125296)])
theorem t88466_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,8,2,0,5,4] [] [] t88466 = true := by
  dsimp only [t88466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125292_ok,t125293_ok,t125294_ok,t125295_ok,t125296_ok]
  decide +kernel
def t88465 : CertTree := (.dual 3 [(1,p 0x88e730d1c318818c2)] [])
theorem t88465_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,2,10,5,4] [] [] t88465 = true := by
  decide +kernel
def t88464 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t88464_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,10,2,0,5,4] [] [] t88464 = true := by
  decide +kernel
def t88463 : CertTree := (.advance 4 6 t125291)
theorem t88463_ok : checkTreeNode 12 85 11 [1,6,0,10,3,8,0,2,0,5,4] [] [] t88463 = true := by
  dsimp only [t88463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125291_ok]
  decide +kernel
def t88462 : CertTree := (.advance 4 6 t125290)
theorem t88462_ok : checkTreeNode 12 85 11 [1,6,10,0,3,8,0,2,0,5,4] [] [] t88462 = true := by
  dsimp only [t88462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125290_ok]
  decide +kernel
def t88461 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88461_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,2,0,5,4] [10] [] t88461 = true := by
  decide +kernel
def t88460 : CertTree := (.dual 16 [(1,p 0x1544831431882c518828c2),(1,p 0x11346314318824318818c2),(3,p 0x1134631418c6)] [])
theorem t88460_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,0,2,10,5,4] [] [] t88460 = true := by
  decide +kernel
def t88459 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88459_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,10,2,0,5,4] [] [] t88459 = true := by
  decide +kernel
def t88458 : CertTree := (.advance 3 5 t125289)
theorem t88458_ok : checkTreeNode 12 85 11 [1,6,0,8,3,10,0,2,0,5,4] [] [] t88458 = true := by
  dsimp only [t88458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125289_ok]
  decide +kernel
def t88457 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88457_ok : checkTreeNode 12 85 11 [1,6,10,8,3,0,0,2,0,5,4] [] [] t88457 = true := by
  decide +kernel
def t88456 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88456_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,0,2,0,5,4] [10] [] t88456 = true := by
  decide +kernel
def t88455 : CertTree := (.conflictDup 0 3 8 10)
theorem t88455_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,2,10,5,4] [] [] t88455 = true := by
  decide +kernel
def t88454 : CertTree := (.branch false t125285 [(3,t125286),(5,t125287),(8,t125288)])
theorem t88454_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,10,2,0,5,4] [] [] t88454 = true := by
  dsimp only [t88454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125285_ok,t125286_ok,t125287_ok,t125288_ok]
  decide +kernel
def t88453 : CertTree := (.branch false t125281 [(3,t125282),(6,t125283),(8,t125284)])
theorem t88453_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,0,2,0,5,4] [] [] t88453 = true := by
  dsimp only [t88453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125281_ok,t125282_ok,t125283_ok,t125284_ok]
  decide +kernel
def t88452 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88452_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,0,2,0,5,4] [] [] t88452 = true := by
  decide +kernel
def t88451 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88451_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,2,0,5,4] [10] [] t88451 = true := by
  decide +kernel
def t88450 : CertTree := (.conflictDup 4 6 7 9)
theorem t88450_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,0,2,10,7,4] [] [] t88450 = true := by
  decide +kernel
def t88449 : CertTree := (.conflictDup 4 6 6 8)
theorem t88449_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,10,2,0,7,4] [] [] t88449 = true := by
  decide +kernel
def t88448 : CertTree := (.conflictDup 1 3 3 5)
theorem t88448_ok : checkTreeNode 12 85 11 [1,5,8,10,3,9,0,2,0,7,4] [] [] t88448 = true := by
  decide +kernel
def t88447 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t88447_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,0,2,0,7,4] [10] [] t88447 = true := by
  decide +kernel
def t88446 : CertTree := (.advance 7 9 t125280)
theorem t88446_ok : checkTreeNode 12 85 11 [1,5,0,0,3,7,0,2,9,8,4] [] [] t88446 = true := by
  dsimp only [t88446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125280_ok]
  decide +kernel
def t88445 : CertTree := (.branch false t125276 [(3,t125277),(6,t125278),(8,t125279)])
theorem t88445_ok : checkTreeNode 12 85 11 [1,5,9,0,3,7,0,2,0,8,4] [] [] t88445 = true := by
  dsimp only [t88445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125276_ok,t125277_ok,t125278_ok,t125279_ok]
  decide +kernel
def t52541 : CertTree := (.branch false t88467 [(3,t88468),(5,t88469),(6,t88470),(8,t88471)])
theorem t52541_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,0,2,0,5,4] [] [] t52541 = true := by
  dsimp only [t52541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88467_ok,t88468_ok,t88469_ok,t88470_ok,t88471_ok]
  decide +kernel
def t52540 : CertTree := (.advance 6 8 t88466)
theorem t52540_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,8,2,0,5,4] [] [] t52540 = true := by
  dsimp only [t52540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88466_ok]
  decide +kernel
def t52539 : CertTree := (.branch false t88461 [(2,t88462),(3,t88463),(6,t88464),(8,t88465)])
theorem t52539_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,0,2,0,5,4] [] [] t52539 = true := by
  dsimp only [t52539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88461_ok,t88462_ok,t88463_ok,t88464_ok,t88465_ok]
  decide +kernel
def t52538 : CertTree := (.branch false t88456 [(2,t88457),(5,t88458),(6,t88459),(8,t88460)])
theorem t52538_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,0,2,0,5,4] [] [] t52538 = true := by
  dsimp only [t52538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88456_ok,t88457_ok,t88458_ok,t88459_ok,t88460_ok]
  decide +kernel
def t52537 : CertTree := (.branch false t88451 [(3,t88452),(5,t88453),(6,t88454),(8,t88455)])
theorem t52537_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,0,2,0,5,4] [] [] t52537 = true := by
  dsimp only [t52537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88451_ok,t88452_ok,t88453_ok,t88454_ok,t88455_ok]
  decide +kernel
def t52536 : CertTree := (.conflictDup 7 9 9 11)
theorem t52536_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,0,2,9,7,4] [] [] t52536 = true := by
  decide +kernel
def t52535 : CertTree := (.conflictDup 6 8 9 11)
theorem t52535_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,9,2,0,7,4] [] [] t52535 = true := by
  decide +kernel
def t52534 : CertTree := (.branch false t88447 [(3,t88448),(6,t88449),(8,t88450)])
theorem t52534_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,0,2,0,7,4] [] [] t52534 = true := by
  dsimp only [t52534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88447_ok,t88448_ok,t88449_ok,t88450_ok]
  decide +kernel
def t52533 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t52533_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,0,2,0,7,4] [] [] t52533 = true := by
  decide +kernel
def t52532 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t52532_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,0,2,0,7,4] [9] [] t52532 = true := by
  decide +kernel
def t52531 : CertTree := (.advance 4 6 t88446)
theorem t52531_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,0,2,9,8,4] [] [] t52531 = true := by
  dsimp only [t52531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88446_ok]
  decide +kernel
def t52530 : CertTree := (.dual 13 [(1,p 0x2e5a502d2714931134518828c2),(1,p 0x99294091c318818c2)] [])
theorem t52530_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,9,2,0,8,4] [] [] t52530 = true := by
  decide +kernel
def t52529 : CertTree := (.conflictDup 3 5 9 11)
theorem t52529_ok : checkTreeNode 12 85 10 [1,5,0,9,3,7,0,2,0,8,4] [] [] t52529 = true := by
  decide +kernel
def t52528 : CertTree := (.advance 4 6 t88445)
theorem t52528_ok : checkTreeNode 12 85 10 [1,5,9,0,3,7,0,2,0,8,4] [] [] t52528 = true := by
  dsimp only [t52528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88445_ok]
  decide +kernel
def t52527 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52527_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,0,2,0,8,4] [9] [] t52527 = true := by
  decide +kernel
def t27725 : CertTree := (.advance 9 11 t52541)
theorem t27725_ok : checkTreeNode 12 85 9 [1,7,6,0,3,0,0,2,0,5,4] [] [] t27725 = true := by
  dsimp only [t27725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52541_ok]
  decide +kernel
def t27724 : CertTree := (.dual 10000 [(323,p 0x2e992629134518828c2),(322,p 0x2a890628d2c518828c2),(645,p 0x2278c628d1c318818c2),(645,p 0x2268c628b1c318818c2)] [])
theorem t27724_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,2,8,5,4] [] [] t27724 = true := by
  decide +kernel
def t27723 : CertTree := (.advance 9 11 t52540)
theorem t27723_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,8,2,0,5,4] [] [] t27723 = true := by
  dsimp only [t27723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52540_ok]
  decide +kernel
def t27722 : CertTree := (.advance 9 11 t52539)
theorem t27722_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,0,2,0,5,4] [] [] t27722 = true := by
  dsimp only [t27722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52539_ok]
  decide +kernel
def t27721 : CertTree := (.advance 9 11 t52538)
theorem t27721_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,0,2,0,5,4] [] [] t27721 = true := by
  dsimp only [t27721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52538_ok]
  decide +kernel
def t27720 : CertTree := (.advance 9 11 t52537)
theorem t27720_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,0,2,0,5,4] [] [] t27720 = true := by
  dsimp only [t27720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52537_ok]
  decide +kernel
def t27719 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27719_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,2,0,5,4] [8] [] t27719 = true := by
  decide +kernel
def t27718 : CertTree := (.dual 10000 [(323,p 0x2e992629134518828c2),(322,p 0x2a890628d2c518828c2),(645,p 0x2278c628d1c318818c2),(645,p 0x2268c628b1c318818c2)] [])
theorem t27718_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,2,8,7,4] [] [] t27718 = true := by
  decide +kernel
def t27717 : CertTree := (.dual 5001 [(185,p 0xb96940b49c992629134518828c2),(247,p 0xb96940b49c990628d2c518828c2),(62,p 0xb96940a49c890628d2c518828c2),(370,p 0x631818c6)] [])
theorem t27717_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,8,2,0,7,4] [] [] t27717 = true := by
  decide +kernel
def t27716 : CertTree := (.conflictDup 4 6 9 11)
theorem t27716_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,0,2,0,7,4] [] [] t27716 = true := by
  decide +kernel
def t27715 : CertTree := (.conflictDup 3 5 9 11)
theorem t27715_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,0,2,0,7,4] [] [] t27715 = true := by
  decide +kernel
def t27714 : CertTree := (.branch false t52532 [(3,t52533),(5,t52534),(6,t52535),(8,t52536)])
theorem t27714_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,0,2,0,7,4] [] [] t27714 = true := by
  dsimp only [t27714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52532_ok,t52533_ok,t52534_ok,t52535_ok,t52536_ok]
  decide +kernel
def t27713 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27713_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,2,0,7,4] [8] [] t27713 = true := by
  decide +kernel
def t27712 : CertTree := (.branch false t52527 [(2,t52528),(3,t52529),(6,t52530),(8,t52531)])
theorem t27712_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,2,0,8,4] [] [] t27712 = true := by
  dsimp only [t27712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52527_ok,t52528_ok,t52529_ok,t52530_ok,t52531_ok]
  decide +kernel
def t27711 : CertTree := (.conflictDup 4 6 7 9)
theorem t27711_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,2,8,0,4] [] [] t27711 = true := by
  decide +kernel
def t27710 : CertTree := (.conflictDup 4 6 6 8)
theorem t27710_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,8,2,0,0,4] [] [] t27710 = true := by
  decide +kernel
def t27709 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t27709_ok : checkTreeNode 12 85 9 [1,5,0,8,3,7,0,2,0,0,4] [] [] t27709 = true := by
  decide +kernel
def t27708 : CertTree := (.dual 9998 [(833,p 0x175cb4a0992730839468c41852082902),(1667,p 0x2e992940839c2108)] [])
theorem t27708_ok : checkTreeNode 12 85 9 [1,5,8,0,3,7,0,2,0,0,4] [] [] t27708 = true := by
  decide +kernel
def t27707 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t27707_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,2,0,0,4] [8] [] t27707 = true := by
  decide +kernel
def t13971 : CertTree := (.conflictDup 7 9 9 11)
theorem t13971_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,0,2,7,5,4] [] [] t13971 = true := by
  decide +kernel
def t13970 : CertTree := (.conflictDup 6 8 9 11)
theorem t13970_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,7,2,0,5,4] [] [] t13970 = true := by
  decide +kernel
def t13969 : CertTree := (.dual 50 [(2,p 0xb96941320e610728d1883162882),(6,p 0xb96941120e610728d14830e1882),(5,p 0xa1082)] [])
theorem t13969_ok : checkTreeNode 12 85 8 [1,0,6,0,3,7,0,2,0,5,4] [] [] t13969 = true := by
  decide +kernel
def t13968 : CertTree := (.dual 10002 [(531,p 0xb9694174c8314398818c3162882),(439,p 0xb969413447314398818c3162882),(151,p 0x5ca4a079a318a18c40a1082),(19,p 0x5c94a079a318a18c40a1082),(15,p 0x5494a079a318a18c40a1082),(19,p 0xa4a479a318a18c40a1082),(351,p 0x14948f18c60a1082),(215,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t13968_ok : checkTreeNode 12 85 8 [1,0,6,7,3,0,0,2,0,5,4] [] [] t13968 = true := by
  decide +kernel
def t13967 : CertTree := (.advance 0 2 t27725)
theorem t13967_ok : checkTreeNode 12 85 8 [1,7,6,0,3,0,0,2,0,5,4] [] [] t13967 = true := by
  dsimp only [t13967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27725_ok]
  decide +kernel
def t13966 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t13966_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,0,2,0,5,4] [7] [] t13966 = true := by
  decide +kernel
def t13965 : CertTree := (.branch false t27719 [(2,t27720),(3,t27721),(5,t27722),(6,t27723),(8,t27724)])
theorem t13965_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,0,2,0,5,4] [] [] t13965 = true := by
  dsimp only [t13965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27719_ok,t27720_ok,t27721_ok,t27722_ok,t27723_ok,t27724_ok]
  decide +kernel
def t13964 : CertTree := (.dual 10001 [(417,p 0x2e992628d1883162882),(416,p 0x2278e628d14830e1882),(625,p 0x2278c628b14830e1882),(625,p 0x89e318a14840e1882)] [])
theorem t13964_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,2,7,6,4] [] [] t13964 = true := by
  decide +kernel
def t13963 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t13963_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,7,2,0,6,4] [] [] t13963 = true := by
  decide +kernel
def t13962 : CertTree := (.conflictDup 4 6 9 11)
theorem t13962_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,0,2,0,6,4] [] [] t13962 = true := by
  decide +kernel
def t13961 : CertTree := (.conflictDup 3 5 9 11)
theorem t13961_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,0,2,0,6,4] [] [] t13961 = true := by
  decide +kernel
def t13960 : CertTree := (.dual 10 [(1,p 0xb96941544831468c41852082902),(1,p 0x4c94a089a318a)] [])
theorem t13960_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,0,2,0,6,4] [] [] t13960 = true := by
  decide +kernel
def t13959 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t13959_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,2,0,6,4] [7] [] t13959 = true := by
  decide +kernel
def t13958 : CertTree := (.branch false t27713 [(2,t27714),(3,t27715),(5,t27716),(6,t27717),(8,t27718)])
theorem t13958_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,2,0,7,4] [] [] t13958 = true := by
  dsimp only [t13958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27713_ok,t27714_ok,t27715_ok,t27716_ok,t27717_ok,t27718_ok]
  decide +kernel
def t13957 : CertTree := (.dual 10004 [(765,p 0x2e5a922d482e992628d34518828c2),(59,p 0x2e5a922d4826890628d34518828c2),(588,p 0x2e5a922d482268c628d1c318818c2)] [])
theorem t13957_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,2,7,0,4] [] [] t13957 = true := by
  decide +kernel
def t13956 : CertTree := (.dual 101 [(1,p 0x2eb96940b49c992628f34518828c2),(7,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940b49c990628d2c518828c2),(2,p 0x2ea94940949c890628b1c318818c2),(6,p 0xa52818c6)] [])
theorem t13956_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,7,2,0,0,4] [] [] t13956 = true := by
  decide +kernel
def t13955 : CertTree := (.branch false t27707 [(2,t27708),(3,t27709),(6,t27710),(8,t27711),(9,t27712)])
theorem t13955_ok : checkTreeNode 12 85 8 [1,5,0,0,3,7,0,2,0,0,4] [] [] t13955 = true := by
  dsimp only [t13955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27707_ok,t27708_ok,t27709_ok,t27710_ok,t27711_ok,t27712_ok]
  decide +kernel
def t13954 : CertTree := (.dual 10003 [(526,p 0x2eb9694174c8314398834518828c2),(527,p 0x2eb96941344831439882c518828c2),(263,p 0x1725291a318a),(789,p 0x2a4a52),(1316,p 0x5294)] [])
theorem t13954_ok : checkTreeNode 12 85 8 [1,5,0,7,3,0,0,2,0,0,4] [] [] t13954 = true := by
  decide +kernel
def t13953 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(1,p 0x174c94a089a318a)] [])
theorem t13953_ok : checkTreeNode 12 85 8 [1,5,7,0,3,0,0,2,0,0,4] [] [] t13953 = true := by
  decide +kernel
def t13952 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t13952_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,2,0,0,4] [7] [] t13952 = true := by
  decide +kernel
def t6358 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6358_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,2,6,5,4] [] [] t6358 = true := by
  decide +kernel
def t6357 : CertTree := (.dual 10002 [(57,p 0x172d281693972cc52289e3882),(125,p 0x172d281693972cc5227962882),(727,p 0x172d2816939320c51e5962882),(80,p 0x18c61238a1082),(1091,p 0x38a1082),(79,p 0xa1082)] [])
theorem t6357_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,6,2,0,5,4] [] [] t6357 = true := by
  decide +kernel
def t6356 : CertTree := (.conflictDup 4 6 9 11)
theorem t6356_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,0,2,0,5,4] [] [] t6356 = true := by
  decide +kernel
def t6355 : CertTree := (.conflictDup 3 5 9 11)
theorem t6355_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,0,2,0,5,4] [] [] t6355 = true := by
  decide +kernel
def t6354 : CertTree := (.branch false t13966 [(1,t13967),(3,t13968),(5,t13969),(6,t13970),(8,t13971)])
theorem t6354_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,0,2,0,5,4] [] [] t6354 = true := by
  dsimp only [t6354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13966_ok,t13967_ok,t13968_ok,t13969_ok,t13970_ok,t13971_ok]
  decide +kernel
def t6353 : CertTree := (.advance 0 2 t13965)
theorem t6353_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,0,2,0,5,4] [] [] t6353 = true := by
  dsimp only [t6353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13965_ok]
  decide +kernel
def t6352 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6352_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,2,0,5,4] [6] [] t6352 = true := by
  decide +kernel
def t6351 : CertTree := (.branch false t13959 [(1,t13960),(3,t13961),(5,t13962),(6,t13963),(8,t13964)])
theorem t6351_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,2,0,6,4] [] [] t6351 = true := by
  dsimp only [t6351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13959_ok,t13960_ok,t13961_ok,t13962_ok,t13963_ok,t13964_ok]
  decide +kernel
def t6350 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t6350_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,2,6,0,4] [] [] t6350 = true := by
  decide +kernel
def t6349 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t6349_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,6,2,0,0,4] [] [] t6349 = true := by
  decide +kernel
def t6348 : CertTree := (.dual 16 [(2,p 0x2eb96941320e610728d1883122082),(1,p 0xba64a5020e70e1882)] [])
theorem t6348_ok : checkTreeNode 12 85 7 [1,0,5,0,3,6,0,2,0,0,4] [] [] t6348 = true := by
  decide +kernel
def t6347 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t6347_ok : checkTreeNode 12 85 7 [1,0,5,6,3,0,0,2,0,0,4] [] [] t6347 = true := by
  decide +kernel
def t6346 : CertTree := (.dual 10003 [(526,p 0x2eb96941544831468c41852082902),(527,p 0x2eb96941344831468a41852082902),(1052,p 0x174c94a089a318a),(1053,p 0x5294)] [])
theorem t6346_ok : checkTreeNode 12 85 7 [1,6,5,0,3,0,0,2,0,0,4] [] [] t6346 = true := by
  decide +kernel
def t6345 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t6345_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,2,0,0,4] [6] [] t6345 = true := by
  decide +kernel
def t6344 : CertTree := (.branch false t13952 [(2,t13953),(3,t13954),(5,t13955),(6,t13956),(8,t13957),(9,t13958)])
theorem t6344_ok : checkTreeNode 12 85 7 [1,5,0,0,3,0,0,2,0,0,4] [] [] t6344 = true := by
  dsimp only [t6344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13952_ok,t13953_ok,t13954_ok,t13955_ok,t13956_ok,t13957_ok,t13958_ok]
  decide +kernel
def t2373 : CertTree := (.branch false t6352 [(1,t6353),(2,t6354),(3,t6355),(5,t6356),(6,t6357),(8,t6358)])
theorem t2373_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,2,0,5,4] [] [] t2373 = true := by
  dsimp only [t2373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6352_ok,t6353_ok,t6354_ok,t6355_ok,t6356_ok,t6357_ok,t6358_ok]
  decide +kernel
def t2372 : CertTree := (.dual 10002 [(612,p 0x5cb5245a905d324c51a6962882),(204,p 0x5cb5245a9055324c51a6962882),(613,p 0x5cb5245a9044d18c51a38e1882)] [])
theorem t2372_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,2,5,0,4] [] [] t2372 = true := by
  decide +kernel
def t2371 : CertTree := (.dual 10000 [(310,p 0x5d72d2816939324c5226962882),(266,p 0x5d72d2816939324c5225962882),(311,p 0x5d72d2816939320c51e5962882),(55,p 0x5d72d2814939120c51658e1882),(11,p 0x2ea92941120c51638e1882),(78,p 0x2e4a5234631438e1882),(1164,p 0xb52838a1082)] [])
theorem t2371_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,2,0,0,4] [] [] t2371 = true := by
  decide +kernel
def t2370 : CertTree := (.dual 9998 [(714,p 0x5d72d282e51cc24e52269a3082),(1429,p 0x5c94a438a1082),(714,p 0x5294)] [])
theorem t2370_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,2,0,0,4] [] [] t2370 = true := by
  decide +kernel
def t2369 : CertTree := (.dual 9999 [(709,p 0x5d72d282e99062873106962882),(36,p 0x5d72d282689062873106962882),(283,p 0x5d72d282688e62863105962882),(213,p 0xb92948f18c60a1082),(461,p 0x2e4a5218c60a1082),(213,p 0x5a9418c60a1082)] [])
theorem t2369_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,2,0,0,4] [] [] t2369 = true := by
  decide +kernel
def t2368 : CertTree := (.branch false t6345 [(1,t6346),(3,t6347),(5,t6348),(6,t6349),(8,t6350),(9,t6351)])
theorem t2368_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,2,0,0,4] [] [] t2368 = true := by
  dsimp only [t2368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6345_ok,t6346_ok,t6347_ok,t6348_ok,t6349_ok,t6350_ok,t6351_ok]
  decide +kernel
def t2367 : CertTree := (.advance 0 2 t6344)
theorem t2367_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,2,0,0,4] [] [] t2367 = true := by
  dsimp only [t2367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6344_ok]
  decide +kernel
def t2366 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t2366_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,2,0,0,4] [5] [] t2366 = true := by
  decide +kernel
def t716 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905c939889a5922082),(1072,p 0x175cb5245a904c839879a5922082),(357,p 0x2e529418a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t716_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,2,4,0,0] [] [] t716 = true := by
  decide +kernel
def t715 : CertTree := (.dual 10005 [(110,p 0x175d72d2816938b498aa689e3882),(74,p 0x175d72d2816938b498aa679e3882),(111,p 0x175d72d2816938b498aa279e3882),(92,p 0x175d72d2816938b49889e6922082),(129,p 0x175d72d2814938a49879e4922082),(792,p 0x175cb4a47924921882),(128,p 0x2eb94948b10840a1082),(332,p 0xbae525210840a1082),(129,p 0x2e5a9410840a1082),(3609,p 0x5ad6)] [])
theorem t715_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,4,2,0,0,0] [] [] t715 = true := by
  decide +kernel
def t714 : CertTree := (.dual 10001 [(326,p 0x175d72d282e51cc24e52269a3082),(217,p 0x175d72d282641cc20e51a6962882),(653,p 0x175d72d282241cc20e51a58e1882),(326,p 0x5d74c94a038a1082),(326,p 0x5cb52838a1082),(543,p 0x17294a0a1082)] [])
theorem t714_ok : checkTreeNode 12 85 5 [1,0,0,0,4,3,0,2,0,0,0] [] [] t714 = true := by
  decide +kernel
def t713 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t713_ok : checkTreeNode 12 85 5 [1,0,0,4,0,3,0,2,0,0,0] [] [] t713 = true := by
  decide +kernel
def t712 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t712_ok : checkTreeNode 12 85 5 [1,0,4,0,0,3,0,2,0,0,0] [] [] t712 = true := by
  decide +kernel
def t711 : CertTree := (.dual 8 [(1,p 0x175d72d282649cc44d34418820c2),(2,p 0x2e5294),(2,p 0x5ad6)] [])
theorem t711_ok : checkTreeNode 12 85 5 [1,4,0,0,0,3,0,2,0,0,0] [] [] t711 = true := by
  decide +kernel
def t710 : CertTree := (.dual 48 [(2,p 0x2ebae5a505c939889e6962882),(1,p 0x2ebae5a504c839879a5922082),(2,p 0x2ebae5a5044839879a4922082),(3,p 0xbae5a5244739869638e1882),(1,p 0x172d4a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t710_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,2,0,0,0] [4] [] t710 = true := by
  decide +kernel
def t709 : CertTree := (.branch false t2366 [(1,t2367),(2,t2368),(3,t2369),(5,t2370),(6,t2371),(8,t2372),(9,t2373)])
theorem t709_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,2,0,0,4] [] [] t709 = true := by
  dsimp only [t709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2366_ok,t2367_ok,t2368_ok,t2369_ok,t2370_ok,t2371_ok,t2372_ok,t2373_ok]
  decide +kernel
end Pure12L85
