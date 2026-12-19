import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228768 : CertTree := (.conflictDup 3 7 7 10)
theorem t228768_ok : checkTreeNode 11 72 17 [1,6,14,12,3,8,2,16,5,4] [] [] t228768 = true := by
  decide +kernel
def t228767 : CertTree := (.dual 1 [] [])
theorem t228767_ok : checkTreeNode 11 72 17 [1,6,14,12,3,8,2,0,5,4] [16] [] t228767 = true := by
  decide +kernel
def t228766 : CertTree := (.conflictDup 4 6 6 10)
theorem t228766_ok : checkTreeNode 11 72 17 [1,10,14,6,3,16,2,5,8,4] [] [] t228766 = true := by
  decide +kernel
def t228765 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t228765_ok : checkTreeNode 11 72 17 [1,10,14,6,3,0,2,5,8,4] [16] [] t228765 = true := by
  decide +kernel
def t226330 : CertTree := (.branch false t228767 [(7,t228768)])
theorem t226330_ok : checkTreeNode 11 72 16 [1,6,14,12,3,8,2,0,5,4] [] [] t226330 = true := by
  dsimp only [t226330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228767_ok,t228768_ok]
  decide +kernel
def t226329 : CertTree := (.conflictDup 2 4 6 10)
theorem t226329_ok : checkTreeNode 11 72 16 [1,6,12,14,3,8,2,15,5,4] [] [] t226329 = true := by
  decide +kernel
def t226328 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t226328_ok : checkTreeNode 11 72 16 [1,6,12,14,3,8,2,0,5,4] [15] [] t226328 = true := by
  decide +kernel
def t226327 : CertTree := (.branch false t228765 [(5,t228766)])
theorem t226327_ok : checkTreeNode 11 72 16 [1,10,14,6,3,0,2,5,8,4] [] [] t226327 = true := by
  dsimp only [t226327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228765_ok,t228766_ok]
  decide +kernel
def t221463 : CertTree := (.conflictDup 3 6 7 10)
theorem t221463_ok : checkTreeNode 11 72 15 [1,6,0,12,3,8,2,14,5,4] [] [] t221463 = true := by
  decide +kernel
def t221462 : CertTree := (.advance 3 5 t226330)
theorem t221462_ok : checkTreeNode 11 72 15 [1,6,14,12,3,8,2,0,5,4] [] [] t221462 = true := by
  dsimp only [t221462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226330_ok]
  decide +kernel
def t221461 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t221461_ok : checkTreeNode 11 72 15 [1,6,0,12,3,8,2,0,5,4] [14] [] t221461 = true := by
  decide +kernel
def t221460 : CertTree := (.conflictDup 0 3 7 9)
theorem t221460_ok : checkTreeNode 11 72 15 [1,6,12,0,3,8,2,14,5,4] [] [] t221460 = true := by
  decide +kernel
def t221459 : CertTree := (.branch false t226328 [(7,t226329)])
theorem t221459_ok : checkTreeNode 11 72 15 [1,6,12,14,3,8,2,0,5,4] [] [] t221459 = true := by
  dsimp only [t221459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226328_ok,t226329_ok]
  decide +kernel
def t221458 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221458_ok : checkTreeNode 11 72 15 [1,6,12,0,3,8,2,0,5,4] [14] [] t221458 = true := by
  decide +kernel
def t221457 : CertTree := (.conflictDup 3 7 7 10)
theorem t221457_ok : checkTreeNode 11 72 15 [1,6,0,8,3,10,2,14,5,4] [] [] t221457 = true := by
  decide +kernel
def t221456 : CertTree := (.conflictDup 0 3 3 6)
theorem t221456_ok : checkTreeNode 11 72 15 [1,6,14,8,3,10,2,0,5,4] [] [] t221456 = true := by
  decide +kernel
def t221455 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t221455_ok : checkTreeNode 11 72 15 [1,6,0,8,3,10,2,0,5,4] [14] [] t221455 = true := by
  decide +kernel
def t221454 : CertTree := (.conflictDup 4 6 7 10)
theorem t221454_ok : checkTreeNode 11 72 15 [1,10,0,6,3,14,2,5,8,4] [] [] t221454 = true := by
  decide +kernel
def t221453 : CertTree := (.advance 6 9 t226327)
theorem t221453_ok : checkTreeNode 11 72 15 [1,10,14,6,3,0,2,5,8,4] [] [] t221453 = true := by
  dsimp only [t221453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226327_ok]
  decide +kernel
def t221452 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221452_ok : checkTreeNode 11 72 15 [1,10,0,6,3,0,2,5,8,4] [14] [] t221452 = true := by
  decide +kernel
def t221451 : CertTree := (.conflictDup 4 6 7 10)
theorem t221451_ok : checkTreeNode 11 72 15 [1,11,0,5,3,14,2,7,6,4] [] [] t221451 = true := by
  decide +kernel
def t221450 : CertTree := (.conflictDup 2 4 6 10)
theorem t221450_ok : checkTreeNode 11 72 15 [1,11,14,5,3,0,2,7,6,4] [] [] t221450 = true := by
  decide +kernel
def t221449 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221449_ok : checkTreeNode 11 72 15 [1,11,0,5,3,0,2,7,6,4] [14] [] t221449 = true := by
  decide +kernel
def t221448 : CertTree := (.conflictDup 4 7 7 10)
theorem t221448_ok : checkTreeNode 11 72 15 [1,7,5,0,3,14,2,9,6,4] [] [] t221448 = true := by
  decide +kernel
def t221447 : CertTree := (.conflictDup 2 4 7 10)
theorem t221447_ok : checkTreeNode 11 72 15 [1,7,5,14,3,0,2,9,6,4] [] [] t221447 = true := by
  decide +kernel
def t221446 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t221446_ok : checkTreeNode 11 72 15 [1,7,5,0,3,0,2,9,6,4] [14] [] t221446 = true := by
  decide +kernel
def t221445 : CertTree := (.conflictDup 4 6 7 9)
theorem t221445_ok : checkTreeNode 11 72 15 [1,6,5,0,3,14,2,8,9,4] [] [] t221445 = true := by
  decide +kernel
def t221444 : CertTree := (.conflictDup 3 5 7 9)
theorem t221444_ok : checkTreeNode 11 72 15 [1,6,5,14,3,0,2,8,9,4] [] [] t221444 = true := by
  decide +kernel
def t221443 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t221443_ok : checkTreeNode 11 72 15 [1,6,5,0,3,0,2,8,9,4] [14] [] t221443 = true := by
  decide +kernel
def t210218 : CertTree := (.branch false t221461 [(2,t221462),(7,t221463)])
theorem t210218_ok : checkTreeNode 11 72 14 [1,6,0,12,3,8,2,0,5,4] [] [] t210218 = true := by
  dsimp only [t210218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221461_ok,t221462_ok,t221463_ok]
  decide +kernel
def t210217 : CertTree := (.branch false t221458 [(3,t221459),(7,t221460)])
theorem t210217_ok : checkTreeNode 11 72 14 [1,6,12,0,3,8,2,0,5,4] [] [] t210217 = true := by
  dsimp only [t210217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221458_ok,t221459_ok,t221460_ok]
  decide +kernel
def t210216 : CertTree := (.conflictDup 5 7 7 9)
theorem t210216_ok : checkTreeNode 11 72 14 [1,6,0,8,3,13,2,10,5,4] [] [] t210216 = true := by
  decide +kernel
def t210215 : CertTree := (.conflictDup 1 3 7 10)
theorem t210215_ok : checkTreeNode 11 72 14 [1,6,13,8,3,0,2,10,5,4] [] [] t210215 = true := by
  decide +kernel
def t210214 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t210214_ok : checkTreeNode 11 72 14 [1,6,0,8,3,0,2,10,5,4] [13] [] t210214 = true := by
  decide +kernel
def t210213 : CertTree := (.branch false t221455 [(2,t221456),(7,t221457)])
theorem t210213_ok : checkTreeNode 11 72 14 [1,6,0,8,3,10,2,0,5,4] [] [] t210213 = true := by
  dsimp only [t210213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221455_ok,t221456_ok,t221457_ok]
  decide +kernel
def t210212 : CertTree := (.branch false t221452 [(2,t221453),(5,t221454)])
theorem t210212_ok : checkTreeNode 11 72 14 [1,10,0,6,3,0,2,5,8,4] [] [] t210212 = true := by
  dsimp only [t210212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221452_ok,t221453_ok,t221454_ok]
  decide +kernel
def t210211 : CertTree := (.branch false t221449 [(2,t221450),(5,t221451)])
theorem t210211_ok : checkTreeNode 11 72 14 [1,11,0,5,3,0,2,7,6,4] [] [] t210211 = true := by
  dsimp only [t210211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221449_ok,t221450_ok,t221451_ok]
  decide +kernel
def t210210 : CertTree := (.branch false t221446 [(3,t221447),(5,t221448)])
theorem t210210_ok : checkTreeNode 11 72 14 [1,7,5,0,3,0,2,9,6,4] [] [] t210210 = true := by
  dsimp only [t210210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221446_ok,t221447_ok,t221448_ok]
  decide +kernel
def t210209 : CertTree := (.branch false t221443 [(3,t221444),(5,t221445)])
theorem t210209_ok : checkTreeNode 11 72 14 [1,6,5,0,3,0,2,8,9,4] [] [] t210209 = true := by
  dsimp only [t210209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221443_ok,t221444_ok,t221445_ok]
  decide +kernel
def t210208 : CertTree := (.conflictDup 5 7 7 9)
theorem t210208_ok : checkTreeNode 11 72 14 [1,5,0,9,3,13,2,8,7,4] [] [] t210208 = true := by
  decide +kernel
def t210207 : CertTree := (.conflictDup 0 3 7 10)
theorem t210207_ok : checkTreeNode 11 72 14 [1,5,13,9,3,0,2,8,7,4] [] [] t210207 = true := by
  decide +kernel
def t210206 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210206_ok : checkTreeNode 11 72 14 [1,5,0,9,3,0,2,8,7,4] [13] [] t210206 = true := by
  decide +kernel
def t210205 : CertTree := (.conflictDup 3 6 6 10)
theorem t210205_ok : checkTreeNode 11 72 14 [1,5,0,7,3,13,2,9,8,4] [] [] t210205 = true := by
  decide +kernel
def t210204 : CertTree := (.conflictDup 2 5 6 10)
theorem t210204_ok : checkTreeNode 11 72 14 [1,5,13,7,3,0,2,9,8,4] [] [] t210204 = true := by
  decide +kernel
def t210203 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t210203_ok : checkTreeNode 11 72 14 [1,5,0,7,3,0,2,9,8,4] [13] [] t210203 = true := by
  decide +kernel
def t188273 : CertTree := (.conflictDup 4 7 7 10)
theorem t188273_ok : checkTreeNode 11 72 13 [1,6,0,11,3,12,2,8,5,4] [] [] t188273 = true := by
  decide +kernel
def t188272 : CertTree := (.conflictDup 0 3 6 10)
theorem t188272_ok : checkTreeNode 11 72 13 [1,6,12,11,3,0,2,8,5,4] [] [] t188272 = true := by
  decide +kernel
def t188271 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188271_ok : checkTreeNode 11 72 13 [1,6,0,11,3,0,2,8,5,4] [12] [] t188271 = true := by
  decide +kernel
def t188270 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t188270_ok : checkTreeNode 11 72 13 [1,6,0,0,3,8,2,12,5,4] [] [] t188270 = true := by
  decide +kernel
def t188269 : CertTree := (.advance 4 7 t210218)
theorem t188269_ok : checkTreeNode 11 72 13 [1,6,0,12,3,8,2,0,5,4] [] [] t188269 = true := by
  dsimp only [t188269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210218_ok]
  decide +kernel
def t188268 : CertTree := (.advance 4 7 t210217)
theorem t188268_ok : checkTreeNode 11 72 13 [1,6,12,0,3,8,2,0,5,4] [] [] t188268 = true := by
  dsimp only [t188268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210217_ok]
  decide +kernel
def t188267 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t188267_ok : checkTreeNode 11 72 13 [1,6,0,0,3,8,2,0,5,4] [12] [] t188267 = true := by
  decide +kernel
def t188266 : CertTree := (.branch false t210214 [(2,t210215),(5,t210216)])
theorem t188266_ok : checkTreeNode 11 72 13 [1,6,0,8,3,0,2,10,5,4] [] [] t188266 = true := by
  dsimp only [t188266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210214_ok,t210215_ok,t210216_ok]
  decide +kernel
def t188265 : CertTree := (.advance 4 6 t210213)
theorem t188265_ok : checkTreeNode 11 72 13 [1,6,0,8,3,10,2,0,5,4] [] [] t188265 = true := by
  dsimp only [t188265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210213_ok]
  decide +kernel
def t188264 : CertTree := (.conflictDup 2 5 7 10)
theorem t188264_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,2,12,5,4] [] [] t188264 = true := by
  decide +kernel
def t188263 : CertTree := (.conflictDup 0 3 4 7)
theorem t188263_ok : checkTreeNode 11 72 13 [1,6,10,8,3,12,2,0,5,4] [] [] t188263 = true := by
  decide +kernel
def t188262 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188262_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,2,0,5,4] [12] [] t188262 = true := by
  decide +kernel
def t188261 : CertTree := (.advance 7 9 t210212)
theorem t188261_ok : checkTreeNode 11 72 13 [1,10,0,6,3,0,2,5,8,4] [] [] t188261 = true := by
  dsimp only [t188261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210212_ok]
  decide +kernel
def t188260 : CertTree := (.advance 7 9 t210211)
theorem t188260_ok : checkTreeNode 11 72 13 [1,11,0,5,3,0,2,7,6,4] [] [] t188260 = true := by
  dsimp only [t188260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210211_ok]
  decide +kernel
def t188259 : CertTree := (.conflictDup 5 7 8 10)
theorem t188259_ok : checkTreeNode 11 72 13 [1,6,0,5,3,12,2,9,10,4] [] [] t188259 = true := by
  decide +kernel
def t188258 : CertTree := (.conflictDup 1 4 7 10)
theorem t188258_ok : checkTreeNode 11 72 13 [1,6,12,5,3,0,2,9,10,4] [] [] t188258 = true := by
  decide +kernel
def t188257 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t188257_ok : checkTreeNode 11 72 13 [1,6,0,5,3,0,2,9,10,4] [12] [] t188257 = true := by
  decide +kernel
def t188256 : CertTree := (.advance 0 3 t210210)
theorem t188256_ok : checkTreeNode 11 72 13 [1,7,5,0,3,0,2,9,6,4] [] [] t188256 = true := by
  dsimp only [t188256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210210_ok]
  decide +kernel
def t188255 : CertTree := (.advance 8 10 t210209)
theorem t188255_ok : checkTreeNode 11 72 13 [1,6,5,0,3,0,2,8,9,4] [] [] t188255 = true := by
  dsimp only [t188255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210209_ok]
  decide +kernel
def t188254 : CertTree := (.branch false t210206 [(2,t210207),(5,t210208)])
theorem t188254_ok : checkTreeNode 11 72 13 [1,5,0,9,3,0,2,8,7,4] [] [] t188254 = true := by
  dsimp only [t188254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210206_ok,t210207_ok,t210208_ok]
  decide +kernel
def t188253 : CertTree := (.conflictDup 5 7 8 10)
theorem t188253_ok : checkTreeNode 11 72 13 [1,5,0,8,3,12,2,7,10,4] [] [] t188253 = true := by
  decide +kernel
def t188252 : CertTree := (.conflictDup 1 3 7 9)
theorem t188252_ok : checkTreeNode 11 72 13 [1,5,12,8,3,0,2,7,10,4] [] [] t188252 = true := by
  decide +kernel
def t188251 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188251_ok : checkTreeNode 11 72 13 [1,5,0,8,3,0,2,7,10,4] [12] [] t188251 = true := by
  decide +kernel
def t188250 : CertTree := (.branch false t210203 [(2,t210204),(5,t210205)])
theorem t188250_ok : checkTreeNode 11 72 13 [1,5,0,7,3,0,2,9,8,4] [] [] t188250 = true := by
  dsimp only [t188250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210203_ok,t210204_ok,t210205_ok]
  decide +kernel
def t157736 : CertTree := (.conflictDup 1 3 5 7)
theorem t157736_ok : checkTreeNode 11 72 12 [1,7,6,0,3,11,2,10,5,4] [] [] t157736 = true := by
  decide +kernel
def t157735 : CertTree := (.conflictDup 2 4 6 9)
theorem t157735_ok : checkTreeNode 11 72 12 [1,7,6,11,3,0,2,10,5,4] [] [] t157735 = true := by
  decide +kernel
def t157734 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t157734_ok : checkTreeNode 11 72 12 [1,7,6,0,3,0,2,10,5,4] [11] [] t157734 = true := by
  decide +kernel
def t157733 : CertTree := (.conflictDup 5 7 7 9)
theorem t157733_ok : checkTreeNode 11 72 12 [1,6,0,0,3,11,2,8,5,4] [] [] t157733 = true := by
  decide +kernel
def t157732 : CertTree := (.branch false t188271 [(2,t188272),(5,t188273)])
theorem t157732_ok : checkTreeNode 11 72 12 [1,6,0,11,3,0,2,8,5,4] [] [] t157732 = true := by
  dsimp only [t157732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188271_ok,t188272_ok,t188273_ok]
  decide +kernel
def t157731 : CertTree := (.conflictDup 1 3 7 10)
theorem t157731_ok : checkTreeNode 11 72 12 [1,6,11,0,3,0,2,8,5,4] [] [] t157731 = true := by
  decide +kernel
def t157730 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t157730_ok : checkTreeNode 11 72 12 [1,6,0,0,3,0,2,8,5,4] [11] [] t157730 = true := by
  decide +kernel
def t157729 : CertTree := (.branch false t188267 [(2,t188268),(3,t188269),(7,t188270)])
theorem t157729_ok : checkTreeNode 11 72 12 [1,6,0,0,3,8,2,0,5,4] [] [] t157729 = true := by
  dsimp only [t157729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188267_ok,t188268_ok,t188269_ok,t188270_ok]
  decide +kernel
def t157728 : CertTree := (.advance 6 8 t188266)
theorem t157728_ok : checkTreeNode 11 72 12 [1,6,0,8,3,0,2,10,5,4] [] [] t157728 = true := by
  dsimp only [t157728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188266_ok]
  decide +kernel
def t157727 : CertTree := (.advance 5 7 t188265)
theorem t157727_ok : checkTreeNode 11 72 12 [1,6,0,8,3,10,2,0,5,4] [] [] t157727 = true := by
  dsimp only [t157727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188265_ok]
  decide +kernel
def t157726 : CertTree := (.branch false t188262 [(5,t188263),(7,t188264)])
theorem t157726_ok : checkTreeNode 11 72 12 [1,6,10,8,3,0,2,0,5,4] [] [] t157726 = true := by
  dsimp only [t157726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188262_ok,t188263_ok,t188264_ok]
  decide +kernel
def t157725 : CertTree := (.conflictDup 2 4 6 9)
theorem t157725_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,2,11,5,4] [] [] t157725 = true := by
  decide +kernel
def t157724 : CertTree := (.conflictDup 3 5 5 7)
theorem t157724_ok : checkTreeNode 11 72 12 [1,6,8,10,3,11,2,0,5,4] [] [] t157724 = true := by
  decide +kernel
def t157723 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157723_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,2,0,5,4] [11] [] t157723 = true := by
  decide +kernel
def t157722 : CertTree := (.advance 8 10 t188261)
theorem t157722_ok : checkTreeNode 11 72 12 [1,10,0,6,3,0,2,5,8,4] [] [] t157722 = true := by
  dsimp only [t157722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188261_ok]
  decide +kernel
def t157721 : CertTree := (.conflictDup 5 7 7 9)
theorem t157721_ok : checkTreeNode 11 72 12 [1,0,0,5,3,11,2,7,6,4] [] [] t157721 = true := by
  decide +kernel
def t157720 : CertTree := (.conflictDup 2 5 6 10)
theorem t157720_ok : checkTreeNode 11 72 12 [1,0,11,5,3,0,2,7,6,4] [] [] t157720 = true := by
  decide +kernel
def t157719 : CertTree := (.advance 0 2 t188260)
theorem t157719_ok : checkTreeNode 11 72 12 [1,11,0,5,3,0,2,7,6,4] [] [] t157719 = true := by
  dsimp only [t157719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188260_ok]
  decide +kernel
def t157718 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t157718_ok : checkTreeNode 11 72 12 [1,0,0,5,3,0,2,7,6,4] [11] [] t157718 = true := by
  decide +kernel
def t157717 : CertTree := (.conflictDup 5 7 8 10)
theorem t157717_ok : checkTreeNode 11 72 12 [1,6,0,5,3,11,2,10,9,4] [] [] t157717 = true := by
  decide +kernel
def t157716 : CertTree := (.conflictDup 0 4 7 10)
theorem t157716_ok : checkTreeNode 11 72 12 [1,6,11,5,3,0,2,10,9,4] [] [] t157716 = true := by
  decide +kernel
def t157715 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t157715_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,2,10,9,4] [11] [] t157715 = true := by
  decide +kernel
def t157714 : CertTree := (.branch false t188257 [(2,t188258),(5,t188259)])
theorem t157714_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,2,9,10,4] [] [] t157714 = true := by
  dsimp only [t157714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188257_ok,t188258_ok,t188259_ok]
  decide +kernel
def t157713 : CertTree := (.advance 1 3 t188256)
theorem t157713_ok : checkTreeNode 11 72 12 [1,7,5,0,3,0,2,9,6,4] [] [] t157713 = true := by
  dsimp only [t157713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188256_ok]
  decide +kernel
def t157712 : CertTree := (.advance 0 3 t188255)
theorem t157712_ok : checkTreeNode 11 72 12 [1,6,5,0,3,0,2,8,9,4] [] [] t157712 = true := by
  dsimp only [t157712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188255_ok]
  decide +kernel
def t157711 : CertTree := (.advance 3 5 t188254)
theorem t157711_ok : checkTreeNode 11 72 12 [1,5,0,9,3,0,2,8,7,4] [] [] t157711 = true := by
  dsimp only [t157711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188254_ok]
  decide +kernel
def t157710 : CertTree := (.conflictDup 3 5 5 7)
theorem t157710_ok : checkTreeNode 11 72 12 [1,5,0,10,3,11,2,7,8,4] [] [] t157710 = true := by
  decide +kernel
def t157709 : CertTree := (.conflictDup 2 4 6 10)
theorem t157709_ok : checkTreeNode 11 72 12 [1,5,11,10,3,0,2,7,8,4] [] [] t157709 = true := by
  decide +kernel
def t157708 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157708_ok : checkTreeNode 11 72 12 [1,5,0,10,3,0,2,7,8,4] [11] [] t157708 = true := by
  decide +kernel
def t157707 : CertTree := (.branch false t188251 [(2,t188252),(5,t188253)])
theorem t157707_ok : checkTreeNode 11 72 12 [1,5,0,8,3,0,2,7,10,4] [] [] t157707 = true := by
  dsimp only [t157707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188251_ok,t188252_ok,t188253_ok]
  decide +kernel
def t157706 : CertTree := (.advance 8 10 t188250)
theorem t157706_ok : checkTreeNode 11 72 12 [1,5,0,7,3,0,2,9,8,4] [] [] t157706 = true := by
  dsimp only [t157706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188250_ok]
  decide +kernel
def t120765 : CertTree := (.branch false t157734 [(3,t157735),(5,t157736)])
theorem t120765_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,2,10,5,4] [] [] t120765 = true := by
  dsimp only [t120765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157734_ok,t157735_ok,t157736_ok]
  decide +kernel
def t120764 : CertTree := (.conflictDup 1 3 4 6)
theorem t120764_ok : checkTreeNode 11 72 11 [1,7,6,0,3,10,2,0,5,4] [] [] t120764 = true := by
  decide +kernel
def t120763 : CertTree := (.conflictDup 1 3 3 5)
theorem t120763_ok : checkTreeNode 11 72 11 [1,7,6,10,3,0,2,0,5,4] [] [] t120763 = true := by
  decide +kernel
def t120762 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t120762_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,2,0,5,4] [10] [] t120762 = true := by
  decide +kernel
def t120761 : CertTree := (.branch false t157730 [(2,t157731),(3,t157732),(5,t157733)])
theorem t120761_ok : checkTreeNode 11 72 11 [1,6,0,0,3,0,2,8,5,4] [] [] t120761 = true := by
  dsimp only [t120761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157730_ok,t157731_ok,t157732_ok,t157733_ok]
  decide +kernel
def t120760 : CertTree := (.advance 4 6 t157729)
theorem t120760_ok : checkTreeNode 11 72 11 [1,6,0,0,3,8,2,0,5,4] [] [] t120760 = true := by
  dsimp only [t120760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157729_ok]
  decide +kernel
def t120759 : CertTree := (.advance 3 5 t157728)
theorem t120759_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,2,10,5,4] [] [] t120759 = true := by
  dsimp only [t120759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157728_ok]
  decide +kernel
def t120758 : CertTree := (.advance 3 5 t157727)
theorem t120758_ok : checkTreeNode 11 72 11 [1,6,0,8,3,10,2,0,5,4] [] [] t120758 = true := by
  dsimp only [t120758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157727_ok]
  decide +kernel
def t120757 : CertTree := (.advance 3 5 t157726)
theorem t120757_ok : checkTreeNode 11 72 11 [1,6,10,8,3,0,2,0,5,4] [] [] t120757 = true := by
  dsimp only [t120757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157726_ok]
  decide +kernel
def t120756 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t120756_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,2,0,5,4] [10] [] t120756 = true := by
  decide +kernel
def t120755 : CertTree := (.conflictDup 0 3 7 9)
theorem t120755_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,2,10,5,4] [] [] t120755 = true := by
  decide +kernel
def t120754 : CertTree := (.conflictDup 0 3 4 7)
theorem t120754_ok : checkTreeNode 11 72 11 [1,6,8,0,3,10,2,0,5,4] [] [] t120754 = true := by
  decide +kernel
def t120753 : CertTree := (.branch false t157723 [(5,t157724),(7,t157725)])
theorem t120753_ok : checkTreeNode 11 72 11 [1,6,8,10,3,0,2,0,5,4] [] [] t120753 = true := by
  dsimp only [t120753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157723_ok,t157724_ok,t157725_ok]
  decide +kernel
def t120752 : CertTree := (.dual 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] [])
theorem t120752_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,2,0,5,4] [10] [] t120752 = true := by
  decide +kernel
def t120751 : CertTree := (.conflictDup 5 7 8 10)
theorem t120751_ok : checkTreeNode 11 72 11 [1,0,0,6,3,10,2,5,8,4] [] [] t120751 = true := by
  decide +kernel
def t120750 : CertTree := (.conflictDup 2 5 6 10)
theorem t120750_ok : checkTreeNode 11 72 11 [1,0,10,6,3,0,2,5,8,4] [] [] t120750 = true := by
  decide +kernel
def t120749 : CertTree := (.advance 0 2 t157722)
theorem t120749_ok : checkTreeNode 11 72 11 [1,10,0,6,3,0,2,5,8,4] [] [] t120749 = true := by
  dsimp only [t120749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157722_ok]
  decide +kernel
def t120748 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t120748_ok : checkTreeNode 11 72 11 [1,0,0,6,3,0,2,5,8,4] [10] [] t120748 = true := by
  decide +kernel
def t120747 : CertTree := (.conflictDup 1 3 8 10)
theorem t120747_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,2,5,10,4] [] [] t120747 = true := by
  decide +kernel
def t120746 : CertTree := (.conflictDup 0 3 4 7)
theorem t120746_ok : checkTreeNode 11 72 11 [1,8,6,0,3,10,2,5,0,4] [] [] t120746 = true := by
  decide +kernel
def t120745 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120745_ok : checkTreeNode 11 72 11 [1,8,6,10,3,0,2,5,0,4] [] [] t120745 = true := by
  decide +kernel
def t120744 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120744_ok : checkTreeNode 11 72 11 [1,8,6,0,3,0,2,5,0,4] [10] [] t120744 = true := by
  decide +kernel
def t120743 : CertTree := (.branch false t157718 [(1,t157719),(2,t157720),(5,t157721)])
theorem t120743_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,2,7,6,4] [] [] t120743 = true := by
  dsimp only [t120743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157718_ok,t157719_ok,t157720_ok,t157721_ok]
  decide +kernel
def t120742 : CertTree := (.branch false t157715 [(2,t157716),(5,t157717)])
theorem t120742_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,2,10,9,4] [] [] t120742 = true := by
  dsimp only [t120742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157715_ok,t157716_ok,t157717_ok]
  decide +kernel
def t120741 : CertTree := (.conflictDup 4 6 8 10)
theorem t120741_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,2,0,9,4] [] [] t120741 = true := by
  decide +kernel
def t120740 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t120740_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,2,0,9,4] [] [] t120740 = true := by
  decide +kernel
def t120739 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t120739_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,2,0,9,4] [10] [] t120739 = true := by
  decide +kernel
def t120738 : CertTree := (.advance 6 8 t157714)
theorem t120738_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,2,9,10,4] [] [] t120738 = true := by
  dsimp only [t120738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157714_ok]
  decide +kernel
def t120737 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t120737_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,2,9,0,4] [] [] t120737 = true := by
  decide +kernel
def t120736 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120736_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,2,9,0,4] [] [] t120736 = true := by
  decide +kernel
def t120735 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120735_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,2,9,0,4] [10] [] t120735 = true := by
  decide +kernel
def t120734 : CertTree := (.advance 6 8 t157713)
theorem t120734_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,2,9,6,4] [] [] t120734 = true := by
  dsimp only [t120734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157713_ok]
  decide +kernel
def t120733 : CertTree := (.advance 1 3 t157712)
theorem t120733_ok : checkTreeNode 11 72 11 [1,6,5,0,3,0,2,8,9,4] [] [] t120733 = true := by
  dsimp only [t120733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157712_ok]
  decide +kernel
def t120732 : CertTree := (.advance 8 10 t157711)
theorem t120732_ok : checkTreeNode 11 72 11 [1,5,0,9,3,0,2,8,7,4] [] [] t120732 = true := by
  dsimp only [t120732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157711_ok]
  decide +kernel
def t120731 : CertTree := (.conflictDup 2 4 7 9)
theorem t120731_ok : checkTreeNode 11 72 11 [1,5,8,9,3,0,2,10,7,4] [] [] t120731 = true := by
  decide +kernel
def t120730 : CertTree := (.conflictDup 3 5 5 7)
theorem t120730_ok : checkTreeNode 11 72 11 [1,5,8,9,3,10,2,0,7,4] [] [] t120730 = true := by
  decide +kernel
def t120729 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t120729_ok : checkTreeNode 11 72 11 [1,5,8,9,3,0,2,0,7,4] [10] [] t120729 = true := by
  decide +kernel
def t120728 : CertTree := (.conflictDup 5 7 8 10)
theorem t120728_ok : checkTreeNode 11 72 11 [1,5,0,0,3,10,2,7,8,4] [] [] t120728 = true := by
  decide +kernel
def t120727 : CertTree := (.branch false t157708 [(2,t157709),(5,t157710)])
theorem t120727_ok : checkTreeNode 11 72 11 [1,5,0,10,3,0,2,7,8,4] [] [] t120727 = true := by
  dsimp only [t120727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157708_ok,t157709_ok,t157710_ok]
  decide +kernel
def t120726 : CertTree := (.conflictDup 1 3 7 9)
theorem t120726_ok : checkTreeNode 11 72 11 [1,5,10,0,3,0,2,7,8,4] [] [] t120726 = true := by
  decide +kernel
def t120725 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120725_ok : checkTreeNode 11 72 11 [1,5,0,0,3,0,2,7,8,4] [10] [] t120725 = true := by
  decide +kernel
def t120724 : CertTree := (.advance 3 5 t157707)
theorem t120724_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,2,7,10,4] [] [] t120724 = true := by
  dsimp only [t120724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157707_ok]
  decide +kernel
def t120723 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t120723_ok : checkTreeNode 11 72 11 [1,5,0,8,3,10,2,7,0,4] [] [] t120723 = true := by
  decide +kernel
def t120722 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120722_ok : checkTreeNode 11 72 11 [1,5,10,8,3,0,2,7,0,4] [] [] t120722 = true := by
  decide +kernel
def t120721 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120721_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,2,7,0,4] [10] [] t120721 = true := by
  decide +kernel
def t120720 : CertTree := (.conflictDup 0 3 8 10)
theorem t120720_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,2,7,10,4] [] [] t120720 = true := by
  decide +kernel
def t120719 : CertTree := (.conflictDup 1 3 4 6)
theorem t120719_ok : checkTreeNode 11 72 11 [1,5,8,0,3,10,2,7,0,4] [] [] t120719 = true := by
  decide +kernel
def t120718 : CertTree := (.conflictDup 1 3 3 5)
theorem t120718_ok : checkTreeNode 11 72 11 [1,5,8,10,3,0,2,7,0,4] [] [] t120718 = true := by
  decide +kernel
def t120717 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120717_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,2,7,0,4] [10] [] t120717 = true := by
  decide +kernel
def t120716 : CertTree := (.advance 6 8 t157706)
theorem t120716_ok : checkTreeNode 11 72 11 [1,5,0,7,3,0,2,9,8,4] [] [] t120716 = true := by
  dsimp only [t120716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157706_ok]
  decide +kernel
def t82223 : CertTree := (.branch false t120762 [(3,t120763),(5,t120764),(7,t120765)])
theorem t82223_ok : checkTreeNode 11 72 10 [1,7,6,0,3,0,2,0,5,4] [] [] t82223 = true := by
  dsimp only [t82223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120762_ok,t120763_ok,t120764_ok,t120765_ok]
  decide +kernel
def t82222 : CertTree := (.advance 6 8 t120761)
theorem t82222_ok : checkTreeNode 11 72 10 [1,6,0,0,3,0,2,8,5,4] [] [] t82222 = true := by
  dsimp only [t82222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120761_ok]
  decide +kernel
def t82221 : CertTree := (.advance 5 7 t120760)
theorem t82221_ok : checkTreeNode 11 72 10 [1,6,0,0,3,8,2,0,5,4] [] [] t82221 = true := by
  dsimp only [t82221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120760_ok]
  decide +kernel
def t82220 : CertTree := (.branch false t120756 [(2,t120757),(5,t120758),(7,t120759)])
theorem t82220_ok : checkTreeNode 11 72 10 [1,6,0,8,3,0,2,0,5,4] [] [] t82220 = true := by
  dsimp only [t82220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120756_ok,t120757_ok,t120758_ok,t120759_ok]
  decide +kernel
def t82219 : CertTree := (.branch false t120752 [(3,t120753),(5,t120754),(7,t120755)])
theorem t82219_ok : checkTreeNode 11 72 10 [1,6,8,0,3,0,2,0,5,4] [] [] t82219 = true := by
  dsimp only [t82219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120752_ok,t120753_ok,t120754_ok,t120755_ok]
  decide +kernel
def t82218 : CertTree := (.branch false t120748 [(1,t120749),(2,t120750),(5,t120751)])
theorem t82218_ok : checkTreeNode 11 72 10 [1,0,0,6,3,0,2,5,8,4] [] [] t82218 = true := by
  dsimp only [t82218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120748_ok,t120749_ok,t120750_ok,t120751_ok]
  decide +kernel
def t82217 : CertTree := (.branch false t120744 [(3,t120745),(5,t120746),(8,t120747)])
theorem t82217_ok : checkTreeNode 11 72 10 [1,8,6,0,3,0,2,5,0,4] [] [] t82217 = true := by
  dsimp only [t82217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120744_ok,t120745_ok,t120746_ok,t120747_ok]
  decide +kernel
def t82216 : CertTree := (.advance 8 10 t120743)
theorem t82216_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,2,7,6,4] [] [] t82216 = true := by
  dsimp only [t82216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120743_ok]
  decide +kernel
def t82215 : CertTree := (.conflictDup 2 5 7 9)
theorem t82215_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,2,9,6,4] [] [] t82215 = true := by
  decide +kernel
def t82214 : CertTree := (.conflictDup 2 4 4 6)
theorem t82214_ok : checkTreeNode 11 72 10 [1,0,7,5,3,9,2,0,6,4] [] [] t82214 = true := by
  decide +kernel
def t82213 : CertTree := (.conflictDup 0 2 8 10)
theorem t82213_ok : checkTreeNode 11 72 10 [1,9,7,5,3,0,2,0,6,4] [] [] t82213 = true := by
  decide +kernel
def t82212 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82212_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,2,0,6,4] [9] [] t82212 = true := by
  decide +kernel
def t82211 : CertTree := (.branch false t120739 [(2,t120740),(5,t120741),(7,t120742)])
theorem t82211_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,2,0,9,4] [] [] t82211 = true := by
  dsimp only [t82211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120739_ok,t120740_ok,t120741_ok,t120742_ok]
  decide +kernel
def t82210 : CertTree := (.branch false t120735 [(2,t120736),(5,t120737),(8,t120738)])
theorem t82210_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,2,9,0,4] [] [] t82210 = true := by
  dsimp only [t82210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120735_ok,t120736_ok,t120737_ok,t120738_ok]
  decide +kernel
def t82209 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t82209_ok : checkTreeNode 11 72 10 [1,6,0,5,3,9,2,0,0,4] [] [] t82209 = true := by
  decide +kernel
def t82208 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t82208_ok : checkTreeNode 11 72 10 [1,6,9,5,3,0,2,0,0,4] [] [] t82208 = true := by
  decide +kernel
def t82207 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t82207_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,2,0,0,4] [9] [] t82207 = true := by
  decide +kernel
def t82206 : CertTree := (.advance 8 10 t120734)
theorem t82206_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,2,9,6,4] [] [] t82206 = true := by
  dsimp only [t82206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120734_ok]
  decide +kernel
def t82205 : CertTree := (.conflictDup 1 3 4 6)
theorem t82205_ok : checkTreeNode 11 72 10 [1,7,5,0,3,9,2,0,6,4] [] [] t82205 = true := by
  decide +kernel
def t82204 : CertTree := (.conflictDup 1 3 3 5)
theorem t82204_ok : checkTreeNode 11 72 10 [1,7,5,9,3,0,2,0,6,4] [] [] t82204 = true := by
  decide +kernel
def t82203 : CertTree := (.dual 49 [(3,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(1,p 0x2a4a0e3c73142908)] [])
theorem t82203_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,2,0,6,4] [9] [] t82203 = true := by
  decide +kernel
def t82202 : CertTree := (.advance 6 8 t120733)
theorem t82202_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,2,8,9,4] [] [] t82202 = true := by
  dsimp only [t82202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120733_ok]
  decide +kernel
def t82201 : CertTree := (.conflictDup 1 3 5 7)
theorem t82201_ok : checkTreeNode 11 72 10 [1,6,5,0,3,9,2,8,0,4] [] [] t82201 = true := by
  decide +kernel
def t82200 : CertTree := (.conflictDup 0 3 3 5)
theorem t82200_ok : checkTreeNode 11 72 10 [1,6,5,9,3,0,2,8,0,4] [] [] t82200 = true := by
  decide +kernel
def t82199 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t82199_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,2,8,0,4] [9] [] t82199 = true := by
  decide +kernel
def t82198 : CertTree := (.conflictDup 5 7 8 10)
theorem t82198_ok : checkTreeNode 11 72 10 [1,5,0,0,3,9,2,8,7,4] [] [] t82198 = true := by
  decide +kernel
def t82197 : CertTree := (.advance 6 8 t120732)
theorem t82197_ok : checkTreeNode 11 72 10 [1,5,0,9,3,0,2,8,7,4] [] [] t82197 = true := by
  dsimp only [t82197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120732_ok]
  decide +kernel
def t82196 : CertTree := (.conflictDup 0 3 7 9)
theorem t82196_ok : checkTreeNode 11 72 10 [1,5,9,0,3,0,2,8,7,4] [] [] t82196 = true := by
  decide +kernel
def t82195 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82195_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,2,8,7,4] [9] [] t82195 = true := by
  decide +kernel
def t82194 : CertTree := (.conflictDup 6 8 8 10)
theorem t82194_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,2,9,7,4] [] [] t82194 = true := by
  decide +kernel
def t82193 : CertTree := (.conflictDup 5 7 8 10)
theorem t82193_ok : checkTreeNode 11 72 10 [1,5,8,0,3,9,2,0,7,4] [] [] t82193 = true := by
  decide +kernel
def t82192 : CertTree := (.branch false t120729 [(5,t120730),(7,t120731)])
theorem t82192_ok : checkTreeNode 11 72 10 [1,5,8,9,3,0,2,0,7,4] [] [] t82192 = true := by
  dsimp only [t82192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120729_ok,t120730_ok,t120731_ok]
  decide +kernel
def t82191 : CertTree := (.dual 49 [(3,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(1,p 0x2a4a0e3c73142908)] [])
theorem t82191_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,2,0,7,4] [9] [] t82191 = true := by
  decide +kernel
def t82190 : CertTree := (.branch false t120725 [(2,t120726),(3,t120727),(5,t120728)])
theorem t82190_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,2,7,8,4] [] [] t82190 = true := by
  dsimp only [t82190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120725_ok,t120726_ok,t120727_ok,t120728_ok]
  decide +kernel
def t82189 : CertTree := (.branch false t120721 [(2,t120722),(5,t120723),(8,t120724)])
theorem t82189_ok : checkTreeNode 11 72 10 [1,5,0,8,3,0,2,7,0,4] [] [] t82189 = true := by
  dsimp only [t82189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120721_ok,t120722_ok,t120723_ok,t120724_ok]
  decide +kernel
def t82188 : CertTree := (.branch false t120717 [(3,t120718),(5,t120719),(8,t120720)])
theorem t82188_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,2,7,0,4] [] [] t82188 = true := by
  dsimp only [t82188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120717_ok,t120718_ok,t120719_ok,t120720_ok]
  decide +kernel
def t82187 : CertTree := (.advance 3 5 t120716)
theorem t82187_ok : checkTreeNode 11 72 10 [1,5,0,7,3,0,2,9,8,4] [] [] t82187 = true := by
  dsimp only [t82187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120716_ok]
  decide +kernel
def t82186 : CertTree := (.conflictDup 4 6 8 10)
theorem t82186_ok : checkTreeNode 11 72 10 [1,5,0,7,3,9,2,0,8,4] [] [] t82186 = true := by
  decide +kernel
def t82185 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t82185_ok : checkTreeNode 11 72 10 [1,5,9,7,3,0,2,0,8,4] [] [] t82185 = true := by
  decide +kernel
def t82184 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t82184_ok : checkTreeNode 11 72 10 [1,5,0,7,3,0,2,0,8,4] [9] [] t82184 = true := by
  decide +kernel
def t82183 : CertTree := (.conflictDup 0 3 8 10)
theorem t82183_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,2,8,9,4] [] [] t82183 = true := by
  decide +kernel
def t82182 : CertTree := (.conflictDup 1 3 4 6)
theorem t82182_ok : checkTreeNode 11 72 10 [1,5,7,0,3,9,2,8,0,4] [] [] t82182 = true := by
  decide +kernel
def t82181 : CertTree := (.conflictDup 1 3 3 5)
theorem t82181_ok : checkTreeNode 11 72 10 [1,5,7,9,3,0,2,8,0,4] [] [] t82181 = true := by
  decide +kernel
def t82180 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t82180_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,2,8,0,4] [9] [] t82180 = true := by
  decide +kernel
def t48384 : CertTree := (.conflictDup 2 4 7 9)
theorem t48384_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,2,8,5,4] [] [] t48384 = true := by
  decide +kernel
def t48383 : CertTree := (.conflictDup 3 5 5 7)
theorem t48383_ok : checkTreeNode 11 72 9 [1,0,6,7,3,8,2,0,5,4] [] [] t48383 = true := by
  decide +kernel
def t48382 : CertTree := (.conflictDup 0 2 8 10)
theorem t48382_ok : checkTreeNode 11 72 9 [1,8,6,7,3,0,2,0,5,4] [] [] t48382 = true := by
  decide +kernel
def t48381 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48381_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,2,0,5,4] [8] [] t48381 = true := by
  decide +kernel
def t48380 : CertTree := (.advance 8 10 t82223)
theorem t48380_ok : checkTreeNode 11 72 9 [1,7,6,0,3,0,2,0,5,4] [] [] t48380 = true := by
  dsimp only [t48380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82223_ok]
  decide +kernel
def t48379 : CertTree := (.advance 8 10 t82222)
theorem t48379_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,2,8,5,4] [] [] t48379 = true := by
  dsimp only [t48379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82222_ok]
  decide +kernel
def t48378 : CertTree := (.advance 8 10 t82221)
theorem t48378_ok : checkTreeNode 11 72 9 [1,6,0,0,3,8,2,0,5,4] [] [] t48378 = true := by
  dsimp only [t48378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82221_ok]
  decide +kernel
def t48377 : CertTree := (.advance 8 10 t82220)
theorem t48377_ok : checkTreeNode 11 72 9 [1,6,0,8,3,0,2,0,5,4] [] [] t48377 = true := by
  dsimp only [t48377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82220_ok]
  decide +kernel
def t48376 : CertTree := (.advance 8 10 t82219)
theorem t48376_ok : checkTreeNode 11 72 9 [1,6,8,0,3,0,2,0,5,4] [] [] t48376 = true := by
  dsimp only [t48376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82219_ok]
  decide +kernel
def t48375 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x4c841c78e628b1c318818c2)] [])
theorem t48375_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,2,0,5,4] [8] [] t48375 = true := by
  decide +kernel
def t48374 : CertTree := (.advance 3 5 t82218)
theorem t48374_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,2,5,8,4] [] [] t48374 = true := by
  dsimp only [t48374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82218_ok]
  decide +kernel
def t48373 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t48373_ok : checkTreeNode 11 72 9 [1,0,0,6,3,8,2,5,0,4] [] [] t48373 = true := by
  decide +kernel
def t48372 : CertTree := (.dual 10002 [(833,p 0x2a5250292722418a1cc4162882),(834,p 0x15292814938f1cc50e1882)] [])
theorem t48372_ok : checkTreeNode 11 72 9 [1,0,8,6,3,0,2,5,0,4] [] [] t48372 = true := by
  decide +kernel
def t48371 : CertTree := (.conflictDup 0 2 3 5)
theorem t48371_ok : checkTreeNode 11 72 9 [1,8,0,6,3,0,2,5,0,4] [] [] t48371 = true := by
  decide +kernel
def t48370 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48370_ok : checkTreeNode 11 72 9 [1,0,0,6,3,0,2,5,0,4] [8] [] t48370 = true := by
  decide +kernel
def t48369 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t48369_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,2,5,8,4] [] [] t48369 = true := by
  decide +kernel
def t48368 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t48368_ok : checkTreeNode 11 72 9 [1,0,6,0,3,8,2,5,0,4] [] [] t48368 = true := by
  decide +kernel
def t48367 : CertTree := (.dual 10002 [(833,p 0x2a5250292722418a1cc4162882),(834,p 0x15292814938f1cc50e1882)] [])
theorem t48367_ok : checkTreeNode 11 72 9 [1,0,6,8,3,0,2,5,0,4] [] [] t48367 = true := by
  decide +kernel
def t48366 : CertTree := (.advance 0 2 t82217)
theorem t48366_ok : checkTreeNode 11 72 9 [1,8,6,0,3,0,2,5,0,4] [] [] t48366 = true := by
  dsimp only [t48366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82217_ok]
  decide +kernel
def t48365 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t48365_ok : checkTreeNode 11 72 9 [1,0,6,0,3,0,2,5,0,4] [8] [] t48365 = true := by
  decide +kernel
def t48364 : CertTree := (.advance 6 8 t82216)
theorem t48364_ok : checkTreeNode 11 72 9 [1,0,0,5,3,0,2,7,6,4] [] [] t48364 = true := by
  dsimp only [t48364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82216_ok]
  decide +kernel
def t48363 : CertTree := (.branch false t82212 [(1,t82213),(5,t82214),(7,t82215)])
theorem t48363_ok : checkTreeNode 11 72 9 [1,0,7,5,3,0,2,0,6,4] [] [] t48363 = true := by
  dsimp only [t48363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82212_ok,t82213_ok,t82214_ok,t82215_ok]
  decide +kernel
def t48362 : CertTree := (.branch false t82207 [(2,t82208),(5,t82209),(7,t82210),(8,t82211)])
theorem t48362_ok : checkTreeNode 11 72 9 [1,6,0,5,3,0,2,0,0,4] [] [] t48362 = true := by
  dsimp only [t48362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82207_ok,t82208_ok,t82209_ok,t82210_ok,t82211_ok]
  decide +kernel
def t48361 : CertTree := (.branch false t82203 [(3,t82204),(5,t82205),(7,t82206)])
theorem t48361_ok : checkTreeNode 11 72 9 [1,7,5,0,3,0,2,0,6,4] [] [] t48361 = true := by
  dsimp only [t48361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82203_ok,t82204_ok,t82205_ok,t82206_ok]
  decide +kernel
def t48360 : CertTree := (.conflictDup 0 3 8 10)
theorem t48360_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,2,0,8,4] [] [] t48360 = true := by
  decide +kernel
def t48359 : CertTree := (.branch false t82199 [(3,t82200),(5,t82201),(8,t82202)])
theorem t48359_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,2,8,0,4] [] [] t48359 = true := by
  dsimp only [t48359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82199_ok,t82200_ok,t82201_ok,t82202_ok]
  decide +kernel
def t48358 : CertTree := (.conflictDup 1 3 4 6)
theorem t48358_ok : checkTreeNode 11 72 9 [1,6,5,0,3,8,2,0,0,4] [] [] t48358 = true := by
  decide +kernel
def t48357 : CertTree := (.conflictDup 1 3 3 5)
theorem t48357_ok : checkTreeNode 11 72 9 [1,6,5,8,3,0,2,0,0,4] [] [] t48357 = true := by
  decide +kernel
def t48356 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t48356_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,2,0,0,4] [8] [] t48356 = true := by
  decide +kernel
def t48355 : CertTree := (.branch false t82195 [(2,t82196),(3,t82197),(5,t82198)])
theorem t48355_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,2,8,7,4] [] [] t48355 = true := by
  dsimp only [t48355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82195_ok,t82196_ok,t82197_ok,t82198_ok]
  decide +kernel
def t48354 : CertTree := (.conflictDup 4 6 8 10)
theorem t48354_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,2,0,7,4] [] [] t48354 = true := by
  decide +kernel
def t48353 : CertTree := (.conflictDup 3 5 8 10)
theorem t48353_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,2,0,7,4] [] [] t48353 = true := by
  decide +kernel
def t48352 : CertTree := (.branch false t82191 [(3,t82192),(5,t82193),(7,t82194)])
theorem t48352_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,2,0,7,4] [] [] t48352 = true := by
  dsimp only [t48352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82191_ok,t82192_ok,t82193_ok,t82194_ok]
  decide +kernel
def t48351 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x4c841c78e628b1c318818c2)] [])
theorem t48351_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,2,0,7,4] [8] [] t48351 = true := by
  decide +kernel
def t48350 : CertTree := (.advance 6 8 t82190)
theorem t48350_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,2,7,8,4] [] [] t48350 = true := by
  dsimp only [t48350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82190_ok]
  decide +kernel
def t48349 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t48349_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,2,7,0,4] [] [] t48349 = true := by
  decide +kernel
def t48348 : CertTree := (.advance 6 8 t82189)
theorem t48348_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,2,7,0,4] [] [] t48348 = true := by
  dsimp only [t48348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82189_ok]
  decide +kernel
def t48347 : CertTree := (.advance 6 8 t82188)
theorem t48347_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,2,7,0,4] [] [] t48347 = true := by
  dsimp only [t48347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82188_ok]
  decide +kernel
def t48346 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t48346_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,2,7,0,4] [8] [] t48346 = true := by
  decide +kernel
def t48345 : CertTree := (.conflictDup 4 7 8 10)
theorem t48345_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,2,0,8,4] [] [] t48345 = true := by
  decide +kernel
def t48344 : CertTree := (.conflictDup 4 6 6 8)
theorem t48344_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,2,8,0,4] [] [] t48344 = true := by
  decide +kernel
def t48343 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(666,p 0x9a2420e),(2667,p 0x4a52)] [])
theorem t48343_ok : checkTreeNode 11 72 9 [1,5,0,8,3,7,2,0,0,4] [] [] t48343 = true := by
  decide +kernel
def t48342 : CertTree := (.dual 10005 [(385,p 0x555290710830841478e41862083102),(769,p 0x1544841c2908),(2308,p 0x1544841c2108),(769,p 0x5484202108)] [])
theorem t48342_ok : checkTreeNode 11 72 9 [1,5,8,0,3,7,2,0,0,4] [] [] t48342 = true := by
  decide +kernel
def t48341 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t48341_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,2,0,0,4] [8] [] t48341 = true := by
  decide +kernel
def t48340 : CertTree := (.branch false t82184 [(2,t82185),(5,t82186),(7,t82187)])
theorem t48340_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,2,0,8,4] [] [] t48340 = true := by
  dsimp only [t48340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82184_ok,t82185_ok,t82186_ok,t82187_ok]
  decide +kernel
def t48339 : CertTree := (.conflictDup 3 5 6 8)
theorem t48339_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,2,8,0,4] [] [] t48339 = true := by
  decide +kernel
def t48338 : CertTree := (.conflictDup 3 5 5 7)
theorem t48338_ok : checkTreeNode 11 72 9 [1,5,0,7,3,8,2,0,0,4] [] [] t48338 = true := by
  decide +kernel
def t48337 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48337_ok : checkTreeNode 11 72 9 [1,5,8,7,3,0,2,0,0,4] [] [] t48337 = true := by
  decide +kernel
def t48336 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48336_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,2,0,0,4] [8] [] t48336 = true := by
  decide +kernel
def t48335 : CertTree := (.conflictDup 1 3 8 10)
theorem t48335_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,2,0,8,4] [] [] t48335 = true := by
  decide +kernel
def t48334 : CertTree := (.branch false t82180 [(3,t82181),(5,t82182),(8,t82183)])
theorem t48334_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,2,8,0,4] [] [] t48334 = true := by
  dsimp only [t48334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82180_ok,t82181_ok,t82182_ok,t82183_ok]
  decide +kernel
def t48333 : CertTree := (.conflictDup 0 3 4 7)
theorem t48333_ok : checkTreeNode 11 72 9 [1,5,7,0,3,8,2,0,0,4] [] [] t48333 = true := by
  decide +kernel
def t48332 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48332_ok : checkTreeNode 11 72 9 [1,5,7,8,3,0,2,0,0,4] [] [] t48332 = true := by
  decide +kernel
def t48331 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t48331_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,2,0,0,4] [8] [] t48331 = true := by
  decide +kernel
def t24417 : CertTree := (.conflictDup 6 8 8 10)
theorem t24417_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,2,7,5,4] [] [] t24417 = true := by
  decide +kernel
def t24416 : CertTree := (.conflictDup 5 7 8 10)
theorem t24416_ok : checkTreeNode 11 72 8 [1,0,6,0,3,7,2,0,5,4] [] [] t24416 = true := by
  decide +kernel
def t24415 : CertTree := (.branch false t48381 [(1,t48382),(5,t48383),(7,t48384)])
theorem t24415_ok : checkTreeNode 11 72 8 [1,0,6,7,3,0,2,0,5,4] [] [] t24415 = true := by
  dsimp only [t24415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48381_ok,t48382_ok,t48383_ok,t48384_ok]
  decide +kernel
def t24414 : CertTree := (.advance 0 2 t48380)
theorem t24414_ok : checkTreeNode 11 72 8 [1,7,6,0,3,0,2,0,5,4] [] [] t24414 = true := by
  dsimp only [t24414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48380_ok]
  decide +kernel
def t24413 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24413_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,2,0,5,4] [7] [] t24413 = true := by
  decide +kernel
def t24412 : CertTree := (.branch false t48375 [(2,t48376),(3,t48377),(5,t48378),(7,t48379)])
theorem t24412_ok : checkTreeNode 11 72 8 [1,6,0,0,3,0,2,0,5,4] [] [] t24412 = true := by
  dsimp only [t24412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48375_ok,t48376_ok,t48377_ok,t48378_ok,t48379_ok]
  decide +kernel
def t24411 : CertTree := (.branch false t48370 [(1,t48371),(2,t48372),(5,t48373),(8,t48374)])
theorem t24411_ok : checkTreeNode 11 72 8 [1,0,0,6,3,0,2,5,0,4] [] [] t24411 = true := by
  dsimp only [t24411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48370_ok,t48371_ok,t48372_ok,t48373_ok,t48374_ok]
  decide +kernel
def t24410 : CertTree := (.branch false t48365 [(1,t48366),(3,t48367),(5,t48368),(8,t48369)])
theorem t24410_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,2,5,0,4] [] [] t24410 = true := by
  dsimp only [t24410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48365_ok,t48366_ok,t48367_ok,t48368_ok,t48369_ok]
  decide +kernel
def t24409 : CertTree := (.advance 3 5 t48364)
theorem t24409_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,2,7,6,4] [] [] t24409 = true := by
  dsimp only [t24409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48364_ok]
  decide +kernel
def t24408 : CertTree := (.conflictDup 4 6 8 10)
theorem t24408_ok : checkTreeNode 11 72 8 [1,0,0,5,3,7,2,0,6,4] [] [] t24408 = true := by
  decide +kernel
def t24407 : CertTree := (.advance 3 5 t48363)
theorem t24407_ok : checkTreeNode 11 72 8 [1,0,7,5,3,0,2,0,6,4] [] [] t24407 = true := by
  dsimp only [t24407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48363_ok]
  decide +kernel
def t24406 : CertTree := (.conflictDup 0 2 3 5)
theorem t24406_ok : checkTreeNode 11 72 8 [1,7,0,5,3,0,2,0,6,4] [] [] t24406 = true := by
  decide +kernel
def t24405 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t24405_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,2,0,6,4] [7] [] t24405 = true := by
  decide +kernel
def t24404 : CertTree := (.advance 3 5 t48362)
theorem t24404_ok : checkTreeNode 11 72 8 [1,6,0,5,3,0,2,0,0,4] [] [] t24404 = true := by
  dsimp only [t24404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48362_ok]
  decide +kernel
def t24403 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24403_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,2,7,6,4] [] [] t24403 = true := by
  decide +kernel
def t24402 : CertTree := (.conflictDup 4 6 8 10)
theorem t24402_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,2,0,6,4] [] [] t24402 = true := by
  decide +kernel
def t24401 : CertTree := (.conflictDup 3 5 8 10)
theorem t24401_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,2,0,6,4] [] [] t24401 = true := by
  decide +kernel
def t24400 : CertTree := (.advance 0 2 t48361)
theorem t24400_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,2,0,6,4] [] [] t24400 = true := by
  dsimp only [t24400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48361_ok]
  decide +kernel
def t24399 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24399_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,2,0,6,4] [7] [] t24399 = true := by
  decide +kernel
def t24398 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24398_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,2,6,7,4] [] [] t24398 = true := by
  decide +kernel
def t24397 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t24397_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,2,6,0,4] [] [] t24397 = true := by
  decide +kernel
def t24396 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t24396_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,2,6,0,4] [] [] t24396 = true := by
  decide +kernel
def t24395 : CertTree := (.conflictDup 0 2 6 8)
theorem t24395_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,2,6,0,4] [] [] t24395 = true := by
  decide +kernel
def t24394 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t24394_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,2,6,0,4] [7] [] t24394 = true := by
  decide +kernel
def t24393 : CertTree := (.conflictDup 4 7 8 10)
theorem t24393_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,2,0,7,4] [] [] t24393 = true := by
  decide +kernel
def t24392 : CertTree := (.conflictDup 4 6 6 8)
theorem t24392_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,2,7,0,4] [] [] t24392 = true := by
  decide +kernel
def t24391 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t24391_ok : checkTreeNode 11 72 8 [1,0,5,7,3,6,2,0,0,4] [] [] t24391 = true := by
  decide +kernel
def t24390 : CertTree := (.conflictDup 0 2 5 7)
theorem t24390_ok : checkTreeNode 11 72 8 [1,7,5,0,3,6,2,0,0,4] [] [] t24390 = true := by
  decide +kernel
def t24389 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t24389_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,2,0,0,4] [7] [] t24389 = true := by
  decide +kernel
def t24388 : CertTree := (.branch false t48356 [(3,t48357),(5,t48358),(7,t48359),(8,t48360)])
theorem t24388_ok : checkTreeNode 11 72 8 [1,6,5,0,3,0,2,0,0,4] [] [] t24388 = true := by
  dsimp only [t24388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48356_ok,t48357_ok,t48358_ok,t48359_ok,t48360_ok]
  decide +kernel
def t24387 : CertTree := (.branch false t48351 [(2,t48352),(3,t48353),(5,t48354),(7,t48355)])
theorem t24387_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,2,0,7,4] [] [] t24387 = true := by
  dsimp only [t24387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48351_ok,t48352_ok,t48353_ok,t48354_ok,t48355_ok]
  decide +kernel
def t24386 : CertTree := (.branch false t48346 [(2,t48347),(3,t48348),(5,t48349),(8,t48350)])
theorem t24386_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,2,7,0,4] [] [] t24386 = true := by
  dsimp only [t24386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48346_ok,t48347_ok,t48348_ok,t48349_ok,t48350_ok]
  decide +kernel
def t24385 : CertTree := (.branch false t48341 [(2,t48342),(3,t48343),(7,t48344),(8,t48345)])
theorem t24385_ok : checkTreeNode 11 72 8 [1,5,0,0,3,7,2,0,0,4] [] [] t24385 = true := by
  dsimp only [t24385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48341_ok,t48342_ok,t48343_ok,t48344_ok,t48345_ok]
  decide +kernel
def t24384 : CertTree := (.branch false t48336 [(2,t48337),(5,t48338),(7,t48339),(8,t48340)])
theorem t24384_ok : checkTreeNode 11 72 8 [1,5,0,7,3,0,2,0,0,4] [] [] t24384 = true := by
  dsimp only [t24384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48336_ok,t48337_ok,t48338_ok,t48339_ok,t48340_ok]
  decide +kernel
def t24383 : CertTree := (.branch false t48331 [(3,t48332),(5,t48333),(7,t48334),(8,t48335)])
theorem t24383_ok : checkTreeNode 11 72 8 [1,5,7,0,3,0,2,0,0,4] [] [] t24383 = true := by
  dsimp only [t24383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48331_ok,t48332_ok,t48333_ok,t48334_ok,t48335_ok]
  decide +kernel
def t24382 : CertTree := (.dual 20 [(1,p 0x1554a41ca90628f34518828c2),(1,p 0x1554a41c88e628d2c418820c2),(1,p 0x54a42078c628b1c318818c2)] [])
theorem t24382_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,2,0,0,4] [7] [] t24382 = true := by
  decide +kernel
def t9758 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(833,p 0xf1cc51638a1082),(833,p 0x1638a1082)] [])
theorem t9758_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,2,6,5,4] [] [] t9758 = true := by
  decide +kernel
def t9757 : CertTree := (.conflictDup 4 6 8 10)
theorem t9757_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,2,0,5,4] [] [] t9757 = true := by
  decide +kernel
def t9756 : CertTree := (.conflictDup 3 5 8 10)
theorem t9756_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,2,0,5,4] [] [] t9756 = true := by
  decide +kernel
def t9755 : CertTree := (.branch false t24413 [(1,t24414),(3,t24415),(5,t24416),(7,t24417)])
theorem t9755_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,2,0,5,4] [] [] t9755 = true := by
  dsimp only [t9755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24413_ok,t24414_ok,t24415_ok,t24416_ok,t24417_ok]
  decide +kernel
def t9754 : CertTree := (.advance 0 2 t24412)
theorem t9754_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,2,0,5,4] [] [] t9754 = true := by
  dsimp only [t9754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24412_ok]
  decide +kernel
def t9753 : CertTree := (.dual 10000 [(333,p 0xa94839520c51e6962882),(1334,p 0xa92838f1cc51658e1882),(1000,p 0x318c10840a1082)] [])
theorem t9753_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,2,0,5,4] [6] [] t9753 = true := by
  decide +kernel
def t9752 : CertTree := (.dual 10001 [(556,p 0x1120c51658e1882),(1111,p 0xf18c51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t9752_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,2,5,6,4] [] [] t9752 = true := by
  decide +kernel
def t9751 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t9751_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,2,5,0,4] [] [] t9751 = true := by
  decide +kernel
def t9750 : CertTree := (.advance 6 8 t24411)
theorem t9750_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,2,5,0,4] [] [] t9750 = true := by
  dsimp only [t9750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24411_ok]
  decide +kernel
def t9749 : CertTree := (.advance 6 8 t24410)
theorem t9749_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,2,5,0,4] [] [] t9749 = true := by
  dsimp only [t9749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24410_ok]
  decide +kernel
def t9748 : CertTree := (.conflictDup 0 2 6 8)
theorem t9748_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,2,5,0,4] [] [] t9748 = true := by
  decide +kernel
def t9747 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t9747_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,2,5,0,4] [6] [] t9747 = true := by
  decide +kernel
def t9746 : CertTree := (.branch false t24405 [(1,t24406),(2,t24407),(5,t24408),(7,t24409)])
theorem t9746_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,2,0,6,4] [] [] t9746 = true := by
  dsimp only [t9746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24405_ok,t24406_ok,t24407_ok,t24408_ok,t24409_ok]
  decide +kernel
def t9745 : CertTree := (.conflictDup 3 5 6 8)
theorem t9745_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,2,6,0,4] [] [] t9745 = true := by
  decide +kernel
def t9744 : CertTree := (.conflictDup 3 5 5 7)
theorem t9744_ok : checkTreeNode 11 72 7 [1,0,0,5,3,6,2,0,0,4] [] [] t9744 = true := by
  decide +kernel
def t9743 : CertTree := (.dual 8 [(1,p 0x555290722418a1cc4162882)] [])
theorem t9743_ok : checkTreeNode 11 72 7 [1,0,6,5,3,0,2,0,0,4] [] [] t9743 = true := by
  decide +kernel
def t9742 : CertTree := (.advance 0 2 t24404)
theorem t9742_ok : checkTreeNode 11 72 7 [1,6,0,5,3,0,2,0,0,4] [] [] t9742 = true := by
  dsimp only [t9742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24404_ok]
  decide +kernel
def t9741 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t9741_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,2,0,0,4] [6] [] t9741 = true := by
  decide +kernel
def t9740 : CertTree := (.branch false t24399 [(1,t24400),(3,t24401),(5,t24402),(7,t24403)])
theorem t9740_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,2,0,6,4] [] [] t9740 = true := by
  dsimp only [t9740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24399_ok,t24400_ok,t24401_ok,t24402_ok,t24403_ok]
  decide +kernel
def t9739 : CertTree := (.branch false t24394 [(1,t24395),(3,t24396),(5,t24397),(8,t24398)])
theorem t9739_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,2,6,0,4] [] [] t9739 = true := by
  dsimp only [t9739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24394_ok,t24395_ok,t24396_ok,t24397_ok,t24398_ok]
  decide +kernel
def t9738 : CertTree := (.branch false t24389 [(1,t24390),(3,t24391),(7,t24392),(8,t24393)])
theorem t9738_ok : checkTreeNode 11 72 7 [1,0,5,0,3,6,2,0,0,4] [] [] t9738 = true := by
  dsimp only [t9738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24389_ok,t24390_ok,t24391_ok,t24392_ok,t24393_ok]
  decide +kernel
def t9737 : CertTree := (.dual 8 [(1,p 0x555290722418a1cc4162882)] [])
theorem t9737_ok : checkTreeNode 11 72 7 [1,0,5,6,3,0,2,0,0,4] [] [] t9737 = true := by
  decide +kernel
def t9736 : CertTree := (.advance 0 2 t24388)
theorem t9736_ok : checkTreeNode 11 72 7 [1,6,5,0,3,0,2,0,0,4] [] [] t9736 = true := by
  dsimp only [t9736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24388_ok]
  decide +kernel
def t9735 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t9735_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,2,0,0,4] [6] [] t9735 = true := by
  decide +kernel
def t9734 : CertTree := (.branch false t24382 [(2,t24383),(3,t24384),(5,t24385),(7,t24386),(8,t24387)])
theorem t9734_ok : checkTreeNode 11 72 7 [1,5,0,0,3,0,2,0,0,4] [] [] t9734 = true := by
  dsimp only [t9734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24382_ok,t24383_ok,t24384_ok,t24385_ok,t24386_ok,t24387_ok]
  decide +kernel
def t3020 : CertTree := (.branch false t9753 [(1,t9754),(2,t9755),(3,t9756),(5,t9757),(7,t9758)])
theorem t3020_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,0,5,4] [] [] t3020 = true := by
  dsimp only [t3020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9753_ok,t9754_ok,t9755_ok,t9756_ok,t9757_ok,t9758_ok]
  decide +kernel
def t3019 : CertTree := (.branch false t9747 [(1,t9748),(2,t9749),(3,t9750),(5,t9751),(8,t9752)])
theorem t3019_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,5,0,4] [] [] t3019 = true := by
  dsimp only [t3019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9747_ok,t9748_ok,t9749_ok,t9750_ok,t9751_ok,t9752_ok]
  decide +kernel
def t3018 : CertTree := (.dual 10001 [(625,p 0x1554a41c520c29052279a3082),(313,p 0x1521081638a1082),(1562,p 0x54842038a1082)] [])
theorem t3018_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,2,0,0,4] [] [] t3018 = true := by
  decide +kernel
def t3017 : CertTree := (.branch false t9741 [(1,t9742),(2,t9743),(5,t9744),(7,t9745),(8,t9746)])
theorem t3017_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,2,0,0,4] [] [] t3017 = true := by
  dsimp only [t3017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9741_ok,t9742_ok,t9743_ok,t9744_ok,t9745_ok,t9746_ok]
  decide +kernel
def t3016 : CertTree := (.branch false t9735 [(1,t9736),(3,t9737),(5,t9738),(7,t9739),(8,t9740)])
theorem t3016_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,2,0,0,4] [] [] t3016 = true := by
  dsimp only [t3016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9735_ok,t9736_ok,t9737_ok,t9738_ok,t9739_ok,t9740_ok]
  decide +kernel
def t3015 : CertTree := (.advance 0 2 t9734)
theorem t3015_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,2,0,0,4] [] [] t3015 = true := by
  dsimp only [t3015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9734_ok]
  decide +kernel
def t3014 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t3014_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,0,0,4] [5] [] t3014 = true := by
  decide +kernel
def t645 : CertTree := (.conflictDup 0 2 5 7)
theorem t645_ok : checkTreeNode 11 72 5 [1,4,0,0,0,3,2,0,0,0] [] [] t645 = true := by
  decide +kernel
def t644 : CertTree := (.dual 30 [(1,p 0xaaaa94838a41889e6962882),(2,p 0xaaaa94838841879a5922082),(2,p 0x1554a42069638e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t644_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,2,0,0,0] [4] [] t644 = true := by
  decide +kernel
def t643 : CertTree := (.branch false t3014 [(1,t3015),(2,t3016),(3,t3017),(5,t3018),(7,t3019),(8,t3020)])
theorem t643_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,2,0,0,4] [] [] t643 = true := by
  dsimp only [t643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3014_ok,t3015_ok,t3016_ok,t3017_ok,t3018_ok,t3019_ok,t3020_ok]
  decide +kernel
end Pure11L72
