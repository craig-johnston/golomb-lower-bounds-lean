import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t150390 : CertTree := (.conflictDup 0 3 8 10)
theorem t150390_ok : checkTreeNode 11 72 12 [1,2,11,4,9,7,5,10,8,6] [] [] t150390 = true := by
  decide +kernel
def t150389 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t150389_ok : checkTreeNode 11 72 12 [1,2,0,4,9,7,5,10,8,6] [11] [] t150389 = true := by
  decide +kernel
def t150388 : CertTree := (.conflictDup 4 6 7 9)
theorem t150388_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,5,9,8,7] [] [] t150388 = true := by
  decide +kernel
def t150387 : CertTree := (.conflictDup 2 4 8 10)
theorem t150387_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,5,9,8,7] [] [] t150387 = true := by
  decide +kernel
def t150386 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150386_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,5,9,8,7] [11] [] t150386 = true := by
  decide +kernel
def t150385 : CertTree := (.conflictDup 5 7 8 10)
theorem t150385_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,5,8,9,7] [] [] t150385 = true := by
  decide +kernel
def t150384 : CertTree := (.conflictDup 0 5 7 10)
theorem t150384_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,5,8,9,7] [] [] t150384 = true := by
  decide +kernel
def t150383 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150383_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,5,8,9,7] [11] [] t150383 = true := by
  decide +kernel
def t111320 : CertTree := (.conflictDup 3 6 7 10)
theorem t111320_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,5,9,7,6] [] [] t111320 = true := by
  decide +kernel
def t111319 : CertTree := (.conflictDup 0 3 8 10)
theorem t111319_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,5,9,7,6] [] [] t111319 = true := by
  decide +kernel
def t111318 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111318_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,5,9,7,6] [10] [] t111318 = true := by
  decide +kernel
def t111317 : CertTree := (.conflictDup 4 6 7 9)
theorem t111317_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,5,10,7,6] [] [] t111317 = true := by
  decide +kernel
def t111316 : CertTree := (.conflictDup 0 3 8 10)
theorem t111316_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,5,0,7,6] [] [] t111316 = true := by
  decide +kernel
def t111315 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111315_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,5,0,7,6] [10] [] t111315 = true := by
  decide +kernel
def t111314 : CertTree := (.conflictDup 5 7 7 9)
theorem t111314_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,5,7,8,6] [] [] t111314 = true := by
  decide +kernel
def t111313 : CertTree := (.conflictDup 2 4 8 10)
theorem t111313_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,5,7,8,6] [] [] t111313 = true := by
  decide +kernel
def t111312 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111312_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,5,7,8,6] [10] [] t111312 = true := by
  decide +kernel
def t111311 : CertTree := (.conflictDup 3 6 7 10)
theorem t111311_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,5,7,9,6] [] [] t111311 = true := by
  decide +kernel
def t111310 : CertTree := (.conflictDup 1 4 7 9)
theorem t111310_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,5,7,9,6] [] [] t111310 = true := by
  decide +kernel
def t111309 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111309_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,5,7,9,6] [10] [] t111309 = true := by
  decide +kernel
def t111308 : CertTree := (.branch false t150389 [(2,t150390)])
theorem t111308_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,5,10,8,6] [] [] t111308 = true := by
  dsimp only [t111308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150389_ok,t150390_ok]
  decide +kernel
def t111307 : CertTree := (.conflictDup 2 4 8 10)
theorem t111307_ok : checkTreeNode 11 72 11 [1,2,10,4,9,7,5,0,8,6] [] [] t111307 = true := by
  decide +kernel
def t111306 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111306_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,5,0,8,6] [10] [] t111306 = true := by
  decide +kernel
def t111305 : CertTree := (.conflictDup 4 6 7 9)
theorem t111305_ok : checkTreeNode 11 72 11 [1,2,0,4,10,7,5,8,9,6] [] [] t111305 = true := by
  decide +kernel
def t111304 : CertTree := (.conflictDup 0 4 7 9)
theorem t111304_ok : checkTreeNode 11 72 11 [1,2,10,4,0,7,5,8,9,6] [] [] t111304 = true := by
  decide +kernel
def t111303 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111303_ok : checkTreeNode 11 72 11 [1,2,0,4,0,7,5,8,9,6] [10] [] t111303 = true := by
  decide +kernel
def t111302 : CertTree := (.conflictDup 5 7 8 10)
theorem t111302_ok : checkTreeNode 11 72 11 [1,2,0,4,7,10,5,8,9,6] [] [] t111302 = true := by
  decide +kernel
def t111301 : CertTree := (.conflictDup 1 5 7 10)
theorem t111301_ok : checkTreeNode 11 72 11 [1,2,10,4,7,0,5,8,9,6] [] [] t111301 = true := by
  decide +kernel
def t111300 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111300_ok : checkTreeNode 11 72 11 [1,2,0,4,7,0,5,8,9,6] [10] [] t111300 = true := by
  decide +kernel
def t111299 : CertTree := (.conflictDup 4 6 8 10)
theorem t111299_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,5,8,10,6] [] [] t111299 = true := by
  decide +kernel
def t111298 : CertTree := (.conflictDup 0 3 6 8)
theorem t111298_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,5,8,0,6] [] [] t111298 = true := by
  decide +kernel
def t111297 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111297_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,5,8,0,6] [10] [] t111297 = true := by
  decide +kernel
def t111296 : CertTree := (.conflictDup 3 6 7 9)
theorem t111296_ok : checkTreeNode 11 72 11 [1,2,0,4,7,8,5,9,10,6] [] [] t111296 = true := by
  decide +kernel
def t111295 : CertTree := (.conflictDup 2 4 6 8)
theorem t111295_ok : checkTreeNode 11 72 11 [1,2,10,4,7,8,5,9,0,6] [] [] t111295 = true := by
  decide +kernel
def t111294 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111294_ok : checkTreeNode 11 72 11 [1,2,0,4,7,8,5,9,0,6] [10] [] t111294 = true := by
  decide +kernel
def t111293 : CertTree := (.conflictDup 3 6 7 10)
theorem t111293_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,5,9,6,7] [] [] t111293 = true := by
  decide +kernel
def t111292 : CertTree := (.conflictDup 0 3 8 10)
theorem t111292_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,5,9,6,7] [] [] t111292 = true := by
  decide +kernel
def t111291 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111291_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,5,9,6,7] [10] [] t111291 = true := by
  decide +kernel
def t111290 : CertTree := (.conflictDup 3 6 6 9)
theorem t111290_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,5,10,6,7] [] [] t111290 = true := by
  decide +kernel
def t111289 : CertTree := (.conflictDup 0 3 8 10)
theorem t111289_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,5,0,6,7] [] [] t111289 = true := by
  decide +kernel
def t111288 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111288_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,5,0,6,7] [10] [] t111288 = true := by
  decide +kernel
def t111287 : CertTree := (.conflictDup 4 6 7 9)
theorem t111287_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,5,10,6,8] [] [] t111287 = true := by
  decide +kernel
def t111286 : CertTree := (.conflictDup 2 4 8 10)
theorem t111286_ok : checkTreeNode 11 72 11 [1,2,10,4,9,7,5,0,6,8] [] [] t111286 = true := by
  decide +kernel
def t111285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111285_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,5,0,6,8] [10] [] t111285 = true := by
  decide +kernel
def t111284 : CertTree := (.conflictDup 5 7 8 10)
theorem t111284_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,5,6,8,7] [] [] t111284 = true := by
  decide +kernel
def t111283 : CertTree := (.conflictDup 2 4 7 9)
theorem t111283_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,5,6,8,7] [] [] t111283 = true := by
  decide +kernel
def t111282 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111282_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,5,6,8,7] [10] [] t111282 = true := by
  decide +kernel
def t111281 : CertTree := (.conflictDup 3 6 7 10)
theorem t111281_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,5,6,9,7] [] [] t111281 = true := by
  decide +kernel
def t111280 : CertTree := (.conflictDup 1 4 8 10)
theorem t111280_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,5,6,9,7] [] [] t111280 = true := by
  decide +kernel
def t111279 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111279_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,5,6,9,7] [10] [] t111279 = true := by
  decide +kernel
def t111278 : CertTree := (.conflictDup 3 6 7 10)
theorem t111278_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,5,6,9,7] [] [] t111278 = true := by
  decide +kernel
def t111277 : CertTree := (.conflictDup 1 4 8 10)
theorem t111277_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,5,6,9,7] [] [] t111277 = true := by
  decide +kernel
def t111276 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111276_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,5,6,9,7] [10] [] t111276 = true := by
  decide +kernel
def t111275 : CertTree := (.conflictDup 3 5 6 8)
theorem t111275_ok : checkTreeNode 11 72 11 [1,2,0,4,10,6,5,9,8,7] [] [] t111275 = true := by
  decide +kernel
def t111274 : CertTree := (.conflictDup 0 4 7 9)
theorem t111274_ok : checkTreeNode 11 72 11 [1,2,10,4,0,6,5,9,8,7] [] [] t111274 = true := by
  decide +kernel
def t111273 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111273_ok : checkTreeNode 11 72 11 [1,2,0,4,0,6,5,9,8,7] [10] [] t111273 = true := by
  decide +kernel
def t111272 : CertTree := (.conflictDup 4 6 8 10)
theorem t111272_ok : checkTreeNode 11 72 11 [1,2,0,4,10,6,5,8,9,7] [] [] t111272 = true := by
  decide +kernel
def t111271 : CertTree := (.conflictDup 1 4 8 10)
theorem t111271_ok : checkTreeNode 11 72 11 [1,2,10,4,0,6,5,8,9,7] [] [] t111271 = true := by
  decide +kernel
def t111270 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111270_ok : checkTreeNode 11 72 11 [1,2,0,4,0,6,5,8,9,7] [10] [] t111270 = true := by
  decide +kernel
def t111269 : CertTree := (.conflictDup 4 7 7 9)
theorem t111269_ok : checkTreeNode 11 72 11 [1,2,0,4,8,6,5,10,9,7] [] [] t111269 = true := by
  decide +kernel
def t111268 : CertTree := (.conflictDup 1 4 8 10)
theorem t111268_ok : checkTreeNode 11 72 11 [1,2,10,4,8,6,5,0,9,7] [] [] t111268 = true := by
  decide +kernel
def t111267 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111267_ok : checkTreeNode 11 72 11 [1,2,0,4,8,6,5,0,9,7] [10] [] t111267 = true := by
  decide +kernel
def t111266 : CertTree := (.branch false t150386 [(2,t150387),(5,t150388)])
theorem t111266_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,5,9,8,7] [] [] t111266 = true := by
  dsimp only [t111266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150386_ok,t150387_ok,t150388_ok]
  decide +kernel
def t111265 : CertTree := (.branch false t150383 [(2,t150384),(5,t150385)])
theorem t111265_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,5,8,9,7] [] [] t111265 = true := by
  dsimp only [t111265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150383_ok,t150384_ok,t150385_ok]
  decide +kernel
def t71585 : CertTree := (.branch false t111318 [(2,t111319),(5,t111320)])
theorem t71585_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,5,9,7,6] [] [] t71585 = true := by
  dsimp only [t71585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111318_ok,t111319_ok,t111320_ok]
  decide +kernel
def t71584 : CertTree := (.branch false t111315 [(2,t111316),(7,t111317)])
theorem t71584_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,5,0,7,6] [] [] t71584 = true := by
  dsimp only [t71584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111315_ok,t111316_ok,t111317_ok]
  decide +kernel
def t71583 : CertTree := (.conflictDup 2 4 8 10)
theorem t71583_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,5,0,7,6] [] [] t71583 = true := by
  decide +kernel
def t71582 : CertTree := (.dual 10003 [(714,p 0x2a520e44831439882c518818c2),(715,p 0x2a520e3c731439882c518818c2)] [])
theorem t71582_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,5,0,7,6] [9] [] t71582 = true := by
  decide +kernel
def t71581 : CertTree := (.conflictDup 5 7 8 10)
theorem t71581_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,5,7,8,6] [] [] t71581 = true := by
  decide +kernel
def t71580 : CertTree := (.branch false t111312 [(2,t111313),(5,t111314)])
theorem t71580_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,5,7,8,6] [] [] t71580 = true := by
  dsimp only [t71580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111312_ok,t111313_ok,t111314_ok]
  decide +kernel
def t71579 : CertTree := (.conflictDup 1 4 7 9)
theorem t71579_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,5,7,8,6] [] [] t71579 = true := by
  decide +kernel
def t71578 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71578_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,5,7,8,6] [9] [] t71578 = true := by
  decide +kernel
def t71577 : CertTree := (.branch false t111309 [(2,t111310),(4,t111311)])
theorem t71577_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,5,7,9,6] [] [] t71577 = true := by
  dsimp only [t71577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111309_ok,t111310_ok,t111311_ok]
  decide +kernel
def t71576 : CertTree := (.conflictDup 3 5 5 7)
theorem t71576_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,5,7,0,6] [] [] t71576 = true := by
  decide +kernel
def t71575 : CertTree := (.conflictDup 0 3 6 8)
theorem t71575_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,5,7,0,6] [] [] t71575 = true := by
  decide +kernel
def t71574 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71574_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,5,7,0,6] [9] [] t71574 = true := by
  decide +kernel
def t71573 : CertTree := (.conflictDup 6 8 8 10)
theorem t71573_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,5,9,8,6] [] [] t71573 = true := by
  decide +kernel
def t71572 : CertTree := (.branch false t111306 [(2,t111307),(7,t111308)])
theorem t71572_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,5,0,8,6] [] [] t71572 = true := by
  dsimp only [t71572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111306_ok,t111307_ok,t111308_ok]
  decide +kernel
def t71571 : CertTree := (.conflictDup 0 3 5 7)
theorem t71571_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,5,0,8,6] [] [] t71571 = true := by
  decide +kernel
def t71570 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71570_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,5,0,8,6] [9] [] t71570 = true := by
  decide +kernel
def t71569 : CertTree := (.branch false t111303 [(2,t111304),(4,t111305)])
theorem t71569_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,5,8,9,6] [] [] t71569 = true := by
  dsimp only [t71569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111303_ok,t111304_ok,t111305_ok]
  decide +kernel
def t71568 : CertTree := (.conflictDup 3 5 6 8)
theorem t71568_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,5,8,0,6] [] [] t71568 = true := by
  decide +kernel
def t71567 : CertTree := (.conflictDup 2 4 6 8)
theorem t71567_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,5,8,0,6] [] [] t71567 = true := by
  decide +kernel
def t71566 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71566_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,5,8,0,6] [9] [] t71566 = true := by
  decide +kernel
def t71565 : CertTree := (.conflictDup 6 8 8 10)
theorem t71565_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,5,9,8,6] [] [] t71565 = true := by
  decide +kernel
def t71564 : CertTree := (.conflictDup 5 7 8 10)
theorem t71564_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,5,0,8,6] [] [] t71564 = true := by
  decide +kernel
def t71563 : CertTree := (.conflictDup 1 3 3 5)
theorem t71563_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,5,0,8,6] [] [] t71563 = true := by
  decide +kernel
def t71562 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t71562_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,5,0,8,6] [9] [] t71562 = true := by
  decide +kernel
def t71561 : CertTree := (.branch false t111300 [(2,t111301),(5,t111302)])
theorem t71561_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,5,8,9,6] [] [] t71561 = true := by
  dsimp only [t71561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111300_ok,t111301_ok,t111302_ok]
  decide +kernel
def t71560 : CertTree := (.branch false t111297 [(2,t111298),(8,t111299)])
theorem t71560_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,5,8,0,6] [] [] t71560 = true := by
  dsimp only [t71560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111297_ok,t111298_ok,t111299_ok]
  decide +kernel
def t71559 : CertTree := (.conflictDup 2 4 6 8)
theorem t71559_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,5,8,0,6] [] [] t71559 = true := by
  decide +kernel
def t71558 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71558_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,5,8,0,6] [9] [] t71558 = true := by
  decide +kernel
def t71557 : CertTree := (.conflictDup 4 6 8 10)
theorem t71557_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,5,0,9,6] [] [] t71557 = true := by
  decide +kernel
def t71556 : CertTree := (.branch false t111294 [(2,t111295),(8,t111296)])
theorem t71556_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,5,9,0,6] [] [] t71556 = true := by
  dsimp only [t71556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111294_ok,t111295_ok,t111296_ok]
  decide +kernel
def t71555 : CertTree := (.conflictDup 2 4 5 7)
theorem t71555_ok : checkTreeNode 11 72 10 [1,2,9,4,7,8,5,0,0,6] [] [] t71555 = true := by
  decide +kernel
def t71554 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71554_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,5,0,0,6] [9] [] t71554 = true := by
  decide +kernel
def t71553 : CertTree := (.branch false t111291 [(2,t111292),(5,t111293)])
theorem t71553_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,5,9,6,7] [] [] t71553 = true := by
  dsimp only [t71553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111291_ok,t111292_ok,t111293_ok]
  decide +kernel
def t71552 : CertTree := (.branch false t111288 [(2,t111289),(7,t111290)])
theorem t71552_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,5,0,6,7] [] [] t71552 = true := by
  dsimp only [t71552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111288_ok,t111289_ok,t111290_ok]
  decide +kernel
def t71551 : CertTree := (.conflictDup 2 4 8 10)
theorem t71551_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,5,0,6,7] [] [] t71551 = true := by
  decide +kernel
def t71550 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t71550_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,5,0,6,7] [9] [] t71550 = true := by
  decide +kernel
def t71549 : CertTree := (.conflictDup 5 7 8 10)
theorem t71549_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,5,7,6,8] [] [] t71549 = true := by
  decide +kernel
def t71548 : CertTree := (.conflictDup 3 5 7 9)
theorem t71548_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,5,7,6,8] [] [] t71548 = true := by
  decide +kernel
def t71547 : CertTree := (.conflictDup 2 4 7 9)
theorem t71547_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,5,7,6,8] [] [] t71547 = true := by
  decide +kernel
def t71546 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71546_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,5,7,6,8] [9] [] t71546 = true := by
  decide +kernel
def t71545 : CertTree := (.conflictDup 6 8 8 10)
theorem t71545_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,5,9,6,8] [] [] t71545 = true := by
  decide +kernel
def t71544 : CertTree := (.branch false t111285 [(2,t111286),(7,t111287)])
theorem t71544_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,5,0,6,8] [] [] t71544 = true := by
  dsimp only [t71544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111285_ok,t111286_ok,t111287_ok]
  decide +kernel
def t71543 : CertTree := (.conflictDup 0 3 5 7)
theorem t71543_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,5,0,6,8] [] [] t71543 = true := by
  decide +kernel
def t71542 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71542_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,5,0,6,8] [9] [] t71542 = true := by
  decide +kernel
def t71541 : CertTree := (.conflictDup 6 8 8 10)
theorem t71541_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,5,9,6,8] [] [] t71541 = true := by
  decide +kernel
def t71540 : CertTree := (.conflictDup 5 7 8 10)
theorem t71540_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,5,0,6,8] [] [] t71540 = true := by
  decide +kernel
def t71539 : CertTree := (.conflictDup 1 3 3 5)
theorem t71539_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,5,0,6,8] [] [] t71539 = true := by
  decide +kernel
def t71538 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t71538_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,5,0,6,8] [9] [] t71538 = true := by
  decide +kernel
def t71537 : CertTree := (.conflictDup 5 7 7 9)
theorem t71537_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,5,6,8,7] [] [] t71537 = true := by
  decide +kernel
def t71536 : CertTree := (.branch false t111282 [(2,t111283),(5,t111284)])
theorem t71536_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,5,6,8,7] [] [] t71536 = true := by
  dsimp only [t71536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111282_ok,t111283_ok,t111284_ok]
  decide +kernel
def t71535 : CertTree := (.conflictDup 1 4 8 10)
theorem t71535_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,5,6,8,7] [] [] t71535 = true := by
  decide +kernel
def t71534 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71534_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,5,6,8,7] [9] [] t71534 = true := by
  decide +kernel
def t71533 : CertTree := (.branch false t111279 [(2,t111280),(4,t111281)])
theorem t71533_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,5,6,9,7] [] [] t71533 = true := by
  dsimp only [t71533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111279_ok,t111280_ok,t111281_ok]
  decide +kernel
def t71532 : CertTree := (.conflictDup 3 5 5 7)
theorem t71532_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,5,6,0,7] [] [] t71532 = true := by
  decide +kernel
def t71531 : CertTree := (.conflictDup 1 3 6 8)
theorem t71531_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,5,6,0,7] [] [] t71531 = true := by
  decide +kernel
def t71530 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71530_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,5,6,0,7] [9] [] t71530 = true := by
  decide +kernel
def t71529 : CertTree := (.branch false t111276 [(2,t111277),(5,t111278)])
theorem t71529_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,5,6,9,7] [] [] t71529 = true := by
  dsimp only [t71529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111276_ok,t111277_ok,t111278_ok]
  decide +kernel
def t71528 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t71528_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,5,6,0,7] [] [] t71528 = true := by
  decide +kernel
def t71527 : CertTree := (.conflictDup 1 3 6 8)
theorem t71527_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,5,6,0,7] [] [] t71527 = true := by
  decide +kernel
def t71526 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71526_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,5,6,0,7] [9] [] t71526 = true := by
  decide +kernel
def t71525 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t71525_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,5,6,7,8] [] [] t71525 = true := by
  decide +kernel
def t71524 : CertTree := (.conflictDup 3 5 7 9)
theorem t71524_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,5,6,7,8] [] [] t71524 = true := by
  decide +kernel
def t71523 : CertTree := (.conflictDup 1 4 8 10)
theorem t71523_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,5,6,7,8] [] [] t71523 = true := by
  decide +kernel
def t71522 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71522_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,5,6,7,8] [9] [] t71522 = true := by
  decide +kernel
def t71521 : CertTree := (.branch false t111273 [(2,t111274),(4,t111275)])
theorem t71521_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,5,9,8,7] [] [] t71521 = true := by
  dsimp only [t71521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111273_ok,t111274_ok,t111275_ok]
  decide +kernel
def t71520 : CertTree := (.conflictDup 4 6 8 10)
theorem t71520_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,5,0,8,7] [] [] t71520 = true := by
  decide +kernel
def t71519 : CertTree := (.conflictDup 1 4 8 10)
theorem t71519_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,5,0,8,7] [] [] t71519 = true := by
  decide +kernel
def t71518 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71518_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,5,0,8,7] [9] [] t71518 = true := by
  decide +kernel
def t71517 : CertTree := (.branch false t111270 [(2,t111271),(4,t111272)])
theorem t71517_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,5,8,9,7] [] [] t71517 = true := by
  dsimp only [t71517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111270_ok,t111271_ok,t111272_ok]
  decide +kernel
def t71516 : CertTree := (.conflictDup 3 5 6 8)
theorem t71516_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,5,8,0,7] [] [] t71516 = true := by
  decide +kernel
def t71515 : CertTree := (.conflictDup 2 4 6 8)
theorem t71515_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,5,8,0,7] [] [] t71515 = true := by
  decide +kernel
def t71514 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71514_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,5,8,0,7] [9] [] t71514 = true := by
  decide +kernel
def t71513 : CertTree := (.branch false t111267 [(2,t111268),(7,t111269)])
theorem t71513_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,5,0,9,7] [] [] t71513 = true := by
  dsimp only [t71513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111267_ok,t111268_ok,t111269_ok]
  decide +kernel
def t71512 : CertTree := (.conflictDup 4 6 6 8)
theorem t71512_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,5,9,0,7] [] [] t71512 = true := by
  decide +kernel
def t71511 : CertTree := (.conflictDup 1 3 5 7)
theorem t71511_ok : checkTreeNode 11 72 10 [1,2,9,4,8,6,5,0,0,7] [] [] t71511 = true := by
  decide +kernel
def t71510 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71510_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,5,0,0,7] [9] [] t71510 = true := by
  decide +kernel
def t71509 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t71509_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,5,9,7,8] [] [] t71509 = true := by
  decide +kernel
def t71508 : CertTree := (.conflictDup 4 6 8 10)
theorem t71508_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,5,0,7,8] [] [] t71508 = true := by
  decide +kernel
def t71507 : CertTree := (.conflictDup 1 4 8 10)
theorem t71507_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,5,0,7,8] [] [] t71507 = true := by
  decide +kernel
def t71506 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71506_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,5,0,7,8] [9] [] t71506 = true := by
  decide +kernel
def t71505 : CertTree := (.advance 3 5 t111266)
theorem t71505_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,5,9,8,7] [] [] t71505 = true := by
  dsimp only [t71505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111266_ok]
  decide +kernel
def t71504 : CertTree := (.conflictDup 4 6 8 10)
theorem t71504_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,5,0,8,7] [] [] t71504 = true := by
  decide +kernel
def t71503 : CertTree := (.conflictDup 1 4 8 10)
theorem t71503_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,5,0,8,7] [] [] t71503 = true := by
  decide +kernel
def t71502 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t71502_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,5,0,8,7] [9] [] t71502 = true := by
  decide +kernel
def t71501 : CertTree := (.advance 3 5 t111265)
theorem t71501_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,5,8,9,7] [] [] t71501 = true := by
  dsimp only [t71501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111265_ok]
  decide +kernel
def t71500 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c34618828c2),(4,p 0x4a52)] [])
theorem t71500_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,5,8,0,7] [] [] t71500 = true := by
  decide +kernel
def t71499 : CertTree := (.conflictDup 2 4 6 8)
theorem t71499_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,5,8,0,7] [] [] t71499 = true := by
  decide +kernel
def t71498 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71498_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,5,8,0,7] [9] [] t71498 = true := by
  decide +kernel
def t39538 : CertTree := (.conflictDup 6 8 8 10)
theorem t39538_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,8,7,6] [] [] t39538 = true := by
  decide +kernel
def t39537 : CertTree := (.conflictDup 5 7 8 10)
theorem t39537_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,5,0,7,6] [] [] t39537 = true := by
  decide +kernel
def t39536 : CertTree := (.branch false t71582 [(2,t71583),(5,t71584),(7,t71585)])
theorem t39536_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,5,0,7,6] [] [] t39536 = true := by
  dsimp only [t39536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71582_ok,t71583_ok,t71584_ok,t71585_ok]
  decide +kernel
def t39535 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t39535_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,5,0,7,6] [] [] t39535 = true := by
  decide +kernel
def t39534 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t39534_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,0,7,6] [8] [] t39534 = true := by
  decide +kernel
def t39533 : CertTree := (.branch false t71578 [(2,t71579),(4,t71580),(5,t71581)])
theorem t39533_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,7,8,6] [] [] t39533 = true := by
  dsimp only [t39533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71578_ok,t71579_ok,t71580_ok,t71581_ok]
  decide +kernel
def t39532 : CertTree := (.branch false t71574 [(2,t71575),(4,t71576),(8,t71577)])
theorem t39532_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,5,7,0,6] [] [] t39532 = true := by
  dsimp only [t39532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71574_ok,t71575_ok,t71576_ok,t71577_ok]
  decide +kernel
def t39531 : CertTree := (.conflictDup 3 5 6 8)
theorem t39531_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,5,7,0,6] [] [] t39531 = true := by
  decide +kernel
def t39530 : CertTree := (.conflictDup 2 4 6 8)
theorem t39530_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,5,7,0,6] [] [] t39530 = true := by
  decide +kernel
def t39529 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t39529_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,7,0,6] [8] [] t39529 = true := by
  decide +kernel
def t39528 : CertTree := (.branch false t71570 [(2,t71571),(4,t71572),(7,t71573)])
theorem t39528_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,5,0,8,6] [] [] t39528 = true := by
  dsimp only [t39528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71570_ok,t71571_ok,t71572_ok,t71573_ok]
  decide +kernel
def t39527 : CertTree := (.branch false t71566 [(2,t71567),(4,t71568),(8,t71569)])
theorem t39527_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,5,8,0,6] [] [] t39527 = true := by
  dsimp only [t39527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71566_ok,t71567_ok,t71568_ok,t71569_ok]
  decide +kernel
def t39526 : CertTree := (.conflictDup 3 5 5 7)
theorem t39526_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,5,0,0,6] [] [] t39526 = true := by
  decide +kernel
def t39525 : CertTree := (.conflictDup 2 4 5 7)
theorem t39525_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,5,0,0,6] [] [] t39525 = true := by
  decide +kernel
def t39524 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t39524_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,5,0,0,6] [8] [] t39524 = true := by
  decide +kernel
def t39523 : CertTree := (.branch false t71562 [(2,t71563),(5,t71564),(7,t71565)])
theorem t39523_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,5,0,8,6] [] [] t39523 = true := by
  dsimp only [t39523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71562_ok,t71563_ok,t71564_ok,t71565_ok]
  decide +kernel
def t39522 : CertTree := (.branch false t71558 [(2,t71559),(5,t71560),(8,t71561)])
theorem t39522_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,5,8,0,6] [] [] t39522 = true := by
  dsimp only [t39522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71558_ok,t71559_ok,t71560_ok,t71561_ok]
  decide +kernel
def t39521 : CertTree := (.branch false t71554 [(2,t71555),(7,t71556),(8,t71557)])
theorem t39521_ok : checkTreeNode 11 72 9 [1,2,0,4,7,8,5,0,0,6] [] [] t39521 = true := by
  dsimp only [t39521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71554_ok,t71555_ok,t71556_ok,t71557_ok]
  decide +kernel
def t39520 : CertTree := (.conflictDup 0 3 3 5)
theorem t39520_ok : checkTreeNode 11 72 9 [1,2,8,4,7,0,5,0,0,6] [] [] t39520 = true := by
  decide +kernel
def t39519 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39519_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,5,0,0,6] [8] [] t39519 = true := by
  decide +kernel
def t39518 : CertTree := (.conflictDup 6 8 8 10)
theorem t39518_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,8,6,7] [] [] t39518 = true := by
  decide +kernel
def t39517 : CertTree := (.conflictDup 5 7 8 10)
theorem t39517_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,5,0,6,7] [] [] t39517 = true := by
  decide +kernel
def t39516 : CertTree := (.branch false t71550 [(2,t71551),(5,t71552),(7,t71553)])
theorem t39516_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,5,0,6,7] [] [] t39516 = true := by
  dsimp only [t39516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71550_ok,t71551_ok,t71552_ok,t71553_ok]
  decide +kernel
def t39515 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t39515_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,5,0,6,7] [] [] t39515 = true := by
  decide +kernel
def t39514 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t39514_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,0,6,7] [8] [] t39514 = true := by
  decide +kernel
def t39513 : CertTree := (.branch false t71546 [(2,t71547),(4,t71548),(5,t71549)])
theorem t39513_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,7,6,8] [] [] t39513 = true := by
  dsimp only [t39513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71546_ok,t71547_ok,t71548_ok,t71549_ok]
  decide +kernel
def t39512 : CertTree := (.conflictDup 5 7 7 9)
theorem t39512_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,5,7,6,0] [] [] t39512 = true := by
  decide +kernel
def t39511 : CertTree := (.conflictDup 3 5 6 8)
theorem t39511_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,5,7,6,0] [] [] t39511 = true := by
  decide +kernel
def t39510 : CertTree := (.conflictDup 2 4 6 8)
theorem t39510_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,5,7,6,0] [] [] t39510 = true := by
  decide +kernel
def t39509 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t39509_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,7,6,0] [8] [] t39509 = true := by
  decide +kernel
def t39508 : CertTree := (.branch false t71542 [(2,t71543),(4,t71544),(7,t71545)])
theorem t39508_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,5,0,6,8] [] [] t39508 = true := by
  dsimp only [t39508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71542_ok,t71543_ok,t71544_ok,t71545_ok]
  decide +kernel
def t39507 : CertTree := (.dual 6 [(1,p 0x2a529229481e394824418820c2)] [])
theorem t39507_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,5,8,6,0] [] [] t39507 = true := by
  decide +kernel
def t39506 : CertTree := (.conflictDup 3 5 5 7)
theorem t39506_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,5,0,6,0] [] [] t39506 = true := by
  decide +kernel
def t39505 : CertTree := (.conflictDup 2 4 5 7)
theorem t39505_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,5,0,6,0] [] [] t39505 = true := by
  decide +kernel
def t39504 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t39504_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,5,0,6,0] [8] [] t39504 = true := by
  decide +kernel
def t39503 : CertTree := (.branch false t71538 [(2,t71539),(5,t71540),(7,t71541)])
theorem t39503_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,5,0,6,8] [] [] t39503 = true := by
  dsimp only [t39503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71538_ok,t71539_ok,t71540_ok,t71541_ok]
  decide +kernel
def t39502 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39502_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,5,8,6,0] [] [] t39502 = true := by
  decide +kernel
def t39501 : CertTree := (.dual 51 [(1,p 0xa94a49529071483094144a083c718838c2),(2,p 0xa94a49529071483094144a0834618830c2),(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t39501_ok : checkTreeNode 11 72 9 [1,2,0,4,7,8,5,0,6,0] [] [] t39501 = true := by
  decide +kernel
def t39500 : CertTree := (.conflictDup 0 3 3 5)
theorem t39500_ok : checkTreeNode 11 72 9 [1,2,8,4,7,0,5,0,6,0] [] [] t39500 = true := by
  decide +kernel
def t39499 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39499_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,5,0,6,0] [8] [] t39499 = true := by
  decide +kernel
def t39498 : CertTree := (.branch false t71534 [(2,t71535),(4,t71536),(5,t71537)])
theorem t39498_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,6,8,7] [] [] t39498 = true := by
  dsimp only [t39498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71534_ok,t71535_ok,t71536_ok,t71537_ok]
  decide +kernel
def t39497 : CertTree := (.branch false t71530 [(2,t71531),(4,t71532),(8,t71533)])
theorem t39497_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,5,6,0,7] [] [] t39497 = true := by
  dsimp only [t39497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71530_ok,t71531_ok,t71532_ok,t71533_ok]
  decide +kernel
def t39496 : CertTree := (.branch false t71526 [(2,t71527),(5,t71528),(8,t71529)])
theorem t39496_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,5,6,0,7] [] [] t39496 = true := by
  dsimp only [t39496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71526_ok,t71527_ok,t71528_ok,t71529_ok]
  decide +kernel
def t39495 : CertTree := (.conflictDup 0 3 6 8)
theorem t39495_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,5,6,0,7] [] [] t39495 = true := by
  decide +kernel
def t39494 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t39494_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,6,0,7] [8] [] t39494 = true := by
  decide +kernel
def t39493 : CertTree := (.branch false t71522 [(2,t71523),(4,t71524),(5,t71525)])
theorem t39493_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,6,7,8] [] [] t39493 = true := by
  dsimp only [t39493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71522_ok,t71523_ok,t71524_ok,t71525_ok]
  decide +kernel
def t39492 : CertTree := (.conflictDup 5 7 7 9)
theorem t39492_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,5,6,7,0] [] [] t39492 = true := by
  decide +kernel
def t39491 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831441882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2)] [])
theorem t39491_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,5,6,7,0] [] [] t39491 = true := by
  decide +kernel
def t39490 : CertTree := (.conflictDup 0 3 6 8)
theorem t39490_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,5,6,7,0] [] [] t39490 = true := by
  decide +kernel
def t39489 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t39489_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,5,6,7,0] [8] [] t39489 = true := by
  decide +kernel
def t39488 : CertTree := (.branch false t71518 [(2,t71519),(4,t71520),(7,t71521)])
theorem t39488_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,5,0,8,7] [] [] t39488 = true := by
  dsimp only [t39488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71518_ok,t71519_ok,t71520_ok,t71521_ok]
  decide +kernel
def t39487 : CertTree := (.branch false t71514 [(2,t71515),(4,t71516),(8,t71517)])
theorem t39487_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,5,8,0,7] [] [] t39487 = true := by
  dsimp only [t39487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71514_ok,t71515_ok,t71516_ok,t71517_ok]
  decide +kernel
def t39486 : CertTree := (.branch false t71510 [(2,t71511),(7,t71512),(8,t71513)])
theorem t39486_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,5,0,0,7] [] [] t39486 = true := by
  dsimp only [t39486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71510_ok,t71511_ok,t71512_ok,t71513_ok]
  decide +kernel
def t39485 : CertTree := (.conflictDup 0 3 5 7)
theorem t39485_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,5,0,0,7] [] [] t39485 = true := by
  decide +kernel
def t39484 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t39484_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,5,0,0,7] [8] [] t39484 = true := by
  decide +kernel
def t39483 : CertTree := (.branch false t71506 [(2,t71507),(4,t71508),(7,t71509)])
theorem t39483_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,5,0,7,8] [] [] t39483 = true := by
  dsimp only [t39483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71506_ok,t71507_ok,t71508_ok,t71509_ok]
  decide +kernel
def t39482 : CertTree := (.dual 6 [(1,p 0x2a529229481e394824418820c2)] [])
theorem t39482_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,5,8,7,0] [] [] t39482 = true := by
  decide +kernel
def t39481 : CertTree := (.dual 51 [(1,p 0xa94a49529071483094144a083c718838c2),(2,p 0xa94a49529071483094144a0834618830c2),(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t39481_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,5,0,7,0] [] [] t39481 = true := by
  decide +kernel
def t39480 : CertTree := (.conflictDup 0 3 5 7)
theorem t39480_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,5,0,7,0] [] [] t39480 = true := by
  decide +kernel
def t39479 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t39479_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,5,0,7,0] [8] [] t39479 = true := by
  decide +kernel
def t39478 : CertTree := (.branch false t71502 [(2,t71503),(5,t71504),(7,t71505)])
theorem t39478_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,5,0,8,7] [] [] t39478 = true := by
  dsimp only [t39478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71502_ok,t71503_ok,t71504_ok,t71505_ok]
  decide +kernel
def t39477 : CertTree := (.branch false t71498 [(2,t71499),(5,t71500),(8,t71501)])
theorem t39477_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,5,8,0,7] [] [] t39477 = true := by
  dsimp only [t39477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71498_ok,t71499_ok,t71500_ok,t71501_ok]
  decide +kernel
def t39476 : CertTree := (.dual 10 [(1,p 0x5552907128308414420834518828c2)] [])
theorem t39476_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,5,0,0,7] [] [] t39476 = true := by
  decide +kernel
def t39475 : CertTree := (.conflictDup 1 3 3 5)
theorem t39475_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,5,0,0,7] [] [] t39475 = true := by
  decide +kernel
def t39474 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39474_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,5,0,0,7] [8] [] t39474 = true := by
  decide +kernel
def t19073 : CertTree := (.branch false t39534 [(2,t39535),(4,t39536),(5,t39537),(7,t39538)])
theorem t19073_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,0,7,6] [] [] t19073 = true := by
  dsimp only [t19073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39534_ok,t39535_ok,t39536_ok,t39537_ok,t39538_ok]
  decide +kernel
def t19072 : CertTree := (.branch false t39529 [(2,t39530),(4,t39531),(5,t39532),(8,t39533)])
theorem t19072_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,7,0,6] [] [] t19072 = true := by
  dsimp only [t19072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39529_ok,t39530_ok,t39531_ok,t39532_ok,t39533_ok]
  decide +kernel
def t19071 : CertTree := (.branch false t39524 [(2,t39525),(4,t39526),(7,t39527),(8,t39528)])
theorem t19071_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,5,0,0,6] [] [] t19071 = true := by
  dsimp only [t19071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39524_ok,t39525_ok,t39526_ok,t39527_ok,t39528_ok]
  decide +kernel
def t19070 : CertTree := (.branch false t39519 [(2,t39520),(5,t39521),(7,t39522),(8,t39523)])
theorem t19070_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,5,0,0,6] [] [] t19070 = true := by
  dsimp only [t19070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39519_ok,t39520_ok,t39521_ok,t39522_ok,t39523_ok]
  decide +kernel
def t19069 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t19069_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,5,0,0,6] [] [] t19069 = true := by
  decide +kernel
def t19068 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t19068_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,0,0,6] [7] [] t19068 = true := by
  decide +kernel
def t19067 : CertTree := (.branch false t39514 [(2,t39515),(4,t39516),(5,t39517),(7,t39518)])
theorem t19067_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,0,6,7] [] [] t19067 = true := by
  dsimp only [t19067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39514_ok,t39515_ok,t39516_ok,t39517_ok,t39518_ok]
  decide +kernel
def t19066 : CertTree := (.branch false t39509 [(2,t39510),(4,t39511),(5,t39512),(9,t39513)])
theorem t19066_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,7,6,0] [] [] t19066 = true := by
  dsimp only [t19066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39509_ok,t39510_ok,t39511_ok,t39512_ok,t39513_ok]
  decide +kernel
def t19065 : CertTree := (.branch false t39504 [(2,t39505),(4,t39506),(7,t39507),(9,t39508)])
theorem t19065_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,5,0,6,0] [] [] t19065 = true := by
  dsimp only [t19065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39504_ok,t39505_ok,t39506_ok,t39507_ok,t39508_ok]
  decide +kernel
def t19064 : CertTree := (.branch false t39499 [(2,t39500),(5,t39501),(7,t39502),(9,t39503)])
theorem t19064_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,5,0,6,0] [] [] t19064 = true := by
  dsimp only [t19064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39499_ok,t39500_ok,t39501_ok,t39502_ok,t39503_ok]
  decide +kernel
def t19063 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t19063_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,5,0,6,0] [] [] t19063 = true := by
  decide +kernel
def t19062 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t19062_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,0,6,0] [7] [] t19062 = true := by
  decide +kernel
def t19061 : CertTree := (.branch false t39494 [(2,t39495),(4,t39496),(5,t39497),(8,t39498)])
theorem t19061_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,6,0,7] [] [] t19061 = true := by
  dsimp only [t19061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39494_ok,t39495_ok,t39496_ok,t39497_ok,t39498_ok]
  decide +kernel
def t19060 : CertTree := (.branch false t39489 [(2,t39490),(4,t39491),(5,t39492),(9,t39493)])
theorem t19060_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,6,7,0] [] [] t19060 = true := by
  dsimp only [t19060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39489_ok,t39490_ok,t39491_ok,t39492_ok,t39493_ok]
  decide +kernel
def t19059 : CertTree := (.dual 6 [(1,p 0x1554a4a04a4e25261e394824418820c2)] [])
theorem t19059_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,5,6,0,0] [] [] t19059 = true := by
  decide +kernel
def t19058 : CertTree := (.conflictDup 3 5 6 8)
theorem t19058_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,5,6,0,0] [] [] t19058 = true := by
  decide +kernel
def t19057 : CertTree := (.conflictDup 2 4 6 8)
theorem t19057_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,5,6,0,0] [] [] t19057 = true := by
  decide +kernel
def t19056 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t19056_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,5,6,0,0] [7] [] t19056 = true := by
  decide +kernel
def t19055 : CertTree := (.branch false t39484 [(2,t39485),(4,t39486),(7,t39487),(8,t39488)])
theorem t19055_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,5,0,0,7] [] [] t19055 = true := by
  dsimp only [t19055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39484_ok,t39485_ok,t39486_ok,t39487_ok,t39488_ok]
  decide +kernel
def t19054 : CertTree := (.branch false t39479 [(2,t39480),(4,t39481),(7,t39482),(9,t39483)])
theorem t19054_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,5,0,7,0] [] [] t19054 = true := by
  dsimp only [t19054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39479_ok,t39480_ok,t39481_ok,t39482_ok,t39483_ok]
  decide +kernel
def t19053 : CertTree := (.dual 6 [(1,p 0x1554a4a04a4e25261e394824418820c2)] [])
theorem t19053_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,5,7,0,0] [] [] t19053 = true := by
  decide +kernel
def t19052 : CertTree := (.conflictDup 3 5 5 7)
theorem t19052_ok : checkTreeNode 11 72 8 [1,2,0,4,7,6,5,0,0,0] [] [] t19052 = true := by
  decide +kernel
def t19051 : CertTree := (.conflictDup 2 4 5 7)
theorem t19051_ok : checkTreeNode 11 72 8 [1,2,7,4,0,6,5,0,0,0] [] [] t19051 = true := by
  decide +kernel
def t19050 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t19050_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,5,0,0,0] [7] [] t19050 = true := by
  decide +kernel
def t19049 : CertTree := (.branch false t39474 [(2,t39475),(5,t39476),(7,t39477),(8,t39478)])
theorem t19049_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,5,0,0,7] [] [] t19049 = true := by
  dsimp only [t19049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39474_ok,t39475_ok,t39476_ok,t39477_ok,t39478_ok]
  decide +kernel
def t19048 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t19048_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,5,0,7,0] [] [] t19048 = true := by
  decide +kernel
def t19047 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19047_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,5,7,0,0] [] [] t19047 = true := by
  decide +kernel
def t19046 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19046_ok : checkTreeNode 11 72 8 [1,2,0,4,6,7,5,0,0,0] [] [] t19046 = true := by
  decide +kernel
def t19045 : CertTree := (.conflictDup 0 3 3 5)
theorem t19045_ok : checkTreeNode 11 72 8 [1,2,7,4,6,0,5,0,0,0] [] [] t19045 = true := by
  decide +kernel
def t19044 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398834518828c2),(2,p 0x2aaaa520e44731431882c418820c2),(2,p 0x55529081e318a1c318818c2),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19044_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,5,0,0,0] [7] [] t19044 = true := by
  decide +kernel
def t6939 : CertTree := (.branch false t19068 [(2,t19069),(4,t19070),(5,t19071),(7,t19072),(8,t19073)])
theorem t6939_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,5,0,0,6] [] [] t6939 = true := by
  dsimp only [t6939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19068_ok,t19069_ok,t19070_ok,t19071_ok,t19072_ok,t19073_ok]
  decide +kernel
def t6938 : CertTree := (.branch false t19062 [(2,t19063),(4,t19064),(5,t19065),(7,t19066),(9,t19067)])
theorem t6938_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,5,0,6,0] [] [] t6938 = true := by
  dsimp only [t6938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19062_ok,t19063_ok,t19064_ok,t19065_ok,t19066_ok,t19067_ok]
  decide +kernel
def t6937 : CertTree := (.branch false t19056 [(2,t19057),(4,t19058),(5,t19059),(8,t19060),(9,t19061)])
theorem t6937_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,5,6,0,0] [] [] t6937 = true := by
  dsimp only [t6937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19056_ok,t19057_ok,t19058_ok,t19059_ok,t19060_ok,t19061_ok]
  decide +kernel
def t6936 : CertTree := (.branch false t19050 [(2,t19051),(4,t19052),(7,t19053),(8,t19054),(9,t19055)])
theorem t6936_ok : checkTreeNode 11 72 7 [1,2,0,4,0,6,5,0,0,0] [] [] t6936 = true := by
  dsimp only [t6936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19050_ok,t19051_ok,t19052_ok,t19053_ok,t19054_ok,t19055_ok]
  decide +kernel
def t6935 : CertTree := (.branch false t19044 [(2,t19045),(5,t19046),(7,t19047),(8,t19048),(9,t19049)])
theorem t6935_ok : checkTreeNode 11 72 7 [1,2,0,4,6,0,5,0,0,0] [] [] t6935 = true := by
  dsimp only [t6935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19044_ok,t19045_ok,t19046_ok,t19047_ok,t19048_ok,t19049_ok]
  decide +kernel
def t6934 : CertTree := (.dual 4 [(1,p 0x5554c841c78e62852902946),(1,p 0xaa64210)] [])
theorem t6934_ok : checkTreeNode 11 72 7 [1,2,6,4,0,0,5,0,0,0] [] [] t6934 = true := by
  decide +kernel
def t6933 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t6933_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,5,0,0,0] [6] [] t6933 = true := by
  decide +kernel
def t1979 : CertTree := (.branch false t6933 [(2,t6934),(4,t6935),(5,t6936),(7,t6937),(8,t6938),(9,t6939)])
theorem t1979_ok : checkTreeNode 11 72 6 [1,2,0,4,0,0,5,0,0,0] [] [] t1979 = true := by
  dsimp only [t1979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6933_ok,t6934_ok,t6935_ok,t6936_ok,t6937_ok,t6938_ok,t6939_ok]
  decide +kernel
end Pure11L72
