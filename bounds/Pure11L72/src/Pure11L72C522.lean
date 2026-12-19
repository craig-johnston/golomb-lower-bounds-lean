import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230121 : CertTree := (.conflictDup 3 6 7 10)
theorem t230121_ok : checkTreeNode 11 72 18 [1,8,13,11,5,7,3,17,4,2] [14] [] t230121 = true := by
  decide +kernel
def t230120 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230120_ok : checkTreeNode 11 72 18 [1,8,13,11,5,7,3,0,4,2] [17,14] [] t230120 = true := by
  decide +kernel
def t229303 : CertTree := (.branch false t230120 [(7,t230121)])
theorem t229303_ok : checkTreeNode 11 72 17 [1,8,13,11,5,7,3,0,4,2] [14] [] t229303 = true := by
  dsimp only [t229303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230120_ok,t230121_ok]
  decide +kernel
def t229302 : CertTree := (.conflictDup 0 3 7 9)
theorem t229302_ok : checkTreeNode 11 72 17 [1,8,11,13,5,7,3,16,4,2] [14] [] t229302 = true := by
  decide +kernel
def t229301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229301_ok : checkTreeNode 11 72 17 [1,8,11,13,5,7,3,0,4,2] [16,14] [] t229301 = true := by
  decide +kernel
def t229300 : CertTree := (.conflictDup 0 3 6 8)
theorem t229300_ok : checkTreeNode 11 72 17 [1,7,11,10,5,9,3,16,4,2] [13] [] t229300 = true := by
  decide +kernel
def t229299 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229299_ok : checkTreeNode 11 72 17 [1,7,11,10,5,9,3,0,4,2] [16,13] [] t229299 = true := by
  decide +kernel
def t229298 : CertTree := (.conflictDup 1 3 7 9)
theorem t229298_ok : checkTreeNode 11 72 17 [1,7,13,10,5,9,3,16,4,2] [11] [] t229298 = true := by
  decide +kernel
def t229297 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229297_ok : checkTreeNode 11 72 17 [1,7,13,10,5,9,3,0,4,2] [16,11] [] t229297 = true := by
  decide +kernel
def t229296 : CertTree := (.conflictDup 0 3 7 9)
theorem t229296_ok : checkTreeNode 11 72 17 [1,7,12,9,5,10,3,16,4,2] [11] [] t229296 = true := by
  decide +kernel
def t229295 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229295_ok : checkTreeNode 11 72 17 [1,7,12,9,5,10,3,0,4,2] [16,11] [] t229295 = true := by
  decide +kernel
def t227284 : CertTree := (.advance 3 5 t229303)
theorem t227284_ok : checkTreeNode 11 72 16 [1,8,13,11,5,7,3,0,4,2] [14] [] t227284 = true := by
  dsimp only [t227284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229303_ok]
  decide +kernel
def t227283 : CertTree := (.branch false t229301 [(7,t229302)])
theorem t227283_ok : checkTreeNode 11 72 16 [1,8,11,13,5,7,3,0,4,2] [14] [] t227283 = true := by
  dsimp only [t227283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229301_ok,t229302_ok]
  decide +kernel
def t227282 : CertTree := (.conflictDup 1 3 7 10)
theorem t227282_ok : checkTreeNode 11 72 16 [1,8,13,7,5,11,3,15,4,2] [10] [] t227282 = true := by
  decide +kernel
def t227281 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227281_ok : checkTreeNode 11 72 16 [1,8,13,7,5,11,3,0,4,2] [15,10] [] t227281 = true := by
  decide +kernel
def t227280 : CertTree := (.branch false t229299 [(7,t229300)])
theorem t227280_ok : checkTreeNode 11 72 16 [1,7,11,10,5,9,3,0,4,2] [13] [] t227280 = true := by
  dsimp only [t227280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229299_ok,t229300_ok]
  decide +kernel
def t227279 : CertTree := (.branch false t229297 [(7,t229298)])
theorem t227279_ok : checkTreeNode 11 72 16 [1,7,13,10,5,9,3,0,4,2] [11] [] t227279 = true := by
  dsimp only [t227279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229297_ok,t229298_ok]
  decide +kernel
def t227278 : CertTree := (.conflictDup 0 3 7 10)
theorem t227278_ok : checkTreeNode 11 72 16 [1,7,13,11,5,9,3,15,4,2] [10] [] t227278 = true := by
  decide +kernel
def t227277 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227277_ok : checkTreeNode 11 72 16 [1,7,13,11,5,9,3,0,4,2] [15,10] [] t227277 = true := by
  decide +kernel
def t227276 : CertTree := (.branch false t229295 [(7,t229296)])
theorem t227276_ok : checkTreeNode 11 72 16 [1,7,12,9,5,10,3,0,4,2] [11] [] t227276 = true := by
  dsimp only [t227276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229295_ok,t229296_ok]
  decide +kernel
def t223478 : CertTree := (.conflictDup 3 6 6 10)
theorem t223478_ok : checkTreeNode 11 72 15 [1,8,13,11,5,7,3,14,4,2] [] [] t223478 = true := by
  decide +kernel
def t223477 : CertTree := (.advance 4 7 t227284)
theorem t223477_ok : checkTreeNode 11 72 15 [1,8,13,11,5,7,3,0,4,2] [14] [] t223477 = true := by
  dsimp only [t223477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227284_ok]
  decide +kernel
def t223476 : CertTree := (.conflictDup 0 3 7 10)
theorem t223476_ok : checkTreeNode 11 72 15 [1,8,11,13,5,7,3,14,4,2] [] [] t223476 = true := by
  decide +kernel
def t223475 : CertTree := (.advance 4 7 t227283)
theorem t223475_ok : checkTreeNode 11 72 15 [1,8,11,13,5,7,3,0,4,2] [14] [] t223475 = true := by
  dsimp only [t223475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227283_ok]
  decide +kernel
def t223474 : CertTree := (.conflictDup 0 3 7 10)
theorem t223474_ok : checkTreeNode 11 72 15 [1,8,11,0,5,7,3,14,4,2] [13] [] t223474 = true := by
  decide +kernel
def t223473 : CertTree := (.conflictDup 1 3 3 5)
theorem t223473_ok : checkTreeNode 11 72 15 [1,8,11,14,5,7,3,0,4,2] [13] [] t223473 = true := by
  decide +kernel
def t223472 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223472_ok : checkTreeNode 11 72 15 [1,8,11,0,5,7,3,0,4,2] [14,13] [] t223472 = true := by
  decide +kernel
def t223471 : CertTree := (.conflictDup 3 6 7 10)
theorem t223471_ok : checkTreeNode 11 72 15 [1,9,0,7,5,8,3,14,4,2] [] [] t223471 = true := by
  decide +kernel
def t223470 : CertTree := (.conflictDup 1 3 3 7)
theorem t223470_ok : checkTreeNode 11 72 15 [1,9,14,7,5,8,3,0,4,2] [] [] t223470 = true := by
  decide +kernel
def t223469 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c518828c2)] [])
theorem t223469_ok : checkTreeNode 11 72 15 [1,9,0,7,5,8,3,0,4,2] [14] [] t223469 = true := by
  decide +kernel
def t223468 : CertTree := (.conflictDup 4 7 7 9)
theorem t223468_ok : checkTreeNode 11 72 15 [1,8,0,7,5,10,3,14,4,2] [11] [] t223468 = true := by
  decide +kernel
def t223467 : CertTree := (.conflictDup 1 3 3 6)
theorem t223467_ok : checkTreeNode 11 72 15 [1,8,14,7,5,10,3,0,4,2] [11] [] t223467 = true := by
  decide +kernel
def t223466 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223466_ok : checkTreeNode 11 72 15 [1,8,0,7,5,10,3,0,4,2] [14,11] [] t223466 = true := by
  decide +kernel
def t223465 : CertTree := (.branch false t227281 [(7,t227282)])
theorem t223465_ok : checkTreeNode 11 72 15 [1,8,13,7,5,11,3,0,4,2] [10] [] t223465 = true := by
  dsimp only [t223465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227281_ok,t227282_ok]
  decide +kernel
def t223464 : CertTree := (.advance 3 5 t227280)
theorem t223464_ok : checkTreeNode 11 72 15 [1,7,11,10,5,9,3,0,4,2] [13] [] t223464 = true := by
  dsimp only [t223464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227280_ok]
  decide +kernel
def t223463 : CertTree := (.advance 3 5 t227279)
theorem t223463_ok : checkTreeNode 11 72 15 [1,7,13,10,5,9,3,0,4,2] [11] [] t223463 = true := by
  dsimp only [t223463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227279_ok]
  decide +kernel
def t223462 : CertTree := (.branch false t227277 [(7,t227278)])
theorem t223462_ok : checkTreeNode 11 72 15 [1,7,13,11,5,9,3,0,4,2] [10] [] t223462 = true := by
  dsimp only [t223462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227277_ok,t227278_ok]
  decide +kernel
def t223461 : CertTree := (.advance 4 6 t227276)
theorem t223461_ok : checkTreeNode 11 72 15 [1,7,12,9,5,10,3,0,4,2] [11] [] t223461 = true := by
  dsimp only [t223461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227276_ok]
  decide +kernel
def t223460 : CertTree := (.conflictDup 0 3 7 10)
theorem t223460_ok : checkTreeNode 11 72 15 [1,7,12,11,5,10,3,14,4,2] [9] [] t223460 = true := by
  decide +kernel
def t223459 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223459_ok : checkTreeNode 11 72 15 [1,7,12,11,5,10,3,0,4,2] [14,9] [] t223459 = true := by
  decide +kernel
def t214511 : CertTree := (.conflictDup 3 5 6 8)
theorem t214511_ok : checkTreeNode 11 72 14 [1,8,0,11,5,7,3,13,4,2] [] [] t214511 = true := by
  decide +kernel
def t214510 : CertTree := (.branch false t223477 [(7,t223478)])
theorem t214510_ok : checkTreeNode 11 72 14 [1,8,13,11,5,7,3,0,4,2] [] [] t214510 = true := by
  dsimp only [t214510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223477_ok,t223478_ok]
  decide +kernel
def t214509 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t214509_ok : checkTreeNode 11 72 14 [1,8,0,11,5,7,3,0,4,2] [13] [] t214509 = true := by
  decide +kernel
def t214508 : CertTree := (.conflictDup 1 3 7 10)
theorem t214508_ok : checkTreeNode 11 72 14 [1,8,11,0,5,7,3,13,4,2] [] [] t214508 = true := by
  decide +kernel
def t214507 : CertTree := (.branch false t223475 [(7,t223476)])
theorem t214507_ok : checkTreeNode 11 72 14 [1,8,11,13,5,7,3,0,4,2] [] [] t214507 = true := by
  dsimp only [t214507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223475_ok,t223476_ok]
  decide +kernel
def t214506 : CertTree := (.branch false t223472 [(3,t223473),(7,t223474)])
theorem t214506_ok : checkTreeNode 11 72 14 [1,8,11,0,5,7,3,0,4,2] [13] [] t214506 = true := by
  dsimp only [t214506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223472_ok,t223473_ok,t223474_ok]
  decide +kernel
def t214505 : CertTree := (.branch false t223469 [(2,t223470),(7,t223471)])
theorem t214505_ok : checkTreeNode 11 72 14 [1,9,0,7,5,8,3,0,4,2] [] [] t214505 = true := by
  dsimp only [t214505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223469_ok,t223470_ok,t223471_ok]
  decide +kernel
def t214504 : CertTree := (.conflictDup 4 7 7 10)
theorem t214504_ok : checkTreeNode 11 72 14 [1,9,8,7,5,11,3,13,4,2] [] [] t214504 = true := by
  decide +kernel
def t214503 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t214503_ok : checkTreeNode 11 72 14 [1,9,8,7,5,11,3,0,4,2] [13] [] t214503 = true := by
  decide +kernel
def t214502 : CertTree := (.branch false t223466 [(2,t223467),(7,t223468)])
theorem t214502_ok : checkTreeNode 11 72 14 [1,8,0,7,5,10,3,0,4,2] [11] [] t214502 = true := by
  dsimp only [t214502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223466_ok,t223467_ok,t223468_ok]
  decide +kernel
def t214501 : CertTree := (.conflictDup 4 7 7 10)
theorem t214501_ok : checkTreeNode 11 72 14 [1,8,0,7,5,11,3,13,4,2] [10] [] t214501 = true := by
  decide +kernel
def t214500 : CertTree := (.advance 5 7 t223465)
theorem t214500_ok : checkTreeNode 11 72 14 [1,8,13,7,5,11,3,0,4,2] [10] [] t214500 = true := by
  dsimp only [t214500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223465_ok]
  decide +kernel
def t214499 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214499_ok : checkTreeNode 11 72 14 [1,8,0,7,5,11,3,0,4,2] [13,10] [] t214499 = true := by
  decide +kernel
def t214498 : CertTree := (.conflictDup 0 3 7 10)
theorem t214498_ok : checkTreeNode 11 72 14 [1,7,11,10,5,9,3,13,4,2] [] [] t214498 = true := by
  decide +kernel
def t214497 : CertTree := (.advance 4 6 t223464)
theorem t214497_ok : checkTreeNode 11 72 14 [1,7,11,10,5,9,3,0,4,2] [13] [] t214497 = true := by
  dsimp only [t214497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223464_ok]
  decide +kernel
def t214496 : CertTree := (.conflictDup 4 7 7 9)
theorem t214496_ok : checkTreeNode 11 72 14 [1,7,0,10,5,9,3,13,4,2] [11] [] t214496 = true := by
  decide +kernel
def t214495 : CertTree := (.advance 4 6 t223463)
theorem t214495_ok : checkTreeNode 11 72 14 [1,7,13,10,5,9,3,0,4,2] [11] [] t214495 = true := by
  dsimp only [t214495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223463_ok]
  decide +kernel
def t214494 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214494_ok : checkTreeNode 11 72 14 [1,7,0,10,5,9,3,0,4,2] [13,11] [] t214494 = true := by
  decide +kernel
def t214493 : CertTree := (.conflictDup 4 7 7 9)
theorem t214493_ok : checkTreeNode 11 72 14 [1,7,0,11,5,9,3,13,4,2] [10] [] t214493 = true := by
  decide +kernel
def t214492 : CertTree := (.advance 4 6 t223462)
theorem t214492_ok : checkTreeNode 11 72 14 [1,7,13,11,5,9,3,0,4,2] [10] [] t214492 = true := by
  dsimp only [t214492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223462_ok]
  decide +kernel
def t214491 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214491_ok : checkTreeNode 11 72 14 [1,7,0,11,5,9,3,0,4,2] [13,10] [] t214491 = true := by
  decide +kernel
def t214490 : CertTree := (.conflictDup 0 3 7 10)
theorem t214490_ok : checkTreeNode 11 72 14 [1,7,11,0,5,9,3,13,4,2] [10] [] t214490 = true := by
  decide +kernel
def t214489 : CertTree := (.conflictDup 1 3 3 5)
theorem t214489_ok : checkTreeNode 11 72 14 [1,7,11,13,5,9,3,0,4,2] [10] [] t214489 = true := by
  decide +kernel
def t214488 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t214488_ok : checkTreeNode 11 72 14 [1,7,11,0,5,9,3,0,4,2] [13,10] [] t214488 = true := by
  decide +kernel
def t214487 : CertTree := (.advance 3 5 t223461)
theorem t214487_ok : checkTreeNode 11 72 14 [1,7,12,9,5,10,3,0,4,2] [11] [] t214487 = true := by
  dsimp only [t214487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223461_ok]
  decide +kernel
def t214486 : CertTree := (.branch false t223459 [(7,t223460)])
theorem t214486_ok : checkTreeNode 11 72 14 [1,7,12,11,5,10,3,0,4,2] [9] [] t214486 = true := by
  dsimp only [t214486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223459_ok,t223460_ok]
  decide +kernel
def t196317 : CertTree := (.branch false t214509 [(2,t214510),(7,t214511)])
theorem t196317_ok : checkTreeNode 11 72 13 [1,8,0,11,5,7,3,0,4,2] [] [] t196317 = true := by
  dsimp only [t196317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214509_ok,t214510_ok,t214511_ok]
  decide +kernel
def t196316 : CertTree := (.branch false t214506 [(3,t214507),(7,t214508)])
theorem t196316_ok : checkTreeNode 11 72 13 [1,8,11,0,5,7,3,0,4,2] [] [] t196316 = true := by
  dsimp only [t196316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214506_ok,t214507_ok,t214508_ok]
  decide +kernel
def t196315 : CertTree := (.advance 4 6 t214505)
theorem t196315_ok : checkTreeNode 11 72 13 [1,9,0,7,5,8,3,0,4,2] [] [] t196315 = true := by
  dsimp only [t196315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214505_ok]
  decide +kernel
def t196314 : CertTree := (.branch false t214503 [(7,t214504)])
theorem t196314_ok : checkTreeNode 11 72 13 [1,9,8,7,5,11,3,0,4,2] [] [] t196314 = true := by
  dsimp only [t196314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214503_ok,t214504_ok]
  decide +kernel
def t196313 : CertTree := (.advance 5 7 t214502)
theorem t196313_ok : checkTreeNode 11 72 13 [1,8,0,7,5,10,3,0,4,2] [11] [] t196313 = true := by
  dsimp only [t196313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214502_ok]
  decide +kernel
def t196312 : CertTree := (.branch false t214499 [(2,t214500),(7,t214501)])
theorem t196312_ok : checkTreeNode 11 72 13 [1,8,0,7,5,11,3,0,4,2] [10] [] t196312 = true := by
  dsimp only [t196312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214499_ok,t214500_ok,t214501_ok]
  decide +kernel
def t196311 : CertTree := (.branch false t214497 [(7,t214498)])
theorem t196311_ok : checkTreeNode 11 72 13 [1,7,11,10,5,9,3,0,4,2] [] [] t196311 = true := by
  dsimp only [t196311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214497_ok,t214498_ok]
  decide +kernel
def t196310 : CertTree := (.branch false t214494 [(2,t214495),(7,t214496)])
theorem t196310_ok : checkTreeNode 11 72 13 [1,7,0,10,5,9,3,0,4,2] [11] [] t196310 = true := by
  dsimp only [t196310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214494_ok,t214495_ok,t214496_ok]
  decide +kernel
def t196309 : CertTree := (.branch false t214491 [(2,t214492),(7,t214493)])
theorem t196309_ok : checkTreeNode 11 72 13 [1,7,0,11,5,9,3,0,4,2] [10] [] t196309 = true := by
  dsimp only [t196309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214491_ok,t214492_ok,t214493_ok]
  decide +kernel
def t196308 : CertTree := (.branch false t214488 [(3,t214489),(7,t214490)])
theorem t196308_ok : checkTreeNode 11 72 13 [1,7,11,0,5,9,3,0,4,2] [10] [] t196308 = true := by
  dsimp only [t196308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214488_ok,t214489_ok,t214490_ok]
  decide +kernel
def t196307 : CertTree := (.conflictDup 4 7 7 10)
theorem t196307_ok : checkTreeNode 11 72 13 [1,7,0,9,5,10,3,12,4,2] [11] [] t196307 = true := by
  decide +kernel
def t196306 : CertTree := (.advance 5 7 t214487)
theorem t196306_ok : checkTreeNode 11 72 13 [1,7,12,9,5,10,3,0,4,2] [11] [] t196306 = true := by
  dsimp only [t196306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214487_ok]
  decide +kernel
def t196305 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196305_ok : checkTreeNode 11 72 13 [1,7,0,9,5,10,3,0,4,2] [12,11] [] t196305 = true := by
  decide +kernel
def t196304 : CertTree := (.conflictDup 0 3 7 10)
theorem t196304_ok : checkTreeNode 11 72 13 [1,7,10,9,5,0,3,12,4,2] [11] [] t196304 = true := by
  decide +kernel
def t196303 : CertTree := (.conflictDup 1 3 4 6)
theorem t196303_ok : checkTreeNode 11 72 13 [1,7,10,9,5,12,3,0,4,2] [11] [] t196303 = true := by
  decide +kernel
def t196302 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196302_ok : checkTreeNode 11 72 13 [1,7,10,9,5,0,3,0,4,2] [12,11] [] t196302 = true := by
  decide +kernel
def t196301 : CertTree := (.conflictDup 1 3 7 10)
theorem t196301_ok : checkTreeNode 11 72 13 [1,7,11,9,5,0,3,12,4,2] [10] [] t196301 = true := by
  decide +kernel
def t196300 : CertTree := (.conflictDup 2 4 4 7)
theorem t196300_ok : checkTreeNode 11 72 13 [1,7,11,9,5,12,3,0,4,2] [10] [] t196300 = true := by
  decide +kernel
def t196299 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196299_ok : checkTreeNode 11 72 13 [1,7,11,9,5,0,3,0,4,2] [12,10] [] t196299 = true := by
  decide +kernel
def t196298 : CertTree := (.conflictDup 4 7 7 10)
theorem t196298_ok : checkTreeNode 11 72 13 [1,7,9,0,5,10,3,12,4,2] [11] [] t196298 = true := by
  decide +kernel
def t196297 : CertTree := (.conflictDup 0 3 3 5)
theorem t196297_ok : checkTreeNode 11 72 13 [1,7,9,12,5,10,3,0,4,2] [11] [] t196297 = true := by
  decide +kernel
def t196296 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t196296_ok : checkTreeNode 11 72 13 [1,7,9,0,5,10,3,0,4,2] [12,11] [] t196296 = true := by
  decide +kernel
def t196295 : CertTree := (.conflictDup 1 3 7 9)
theorem t196295_ok : checkTreeNode 11 72 13 [1,7,9,10,5,0,3,12,4,2] [11] [] t196295 = true := by
  decide +kernel
def t196294 : CertTree := (.conflictDup 3 5 5 7)
theorem t196294_ok : checkTreeNode 11 72 13 [1,7,9,10,5,12,3,0,4,2] [11] [] t196294 = true := by
  decide +kernel
def t196293 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196293_ok : checkTreeNode 11 72 13 [1,7,9,10,5,0,3,0,4,2] [12,11] [] t196293 = true := by
  decide +kernel
def t196292 : CertTree := (.conflictDup 4 7 7 10)
theorem t196292_ok : checkTreeNode 11 72 13 [1,7,0,11,5,10,3,12,4,2] [9] [] t196292 = true := by
  decide +kernel
def t196291 : CertTree := (.advance 5 7 t214486)
theorem t196291_ok : checkTreeNode 11 72 13 [1,7,12,11,5,10,3,0,4,2] [9] [] t196291 = true := by
  dsimp only [t196291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214486_ok]
  decide +kernel
def t196290 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196290_ok : checkTreeNode 11 72 13 [1,7,0,11,5,10,3,0,4,2] [12,9] [] t196290 = true := by
  decide +kernel
def t196289 : CertTree := (.conflictDup 4 6 7 9)
theorem t196289_ok : checkTreeNode 11 72 13 [1,7,0,10,5,11,3,12,4,2] [9] [] t196289 = true := by
  decide +kernel
def t196288 : CertTree := (.conflictDup 1 3 4 7)
theorem t196288_ok : checkTreeNode 11 72 13 [1,7,12,10,5,11,3,0,4,2] [9] [] t196288 = true := by
  decide +kernel
def t196287 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196287_ok : checkTreeNode 11 72 13 [1,7,0,10,5,11,3,0,4,2] [12,9] [] t196287 = true := by
  decide +kernel
def t196286 : CertTree := (.conflictDup 1 3 7 10)
theorem t196286_ok : checkTreeNode 11 72 13 [1,7,11,10,5,0,3,12,4,2] [9] [] t196286 = true := by
  decide +kernel
def t196285 : CertTree := (.conflictDup 3 5 5 7)
theorem t196285_ok : checkTreeNode 11 72 13 [1,7,11,10,5,12,3,0,4,2] [9] [] t196285 = true := by
  decide +kernel
def t196284 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196284_ok : checkTreeNode 11 72 13 [1,7,11,10,5,0,3,0,4,2] [12,9] [] t196284 = true := by
  decide +kernel
def t196283 : CertTree := (.conflictDup 0 3 7 10)
theorem t196283_ok : checkTreeNode 11 72 13 [1,7,10,0,5,11,3,12,4,2] [9] [] t196283 = true := by
  decide +kernel
def t196282 : CertTree := (.conflictDup 1 3 3 5)
theorem t196282_ok : checkTreeNode 11 72 13 [1,7,10,12,5,11,3,0,4,2] [9] [] t196282 = true := by
  decide +kernel
def t196281 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t196281_ok : checkTreeNode 11 72 13 [1,7,10,0,5,11,3,0,4,2] [12,9] [] t196281 = true := by
  decide +kernel
def t196280 : CertTree := (.conflictDup 0 3 7 10)
theorem t196280_ok : checkTreeNode 11 72 13 [1,7,10,11,5,0,3,12,4,2] [9] [] t196280 = true := by
  decide +kernel
def t196279 : CertTree := (.conflictDup 1 3 4 6)
theorem t196279_ok : checkTreeNode 11 72 13 [1,7,10,11,5,12,3,0,4,2] [9] [] t196279 = true := by
  decide +kernel
def t196278 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196278_ok : checkTreeNode 11 72 13 [1,7,10,11,5,0,3,0,4,2] [12,9] [] t196278 = true := by
  decide +kernel
def t167805 : CertTree := (.conflictDup 2 4 7 10)
theorem t167805_ok : checkTreeNode 11 72 12 [1,0,9,8,5,7,3,11,4,2] [] [] t167805 = true := by
  decide +kernel
def t167804 : CertTree := (.conflictDup 0 2 4 6)
theorem t167804_ok : checkTreeNode 11 72 12 [1,11,9,8,5,7,3,0,4,2] [] [] t167804 = true := by
  decide +kernel
def t167803 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167803_ok : checkTreeNode 11 72 12 [1,0,9,8,5,7,3,0,4,2] [11] [] t167803 = true := by
  decide +kernel
def t167802 : CertTree := (.conflictDup 2 4 7 10)
theorem t167802_ok : checkTreeNode 11 72 12 [1,0,8,9,5,7,3,11,4,2] [] [] t167802 = true := by
  decide +kernel
def t167801 : CertTree := (.conflictDup 0 2 4 6)
theorem t167801_ok : checkTreeNode 11 72 12 [1,11,8,9,5,7,3,0,4,2] [] [] t167801 = true := by
  decide +kernel
def t167800 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167800_ok : checkTreeNode 11 72 12 [1,0,8,9,5,7,3,0,4,2] [11] [] t167800 = true := by
  decide +kernel
def t167799 : CertTree := (.conflictDup 4 7 7 9)
theorem t167799_ok : checkTreeNode 11 72 12 [1,8,0,0,5,7,3,11,4,2] [] [] t167799 = true := by
  decide +kernel
def t167798 : CertTree := (.advance 4 6 t196317)
theorem t167798_ok : checkTreeNode 11 72 12 [1,8,0,11,5,7,3,0,4,2] [] [] t167798 = true := by
  dsimp only [t167798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196317_ok]
  decide +kernel
def t167797 : CertTree := (.advance 4 6 t196316)
theorem t167797_ok : checkTreeNode 11 72 12 [1,8,11,0,5,7,3,0,4,2] [] [] t167797 = true := by
  dsimp only [t167797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196316_ok]
  decide +kernel
def t167796 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t167796_ok : checkTreeNode 11 72 12 [1,8,0,0,5,7,3,0,4,2] [11] [] t167796 = true := by
  decide +kernel
def t167795 : CertTree := (.advance 3 5 t196315)
theorem t167795_ok : checkTreeNode 11 72 12 [1,9,0,7,5,8,3,0,4,2] [] [] t167795 = true := by
  dsimp only [t167795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196315_ok]
  decide +kernel
def t167794 : CertTree := (.conflictDup 1 3 7 10)
theorem t167794_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,3,11,4,2] [] [] t167794 = true := by
  decide +kernel
def t167793 : CertTree := (.advance 3 5 t196314)
theorem t167793_ok : checkTreeNode 11 72 12 [1,9,8,7,5,11,3,0,4,2] [] [] t167793 = true := by
  dsimp only [t167793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196314_ok]
  decide +kernel
def t167792 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167792_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,3,0,4,2] [11] [] t167792 = true := by
  decide +kernel
def t167791 : CertTree := (.conflictDup 4 6 7 10)
theorem t167791_ok : checkTreeNode 11 72 12 [1,8,0,7,5,11,3,10,4,2] [] [] t167791 = true := by
  decide +kernel
def t167790 : CertTree := (.conflictDup 1 3 6 10)
theorem t167790_ok : checkTreeNode 11 72 12 [1,8,11,7,5,0,3,10,4,2] [] [] t167790 = true := by
  decide +kernel
def t167789 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t167789_ok : checkTreeNode 11 72 12 [1,8,0,7,5,0,3,10,4,2] [11] [] t167789 = true := by
  decide +kernel
def t167788 : CertTree := (.conflictDup 4 6 7 9)
theorem t167788_ok : checkTreeNode 11 72 12 [1,8,0,7,5,10,3,11,4,2] [] [] t167788 = true := by
  decide +kernel
def t167787 : CertTree := (.conflictDup 2 4 4 7)
theorem t167787_ok : checkTreeNode 11 72 12 [1,8,11,7,5,10,3,0,4,2] [] [] t167787 = true := by
  decide +kernel
def t167786 : CertTree := (.advance 3 5 t196313)
theorem t167786_ok : checkTreeNode 11 72 12 [1,8,0,7,5,10,3,0,4,2] [11] [] t167786 = true := by
  dsimp only [t167786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196313_ok]
  decide +kernel
def t167785 : CertTree := (.conflictDup 2 4 7 10)
theorem t167785_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,3,11,4,2] [] [] t167785 = true := by
  decide +kernel
def t167784 : CertTree := (.conflictDup 0 3 4 7)
theorem t167784_ok : checkTreeNode 11 72 12 [1,8,10,7,5,11,3,0,4,2] [] [] t167784 = true := by
  decide +kernel
def t167783 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167783_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,3,0,4,2] [11] [] t167783 = true := by
  decide +kernel
def t167782 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t167782_ok : checkTreeNode 11 72 12 [1,8,0,7,5,0,3,11,4,2] [10] [] t167782 = true := by
  decide +kernel
def t167781 : CertTree := (.advance 3 5 t196312)
theorem t167781_ok : checkTreeNode 11 72 12 [1,8,0,7,5,11,3,0,4,2] [10] [] t167781 = true := by
  dsimp only [t167781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196312_ok]
  decide +kernel
def t167780 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167780_ok : checkTreeNode 11 72 12 [1,8,11,7,5,0,3,0,4,2] [10] [] t167780 = true := by
  decide +kernel
def t167779 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167779_ok : checkTreeNode 11 72 12 [1,8,0,7,5,0,3,0,4,2] [11,10] [] t167779 = true := by
  decide +kernel
def t167778 : CertTree := (.conflictDup 0 3 7 10)
theorem t167778_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,3,11,4,2] [] [] t167778 = true := by
  decide +kernel
def t167777 : CertTree := (.conflictDup 1 3 4 6)
theorem t167777_ok : checkTreeNode 11 72 12 [1,9,7,8,5,11,3,0,4,2] [] [] t167777 = true := by
  decide +kernel
def t167776 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167776_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,3,0,4,2] [11] [] t167776 = true := by
  decide +kernel
def t167775 : CertTree := (.conflictDup 1 3 7 9)
theorem t167775_ok : checkTreeNode 11 72 12 [1,8,7,0,5,0,3,11,4,2] [10] [] t167775 = true := by
  decide +kernel
def t167774 : CertTree := (.conflictDup 0 3 4 6)
theorem t167774_ok : checkTreeNode 11 72 12 [1,8,7,0,5,11,3,0,4,2] [10] [] t167774 = true := by
  decide +kernel
def t167773 : CertTree := (.conflictDup 0 3 3 5)
theorem t167773_ok : checkTreeNode 11 72 12 [1,8,7,11,5,0,3,0,4,2] [10] [] t167773 = true := by
  decide +kernel
def t167772 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167772_ok : checkTreeNode 11 72 12 [1,8,7,0,5,0,3,0,4,2] [11,10] [] t167772 = true := by
  decide +kernel
def t167771 : CertTree := (.conflictDup 0 3 7 10)
theorem t167771_ok : checkTreeNode 11 72 12 [1,9,7,0,5,0,3,11,4,2] [8] [] t167771 = true := by
  decide +kernel
def t167770 : CertTree := (.conflictDup 1 3 4 6)
theorem t167770_ok : checkTreeNode 11 72 12 [1,9,7,0,5,11,3,0,4,2] [8] [] t167770 = true := by
  decide +kernel
def t167769 : CertTree := (.conflictDup 1 3 3 5)
theorem t167769_ok : checkTreeNode 11 72 12 [1,9,7,11,5,0,3,0,4,2] [8] [] t167769 = true := by
  decide +kernel
def t167768 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167768_ok : checkTreeNode 11 72 12 [1,9,7,0,5,0,3,0,4,2] [11,8] [] t167768 = true := by
  decide +kernel
def t167767 : CertTree := (.conflictDup 4 7 7 10)
theorem t167767_ok : checkTreeNode 11 72 12 [1,7,0,10,5,9,3,11,4,2] [] [] t167767 = true := by
  decide +kernel
def t167766 : CertTree := (.advance 5 7 t196311)
theorem t167766_ok : checkTreeNode 11 72 12 [1,7,11,10,5,9,3,0,4,2] [] [] t167766 = true := by
  dsimp only [t167766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196311_ok]
  decide +kernel
def t167765 : CertTree := (.advance 5 7 t196310)
theorem t167765_ok : checkTreeNode 11 72 12 [1,7,0,10,5,9,3,0,4,2] [11] [] t167765 = true := by
  dsimp only [t167765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196310_ok]
  decide +kernel
def t167764 : CertTree := (.conflictDup 4 7 7 10)
theorem t167764_ok : checkTreeNode 11 72 12 [1,7,0,0,5,9,3,11,4,2] [10] [] t167764 = true := by
  decide +kernel
def t167763 : CertTree := (.advance 5 7 t196309)
theorem t167763_ok : checkTreeNode 11 72 12 [1,7,0,11,5,9,3,0,4,2] [10] [] t167763 = true := by
  dsimp only [t167763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196309_ok]
  decide +kernel
def t167762 : CertTree := (.advance 5 7 t196308)
theorem t167762_ok : checkTreeNode 11 72 12 [1,7,11,0,5,9,3,0,4,2] [10] [] t167762 = true := by
  dsimp only [t167762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196308_ok]
  decide +kernel
def t167761 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t167761_ok : checkTreeNode 11 72 12 [1,7,0,0,5,9,3,0,4,2] [11,10] [] t167761 = true := by
  decide +kernel
def t167760 : CertTree := (.conflictDup 4 6 7 9)
theorem t167760_ok : checkTreeNode 11 72 12 [1,7,0,9,5,10,3,11,4,2] [] [] t167760 = true := by
  decide +kernel
def t167759 : CertTree := (.conflictDup 1 3 4 7)
theorem t167759_ok : checkTreeNode 11 72 12 [1,7,11,9,5,10,3,0,4,2] [] [] t167759 = true := by
  decide +kernel
def t167758 : CertTree := (.branch false t196305 [(2,t196306),(7,t196307)])
theorem t167758_ok : checkTreeNode 11 72 12 [1,7,0,9,5,10,3,0,4,2] [11] [] t167758 = true := by
  dsimp only [t167758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196305_ok,t196306_ok,t196307_ok]
  decide +kernel
def t167757 : CertTree := (.conflictDup 1 3 7 10)
theorem t167757_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,3,11,4,2] [] [] t167757 = true := by
  decide +kernel
def t167756 : CertTree := (.conflictDup 3 5 5 7)
theorem t167756_ok : checkTreeNode 11 72 12 [1,7,10,9,5,11,3,0,4,2] [] [] t167756 = true := by
  decide +kernel
def t167755 : CertTree := (.branch false t196302 [(5,t196303),(7,t196304)])
theorem t167755_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,3,0,4,2] [11] [] t167755 = true := by
  dsimp only [t167755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196302_ok,t196303_ok,t196304_ok]
  decide +kernel
def t167754 : CertTree := (.conflictDup 3 5 6 8)
theorem t167754_ok : checkTreeNode 11 72 12 [1,7,0,9,5,0,3,11,4,2] [10] [] t167754 = true := by
  decide +kernel
def t167753 : CertTree := (.conflictDup 3 5 5 7)
theorem t167753_ok : checkTreeNode 11 72 12 [1,7,0,9,5,11,3,0,4,2] [10] [] t167753 = true := by
  decide +kernel
def t167752 : CertTree := (.branch false t196299 [(5,t196300),(7,t196301)])
theorem t167752_ok : checkTreeNode 11 72 12 [1,7,11,9,5,0,3,0,4,2] [10] [] t167752 = true := by
  dsimp only [t167752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196299_ok,t196300_ok,t196301_ok]
  decide +kernel
def t167751 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167751_ok : checkTreeNode 11 72 12 [1,7,0,9,5,0,3,0,4,2] [11,10] [] t167751 = true := by
  decide +kernel
def t167750 : CertTree := (.conflictDup 0 3 7 10)
theorem t167750_ok : checkTreeNode 11 72 12 [1,7,9,0,5,10,3,11,4,2] [] [] t167750 = true := by
  decide +kernel
def t167749 : CertTree := (.conflictDup 1 3 3 5)
theorem t167749_ok : checkTreeNode 11 72 12 [1,7,9,11,5,10,3,0,4,2] [] [] t167749 = true := by
  decide +kernel
def t167748 : CertTree := (.branch false t196296 [(3,t196297),(7,t196298)])
theorem t167748_ok : checkTreeNode 11 72 12 [1,7,9,0,5,10,3,0,4,2] [11] [] t167748 = true := by
  dsimp only [t167748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196296_ok,t196297_ok,t196298_ok]
  decide +kernel
def t167747 : CertTree := (.conflictDup 0 3 7 10)
theorem t167747_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,3,11,4,2] [] [] t167747 = true := by
  decide +kernel
def t167746 : CertTree := (.conflictDup 2 4 4 7)
theorem t167746_ok : checkTreeNode 11 72 12 [1,7,9,10,5,11,3,0,4,2] [] [] t167746 = true := by
  decide +kernel
def t167745 : CertTree := (.branch false t196293 [(5,t196294),(7,t196295)])
theorem t167745_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,3,0,4,2] [11] [] t167745 = true := by
  dsimp only [t167745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196293_ok,t196294_ok,t196295_ok]
  decide +kernel
def t167744 : CertTree := (.conflictDup 0 3 7 10)
theorem t167744_ok : checkTreeNode 11 72 12 [1,7,9,0,5,0,3,11,4,2] [10] [] t167744 = true := by
  decide +kernel
def t167743 : CertTree := (.conflictDup 1 3 4 6)
theorem t167743_ok : checkTreeNode 11 72 12 [1,7,9,0,5,11,3,0,4,2] [10] [] t167743 = true := by
  decide +kernel
def t167742 : CertTree := (.conflictDup 1 3 3 5)
theorem t167742_ok : checkTreeNode 11 72 12 [1,7,9,11,5,0,3,0,4,2] [10] [] t167742 = true := by
  decide +kernel
def t167741 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167741_ok : checkTreeNode 11 72 12 [1,7,9,0,5,0,3,0,4,2] [11,10] [] t167741 = true := by
  decide +kernel
def t167740 : CertTree := (.conflictDup 4 6 7 9)
theorem t167740_ok : checkTreeNode 11 72 12 [1,7,0,0,5,10,3,11,4,2] [9] [] t167740 = true := by
  decide +kernel
def t167739 : CertTree := (.branch false t196290 [(2,t196291),(7,t196292)])
theorem t167739_ok : checkTreeNode 11 72 12 [1,7,0,11,5,10,3,0,4,2] [9] [] t167739 = true := by
  dsimp only [t167739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196290_ok,t196291_ok,t196292_ok]
  decide +kernel
def t167738 : CertTree := (.conflictDup 1 3 4 7)
theorem t167738_ok : checkTreeNode 11 72 12 [1,7,11,0,5,10,3,0,4,2] [9] [] t167738 = true := by
  decide +kernel
def t167737 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t167737_ok : checkTreeNode 11 72 12 [1,7,0,0,5,10,3,0,4,2] [11,9] [] t167737 = true := by
  decide +kernel
def t167736 : CertTree := (.conflictDup 3 5 7 9)
theorem t167736_ok : checkTreeNode 11 72 12 [1,7,0,10,5,0,3,11,4,2] [9] [] t167736 = true := by
  decide +kernel
def t167735 : CertTree := (.branch false t196287 [(2,t196288),(7,t196289)])
theorem t167735_ok : checkTreeNode 11 72 12 [1,7,0,10,5,11,3,0,4,2] [9] [] t167735 = true := by
  dsimp only [t167735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196287_ok,t196288_ok,t196289_ok]
  decide +kernel
def t167734 : CertTree := (.branch false t196284 [(5,t196285),(7,t196286)])
theorem t167734_ok : checkTreeNode 11 72 12 [1,7,11,10,5,0,3,0,4,2] [9] [] t167734 = true := by
  dsimp only [t167734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196284_ok,t196285_ok,t196286_ok]
  decide +kernel
def t167733 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167733_ok : checkTreeNode 11 72 12 [1,7,0,10,5,0,3,0,4,2] [11,9] [] t167733 = true := by
  decide +kernel
def t167732 : CertTree := (.conflictDup 1 3 7 10)
theorem t167732_ok : checkTreeNode 11 72 12 [1,7,10,0,5,0,3,11,4,2] [9] [] t167732 = true := by
  decide +kernel
def t167731 : CertTree := (.branch false t196281 [(3,t196282),(7,t196283)])
theorem t167731_ok : checkTreeNode 11 72 12 [1,7,10,0,5,11,3,0,4,2] [9] [] t167731 = true := by
  dsimp only [t167731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196281_ok,t196282_ok,t196283_ok]
  decide +kernel
def t167730 : CertTree := (.branch false t196278 [(5,t196279),(7,t196280)])
theorem t167730_ok : checkTreeNode 11 72 12 [1,7,10,11,5,0,3,0,4,2] [9] [] t167730 = true := by
  dsimp only [t167730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196278_ok,t196279_ok,t196280_ok]
  decide +kernel
def t167729 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167729_ok : checkTreeNode 11 72 12 [1,7,10,0,5,0,3,0,4,2] [11,9] [] t167729 = true := by
  decide +kernel
def t131194 : CertTree := (.branch false t167803 [(1,t167804),(7,t167805)])
theorem t131194_ok : checkTreeNode 11 72 11 [1,0,9,8,5,7,3,0,4,2] [] [] t131194 = true := by
  dsimp only [t131194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167803_ok,t167804_ok,t167805_ok]
  decide +kernel
def t131193 : CertTree := (.branch false t167800 [(1,t167801),(7,t167802)])
theorem t131193_ok : checkTreeNode 11 72 11 [1,0,8,9,5,7,3,0,4,2] [] [] t131193 = true := by
  dsimp only [t131193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167800_ok,t167801_ok,t167802_ok]
  decide +kernel
def t131192 : CertTree := (.branch false t167796 [(2,t167797),(3,t167798),(7,t167799)])
theorem t131192_ok : checkTreeNode 11 72 11 [1,8,0,0,5,7,3,0,4,2] [] [] t131192 = true := by
  dsimp only [t131192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167796_ok,t167797_ok,t167798_ok,t167799_ok]
  decide +kernel
def t131191 : CertTree := (.advance 5 7 t167795)
theorem t131191_ok : checkTreeNode 11 72 11 [1,9,0,7,5,8,3,0,4,2] [] [] t131191 = true := by
  dsimp only [t131191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167795_ok]
  decide +kernel
def t131190 : CertTree := (.branch false t167792 [(5,t167793),(7,t167794)])
theorem t131190_ok : checkTreeNode 11 72 11 [1,9,8,7,5,0,3,0,4,2] [] [] t131190 = true := by
  dsimp only [t131190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167792_ok,t167793_ok,t167794_ok]
  decide +kernel
def t131189 : CertTree := (.branch false t167789 [(2,t167790),(5,t167791)])
theorem t131189_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,3,10,4,2] [] [] t131189 = true := by
  dsimp only [t131189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167789_ok,t167790_ok,t167791_ok]
  decide +kernel
def t131188 : CertTree := (.branch false t167786 [(2,t167787),(7,t167788)])
theorem t131188_ok : checkTreeNode 11 72 11 [1,8,0,7,5,10,3,0,4,2] [] [] t131188 = true := by
  dsimp only [t131188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167786_ok,t167787_ok,t167788_ok]
  decide +kernel
def t131187 : CertTree := (.branch false t167783 [(5,t167784),(7,t167785)])
theorem t131187_ok : checkTreeNode 11 72 11 [1,8,10,7,5,0,3,0,4,2] [] [] t131187 = true := by
  dsimp only [t131187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167783_ok,t167784_ok,t167785_ok]
  decide +kernel
def t131186 : CertTree := (.branch false t167779 [(2,t167780),(5,t167781),(7,t167782)])
theorem t131186_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,3,0,4,2] [10] [] t131186 = true := by
  dsimp only [t131186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167779_ok,t167780_ok,t167781_ok,t167782_ok]
  decide +kernel
def t131185 : CertTree := (.conflictDup 4 6 7 9)
theorem t131185_ok : checkTreeNode 11 72 11 [1,0,7,8,5,9,3,10,4,2] [] [] t131185 = true := by
  decide +kernel
def t131184 : CertTree := (.conflictDup 1 3 4 7)
theorem t131184_ok : checkTreeNode 11 72 11 [1,10,7,8,5,9,3,0,4,2] [] [] t131184 = true := by
  decide +kernel
def t131183 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131183_ok : checkTreeNode 11 72 11 [1,0,7,8,5,9,3,0,4,2] [10] [] t131183 = true := by
  decide +kernel
def t131182 : CertTree := (.branch false t167776 [(5,t167777),(7,t167778)])
theorem t131182_ok : checkTreeNode 11 72 11 [1,9,7,8,5,0,3,0,4,2] [] [] t131182 = true := by
  dsimp only [t131182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167776_ok,t167777_ok,t167778_ok]
  decide +kernel
def t131181 : CertTree := (.conflictDup 0 3 7 10)
theorem t131181_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,3,10,4,2] [] [] t131181 = true := by
  decide +kernel
def t131180 : CertTree := (.conflictDup 1 3 4 6)
theorem t131180_ok : checkTreeNode 11 72 11 [1,8,7,0,5,10,3,0,4,2] [] [] t131180 = true := by
  decide +kernel
def t131179 : CertTree := (.conflictDup 1 3 3 5)
theorem t131179_ok : checkTreeNode 11 72 11 [1,8,7,10,5,0,3,0,4,2] [] [] t131179 = true := by
  decide +kernel
def t131178 : CertTree := (.branch false t167772 [(3,t167773),(5,t167774),(7,t167775)])
theorem t131178_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,3,0,4,2] [10] [] t131178 = true := by
  dsimp only [t131178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167772_ok,t167773_ok,t167774_ok,t167775_ok]
  decide +kernel
def t131177 : CertTree := (.conflictDup 4 6 7 9)
theorem t131177_ok : checkTreeNode 11 72 11 [1,0,7,0,5,9,3,10,4,2] [8] [] t131177 = true := by
  decide +kernel
def t131176 : CertTree := (.conflictDup 2 4 4 7)
theorem t131176_ok : checkTreeNode 11 72 11 [1,0,7,10,5,9,3,0,4,2] [8] [] t131176 = true := by
  decide +kernel
def t131175 : CertTree := (.conflictDup 1 3 4 7)
theorem t131175_ok : checkTreeNode 11 72 11 [1,10,7,0,5,9,3,0,4,2] [8] [] t131175 = true := by
  decide +kernel
def t131174 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131174_ok : checkTreeNode 11 72 11 [1,0,7,0,5,9,3,0,4,2] [10,8] [] t131174 = true := by
  decide +kernel
def t131173 : CertTree := (.branch false t167768 [(3,t167769),(5,t167770),(7,t167771)])
theorem t131173_ok : checkTreeNode 11 72 11 [1,9,7,0,5,0,3,0,4,2] [8] [] t131173 = true := by
  dsimp only [t131173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167768_ok,t167769_ok,t167770_ok,t167771_ok]
  decide +kernel
def t131172 : CertTree := (.conflictDup 4 6 7 10)
theorem t131172_ok : checkTreeNode 11 72 11 [1,7,0,0,5,10,3,9,4,2] [] [] t131172 = true := by
  decide +kernel
def t131171 : CertTree := (.conflictDup 3 5 7 10)
theorem t131171_ok : checkTreeNode 11 72 11 [1,7,0,10,5,0,3,9,4,2] [] [] t131171 = true := by
  decide +kernel
def t131170 : CertTree := (.conflictDup 0 3 6 10)
theorem t131170_ok : checkTreeNode 11 72 11 [1,7,10,0,5,0,3,9,4,2] [] [] t131170 = true := by
  decide +kernel
def t131169 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t131169_ok : checkTreeNode 11 72 11 [1,7,0,0,5,0,3,9,4,2] [10] [] t131169 = true := by
  decide +kernel
def t131168 : CertTree := (.conflictDup 4 6 7 9)
theorem t131168_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,3,10,4,2] [] [] t131168 = true := by
  decide +kernel
def t131167 : CertTree := (.branch false t167765 [(2,t167766),(7,t167767)])
theorem t131167_ok : checkTreeNode 11 72 11 [1,7,0,10,5,9,3,0,4,2] [] [] t131167 = true := by
  dsimp only [t131167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167765_ok,t167766_ok,t167767_ok]
  decide +kernel
def t131166 : CertTree := (.conflictDup 1 3 4 7)
theorem t131166_ok : checkTreeNode 11 72 11 [1,7,10,0,5,9,3,0,4,2] [] [] t131166 = true := by
  decide +kernel
def t131165 : CertTree := (.branch false t167761 [(2,t167762),(3,t167763),(7,t167764)])
theorem t131165_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,3,0,4,2] [10] [] t131165 = true := by
  dsimp only [t131165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167761_ok,t167762_ok,t167763_ok,t167764_ok]
  decide +kernel
def t131164 : CertTree := (.conflictDup 3 5 7 9)
theorem t131164_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,3,10,4,2] [] [] t131164 = true := by
  decide +kernel
def t131163 : CertTree := (.branch false t167758 [(2,t167759),(7,t167760)])
theorem t131163_ok : checkTreeNode 11 72 11 [1,7,0,9,5,10,3,0,4,2] [] [] t131163 = true := by
  dsimp only [t131163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167758_ok,t167759_ok,t167760_ok]
  decide +kernel
def t131162 : CertTree := (.branch false t167755 [(5,t167756),(7,t167757)])
theorem t131162_ok : checkTreeNode 11 72 11 [1,7,10,9,5,0,3,0,4,2] [] [] t131162 = true := by
  dsimp only [t131162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167755_ok,t167756_ok,t167757_ok]
  decide +kernel
def t131161 : CertTree := (.branch false t167751 [(2,t167752),(5,t167753),(7,t167754)])
theorem t131161_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,3,0,4,2] [10] [] t131161 = true := by
  dsimp only [t131161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167751_ok,t167752_ok,t167753_ok,t167754_ok]
  decide +kernel
def t131160 : CertTree := (.conflictDup 1 3 7 10)
theorem t131160_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,3,10,4,2] [] [] t131160 = true := by
  decide +kernel
def t131159 : CertTree := (.branch false t167748 [(3,t167749),(7,t167750)])
theorem t131159_ok : checkTreeNode 11 72 11 [1,7,9,0,5,10,3,0,4,2] [] [] t131159 = true := by
  dsimp only [t131159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167748_ok,t167749_ok,t167750_ok]
  decide +kernel
def t131158 : CertTree := (.branch false t167745 [(5,t167746),(7,t167747)])
theorem t131158_ok : checkTreeNode 11 72 11 [1,7,9,10,5,0,3,0,4,2] [] [] t131158 = true := by
  dsimp only [t131158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167745_ok,t167746_ok,t167747_ok]
  decide +kernel
def t131157 : CertTree := (.branch false t167741 [(3,t167742),(5,t167743),(7,t167744)])
theorem t131157_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,3,0,4,2] [10] [] t131157 = true := by
  dsimp only [t131157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167741_ok,t167742_ok,t167743_ok,t167744_ok]
  decide +kernel
def t131156 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t131156_ok : checkTreeNode 11 72 11 [1,7,0,0,5,0,3,10,4,2] [9] [] t131156 = true := by
  decide +kernel
def t131155 : CertTree := (.branch false t167737 [(2,t167738),(3,t167739),(7,t167740)])
theorem t131155_ok : checkTreeNode 11 72 11 [1,7,0,0,5,10,3,0,4,2] [9] [] t131155 = true := by
  dsimp only [t131155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167737_ok,t167738_ok,t167739_ok,t167740_ok]
  decide +kernel
def t131154 : CertTree := (.branch false t167733 [(2,t167734),(5,t167735),(7,t167736)])
theorem t131154_ok : checkTreeNode 11 72 11 [1,7,0,10,5,0,3,0,4,2] [9] [] t131154 = true := by
  dsimp only [t131154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167733_ok,t167734_ok,t167735_ok,t167736_ok]
  decide +kernel
def t131153 : CertTree := (.branch false t167729 [(3,t167730),(5,t167731),(7,t167732)])
theorem t131153_ok : checkTreeNode 11 72 11 [1,7,10,0,5,0,3,0,4,2] [9] [] t131153 = true := by
  dsimp only [t131153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167729_ok,t167730_ok,t167731_ok,t167732_ok]
  decide +kernel
def t131152 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t131152_ok : checkTreeNode 11 72 11 [1,7,0,0,5,0,3,0,4,2] [10,9] [] t131152 = true := by
  decide +kernel
def t91479 : CertTree := (.conflictDup 4 7 7 10)
theorem t91479_ok : checkTreeNode 11 72 10 [1,0,0,8,5,7,3,9,4,2] [] [] t91479 = true := by
  decide +kernel
def t91478 : CertTree := (.advance 5 7 t131194)
theorem t91478_ok : checkTreeNode 11 72 10 [1,0,9,8,5,7,3,0,4,2] [] [] t91478 = true := by
  dsimp only [t91478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131194_ok]
  decide +kernel
def t91477 : CertTree := (.conflictDup 0 2 5 7)
theorem t91477_ok : checkTreeNode 11 72 10 [1,9,0,8,5,7,3,0,4,2] [] [] t91477 = true := by
  decide +kernel
def t91476 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t91476_ok : checkTreeNode 11 72 10 [1,0,0,8,5,7,3,0,4,2] [9] [] t91476 = true := by
  decide +kernel
def t91475 : CertTree := (.conflictDup 4 7 7 10)
theorem t91475_ok : checkTreeNode 11 72 10 [1,0,8,0,5,7,3,9,4,2] [] [] t91475 = true := by
  decide +kernel
def t91474 : CertTree := (.advance 5 7 t131193)
theorem t91474_ok : checkTreeNode 11 72 10 [1,0,8,9,5,7,3,0,4,2] [] [] t91474 = true := by
  dsimp only [t91474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131193_ok]
  decide +kernel
def t91473 : CertTree := (.conflictDup 0 2 5 7)
theorem t91473_ok : checkTreeNode 11 72 10 [1,9,8,0,5,7,3,0,4,2] [] [] t91473 = true := by
  decide +kernel
def t91472 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1883122082),(1,p 0x10840a1082)] [])
theorem t91472_ok : checkTreeNode 11 72 10 [1,0,8,0,5,7,3,0,4,2] [9] [] t91472 = true := by
  decide +kernel
def t91471 : CertTree := (.advance 5 7 t131192)
theorem t91471_ok : checkTreeNode 11 72 10 [1,8,0,0,5,7,3,0,4,2] [] [] t91471 = true := by
  dsimp only [t91471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131192_ok]
  decide +kernel
def t91470 : CertTree := (.conflictDup 4 6 7 9)
theorem t91470_ok : checkTreeNode 11 72 10 [1,0,0,7,5,8,3,9,4,2] [] [] t91470 = true := by
  decide +kernel
def t91469 : CertTree := (.conflictDup 2 4 4 7)
theorem t91469_ok : checkTreeNode 11 72 10 [1,0,9,7,5,8,3,0,4,2] [] [] t91469 = true := by
  decide +kernel
def t91468 : CertTree := (.advance 0 2 t131191)
theorem t91468_ok : checkTreeNode 11 72 10 [1,9,0,7,5,8,3,0,4,2] [] [] t91468 = true := by
  dsimp only [t91468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131191_ok]
  decide +kernel
def t91467 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t91467_ok : checkTreeNode 11 72 10 [1,0,0,7,5,8,3,0,4,2] [9] [] t91467 = true := by
  decide +kernel
def t91466 : CertTree := (.conflictDup 2 4 7 10)
theorem t91466_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,3,9,4,2] [] [] t91466 = true := by
  decide +kernel
def t91465 : CertTree := (.conflictDup 3 5 5 7)
theorem t91465_ok : checkTreeNode 11 72 10 [1,0,8,7,5,9,3,0,4,2] [] [] t91465 = true := by
  decide +kernel
def t91464 : CertTree := (.advance 0 2 t131190)
theorem t91464_ok : checkTreeNode 11 72 10 [1,9,8,7,5,0,3,0,4,2] [] [] t91464 = true := by
  dsimp only [t91464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131190_ok]
  decide +kernel
def t91463 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91463_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,3,0,4,2] [9] [] t91463 = true := by
  decide +kernel
def t91462 : CertTree := (.branch false t131186 [(2,t131187),(5,t131188),(7,t131189)])
theorem t91462_ok : checkTreeNode 11 72 10 [1,8,0,7,5,0,3,0,4,2] [] [] t91462 = true := by
  dsimp only [t91462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131186_ok,t131187_ok,t131188_ok,t131189_ok]
  decide +kernel
def t91461 : CertTree := (.conflictDup 4 6 7 10)
theorem t91461_ok : checkTreeNode 11 72 10 [1,0,7,0,5,9,3,8,4,2] [] [] t91461 = true := by
  decide +kernel
def t91460 : CertTree := (.conflictDup 3 5 7 10)
theorem t91460_ok : checkTreeNode 11 72 10 [1,0,7,9,5,0,3,8,4,2] [] [] t91460 = true := by
  decide +kernel
def t91459 : CertTree := (.conflictDup 0 3 6 10)
theorem t91459_ok : checkTreeNode 11 72 10 [1,9,7,0,5,0,3,8,4,2] [] [] t91459 = true := by
  decide +kernel
def t91458 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91458_ok : checkTreeNode 11 72 10 [1,0,7,0,5,0,3,8,4,2] [9] [] t91458 = true := by
  decide +kernel
def t91457 : CertTree := (.conflictDup 4 6 7 9)
theorem t91457_ok : checkTreeNode 11 72 10 [1,0,7,0,5,8,3,9,4,2] [] [] t91457 = true := by
  decide +kernel
def t91456 : CertTree := (.conflictDup 2 4 4 7)
theorem t91456_ok : checkTreeNode 11 72 10 [1,0,7,9,5,8,3,0,4,2] [] [] t91456 = true := by
  decide +kernel
def t91455 : CertTree := (.conflictDup 1 3 4 7)
theorem t91455_ok : checkTreeNode 11 72 10 [1,9,7,0,5,8,3,0,4,2] [] [] t91455 = true := by
  decide +kernel
def t91454 : CertTree := (.dual 9998 [(517,p 0x2a520e290612828f1c83162882),(862,p 0xa92838b10830e1882),(1207,p 0x10840a1082)] [])
theorem t91454_ok : checkTreeNode 11 72 10 [1,0,7,0,5,8,3,0,4,2] [9] [] t91454 = true := by
  decide +kernel
def t91453 : CertTree := (.conflictDup 2 4 7 10)
theorem t91453_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,3,9,4,2] [] [] t91453 = true := by
  decide +kernel
def t91452 : CertTree := (.branch false t131183 [(1,t131184),(7,t131185)])
theorem t91452_ok : checkTreeNode 11 72 10 [1,0,7,8,5,9,3,0,4,2] [] [] t91452 = true := by
  dsimp only [t91452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131183_ok,t131184_ok,t131185_ok]
  decide +kernel
def t91451 : CertTree := (.advance 0 2 t131182)
theorem t91451_ok : checkTreeNode 11 72 10 [1,9,7,8,5,0,3,0,4,2] [] [] t91451 = true := by
  dsimp only [t91451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131182_ok]
  decide +kernel
def t91450 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91450_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,3,0,4,2] [9] [] t91450 = true := by
  decide +kernel
def t91449 : CertTree := (.branch false t131178 [(3,t131179),(5,t131180),(7,t131181)])
theorem t91449_ok : checkTreeNode 11 72 10 [1,8,7,0,5,0,3,0,4,2] [] [] t91449 = true := by
  dsimp only [t91449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131178_ok,t131179_ok,t131180_ok,t131181_ok]
  decide +kernel
def t91448 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91448_ok : checkTreeNode 11 72 10 [1,0,7,0,5,0,3,9,4,2] [8] [] t91448 = true := by
  decide +kernel
def t91447 : CertTree := (.branch false t131174 [(1,t131175),(3,t131176),(7,t131177)])
theorem t91447_ok : checkTreeNode 11 72 10 [1,0,7,0,5,9,3,0,4,2] [8] [] t91447 = true := by
  dsimp only [t91447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131174_ok,t131175_ok,t131176_ok,t131177_ok]
  decide +kernel
def t91446 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91446_ok : checkTreeNode 11 72 10 [1,0,7,9,5,0,3,0,4,2] [8] [] t91446 = true := by
  decide +kernel
def t91445 : CertTree := (.advance 0 2 t131173)
theorem t91445_ok : checkTreeNode 11 72 10 [1,9,7,0,5,0,3,0,4,2] [8] [] t91445 = true := by
  dsimp only [t91445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131173_ok]
  decide +kernel
def t91444 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91444_ok : checkTreeNode 11 72 10 [1,0,7,0,5,0,3,0,4,2] [9,8] [] t91444 = true := by
  decide +kernel
def t91443 : CertTree := (.branch false t131169 [(2,t131170),(3,t131171),(5,t131172)])
theorem t91443_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,3,9,4,2] [] [] t91443 = true := by
  dsimp only [t91443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131169_ok,t131170_ok,t131171_ok,t131172_ok]
  decide +kernel
def t91442 : CertTree := (.branch false t131165 [(2,t131166),(3,t131167),(7,t131168)])
theorem t91442_ok : checkTreeNode 11 72 10 [1,7,0,0,5,9,3,0,4,2] [] [] t91442 = true := by
  dsimp only [t91442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131165_ok,t131166_ok,t131167_ok,t131168_ok]
  decide +kernel
def t91441 : CertTree := (.branch false t131161 [(2,t131162),(5,t131163),(7,t131164)])
theorem t91441_ok : checkTreeNode 11 72 10 [1,7,0,9,5,0,3,0,4,2] [] [] t91441 = true := by
  dsimp only [t91441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131161_ok,t131162_ok,t131163_ok,t131164_ok]
  decide +kernel
def t91440 : CertTree := (.branch false t131157 [(3,t131158),(5,t131159),(7,t131160)])
theorem t91440_ok : checkTreeNode 11 72 10 [1,7,9,0,5,0,3,0,4,2] [] [] t91440 = true := by
  dsimp only [t91440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131157_ok,t131158_ok,t131159_ok,t131160_ok]
  decide +kernel
def t91439 : CertTree := (.branch false t131152 [(2,t131153),(3,t131154),(5,t131155),(7,t131156)])
theorem t91439_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,3,0,4,2] [9] [] t91439 = true := by
  dsimp only [t91439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131152_ok,t131153_ok,t131154_ok,t131155_ok,t131156_ok]
  decide +kernel
def t55236 : CertTree := (.conflictDup 4 6 7 10)
theorem t55236_ok : checkTreeNode 11 72 9 [1,0,0,0,5,8,3,7,4,2] [] [] t55236 = true := by
  decide +kernel
def t55235 : CertTree := (.conflictDup 3 5 7 10)
theorem t55235_ok : checkTreeNode 11 72 9 [1,0,0,8,5,0,3,7,4,2] [] [] t55235 = true := by
  decide +kernel
def t55234 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t55234_ok : checkTreeNode 11 72 9 [1,0,8,0,5,0,3,7,4,2] [] [] t55234 = true := by
  decide +kernel
def t55233 : CertTree := (.dual 5 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6),(1,p 0x18c61218c6)] [])
theorem t55233_ok : checkTreeNode 11 72 9 [1,8,0,0,5,0,3,7,4,2] [] [] t55233 = true := by
  decide +kernel
def t55232 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t55232_ok : checkTreeNode 11 72 9 [1,0,0,0,5,0,3,7,4,2] [8] [] t55232 = true := by
  decide +kernel
def t55231 : CertTree := (.conflictDup 4 6 7 9)
theorem t55231_ok : checkTreeNode 11 72 9 [1,0,0,0,5,7,3,8,4,2] [] [] t55231 = true := by
  decide +kernel
def t55230 : CertTree := (.branch false t91476 [(1,t91477),(2,t91478),(7,t91479)])
theorem t55230_ok : checkTreeNode 11 72 9 [1,0,0,8,5,7,3,0,4,2] [] [] t55230 = true := by
  dsimp only [t55230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91476_ok,t91477_ok,t91478_ok,t91479_ok]
  decide +kernel
def t55229 : CertTree := (.branch false t91472 [(1,t91473),(3,t91474),(7,t91475)])
theorem t55229_ok : checkTreeNode 11 72 9 [1,0,8,0,5,7,3,0,4,2] [] [] t55229 = true := by
  dsimp only [t55229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91472_ok,t91473_ok,t91474_ok,t91475_ok]
  decide +kernel
def t55228 : CertTree := (.advance 0 2 t91471)
theorem t55228_ok : checkTreeNode 11 72 9 [1,8,0,0,5,7,3,0,4,2] [] [] t55228 = true := by
  dsimp only [t55228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91471_ok]
  decide +kernel
def t55227 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t55227_ok : checkTreeNode 11 72 9 [1,0,0,0,5,7,3,0,4,2] [8] [] t55227 = true := by
  decide +kernel
def t55226 : CertTree := (.conflictDup 3 5 7 9)
theorem t55226_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,3,8,4,2] [] [] t55226 = true := by
  decide +kernel
def t55225 : CertTree := (.branch false t91467 [(1,t91468),(2,t91469),(7,t91470)])
theorem t55225_ok : checkTreeNode 11 72 9 [1,0,0,7,5,8,3,0,4,2] [] [] t55225 = true := by
  dsimp only [t55225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91467_ok,t91468_ok,t91469_ok,t91470_ok]
  decide +kernel
def t55224 : CertTree := (.branch false t91463 [(1,t91464),(5,t91465),(7,t91466)])
theorem t55224_ok : checkTreeNode 11 72 9 [1,0,8,7,5,0,3,0,4,2] [] [] t55224 = true := by
  dsimp only [t55224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91463_ok,t91464_ok,t91465_ok,t91466_ok]
  decide +kernel
def t55223 : CertTree := (.advance 0 2 t91462)
theorem t55223_ok : checkTreeNode 11 72 9 [1,8,0,7,5,0,3,0,4,2] [] [] t55223 = true := by
  dsimp only [t55223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91462_ok]
  decide +kernel
def t55222 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t55222_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,3,0,4,2] [8] [] t55222 = true := by
  decide +kernel
def t55221 : CertTree := (.branch false t91458 [(1,t91459),(3,t91460),(5,t91461)])
theorem t55221_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,3,8,4,2] [] [] t55221 = true := by
  dsimp only [t55221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91458_ok,t91459_ok,t91460_ok,t91461_ok]
  decide +kernel
def t55220 : CertTree := (.branch false t91454 [(1,t91455),(3,t91456),(7,t91457)])
theorem t55220_ok : checkTreeNode 11 72 9 [1,0,7,0,5,8,3,0,4,2] [] [] t55220 = true := by
  dsimp only [t55220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91454_ok,t91455_ok,t91456_ok,t91457_ok]
  decide +kernel
def t55219 : CertTree := (.branch false t91450 [(1,t91451),(5,t91452),(7,t91453)])
theorem t55219_ok : checkTreeNode 11 72 9 [1,0,7,8,5,0,3,0,4,2] [] [] t55219 = true := by
  dsimp only [t55219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91450_ok,t91451_ok,t91452_ok,t91453_ok]
  decide +kernel
def t55218 : CertTree := (.advance 0 2 t91449)
theorem t55218_ok : checkTreeNode 11 72 9 [1,8,7,0,5,0,3,0,4,2] [] [] t55218 = true := by
  dsimp only [t55218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91449_ok]
  decide +kernel
def t55217 : CertTree := (.branch false t91444 [(1,t91445),(3,t91446),(5,t91447),(7,t91448)])
theorem t55217_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,3,0,4,2] [8] [] t55217 = true := by
  dsimp only [t55217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91444_ok,t91445_ok,t91446_ok,t91447_ok,t91448_ok]
  decide +kernel
def t55216 : CertTree := (.branch false t91439 [(2,t91440),(3,t91441),(5,t91442),(7,t91443)])
theorem t55216_ok : checkTreeNode 11 72 9 [1,7,0,0,5,0,3,0,4,2] [] [] t55216 = true := by
  dsimp only [t55216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91439_ok,t91440_ok,t91441_ok,t91442_ok,t91443_ok]
  decide +kernel
def t28475 : CertTree := (.branch false t55232 [(1,t55233),(2,t55234),(3,t55235),(5,t55236)])
theorem t28475_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,3,7,4,2] [] [] t28475 = true := by
  dsimp only [t28475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55232_ok,t55233_ok,t55234_ok,t55235_ok,t55236_ok]
  decide +kernel
def t28474 : CertTree := (.branch false t55227 [(1,t55228),(2,t55229),(3,t55230),(7,t55231)])
theorem t28474_ok : checkTreeNode 11 72 8 [1,0,0,0,5,7,3,0,4,2] [] [] t28474 = true := by
  dsimp only [t28474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55227_ok,t55228_ok,t55229_ok,t55230_ok,t55231_ok]
  decide +kernel
def t28473 : CertTree := (.branch false t55222 [(1,t55223),(2,t55224),(5,t55225),(7,t55226)])
theorem t28473_ok : checkTreeNode 11 72 8 [1,0,0,7,5,0,3,0,4,2] [] [] t28473 = true := by
  dsimp only [t28473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55222_ok,t55223_ok,t55224_ok,t55225_ok,t55226_ok]
  decide +kernel
def t28472 : CertTree := (.branch false t55217 [(1,t55218),(3,t55219),(5,t55220),(7,t55221)])
theorem t28472_ok : checkTreeNode 11 72 8 [1,0,7,0,5,0,3,0,4,2] [] [] t28472 = true := by
  dsimp only [t28472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55217_ok,t55218_ok,t55219_ok,t55220_ok,t55221_ok]
  decide +kernel
def t28471 : CertTree := (.advance 0 2 t55216)
theorem t28471_ok : checkTreeNode 11 72 8 [1,7,0,0,5,0,3,0,4,2] [] [] t28471 = true := by
  dsimp only [t28471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55216_ok]
  decide +kernel
def t28470 : CertTree := (.dual 10002 [(1667,p 0xa94838f1cc51a58e1882),(1666,p 0x18c61238a1082)] [])
theorem t28470_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,3,0,4,2] [7] [] t28470 = true := by
  decide +kernel
def t11884 : CertTree := (.branch false t28470 [(1,t28471),(2,t28472),(3,t28473),(5,t28474),(7,t28475)])
theorem t11884_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,3,0,4,2] [] [] t11884 = true := by
  dsimp only [t11884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28470_ok,t28471_ok,t28472_ok,t28473_ok,t28474_ok,t28475_ok]
  decide +kernel
def t3750 : CertTree := (.advance 8 10 t11884)
theorem t3750_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,3,0,4,2] [] [] t3750 = true := by
  dsimp only [t3750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11884_ok]
  decide +kernel
end Pure11L72
