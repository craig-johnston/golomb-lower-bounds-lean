import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209040 : CertTree := (.conflictDup 2 4 8 11)
theorem t209040_ok : checkTreeNode 12 85 16 [1,3,6,15,7,11,12,8,5,14,2] [] [] t209040 = true := by
  decide +kernel
def t209039 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209039_ok : checkTreeNode 12 85 16 [1,3,6,0,7,11,12,8,5,14,2] [15] [] t209039 = true := by
  decide +kernel
def t209038 : CertTree := (.conflictDup 2 5 7 10)
theorem t209038_ok : checkTreeNode 12 85 16 [1,3,6,15,7,14,8,12,5,11,2] [] [] t209038 = true := by
  decide +kernel
def t209037 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209037_ok : checkTreeNode 12 85 16 [1,3,6,0,7,14,8,12,5,11,2] [15] [] t209037 = true := by
  decide +kernel
def t204519 : CertTree := (.conflictDup 5 7 7 9)
theorem t204519_ok : checkTreeNode 12 85 15 [1,3,6,0,8,12,7,14,5,11,2] [] [] t204519 = true := by
  decide +kernel
def t204518 : CertTree := (.conflictDup 2 4 4 6)
theorem t204518_ok : checkTreeNode 12 85 15 [1,3,6,14,8,12,7,0,5,11,2] [] [] t204518 = true := by
  decide +kernel
def t204517 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t204517_ok : checkTreeNode 12 85 15 [1,3,6,0,8,12,7,0,5,11,2] [14] [] t204517 = true := by
  decide +kernel
def t204516 : CertTree := (.conflictDup 5 7 8 10)
theorem t204516_ok : checkTreeNode 12 85 15 [1,3,6,0,11,7,12,8,5,14,2] [] [] t204516 = true := by
  decide +kernel
def t204515 : CertTree := (.conflictDup 3 5 6 9)
theorem t204515_ok : checkTreeNode 12 85 15 [1,3,6,14,11,7,12,8,5,0,2] [] [] t204515 = true := by
  decide +kernel
def t204514 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204514_ok : checkTreeNode 12 85 15 [1,3,6,0,11,7,12,8,5,0,2] [14] [] t204514 = true := by
  decide +kernel
def t204513 : CertTree := (.branch false t209039 [(3,t209040)])
theorem t204513_ok : checkTreeNode 12 85 15 [1,3,6,0,7,11,12,8,5,14,2] [] [] t204513 = true := by
  dsimp only [t204513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209039_ok,t209040_ok]
  decide +kernel
def t204512 : CertTree := (.conflictDup 2 4 6 8)
theorem t204512_ok : checkTreeNode 12 85 15 [1,3,6,14,7,11,12,8,5,0,2] [] [] t204512 = true := by
  decide +kernel
def t204511 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204511_ok : checkTreeNode 12 85 15 [1,3,6,0,7,11,12,8,5,0,2] [14] [] t204511 = true := by
  decide +kernel
def t204510 : CertTree := (.branch false t209037 [(3,t209038)])
theorem t204510_ok : checkTreeNode 12 85 15 [1,3,6,0,7,14,8,12,5,11,2] [] [] t204510 = true := by
  dsimp only [t204510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209037_ok,t209038_ok]
  decide +kernel
def t204509 : CertTree := (.conflictDup 1 5 7 11)
theorem t204509_ok : checkTreeNode 12 85 15 [1,3,6,14,7,0,8,12,5,11,2] [] [] t204509 = true := by
  decide +kernel
def t204508 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204508_ok : checkTreeNode 12 85 15 [1,3,6,0,7,0,8,12,5,11,2] [14] [] t204508 = true := by
  decide +kernel
def t204507 : CertTree := (.conflictDup 4 6 7 9)
theorem t204507_ok : checkTreeNode 12 85 15 [1,3,6,0,7,12,8,14,5,11,2] [] [] t204507 = true := by
  decide +kernel
def t204506 : CertTree := (.conflictDup 2 4 5 7)
theorem t204506_ok : checkTreeNode 12 85 15 [1,3,6,14,7,12,8,0,5,11,2] [] [] t204506 = true := by
  decide +kernel
def t204505 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t204505_ok : checkTreeNode 12 85 15 [1,3,6,0,7,12,8,0,5,11,2] [14] [] t204505 = true := by
  decide +kernel
def t193420 : CertTree := (.branch false t204517 [(3,t204518),(7,t204519)])
theorem t193420_ok : checkTreeNode 12 85 14 [1,3,6,0,8,12,7,0,5,11,2] [] [] t193420 = true := by
  dsimp only [t193420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204517_ok,t204518_ok,t204519_ok]
  decide +kernel
def t193419 : CertTree := (.conflictDup 4 7 7 10)
theorem t193419_ok : checkTreeNode 12 85 14 [1,3,6,0,8,13,7,11,5,12,2] [] [] t193419 = true := by
  decide +kernel
def t193418 : CertTree := (.conflictDup 2 4 8 11)
theorem t193418_ok : checkTreeNode 12 85 14 [1,3,6,13,8,0,7,11,5,12,2] [] [] t193418 = true := by
  decide +kernel
def t193417 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t193417_ok : checkTreeNode 12 85 14 [1,3,6,0,8,0,7,11,5,12,2] [13] [] t193417 = true := by
  decide +kernel
def t193416 : CertTree := (.conflictDup 4 6 8 11)
theorem t193416_ok : checkTreeNode 12 85 14 [1,3,6,0,8,12,7,11,5,13,2] [] [] t193416 = true := by
  decide +kernel
def t193415 : CertTree := (.conflictDup 0 4 6 9)
theorem t193415_ok : checkTreeNode 12 85 14 [1,3,6,13,8,12,7,11,5,0,2] [] [] t193415 = true := by
  decide +kernel
def t193414 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193414_ok : checkTreeNode 12 85 14 [1,3,6,0,8,12,7,11,5,0,2] [13] [] t193414 = true := by
  decide +kernel
def t193413 : CertTree := (.branch false t204514 [(3,t204515),(9,t204516)])
theorem t193413_ok : checkTreeNode 12 85 14 [1,3,6,0,11,7,12,8,5,0,2] [] [] t193413 = true := by
  dsimp only [t193413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204514_ok,t204515_ok,t204516_ok]
  decide +kernel
def t193412 : CertTree := (.conflictDup 5 7 9 11)
theorem t193412_ok : checkTreeNode 12 85 14 [1,3,6,0,11,7,8,12,5,13,2] [] [] t193412 = true := by
  decide +kernel
def t193411 : CertTree := (.dual 8 [(2,p 0x2e5a92)] [])
theorem t193411_ok : checkTreeNode 12 85 14 [1,3,6,13,11,7,8,12,5,0,2] [] [] t193411 = true := by
  decide +kernel
def t193410 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193410_ok : checkTreeNode 12 85 14 [1,3,6,0,11,7,8,12,5,0,2] [13] [] t193410 = true := by
  decide +kernel
def t193409 : CertTree := (.conflictDup 4 6 9 11)
theorem t193409_ok : checkTreeNode 12 85 14 [1,3,6,0,8,7,12,11,5,13,2] [] [] t193409 = true := by
  decide +kernel
def t193408 : CertTree := (.conflictDup 3 6 6 9)
theorem t193408_ok : checkTreeNode 12 85 14 [1,3,6,13,8,7,12,11,5,0,2] [] [] t193408 = true := by
  decide +kernel
def t193407 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193407_ok : checkTreeNode 12 85 14 [1,3,6,0,8,7,12,11,5,0,2] [13] [] t193407 = true := by
  decide +kernel
def t193406 : CertTree := (.conflictDup 4 6 9 11)
theorem t193406_ok : checkTreeNode 12 85 14 [1,3,6,0,8,7,11,12,5,13,2] [] [] t193406 = true := by
  decide +kernel
def t193405 : CertTree := (.conflictDup 3 6 6 9)
theorem t193405_ok : checkTreeNode 12 85 14 [1,3,6,13,8,7,11,12,5,0,2] [] [] t193405 = true := by
  decide +kernel
def t193404 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193404_ok : checkTreeNode 12 85 14 [1,3,6,0,8,7,11,12,5,0,2] [13] [] t193404 = true := by
  decide +kernel
def t193403 : CertTree := (.branch false t204511 [(3,t204512),(9,t204513)])
theorem t193403_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,12,8,5,0,2] [] [] t193403 = true := by
  dsimp only [t193403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204511_ok,t204512_ok,t204513_ok]
  decide +kernel
def t193402 : CertTree := (.branch false t204508 [(3,t204509),(5,t204510)])
theorem t193402_ok : checkTreeNode 12 85 14 [1,3,6,0,7,0,8,12,5,11,2] [] [] t193402 = true := by
  dsimp only [t193402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204508_ok,t204509_ok,t204510_ok]
  decide +kernel
def t193401 : CertTree := (.branch false t204505 [(3,t204506),(7,t204507)])
theorem t193401_ok : checkTreeNode 12 85 14 [1,3,6,0,7,12,8,0,5,11,2] [] [] t193401 = true := by
  dsimp only [t193401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204505_ok,t204506_ok,t204507_ok]
  decide +kernel
def t193400 : CertTree := (.conflictDup 6 8 8 11)
theorem t193400_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,8,12,5,13,2] [] [] t193400 = true := by
  decide +kernel
def t193399 : CertTree := (.conflictDup 3 5 6 8)
theorem t193399_ok : checkTreeNode 12 85 14 [1,3,6,13,7,11,8,12,5,0,2] [] [] t193399 = true := by
  decide +kernel
def t193398 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193398_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,8,12,5,0,2] [13] [] t193398 = true := by
  decide +kernel
def t193397 : CertTree := (.conflictDup 4 6 9 11)
theorem t193397_ok : checkTreeNode 12 85 14 [1,3,6,0,7,8,12,11,5,13,2] [] [] t193397 = true := by
  decide +kernel
def t193396 : CertTree := (.conflictDup 3 6 6 9)
theorem t193396_ok : checkTreeNode 12 85 14 [1,3,6,13,7,8,12,11,5,0,2] [] [] t193396 = true := by
  decide +kernel
def t193395 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193395_ok : checkTreeNode 12 85 14 [1,3,6,0,7,8,12,11,5,0,2] [13] [] t193395 = true := by
  decide +kernel
def t193394 : CertTree := (.conflictDup 4 6 9 11)
theorem t193394_ok : checkTreeNode 12 85 14 [1,3,6,0,7,8,11,12,5,13,2] [] [] t193394 = true := by
  decide +kernel
def t193393 : CertTree := (.conflictDup 3 6 6 9)
theorem t193393_ok : checkTreeNode 12 85 14 [1,3,6,13,7,8,11,12,5,0,2] [] [] t193393 = true := by
  decide +kernel
def t193392 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193392_ok : checkTreeNode 12 85 14 [1,3,6,0,7,8,11,12,5,0,2] [13] [] t193392 = true := by
  decide +kernel
def t170497 : CertTree := (.conflictDup 4 6 8 11)
theorem t170497_ok : checkTreeNode 12 85 13 [1,3,6,0,11,8,7,0,5,12,2] [] [] t170497 = true := by
  decide +kernel
def t170496 : CertTree := (.conflictDup 4 6 6 8)
theorem t170496_ok : checkTreeNode 12 85 13 [1,3,6,0,11,8,7,12,5,0,2] [] [] t170496 = true := by
  decide +kernel
def t170495 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t170495_ok : checkTreeNode 12 85 13 [1,3,6,12,11,8,7,0,5,0,2] [] [] t170495 = true := by
  decide +kernel
def t170494 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170494_ok : checkTreeNode 12 85 13 [1,3,6,0,11,8,7,0,5,0,2] [12] [] t170494 = true := by
  decide +kernel
def t170493 : CertTree := (.dual 5 [(1,p 0x3c631458841842082102),(2,p 0x318c)] [])
theorem t170493_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,7,12,5,11,2] [] [] t170493 = true := by
  decide +kernel
def t170492 : CertTree := (.advance 9 11 t193420)
theorem t170492_ok : checkTreeNode 12 85 13 [1,3,6,0,8,12,7,0,5,11,2] [] [] t170492 = true := by
  dsimp only [t170492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193420_ok]
  decide +kernel
def t170491 : CertTree := (.conflictDup 2 4 8 11)
theorem t170491_ok : checkTreeNode 12 85 13 [1,3,6,12,8,0,7,0,5,11,2] [] [] t170491 = true := by
  decide +kernel
def t170490 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t170490_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,7,0,5,11,2] [12] [] t170490 = true := by
  decide +kernel
def t170489 : CertTree := (.branch false t193417 [(3,t193418),(5,t193419)])
theorem t170489_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,7,11,5,12,2] [] [] t170489 = true := by
  dsimp only [t170489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193417_ok,t193418_ok,t193419_ok]
  decide +kernel
def t170488 : CertTree := (.branch false t193414 [(3,t193415),(9,t193416)])
theorem t170488_ok : checkTreeNode 12 85 13 [1,3,6,0,8,12,7,11,5,0,2] [] [] t170488 = true := by
  dsimp only [t170488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193414_ok,t193415_ok,t193416_ok]
  decide +kernel
def t170487 : CertTree := (.conflictDup 2 4 6 8)
theorem t170487_ok : checkTreeNode 12 85 13 [1,3,6,12,8,0,7,11,5,0,2] [] [] t170487 = true := by
  decide +kernel
def t170486 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t170486_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,7,11,5,0,2] [12] [] t170486 = true := by
  decide +kernel
def t170485 : CertTree := (.conflictDup 4 6 8 11)
theorem t170485_ok : checkTreeNode 12 85 13 [1,3,6,0,8,11,7,0,5,12,2] [] [] t170485 = true := by
  decide +kernel
def t170484 : CertTree := (.conflictDup 4 6 6 8)
theorem t170484_ok : checkTreeNode 12 85 13 [1,3,6,0,8,11,7,12,5,0,2] [] [] t170484 = true := by
  decide +kernel
def t170483 : CertTree := (.conflictDup 2 4 5 7)
theorem t170483_ok : checkTreeNode 12 85 13 [1,3,6,12,8,11,7,0,5,0,2] [] [] t170483 = true := by
  decide +kernel
def t170482 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170482_ok : checkTreeNode 12 85 13 [1,3,6,0,8,11,7,0,5,0,2] [12] [] t170482 = true := by
  decide +kernel
def t170481 : CertTree := (.conflictDup 6 8 8 11)
theorem t170481_ok : checkTreeNode 12 85 13 [1,3,6,0,0,7,11,8,5,12,2] [] [] t170481 = true := by
  decide +kernel
def t170480 : CertTree := (.conflictDup 4 6 6 8)
theorem t170480_ok : checkTreeNode 12 85 13 [1,3,6,0,12,7,11,8,5,0,2] [] [] t170480 = true := by
  decide +kernel
def t170479 : CertTree := (.conflictDup 2 4 5 7)
theorem t170479_ok : checkTreeNode 12 85 13 [1,3,6,12,0,7,11,8,5,0,2] [] [] t170479 = true := by
  decide +kernel
def t170478 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t170478_ok : checkTreeNode 12 85 13 [1,3,6,0,0,7,11,8,5,0,2] [12] [] t170478 = true := by
  decide +kernel
def t170477 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170477_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,0,8,5,12,2] [] [] t170477 = true := by
  decide +kernel
def t170476 : CertTree := (.advance 7 9 t193413)
theorem t170476_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,12,8,5,0,2] [] [] t170476 = true := by
  dsimp only [t170476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193413_ok]
  decide +kernel
def t170475 : CertTree := (.conflictDup 2 4 4 6)
theorem t170475_ok : checkTreeNode 12 85 13 [1,3,6,12,11,7,0,8,5,0,2] [] [] t170475 = true := by
  decide +kernel
def t170474 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170474_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,0,8,5,0,2] [12] [] t170474 = true := by
  decide +kernel
def t170473 : CertTree := (.conflictDup 6 8 8 11)
theorem t170473_ok : checkTreeNode 12 85 13 [1,3,6,0,0,7,8,11,5,12,2] [] [] t170473 = true := by
  decide +kernel
def t170472 : CertTree := (.conflictDup 4 6 6 8)
theorem t170472_ok : checkTreeNode 12 85 13 [1,3,6,0,12,7,8,11,5,0,2] [] [] t170472 = true := by
  decide +kernel
def t170471 : CertTree := (.dual 4 [(1,p 0x172d491a2948)] [])
theorem t170471_ok : checkTreeNode 12 85 13 [1,3,6,12,0,7,8,11,5,0,2] [] [] t170471 = true := by
  decide +kernel
def t170470 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t170470_ok : checkTreeNode 12 85 13 [1,3,6,0,0,7,8,11,5,0,2] [12] [] t170470 = true := by
  decide +kernel
def t170469 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t170469_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,8,0,5,12,2] [] [] t170469 = true := by
  decide +kernel
def t170468 : CertTree := (.branch false t193410 [(3,t193411),(9,t193412)])
theorem t170468_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,8,12,5,0,2] [] [] t170468 = true := by
  dsimp only [t170468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193410_ok,t193411_ok,t193412_ok]
  decide +kernel
def t170467 : CertTree := (.conflictDup 2 4 4 6)
theorem t170467_ok : checkTreeNode 12 85 13 [1,3,6,12,11,7,8,0,5,0,2] [] [] t170467 = true := by
  decide +kernel
def t170466 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170466_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,8,0,5,0,2] [12] [] t170466 = true := by
  decide +kernel
def t170465 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170465_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,0,11,5,12,2] [] [] t170465 = true := by
  decide +kernel
def t170464 : CertTree := (.branch false t193407 [(3,t193408),(9,t193409)])
theorem t170464_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,12,11,5,0,2] [] [] t170464 = true := by
  dsimp only [t170464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193407_ok,t193408_ok,t193409_ok]
  decide +kernel
def t170463 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t170463_ok : checkTreeNode 12 85 13 [1,3,6,12,8,7,0,11,5,0,2] [] [] t170463 = true := by
  decide +kernel
def t170462 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170462_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,0,11,5,0,2] [12] [] t170462 = true := by
  decide +kernel
def t170461 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t170461_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,11,0,5,12,2] [] [] t170461 = true := by
  decide +kernel
def t170460 : CertTree := (.branch false t193404 [(3,t193405),(9,t193406)])
theorem t170460_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,11,12,5,0,2] [] [] t170460 = true := by
  dsimp only [t170460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193404_ok,t193405_ok,t193406_ok]
  decide +kernel
def t170459 : CertTree := (.conflictDup 2 4 5 7)
theorem t170459_ok : checkTreeNode 12 85 13 [1,3,6,12,8,7,11,0,5,0,2] [] [] t170459 = true := by
  decide +kernel
def t170458 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170458_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,11,0,5,0,2] [12] [] t170458 = true := by
  decide +kernel
def t170457 : CertTree := (.conflictDup 6 8 8 11)
theorem t170457_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,11,8,5,12,2] [] [] t170457 = true := by
  decide +kernel
def t170456 : CertTree := (.conflictDup 4 6 6 8)
theorem t170456_ok : checkTreeNode 12 85 13 [1,3,6,0,7,12,11,8,5,0,2] [] [] t170456 = true := by
  decide +kernel
def t170455 : CertTree := (.conflictDup 3 5 6 8)
theorem t170455_ok : checkTreeNode 12 85 13 [1,3,6,12,7,0,11,8,5,0,2] [] [] t170455 = true := by
  decide +kernel
def t170454 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t170454_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,11,8,5,0,2] [12] [] t170454 = true := by
  decide +kernel
def t170453 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170453_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,0,8,5,12,2] [] [] t170453 = true := by
  decide +kernel
def t170452 : CertTree := (.advance 7 9 t193403)
theorem t170452_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,12,8,5,0,2] [] [] t170452 = true := by
  dsimp only [t170452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193403_ok]
  decide +kernel
def t170451 : CertTree := (.conflictDup 2 4 4 6)
theorem t170451_ok : checkTreeNode 12 85 13 [1,3,6,12,7,11,0,8,5,0,2] [] [] t170451 = true := by
  decide +kernel
def t170450 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170450_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,0,8,5,0,2] [12] [] t170450 = true := by
  decide +kernel
def t170449 : CertTree := (.advance 9 11 t193402)
theorem t170449_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,8,12,5,11,2] [] [] t170449 = true := by
  dsimp only [t170449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193402_ok]
  decide +kernel
def t170448 : CertTree := (.advance 9 11 t193401)
theorem t170448_ok : checkTreeNode 12 85 13 [1,3,6,0,7,12,8,0,5,11,2] [] [] t170448 = true := by
  dsimp only [t170448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193401_ok]
  decide +kernel
def t170447 : CertTree := (.conflictDup 2 4 8 11)
theorem t170447_ok : checkTreeNode 12 85 13 [1,3,6,12,7,0,8,0,5,11,2] [] [] t170447 = true := by
  decide +kernel
def t170446 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t170446_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,8,0,5,11,2] [12] [] t170446 = true := by
  decide +kernel
def t170445 : CertTree := (.conflictDup 6 8 8 11)
theorem t170445_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,8,11,5,12,2] [] [] t170445 = true := by
  decide +kernel
def t170444 : CertTree := (.conflictDup 4 6 6 8)
theorem t170444_ok : checkTreeNode 12 85 13 [1,3,6,0,7,12,8,11,5,0,2] [] [] t170444 = true := by
  decide +kernel
def t170443 : CertTree := (.conflictDup 3 5 6 8)
theorem t170443_ok : checkTreeNode 12 85 13 [1,3,6,12,7,0,8,11,5,0,2] [] [] t170443 = true := by
  decide +kernel
def t170442 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t170442_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,8,11,5,0,2] [12] [] t170442 = true := by
  decide +kernel
def t170441 : CertTree := (.conflictDup 5 7 8 11)
theorem t170441_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,8,0,5,12,2] [] [] t170441 = true := by
  decide +kernel
def t170440 : CertTree := (.branch false t193398 [(3,t193399),(9,t193400)])
theorem t170440_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,8,12,5,0,2] [] [] t170440 = true := by
  dsimp only [t170440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193398_ok,t193399_ok,t193400_ok]
  decide +kernel
def t170439 : CertTree := (.conflictDup 3 5 5 7)
theorem t170439_ok : checkTreeNode 12 85 13 [1,3,6,12,7,11,8,0,5,0,2] [] [] t170439 = true := by
  decide +kernel
def t170438 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170438_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,8,0,5,0,2] [12] [] t170438 = true := by
  decide +kernel
def t170437 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170437_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,0,11,5,12,2] [] [] t170437 = true := by
  decide +kernel
def t170436 : CertTree := (.branch false t193395 [(3,t193396),(9,t193397)])
theorem t170436_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,12,11,5,0,2] [] [] t170436 = true := by
  dsimp only [t170436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193395_ok,t193396_ok,t193397_ok]
  decide +kernel
def t170435 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t170435_ok : checkTreeNode 12 85 13 [1,3,6,12,7,8,0,11,5,0,2] [] [] t170435 = true := by
  decide +kernel
def t170434 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170434_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,0,11,5,0,2] [12] [] t170434 = true := by
  decide +kernel
def t170433 : CertTree := (.conflictDup 5 7 8 11)
theorem t170433_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,11,0,5,12,2] [] [] t170433 = true := by
  decide +kernel
def t170432 : CertTree := (.branch false t193392 [(3,t193393),(9,t193394)])
theorem t170432_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,11,12,5,0,2] [] [] t170432 = true := by
  dsimp only [t170432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193392_ok,t193393_ok,t193394_ok]
  decide +kernel
def t170431 : CertTree := (.conflictDup 3 5 5 7)
theorem t170431_ok : checkTreeNode 12 85 13 [1,3,6,12,7,8,11,0,5,0,2] [] [] t170431 = true := by
  decide +kernel
def t170430 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170430_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,11,0,5,0,2] [12] [] t170430 = true := by
  decide +kernel
def t135428 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t135428_ok : checkTreeNode 12 85 12 [1,3,6,0,0,8,7,0,5,11,2] [] [] t135428 = true := by
  decide +kernel
def t135427 : CertTree := (.dual 11 [(2,p 0x172d491e58841842082102),(1,p 0x172949162108)] [])
theorem t135427_ok : checkTreeNode 12 85 12 [1,3,6,0,0,8,7,11,5,0,2] [] [] t135427 = true := by
  decide +kernel
def t135426 : CertTree := (.branch false t170494 [(3,t170495),(7,t170496),(9,t170497)])
theorem t135426_ok : checkTreeNode 12 85 12 [1,3,6,0,11,8,7,0,5,0,2] [] [] t135426 = true := by
  dsimp only [t135426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170494_ok,t170495_ok,t170496_ok,t170497_ok]
  decide +kernel
def t135425 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c3c62902946),(1,p 0x2e5a924c841c314a)] [])
theorem t135425_ok : checkTreeNode 12 85 12 [1,3,6,11,0,8,7,0,5,0,2] [] [] t135425 = true := by
  decide +kernel
def t135424 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t135424_ok : checkTreeNode 12 85 12 [1,3,6,0,0,8,7,0,5,0,2] [11] [] t135424 = true := by
  decide +kernel
def t135423 : CertTree := (.branch false t170490 [(3,t170491),(5,t170492),(7,t170493)])
theorem t135423_ok : checkTreeNode 12 85 12 [1,3,6,0,8,0,7,0,5,11,2] [] [] t135423 = true := by
  dsimp only [t135423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170490_ok,t170491_ok,t170492_ok,t170493_ok]
  decide +kernel
def t135422 : CertTree := (.branch false t170486 [(3,t170487),(5,t170488),(9,t170489)])
theorem t135422_ok : checkTreeNode 12 85 12 [1,3,6,0,8,0,7,11,5,0,2] [] [] t135422 = true := by
  dsimp only [t135422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170486_ok,t170487_ok,t170488_ok,t170489_ok]
  decide +kernel
def t135421 : CertTree := (.branch false t170482 [(3,t170483),(7,t170484),(9,t170485)])
theorem t135421_ok : checkTreeNode 12 85 12 [1,3,6,0,8,11,7,0,5,0,2] [] [] t135421 = true := by
  dsimp only [t135421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170482_ok,t170483_ok,t170484_ok,t170485_ok]
  decide +kernel
def t135420 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t135420_ok : checkTreeNode 12 85 12 [1,3,6,11,8,0,7,0,5,0,2] [] [] t135420 = true := by
  decide +kernel
def t135419 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t135419_ok : checkTreeNode 12 85 12 [1,3,6,0,8,0,7,0,5,0,2] [11] [] t135419 = true := by
  decide +kernel
def t135418 : CertTree := (.conflictDup 7 9 9 11)
theorem t135418_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,0,8,5,11,2] [] [] t135418 = true := by
  decide +kernel
def t135417 : CertTree := (.branch false t170478 [(3,t170479),(4,t170480),(9,t170481)])
theorem t135417_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,11,8,5,0,2] [] [] t135417 = true := by
  dsimp only [t135417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170478_ok,t170479_ok,t170480_ok,t170481_ok]
  decide +kernel
def t135416 : CertTree := (.branch false t170474 [(3,t170475),(6,t170476),(9,t170477)])
theorem t135416_ok : checkTreeNode 12 85 12 [1,3,6,0,11,7,0,8,5,0,2] [] [] t135416 = true := by
  dsimp only [t135416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170474_ok,t170475_ok,t170476_ok,t170477_ok]
  decide +kernel
def t135415 : CertTree := (.dual 10003 [(556,p 0xb96a48b520992730f18a40a51852882942),(1111,p 0x2e5a922d482641cc3462902946)] [])
theorem t135415_ok : checkTreeNode 12 85 12 [1,3,6,11,0,7,0,8,5,0,2] [] [] t135415 = true := by
  decide +kernel
def t135414 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t135414_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,0,8,5,0,2] [11] [] t135414 = true := by
  decide +kernel
def t135413 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t135413_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,8,0,5,11,2] [] [] t135413 = true := by
  decide +kernel
def t135412 : CertTree := (.branch false t170470 [(3,t170471),(4,t170472),(9,t170473)])
theorem t135412_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,8,11,5,0,2] [] [] t135412 = true := by
  dsimp only [t135412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170470_ok,t170471_ok,t170472_ok,t170473_ok]
  decide +kernel
def t135411 : CertTree := (.branch false t170466 [(3,t170467),(7,t170468),(9,t170469)])
theorem t135411_ok : checkTreeNode 12 85 12 [1,3,6,0,11,7,8,0,5,0,2] [] [] t135411 = true := by
  dsimp only [t135411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170466_ok,t170467_ok,t170468_ok,t170469_ok]
  decide +kernel
def t135410 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c3c62902946),(1,p 0x2e5a924c841c314a)] [])
theorem t135410_ok : checkTreeNode 12 85 12 [1,3,6,11,0,7,8,0,5,0,2] [] [] t135410 = true := by
  decide +kernel
def t135409 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t135409_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,8,0,5,0,2] [11] [] t135409 = true := by
  decide +kernel
def t135408 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t135408_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,0,0,5,11,2] [] [] t135408 = true := by
  decide +kernel
def t135407 : CertTree := (.branch false t170462 [(3,t170463),(6,t170464),(9,t170465)])
theorem t135407_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,0,11,5,0,2] [] [] t135407 = true := by
  dsimp only [t135407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170462_ok,t170463_ok,t170464_ok,t170465_ok]
  decide +kernel
def t135406 : CertTree := (.branch false t170458 [(3,t170459),(7,t170460),(9,t170461)])
theorem t135406_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,11,0,5,0,2] [] [] t135406 = true := by
  dsimp only [t135406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170458_ok,t170459_ok,t170460_ok,t170461_ok]
  decide +kernel
def t135405 : CertTree := (.dual 10001 [(241,p 0x2e5a925d320e60e728739039c6),(964,p 0xb96a4974c839839ca),(60,p 0xb96a4954c839839ca),(181,p 0xb96a49344839839ca),(120,p 0x5cb5248a239cc),(121,p 0xb5288a239cc)] [])
theorem t135405_ok : checkTreeNode 12 85 12 [1,3,6,11,8,7,0,0,5,0,2] [] [] t135405 = true := by
  decide +kernel
def t135404 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t135404_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,0,0,5,0,2] [11] [] t135404 = true := by
  decide +kernel
def t135403 : CertTree := (.conflictDup 7 9 9 11)
theorem t135403_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,0,8,5,11,2] [] [] t135403 = true := by
  decide +kernel
def t135402 : CertTree := (.branch false t170454 [(3,t170455),(5,t170456),(9,t170457)])
theorem t135402_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,11,8,5,0,2] [] [] t135402 = true := by
  dsimp only [t135402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170454_ok,t170455_ok,t170456_ok,t170457_ok]
  decide +kernel
def t135401 : CertTree := (.branch false t170450 [(3,t170451),(6,t170452),(9,t170453)])
theorem t135401_ok : checkTreeNode 12 85 12 [1,3,6,0,7,11,0,8,5,0,2] [] [] t135401 = true := by
  dsimp only [t135401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170450_ok,t170451_ok,t170452_ok,t170453_ok]
  decide +kernel
def t135400 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t135400_ok : checkTreeNode 12 85 12 [1,3,6,11,7,0,0,8,5,0,2] [] [] t135400 = true := by
  decide +kernel
def t135399 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t135399_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,0,8,5,0,2] [11] [] t135399 = true := by
  decide +kernel
def t135398 : CertTree := (.branch false t170446 [(3,t170447),(5,t170448),(7,t170449)])
theorem t135398_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,8,0,5,11,2] [] [] t135398 = true := by
  dsimp only [t135398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170446_ok,t170447_ok,t170448_ok,t170449_ok]
  decide +kernel
def t135397 : CertTree := (.branch false t170442 [(3,t170443),(5,t170444),(9,t170445)])
theorem t135397_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,8,11,5,0,2] [] [] t135397 = true := by
  dsimp only [t135397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170442_ok,t170443_ok,t170444_ok,t170445_ok]
  decide +kernel
def t135396 : CertTree := (.branch false t170438 [(3,t170439),(7,t170440),(9,t170441)])
theorem t135396_ok : checkTreeNode 12 85 12 [1,3,6,0,7,11,8,0,5,0,2] [] [] t135396 = true := by
  dsimp only [t135396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170438_ok,t170439_ok,t170440_ok,t170441_ok]
  decide +kernel
def t135395 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t135395_ok : checkTreeNode 12 85 12 [1,3,6,11,7,0,8,0,5,0,2] [] [] t135395 = true := by
  decide +kernel
def t135394 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t135394_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,8,0,5,0,2] [11] [] t135394 = true := by
  decide +kernel
def t135393 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t135393_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,0,0,5,11,2] [] [] t135393 = true := by
  decide +kernel
def t135392 : CertTree := (.branch false t170434 [(3,t170435),(6,t170436),(9,t170437)])
theorem t135392_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,0,11,5,0,2] [] [] t135392 = true := by
  dsimp only [t135392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170434_ok,t170435_ok,t170436_ok,t170437_ok]
  decide +kernel
def t135391 : CertTree := (.branch false t170430 [(3,t170431),(7,t170432),(9,t170433)])
theorem t135391_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,11,0,5,0,2] [] [] t135391 = true := by
  dsimp only [t135391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170430_ok,t170431_ok,t170432_ok,t170433_ok]
  decide +kernel
def t135390 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t135390_ok : checkTreeNode 12 85 12 [1,3,6,11,7,8,0,0,5,0,2] [] [] t135390 = true := by
  decide +kernel
def t135389 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t135389_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,0,0,5,0,2] [11] [] t135389 = true := by
  decide +kernel
def t97100 : CertTree := (.branch false t135424 [(3,t135425),(4,t135426),(7,t135427),(9,t135428)])
theorem t97100_ok : checkTreeNode 12 85 11 [1,3,6,0,0,8,7,0,5,0,2] [] [] t97100 = true := by
  dsimp only [t97100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135424_ok,t135425_ok,t135426_ok,t135427_ok,t135428_ok]
  decide +kernel
def t97099 : CertTree := (.branch false t135419 [(3,t135420),(5,t135421),(7,t135422),(9,t135423)])
theorem t97099_ok : checkTreeNode 12 85 11 [1,3,6,0,8,0,7,0,5,0,2] [] [] t97099 = true := by
  dsimp only [t97099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135419_ok,t135420_ok,t135421_ok,t135422_ok,t135423_ok]
  decide +kernel
def t97098 : CertTree := (.branch false t135414 [(3,t135415),(4,t135416),(6,t135417),(9,t135418)])
theorem t97098_ok : checkTreeNode 12 85 11 [1,3,6,0,0,7,0,8,5,0,2] [] [] t97098 = true := by
  dsimp only [t97098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135414_ok,t135415_ok,t135416_ok,t135417_ok,t135418_ok]
  decide +kernel
def t97097 : CertTree := (.branch false t135409 [(3,t135410),(4,t135411),(7,t135412),(9,t135413)])
theorem t97097_ok : checkTreeNode 12 85 11 [1,3,6,0,0,7,8,0,5,0,2] [] [] t97097 = true := by
  dsimp only [t97097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135409_ok,t135410_ok,t135411_ok,t135412_ok,t135413_ok]
  decide +kernel
def t97096 : CertTree := (.branch false t135404 [(3,t135405),(6,t135406),(7,t135407),(9,t135408)])
theorem t97096_ok : checkTreeNode 12 85 11 [1,3,6,0,8,7,0,0,5,0,2] [] [] t97096 = true := by
  dsimp only [t97096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135404_ok,t135405_ok,t135406_ok,t135407_ok,t135408_ok]
  decide +kernel
def t97095 : CertTree := (.branch false t135399 [(3,t135400),(5,t135401),(6,t135402),(9,t135403)])
theorem t97095_ok : checkTreeNode 12 85 11 [1,3,6,0,7,0,0,8,5,0,2] [] [] t97095 = true := by
  dsimp only [t97095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135399_ok,t135400_ok,t135401_ok,t135402_ok,t135403_ok]
  decide +kernel
def t97094 : CertTree := (.branch false t135394 [(3,t135395),(5,t135396),(7,t135397),(9,t135398)])
theorem t97094_ok : checkTreeNode 12 85 11 [1,3,6,0,7,0,8,0,5,0,2] [] [] t97094 = true := by
  dsimp only [t97094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135394_ok,t135395_ok,t135396_ok,t135397_ok,t135398_ok]
  decide +kernel
def t97093 : CertTree := (.branch false t135389 [(3,t135390),(6,t135391),(7,t135392),(9,t135393)])
theorem t97093_ok : checkTreeNode 12 85 11 [1,3,6,0,7,8,0,0,5,0,2] [] [] t97093 = true := by
  dsimp only [t97093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135389_ok,t135390_ok,t135391_ok,t135392_ok,t135393_ok]
  decide +kernel
def t59512 : CertTree := (.advance 0 3 t97100)
theorem t59512_ok : checkTreeNode 12 85 10 [1,3,6,0,0,8,7,0,5,0,2] [] [] t59512 = true := by
  dsimp only [t59512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97100_ok]
  decide +kernel
def t59511 : CertTree := (.advance 0 3 t97099)
theorem t59511_ok : checkTreeNode 12 85 10 [1,3,6,0,8,0,7,0,5,0,2] [] [] t59511 = true := by
  dsimp only [t59511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97099_ok]
  decide +kernel
def t59510 : CertTree := (.advance 0 3 t97098)
theorem t59510_ok : checkTreeNode 12 85 10 [1,3,6,0,0,7,0,8,5,0,2] [] [] t59510 = true := by
  dsimp only [t59510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97098_ok]
  decide +kernel
def t59509 : CertTree := (.advance 0 3 t97097)
theorem t59509_ok : checkTreeNode 12 85 10 [1,3,6,0,0,7,8,0,5,0,2] [] [] t59509 = true := by
  dsimp only [t59509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97097_ok]
  decide +kernel
def t59508 : CertTree := (.advance 0 3 t97096)
theorem t59508_ok : checkTreeNode 12 85 10 [1,3,6,0,8,7,0,0,5,0,2] [] [] t59508 = true := by
  dsimp only [t59508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97096_ok]
  decide +kernel
def t59507 : CertTree := (.advance 0 3 t97095)
theorem t59507_ok : checkTreeNode 12 85 10 [1,3,6,0,7,0,0,8,5,0,2] [] [] t59507 = true := by
  dsimp only [t59507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97095_ok]
  decide +kernel
def t59506 : CertTree := (.advance 0 3 t97094)
theorem t59506_ok : checkTreeNode 12 85 10 [1,3,6,0,7,0,8,0,5,0,2] [] [] t59506 = true := by
  dsimp only [t59506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97094_ok]
  decide +kernel
def t59505 : CertTree := (.advance 0 3 t97093)
theorem t59505_ok : checkTreeNode 12 85 10 [1,3,6,0,7,8,0,0,5,0,2] [] [] t59505 = true := by
  dsimp only [t59505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97093_ok]
  decide +kernel
def t31516 : CertTree := (.conflictDup 0 3 9 11)
theorem t31516_ok : checkTreeNode 12 85 9 [1,3,6,0,0,0,7,0,5,8,2] [] [] t31516 = true := by
  decide +kernel
def t31515 : CertTree := (.dual 9998 [(588,p 0x172d4916a40a51c9a268a41852082902),(588,p 0xb96a48b52099e58a41842082102),(1177,p 0xb5286962108),(588,p 0x1a294a)] [])
theorem t31515_ok : checkTreeNode 12 85 9 [1,3,6,0,0,0,7,8,5,0,2] [] [] t31515 = true := by
  decide +kernel
def t31514 : CertTree := (.advance 1 3 t59512)
theorem t31514_ok : checkTreeNode 12 85 9 [1,3,6,0,0,8,7,0,5,0,2] [] [] t31514 = true := by
  dsimp only [t31514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59512_ok]
  decide +kernel
def t31513 : CertTree := (.advance 1 3 t59511)
theorem t31513_ok : checkTreeNode 12 85 9 [1,3,6,0,8,0,7,0,5,0,2] [] [] t31513 = true := by
  dsimp only [t31513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59511_ok]
  decide +kernel
def t31512 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t31512_ok : checkTreeNode 12 85 9 [1,3,6,8,0,0,7,0,5,0,2] [] [] t31512 = true := by
  decide +kernel
def t31511 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t31511_ok : checkTreeNode 12 85 9 [1,3,6,0,0,0,7,0,5,0,2] [8] [] t31511 = true := by
  decide +kernel
def t31510 : CertTree := (.conflictDup 0 3 9 11)
theorem t31510_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,0,0,5,8,2] [] [] t31510 = true := by
  decide +kernel
def t31509 : CertTree := (.advance 1 3 t59510)
theorem t31509_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,0,8,5,0,2] [] [] t31509 = true := by
  dsimp only [t31509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59510_ok]
  decide +kernel
def t31508 : CertTree := (.advance 1 3 t59509)
theorem t31508_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,8,0,5,0,2] [] [] t31508 = true := by
  dsimp only [t31508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59509_ok]
  decide +kernel
def t31507 : CertTree := (.advance 1 3 t59508)
theorem t31507_ok : checkTreeNode 12 85 9 [1,3,6,0,8,7,0,0,5,0,2] [] [] t31507 = true := by
  dsimp only [t31507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59508_ok]
  decide +kernel
def t31506 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31506_ok : checkTreeNode 12 85 9 [1,3,6,8,0,7,0,0,5,0,2] [] [] t31506 = true := by
  decide +kernel
def t31505 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t31505_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,0,0,5,0,2] [8] [] t31505 = true := by
  decide +kernel
def t31504 : CertTree := (.conflictDup 0 3 9 11)
theorem t31504_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,0,0,5,8,2] [] [] t31504 = true := by
  decide +kernel
def t31503 : CertTree := (.advance 1 3 t59507)
theorem t31503_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,0,8,5,0,2] [] [] t31503 = true := by
  dsimp only [t31503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59507_ok]
  decide +kernel
def t31502 : CertTree := (.advance 1 3 t59506)
theorem t31502_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,8,0,5,0,2] [] [] t31502 = true := by
  dsimp only [t31502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59506_ok]
  decide +kernel
def t31501 : CertTree := (.advance 1 3 t59505)
theorem t31501_ok : checkTreeNode 12 85 9 [1,3,6,0,7,8,0,0,5,0,2] [] [] t31501 = true := by
  dsimp only [t31501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59505_ok]
  decide +kernel
def t31500 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t31500_ok : checkTreeNode 12 85 9 [1,3,6,8,7,0,0,0,5,0,2] [] [] t31500 = true := by
  decide +kernel
def t31499 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t31499_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,0,0,5,0,2] [8] [] t31499 = true := by
  decide +kernel
def t15679 : CertTree := (.conflictDup 1 3 9 11)
theorem t15679_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,0,0,5,7,2] [] [] t15679 = true := by
  decide +kernel
def t15678 : CertTree := (.dual 2 [(1,p 0x2d4a1e6962108),(1,p 0x1e6962108)] [])
theorem t15678_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,0,7,5,0,2] [] [] t15678 = true := by
  decide +kernel
def t15677 : CertTree := (.branch false t31511 [(3,t31512),(4,t31513),(5,t31514),(7,t31515),(9,t31516)])
theorem t15677_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,7,0,5,0,2] [] [] t15677 = true := by
  dsimp only [t15677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31511_ok,t31512_ok,t31513_ok,t31514_ok,t31515_ok,t31516_ok]
  decide +kernel
def t15676 : CertTree := (.branch false t31505 [(3,t31506),(4,t31507),(6,t31508),(7,t31509),(9,t31510)])
theorem t15676_ok : checkTreeNode 12 85 8 [1,3,6,0,0,7,0,0,5,0,2] [] [] t15676 = true := by
  dsimp only [t15676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31505_ok,t31506_ok,t31507_ok,t31508_ok,t31509_ok,t31510_ok]
  decide +kernel
def t15675 : CertTree := (.branch false t31499 [(3,t31500),(5,t31501),(6,t31502),(7,t31503),(9,t31504)])
theorem t15675_ok : checkTreeNode 12 85 8 [1,3,6,0,7,0,0,0,5,0,2] [] [] t15675 = true := by
  dsimp only [t15675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31499_ok,t31500_ok,t31501_ok,t31502_ok,t31503_ok,t31504_ok]
  decide +kernel
def t15674 : CertTree := (.dual 2 [(1,p 0x2d4a2279a294a),(1,p 0x2279a294a)] [])
theorem t15674_ok : checkTreeNode 12 85 8 [1,3,6,7,0,0,0,0,5,0,2] [] [] t15674 = true := by
  decide +kernel
def t15673 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a278c41852082902),(1,p 0x5cb524ba689e68a41842082102),(2,p 0x5cb524ba289e68841842082102),(3,p 0x5cb5248a279a2908),(1,p 0xb52889e6962108)] [])
theorem t15673_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,0,0,5,0,2] [7] [] t15673 = true := by
  decide +kernel
def t7242 : CertTree := (.branch false t15673 [(3,t15674),(4,t15675),(5,t15676),(6,t15677),(7,t15678),(9,t15679)])
theorem t7242_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,0,5,0,2] [] [] t7242 = true := by
  dsimp only [t7242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15673_ok,t15674_ok,t15675_ok,t15676_ok,t15677_ok,t15678_ok,t15679_ok]
  decide +kernel
end Pure12L85
