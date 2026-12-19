import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209046 : CertTree := (.conflictDup 5 7 9 11)
theorem t209046_ok : checkTreeNode 12 85 16 [1,3,8,0,6,7,10,9,5,15,2] [] [] t209046 = true := by
  decide +kernel
def t209045 : CertTree := (.conflictDup 1 4 5 8)
theorem t209045_ok : checkTreeNode 12 85 16 [1,3,8,15,6,7,10,9,5,0,2] [] [] t209045 = true := by
  decide +kernel
def t209044 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t209044_ok : checkTreeNode 12 85 16 [1,3,8,0,6,7,10,9,5,0,2] [15] [] t209044 = true := by
  decide +kernel
def t204532 : CertTree := (.branch false t209044 [(3,t209045),(9,t209046)])
theorem t204532_ok : checkTreeNode 12 85 15 [1,3,8,0,6,7,10,9,5,0,2] [] [] t204532 = true := by
  dsimp only [t204532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209044_ok,t209045_ok,t209046_ok]
  decide +kernel
def t204531 : CertTree := (.conflictDup 5 7 9 11)
theorem t204531_ok : checkTreeNode 12 85 15 [1,3,8,0,6,7,9,10,5,14,2] [] [] t204531 = true := by
  decide +kernel
def t204530 : CertTree := (.conflictDup 1 5 5 9)
theorem t204530_ok : checkTreeNode 12 85 15 [1,3,8,14,6,7,9,10,5,0,2] [] [] t204530 = true := by
  decide +kernel
def t204529 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204529_ok : checkTreeNode 12 85 15 [1,3,8,0,6,7,9,10,5,0,2] [14] [] t204529 = true := by
  decide +kernel
def t204528 : CertTree := (.conflictDup 5 7 8 11)
theorem t204528_ok : checkTreeNode 12 85 15 [1,3,7,0,6,12,9,8,5,14,2] [] [] t204528 = true := by
  decide +kernel
def t204527 : CertTree := (.conflictDup 2 4 5 7)
theorem t204527_ok : checkTreeNode 12 85 15 [1,3,7,14,6,12,9,8,5,0,2] [] [] t204527 = true := by
  decide +kernel
def t204526 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204526_ok : checkTreeNode 12 85 15 [1,3,7,0,6,12,9,8,5,0,2] [14] [] t204526 = true := by
  decide +kernel
def t204525 : CertTree := (.conflictDup 5 7 8 11)
theorem t204525_ok : checkTreeNode 12 85 15 [1,3,7,0,6,9,12,8,5,14,2] [] [] t204525 = true := by
  decide +kernel
def t204524 : CertTree := (.conflictDup 0 4 6 9)
theorem t204524_ok : checkTreeNode 12 85 15 [1,3,7,14,6,9,12,8,5,0,2] [] [] t204524 = true := by
  decide +kernel
def t204523 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204523_ok : checkTreeNode 12 85 15 [1,3,7,0,6,9,12,8,5,0,2] [14] [] t204523 = true := by
  decide +kernel
def t193468 : CertTree := (.conflictDup 3 6 6 10)
theorem t193468_ok : checkTreeNode 12 85 14 [1,3,0,11,6,13,8,10,5,7,2] [] [] t193468 = true := by
  decide +kernel
def t193467 : CertTree := (.conflictDup 2 4 7 11)
theorem t193467_ok : checkTreeNode 12 85 14 [1,3,13,11,6,0,8,10,5,7,2] [] [] t193467 = true := by
  decide +kernel
def t193466 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193466_ok : checkTreeNode 12 85 14 [1,3,0,11,6,0,8,10,5,7,2] [13] [] t193466 = true := by
  decide +kernel
def t193465 : CertTree := (.conflictDup 3 6 7 11)
theorem t193465_ok : checkTreeNode 12 85 14 [1,3,0,11,6,10,8,13,5,7,2] [] [] t193465 = true := by
  decide +kernel
def t193464 : CertTree := (.conflictDup 2 4 4 7)
theorem t193464_ok : checkTreeNode 12 85 14 [1,3,13,11,6,10,8,0,5,7,2] [] [] t193464 = true := by
  decide +kernel
def t193463 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193463_ok : checkTreeNode 12 85 14 [1,3,0,11,6,10,8,0,5,7,2] [13] [] t193463 = true := by
  decide +kernel
def t193462 : CertTree := (.conflictDup 3 6 7 11)
theorem t193462_ok : checkTreeNode 12 85 14 [1,3,0,10,6,11,8,13,5,7,2] [] [] t193462 = true := by
  decide +kernel
def t193461 : CertTree := (.conflictDup 0 3 4 6)
theorem t193461_ok : checkTreeNode 12 85 14 [1,3,13,10,6,11,8,0,5,7,2] [] [] t193461 = true := by
  decide +kernel
def t193460 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193460_ok : checkTreeNode 12 85 14 [1,3,0,10,6,11,8,0,5,7,2] [13] [] t193460 = true := by
  decide +kernel
def t193459 : CertTree := (.advance 7 9 t204532)
theorem t193459_ok : checkTreeNode 12 85 14 [1,3,8,0,6,7,10,9,5,0,2] [] [] t193459 = true := by
  dsimp only [t193459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204532_ok]
  decide +kernel
def t193458 : CertTree := (.branch false t204529 [(3,t204530),(9,t204531)])
theorem t193458_ok : checkTreeNode 12 85 14 [1,3,8,0,6,7,9,10,5,0,2] [] [] t193458 = true := by
  dsimp only [t193458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204529_ok,t204530_ok,t204531_ok]
  decide +kernel
def t193457 : CertTree := (.branch false t204526 [(3,t204527),(9,t204528)])
theorem t193457_ok : checkTreeNode 12 85 14 [1,3,7,0,6,12,9,8,5,0,2] [] [] t193457 = true := by
  dsimp only [t193457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204526_ok,t204527_ok,t204528_ok]
  decide +kernel
def t193456 : CertTree := (.branch false t204523 [(3,t204524),(9,t204525)])
theorem t193456_ok : checkTreeNode 12 85 14 [1,3,7,0,6,9,12,8,5,0,2] [] [] t193456 = true := by
  dsimp only [t193456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204523_ok,t204524_ok,t204525_ok]
  decide +kernel
def t193455 : CertTree := (.conflictDup 5 7 8 11)
theorem t193455_ok : checkTreeNode 12 85 14 [1,3,7,0,6,12,8,9,5,13,2] [] [] t193455 = true := by
  decide +kernel
def t193454 : CertTree := (.conflictDup 1 5 5 8)
theorem t193454_ok : checkTreeNode 12 85 14 [1,3,7,13,6,12,8,9,5,0,2] [] [] t193454 = true := by
  decide +kernel
def t193453 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193453_ok : checkTreeNode 12 85 14 [1,3,7,0,6,12,8,9,5,0,2] [13] [] t193453 = true := by
  decide +kernel
def t170559 : CertTree := (.branch false t193466 [(2,t193467),(5,t193468)])
theorem t170559_ok : checkTreeNode 12 85 13 [1,3,0,11,6,0,8,10,5,7,2] [] [] t170559 = true := by
  dsimp only [t170559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193466_ok,t193467_ok,t193468_ok]
  decide +kernel
def t170558 : CertTree := (.branch false t193463 [(2,t193464),(7,t193465)])
theorem t170558_ok : checkTreeNode 12 85 13 [1,3,0,11,6,10,8,0,5,7,2] [] [] t170558 = true := by
  dsimp only [t170558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193463_ok,t193464_ok,t193465_ok]
  decide +kernel
def t170557 : CertTree := (.branch false t193460 [(2,t193461),(7,t193462)])
theorem t170557_ok : checkTreeNode 12 85 13 [1,3,0,10,6,11,8,0,5,7,2] [] [] t170557 = true := by
  dsimp only [t170557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193460_ok,t193461_ok,t193462_ok]
  decide +kernel
def t170556 : CertTree := (.advance 4 6 t193459)
theorem t170556_ok : checkTreeNode 12 85 13 [1,3,8,0,6,7,10,9,5,0,2] [] [] t170556 = true := by
  dsimp only [t170556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193459_ok]
  decide +kernel
def t170555 : CertTree := (.advance 4 6 t193458)
theorem t170555_ok : checkTreeNode 12 85 13 [1,3,8,0,6,7,9,10,5,0,2] [] [] t170555 = true := by
  dsimp only [t170555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193458_ok]
  decide +kernel
def t170554 : CertTree := (.conflictDup 4 7 7 11)
theorem t170554_ok : checkTreeNode 12 85 13 [1,3,0,7,6,12,8,10,5,9,2] [] [] t170554 = true := by
  decide +kernel
def t170553 : CertTree := (.conflictDup 0 3 8 11)
theorem t170553_ok : checkTreeNode 12 85 13 [1,3,12,7,6,0,8,10,5,9,2] [] [] t170553 = true := by
  decide +kernel
def t170552 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170552_ok : checkTreeNode 12 85 13 [1,3,0,7,6,0,8,10,5,9,2] [12] [] t170552 = true := by
  decide +kernel
def t170551 : CertTree := (.conflictDup 6 8 8 10)
theorem t170551_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,9,8,5,12,2] [] [] t170551 = true := by
  decide +kernel
def t170550 : CertTree := (.advance 7 9 t193457)
theorem t170550_ok : checkTreeNode 12 85 13 [1,3,7,0,6,12,9,8,5,0,2] [] [] t170550 = true := by
  dsimp only [t170550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193457_ok]
  decide +kernel
def t170549 : CertTree := (.conflictDup 1 4 6 9)
theorem t170549_ok : checkTreeNode 12 85 13 [1,3,7,12,6,0,9,8,5,0,2] [] [] t170549 = true := by
  decide +kernel
def t170548 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t170548_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,9,8,5,0,2] [12] [] t170548 = true := by
  decide +kernel
def t170547 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170547_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,0,8,5,12,2] [] [] t170547 = true := by
  decide +kernel
def t170546 : CertTree := (.advance 7 9 t193456)
theorem t170546_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,12,8,5,0,2] [] [] t170546 = true := by
  dsimp only [t170546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193456_ok]
  decide +kernel
def t170545 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t170545_ok : checkTreeNode 12 85 13 [1,3,7,12,6,9,0,8,5,0,2] [] [] t170545 = true := by
  decide +kernel
def t170544 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170544_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,0,8,5,0,2] [12] [] t170544 = true := by
  decide +kernel
def t170543 : CertTree := (.conflictDup 7 9 9 11)
theorem t170543_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,8,9,5,12,2] [] [] t170543 = true := by
  decide +kernel
def t170542 : CertTree := (.branch false t193453 [(3,t193454),(9,t193455)])
theorem t170542_ok : checkTreeNode 12 85 13 [1,3,7,0,6,12,8,9,5,0,2] [] [] t170542 = true := by
  dsimp only [t170542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193453_ok,t193454_ok,t193455_ok]
  decide +kernel
def t170541 : CertTree := (.conflictDup 1 4 6 9)
theorem t170541_ok : checkTreeNode 12 85 13 [1,3,7,12,6,0,8,9,5,0,2] [] [] t170541 = true := by
  decide +kernel
def t170540 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t170540_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,8,9,5,0,2] [12] [] t170540 = true := by
  decide +kernel
def t170539 : CertTree := (.conflictDup 5 7 8 10)
theorem t170539_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,8,0,5,12,2] [] [] t170539 = true := by
  decide +kernel
def t170538 : CertTree := (.conflictDup 5 7 7 9)
theorem t170538_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,8,12,5,0,2] [] [] t170538 = true := by
  decide +kernel
def t170537 : CertTree := (.conflictDup 0 4 4 7)
theorem t170537_ok : checkTreeNode 12 85 13 [1,3,7,12,6,9,8,0,5,0,2] [] [] t170537 = true := by
  decide +kernel
def t170536 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170536_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,8,0,5,0,2] [12] [] t170536 = true := by
  decide +kernel
def t170535 : CertTree := (.conflictDup 4 6 9 11)
theorem t170535_ok : checkTreeNode 12 85 13 [1,3,7,0,6,8,9,0,5,12,2] [] [] t170535 = true := by
  decide +kernel
def t170534 : CertTree := (.conflictDup 5 7 7 9)
theorem t170534_ok : checkTreeNode 12 85 13 [1,3,7,0,6,8,9,12,5,0,2] [] [] t170534 = true := by
  decide +kernel
def t170533 : CertTree := (.conflictDup 0 4 4 7)
theorem t170533_ok : checkTreeNode 12 85 13 [1,3,7,12,6,8,9,0,5,0,2] [] [] t170533 = true := by
  decide +kernel
def t170532 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170532_ok : checkTreeNode 12 85 13 [1,3,7,0,6,8,9,0,5,0,2] [12] [] t170532 = true := by
  decide +kernel
def t135514 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t135514_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,8,10,5,7,2] [] [] t135514 = true := by
  decide +kernel
def t135513 : CertTree := (.advance 8 10 t170559)
theorem t135513_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,8,10,5,7,2] [] [] t135513 = true := by
  dsimp only [t135513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170559_ok]
  decide +kernel
def t135512 : CertTree := (.conflictDup 1 3 8 11)
theorem t135512_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,8,10,5,7,2] [] [] t135512 = true := by
  decide +kernel
def t135511 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135511_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,8,10,5,7,2] [11] [] t135511 = true := by
  decide +kernel
def t135510 : CertTree := (.conflictDup 4 6 7 9)
theorem t135510_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,11,5,7,2] [] [] t135510 = true := by
  decide +kernel
def t135509 : CertTree := (.advance 8 10 t170558)
theorem t135509_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,8,0,5,7,2] [] [] t135509 = true := by
  dsimp only [t135509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170558_ok]
  decide +kernel
def t135508 : CertTree := (.conflictDup 1 3 8 11)
theorem t135508_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,8,0,5,7,2] [] [] t135508 = true := by
  decide +kernel
def t135507 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t135507_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,0,5,7,2] [11] [] t135507 = true := by
  decide +kernel
def t135506 : CertTree := (.conflictDup 3 5 7 9)
theorem t135506_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,11,5,7,2] [] [] t135506 = true := by
  decide +kernel
def t135505 : CertTree := (.advance 8 10 t170557)
theorem t135505_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,8,0,5,7,2] [] [] t135505 = true := by
  dsimp only [t135505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170557_ok]
  decide +kernel
def t135504 : CertTree := (.conflictDup 1 3 8 11)
theorem t135504_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,8,0,5,7,2] [] [] t135504 = true := by
  decide +kernel
def t135503 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135503_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,0,5,7,2] [11] [] t135503 = true := by
  decide +kernel
def t135502 : CertTree := (.conflictDup 5 7 7 9)
theorem t135502_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,9,11,5,10,2] [] [] t135502 = true := by
  decide +kernel
def t135501 : CertTree := (.conflictDup 0 3 8 10)
theorem t135501_ok : checkTreeNode 12 85 12 [1,3,11,8,6,7,9,0,5,10,2] [] [] t135501 = true := by
  decide +kernel
def t135500 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t135500_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,9,0,5,10,2] [11] [] t135500 = true := by
  decide +kernel
def t135499 : CertTree := (.conflictDup 4 6 9 11)
theorem t135499_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,9,10,5,11,2] [] [] t135499 = true := by
  decide +kernel
def t135498 : CertTree := (.conflictDup 0 3 7 9)
theorem t135498_ok : checkTreeNode 12 85 12 [1,3,11,8,6,7,9,10,5,0,2] [] [] t135498 = true := by
  decide +kernel
def t135497 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t135497_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,9,10,5,0,2] [11] [] t135497 = true := by
  decide +kernel
def t135496 : CertTree := (.advance 0 3 t170556)
theorem t135496_ok : checkTreeNode 12 85 12 [1,3,8,0,6,7,10,9,5,0,2] [] [] t135496 = true := by
  dsimp only [t135496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170556_ok]
  decide +kernel
def t135495 : CertTree := (.advance 0 3 t170555)
theorem t135495_ok : checkTreeNode 12 85 12 [1,3,8,0,6,7,9,10,5,0,2] [] [] t135495 = true := by
  dsimp only [t135495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170555_ok]
  decide +kernel
def t135494 : CertTree := (.branch false t170552 [(2,t170553),(5,t170554)])
theorem t135494_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,8,10,5,9,2] [] [] t135494 = true := by
  dsimp only [t135494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170552_ok,t170553_ok,t170554_ok]
  decide +kernel
def t135493 : CertTree := (.conflictDup 3 5 9 11)
theorem t135493_ok : checkTreeNode 12 85 12 [1,3,0,7,6,8,9,10,5,11,2] [] [] t135493 = true := by
  decide +kernel
def t135492 : CertTree := (.conflictDup 0 3 7 9)
theorem t135492_ok : checkTreeNode 12 85 12 [1,3,11,7,6,8,9,10,5,0,2] [] [] t135492 = true := by
  decide +kernel
def t135491 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t135491_ok : checkTreeNode 12 85 12 [1,3,0,7,6,8,9,10,5,0,2] [11] [] t135491 = true := by
  decide +kernel
def t135490 : CertTree := (.branch false t170548 [(3,t170549),(5,t170550),(9,t170551)])
theorem t135490_ok : checkTreeNode 12 85 12 [1,3,7,0,6,0,9,8,5,0,2] [] [] t135490 = true := by
  dsimp only [t135490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170548_ok,t170549_ok,t170550_ok,t170551_ok]
  decide +kernel
def t135489 : CertTree := (.branch false t170544 [(3,t170545),(6,t170546),(9,t170547)])
theorem t135489_ok : checkTreeNode 12 85 12 [1,3,7,0,6,9,0,8,5,0,2] [] [] t135489 = true := by
  dsimp only [t135489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170544_ok,t170545_ok,t170546_ok,t170547_ok]
  decide +kernel
def t135488 : CertTree := (.branch false t170540 [(3,t170541),(5,t170542),(9,t170543)])
theorem t135488_ok : checkTreeNode 12 85 12 [1,3,7,0,6,0,8,9,5,0,2] [] [] t135488 = true := by
  dsimp only [t135488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170540_ok,t170541_ok,t170542_ok,t170543_ok]
  decide +kernel
def t135487 : CertTree := (.branch false t170536 [(3,t170537),(7,t170538),(9,t170539)])
theorem t135487_ok : checkTreeNode 12 85 12 [1,3,7,0,6,9,8,0,5,0,2] [] [] t135487 = true := by
  dsimp only [t135487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170536_ok,t170537_ok,t170538_ok,t170539_ok]
  decide +kernel
def t135486 : CertTree := (.branch false t170532 [(3,t170533),(7,t170534),(9,t170535)])
theorem t135486_ok : checkTreeNode 12 85 12 [1,3,7,0,6,8,9,0,5,0,2] [] [] t135486 = true := by
  dsimp only [t135486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170532_ok,t170533_ok,t170534_ok,t170535_ok]
  decide +kernel
def t97285 : CertTree := (.branch false t135511 [(2,t135512),(3,t135513),(5,t135514)])
theorem t97285_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,10,5,7,2] [] [] t97285 = true := by
  dsimp only [t97285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135511_ok,t135512_ok,t135513_ok,t135514_ok]
  decide +kernel
def t97284 : CertTree := (.branch false t135507 [(2,t135508),(3,t135509),(7,t135510)])
theorem t97284_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,0,5,7,2] [] [] t97284 = true := by
  dsimp only [t97284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135507_ok,t135508_ok,t135509_ok,t135510_ok]
  decide +kernel
def t97283 : CertTree := (.branch false t135503 [(2,t135504),(5,t135505),(7,t135506)])
theorem t97283_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,0,5,7,2] [] [] t97283 = true := by
  dsimp only [t97283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135503_ok,t135504_ok,t135505_ok,t135506_ok]
  decide +kernel
def t97282 : CertTree := (.conflictDup 0 3 8 11)
theorem t97282_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,0,5,7,2] [] [] t97282 = true := by
  decide +kernel
def t97281 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97281_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,0,5,7,2] [10] [] t97281 = true := by
  decide +kernel
def t97280 : CertTree := (.conflictDup 7 9 9 11)
theorem t97280_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,7,5,10,2] [] [] t97280 = true := by
  decide +kernel
def t97279 : CertTree := (.conflictDup 3 5 6 8)
theorem t97279_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,9,7,5,0,2] [] [] t97279 = true := by
  decide +kernel
def t97278 : CertTree := (.conflictDup 0 3 4 6)
theorem t97278_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,9,7,5,0,2] [] [] t97278 = true := by
  decide +kernel
def t97277 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t97277_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,7,5,0,2] [10] [] t97277 = true := by
  decide +kernel
def t97276 : CertTree := (.conflictDup 7 9 9 11)
theorem t97276_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,7,5,10,2] [] [] t97276 = true := by
  decide +kernel
def t97275 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t97275_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,10,7,5,0,2] [] [] t97275 = true := by
  decide +kernel
def t97274 : CertTree := (.conflictDup 0 3 4 6)
theorem t97274_ok : checkTreeNode 12 85 11 [1,3,10,9,6,8,0,7,5,0,2] [] [] t97274 = true := by
  decide +kernel
def t97273 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97273_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,7,5,0,2] [10] [] t97273 = true := by
  decide +kernel
def t97272 : CertTree := (.conflictDup 7 9 9 11)
theorem t97272_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,7,5,10,2] [] [] t97272 = true := by
  decide +kernel
def t97271 : CertTree := (.conflictDup 4 6 6 8)
theorem t97271_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,9,7,5,0,2] [] [] t97271 = true := by
  decide +kernel
def t97270 : CertTree := (.conflictDup 1 4 6 9)
theorem t97270_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,9,7,5,0,2] [] [] t97270 = true := by
  decide +kernel
def t97269 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t97269_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,7,5,0,2] [10] [] t97269 = true := by
  decide +kernel
def t97268 : CertTree := (.conflictDup 7 9 9 11)
theorem t97268_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,7,5,10,2] [] [] t97268 = true := by
  decide +kernel
def t97267 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t97267_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,10,7,5,0,2] [] [] t97267 = true := by
  decide +kernel
def t97266 : CertTree := (.conflictDup 0 3 3 5)
theorem t97266_ok : checkTreeNode 12 85 11 [1,3,10,8,6,9,0,7,5,0,2] [] [] t97266 = true := by
  decide +kernel
def t97265 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97265_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,7,5,0,2] [10] [] t97265 = true := by
  decide +kernel
def t97264 : CertTree := (.conflictDup 4 6 8 11)
theorem t97264_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,7,8,5,9,2] [] [] t97264 = true := by
  decide +kernel
def t97263 : CertTree := (.conflictDup 3 5 8 11)
theorem t97263_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,7,8,5,9,2] [] [] t97263 = true := by
  decide +kernel
def t97262 : CertTree := (.conflictDup 0 3 8 10)
theorem t97262_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,7,8,5,9,2] [] [] t97262 = true := by
  decide +kernel
def t97261 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97261_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,7,8,5,9,2] [10] [] t97261 = true := by
  decide +kernel
def t97260 : CertTree := (.conflictDup 1 3 9 11)
theorem t97260_ok : checkTreeNode 12 85 11 [1,3,9,0,6,8,7,0,5,10,2] [] [] t97260 = true := by
  decide +kernel
def t97259 : CertTree := (.conflictDup 5 7 7 9)
theorem t97259_ok : checkTreeNode 12 85 11 [1,3,9,0,6,8,7,10,5,0,2] [] [] t97259 = true := by
  decide +kernel
def t97258 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t97258_ok : checkTreeNode 12 85 11 [1,3,9,10,6,8,7,0,5,0,2] [] [] t97258 = true := by
  decide +kernel
def t97257 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97257_ok : checkTreeNode 12 85 11 [1,3,9,0,6,8,7,0,5,0,2] [10] [] t97257 = true := by
  decide +kernel
def t97256 : CertTree := (.conflictDup 4 6 8 10)
theorem t97256_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,7,0,5,10,2] [] [] t97256 = true := by
  decide +kernel
def t97255 : CertTree := (.conflictDup 4 6 7 9)
theorem t97255_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,7,10,5,0,2] [] [] t97255 = true := by
  decide +kernel
def t97254 : CertTree := (.conflictDup 0 4 4 7)
theorem t97254_ok : checkTreeNode 12 85 11 [1,3,10,8,6,9,7,0,5,0,2] [] [] t97254 = true := by
  decide +kernel
def t97253 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97253_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,7,0,5,0,2] [10] [] t97253 = true := by
  decide +kernel
def t97252 : CertTree := (.conflictDup 0 3 9 11)
theorem t97252_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,7,9,5,10,2] [] [] t97252 = true := by
  decide +kernel
def t97251 : CertTree := (.conflictDup 4 6 6 8)
theorem t97251_ok : checkTreeNode 12 85 11 [1,3,8,0,6,10,7,9,5,0,2] [] [] t97251 = true := by
  decide +kernel
def t97250 : CertTree := (.conflictDup 1 4 6 9)
theorem t97250_ok : checkTreeNode 12 85 11 [1,3,8,10,6,0,7,9,5,0,2] [] [] t97250 = true := by
  decide +kernel
def t97249 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t97249_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,7,9,5,0,2] [10] [] t97249 = true := by
  decide +kernel
def t97248 : CertTree := (.conflictDup 0 3 9 11)
theorem t97248_ok : checkTreeNode 12 85 11 [1,3,8,0,6,9,7,0,5,10,2] [] [] t97248 = true := by
  decide +kernel
def t97247 : CertTree := (.conflictDup 4 6 7 9)
theorem t97247_ok : checkTreeNode 12 85 11 [1,3,8,0,6,9,7,10,5,0,2] [] [] t97247 = true := by
  decide +kernel
def t97246 : CertTree := (.conflictDup 3 5 5 7)
theorem t97246_ok : checkTreeNode 12 85 11 [1,3,8,10,6,9,7,0,5,0,2] [] [] t97246 = true := by
  decide +kernel
def t97245 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97245_ok : checkTreeNode 12 85 11 [1,3,8,0,6,9,7,0,5,0,2] [10] [] t97245 = true := by
  decide +kernel
def t97244 : CertTree := (.conflictDup 5 7 7 9)
theorem t97244_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,8,10,5,9,2] [] [] t97244 = true := by
  decide +kernel
def t97243 : CertTree := (.conflictDup 3 5 8 11)
theorem t97243_ok : checkTreeNode 12 85 11 [1,3,0,10,6,7,8,0,5,9,2] [] [] t97243 = true := by
  decide +kernel
def t97242 : CertTree := (.conflictDup 0 3 8 10)
theorem t97242_ok : checkTreeNode 12 85 11 [1,3,10,0,6,7,8,0,5,9,2] [] [] t97242 = true := by
  decide +kernel
def t97241 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97241_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,8,0,5,9,2] [10] [] t97241 = true := by
  decide +kernel
def t97240 : CertTree := (.conflictDup 6 8 8 11)
theorem t97240_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,8,9,5,10,2] [] [] t97240 = true := by
  decide +kernel
def t97239 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t97239_ok : checkTreeNode 12 85 11 [1,3,0,10,6,7,8,9,5,0,2] [] [] t97239 = true := by
  decide +kernel
def t97238 : CertTree := (.conflictDup 0 3 7 9)
theorem t97238_ok : checkTreeNode 12 85 11 [1,3,10,0,6,7,8,9,5,0,2] [] [] t97238 = true := by
  decide +kernel
def t97237 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t97237_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,8,9,5,0,2] [10] [] t97237 = true := by
  decide +kernel
def t97236 : CertTree := (.branch false t135500 [(2,t135501),(7,t135502)])
theorem t97236_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,9,0,5,10,2] [] [] t97236 = true := by
  dsimp only [t97236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135500_ok,t135501_ok,t135502_ok]
  decide +kernel
def t97235 : CertTree := (.branch false t135497 [(2,t135498),(9,t135499)])
theorem t97235_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,9,10,5,0,2] [] [] t97235 = true := by
  dsimp only [t97235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135497_ok,t135498_ok,t135499_ok]
  decide +kernel
def t97234 : CertTree := (.conflictDup 0 4 4 7)
theorem t97234_ok : checkTreeNode 12 85 11 [1,3,10,8,6,7,9,0,5,0,2] [] [] t97234 = true := by
  decide +kernel
def t97233 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97233_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,9,0,5,0,2] [10] [] t97233 = true := by
  decide +kernel
def t97232 : CertTree := (.conflictDup 0 3 9 11)
theorem t97232_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,0,9,5,10,2] [] [] t97232 = true := by
  decide +kernel
def t97231 : CertTree := (.advance 1 3 t135496)
theorem t97231_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,10,9,5,0,2] [] [] t97231 = true := by
  dsimp only [t97231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135496_ok]
  decide +kernel
def t97230 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97230_ok : checkTreeNode 12 85 11 [1,3,8,10,6,7,0,9,5,0,2] [] [] t97230 = true := by
  decide +kernel
def t97229 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t97229_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,0,9,5,0,2] [10] [] t97229 = true := by
  decide +kernel
def t97228 : CertTree := (.conflictDup 0 3 9 11)
theorem t97228_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,9,0,5,10,2] [] [] t97228 = true := by
  decide +kernel
def t97227 : CertTree := (.advance 1 3 t135495)
theorem t97227_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,9,10,5,0,2] [] [] t97227 = true := by
  dsimp only [t97227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135495_ok]
  decide +kernel
def t97226 : CertTree := (.conflictDup 3 5 5 7)
theorem t97226_ok : checkTreeNode 12 85 11 [1,3,8,10,6,7,9,0,5,0,2] [] [] t97226 = true := by
  decide +kernel
def t97225 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97225_ok : checkTreeNode 12 85 11 [1,3,8,0,6,7,9,0,5,0,2] [10] [] t97225 = true := by
  decide +kernel
def t97224 : CertTree := (.advance 9 11 t135494)
theorem t97224_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,8,10,5,9,2] [] [] t97224 = true := by
  dsimp only [t97224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135494_ok]
  decide +kernel
def t97223 : CertTree := (.conflictDup 4 6 8 11)
theorem t97223_ok : checkTreeNode 12 85 11 [1,3,0,7,6,10,8,0,5,9,2] [] [] t97223 = true := by
  decide +kernel
def t97222 : CertTree := (.conflictDup 0 3 8 10)
theorem t97222_ok : checkTreeNode 12 85 11 [1,3,10,7,6,0,8,0,5,9,2] [] [] t97222 = true := by
  decide +kernel
def t97221 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97221_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,8,0,5,9,2] [10] [] t97221 = true := by
  decide +kernel
def t97220 : CertTree := (.conflictDup 6 8 8 11)
theorem t97220_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,8,9,5,10,2] [] [] t97220 = true := by
  decide +kernel
def t97219 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t97219_ok : checkTreeNode 12 85 11 [1,3,0,7,6,10,8,9,5,0,2] [] [] t97219 = true := by
  decide +kernel
def t97218 : CertTree := (.conflictDup 0 3 7 9)
theorem t97218_ok : checkTreeNode 12 85 11 [1,3,10,7,6,0,8,9,5,0,2] [] [] t97218 = true := by
  decide +kernel
def t97217 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t97217_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,8,9,5,0,2] [10] [] t97217 = true := by
  decide +kernel
def t97216 : CertTree := (.conflictDup 5 7 8 11)
theorem t97216_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,8,0,5,10,2] [] [] t97216 = true := by
  decide +kernel
def t97215 : CertTree := (.conflictDup 4 6 7 9)
theorem t97215_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,8,10,5,0,2] [] [] t97215 = true := by
  decide +kernel
def t97214 : CertTree := (.conflictDup 2 4 5 7)
theorem t97214_ok : checkTreeNode 12 85 11 [1,3,10,7,6,9,8,0,5,0,2] [] [] t97214 = true := by
  decide +kernel
def t97213 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97213_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,8,0,5,0,2] [10] [] t97213 = true := by
  decide +kernel
def t97212 : CertTree := (.conflictDup 5 7 8 11)
theorem t97212_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,9,0,5,10,2] [] [] t97212 = true := by
  decide +kernel
def t97211 : CertTree := (.branch false t135491 [(2,t135492),(9,t135493)])
theorem t97211_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,9,10,5,0,2] [] [] t97211 = true := by
  dsimp only [t97211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135491_ok,t135492_ok,t135493_ok]
  decide +kernel
def t97210 : CertTree := (.conflictDup 2 4 5 7)
theorem t97210_ok : checkTreeNode 12 85 11 [1,3,10,7,6,8,9,0,5,0,2] [] [] t97210 = true := by
  decide +kernel
def t97209 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97209_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,9,0,5,0,2] [10] [] t97209 = true := by
  decide +kernel
def t97208 : CertTree := (.advance 0 3 t135490)
theorem t97208_ok : checkTreeNode 12 85 11 [1,3,7,0,6,0,9,8,5,0,2] [] [] t97208 = true := by
  dsimp only [t97208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135490_ok]
  decide +kernel
def t97207 : CertTree := (.advance 0 3 t135489)
theorem t97207_ok : checkTreeNode 12 85 11 [1,3,7,0,6,9,0,8,5,0,2] [] [] t97207 = true := by
  dsimp only [t97207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135489_ok]
  decide +kernel
def t97206 : CertTree := (.advance 0 3 t135488)
theorem t97206_ok : checkTreeNode 12 85 11 [1,3,7,0,6,0,8,9,5,0,2] [] [] t97206 = true := by
  dsimp only [t97206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135488_ok]
  decide +kernel
def t97205 : CertTree := (.advance 0 3 t135487)
theorem t97205_ok : checkTreeNode 12 85 11 [1,3,7,0,6,9,8,0,5,0,2] [] [] t97205 = true := by
  dsimp only [t97205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135487_ok]
  decide +kernel
def t97204 : CertTree := (.advance 0 3 t135486)
theorem t97204_ok : checkTreeNode 12 85 11 [1,3,7,0,6,8,9,0,5,0,2] [] [] t97204 = true := by
  dsimp only [t97204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135486_ok]
  decide +kernel
def t59670 : CertTree := (.branch false t97281 [(2,t97282),(3,t97283),(5,t97284),(7,t97285)])
theorem t59670_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,0,5,7,2] [] [] t59670 = true := by
  dsimp only [t59670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97281_ok,t97282_ok,t97283_ok,t97284_ok,t97285_ok]
  decide +kernel
def t59669 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t59669_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,9,7,5,8,2] [] [] t59669 = true := by
  decide +kernel
def t59668 : CertTree := (.conflictDup 4 6 8 11)
theorem t59668_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,0,7,5,8,2] [] [] t59668 = true := by
  decide +kernel
def t59667 : CertTree := (.conflictDup 3 5 8 11)
theorem t59667_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,0,7,5,8,2] [] [] t59667 = true := by
  decide +kernel
def t59666 : CertTree := (.conflictDup 0 3 8 10)
theorem t59666_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,0,7,5,8,2] [] [] t59666 = true := by
  decide +kernel
def t59665 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59665_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,7,5,8,2] [9] [] t59665 = true := by
  decide +kernel
def t59664 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t59664_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,7,5,9,2] [] [] t59664 = true := by
  decide +kernel
def t59663 : CertTree := (.conflictDup 4 6 6 8)
theorem t59663_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,8,7,5,0,2] [] [] t59663 = true := by
  decide +kernel
def t59662 : CertTree := (.conflictDup 3 5 6 8)
theorem t59662_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,8,7,5,0,2] [] [] t59662 = true := by
  decide +kernel
def t59661 : CertTree := (.conflictDup 1 3 7 9)
theorem t59661_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,8,7,5,0,2] [] [] t59661 = true := by
  decide +kernel
def t59660 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59660_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,7,5,0,2] [9] [] t59660 = true := by
  decide +kernel
def t59659 : CertTree := (.conflictDup 4 6 8 10)
theorem t59659_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,7,5,9,2] [] [] t59659 = true := by
  decide +kernel
def t59658 : CertTree := (.branch false t97277 [(2,t97278),(3,t97279),(9,t97280)])
theorem t59658_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,9,7,5,0,2] [] [] t59658 = true := by
  dsimp only [t59658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97277_ok,t97278_ok,t97279_ok,t97280_ok]
  decide +kernel
def t59657 : CertTree := (.branch false t97273 [(2,t97274),(6,t97275),(9,t97276)])
theorem t59657_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,0,7,5,0,2] [] [] t59657 = true := by
  dsimp only [t59657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97273_ok,t97274_ok,t97275_ok,t97276_ok]
  decide +kernel
def t59656 : CertTree := (.conflictDup 1 3 7 9)
theorem t59656_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,0,7,5,0,2] [] [] t59656 = true := by
  decide +kernel
def t59655 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59655_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,7,5,0,2] [9] [] t59655 = true := by
  decide +kernel
def t59654 : CertTree := (.conflictDup 3 5 8 10)
theorem t59654_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,7,5,9,2] [] [] t59654 = true := by
  decide +kernel
def t59653 : CertTree := (.branch false t97269 [(2,t97270),(5,t97271),(9,t97272)])
theorem t59653_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,9,7,5,0,2] [] [] t59653 = true := by
  dsimp only [t59653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97269_ok,t97270_ok,t97271_ok,t97272_ok]
  decide +kernel
def t59652 : CertTree := (.branch false t97265 [(2,t97266),(6,t97267),(9,t97268)])
theorem t59652_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,0,7,5,0,2] [] [] t59652 = true := by
  dsimp only [t59652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97265_ok,t97266_ok,t97267_ok,t97268_ok]
  decide +kernel
def t59651 : CertTree := (.conflictDup 1 3 7 9)
theorem t59651_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,0,7,5,0,2] [] [] t59651 = true := by
  decide +kernel
def t59650 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59650_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,7,5,0,2] [9] [] t59650 = true := by
  decide +kernel
def t59649 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t59649_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,9,5,8,2] [] [] t59649 = true := by
  decide +kernel
def t59648 : CertTree := (.conflictDup 4 6 8 11)
theorem t59648_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,7,0,5,8,2] [] [] t59648 = true := by
  decide +kernel
def t59647 : CertTree := (.conflictDup 3 5 8 11)
theorem t59647_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,7,0,5,8,2] [] [] t59647 = true := by
  decide +kernel
def t59646 : CertTree := (.conflictDup 0 3 8 10)
theorem t59646_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,7,0,5,8,2] [] [] t59646 = true := by
  decide +kernel
def t59645 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t59645_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,0,5,8,2] [9] [] t59645 = true := by
  decide +kernel
def t59644 : CertTree := (.branch false t97261 [(2,t97262),(3,t97263),(5,t97264)])
theorem t59644_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,8,5,9,2] [] [] t59644 = true := by
  dsimp only [t59644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97261_ok,t97262_ok,t97263_ok,t97264_ok]
  decide +kernel
def t59643 : CertTree := (.conflictDup 4 6 6 8)
theorem t59643_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,7,8,5,0,2] [] [] t59643 = true := by
  decide +kernel
def t59642 : CertTree := (.conflictDup 3 5 6 8)
theorem t59642_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,7,8,5,0,2] [] [] t59642 = true := by
  decide +kernel
def t59641 : CertTree := (.conflictDup 0 3 7 9)
theorem t59641_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,7,8,5,0,2] [] [] t59641 = true := by
  decide +kernel
def t59640 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59640_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,8,5,0,2] [9] [] t59640 = true := by
  decide +kernel
def t59639 : CertTree := (.conflictDup 4 6 8 10)
theorem t59639_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,0,5,9,2] [] [] t59639 = true := by
  decide +kernel
def t59638 : CertTree := (.conflictDup 4 6 7 9)
theorem t59638_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,9,5,0,2] [] [] t59638 = true := by
  decide +kernel
def t59637 : CertTree := (.conflictDup 3 5 5 7)
theorem t59637_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,7,0,5,0,2] [] [] t59637 = true := by
  decide +kernel
def t59636 : CertTree := (.branch false t97257 [(3,t97258),(7,t97259),(9,t97260)])
theorem t59636_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,7,0,5,0,2] [] [] t59636 = true := by
  dsimp only [t59636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97257_ok,t97258_ok,t97259_ok,t97260_ok]
  decide +kernel
def t59635 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59635_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,0,5,0,2] [9] [] t59635 = true := by
  decide +kernel
def t59634 : CertTree := (.conflictDup 3 5 8 10)
theorem t59634_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,0,5,9,2] [] [] t59634 = true := by
  decide +kernel
def t59633 : CertTree := (.conflictDup 3 5 7 9)
theorem t59633_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,9,5,0,2] [] [] t59633 = true := by
  decide +kernel
def t59632 : CertTree := (.branch false t97253 [(2,t97254),(7,t97255),(9,t97256)])
theorem t59632_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,7,0,5,0,2] [] [] t59632 = true := by
  dsimp only [t59632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97253_ok,t97254_ok,t97255_ok,t97256_ok]
  decide +kernel
def t59631 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59631_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,7,0,5,0,2] [] [] t59631 = true := by
  decide +kernel
def t59630 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59630_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,0,5,0,2] [9] [] t59630 = true := by
  decide +kernel
def t59629 : CertTree := (.conflictDup 1 3 9 11)
theorem t59629_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,7,0,5,9,2] [] [] t59629 = true := by
  decide +kernel
def t59628 : CertTree := (.branch false t97249 [(3,t97250),(5,t97251),(9,t97252)])
theorem t59628_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,7,9,5,0,2] [] [] t59628 = true := by
  dsimp only [t59628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97249_ok,t97250_ok,t97251_ok,t97252_ok]
  decide +kernel
def t59627 : CertTree := (.branch false t97245 [(3,t97246),(7,t97247),(9,t97248)])
theorem t59627_ok : checkTreeNode 12 85 10 [1,3,8,0,6,9,7,0,5,0,2] [] [] t59627 = true := by
  dsimp only [t59627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97245_ok,t97246_ok,t97247_ok,t97248_ok]
  decide +kernel
def t59626 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59626_ok : checkTreeNode 12 85 10 [1,3,8,9,6,0,7,0,5,0,2] [] [] t59626 = true := by
  decide +kernel
def t59625 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t59625_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,7,0,5,0,2] [9] [] t59625 = true := by
  decide +kernel
def t59624 : CertTree := (.branch false t97241 [(2,t97242),(3,t97243),(7,t97244)])
theorem t59624_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,8,0,5,9,2] [] [] t59624 = true := by
  dsimp only [t59624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97241_ok,t97242_ok,t97243_ok,t97244_ok]
  decide +kernel
def t59623 : CertTree := (.branch false t97237 [(2,t97238),(3,t97239),(9,t97240)])
theorem t59623_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,8,9,5,0,2] [] [] t59623 = true := by
  dsimp only [t59623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97237_ok,t97238_ok,t97239_ok,t97240_ok]
  decide +kernel
def t59622 : CertTree := (.conflictDup 3 5 5 7)
theorem t59622_ok : checkTreeNode 12 85 10 [1,3,0,9,6,7,8,0,5,0,2] [] [] t59622 = true := by
  decide +kernel
def t59621 : CertTree := (.conflictDup 0 3 4 6)
theorem t59621_ok : checkTreeNode 12 85 10 [1,3,9,0,6,7,8,0,5,0,2] [] [] t59621 = true := by
  decide +kernel
def t59620 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59620_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,8,0,5,0,2] [9] [] t59620 = true := by
  decide +kernel
def t59619 : CertTree := (.conflictDup 3 5 8 10)
theorem t59619_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,0,5,9,2] [] [] t59619 = true := by
  decide +kernel
def t59618 : CertTree := (.conflictDup 3 5 7 9)
theorem t59618_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,9,5,0,2] [] [] t59618 = true := by
  decide +kernel
def t59617 : CertTree := (.branch false t97233 [(2,t97234),(7,t97235),(9,t97236)])
theorem t59617_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,9,0,5,0,2] [] [] t59617 = true := by
  dsimp only [t59617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97233_ok,t97234_ok,t97235_ok,t97236_ok]
  decide +kernel
def t59616 : CertTree := (.conflictDup 0 3 4 6)
theorem t59616_ok : checkTreeNode 12 85 10 [1,3,9,8,6,7,0,0,5,0,2] [] [] t59616 = true := by
  decide +kernel
def t59615 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t59615_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,0,5,0,2] [9] [] t59615 = true := by
  decide +kernel
def t59614 : CertTree := (.conflictDup 1 3 9 11)
theorem t59614_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,0,0,5,9,2] [] [] t59614 = true := by
  decide +kernel
def t59613 : CertTree := (.branch false t97229 [(3,t97230),(6,t97231),(9,t97232)])
theorem t59613_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,0,9,5,0,2] [] [] t59613 = true := by
  dsimp only [t59613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97229_ok,t97230_ok,t97231_ok,t97232_ok]
  decide +kernel
def t59612 : CertTree := (.branch false t97225 [(3,t97226),(7,t97227),(9,t97228)])
theorem t59612_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,9,0,5,0,2] [] [] t59612 = true := by
  dsimp only [t59612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97225_ok,t97226_ok,t97227_ok,t97228_ok]
  decide +kernel
def t59611 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t59611_ok : checkTreeNode 12 85 10 [1,3,8,9,6,7,0,0,5,0,2] [] [] t59611 = true := by
  decide +kernel
def t59610 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t59610_ok : checkTreeNode 12 85 10 [1,3,8,0,6,7,0,0,5,0,2] [9] [] t59610 = true := by
  decide +kernel
def t59609 : CertTree := (.branch false t97221 [(2,t97222),(5,t97223),(7,t97224)])
theorem t59609_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,8,0,5,9,2] [] [] t59609 = true := by
  dsimp only [t59609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97221_ok,t97222_ok,t97223_ok,t97224_ok]
  decide +kernel
def t59608 : CertTree := (.branch false t97217 [(2,t97218),(5,t97219),(9,t97220)])
theorem t59608_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,8,9,5,0,2] [] [] t59608 = true := by
  dsimp only [t59608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97217_ok,t97218_ok,t97219_ok,t97220_ok]
  decide +kernel
def t59607 : CertTree := (.branch false t97213 [(2,t97214),(7,t97215),(9,t97216)])
theorem t59607_ok : checkTreeNode 12 85 10 [1,3,0,7,6,9,8,0,5,0,2] [] [] t59607 = true := by
  dsimp only [t59607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97213_ok,t97214_ok,t97215_ok,t97216_ok]
  decide +kernel
def t59606 : CertTree := (.conflictDup 0 3 3 5)
theorem t59606_ok : checkTreeNode 12 85 10 [1,3,9,7,6,0,8,0,5,0,2] [] [] t59606 = true := by
  decide +kernel
def t59605 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59605_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,8,0,5,0,2] [9] [] t59605 = true := by
  decide +kernel
def t59604 : CertTree := (.conflictDup 4 6 8 10)
theorem t59604_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,0,5,9,2] [] [] t59604 = true := by
  decide +kernel
def t59603 : CertTree := (.conflictDup 4 6 7 9)
theorem t59603_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,9,5,0,2] [] [] t59603 = true := by
  decide +kernel
def t59602 : CertTree := (.branch false t97209 [(2,t97210),(7,t97211),(9,t97212)])
theorem t59602_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,9,0,5,0,2] [] [] t59602 = true := by
  dsimp only [t59602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97209_ok,t97210_ok,t97211_ok,t97212_ok]
  decide +kernel
def t59601 : CertTree := (.conflictDup 0 3 3 5)
theorem t59601_ok : checkTreeNode 12 85 10 [1,3,9,7,6,8,0,0,5,0,2] [] [] t59601 = true := by
  decide +kernel
def t59600 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t59600_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,0,5,0,2] [9] [] t59600 = true := by
  decide +kernel
def t59599 : CertTree := (.conflictDup 0 3 9 11)
theorem t59599_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,0,8,5,9,2] [] [] t59599 = true := by
  decide +kernel
def t59598 : CertTree := (.advance 1 3 t97208)
theorem t59598_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,9,8,5,0,2] [] [] t59598 = true := by
  dsimp only [t59598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97208_ok]
  decide +kernel
def t59597 : CertTree := (.advance 1 3 t97207)
theorem t59597_ok : checkTreeNode 12 85 10 [1,3,7,0,6,9,0,8,5,0,2] [] [] t59597 = true := by
  dsimp only [t59597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97207_ok]
  decide +kernel
def t59596 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t59596_ok : checkTreeNode 12 85 10 [1,3,7,9,6,0,0,8,5,0,2] [] [] t59596 = true := by
  decide +kernel
def t59595 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t59595_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,0,8,5,0,2] [9] [] t59595 = true := by
  decide +kernel
def t59594 : CertTree := (.conflictDup 0 3 9 11)
theorem t59594_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,8,0,5,9,2] [] [] t59594 = true := by
  decide +kernel
def t59593 : CertTree := (.advance 1 3 t97206)
theorem t59593_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,8,9,5,0,2] [] [] t59593 = true := by
  dsimp only [t59593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97206_ok]
  decide +kernel
def t59592 : CertTree := (.advance 1 3 t97205)
theorem t59592_ok : checkTreeNode 12 85 10 [1,3,7,0,6,9,8,0,5,0,2] [] [] t59592 = true := by
  dsimp only [t59592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97205_ok]
  decide +kernel
def t59591 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t59591_ok : checkTreeNode 12 85 10 [1,3,7,9,6,0,8,0,5,0,2] [] [] t59591 = true := by
  decide +kernel
def t59590 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t59590_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,8,0,5,0,2] [9] [] t59590 = true := by
  decide +kernel
def t59589 : CertTree := (.conflictDup 0 3 9 11)
theorem t59589_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,0,0,5,9,2] [] [] t59589 = true := by
  decide +kernel
def t59588 : CertTree := (.conflictDup 4 6 7 9)
theorem t59588_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,0,9,5,0,2] [] [] t59588 = true := by
  decide +kernel
def t59587 : CertTree := (.advance 1 3 t97204)
theorem t59587_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,9,0,5,0,2] [] [] t59587 = true := by
  dsimp only [t59587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97204_ok]
  decide +kernel
def t59586 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t59586_ok : checkTreeNode 12 85 10 [1,3,7,9,6,8,0,0,5,0,2] [] [] t59586 = true := by
  decide +kernel
def t59585 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t59585_ok : checkTreeNode 12 85 10 [1,3,7,0,6,8,0,0,5,0,2] [9] [] t59585 = true := by
  decide +kernel
def t31582 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t31582_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,8,5,7,2] [] [] t31582 = true := by
  decide +kernel
def t31581 : CertTree := (.advance 9 11 t59670)
theorem t31581_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,0,5,7,2] [] [] t31581 = true := by
  dsimp only [t31581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59670_ok]
  decide +kernel
def t31580 : CertTree := (.conflictDup 4 6 8 11)
theorem t31580_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,0,5,7,2] [] [] t31580 = true := by
  decide +kernel
def t31579 : CertTree := (.conflictDup 3 5 8 11)
theorem t31579_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,0,5,7,2] [] [] t31579 = true := by
  decide +kernel
def t31578 : CertTree := (.conflictDup 0 3 8 10)
theorem t31578_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,0,5,7,2] [] [] t31578 = true := by
  decide +kernel
def t31577 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t31577_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,0,5,7,2] [8] [] t31577 = true := by
  decide +kernel
def t31576 : CertTree := (.branch false t59665 [(2,t59666),(3,t59667),(5,t59668),(6,t59669)])
theorem t31576_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,7,5,8,2] [] [] t31576 = true := by
  dsimp only [t31576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59665_ok,t59666_ok,t59667_ok,t59668_ok,t59669_ok]
  decide +kernel
def t31575 : CertTree := (.branch false t59660 [(2,t59661),(3,t59662),(5,t59663),(9,t59664)])
theorem t31575_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,7,5,0,2] [] [] t31575 = true := by
  dsimp only [t31575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59660_ok,t59661_ok,t59662_ok,t59663_ok,t59664_ok]
  decide +kernel
def t31574 : CertTree := (.branch false t59655 [(2,t59656),(3,t59657),(6,t59658),(9,t59659)])
theorem t31574_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,7,5,0,2] [] [] t31574 = true := by
  dsimp only [t31574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59655_ok,t59656_ok,t59657_ok,t59658_ok,t59659_ok]
  decide +kernel
def t31573 : CertTree := (.branch false t59650 [(2,t59651),(5,t59652),(6,t59653),(9,t59654)])
theorem t31573_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,7,5,0,2] [] [] t31573 = true := by
  dsimp only [t31573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59650_ok,t59651_ok,t59652_ok,t59653_ok,t59654_ok]
  decide +kernel
def t31572 : CertTree := (.conflictDup 0 3 7 9)
theorem t31572_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,7,5,0,2] [] [] t31572 = true := by
  decide +kernel
def t31571 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t31571_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,7,5,0,2] [8] [] t31571 = true := by
  decide +kernel
def t31570 : CertTree := (.branch false t59645 [(2,t59646),(3,t59647),(5,t59648),(7,t59649)])
theorem t31570_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,0,5,8,2] [] [] t31570 = true := by
  dsimp only [t31570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59645_ok,t59646_ok,t59647_ok,t59648_ok,t59649_ok]
  decide +kernel
def t31569 : CertTree := (.branch false t59640 [(2,t59641),(3,t59642),(5,t59643),(9,t59644)])
theorem t31569_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,8,5,0,2] [] [] t31569 = true := by
  dsimp only [t31569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59640_ok,t59641_ok,t59642_ok,t59643_ok,t59644_ok]
  decide +kernel
def t31568 : CertTree := (.branch false t59635 [(2,t59636),(3,t59637),(7,t59638),(9,t59639)])
theorem t31568_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,7,0,5,0,2] [] [] t31568 = true := by
  dsimp only [t31568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59635_ok,t59636_ok,t59637_ok,t59638_ok,t59639_ok]
  decide +kernel
def t31567 : CertTree := (.branch false t59630 [(2,t59631),(5,t59632),(7,t59633),(9,t59634)])
theorem t31567_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,7,0,5,0,2] [] [] t31567 = true := by
  dsimp only [t31567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59630_ok,t59631_ok,t59632_ok,t59633_ok,t59634_ok]
  decide +kernel
def t31566 : CertTree := (.branch false t59625 [(3,t59626),(5,t59627),(7,t59628),(9,t59629)])
theorem t31566_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,7,0,5,0,2] [] [] t31566 = true := by
  dsimp only [t31566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59625_ok,t59626_ok,t59627_ok,t59628_ok,t59629_ok]
  decide +kernel
def t31565 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t31565_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,0,5,0,2] [8] [] t31565 = true := by
  decide +kernel
def t31564 : CertTree := (.conflictDup 4 6 8 10)
theorem t31564_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,0,5,8,2] [] [] t31564 = true := by
  decide +kernel
def t31563 : CertTree := (.conflictDup 4 6 7 9)
theorem t31563_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,8,5,0,2] [] [] t31563 = true := by
  decide +kernel
def t31562 : CertTree := (.branch false t59620 [(2,t59621),(3,t59622),(7,t59623),(9,t59624)])
theorem t31562_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,8,0,5,0,2] [] [] t31562 = true := by
  dsimp only [t31562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59620_ok,t59621_ok,t59622_ok,t59623_ok,t59624_ok]
  decide +kernel
def t31561 : CertTree := (.branch false t59615 [(2,t59616),(6,t59617),(7,t59618),(9,t59619)])
theorem t31561_ok : checkTreeNode 12 85 9 [1,3,0,8,6,7,0,0,5,0,2] [] [] t31561 = true := by
  dsimp only [t31561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59615_ok,t59616_ok,t59617_ok,t59618_ok,t59619_ok]
  decide +kernel
def t31560 : CertTree := (.branch false t59610 [(3,t59611),(6,t59612),(7,t59613),(9,t59614)])
theorem t31560_ok : checkTreeNode 12 85 9 [1,3,8,0,6,7,0,0,5,0,2] [] [] t31560 = true := by
  dsimp only [t31560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59610_ok,t59611_ok,t59612_ok,t59613_ok,t59614_ok]
  decide +kernel
def t31559 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t31559_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,0,5,0,2] [8] [] t31559 = true := by
  decide +kernel
def t31558 : CertTree := (.conflictDup 3 5 8 10)
theorem t31558_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,0,5,8,2] [] [] t31558 = true := by
  decide +kernel
def t31557 : CertTree := (.conflictDup 3 5 7 9)
theorem t31557_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,8,5,0,2] [] [] t31557 = true := by
  decide +kernel
def t31556 : CertTree := (.branch false t59605 [(2,t59606),(5,t59607),(7,t59608),(9,t59609)])
theorem t31556_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,8,0,5,0,2] [] [] t31556 = true := by
  dsimp only [t31556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59605_ok,t59606_ok,t59607_ok,t59608_ok,t59609_ok]
  decide +kernel
def t31555 : CertTree := (.branch false t59600 [(2,t59601),(6,t59602),(7,t59603),(9,t59604)])
theorem t31555_ok : checkTreeNode 12 85 9 [1,3,0,7,6,8,0,0,5,0,2] [] [] t31555 = true := by
  dsimp only [t31555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59600_ok,t59601_ok,t59602_ok,t59603_ok,t59604_ok]
  decide +kernel
def t31554 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t31554_ok : checkTreeNode 12 85 9 [1,3,8,7,6,0,0,0,5,0,2] [] [] t31554 = true := by
  decide +kernel
def t31553 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t31553_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,0,5,0,2] [8] [] t31553 = true := by
  decide +kernel
def t31552 : CertTree := (.conflictDup 1 3 9 11)
theorem t31552_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,0,0,5,8,2] [] [] t31552 = true := by
  decide +kernel
def t31551 : CertTree := (.branch false t59595 [(3,t59596),(5,t59597),(6,t59598),(9,t59599)])
theorem t31551_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,0,8,5,0,2] [] [] t31551 = true := by
  dsimp only [t31551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59595_ok,t59596_ok,t59597_ok,t59598_ok,t59599_ok]
  decide +kernel
def t31550 : CertTree := (.branch false t59590 [(3,t59591),(5,t59592),(7,t59593),(9,t59594)])
theorem t31550_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,8,0,5,0,2] [] [] t31550 = true := by
  dsimp only [t31550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59590_ok,t59591_ok,t59592_ok,t59593_ok,t59594_ok]
  decide +kernel
def t31549 : CertTree := (.branch false t59585 [(3,t59586),(6,t59587),(7,t59588),(9,t59589)])
theorem t31549_ok : checkTreeNode 12 85 9 [1,3,7,0,6,8,0,0,5,0,2] [] [] t31549 = true := by
  dsimp only [t31549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59585_ok,t59586_ok,t59587_ok,t59588_ok,t59589_ok]
  decide +kernel
def t31548 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t31548_ok : checkTreeNode 12 85 9 [1,3,7,8,6,0,0,0,5,0,2] [] [] t31548 = true := by
  decide +kernel
def t31547 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t31547_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,0,0,5,0,2] [8] [] t31547 = true := by
  decide +kernel
def t15693 : CertTree := (.branch false t31577 [(2,t31578),(3,t31579),(5,t31580),(6,t31581),(7,t31582)])
theorem t15693_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,0,5,7,2] [] [] t15693 = true := by
  dsimp only [t15693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31577_ok,t31578_ok,t31579_ok,t31580_ok,t31581_ok,t31582_ok]
  decide +kernel
def t15692 : CertTree := (.branch false t31571 [(2,t31572),(3,t31573),(5,t31574),(6,t31575),(9,t31576)])
theorem t15692_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,7,5,0,2] [] [] t15692 = true := by
  dsimp only [t15692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31571_ok,t31572_ok,t31573_ok,t31574_ok,t31575_ok,t31576_ok]
  decide +kernel
def t15691 : CertTree := (.branch false t31565 [(2,t31566),(3,t31567),(5,t31568),(7,t31569),(9,t31570)])
theorem t15691_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,7,0,5,0,2] [] [] t15691 = true := by
  dsimp only [t15691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31565_ok,t31566_ok,t31567_ok,t31568_ok,t31569_ok,t31570_ok]
  decide +kernel
def t15690 : CertTree := (.branch false t31559 [(2,t31560),(3,t31561),(6,t31562),(7,t31563),(9,t31564)])
theorem t15690_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,0,0,5,0,2] [] [] t15690 = true := by
  dsimp only [t15690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31559_ok,t31560_ok,t31561_ok,t31562_ok,t31563_ok,t31564_ok]
  decide +kernel
def t15689 : CertTree := (.branch false t31553 [(2,t31554),(5,t31555),(6,t31556),(7,t31557),(9,t31558)])
theorem t15689_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,0,0,5,0,2] [] [] t15689 = true := by
  dsimp only [t15689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31553_ok,t31554_ok,t31555_ok,t31556_ok,t31557_ok,t31558_ok]
  decide +kernel
def t15688 : CertTree := (.branch false t31547 [(3,t31548),(5,t31549),(6,t31550),(7,t31551),(9,t31552)])
theorem t15688_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,0,0,5,0,2] [] [] t15688 = true := by
  dsimp only [t15688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31547_ok,t31548_ok,t31549_ok,t31550_ok,t31551_ok,t31552_ok]
  decide +kernel
def t15687 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t15687_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,0,5,0,2] [7] [] t15687 = true := by
  decide +kernel
def t7244 : CertTree := (.branch false t15687 [(2,t15688),(3,t15689),(5,t15690),(6,t15691),(7,t15692),(9,t15693)])
theorem t7244_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,0,0,5,0,2] [] [] t7244 = true := by
  dsimp only [t7244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15687_ok,t15688_ok,t15689_ok,t15690_ok,t15691_ok,t15692_ok,t15693_ok]
  decide +kernel
end Pure12L85
