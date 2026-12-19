import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210846 : CertTree := (.conflictDup 3 6 7 10)
theorem t210846_ok : checkTreeNode 12 85 17 [4,1,13,16,7,3,12,9,11,6,2] [] [] t210846 = true := by
  decide +kernel
def t210845 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210845_ok : checkTreeNode 12 85 17 [4,1,13,0,7,3,12,9,11,6,2] [16] [] t210845 = true := by
  decide +kernel
def t210057 : CertTree := (.branch false t210845 [(3,t210846)])
theorem t210057_ok : checkTreeNode 12 85 16 [4,1,13,0,7,3,12,9,11,6,2] [] [] t210057 = true := by
  dsimp only [t210057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210845_ok,t210846_ok]
  decide +kernel
def t210056 : CertTree := (.conflictDup 0 3 8 11)
theorem t210056_ok : checkTreeNode 12 85 16 [4,1,15,9,7,3,11,13,12,6,2] [] [] t210056 = true := by
  decide +kernel
def t210055 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210055_ok : checkTreeNode 12 85 16 [4,1,0,9,7,3,11,13,12,6,2] [15] [] t210055 = true := by
  decide +kernel
def t207543 : CertTree := (.conflictDup 2 4 7 9)
theorem t207543_ok : checkTreeNode 12 85 15 [4,1,12,11,0,3,7,9,14,6,2] [] [] t207543 = true := by
  decide +kernel
def t207542 : CertTree := (.conflictDup 1 4 4 7)
theorem t207542_ok : checkTreeNode 12 85 15 [4,1,12,11,14,3,7,9,0,6,2] [] [] t207542 = true := by
  decide +kernel
def t207541 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t207541_ok : checkTreeNode 12 85 15 [4,1,12,11,0,3,7,9,0,6,2] [14] [] t207541 = true := by
  decide +kernel
def t207540 : CertTree := (.conflictDup 1 3 8 10)
theorem t207540_ok : checkTreeNode 12 85 15 [4,1,14,12,7,3,13,11,9,6,2] [] [] t207540 = true := by
  decide +kernel
def t207539 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207539_ok : checkTreeNode 12 85 15 [4,1,0,12,7,3,13,11,9,6,2] [14] [] t207539 = true := by
  decide +kernel
def t207538 : CertTree := (.advance 5 7 t210057)
theorem t207538_ok : checkTreeNode 12 85 15 [4,1,13,0,7,3,12,9,11,6,2] [] [] t207538 = true := by
  dsimp only [t207538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210057_ok]
  decide +kernel
def t207537 : CertTree := (.branch false t210055 [(2,t210056)])
theorem t207537_ok : checkTreeNode 12 85 15 [4,1,0,9,7,3,11,13,12,6,2] [] [] t207537 = true := by
  dsimp only [t207537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210055_ok,t210056_ok]
  decide +kernel
def t207536 : CertTree := (.conflictDup 4 7 8 11)
theorem t207536_ok : checkTreeNode 12 85 15 [4,1,0,7,9,3,10,11,14,6,2] [] [] t207536 = true := by
  decide +kernel
def t207535 : CertTree := (.conflictDup 2 4 6 8)
theorem t207535_ok : checkTreeNode 12 85 15 [4,1,14,7,9,3,10,11,0,6,2] [] [] t207535 = true := by
  decide +kernel
def t207534 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207534_ok : checkTreeNode 12 85 15 [4,1,0,7,9,3,10,11,0,6,2] [14] [] t207534 = true := by
  decide +kernel
def t200590 : CertTree := (.conflictDup 3 6 7 10)
theorem t200590_ok : checkTreeNode 12 85 14 [4,1,0,11,13,3,7,12,9,6,2] [] [] t200590 = true := by
  decide +kernel
def t200589 : CertTree := (.conflictDup 0 4 7 11)
theorem t200589_ok : checkTreeNode 12 85 14 [4,1,13,11,0,3,7,12,9,6,2] [] [] t200589 = true := by
  decide +kernel
def t200588 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200588_ok : checkTreeNode 12 85 14 [4,1,0,11,0,3,7,12,9,6,2] [13] [] t200588 = true := by
  decide +kernel
def t200587 : CertTree := (.conflictDup 4 7 8 11)
theorem t200587_ok : checkTreeNode 12 85 14 [4,1,0,12,11,3,7,9,13,6,2] [] [] t200587 = true := by
  decide +kernel
def t200586 : CertTree := (.conflictDup 0 4 4 8)
theorem t200586_ok : checkTreeNode 12 85 14 [4,1,13,12,11,3,7,9,0,6,2] [] [] t200586 = true := by
  decide +kernel
def t200585 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200585_ok : checkTreeNode 12 85 14 [4,1,0,12,11,3,7,9,0,6,2] [13] [] t200585 = true := by
  decide +kernel
def t200584 : CertTree := (.conflictDup 3 6 7 10)
theorem t200584_ok : checkTreeNode 12 85 14 [4,1,0,11,13,3,7,9,12,6,2] [] [] t200584 = true := by
  decide +kernel
def t200583 : CertTree := (.conflictDup 0 3 8 10)
theorem t200583_ok : checkTreeNode 12 85 14 [4,1,13,11,0,3,7,9,12,6,2] [] [] t200583 = true := by
  decide +kernel
def t200582 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200582_ok : checkTreeNode 12 85 14 [4,1,0,11,0,3,7,9,12,6,2] [13] [] t200582 = true := by
  decide +kernel
def t200581 : CertTree := (.conflictDup 5 8 8 10)
theorem t200581_ok : checkTreeNode 12 85 14 [4,1,0,11,12,3,7,9,13,6,2] [] [] t200581 = true := by
  decide +kernel
def t200580 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t200580_ok : checkTreeNode 12 85 14 [4,1,13,11,12,3,7,9,0,6,2] [] [] t200580 = true := by
  decide +kernel
def t200579 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200579_ok : checkTreeNode 12 85 14 [4,1,0,11,12,3,7,9,0,6,2] [13] [] t200579 = true := by
  decide +kernel
def t200578 : CertTree := (.branch false t207541 [(4,t207542),(8,t207543)])
theorem t200578_ok : checkTreeNode 12 85 14 [4,1,12,11,0,3,7,9,0,6,2] [] [] t200578 = true := by
  dsimp only [t200578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207541_ok,t207542_ok,t207543_ok]
  decide +kernel
def t200577 : CertTree := (.conflictDup 3 6 7 9)
theorem t200577_ok : checkTreeNode 12 85 14 [4,1,0,9,12,3,7,13,11,6,2] [] [] t200577 = true := by
  decide +kernel
def t200576 : CertTree := (.conflictDup 2 4 4 7)
theorem t200576_ok : checkTreeNode 12 85 14 [4,1,13,9,12,3,7,0,11,6,2] [] [] t200576 = true := by
  decide +kernel
def t200575 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200575_ok : checkTreeNode 12 85 14 [4,1,0,9,12,3,7,0,11,6,2] [13] [] t200575 = true := by
  decide +kernel
def t200574 : CertTree := (.conflictDup 4 7 8 11)
theorem t200574_ok : checkTreeNode 12 85 14 [4,1,0,9,11,3,7,12,13,6,2] [] [] t200574 = true := by
  decide +kernel
def t200573 : CertTree := (.conflictDup 2 4 5 8)
theorem t200573_ok : checkTreeNode 12 85 14 [4,1,13,9,11,3,7,12,0,6,2] [] [] t200573 = true := by
  decide +kernel
def t200572 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200572_ok : checkTreeNode 12 85 14 [4,1,0,9,11,3,7,12,0,6,2] [13] [] t200572 = true := by
  decide +kernel
def t200571 : CertTree := (.branch false t207539 [(2,t207540)])
theorem t200571_ok : checkTreeNode 12 85 14 [4,1,0,12,7,3,13,11,9,6,2] [] [] t200571 = true := by
  dsimp only [t200571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207539_ok,t207540_ok]
  decide +kernel
def t200570 : CertTree := (.conflictDup 1 4 7 10)
theorem t200570_ok : checkTreeNode 12 85 14 [4,1,13,12,7,3,0,11,9,6,2] [] [] t200570 = true := by
  decide +kernel
def t200569 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200569_ok : checkTreeNode 12 85 14 [4,1,0,12,7,3,0,11,9,6,2] [13] [] t200569 = true := by
  decide +kernel
def t200568 : CertTree := (.conflictDup 3 5 7 9)
theorem t200568_ok : checkTreeNode 12 85 14 [4,1,0,13,7,3,12,9,11,6,2] [] [] t200568 = true := by
  decide +kernel
def t200567 : CertTree := (.advance 1 3 t207538)
theorem t200567_ok : checkTreeNode 12 85 14 [4,1,13,0,7,3,12,9,11,6,2] [] [] t200567 = true := by
  dsimp only [t200567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207538_ok]
  decide +kernel
def t200566 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t200566_ok : checkTreeNode 12 85 14 [4,1,0,0,7,3,12,9,11,6,2] [13] [] t200566 = true := by
  decide +kernel
def t200565 : CertTree := (.conflictDup 4 7 8 11)
theorem t200565_ok : checkTreeNode 12 85 14 [4,1,0,12,7,3,11,9,13,6,2] [] [] t200565 = true := by
  decide +kernel
def t200564 : CertTree := (.conflictDup 1 3 5 7)
theorem t200564_ok : checkTreeNode 12 85 14 [4,1,13,12,7,3,11,9,0,6,2] [] [] t200564 = true := by
  decide +kernel
def t200563 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200563_ok : checkTreeNode 12 85 14 [4,1,0,12,7,3,11,9,0,6,2] [13] [] t200563 = true := by
  decide +kernel
def t200562 : CertTree := (.conflictDup 4 7 7 9)
theorem t200562_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,13,11,12,6,2] [] [] t200562 = true := by
  decide +kernel
def t200561 : CertTree := (.conflictDup 0 3 8 10)
theorem t200561_ok : checkTreeNode 12 85 14 [4,1,13,9,7,3,0,11,12,6,2] [] [] t200561 = true := by
  decide +kernel
def t200560 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200560_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,0,11,12,6,2] [13] [] t200560 = true := by
  decide +kernel
def t200559 : CertTree := (.conflictDup 3 6 8 10)
theorem t200559_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,12,11,13,6,2] [] [] t200559 = true := by
  decide +kernel
def t200558 : CertTree := (.conflictDup 1 4 6 8)
theorem t200558_ok : checkTreeNode 12 85 14 [4,1,13,9,7,3,12,11,0,6,2] [] [] t200558 = true := by
  decide +kernel
def t200557 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200557_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,12,11,0,6,2] [13] [] t200557 = true := by
  decide +kernel
def t200556 : CertTree := (.advance 5 7 t207537)
theorem t200556_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,11,13,12,6,2] [] [] t200556 = true := by
  dsimp only [t200556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207537_ok]
  decide +kernel
def t200555 : CertTree := (.conflictDup 0 3 8 10)
theorem t200555_ok : checkTreeNode 12 85 14 [4,1,13,9,7,3,11,0,12,6,2] [] [] t200555 = true := by
  decide +kernel
def t200554 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200554_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,11,0,12,6,2] [13] [] t200554 = true := by
  decide +kernel
def t200553 : CertTree := (.conflictDup 4 7 8 11)
theorem t200553_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,11,12,13,6,2] [] [] t200553 = true := by
  decide +kernel
def t200552 : CertTree := (.conflictDup 1 4 6 8)
theorem t200552_ok : checkTreeNode 12 85 14 [4,1,13,9,7,3,11,12,0,6,2] [] [] t200552 = true := by
  decide +kernel
def t200551 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200551_ok : checkTreeNode 12 85 14 [4,1,0,9,7,3,11,12,0,6,2] [13] [] t200551 = true := by
  decide +kernel
def t200550 : CertTree := (.conflictDup 4 6 8 10)
theorem t200550_ok : checkTreeNode 12 85 14 [4,1,0,7,13,3,9,11,10,6,2] [] [] t200550 = true := by
  decide +kernel
def t200549 : CertTree := (.conflictDup 0 3 8 11)
theorem t200549_ok : checkTreeNode 12 85 14 [4,1,13,7,0,3,9,11,10,6,2] [] [] t200549 = true := by
  decide +kernel
def t200548 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200548_ok : checkTreeNode 12 85 14 [4,1,0,7,0,3,9,11,10,6,2] [13] [] t200548 = true := by
  decide +kernel
def t200547 : CertTree := (.conflictDup 3 6 8 11)
theorem t200547_ok : checkTreeNode 12 85 14 [4,1,0,7,11,3,9,10,13,6,2] [] [] t200547 = true := by
  decide +kernel
def t200546 : CertTree := (.conflictDup 1 3 4 6)
theorem t200546_ok : checkTreeNode 12 85 14 [4,1,13,7,11,3,9,10,0,6,2] [] [] t200546 = true := by
  decide +kernel
def t200545 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200545_ok : checkTreeNode 12 85 14 [4,1,0,7,11,3,9,10,0,6,2] [13] [] t200545 = true := by
  decide +kernel
def t200544 : CertTree := (.conflictDup 6 8 8 11)
theorem t200544_ok : checkTreeNode 12 85 14 [4,1,0,7,9,3,11,10,13,6,2] [] [] t200544 = true := by
  decide +kernel
def t200543 : CertTree := (.conflictDup 1 4 6 8)
theorem t200543_ok : checkTreeNode 12 85 14 [4,1,13,7,9,3,11,10,0,6,2] [] [] t200543 = true := by
  decide +kernel
def t200542 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200542_ok : checkTreeNode 12 85 14 [4,1,0,7,9,3,11,10,0,6,2] [13] [] t200542 = true := by
  decide +kernel
def t200541 : CertTree := (.branch false t207534 [(2,t207535),(8,t207536)])
theorem t200541_ok : checkTreeNode 12 85 14 [4,1,0,7,9,3,10,11,0,6,2] [] [] t200541 = true := by
  dsimp only [t200541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207534_ok,t207535_ok,t207536_ok]
  decide +kernel
def t184403 : CertTree := (.branch false t200588 [(2,t200589),(4,t200590)])
theorem t184403_ok : checkTreeNode 12 85 13 [4,1,0,11,0,3,7,12,9,6,2] [] [] t184403 = true := by
  dsimp only [t184403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200588_ok,t200589_ok,t200590_ok]
  decide +kernel
def t184402 : CertTree := (.conflictDup 4 6 8 10)
theorem t184402_ok : checkTreeNode 12 85 13 [4,1,0,11,12,3,7,0,9,6,2] [] [] t184402 = true := by
  decide +kernel
def t184401 : CertTree := (.conflictDup 0 3 8 11)
theorem t184401_ok : checkTreeNode 12 85 13 [4,1,12,11,0,3,7,0,9,6,2] [] [] t184401 = true := by
  decide +kernel
def t184400 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184400_ok : checkTreeNode 12 85 13 [4,1,0,11,0,3,7,0,9,6,2] [12] [] t184400 = true := by
  decide +kernel
def t184399 : CertTree := (.conflictDup 4 7 7 9)
theorem t184399_ok : checkTreeNode 12 85 13 [4,1,0,0,11,3,7,9,12,6,2] [] [] t184399 = true := by
  decide +kernel
def t184398 : CertTree := (.branch false t200585 [(2,t200586),(8,t200587)])
theorem t184398_ok : checkTreeNode 12 85 13 [4,1,0,12,11,3,7,9,0,6,2] [] [] t184398 = true := by
  dsimp only [t184398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200585_ok,t200586_ok,t200587_ok]
  decide +kernel
def t184397 : CertTree := (.dual 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] [])
theorem t184397_ok : checkTreeNode 12 85 13 [4,1,12,0,11,3,7,9,0,6,2] [] [] t184397 = true := by
  decide +kernel
def t184396 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184396_ok : checkTreeNode 12 85 13 [4,1,0,0,11,3,7,9,0,6,2] [12] [] t184396 = true := by
  decide +kernel
def t184395 : CertTree := (.branch false t200582 [(2,t200583),(4,t200584)])
theorem t184395_ok : checkTreeNode 12 85 13 [4,1,0,11,0,3,7,9,12,6,2] [] [] t184395 = true := by
  dsimp only [t184395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200582_ok,t200583_ok,t200584_ok]
  decide +kernel
def t184394 : CertTree := (.branch false t200579 [(2,t200580),(8,t200581)])
theorem t184394_ok : checkTreeNode 12 85 13 [4,1,0,11,12,3,7,9,0,6,2] [] [] t184394 = true := by
  dsimp only [t184394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200579_ok,t200580_ok,t200581_ok]
  decide +kernel
def t184393 : CertTree := (.advance 1 3 t200578)
theorem t184393_ok : checkTreeNode 12 85 13 [4,1,12,11,0,3,7,9,0,6,2] [] [] t184393 = true := by
  dsimp only [t184393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200578_ok]
  decide +kernel
def t184392 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184392_ok : checkTreeNode 12 85 13 [4,1,0,11,0,3,7,9,0,6,2] [12] [] t184392 = true := by
  decide +kernel
def t184391 : CertTree := (.conflictDup 6 8 8 11)
theorem t184391_ok : checkTreeNode 12 85 13 [4,1,0,9,0,3,7,12,11,6,2] [] [] t184391 = true := by
  decide +kernel
def t184390 : CertTree := (.branch false t200575 [(2,t200576),(7,t200577)])
theorem t184390_ok : checkTreeNode 12 85 13 [4,1,0,9,12,3,7,0,11,6,2] [] [] t184390 = true := by
  dsimp only [t184390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200575_ok,t200576_ok,t200577_ok]
  decide +kernel
def t184389 : CertTree := (.conflictDup 0 3 8 10)
theorem t184389_ok : checkTreeNode 12 85 13 [4,1,12,9,0,3,7,0,11,6,2] [] [] t184389 = true := by
  decide +kernel
def t184388 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184388_ok : checkTreeNode 12 85 13 [4,1,0,9,0,3,7,0,11,6,2] [12] [] t184388 = true := by
  decide +kernel
def t184387 : CertTree := (.conflictDup 6 8 8 10)
theorem t184387_ok : checkTreeNode 12 85 13 [4,1,0,9,0,3,7,11,12,6,2] [] [] t184387 = true := by
  decide +kernel
def t184386 : CertTree := (.conflictDup 3 5 5 8)
theorem t184386_ok : checkTreeNode 12 85 13 [4,1,0,9,12,3,7,11,0,6,2] [] [] t184386 = true := by
  decide +kernel
def t184385 : CertTree := (.conflictDup 2 4 5 8)
theorem t184385_ok : checkTreeNode 12 85 13 [4,1,12,9,0,3,7,11,0,6,2] [] [] t184385 = true := by
  decide +kernel
def t184384 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184384_ok : checkTreeNode 12 85 13 [4,1,0,9,0,3,7,11,0,6,2] [12] [] t184384 = true := by
  decide +kernel
def t184383 : CertTree := (.conflictDup 3 5 8 11)
theorem t184383_ok : checkTreeNode 12 85 13 [4,1,0,9,11,3,7,0,12,6,2] [] [] t184383 = true := by
  decide +kernel
def t184382 : CertTree := (.branch false t200572 [(2,t200573),(8,t200574)])
theorem t184382_ok : checkTreeNode 12 85 13 [4,1,0,9,11,3,7,12,0,6,2] [] [] t184382 = true := by
  dsimp only [t184382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200572_ok,t200573_ok,t200574_ok]
  decide +kernel
def t184381 : CertTree := (.conflictDup 2 4 4 7)
theorem t184381_ok : checkTreeNode 12 85 13 [4,1,12,9,11,3,7,0,0,6,2] [] [] t184381 = true := by
  decide +kernel
def t184380 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184380_ok : checkTreeNode 12 85 13 [4,1,0,9,11,3,7,0,0,6,2] [12] [] t184380 = true := by
  decide +kernel
def t184379 : CertTree := (.conflictDup 5 7 8 10)
theorem t184379_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,12,11,9,6,2] [] [] t184379 = true := by
  decide +kernel
def t184378 : CertTree := (.branch false t200569 [(2,t200570),(6,t200571)])
theorem t184378_ok : checkTreeNode 12 85 13 [4,1,0,12,7,3,0,11,9,6,2] [] [] t184378 = true := by
  dsimp only [t184378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200569_ok,t200570_ok,t200571_ok]
  decide +kernel
def t184377 : CertTree := (.conflictDup 0 3 8 11)
theorem t184377_ok : checkTreeNode 12 85 13 [4,1,12,0,7,3,0,11,9,6,2] [] [] t184377 = true := by
  decide +kernel
def t184376 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184376_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,0,11,9,6,2] [12] [] t184376 = true := by
  decide +kernel
def t184375 : CertTree := (.conflictDup 3 6 7 9)
theorem t184375_ok : checkTreeNode 12 85 13 [4,1,0,11,7,3,0,12,9,6,2] [] [] t184375 = true := by
  decide +kernel
def t184374 : CertTree := (.conflictDup 5 7 8 10)
theorem t184374_ok : checkTreeNode 12 85 13 [4,1,0,11,7,3,12,0,9,6,2] [] [] t184374 = true := by
  decide +kernel
def t184373 : CertTree := (.conflictDup 0 3 8 11)
theorem t184373_ok : checkTreeNode 12 85 13 [4,1,12,11,7,3,0,0,9,6,2] [] [] t184373 = true := by
  decide +kernel
def t184372 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t184372_ok : checkTreeNode 12 85 13 [4,1,0,11,7,3,0,0,9,6,2] [12] [] t184372 = true := by
  decide +kernel
def t184371 : CertTree := (.branch false t200566 [(2,t200567),(3,t200568)])
theorem t184371_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,12,9,11,6,2] [] [] t184371 = true := by
  dsimp only [t184371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200566_ok,t200567_ok,t200568_ok]
  decide +kernel
def t184370 : CertTree := (.conflictDup 3 5 8 11)
theorem t184370_ok : checkTreeNode 12 85 13 [4,1,0,12,7,3,0,9,11,6,2] [] [] t184370 = true := by
  decide +kernel
def t184369 : CertTree := (.conflictDup 0 3 8 10)
theorem t184369_ok : checkTreeNode 12 85 13 [4,1,12,0,7,3,0,9,11,6,2] [] [] t184369 = true := by
  decide +kernel
def t184368 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184368_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,0,9,11,6,2] [12] [] t184368 = true := by
  decide +kernel
def t184367 : CertTree := (.conflictDup 6 8 8 11)
theorem t184367_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,11,9,12,6,2] [] [] t184367 = true := by
  decide +kernel
def t184366 : CertTree := (.branch false t200563 [(2,t200564),(8,t200565)])
theorem t184366_ok : checkTreeNode 12 85 13 [4,1,0,12,7,3,11,9,0,6,2] [] [] t184366 = true := by
  dsimp only [t184366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200563_ok,t200564_ok,t200565_ok]
  decide +kernel
def t184365 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t184365_ok : checkTreeNode 12 85 13 [4,1,12,0,7,3,11,9,0,6,2] [] [] t184365 = true := by
  decide +kernel
def t184364 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184364_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,11,9,0,6,2] [12] [] t184364 = true := by
  decide +kernel
def t184363 : CertTree := (.conflictDup 3 5 8 10)
theorem t184363_ok : checkTreeNode 12 85 13 [4,1,0,11,7,3,0,9,12,6,2] [] [] t184363 = true := by
  decide +kernel
def t184362 : CertTree := (.conflictDup 3 6 6 8)
theorem t184362_ok : checkTreeNode 12 85 13 [4,1,0,11,7,3,12,9,0,6,2] [] [] t184362 = true := by
  decide +kernel
def t184361 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t184361_ok : checkTreeNode 12 85 13 [4,1,12,11,7,3,0,9,0,6,2] [] [] t184361 = true := by
  decide +kernel
def t184360 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184360_ok : checkTreeNode 12 85 13 [4,1,0,11,7,3,0,9,0,6,2] [12] [] t184360 = true := by
  decide +kernel
def t184359 : CertTree := (.branch false t200560 [(2,t200561),(6,t200562)])
theorem t184359_ok : checkTreeNode 12 85 13 [4,1,0,9,7,3,0,11,12,6,2] [] [] t184359 = true := by
  dsimp only [t184359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200560_ok,t200561_ok,t200562_ok]
  decide +kernel
def t184358 : CertTree := (.branch false t200557 [(2,t200558),(8,t200559)])
theorem t184358_ok : checkTreeNode 12 85 13 [4,1,0,9,7,3,12,11,0,6,2] [] [] t184358 = true := by
  dsimp only [t184358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200557_ok,t200558_ok,t200559_ok]
  decide +kernel
def t184357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t184357_ok : checkTreeNode 12 85 13 [4,1,12,9,7,3,0,11,0,6,2] [] [] t184357 = true := by
  decide +kernel
def t184356 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184356_ok : checkTreeNode 12 85 13 [4,1,0,9,7,3,0,11,0,6,2] [12] [] t184356 = true := by
  decide +kernel
def t184355 : CertTree := (.branch false t200554 [(2,t200555),(7,t200556)])
theorem t184355_ok : checkTreeNode 12 85 13 [4,1,0,9,7,3,11,0,12,6,2] [] [] t184355 = true := by
  dsimp only [t184355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200554_ok,t200555_ok,t200556_ok]
  decide +kernel
def t184354 : CertTree := (.branch false t200551 [(2,t200552),(8,t200553)])
theorem t184354_ok : checkTreeNode 12 85 13 [4,1,0,9,7,3,11,12,0,6,2] [] [] t184354 = true := by
  dsimp only [t184354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200551_ok,t200552_ok,t200553_ok]
  decide +kernel
def t184353 : CertTree := (.conflictDup 2 4 4 7)
theorem t184353_ok : checkTreeNode 12 85 13 [4,1,12,9,7,3,11,0,0,6,2] [] [] t184353 = true := by
  decide +kernel
def t184352 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184352_ok : checkTreeNode 12 85 13 [4,1,0,9,7,3,11,0,0,6,2] [12] [] t184352 = true := by
  decide +kernel
def t184351 : CertTree := (.conflictDup 4 6 8 10)
theorem t184351_ok : checkTreeNode 12 85 13 [4,1,0,7,12,3,11,10,9,6,2] [] [] t184351 = true := by
  decide +kernel
def t184350 : CertTree := (.conflictDup 0 3 8 11)
theorem t184350_ok : checkTreeNode 12 85 13 [4,1,12,7,0,3,11,10,9,6,2] [] [] t184350 = true := by
  decide +kernel
def t184349 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184349_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,11,10,9,6,2] [12] [] t184349 = true := by
  decide +kernel
def t184348 : CertTree := (.conflictDup 5 7 8 10)
theorem t184348_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,12,10,9,6,2] [] [] t184348 = true := by
  decide +kernel
def t184347 : CertTree := (.conflictDup 0 3 8 11)
theorem t184347_ok : checkTreeNode 12 85 13 [4,1,12,7,11,3,0,10,9,6,2] [] [] t184347 = true := by
  decide +kernel
def t184346 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184346_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,0,10,9,6,2] [12] [] t184346 = true := by
  decide +kernel
def t184345 : CertTree := (.conflictDup 4 6 8 10)
theorem t184345_ok : checkTreeNode 12 85 13 [4,1,0,7,12,3,10,11,9,6,2] [] [] t184345 = true := by
  decide +kernel
def t184344 : CertTree := (.conflictDup 0 3 8 11)
theorem t184344_ok : checkTreeNode 12 85 13 [4,1,12,7,0,3,10,11,9,6,2] [] [] t184344 = true := by
  decide +kernel
def t184343 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184343_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,10,11,9,6,2] [12] [] t184343 = true := by
  decide +kernel
def t184342 : CertTree := (.conflictDup 3 6 7 9)
theorem t184342_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,10,12,9,6,2] [] [] t184342 = true := by
  decide +kernel
def t184341 : CertTree := (.conflictDup 0 3 8 11)
theorem t184341_ok : checkTreeNode 12 85 13 [4,1,12,7,11,3,10,0,9,6,2] [] [] t184341 = true := by
  decide +kernel
def t184340 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184340_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,10,0,9,6,2] [12] [] t184340 = true := by
  decide +kernel
def t184339 : CertTree := (.conflictDup 3 5 7 9)
theorem t184339_ok : checkTreeNode 12 85 13 [4,1,0,7,12,3,11,9,10,6,2] [] [] t184339 = true := by
  decide +kernel
def t184338 : CertTree := (.conflictDup 2 4 7 9)
theorem t184338_ok : checkTreeNode 12 85 13 [4,1,12,7,0,3,11,9,10,6,2] [] [] t184338 = true := by
  decide +kernel
def t184337 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184337_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,11,9,10,6,2] [12] [] t184337 = true := by
  decide +kernel
def t184336 : CertTree := (.conflictDup 3 5 8 10)
theorem t184336_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,10,9,12,6,2] [] [] t184336 = true := by
  decide +kernel
def t184335 : CertTree := (.conflictDup 2 4 6 8)
theorem t184335_ok : checkTreeNode 12 85 13 [4,1,12,7,11,3,10,9,0,6,2] [] [] t184335 = true := by
  decide +kernel
def t184334 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184334_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,10,9,0,6,2] [12] [] t184334 = true := by
  decide +kernel
def t184333 : CertTree := (.branch false t200548 [(2,t200549),(4,t200550)])
theorem t184333_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,9,11,10,6,2] [] [] t184333 = true := by
  dsimp only [t184333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200548_ok,t200549_ok,t200550_ok]
  decide +kernel
def t184332 : CertTree := (.branch false t200545 [(2,t200546),(8,t200547)])
theorem t184332_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,9,10,0,6,2] [] [] t184332 = true := by
  dsimp only [t184332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200545_ok,t200546_ok,t200547_ok]
  decide +kernel
def t184331 : CertTree := (.branch false t200542 [(2,t200543),(8,t200544)])
theorem t184331_ok : checkTreeNode 12 85 13 [4,1,0,7,9,3,11,10,0,6,2] [] [] t184331 = true := by
  dsimp only [t184331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200542_ok,t200543_ok,t200544_ok]
  decide +kernel
def t184330 : CertTree := (.advance 5 7 t200541)
theorem t184330_ok : checkTreeNode 12 85 13 [4,1,0,7,9,3,10,11,0,6,2] [] [] t184330 = true := by
  dsimp only [t184330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200541_ok]
  decide +kernel
def t154857 : CertTree := (.dual 3 [(1,p 0x3c91c318818c2)] [])
theorem t154857_ok : checkTreeNode 12 85 12 [4,1,0,0,0,3,7,11,9,6,2] [] [] t154857 = true := by
  decide +kernel
def t154856 : CertTree := (.dual 5 [(1,p 0x13210710830b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t154856_ok : checkTreeNode 12 85 12 [4,1,0,0,11,3,7,0,9,6,2] [] [] t154856 = true := by
  decide +kernel
def t154855 : CertTree := (.branch false t184400 [(2,t184401),(4,t184402),(7,t184403)])
theorem t154855_ok : checkTreeNode 12 85 12 [4,1,0,11,0,3,7,0,9,6,2] [] [] t154855 = true := by
  dsimp only [t154855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184400_ok,t184401_ok,t184402_ok,t184403_ok]
  decide +kernel
def t154854 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t154854_ok : checkTreeNode 12 85 12 [4,1,11,0,0,3,7,0,9,6,2] [] [] t154854 = true := by
  decide +kernel
def t154853 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t154853_ok : checkTreeNode 12 85 12 [4,1,0,0,0,3,7,0,9,6,2] [11] [] t154853 = true := by
  decide +kernel
def t154852 : CertTree := (.conflictDup 5 8 8 11)
theorem t154852_ok : checkTreeNode 12 85 12 [4,1,0,0,0,3,7,9,11,6,2] [] [] t154852 = true := by
  decide +kernel
def t154851 : CertTree := (.branch false t184396 [(2,t184397),(3,t184398),(8,t184399)])
theorem t154851_ok : checkTreeNode 12 85 12 [4,1,0,0,11,3,7,9,0,6,2] [] [] t154851 = true := by
  dsimp only [t154851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184396_ok,t184397_ok,t184398_ok,t184399_ok]
  decide +kernel
def t154850 : CertTree := (.branch false t184392 [(2,t184393),(4,t184394),(8,t184395)])
theorem t154850_ok : checkTreeNode 12 85 12 [4,1,0,11,0,3,7,9,0,6,2] [] [] t154850 = true := by
  dsimp only [t154850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184392_ok,t184393_ok,t184394_ok,t184395_ok]
  decide +kernel
def t154849 : CertTree := (.conflictDup 0 3 6 8)
theorem t154849_ok : checkTreeNode 12 85 12 [4,1,11,0,0,3,7,9,0,6,2] [] [] t154849 = true := by
  decide +kernel
def t154848 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t154848_ok : checkTreeNode 12 85 12 [4,1,0,0,0,3,7,9,0,6,2] [11] [] t154848 = true := by
  decide +kernel
def t154847 : CertTree := (.branch false t184388 [(2,t184389),(4,t184390),(7,t184391)])
theorem t154847_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,7,0,11,6,2] [] [] t154847 = true := by
  dsimp only [t154847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184388_ok,t184389_ok,t184390_ok,t184391_ok]
  decide +kernel
def t154846 : CertTree := (.branch false t184384 [(2,t184385),(4,t184386),(8,t184387)])
theorem t154846_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,7,11,0,6,2] [] [] t154846 = true := by
  dsimp only [t154846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184384_ok,t184385_ok,t184386_ok,t184387_ok]
  decide +kernel
def t154845 : CertTree := (.branch false t184380 [(2,t184381),(7,t184382),(8,t184383)])
theorem t154845_ok : checkTreeNode 12 85 12 [4,1,0,9,11,3,7,0,0,6,2] [] [] t154845 = true := by
  dsimp only [t154845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184380_ok,t184381_ok,t184382_ok,t184383_ok]
  decide +kernel
def t154844 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t154844_ok : checkTreeNode 12 85 12 [4,1,11,9,0,3,7,0,0,6,2] [] [] t154844 = true := by
  decide +kernel
def t154843 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154843_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,7,0,0,6,2] [11] [] t154843 = true := by
  decide +kernel
def t154842 : CertTree := (.branch false t184376 [(2,t184377),(3,t184378),(6,t184379)])
theorem t154842_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,0,11,9,6,2] [] [] t154842 = true := by
  dsimp only [t154842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184376_ok,t184377_ok,t184378_ok,t184379_ok]
  decide +kernel
def t154841 : CertTree := (.dual 2 [(1,p 0x842048e18c4),(1,p 0x84202108)] [])
theorem t154841_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,11,0,9,6,2] [] [] t154841 = true := by
  decide +kernel
def t154840 : CertTree := (.branch false t184372 [(2,t184373),(6,t184374),(7,t184375)])
theorem t154840_ok : checkTreeNode 12 85 12 [4,1,0,11,7,3,0,0,9,6,2] [] [] t154840 = true := by
  dsimp only [t154840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184372_ok,t184373_ok,t184374_ok,t184375_ok]
  decide +kernel
def t154839 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t154839_ok : checkTreeNode 12 85 12 [4,1,11,0,7,3,0,0,9,6,2] [] [] t154839 = true := by
  decide +kernel
def t154838 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t154838_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,0,0,9,6,2] [11] [] t154838 = true := by
  decide +kernel
def t154837 : CertTree := (.branch false t184368 [(2,t184369),(3,t184370),(6,t184371)])
theorem t154837_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,0,9,11,6,2] [] [] t154837 = true := by
  dsimp only [t154837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184368_ok,t184369_ok,t184370_ok,t184371_ok]
  decide +kernel
def t154836 : CertTree := (.branch false t184364 [(2,t184365),(3,t184366),(8,t184367)])
theorem t154836_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,11,9,0,6,2] [] [] t154836 = true := by
  dsimp only [t154836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184364_ok,t184365_ok,t184366_ok,t184367_ok]
  decide +kernel
def t154835 : CertTree := (.branch false t184360 [(2,t184361),(6,t184362),(8,t184363)])
theorem t154835_ok : checkTreeNode 12 85 12 [4,1,0,11,7,3,0,9,0,6,2] [] [] t154835 = true := by
  dsimp only [t154835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184360_ok,t184361_ok,t184362_ok,t184363_ok]
  decide +kernel
def t154834 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t154834_ok : checkTreeNode 12 85 12 [4,1,11,0,7,3,0,9,0,6,2] [] [] t154834 = true := by
  decide +kernel
def t154833 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154833_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,0,9,0,6,2] [11] [] t154833 = true := by
  decide +kernel
def t154832 : CertTree := (.conflictDup 3 6 8 11)
theorem t154832_ok : checkTreeNode 12 85 12 [4,1,0,9,7,3,0,0,11,6,2] [] [] t154832 = true := by
  decide +kernel
def t154831 : CertTree := (.branch false t184356 [(2,t184357),(6,t184358),(8,t184359)])
theorem t154831_ok : checkTreeNode 12 85 12 [4,1,0,9,7,3,0,11,0,6,2] [] [] t154831 = true := by
  dsimp only [t154831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184356_ok,t184357_ok,t184358_ok,t184359_ok]
  decide +kernel
def t154830 : CertTree := (.branch false t184352 [(2,t184353),(7,t184354),(8,t184355)])
theorem t154830_ok : checkTreeNode 12 85 12 [4,1,0,9,7,3,11,0,0,6,2] [] [] t154830 = true := by
  dsimp only [t154830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184352_ok,t184353_ok,t184354_ok,t184355_ok]
  decide +kernel
def t154829 : CertTree := (.conflictDup 0 3 3 5)
theorem t154829_ok : checkTreeNode 12 85 12 [4,1,11,9,7,3,0,0,0,6,2] [] [] t154829 = true := by
  decide +kernel
def t154828 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t154828_ok : checkTreeNode 12 85 12 [4,1,0,9,7,3,0,0,0,6,2] [11] [] t154828 = true := by
  decide +kernel
def t154827 : CertTree := (.branch false t184349 [(2,t184350),(4,t184351)])
theorem t154827_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,11,10,9,6,2] [] [] t154827 = true := by
  dsimp only [t154827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184349_ok,t184350_ok,t184351_ok]
  decide +kernel
def t154826 : CertTree := (.branch false t184346 [(2,t184347),(6,t184348)])
theorem t154826_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,0,10,9,6,2] [] [] t154826 = true := by
  dsimp only [t154826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184346_ok,t184347_ok,t184348_ok]
  decide +kernel
def t154825 : CertTree := (.conflictDup 1 4 7 9)
theorem t154825_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,0,10,9,6,2] [] [] t154825 = true := by
  decide +kernel
def t154824 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154824_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,0,10,9,6,2] [11] [] t154824 = true := by
  decide +kernel
def t154823 : CertTree := (.branch false t184343 [(2,t184344),(4,t184345)])
theorem t154823_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,10,11,9,6,2] [] [] t154823 = true := by
  dsimp only [t154823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184343_ok,t184344_ok,t184345_ok]
  decide +kernel
def t154822 : CertTree := (.branch false t184340 [(2,t184341),(7,t184342)])
theorem t154822_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,10,0,9,6,2] [] [] t154822 = true := by
  dsimp only [t154822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184340_ok,t184341_ok,t184342_ok]
  decide +kernel
def t154821 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t154821_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,10,0,9,6,2] [] [] t154821 = true := by
  decide +kernel
def t154820 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154820_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,10,0,9,6,2] [11] [] t154820 = true := by
  decide +kernel
def t154819 : CertTree := (.branch false t184337 [(2,t184338),(4,t184339)])
theorem t154819_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,11,9,10,6,2] [] [] t154819 = true := by
  dsimp only [t154819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184337_ok,t184338_ok,t184339_ok]
  decide +kernel
def t154818 : CertTree := (.conflictDup 3 5 8 11)
theorem t154818_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,0,9,10,6,2] [] [] t154818 = true := by
  decide +kernel
def t154817 : CertTree := (.conflictDup 2 4 8 11)
theorem t154817_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,0,9,10,6,2] [] [] t154817 = true := by
  decide +kernel
def t154816 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154816_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,0,9,10,6,2] [11] [] t154816 = true := by
  decide +kernel
def t154815 : CertTree := (.conflictDup 6 8 8 11)
theorem t154815_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,10,9,11,6,2] [] [] t154815 = true := by
  decide +kernel
def t154814 : CertTree := (.branch false t184334 [(2,t184335),(8,t184336)])
theorem t154814_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,10,9,0,6,2] [] [] t154814 = true := by
  dsimp only [t154814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184334_ok,t184335_ok,t184336_ok]
  decide +kernel
def t154813 : CertTree := (.conflictDup 1 4 6 8)
theorem t154813_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,10,9,0,6,2] [] [] t154813 = true := by
  decide +kernel
def t154812 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154812_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,10,9,0,6,2] [11] [] t154812 = true := by
  decide +kernel
def t154811 : CertTree := (.conflictDup 3 5 8 10)
theorem t154811_ok : checkTreeNode 12 85 12 [4,1,0,7,10,3,0,9,11,6,2] [] [] t154811 = true := by
  decide +kernel
def t154810 : CertTree := (.conflictDup 3 6 6 8)
theorem t154810_ok : checkTreeNode 12 85 12 [4,1,0,7,10,3,11,9,0,6,2] [] [] t154810 = true := by
  decide +kernel
def t154809 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t154809_ok : checkTreeNode 12 85 12 [4,1,11,7,10,3,0,9,0,6,2] [] [] t154809 = true := by
  decide +kernel
def t154808 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154808_ok : checkTreeNode 12 85 12 [4,1,0,7,10,3,0,9,0,6,2] [11] [] t154808 = true := by
  decide +kernel
def t154807 : CertTree := (.advance 5 7 t184333)
theorem t154807_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,11,10,6,2] [] [] t154807 = true := by
  dsimp only [t154807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184333_ok]
  decide +kernel
def t154806 : CertTree := (.conflictDup 3 5 8 11)
theorem t154806_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,9,0,10,6,2] [] [] t154806 = true := by
  decide +kernel
def t154805 : CertTree := (.conflictDup 2 4 8 11)
theorem t154805_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,9,0,10,6,2] [] [] t154805 = true := by
  decide +kernel
def t154804 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154804_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,0,10,6,2] [11] [] t154804 = true := by
  decide +kernel
def t154803 : CertTree := (.conflictDup 6 8 8 11)
theorem t154803_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,10,11,6,2] [] [] t154803 = true := by
  decide +kernel
def t154802 : CertTree := (.advance 5 7 t184332)
theorem t154802_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,9,10,0,6,2] [] [] t154802 = true := by
  dsimp only [t154802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184332_ok]
  decide +kernel
def t154801 : CertTree := (.conflictDup 1 4 6 8)
theorem t154801_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,9,10,0,6,2] [] [] t154801 = true := by
  decide +kernel
def t154800 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154800_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,10,0,6,2] [11] [] t154800 = true := by
  decide +kernel
def t154799 : CertTree := (.conflictDup 3 5 8 10)
theorem t154799_ok : checkTreeNode 12 85 12 [4,1,0,7,10,3,9,0,11,6,2] [] [] t154799 = true := by
  decide +kernel
def t154798 : CertTree := (.conflictDup 3 6 6 8)
theorem t154798_ok : checkTreeNode 12 85 12 [4,1,0,7,10,3,9,11,0,6,2] [] [] t154798 = true := by
  decide +kernel
def t154797 : CertTree := (.conflictDup 1 3 5 7)
theorem t154797_ok : checkTreeNode 12 85 12 [4,1,11,7,10,3,9,0,0,6,2] [] [] t154797 = true := by
  decide +kernel
def t154796 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154796_ok : checkTreeNode 12 85 12 [4,1,0,7,10,3,9,0,0,6,2] [11] [] t154796 = true := by
  decide +kernel
def t154795 : CertTree := (.conflictDup 3 6 8 11)
theorem t154795_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,0,10,11,6,2] [] [] t154795 = true := by
  decide +kernel
def t154794 : CertTree := (.advance 4 6 t184331)
theorem t154794_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,11,10,0,6,2] [] [] t154794 = true := by
  dsimp only [t154794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184331_ok]
  decide +kernel
def t154793 : CertTree := (.conflictDup 1 3 4 6)
theorem t154793_ok : checkTreeNode 12 85 12 [4,1,11,7,9,3,0,10,0,6,2] [] [] t154793 = true := by
  decide +kernel
def t154792 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154792_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,0,10,0,6,2] [11] [] t154792 = true := by
  decide +kernel
def t154791 : CertTree := (.conflictDup 3 6 8 11)
theorem t154791_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,10,0,11,6,2] [] [] t154791 = true := by
  decide +kernel
def t154790 : CertTree := (.advance 4 6 t184330)
theorem t154790_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,10,11,0,6,2] [] [] t154790 = true := by
  dsimp only [t154790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184330_ok]
  decide +kernel
def t154789 : CertTree := (.conflictDup 1 3 4 6)
theorem t154789_ok : checkTreeNode 12 85 12 [4,1,11,7,9,3,10,0,0,6,2] [] [] t154789 = true := by
  decide +kernel
def t154788 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154788_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,10,0,0,6,2] [11] [] t154788 = true := by
  decide +kernel
def t114843 : CertTree := (.branch false t154853 [(2,t154854),(3,t154855),(4,t154856),(7,t154857)])
theorem t114843_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,7,0,9,6,2] [] [] t114843 = true := by
  dsimp only [t114843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154853_ok,t154854_ok,t154855_ok,t154856_ok,t154857_ok]
  decide +kernel
def t114842 : CertTree := (.branch false t154848 [(2,t154849),(3,t154850),(4,t154851),(8,t154852)])
theorem t114842_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,7,9,0,6,2] [] [] t114842 = true := by
  dsimp only [t114842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154848_ok,t154849_ok,t154850_ok,t154851_ok,t154852_ok]
  decide +kernel
def t114841 : CertTree := (.branch false t154843 [(2,t154844),(4,t154845),(7,t154846),(8,t154847)])
theorem t114841_ok : checkTreeNode 12 85 11 [4,1,0,9,0,3,7,0,0,6,2] [] [] t114841 = true := by
  dsimp only [t114841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154843_ok,t154844_ok,t154845_ok,t154846_ok,t154847_ok]
  decide +kernel
def t114840 : CertTree := (.branch false t154838 [(2,t154839),(3,t154840),(6,t154841),(7,t154842)])
theorem t114840_ok : checkTreeNode 12 85 11 [4,1,0,0,7,3,0,0,9,6,2] [] [] t114840 = true := by
  dsimp only [t114840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154838_ok,t154839_ok,t154840_ok,t154841_ok,t154842_ok]
  decide +kernel
def t114839 : CertTree := (.branch false t154833 [(2,t154834),(3,t154835),(6,t154836),(8,t154837)])
theorem t114839_ok : checkTreeNode 12 85 11 [4,1,0,0,7,3,0,9,0,6,2] [] [] t114839 = true := by
  dsimp only [t114839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154833_ok,t154834_ok,t154835_ok,t154836_ok,t154837_ok]
  decide +kernel
def t114838 : CertTree := (.branch false t154828 [(2,t154829),(6,t154830),(7,t154831),(8,t154832)])
theorem t114838_ok : checkTreeNode 12 85 11 [4,1,0,9,7,3,0,0,0,6,2] [] [] t114838 = true := by
  dsimp only [t114838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154828_ok,t154829_ok,t154830_ok,t154831_ok,t154832_ok]
  decide +kernel
def t114837 : CertTree := (.branch false t154824 [(2,t154825),(4,t154826),(6,t154827)])
theorem t114837_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,10,9,6,2] [] [] t114837 = true := by
  dsimp only [t114837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154824_ok,t154825_ok,t154826_ok,t154827_ok]
  decide +kernel
def t114836 : CertTree := (.branch false t154820 [(2,t154821),(4,t154822),(7,t154823)])
theorem t114836_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,10,0,9,6,2] [] [] t114836 = true := by
  dsimp only [t114836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154820_ok,t154821_ok,t154822_ok,t154823_ok]
  decide +kernel
def t114835 : CertTree := (.conflictDup 3 5 8 11)
theorem t114835_ok : checkTreeNode 12 85 11 [4,1,0,7,10,3,0,0,9,6,2] [] [] t114835 = true := by
  decide +kernel
def t114834 : CertTree := (.conflictDup 2 4 8 11)
theorem t114834_ok : checkTreeNode 12 85 11 [4,1,10,7,0,3,0,0,9,6,2] [] [] t114834 = true := by
  decide +kernel
def t114833 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114833_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,0,9,6,2] [10] [] t114833 = true := by
  decide +kernel
def t114832 : CertTree := (.branch false t154816 [(2,t154817),(4,t154818),(6,t154819)])
theorem t114832_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,9,10,6,2] [] [] t114832 = true := by
  dsimp only [t114832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154816_ok,t154817_ok,t154818_ok,t154819_ok]
  decide +kernel
def t114831 : CertTree := (.branch false t154812 [(2,t154813),(4,t154814),(8,t154815)])
theorem t114831_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,10,9,0,6,2] [] [] t114831 = true := by
  dsimp only [t114831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154812_ok,t154813_ok,t154814_ok,t154815_ok]
  decide +kernel
def t114830 : CertTree := (.branch false t154808 [(2,t154809),(6,t154810),(8,t154811)])
theorem t114830_ok : checkTreeNode 12 85 11 [4,1,0,7,10,3,0,9,0,6,2] [] [] t114830 = true := by
  dsimp only [t114830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154808_ok,t154809_ok,t154810_ok,t154811_ok]
  decide +kernel
def t114829 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t114829_ok : checkTreeNode 12 85 11 [4,1,10,7,0,3,0,9,0,6,2] [] [] t114829 = true := by
  decide +kernel
def t114828 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114828_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,9,0,6,2] [10] [] t114828 = true := by
  decide +kernel
def t114827 : CertTree := (.branch false t154804 [(2,t154805),(4,t154806),(7,t154807)])
theorem t114827_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,9,0,10,6,2] [] [] t114827 = true := by
  dsimp only [t114827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154804_ok,t154805_ok,t154806_ok,t154807_ok]
  decide +kernel
def t114826 : CertTree := (.branch false t154800 [(2,t154801),(4,t154802),(8,t154803)])
theorem t114826_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,9,10,0,6,2] [] [] t114826 = true := by
  dsimp only [t114826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154800_ok,t154801_ok,t154802_ok,t154803_ok]
  decide +kernel
def t114825 : CertTree := (.branch false t154796 [(2,t154797),(7,t154798),(8,t154799)])
theorem t114825_ok : checkTreeNode 12 85 11 [4,1,0,7,10,3,9,0,0,6,2] [] [] t114825 = true := by
  dsimp only [t114825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154796_ok,t154797_ok,t154798_ok,t154799_ok]
  decide +kernel
def t114824 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t114824_ok : checkTreeNode 12 85 11 [4,1,10,7,0,3,9,0,0,6,2] [] [] t114824 = true := by
  decide +kernel
def t114823 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114823_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,9,0,0,6,2] [10] [] t114823 = true := by
  decide +kernel
def t114822 : CertTree := (.conflictDup 3 5 8 10)
theorem t114822_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,0,0,10,6,2] [] [] t114822 = true := by
  decide +kernel
def t114821 : CertTree := (.branch false t154792 [(2,t154793),(6,t154794),(8,t154795)])
theorem t114821_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,0,10,0,6,2] [] [] t114821 = true := by
  dsimp only [t114821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154792_ok,t154793_ok,t154794_ok,t154795_ok]
  decide +kernel
def t114820 : CertTree := (.branch false t154788 [(2,t154789),(7,t154790),(8,t154791)])
theorem t114820_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,10,0,0,6,2] [] [] t114820 = true := by
  dsimp only [t114820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154788_ok,t154789_ok,t154790_ok,t154791_ok]
  decide +kernel
def t114819 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t114819_ok : checkTreeNode 12 85 11 [4,1,10,7,9,3,0,0,0,6,2] [] [] t114819 = true := by
  decide +kernel
def t114818 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t114818_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,0,0,0,6,2] [10] [] t114818 = true := by
  decide +kernel
def t75666 : CertTree := (.advance 5 7 t114843)
theorem t75666_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,7,0,9,6,2] [] [] t75666 = true := by
  dsimp only [t75666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114843_ok]
  decide +kernel
def t75665 : CertTree := (.advance 5 7 t114842)
theorem t75665_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,7,9,0,6,2] [] [] t75665 = true := by
  dsimp only [t75665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114842_ok]
  decide +kernel
def t75664 : CertTree := (.dual 2 [(1,p 0x4c842048e18c4),(1,p 0x4c84202108)] [])
theorem t75664_ok : checkTreeNode 12 85 10 [4,1,0,0,9,3,7,0,0,6,2] [] [] t75664 = true := by
  decide +kernel
def t75663 : CertTree := (.advance 5 7 t114841)
theorem t75663_ok : checkTreeNode 12 85 10 [4,1,0,9,0,3,7,0,0,6,2] [] [] t75663 = true := by
  dsimp only [t75663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114841_ok]
  decide +kernel
def t75662 : CertTree := (.conflictDup 1 3 5 7)
theorem t75662_ok : checkTreeNode 12 85 10 [4,1,9,0,0,3,7,0,0,6,2] [] [] t75662 = true := by
  decide +kernel
def t75661 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t75661_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,7,0,0,6,2] [9] [] t75661 = true := by
  decide +kernel
def t75660 : CertTree := (.advance 4 6 t114840)
theorem t75660_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,0,0,9,6,2] [] [] t75660 = true := by
  dsimp only [t75660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114840_ok]
  decide +kernel
def t75659 : CertTree := (.advance 4 6 t114839)
theorem t75659_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,0,9,0,6,2] [] [] t75659 = true := by
  dsimp only [t75659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114839_ok]
  decide +kernel
def t75658 : CertTree := (.dual 2 [(1,p 0x4c842048e18c4),(1,p 0x4c84202108)] [])
theorem t75658_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,9,0,0,6,2] [] [] t75658 = true := by
  decide +kernel
def t75657 : CertTree := (.advance 4 6 t114838)
theorem t75657_ok : checkTreeNode 12 85 10 [4,1,0,9,7,3,0,0,0,6,2] [] [] t75657 = true := by
  dsimp only [t75657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114838_ok]
  decide +kernel
def t75656 : CertTree := (.conflictDup 1 3 4 6)
theorem t75656_ok : checkTreeNode 12 85 10 [4,1,9,0,7,3,0,0,0,6,2] [] [] t75656 = true := by
  decide +kernel
def t75655 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t75655_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,0,0,0,6,2] [9] [] t75655 = true := by
  decide +kernel
def t75654 : CertTree := (.branch false t114833 [(2,t114834),(4,t114835),(6,t114836),(7,t114837)])
theorem t75654_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,0,9,6,2] [] [] t75654 = true := by
  dsimp only [t75654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114833_ok,t114834_ok,t114835_ok,t114836_ok,t114837_ok]
  decide +kernel
def t75653 : CertTree := (.branch false t114828 [(2,t114829),(4,t114830),(6,t114831),(8,t114832)])
theorem t75653_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,9,0,6,2] [] [] t75653 = true := by
  dsimp only [t75653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114828_ok,t114829_ok,t114830_ok,t114831_ok,t114832_ok]
  decide +kernel
def t75652 : CertTree := (.branch false t114823 [(2,t114824),(4,t114825),(7,t114826),(8,t114827)])
theorem t75652_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,9,0,0,6,2] [] [] t75652 = true := by
  dsimp only [t75652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114823_ok,t114824_ok,t114825_ok,t114826_ok,t114827_ok]
  decide +kernel
def t75651 : CertTree := (.branch false t114818 [(2,t114819),(6,t114820),(7,t114821),(8,t114822)])
theorem t75651_ok : checkTreeNode 12 85 10 [4,1,0,7,9,3,0,0,0,6,2] [] [] t75651 = true := by
  dsimp only [t75651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114818_ok,t114819_ok,t114820_ok,t114821_ok,t114822_ok]
  decide +kernel
def t75650 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t75650_ok : checkTreeNode 12 85 10 [4,1,9,7,0,3,0,0,0,6,2] [] [] t75650 = true := by
  decide +kernel
def t75649 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75649_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,0,0,6,2] [9] [] t75649 = true := by
  decide +kernel
def t40749 : CertTree := (.branch false t75661 [(2,t75662),(3,t75663),(4,t75664),(7,t75665),(8,t75666)])
theorem t40749_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,7,0,0,6,2] [] [] t40749 = true := by
  dsimp only [t40749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75661_ok,t75662_ok,t75663_ok,t75664_ok,t75665_ok,t75666_ok]
  decide +kernel
def t40748 : CertTree := (.branch false t75655 [(2,t75656),(3,t75657),(6,t75658),(7,t75659),(8,t75660)])
theorem t40748_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,0,0,0,6,2] [] [] t40748 = true := by
  dsimp only [t40748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75655_ok,t75656_ok,t75657_ok,t75658_ok,t75659_ok,t75660_ok]
  decide +kernel
def t40747 : CertTree := (.branch false t75649 [(2,t75650),(4,t75651),(6,t75652),(7,t75653),(8,t75654)])
theorem t40747_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,0,0,0,6,2] [] [] t40747 = true := by
  dsimp only [t40747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75649_ok,t75650_ok,t75651_ok,t75652_ok,t75653_ok,t75654_ok]
  decide +kernel
def t20017 : CertTree := (.advance 9 11 t40749)
theorem t20017_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,7,0,0,6,2] [] [] t20017 = true := by
  dsimp only [t20017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40749_ok]
  decide +kernel
def t20016 : CertTree := (.advance 9 11 t40748)
theorem t20016_ok : checkTreeNode 12 85 8 [4,1,0,0,7,3,0,0,0,6,2] [] [] t20016 = true := by
  dsimp only [t20016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40748_ok]
  decide +kernel
def t20015 : CertTree := (.advance 9 11 t40747)
theorem t20015_ok : checkTreeNode 12 85 8 [4,1,0,7,0,3,0,0,0,6,2] [] [] t20015 = true := by
  dsimp only [t20015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40747_ok]
  decide +kernel
end Pure12L85
