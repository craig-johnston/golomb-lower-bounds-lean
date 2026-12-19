import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210487 : CertTree := (.conflictDup 0 5 6 11)
theorem t210487_ok : checkTreeNode 12 85 17 [1,3,7,16,9,12,6,8,5,15,2] [] [] t210487 = true := by
  decide +kernel
def t210486 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210486_ok : checkTreeNode 12 85 17 [1,3,7,0,9,12,6,8,5,15,2] [16] [] t210486 = true := by
  decide +kernel
def t209052 : CertTree := (.branch false t210486 [(3,t210487)])
theorem t209052_ok : checkTreeNode 12 85 16 [1,3,7,0,9,12,6,8,5,15,2] [] [] t209052 = true := by
  dsimp only [t209052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210486_ok,t210487_ok]
  decide +kernel
def t209051 : CertTree := (.conflictDup 2 5 5 9)
theorem t209051_ok : checkTreeNode 12 85 16 [1,3,7,15,9,12,6,8,5,0,2] [] [] t209051 = true := by
  decide +kernel
def t209050 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t209050_ok : checkTreeNode 12 85 16 [1,3,7,0,9,12,6,8,5,0,2] [15] [] t209050 = true := by
  decide +kernel
def t204537 : CertTree := (.branch false t209050 [(3,t209051),(9,t209052)])
theorem t204537_ok : checkTreeNode 12 85 15 [1,3,7,0,9,12,6,8,5,0,2] [] [] t204537 = true := by
  dsimp only [t204537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209050_ok,t209051_ok,t209052_ok]
  decide +kernel
def t193510 : CertTree := (.conflictDup 4 6 7 9)
theorem t193510_ok : checkTreeNode 12 85 14 [1,3,0,11,8,10,6,13,5,7,2] [] [] t193510 = true := by
  decide +kernel
def t193509 : CertTree := (.conflictDup 1 3 5 7)
theorem t193509_ok : checkTreeNode 12 85 14 [1,3,13,11,8,10,6,0,5,7,2] [] [] t193509 = true := by
  decide +kernel
def t193508 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193508_ok : checkTreeNode 12 85 14 [1,3,0,11,8,10,6,0,5,7,2] [13] [] t193508 = true := by
  decide +kernel
def t193507 : CertTree := (.conflictDup 3 6 6 11)
theorem t193507_ok : checkTreeNode 12 85 14 [1,3,0,10,8,13,6,11,5,7,2] [] [] t193507 = true := by
  decide +kernel
def t193506 : CertTree := (.conflictDup 2 4 7 10)
theorem t193506_ok : checkTreeNode 12 85 14 [1,3,13,10,8,0,6,11,5,7,2] [] [] t193506 = true := by
  decide +kernel
def t193505 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193505_ok : checkTreeNode 12 85 14 [1,3,0,10,8,0,6,11,5,7,2] [13] [] t193505 = true := by
  decide +kernel
def t193504 : CertTree := (.conflictDup 4 7 7 10)
theorem t193504_ok : checkTreeNode 12 85 14 [1,3,0,10,8,11,6,13,5,7,2] [] [] t193504 = true := by
  decide +kernel
def t193503 : CertTree := (.conflictDup 0 3 5 7)
theorem t193503_ok : checkTreeNode 12 85 14 [1,3,13,10,8,11,6,0,5,7,2] [] [] t193503 = true := by
  decide +kernel
def t193502 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193502_ok : checkTreeNode 12 85 14 [1,3,0,10,8,11,6,0,5,7,2] [13] [] t193502 = true := by
  decide +kernel
def t193501 : CertTree := (.conflictDup 4 7 7 11)
theorem t193501_ok : checkTreeNode 12 85 14 [1,3,0,8,11,10,6,13,5,7,2] [] [] t193501 = true := by
  decide +kernel
def t193500 : CertTree := (.conflictDup 1 3 5 7)
theorem t193500_ok : checkTreeNode 12 85 14 [1,3,13,8,11,10,6,0,5,7,2] [] [] t193500 = true := by
  decide +kernel
def t193499 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193499_ok : checkTreeNode 12 85 14 [1,3,0,8,11,10,6,0,5,7,2] [13] [] t193499 = true := by
  decide +kernel
def t193498 : CertTree := (.conflictDup 4 6 7 10)
theorem t193498_ok : checkTreeNode 12 85 14 [1,3,0,8,10,13,6,11,5,7,2] [] [] t193498 = true := by
  decide +kernel
def t193497 : CertTree := (.conflictDup 0 4 7 11)
theorem t193497_ok : checkTreeNode 12 85 14 [1,3,13,8,10,0,6,11,5,7,2] [] [] t193497 = true := by
  decide +kernel
def t193496 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193496_ok : checkTreeNode 12 85 14 [1,3,0,8,10,0,6,11,5,7,2] [13] [] t193496 = true := by
  decide +kernel
def t193495 : CertTree := (.conflictDup 4 7 7 11)
theorem t193495_ok : checkTreeNode 12 85 14 [1,3,0,8,10,11,6,13,5,7,2] [] [] t193495 = true := by
  decide +kernel
def t193494 : CertTree := (.conflictDup 0 3 5 7)
theorem t193494_ok : checkTreeNode 12 85 14 [1,3,13,8,10,11,6,0,5,7,2] [] [] t193494 = true := by
  decide +kernel
def t193493 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193493_ok : checkTreeNode 12 85 14 [1,3,0,8,10,11,6,0,5,7,2] [13] [] t193493 = true := by
  decide +kernel
def t193492 : CertTree := (.conflictDup 6 8 9 11)
theorem t193492_ok : checkTreeNode 12 85 14 [1,3,8,0,7,10,6,9,5,13,2] [] [] t193492 = true := by
  decide +kernel
def t193491 : CertTree := (.conflictDup 3 5 6 9)
theorem t193491_ok : checkTreeNode 12 85 14 [1,3,8,13,7,10,6,9,5,0,2] [] [] t193491 = true := by
  decide +kernel
def t193490 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193490_ok : checkTreeNode 12 85 14 [1,3,8,0,7,10,6,9,5,0,2] [13] [] t193490 = true := by
  decide +kernel
def t193489 : CertTree := (.advance 6 8 t204537)
theorem t193489_ok : checkTreeNode 12 85 14 [1,3,7,0,9,12,6,8,5,0,2] [] [] t193489 = true := by
  dsimp only [t193489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204537_ok]
  decide +kernel
def t170614 : CertTree := (.branch false t193508 [(2,t193509),(7,t193510)])
theorem t170614_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,6,0,5,7,2] [] [] t170614 = true := by
  dsimp only [t170614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193508_ok,t193509_ok,t193510_ok]
  decide +kernel
def t170613 : CertTree := (.branch false t193505 [(2,t193506),(5,t193507)])
theorem t170613_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,6,11,5,7,2] [] [] t170613 = true := by
  dsimp only [t170613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193505_ok,t193506_ok,t193507_ok]
  decide +kernel
def t170612 : CertTree := (.branch false t193502 [(2,t193503),(7,t193504)])
theorem t170612_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,0,5,7,2] [] [] t170612 = true := by
  dsimp only [t170612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193502_ok,t193503_ok,t193504_ok]
  decide +kernel
def t170611 : CertTree := (.branch false t193499 [(2,t193500),(7,t193501)])
theorem t170611_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,6,0,5,7,2] [] [] t170611 = true := by
  dsimp only [t170611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193499_ok,t193500_ok,t193501_ok]
  decide +kernel
def t170610 : CertTree := (.branch false t193496 [(2,t193497),(5,t193498)])
theorem t170610_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,6,11,5,7,2] [] [] t170610 = true := by
  dsimp only [t170610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193496_ok,t193497_ok,t193498_ok]
  decide +kernel
def t170609 : CertTree := (.branch false t193493 [(2,t193494),(7,t193495)])
theorem t170609_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,0,5,7,2] [] [] t170609 = true := by
  dsimp only [t170609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193493_ok,t193494_ok,t193495_ok]
  decide +kernel
def t170608 : CertTree := (.conflictDup 3 5 6 8)
theorem t170608_ok : checkTreeNode 12 85 13 [1,3,0,10,8,7,6,12,5,9,2] [] [] t170608 = true := by
  decide +kernel
def t170607 : CertTree := (.conflictDup 0 3 8 11)
theorem t170607_ok : checkTreeNode 12 85 13 [1,3,12,10,8,7,6,0,5,9,2] [] [] t170607 = true := by
  decide +kernel
def t170606 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170606_ok : checkTreeNode 12 85 13 [1,3,0,10,8,7,6,0,5,9,2] [12] [] t170606 = true := by
  decide +kernel
def t170605 : CertTree := (.conflictDup 4 6 7 9)
theorem t170605_ok : checkTreeNode 12 85 13 [1,3,0,8,10,7,6,12,5,9,2] [] [] t170605 = true := by
  decide +kernel
def t170604 : CertTree := (.conflictDup 0 3 8 11)
theorem t170604_ok : checkTreeNode 12 85 13 [1,3,12,8,10,7,6,0,5,9,2] [] [] t170604 = true := by
  decide +kernel
def t170603 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170603_ok : checkTreeNode 12 85 13 [1,3,0,8,10,7,6,0,5,9,2] [12] [] t170603 = true := by
  decide +kernel
def t170602 : CertTree := (.conflictDup 3 6 7 11)
theorem t170602_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,6,12,5,8,2] [] [] t170602 = true := by
  decide +kernel
def t170601 : CertTree := (.conflictDup 1 3 8 11)
theorem t170601_ok : checkTreeNode 12 85 13 [1,3,12,9,7,11,6,0,5,8,2] [] [] t170601 = true := by
  decide +kernel
def t170600 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170600_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,6,0,5,8,2] [12] [] t170600 = true := by
  decide +kernel
def t170599 : CertTree := (.branch false t193490 [(3,t193491),(9,t193492)])
theorem t170599_ok : checkTreeNode 12 85 13 [1,3,8,0,7,10,6,9,5,0,2] [] [] t170599 = true := by
  dsimp only [t170599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193490_ok,t193491_ok,t193492_ok]
  decide +kernel
def t170598 : CertTree := (.conflictDup 3 6 7 11)
theorem t170598_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,6,12,5,8,2] [] [] t170598 = true := by
  decide +kernel
def t170597 : CertTree := (.conflictDup 1 3 8 11)
theorem t170597_ok : checkTreeNode 12 85 13 [1,3,12,7,9,11,6,0,5,8,2] [] [] t170597 = true := by
  decide +kernel
def t170596 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170596_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,6,0,5,8,2] [12] [] t170596 = true := by
  decide +kernel
def t170595 : CertTree := (.conflictDup 6 8 9 11)
theorem t170595_ok : checkTreeNode 12 85 13 [1,3,7,0,9,0,6,8,5,12,2] [] [] t170595 = true := by
  decide +kernel
def t170594 : CertTree := (.advance 7 9 t193489)
theorem t170594_ok : checkTreeNode 12 85 13 [1,3,7,0,9,12,6,8,5,0,2] [] [] t170594 = true := by
  dsimp only [t170594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193489_ok]
  decide +kernel
def t170593 : CertTree := (.conflictDup 2 4 6 9)
theorem t170593_ok : checkTreeNode 12 85 13 [1,3,7,12,9,0,6,8,5,0,2] [] [] t170593 = true := by
  decide +kernel
def t170592 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t170592_ok : checkTreeNode 12 85 13 [1,3,7,0,9,0,6,8,5,0,2] [12] [] t170592 = true := by
  decide +kernel
def t170591 : CertTree := (.conflictDup 5 7 9 11)
theorem t170591_ok : checkTreeNode 12 85 13 [1,3,7,0,9,8,6,0,5,12,2] [] [] t170591 = true := by
  decide +kernel
def t170590 : CertTree := (.conflictDup 4 6 7 9)
theorem t170590_ok : checkTreeNode 12 85 13 [1,3,7,0,9,8,6,12,5,0,2] [] [] t170590 = true := by
  decide +kernel
def t170589 : CertTree := (.conflictDup 0 4 4 7)
theorem t170589_ok : checkTreeNode 12 85 13 [1,3,7,12,9,8,6,0,5,0,2] [] [] t170589 = true := by
  decide +kernel
def t170588 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170588_ok : checkTreeNode 12 85 13 [1,3,7,0,9,8,6,0,5,0,2] [12] [] t170588 = true := by
  decide +kernel
def t170587 : CertTree := (.conflictDup 7 9 9 11)
theorem t170587_ok : checkTreeNode 12 85 13 [1,3,7,0,8,0,6,9,5,12,2] [] [] t170587 = true := by
  decide +kernel
def t170586 : CertTree := (.conflictDup 4 6 6 9)
theorem t170586_ok : checkTreeNode 12 85 13 [1,3,7,0,8,12,6,9,5,0,2] [] [] t170586 = true := by
  decide +kernel
def t170585 : CertTree := (.conflictDup 3 5 6 9)
theorem t170585_ok : checkTreeNode 12 85 13 [1,3,7,12,8,0,6,9,5,0,2] [] [] t170585 = true := by
  decide +kernel
def t170584 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t170584_ok : checkTreeNode 12 85 13 [1,3,7,0,8,0,6,9,5,0,2] [12] [] t170584 = true := by
  decide +kernel
def t170583 : CertTree := (.conflictDup 4 6 8 10)
theorem t170583_ok : checkTreeNode 12 85 13 [1,3,7,0,8,9,6,0,5,12,2] [] [] t170583 = true := by
  decide +kernel
def t170582 : CertTree := (.conflictDup 4 6 7 9)
theorem t170582_ok : checkTreeNode 12 85 13 [1,3,7,0,8,9,6,12,5,0,2] [] [] t170582 = true := by
  decide +kernel
def t170581 : CertTree := (.conflictDup 0 4 4 7)
theorem t170581_ok : checkTreeNode 12 85 13 [1,3,7,12,8,9,6,0,5,0,2] [] [] t170581 = true := by
  decide +kernel
def t170580 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170580_ok : checkTreeNode 12 85 13 [1,3,7,0,8,9,6,0,5,0,2] [12] [] t170580 = true := by
  decide +kernel
def t135581 : CertTree := (.conflictDup 5 7 7 9)
theorem t135581_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,11,5,7,2] [] [] t135581 = true := by
  decide +kernel
def t135580 : CertTree := (.advance 8 10 t170614)
theorem t135580_ok : checkTreeNode 12 85 12 [1,3,0,11,8,10,6,0,5,7,2] [] [] t135580 = true := by
  dsimp only [t135580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170614_ok]
  decide +kernel
def t135579 : CertTree := (.conflictDup 1 3 8 11)
theorem t135579_ok : checkTreeNode 12 85 12 [1,3,11,0,8,10,6,0,5,7,2] [] [] t135579 = true := by
  decide +kernel
def t135578 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t135578_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,0,5,7,2] [11] [] t135578 = true := by
  decide +kernel
def t135577 : CertTree := (.advance 8 10 t170613)
theorem t135577_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,11,5,7,2] [] [] t135577 = true := by
  dsimp only [t135577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170613_ok]
  decide +kernel
def t135576 : CertTree := (.advance 8 10 t170612)
theorem t135576_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,6,0,5,7,2] [] [] t135576 = true := by
  dsimp only [t135576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170612_ok]
  decide +kernel
def t135575 : CertTree := (.conflictDup 1 3 8 11)
theorem t135575_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,6,0,5,7,2] [] [] t135575 = true := by
  decide +kernel
def t135574 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135574_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,0,5,7,2] [11] [] t135574 = true := by
  decide +kernel
def t135573 : CertTree := (.conflictDup 5 7 7 9)
theorem t135573_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,11,5,7,2] [] [] t135573 = true := by
  decide +kernel
def t135572 : CertTree := (.advance 8 10 t170611)
theorem t135572_ok : checkTreeNode 12 85 12 [1,3,0,8,11,10,6,0,5,7,2] [] [] t135572 = true := by
  dsimp only [t135572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170611_ok]
  decide +kernel
def t135571 : CertTree := (.conflictDup 1 3 8 11)
theorem t135571_ok : checkTreeNode 12 85 12 [1,3,11,8,0,10,6,0,5,7,2] [] [] t135571 = true := by
  decide +kernel
def t135570 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135570_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,0,5,7,2] [11] [] t135570 = true := by
  decide +kernel
def t135569 : CertTree := (.advance 8 10 t170610)
theorem t135569_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,11,5,7,2] [] [] t135569 = true := by
  dsimp only [t135569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170610_ok]
  decide +kernel
def t135568 : CertTree := (.advance 8 10 t170609)
theorem t135568_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,6,0,5,7,2] [] [] t135568 = true := by
  dsimp only [t135568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170609_ok]
  decide +kernel
def t135567 : CertTree := (.conflictDup 1 3 8 11)
theorem t135567_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,6,0,5,7,2] [] [] t135567 = true := by
  decide +kernel
def t135566 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135566_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,0,5,7,2] [11] [] t135566 = true := by
  decide +kernel
def t135565 : CertTree := (.branch false t170606 [(2,t170607),(7,t170608)])
theorem t135565_ok : checkTreeNode 12 85 12 [1,3,0,10,8,7,6,0,5,9,2] [] [] t135565 = true := by
  dsimp only [t135565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170606_ok,t170607_ok,t170608_ok]
  decide +kernel
def t135564 : CertTree := (.branch false t170603 [(2,t170604),(7,t170605)])
theorem t135564_ok : checkTreeNode 12 85 12 [1,3,0,8,10,7,6,0,5,9,2] [] [] t135564 = true := by
  dsimp only [t135564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170603_ok,t170604_ok,t170605_ok]
  decide +kernel
def t135563 : CertTree := (.conflictDup 3 5 7 9)
theorem t135563_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,6,11,5,8,2] [] [] t135563 = true := by
  decide +kernel
def t135562 : CertTree := (.branch false t170600 [(2,t170601),(7,t170602)])
theorem t135562_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,6,0,5,8,2] [] [] t135562 = true := by
  dsimp only [t135562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170600_ok,t170601_ok,t170602_ok]
  decide +kernel
def t135561 : CertTree := (.conflictDup 0 3 8 11)
theorem t135561_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,6,0,5,8,2] [] [] t135561 = true := by
  decide +kernel
def t135560 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135560_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,6,0,5,8,2] [11] [] t135560 = true := by
  decide +kernel
def t135559 : CertTree := (.conflictDup 5 7 8 11)
theorem t135559_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,6,8,5,10,2] [] [] t135559 = true := by
  decide +kernel
def t135558 : CertTree := (.conflictDup 0 3 8 10)
theorem t135558_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,6,8,5,10,2] [] [] t135558 = true := by
  decide +kernel
def t135557 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135557_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,6,8,5,10,2] [11] [] t135557 = true := by
  decide +kernel
def t135556 : CertTree := (.advance 0 3 t170599)
theorem t135556_ok : checkTreeNode 12 85 12 [1,3,8,0,7,10,6,9,5,0,2] [] [] t135556 = true := by
  dsimp only [t135556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170599_ok]
  decide +kernel
def t135555 : CertTree := (.conflictDup 3 5 7 9)
theorem t135555_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,6,11,5,8,2] [] [] t135555 = true := by
  decide +kernel
def t135554 : CertTree := (.branch false t170596 [(2,t170597),(7,t170598)])
theorem t135554_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,6,0,5,8,2] [] [] t135554 = true := by
  dsimp only [t135554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170596_ok,t170597_ok,t170598_ok]
  decide +kernel
def t135553 : CertTree := (.conflictDup 0 3 8 11)
theorem t135553_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,6,0,5,8,2] [] [] t135553 = true := by
  decide +kernel
def t135552 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135552_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,6,0,5,8,2] [11] [] t135552 = true := by
  decide +kernel
def t135551 : CertTree := (.conflictDup 5 7 8 11)
theorem t135551_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,6,8,5,10,2] [] [] t135551 = true := by
  decide +kernel
def t135550 : CertTree := (.conflictDup 0 3 8 10)
theorem t135550_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,6,8,5,10,2] [] [] t135550 = true := by
  decide +kernel
def t135549 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135549_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,6,8,5,10,2] [11] [] t135549 = true := by
  decide +kernel
def t135548 : CertTree := (.branch false t170592 [(3,t170593),(5,t170594),(9,t170595)])
theorem t135548_ok : checkTreeNode 12 85 12 [1,3,7,0,9,0,6,8,5,0,2] [] [] t135548 = true := by
  dsimp only [t135548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170592_ok,t170593_ok,t170594_ok,t170595_ok]
  decide +kernel
def t135547 : CertTree := (.branch false t170588 [(3,t170589),(7,t170590),(9,t170591)])
theorem t135547_ok : checkTreeNode 12 85 12 [1,3,7,0,9,8,6,0,5,0,2] [] [] t135547 = true := by
  dsimp only [t135547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170588_ok,t170589_ok,t170590_ok,t170591_ok]
  decide +kernel
def t135546 : CertTree := (.branch false t170584 [(3,t170585),(5,t170586),(9,t170587)])
theorem t135546_ok : checkTreeNode 12 85 12 [1,3,7,0,8,0,6,9,5,0,2] [] [] t135546 = true := by
  dsimp only [t135546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170584_ok,t170585_ok,t170586_ok,t170587_ok]
  decide +kernel
def t135545 : CertTree := (.branch false t170580 [(3,t170581),(7,t170582),(9,t170583)])
theorem t135545_ok : checkTreeNode 12 85 12 [1,3,7,0,8,9,6,0,5,0,2] [] [] t135545 = true := by
  dsimp only [t135545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170580_ok,t170581_ok,t170582_ok,t170583_ok]
  decide +kernel
def t97431 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t97431_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,10,5,7,2] [] [] t97431 = true := by
  decide +kernel
def t97430 : CertTree := (.branch false t135578 [(2,t135579),(3,t135580),(7,t135581)])
theorem t97430_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,6,0,5,7,2] [] [] t97430 = true := by
  dsimp only [t97430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135578_ok,t135579_ok,t135580_ok,t135581_ok]
  decide +kernel
def t97429 : CertTree := (.branch false t135574 [(2,t135575),(5,t135576),(7,t135577)])
theorem t97429_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,6,0,5,7,2] [] [] t97429 = true := by
  dsimp only [t97429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135574_ok,t135575_ok,t135576_ok,t135577_ok]
  decide +kernel
def t97428 : CertTree := (.conflictDup 0 3 8 11)
theorem t97428_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,6,0,5,7,2] [] [] t97428 = true := by
  decide +kernel
def t97427 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97427_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,0,5,7,2] [10] [] t97427 = true := by
  decide +kernel
def t97426 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t97426_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,10,5,7,2] [] [] t97426 = true := by
  decide +kernel
def t97425 : CertTree := (.branch false t135570 [(2,t135571),(4,t135572),(7,t135573)])
theorem t97425_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,6,0,5,7,2] [] [] t97425 = true := by
  dsimp only [t97425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135570_ok,t135571_ok,t135572_ok,t135573_ok]
  decide +kernel
def t97424 : CertTree := (.branch false t135566 [(2,t135567),(5,t135568),(7,t135569)])
theorem t97424_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,6,0,5,7,2] [] [] t97424 = true := by
  dsimp only [t97424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135566_ok,t135567_ok,t135568_ok,t135569_ok]
  decide +kernel
def t97423 : CertTree := (.conflictDup 0 3 8 11)
theorem t97423_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,6,0,5,7,2] [] [] t97423 = true := by
  decide +kernel
def t97422 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97422_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,0,5,7,2] [10] [] t97422 = true := by
  decide +kernel
def t97421 : CertTree := (.conflictDup 6 8 8 11)
theorem t97421_ok : checkTreeNode 12 85 11 [1,3,0,0,8,7,6,10,5,9,2] [] [] t97421 = true := by
  decide +kernel
def t97420 : CertTree := (.advance 9 11 t135565)
theorem t97420_ok : checkTreeNode 12 85 11 [1,3,0,10,8,7,6,0,5,9,2] [] [] t97420 = true := by
  dsimp only [t97420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135565_ok]
  decide +kernel
def t97419 : CertTree := (.conflictDup 0 3 8 10)
theorem t97419_ok : checkTreeNode 12 85 11 [1,3,10,0,8,7,6,0,5,9,2] [] [] t97419 = true := by
  decide +kernel
def t97418 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97418_ok : checkTreeNode 12 85 11 [1,3,0,0,8,7,6,0,5,9,2] [10] [] t97418 = true := by
  decide +kernel
def t97417 : CertTree := (.conflictDup 3 5 8 11)
theorem t97417_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,0,5,10,2] [] [] t97417 = true := by
  decide +kernel
def t97416 : CertTree := (.conflictDup 4 6 7 9)
theorem t97416_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,10,5,0,2] [] [] t97416 = true := by
  decide +kernel
def t97415 : CertTree := (.conflictDup 1 3 5 7)
theorem t97415_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,6,0,5,0,2] [] [] t97415 = true := by
  decide +kernel
def t97414 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97414_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,0,5,0,2] [10] [] t97414 = true := by
  decide +kernel
def t97413 : CertTree := (.conflictDup 6 8 8 11)
theorem t97413_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,6,10,5,9,2] [] [] t97413 = true := by
  decide +kernel
def t97412 : CertTree := (.advance 9 11 t135564)
theorem t97412_ok : checkTreeNode 12 85 11 [1,3,0,8,10,7,6,0,5,9,2] [] [] t97412 = true := by
  dsimp only [t97412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135564_ok]
  decide +kernel
def t97411 : CertTree := (.conflictDup 0 3 8 10)
theorem t97411_ok : checkTreeNode 12 85 11 [1,3,10,8,0,7,6,0,5,9,2] [] [] t97411 = true := by
  decide +kernel
def t97410 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97410_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,6,0,5,9,2] [10] [] t97410 = true := by
  decide +kernel
def t97409 : CertTree := (.conflictDup 3 5 8 11)
theorem t97409_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,0,5,10,2] [] [] t97409 = true := by
  decide +kernel
def t97408 : CertTree := (.conflictDup 4 6 6 8)
theorem t97408_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,10,5,0,2] [] [] t97408 = true := by
  decide +kernel
def t97407 : CertTree := (.conflictDup 1 3 5 7)
theorem t97407_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,6,0,5,0,2] [] [] t97407 = true := by
  decide +kernel
def t97406 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97406_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,0,5,0,2] [10] [] t97406 = true := by
  decide +kernel
def t97405 : CertTree := (.conflictDup 0 3 9 11)
theorem t97405_ok : checkTreeNode 12 85 11 [1,3,8,0,9,7,6,0,5,10,2] [] [] t97405 = true := by
  decide +kernel
def t97404 : CertTree := (.conflictDup 4 6 6 8)
theorem t97404_ok : checkTreeNode 12 85 11 [1,3,8,0,9,7,6,10,5,0,2] [] [] t97404 = true := by
  decide +kernel
def t97403 : CertTree := (.conflictDup 0 4 4 7)
theorem t97403_ok : checkTreeNode 12 85 11 [1,3,8,10,9,7,6,0,5,0,2] [] [] t97403 = true := by
  decide +kernel
def t97402 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97402_ok : checkTreeNode 12 85 11 [1,3,8,0,9,7,6,0,5,0,2] [10] [] t97402 = true := by
  decide +kernel
def t97401 : CertTree := (.branch false t135560 [(2,t135561),(5,t135562),(7,t135563)])
theorem t97401_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,6,0,5,8,2] [] [] t97401 = true := by
  dsimp only [t97401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135560_ok,t135561_ok,t135562_ok,t135563_ok]
  decide +kernel
def t97400 : CertTree := (.branch false t135557 [(2,t135558),(5,t135559)])
theorem t97400_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,6,8,5,10,2] [] [] t97400 = true := by
  dsimp only [t97400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135557_ok,t135558_ok,t135559_ok]
  decide +kernel
def t97399 : CertTree := (.conflictDup 3 5 5 7)
theorem t97399_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,6,8,5,0,2] [] [] t97399 = true := by
  decide +kernel
def t97398 : CertTree := (.conflictDup 1 3 7 9)
theorem t97398_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,6,8,5,0,2] [] [] t97398 = true := by
  decide +kernel
def t97397 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t97397_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,6,8,5,0,2] [10] [] t97397 = true := by
  decide +kernel
def t97396 : CertTree := (.conflictDup 4 6 8 10)
theorem t97396_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,0,5,10,2] [] [] t97396 = true := by
  decide +kernel
def t97395 : CertTree := (.conflictDup 4 6 7 9)
theorem t97395_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,10,5,0,2] [] [] t97395 = true := by
  decide +kernel
def t97394 : CertTree := (.conflictDup 0 3 5 7)
theorem t97394_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,6,0,5,0,2] [] [] t97394 = true := by
  decide +kernel
def t97393 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97393_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,0,5,0,2] [10] [] t97393 = true := by
  decide +kernel
def t97392 : CertTree := (.conflictDup 1 3 9 11)
theorem t97392_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,6,0,5,10,2] [] [] t97392 = true := by
  decide +kernel
def t97391 : CertTree := (.conflictDup 4 6 7 9)
theorem t97391_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,6,10,5,0,2] [] [] t97391 = true := by
  decide +kernel
def t97390 : CertTree := (.dual 10001 [(1429,p 0x2e5a924c941c420c),(714,p 0x172d49264a0e),(357,p 0x2e5a92)] [])
theorem t97390_ok : checkTreeNode 12 85 11 [1,3,9,10,7,8,6,0,5,0,2] [] [] t97390 = true := by
  decide +kernel
def t97389 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97389_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,6,0,5,0,2] [10] [] t97389 = true := by
  decide +kernel
def t97388 : CertTree := (.conflictDup 6 8 8 11)
theorem t97388_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,6,10,5,9,2] [] [] t97388 = true := by
  decide +kernel
def t97387 : CertTree := (.conflictDup 5 7 8 11)
theorem t97387_ok : checkTreeNode 12 85 11 [1,3,0,8,7,10,6,0,5,9,2] [] [] t97387 = true := by
  decide +kernel
def t97386 : CertTree := (.conflictDup 0 3 8 10)
theorem t97386_ok : checkTreeNode 12 85 11 [1,3,10,8,7,0,6,0,5,9,2] [] [] t97386 = true := by
  decide +kernel
def t97385 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97385_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,6,0,5,9,2] [10] [] t97385 = true := by
  decide +kernel
def t97384 : CertTree := (.conflictDup 0 3 9 11)
theorem t97384_ok : checkTreeNode 12 85 11 [1,3,8,0,7,0,6,9,5,10,2] [] [] t97384 = true := by
  decide +kernel
def t97383 : CertTree := (.advance 1 3 t135556)
theorem t97383_ok : checkTreeNode 12 85 11 [1,3,8,0,7,10,6,9,5,0,2] [] [] t97383 = true := by
  dsimp only [t97383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135556_ok]
  decide +kernel
def t97382 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c99062873103186),(3,p 0x5cb5245a904473143188),(3,p 0x172d491e318a),(1,p 0xb528318c)] [])
theorem t97382_ok : checkTreeNode 12 85 11 [1,3,8,10,7,0,6,9,5,0,2] [] [] t97382 = true := by
  decide +kernel
def t97381 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t97381_ok : checkTreeNode 12 85 11 [1,3,8,0,7,0,6,9,5,0,2] [10] [] t97381 = true := by
  decide +kernel
def t97380 : CertTree := (.conflictDup 0 3 9 11)
theorem t97380_ok : checkTreeNode 12 85 11 [1,3,8,0,7,9,6,0,5,10,2] [] [] t97380 = true := by
  decide +kernel
def t97379 : CertTree := (.conflictDup 5 7 7 9)
theorem t97379_ok : checkTreeNode 12 85 11 [1,3,8,0,7,9,6,10,5,0,2] [] [] t97379 = true := by
  decide +kernel
def t97378 : CertTree := (.conflictDup 0 4 4 7)
theorem t97378_ok : checkTreeNode 12 85 11 [1,3,8,10,7,9,6,0,5,0,2] [] [] t97378 = true := by
  decide +kernel
def t97377 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97377_ok : checkTreeNode 12 85 11 [1,3,8,0,7,9,6,0,5,0,2] [10] [] t97377 = true := by
  decide +kernel
def t97376 : CertTree := (.branch false t135552 [(2,t135553),(5,t135554),(7,t135555)])
theorem t97376_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,6,0,5,8,2] [] [] t97376 = true := by
  dsimp only [t97376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135552_ok,t135553_ok,t135554_ok,t135555_ok]
  decide +kernel
def t97375 : CertTree := (.branch false t135549 [(2,t135550),(5,t135551)])
theorem t97375_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,6,8,5,10,2] [] [] t97375 = true := by
  dsimp only [t97375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135549_ok,t135550_ok,t135551_ok]
  decide +kernel
def t97374 : CertTree := (.conflictDup 4 6 6 9)
theorem t97374_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,6,8,5,0,2] [] [] t97374 = true := by
  decide +kernel
def t97373 : CertTree := (.conflictDup 1 3 7 9)
theorem t97373_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,6,8,5,0,2] [] [] t97373 = true := by
  decide +kernel
def t97372 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t97372_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,6,8,5,0,2] [10] [] t97372 = true := by
  decide +kernel
def t97371 : CertTree := (.conflictDup 4 6 8 11)
theorem t97371_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,0,5,10,2] [] [] t97371 = true := by
  decide +kernel
def t97370 : CertTree := (.conflictDup 3 5 6 8)
theorem t97370_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,10,5,0,2] [] [] t97370 = true := by
  decide +kernel
def t97369 : CertTree := (.conflictDup 0 3 5 7)
theorem t97369_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,6,0,5,0,2] [] [] t97369 = true := by
  decide +kernel
def t97368 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97368_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,0,5,0,2] [10] [] t97368 = true := by
  decide +kernel
def t97367 : CertTree := (.conflictDup 6 8 8 11)
theorem t97367_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,6,10,5,9,2] [] [] t97367 = true := by
  decide +kernel
def t97366 : CertTree := (.conflictDup 5 7 8 11)
theorem t97366_ok : checkTreeNode 12 85 11 [1,3,0,7,8,10,6,0,5,9,2] [] [] t97366 = true := by
  decide +kernel
def t97365 : CertTree := (.conflictDup 0 3 8 10)
theorem t97365_ok : checkTreeNode 12 85 11 [1,3,10,7,8,0,6,0,5,9,2] [] [] t97365 = true := by
  decide +kernel
def t97364 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97364_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,6,0,5,9,2] [10] [] t97364 = true := by
  decide +kernel
def t97363 : CertTree := (.advance 0 3 t135548)
theorem t97363_ok : checkTreeNode 12 85 11 [1,3,7,0,9,0,6,8,5,0,2] [] [] t97363 = true := by
  dsimp only [t97363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135548_ok]
  decide +kernel
def t97362 : CertTree := (.advance 0 3 t135547)
theorem t97362_ok : checkTreeNode 12 85 11 [1,3,7,0,9,8,6,0,5,0,2] [] [] t97362 = true := by
  dsimp only [t97362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135547_ok]
  decide +kernel
def t97361 : CertTree := (.advance 0 3 t135546)
theorem t97361_ok : checkTreeNode 12 85 11 [1,3,7,0,8,0,6,9,5,0,2] [] [] t97361 = true := by
  dsimp only [t97361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135546_ok]
  decide +kernel
def t97360 : CertTree := (.advance 0 3 t135545)
theorem t97360_ok : checkTreeNode 12 85 11 [1,3,7,0,8,9,6,0,5,0,2] [] [] t97360 = true := by
  dsimp only [t97360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135545_ok]
  decide +kernel
def t59828 : CertTree := (.branch false t97427 [(2,t97428),(3,t97429),(5,t97430),(7,t97431)])
theorem t59828_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,0,5,7,2] [] [] t59828 = true := by
  dsimp only [t59828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97427_ok,t97428_ok,t97429_ok,t97430_ok,t97431_ok]
  decide +kernel
def t59827 : CertTree := (.branch false t97422 [(2,t97423),(4,t97424),(5,t97425),(7,t97426)])
theorem t59827_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,0,5,7,2] [] [] t59827 = true := by
  dsimp only [t59827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97422_ok,t97423_ok,t97424_ok,t97425_ok,t97426_ok]
  decide +kernel
def t59826 : CertTree := (.branch false t97418 [(2,t97419),(3,t97420),(7,t97421)])
theorem t59826_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,0,5,9,2] [] [] t59826 = true := by
  dsimp only [t59826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97418_ok,t97419_ok,t97420_ok,t97421_ok]
  decide +kernel
def t59825 : CertTree := (.conflictDup 4 6 6 8)
theorem t59825_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,9,5,0,2] [] [] t59825 = true := by
  decide +kernel
def t59824 : CertTree := (.branch false t97414 [(2,t97415),(7,t97416),(9,t97417)])
theorem t59824_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,6,0,5,0,2] [] [] t59824 = true := by
  dsimp only [t59824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97414_ok,t97415_ok,t97416_ok,t97417_ok]
  decide +kernel
def t59823 : CertTree := (.conflictDup 0 3 5 7)
theorem t59823_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,6,0,5,0,2] [] [] t59823 = true := by
  decide +kernel
def t59822 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59822_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,0,5,0,2] [9] [] t59822 = true := by
  decide +kernel
def t59821 : CertTree := (.branch false t97410 [(2,t97411),(4,t97412),(7,t97413)])
theorem t59821_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,0,5,9,2] [] [] t59821 = true := by
  dsimp only [t59821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97410_ok,t97411_ok,t97412_ok,t97413_ok]
  decide +kernel
def t59820 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59820_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,9,5,0,2] [] [] t59820 = true := by
  decide +kernel
def t59819 : CertTree := (.branch false t97406 [(2,t97407),(7,t97408),(9,t97409)])
theorem t59819_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,6,0,5,0,2] [] [] t59819 = true := by
  dsimp only [t59819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97406_ok,t97407_ok,t97408_ok,t97409_ok]
  decide +kernel
def t59818 : CertTree := (.conflictDup 0 3 5 7)
theorem t59818_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,6,0,5,0,2] [] [] t59818 = true := by
  decide +kernel
def t59817 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59817_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,0,5,0,2] [9] [] t59817 = true := by
  decide +kernel
def t59816 : CertTree := (.conflictDup 1 3 9 11)
theorem t59816_ok : checkTreeNode 12 85 10 [1,3,8,0,0,7,6,0,5,9,2] [] [] t59816 = true := by
  decide +kernel
def t59815 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t59815_ok : checkTreeNode 12 85 10 [1,3,8,0,0,7,6,9,5,0,2] [] [] t59815 = true := by
  decide +kernel
def t59814 : CertTree := (.branch false t97402 [(3,t97403),(7,t97404),(9,t97405)])
theorem t59814_ok : checkTreeNode 12 85 10 [1,3,8,0,9,7,6,0,5,0,2] [] [] t59814 = true := by
  dsimp only [t59814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97402_ok,t97403_ok,t97404_ok,t97405_ok]
  decide +kernel
def t59813 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t59813_ok : checkTreeNode 12 85 10 [1,3,8,9,0,7,6,0,5,0,2] [] [] t59813 = true := by
  decide +kernel
def t59812 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t59812_ok : checkTreeNode 12 85 10 [1,3,8,0,0,7,6,0,5,0,2] [9] [] t59812 = true := by
  decide +kernel
def t59811 : CertTree := (.conflictDup 6 8 8 11)
theorem t59811_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,9,5,8,2] [] [] t59811 = true := by
  decide +kernel
def t59810 : CertTree := (.conflictDup 5 7 8 11)
theorem t59810_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,6,0,5,8,2] [] [] t59810 = true := by
  decide +kernel
def t59809 : CertTree := (.advance 9 11 t97401)
theorem t59809_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,6,0,5,8,2] [] [] t59809 = true := by
  dsimp only [t59809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97401_ok]
  decide +kernel
def t59808 : CertTree := (.conflictDup 0 3 8 10)
theorem t59808_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,6,0,5,8,2] [] [] t59808 = true := by
  decide +kernel
def t59807 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t59807_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,0,5,8,2] [9] [] t59807 = true := by
  decide +kernel
def t59806 : CertTree := (.conflictDup 6 8 8 10)
theorem t59806_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,8,5,9,2] [] [] t59806 = true := by
  decide +kernel
def t59805 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t59805_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,6,8,5,0,2] [] [] t59805 = true := by
  decide +kernel
def t59804 : CertTree := (.branch false t97397 [(2,t97398),(5,t97399),(9,t97400)])
theorem t59804_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,6,8,5,0,2] [] [] t59804 = true := by
  dsimp only [t59804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97397_ok,t97398_ok,t97399_ok,t97400_ok]
  decide +kernel
def t59803 : CertTree := (.conflictDup 0 3 7 9)
theorem t59803_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,6,8,5,0,2] [] [] t59803 = true := by
  decide +kernel
def t59802 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59802_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,8,5,0,2] [9] [] t59802 = true := by
  decide +kernel
def t59801 : CertTree := (.conflictDup 5 7 8 10)
theorem t59801_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,0,5,9,2] [] [] t59801 = true := by
  decide +kernel
def t59800 : CertTree := (.conflictDup 5 7 7 9)
theorem t59800_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,9,5,0,2] [] [] t59800 = true := by
  decide +kernel
def t59799 : CertTree := (.branch false t97393 [(2,t97394),(7,t97395),(9,t97396)])
theorem t59799_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,6,0,5,0,2] [] [] t59799 = true := by
  dsimp only [t59799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97393_ok,t97394_ok,t97395_ok,t97396_ok]
  decide +kernel
def t59798 : CertTree := (.branch false t97389 [(3,t97390),(7,t97391),(9,t97392)])
theorem t59798_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,6,0,5,0,2] [] [] t59798 = true := by
  dsimp only [t59798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97389_ok,t97390_ok,t97391_ok,t97392_ok]
  decide +kernel
def t59797 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59797_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,0,5,0,2] [9] [] t59797 = true := by
  decide +kernel
def t59796 : CertTree := (.branch false t97385 [(2,t97386),(5,t97387),(7,t97388)])
theorem t59796_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,0,5,9,2] [] [] t59796 = true := by
  dsimp only [t59796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97385_ok,t97386_ok,t97387_ok,t97388_ok]
  decide +kernel
def t59795 : CertTree := (.conflictDup 3 5 6 8)
theorem t59795_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,9,5,0,2] [] [] t59795 = true := by
  decide +kernel
def t59794 : CertTree := (.conflictDup 3 5 5 7)
theorem t59794_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,6,0,5,0,2] [] [] t59794 = true := by
  decide +kernel
def t59793 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59793_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,6,0,5,0,2] [] [] t59793 = true := by
  decide +kernel
def t59792 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59792_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,0,5,0,2] [9] [] t59792 = true := by
  decide +kernel
def t59791 : CertTree := (.conflictDup 1 3 9 11)
theorem t59791_ok : checkTreeNode 12 85 10 [1,3,8,0,7,0,6,0,5,9,2] [] [] t59791 = true := by
  decide +kernel
def t59790 : CertTree := (.branch false t97381 [(3,t97382),(5,t97383),(9,t97384)])
theorem t59790_ok : checkTreeNode 12 85 10 [1,3,8,0,7,0,6,9,5,0,2] [] [] t59790 = true := by
  dsimp only [t59790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97381_ok,t97382_ok,t97383_ok,t97384_ok]
  decide +kernel
def t59789 : CertTree := (.branch false t97377 [(3,t97378),(7,t97379),(9,t97380)])
theorem t59789_ok : checkTreeNode 12 85 10 [1,3,8,0,7,9,6,0,5,0,2] [] [] t59789 = true := by
  dsimp only [t59789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97377_ok,t97378_ok,t97379_ok,t97380_ok]
  decide +kernel
def t59788 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59788_ok : checkTreeNode 12 85 10 [1,3,8,9,7,0,6,0,5,0,2] [] [] t59788 = true := by
  decide +kernel
def t59787 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t59787_ok : checkTreeNode 12 85 10 [1,3,8,0,7,0,6,0,5,0,2] [9] [] t59787 = true := by
  decide +kernel
def t59786 : CertTree := (.conflictDup 6 8 8 11)
theorem t59786_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,9,5,8,2] [] [] t59786 = true := by
  decide +kernel
def t59785 : CertTree := (.conflictDup 5 7 8 11)
theorem t59785_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,6,0,5,8,2] [] [] t59785 = true := by
  decide +kernel
def t59784 : CertTree := (.advance 9 11 t97376)
theorem t59784_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,6,0,5,8,2] [] [] t59784 = true := by
  dsimp only [t59784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97376_ok]
  decide +kernel
def t59783 : CertTree := (.conflictDup 0 3 8 10)
theorem t59783_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,6,0,5,8,2] [] [] t59783 = true := by
  decide +kernel
def t59782 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t59782_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,0,5,8,2] [9] [] t59782 = true := by
  decide +kernel
def t59781 : CertTree := (.conflictDup 6 8 8 10)
theorem t59781_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,8,5,9,2] [] [] t59781 = true := by
  decide +kernel
def t59780 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59780_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,6,8,5,0,2] [] [] t59780 = true := by
  decide +kernel
def t59779 : CertTree := (.branch false t97372 [(2,t97373),(5,t97374),(9,t97375)])
theorem t59779_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,6,8,5,0,2] [] [] t59779 = true := by
  dsimp only [t59779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97372_ok,t97373_ok,t97374_ok,t97375_ok]
  decide +kernel
def t59778 : CertTree := (.conflictDup 0 3 7 9)
theorem t59778_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,6,8,5,0,2] [] [] t59778 = true := by
  decide +kernel
def t59777 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t59777_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,8,5,0,2] [9] [] t59777 = true := by
  decide +kernel
def t59776 : CertTree := (.conflictDup 5 7 8 10)
theorem t59776_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,0,5,9,2] [] [] t59776 = true := by
  decide +kernel
def t59775 : CertTree := (.conflictDup 5 7 7 9)
theorem t59775_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,9,5,0,2] [] [] t59775 = true := by
  decide +kernel
def t59774 : CertTree := (.branch false t97368 [(2,t97369),(7,t97370),(9,t97371)])
theorem t59774_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,6,0,5,0,2] [] [] t59774 = true := by
  dsimp only [t59774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97368_ok,t97369_ok,t97370_ok,t97371_ok]
  decide +kernel
def t59773 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t59773_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,6,0,5,0,2] [] [] t59773 = true := by
  decide +kernel
def t59772 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59772_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,0,5,0,2] [9] [] t59772 = true := by
  decide +kernel
def t59771 : CertTree := (.branch false t97364 [(2,t97365),(5,t97366),(7,t97367)])
theorem t59771_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,0,5,9,2] [] [] t59771 = true := by
  dsimp only [t59771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97364_ok,t97365_ok,t97366_ok,t97367_ok]
  decide +kernel
def t59770 : CertTree := (.conflictDup 3 5 6 8)
theorem t59770_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,9,5,0,2] [] [] t59770 = true := by
  decide +kernel
def t59769 : CertTree := (.conflictDup 3 5 5 7)
theorem t59769_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,6,0,5,0,2] [] [] t59769 = true := by
  decide +kernel
def t59768 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59768_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,6,0,5,0,2] [] [] t59768 = true := by
  decide +kernel
def t59767 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59767_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,0,5,0,2] [9] [] t59767 = true := by
  decide +kernel
def t59766 : CertTree := (.conflictDup 0 3 9 11)
theorem t59766_ok : checkTreeNode 12 85 10 [1,3,7,0,0,0,6,8,5,9,2] [] [] t59766 = true := by
  decide +kernel
def t59765 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t59765_ok : checkTreeNode 12 85 10 [1,3,7,0,0,9,6,8,5,0,2] [] [] t59765 = true := by
  decide +kernel
def t59764 : CertTree := (.advance 1 3 t97363)
theorem t59764_ok : checkTreeNode 12 85 10 [1,3,7,0,9,0,6,8,5,0,2] [] [] t59764 = true := by
  dsimp only [t59764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97363_ok]
  decide +kernel
def t59763 : CertTree := (.conflictDup 1 4 6 9)
theorem t59763_ok : checkTreeNode 12 85 10 [1,3,7,9,0,0,6,8,5,0,2] [] [] t59763 = true := by
  decide +kernel
def t59762 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a278c41852082902),(1,p 0xb96a48b52089e68a41842082102),(2,p 0xb96a48b52089e68841842082102),(3,p 0x5cb52479a2908),(1,p 0xb5286962108)] [])
theorem t59762_ok : checkTreeNode 12 85 10 [1,3,7,0,0,0,6,8,5,0,2] [9] [] t59762 = true := by
  decide +kernel
def t59761 : CertTree := (.conflictDup 0 3 9 11)
theorem t59761_ok : checkTreeNode 12 85 10 [1,3,7,0,0,8,6,0,5,9,2] [] [] t59761 = true := by
  decide +kernel
def t59760 : CertTree := (.conflictDup 5 7 7 9)
theorem t59760_ok : checkTreeNode 12 85 10 [1,3,7,0,0,8,6,9,5,0,2] [] [] t59760 = true := by
  decide +kernel
def t59759 : CertTree := (.advance 1 3 t97362)
theorem t59759_ok : checkTreeNode 12 85 10 [1,3,7,0,9,8,6,0,5,0,2] [] [] t59759 = true := by
  dsimp only [t59759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97362_ok]
  decide +kernel
def t59758 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t59758_ok : checkTreeNode 12 85 10 [1,3,7,9,0,8,6,0,5,0,2] [] [] t59758 = true := by
  decide +kernel
def t59757 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t59757_ok : checkTreeNode 12 85 10 [1,3,7,0,0,8,6,0,5,0,2] [9] [] t59757 = true := by
  decide +kernel
def t59756 : CertTree := (.conflictDup 0 3 9 11)
theorem t59756_ok : checkTreeNode 12 85 10 [1,3,7,0,8,0,6,0,5,9,2] [] [] t59756 = true := by
  decide +kernel
def t59755 : CertTree := (.advance 1 3 t97361)
theorem t59755_ok : checkTreeNode 12 85 10 [1,3,7,0,8,0,6,9,5,0,2] [] [] t59755 = true := by
  dsimp only [t59755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97361_ok]
  decide +kernel
def t59754 : CertTree := (.advance 1 3 t97360)
theorem t59754_ok : checkTreeNode 12 85 10 [1,3,7,0,8,9,6,0,5,0,2] [] [] t59754 = true := by
  dsimp only [t59754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97360_ok]
  decide +kernel
def t59753 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59753_ok : checkTreeNode 12 85 10 [1,3,7,9,8,0,6,0,5,0,2] [] [] t59753 = true := by
  decide +kernel
def t59752 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t59752_ok : checkTreeNode 12 85 10 [1,3,7,0,8,0,6,0,5,0,2] [9] [] t59752 = true := by
  decide +kernel
def t31648 : CertTree := (.conflictDup 6 8 8 11)
theorem t31648_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,8,5,7,2] [] [] t31648 = true := by
  decide +kernel
def t31647 : CertTree := (.conflictDup 5 7 8 11)
theorem t31647_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,6,0,5,7,2] [] [] t31647 = true := by
  decide +kernel
def t31646 : CertTree := (.advance 9 11 t59828)
theorem t31646_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,6,0,5,7,2] [] [] t31646 = true := by
  dsimp only [t31646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59828_ok]
  decide +kernel
def t31645 : CertTree := (.advance 9 11 t59827)
theorem t31645_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,6,0,5,7,2] [] [] t31645 = true := by
  dsimp only [t31645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59827_ok]
  decide +kernel
def t31644 : CertTree := (.conflictDup 0 3 8 10)
theorem t31644_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,6,0,5,7,2] [] [] t31644 = true := by
  decide +kernel
def t31643 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t31643_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,0,5,7,2] [8] [] t31643 = true := by
  decide +kernel
def t31642 : CertTree := (.conflictDup 5 7 8 10)
theorem t31642_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,0,5,8,2] [] [] t31642 = true := by
  decide +kernel
def t31641 : CertTree := (.conflictDup 5 7 7 9)
theorem t31641_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,8,5,0,2] [] [] t31641 = true := by
  decide +kernel
def t31640 : CertTree := (.branch false t59822 [(2,t59823),(3,t59824),(7,t59825),(9,t59826)])
theorem t31640_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,6,0,5,0,2] [] [] t31640 = true := by
  dsimp only [t31640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59822_ok,t59823_ok,t59824_ok,t59825_ok,t59826_ok]
  decide +kernel
def t31639 : CertTree := (.branch false t59817 [(2,t59818),(4,t59819),(7,t59820),(9,t59821)])
theorem t31639_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,6,0,5,0,2] [] [] t31639 = true := by
  dsimp only [t31639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59817_ok,t59818_ok,t59819_ok,t59820_ok,t59821_ok]
  decide +kernel
def t31638 : CertTree := (.branch false t59812 [(3,t59813),(4,t59814),(7,t59815),(9,t59816)])
theorem t31638_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,6,0,5,0,2] [] [] t31638 = true := by
  dsimp only [t31638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59812_ok,t59813_ok,t59814_ok,t59815_ok,t59816_ok]
  decide +kernel
def t31637 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t31637_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,0,5,0,2] [8] [] t31637 = true := by
  decide +kernel
def t31636 : CertTree := (.branch false t59807 [(2,t59808),(3,t59809),(5,t59810),(7,t59811)])
theorem t31636_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,0,5,8,2] [] [] t31636 = true := by
  dsimp only [t31636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59807_ok,t59808_ok,t59809_ok,t59810_ok,t59811_ok]
  decide +kernel
def t31635 : CertTree := (.branch false t59802 [(2,t59803),(3,t59804),(5,t59805),(9,t59806)])
theorem t31635_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,8,5,0,2] [] [] t31635 = true := by
  dsimp only [t31635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59802_ok,t59803_ok,t59804_ok,t59805_ok,t59806_ok]
  decide +kernel
def t31634 : CertTree := (.branch false t59797 [(2,t59798),(3,t59799),(7,t59800),(9,t59801)])
theorem t31634_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,6,0,5,0,2] [] [] t31634 = true := by
  dsimp only [t31634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59797_ok,t59798_ok,t59799_ok,t59800_ok,t59801_ok]
  decide +kernel
def t31633 : CertTree := (.branch false t59792 [(2,t59793),(5,t59794),(7,t59795),(9,t59796)])
theorem t31633_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,6,0,5,0,2] [] [] t31633 = true := by
  dsimp only [t31633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59792_ok,t59793_ok,t59794_ok,t59795_ok,t59796_ok]
  decide +kernel
def t31632 : CertTree := (.branch false t59787 [(3,t59788),(5,t59789),(7,t59790),(9,t59791)])
theorem t31632_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,6,0,5,0,2] [] [] t31632 = true := by
  dsimp only [t31632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59787_ok,t59788_ok,t59789_ok,t59790_ok,t59791_ok]
  decide +kernel
def t31631 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t31631_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,0,5,0,2] [8] [] t31631 = true := by
  decide +kernel
def t31630 : CertTree := (.branch false t59782 [(2,t59783),(4,t59784),(5,t59785),(7,t59786)])
theorem t31630_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,0,5,8,2] [] [] t31630 = true := by
  dsimp only [t31630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59782_ok,t59783_ok,t59784_ok,t59785_ok,t59786_ok]
  decide +kernel
def t31629 : CertTree := (.branch false t59777 [(2,t59778),(4,t59779),(5,t59780),(9,t59781)])
theorem t31629_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,8,5,0,2] [] [] t31629 = true := by
  dsimp only [t31629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59777_ok,t59778_ok,t59779_ok,t59780_ok,t59781_ok]
  decide +kernel
def t31628 : CertTree := (.branch false t59772 [(2,t59773),(4,t59774),(7,t59775),(9,t59776)])
theorem t31628_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,6,0,5,0,2] [] [] t31628 = true := by
  dsimp only [t31628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59772_ok,t59773_ok,t59774_ok,t59775_ok,t59776_ok]
  decide +kernel
def t31627 : CertTree := (.branch false t59767 [(2,t59768),(5,t59769),(7,t59770),(9,t59771)])
theorem t31627_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,6,0,5,0,2] [] [] t31627 = true := by
  dsimp only [t31627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59767_ok,t59768_ok,t59769_ok,t59770_ok,t59771_ok]
  decide +kernel
def t31626 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t31626_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,6,0,5,0,2] [] [] t31626 = true := by
  decide +kernel
def t31625 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t31625_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,0,5,0,2] [8] [] t31625 = true := by
  decide +kernel
def t31624 : CertTree := (.conflictDup 1 3 9 11)
theorem t31624_ok : checkTreeNode 12 85 9 [1,3,7,0,0,0,6,0,5,8,2] [] [] t31624 = true := by
  decide +kernel
def t31623 : CertTree := (.branch false t59762 [(3,t59763),(4,t59764),(5,t59765),(9,t59766)])
theorem t31623_ok : checkTreeNode 12 85 9 [1,3,7,0,0,0,6,8,5,0,2] [] [] t31623 = true := by
  dsimp only [t31623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59762_ok,t59763_ok,t59764_ok,t59765_ok,t59766_ok]
  decide +kernel
def t31622 : CertTree := (.branch false t59757 [(3,t59758),(4,t59759),(7,t59760),(9,t59761)])
theorem t31622_ok : checkTreeNode 12 85 9 [1,3,7,0,0,8,6,0,5,0,2] [] [] t31622 = true := by
  dsimp only [t31622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59757_ok,t59758_ok,t59759_ok,t59760_ok,t59761_ok]
  decide +kernel
def t31621 : CertTree := (.branch false t59752 [(3,t59753),(5,t59754),(7,t59755),(9,t59756)])
theorem t31621_ok : checkTreeNode 12 85 9 [1,3,7,0,8,0,6,0,5,0,2] [] [] t31621 = true := by
  dsimp only [t31621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59752_ok,t59753_ok,t59754_ok,t59755_ok,t59756_ok]
  decide +kernel
def t31620 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t31620_ok : checkTreeNode 12 85 9 [1,3,7,8,0,0,6,0,5,0,2] [] [] t31620 = true := by
  decide +kernel
def t31619 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t31619_ok : checkTreeNode 12 85 9 [1,3,7,0,0,0,6,0,5,0,2] [8] [] t31619 = true := by
  decide +kernel
def t15707 : CertTree := (.branch false t31643 [(2,t31644),(3,t31645),(4,t31646),(5,t31647),(7,t31648)])
theorem t15707_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,0,5,7,2] [] [] t15707 = true := by
  dsimp only [t15707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31643_ok,t31644_ok,t31645_ok,t31646_ok,t31647_ok,t31648_ok]
  decide +kernel
def t15706 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t15706_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,7,5,0,2] [] [] t15706 = true := by
  decide +kernel
def t15705 : CertTree := (.branch false t31637 [(2,t31638),(3,t31639),(4,t31640),(7,t31641),(9,t31642)])
theorem t15705_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,6,0,5,0,2] [] [] t15705 = true := by
  dsimp only [t15705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31637_ok,t31638_ok,t31639_ok,t31640_ok,t31641_ok,t31642_ok]
  decide +kernel
def t15704 : CertTree := (.branch false t31631 [(2,t31632),(3,t31633),(5,t31634),(7,t31635),(9,t31636)])
theorem t15704_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,6,0,5,0,2] [] [] t15704 = true := by
  dsimp only [t15704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31631_ok,t31632_ok,t31633_ok,t31634_ok,t31635_ok,t31636_ok]
  decide +kernel
def t15703 : CertTree := (.branch false t31625 [(2,t31626),(4,t31627),(5,t31628),(7,t31629),(9,t31630)])
theorem t15703_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,6,0,5,0,2] [] [] t15703 = true := by
  dsimp only [t15703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31625_ok,t31626_ok,t31627_ok,t31628_ok,t31629_ok,t31630_ok]
  decide +kernel
def t15702 : CertTree := (.branch false t31619 [(3,t31620),(4,t31621),(5,t31622),(7,t31623),(9,t31624)])
theorem t15702_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,6,0,5,0,2] [] [] t15702 = true := by
  dsimp only [t15702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31619_ok,t31620_ok,t31621_ok,t31622_ok,t31623_ok,t31624_ok]
  decide +kernel
def t15701 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t15701_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,0,5,0,2] [7] [] t15701 = true := by
  decide +kernel
def t7246 : CertTree := (.branch false t15701 [(2,t15702),(3,t15703),(4,t15704),(5,t15705),(7,t15706),(9,t15707)])
theorem t7246_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,0,5,0,2] [] [] t7246 = true := by
  dsimp only [t7246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15701_ok,t15702_ok,t15703_ok,t15704_ok,t15705_ok,t15706_ok,t15707_ok]
  decide +kernel
end Pure12L85
