import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159060 : CertTree := (.conflictDup 6 8 8 11)
theorem t159060_ok : checkTreeNode 12 85 13 [1,2,0,8,10,9,5,12,6,7,4] [] [] t159060 = true := by
  decide +kernel
def t159059 : CertTree := (.conflictDup 1 3 5 7)
theorem t159059_ok : checkTreeNode 12 85 13 [1,2,12,8,10,9,5,0,6,7,4] [] [] t159059 = true := by
  decide +kernel
def t159058 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159058_ok : checkTreeNode 12 85 13 [1,2,0,8,10,9,5,0,6,7,4] [12] [] t159058 = true := by
  decide +kernel
def t159057 : CertTree := (.dual 10001 [(1667,p 0x3c731458841842082102),(1666,p 0x73182108)] [])
theorem t159057_ok : checkTreeNode 12 85 13 [1,2,8,0,7,0,5,12,6,9,4] [] [] t159057 = true := by
  decide +kernel
def t159056 : CertTree := (.conflictDup 4 6 8 11)
theorem t159056_ok : checkTreeNode 12 85 13 [1,2,8,0,7,12,5,0,6,9,4] [] [] t159056 = true := by
  decide +kernel
def t159055 : CertTree := (.conflictDup 3 5 8 11)
theorem t159055_ok : checkTreeNode 12 85 13 [1,2,8,12,7,0,5,0,6,9,4] [] [] t159055 = true := by
  decide +kernel
def t159054 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159054_ok : checkTreeNode 12 85 13 [1,2,8,0,7,0,5,0,6,9,4] [12] [] t159054 = true := by
  decide +kernel
def t159053 : CertTree := (.conflictDup 4 6 9 11)
theorem t159053_ok : checkTreeNode 12 85 13 [1,2,8,0,7,9,5,0,6,12,4] [] [] t159053 = true := by
  decide +kernel
def t159052 : CertTree := (.dual 11 [(2,p 0x5cb52458841842082102),(1,p 0x5ca5242108)] [])
theorem t159052_ok : checkTreeNode 12 85 13 [1,2,8,0,7,9,5,12,6,0,4] [] [] t159052 = true := by
  decide +kernel
def t159051 : CertTree := (.dual 10001 [(1205,p 0x2e5a925c941c420c),(60,p 0x2e5a9254941c420c),(181,p 0x2e5a924c841c420c),(120,p 0x172d4922420e),(121,p 0x2d4a22420e)] [])
theorem t159051_ok : checkTreeNode 12 85 13 [1,2,8,12,7,9,5,0,6,0,4] [] [] t159051 = true := by
  decide +kernel
def t159050 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159050_ok : checkTreeNode 12 85 13 [1,2,8,0,7,9,5,0,6,0,4] [12] [] t159050 = true := by
  decide +kernel
def t120001 : CertTree := (.branch false t159058 [(2,t159059),(7,t159060)])
theorem t120001_ok : checkTreeNode 12 85 12 [1,2,0,8,10,9,5,0,6,7,4] [] [] t120001 = true := by
  dsimp only [t120001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159058_ok,t159059_ok,t159060_ok]
  decide +kernel
def t120000 : CertTree := (.conflictDup 3 7 7 11)
theorem t120000_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,5,11,6,9,4] [] [] t120000 = true := by
  decide +kernel
def t119999 : CertTree := (.conflictDup 1 3 9 11)
theorem t119999_ok : checkTreeNode 12 85 12 [1,2,11,8,10,7,5,0,6,9,4] [] [] t119999 = true := by
  decide +kernel
def t119998 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119998_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,5,0,6,9,4] [11] [] t119998 = true := by
  decide +kernel
def t119997 : CertTree := (.conflictDup 4 6 7 9)
theorem t119997_ok : checkTreeNode 12 85 12 [1,2,0,9,7,10,5,11,6,8,4] [] [] t119997 = true := by
  decide +kernel
def t119996 : CertTree := (.conflictDup 0 3 8 10)
theorem t119996_ok : checkTreeNode 12 85 12 [1,2,11,9,7,10,5,0,6,8,4] [] [] t119996 = true := by
  decide +kernel
def t119995 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119995_ok : checkTreeNode 12 85 12 [1,2,0,9,7,10,5,0,6,8,4] [11] [] t119995 = true := by
  decide +kernel
def t119994 : CertTree := (.branch false t159054 [(3,t159055),(5,t159056),(7,t159057)])
theorem t119994_ok : checkTreeNode 12 85 12 [1,2,8,0,7,0,5,0,6,9,4] [] [] t119994 = true := by
  dsimp only [t119994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159054_ok,t159055_ok,t159056_ok,t159057_ok]
  decide +kernel
def t119993 : CertTree := (.branch false t159050 [(3,t159051),(7,t159052),(9,t159053)])
theorem t119993_ok : checkTreeNode 12 85 12 [1,2,8,0,7,9,5,0,6,0,4] [] [] t119993 = true := by
  dsimp only [t119993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159050_ok,t159051_ok,t159052_ok,t159053_ok]
  decide +kernel
def t119992 : CertTree := (.conflictDup 3 5 6 8)
theorem t119992_ok : checkTreeNode 12 85 12 [1,2,0,7,9,10,5,11,6,8,4] [] [] t119992 = true := by
  decide +kernel
def t119991 : CertTree := (.conflictDup 2 4 8 11)
theorem t119991_ok : checkTreeNode 12 85 12 [1,2,11,7,9,10,5,0,6,8,4] [] [] t119991 = true := by
  decide +kernel
def t119990 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119990_ok : checkTreeNode 12 85 12 [1,2,0,7,9,10,5,0,6,8,4] [11] [] t119990 = true := by
  decide +kernel
def t82632 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82632_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,10,6,7,4] [] [] t82632 = true := by
  decide +kernel
def t82631 : CertTree := (.advance 9 11 t120001)
theorem t82631_ok : checkTreeNode 12 85 11 [1,2,0,8,10,9,5,0,6,7,4] [] [] t82631 = true := by
  dsimp only [t82631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120001_ok]
  decide +kernel
def t82630 : CertTree := (.conflictDup 0 3 8 10)
theorem t82630_ok : checkTreeNode 12 85 11 [1,2,10,8,0,9,5,0,6,7,4] [] [] t82630 = true := by
  decide +kernel
def t82629 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82629_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,0,6,7,4] [10] [] t82629 = true := by
  decide +kernel
def t82628 : CertTree := (.conflictDup 4 7 8 11)
theorem t82628_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,5,0,6,10,4] [] [] t82628 = true := by
  decide +kernel
def t82627 : CertTree := (.conflictDup 4 6 6 8)
theorem t82627_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,5,10,6,0,4] [] [] t82627 = true := by
  decide +kernel
def t82626 : CertTree := (.conflictDup 1 3 5 7)
theorem t82626_ok : checkTreeNode 12 85 11 [1,2,10,9,8,7,5,0,6,0,4] [] [] t82626 = true := by
  decide +kernel
def t82625 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82625_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,5,0,6,0,4] [10] [] t82625 = true := by
  decide +kernel
def t82624 : CertTree := (.conflictDup 6 8 8 10)
theorem t82624_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,10,6,9,4] [] [] t82624 = true := by
  decide +kernel
def t82623 : CertTree := (.branch false t119998 [(2,t119999),(7,t120000)])
theorem t82623_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,5,0,6,9,4] [] [] t82623 = true := by
  dsimp only [t82623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119998_ok,t119999_ok,t120000_ok]
  decide +kernel
def t82622 : CertTree := (.conflictDup 0 3 9 11)
theorem t82622_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,5,0,6,9,4] [] [] t82622 = true := by
  decide +kernel
def t82621 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82621_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,0,6,9,4] [10] [] t82621 = true := by
  decide +kernel
def t82620 : CertTree := (.conflictDup 4 6 8 10)
theorem t82620_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,5,0,6,10,4] [] [] t82620 = true := by
  decide +kernel
def t82619 : CertTree := (.conflictDup 4 6 7 9)
theorem t82619_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,5,10,6,0,4] [] [] t82619 = true := by
  decide +kernel
def t82618 : CertTree := (.conflictDup 1 3 5 7)
theorem t82618_ok : checkTreeNode 12 85 11 [1,2,10,8,9,7,5,0,6,0,4] [] [] t82618 = true := by
  decide +kernel
def t82617 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82617_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,5,0,6,0,4] [10] [] t82617 = true := by
  decide +kernel
def t82616 : CertTree := (.conflictDup 3 5 7 9)
theorem t82616_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,5,10,6,8,4] [] [] t82616 = true := by
  decide +kernel
def t82615 : CertTree := (.branch false t119995 [(2,t119996),(7,t119997)])
theorem t82615_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,5,0,6,8,4] [] [] t82615 = true := by
  dsimp only [t82615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119995_ok,t119996_ok,t119997_ok]
  decide +kernel
def t82614 : CertTree := (.conflictDup 1 3 9 11)
theorem t82614_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,5,0,6,8,4] [] [] t82614 = true := by
  decide +kernel
def t82613 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82613_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,5,0,6,8,4] [10] [] t82613 = true := by
  decide +kernel
def t82612 : CertTree := (.conflictDup 4 7 8 11)
theorem t82612_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,5,0,6,10,4] [] [] t82612 = true := by
  decide +kernel
def t82611 : CertTree := (.conflictDup 3 5 7 9)
theorem t82611_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,5,10,6,0,4] [] [] t82611 = true := by
  decide +kernel
def t82610 : CertTree := (.conflictDup 0 3 5 7)
theorem t82610_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,5,0,6,0,4] [] [] t82610 = true := by
  decide +kernel
def t82609 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82609_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,5,0,6,0,4] [10] [] t82609 = true := by
  decide +kernel
def t82608 : CertTree := (.conflictDup 4 7 8 11)
theorem t82608_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,5,0,6,10,4] [] [] t82608 = true := by
  decide +kernel
def t82607 : CertTree := (.conflictDup 4 6 6 8)
theorem t82607_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,5,10,6,0,4] [] [] t82607 = true := by
  decide +kernel
def t82606 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t82606_ok : checkTreeNode 12 85 11 [1,2,9,10,7,8,5,0,6,0,4] [] [] t82606 = true := by
  decide +kernel
def t82605 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t82605_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,5,0,6,0,4] [10] [] t82605 = true := by
  decide +kernel
def t82604 : CertTree := (.conflictDup 5 7 9 11)
theorem t82604_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,5,0,6,10,4] [] [] t82604 = true := by
  decide +kernel
def t82603 : CertTree := (.conflictDup 4 6 7 9)
theorem t82603_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,5,10,6,0,4] [] [] t82603 = true := by
  decide +kernel
def t82602 : CertTree := (.conflictDup 0 4 4 7)
theorem t82602_ok : checkTreeNode 12 85 11 [1,2,10,8,7,9,5,0,6,0,4] [] [] t82602 = true := by
  decide +kernel
def t82601 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82601_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,5,0,6,0,4] [10] [] t82601 = true := by
  decide +kernel
def t82600 : CertTree := (.advance 0 3 t119994)
theorem t82600_ok : checkTreeNode 12 85 11 [1,2,8,0,7,0,5,0,6,9,4] [] [] t82600 = true := by
  dsimp only [t82600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119994_ok]
  decide +kernel
def t82599 : CertTree := (.advance 0 3 t119993)
theorem t82599_ok : checkTreeNode 12 85 11 [1,2,8,0,7,9,5,0,6,0,4] [] [] t82599 = true := by
  dsimp only [t82599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119993_ok]
  decide +kernel
def t82598 : CertTree := (.conflictDup 3 5 7 9)
theorem t82598_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,5,10,6,8,4] [] [] t82598 = true := by
  decide +kernel
def t82597 : CertTree := (.branch false t119990 [(2,t119991),(7,t119992)])
theorem t82597_ok : checkTreeNode 12 85 11 [1,2,0,7,9,10,5,0,6,8,4] [] [] t82597 = true := by
  dsimp only [t82597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119990_ok,t119991_ok,t119992_ok]
  decide +kernel
def t82596 : CertTree := (.conflictDup 1 3 9 11)
theorem t82596_ok : checkTreeNode 12 85 11 [1,2,10,7,9,0,5,0,6,8,4] [] [] t82596 = true := by
  decide +kernel
def t82595 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82595_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,5,0,6,8,4] [10] [] t82595 = true := by
  decide +kernel
def t82594 : CertTree := (.conflictDup 3 5 8 10)
theorem t82594_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,5,0,6,10,4] [] [] t82594 = true := by
  decide +kernel
def t82593 : CertTree := (.conflictDup 3 5 7 9)
theorem t82593_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,5,10,6,0,4] [] [] t82593 = true := by
  decide +kernel
def t82592 : CertTree := (.conflictDup 0 3 5 7)
theorem t82592_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,5,0,6,0,4] [] [] t82592 = true := by
  decide +kernel
def t82591 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82591_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,5,0,6,0,4] [10] [] t82591 = true := by
  decide +kernel
def t82590 : CertTree := (.conflictDup 5 7 9 11)
theorem t82590_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,5,0,6,10,4] [] [] t82590 = true := by
  decide +kernel
def t82589 : CertTree := (.conflictDup 3 5 6 8)
theorem t82589_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,5,10,6,0,4] [] [] t82589 = true := by
  decide +kernel
def t82588 : CertTree := (.conflictDup 2 4 4 6)
theorem t82588_ok : checkTreeNode 12 85 11 [1,2,10,7,8,9,5,0,6,0,4] [] [] t82588 = true := by
  decide +kernel
def t82587 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82587_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,5,0,6,0,4] [10] [] t82587 = true := by
  decide +kernel
def t46886 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t46886_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,9,6,7,4] [] [] t46886 = true := by
  decide +kernel
def t46885 : CertTree := (.conflictDup 4 6 8 11)
theorem t46885_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,0,6,7,4] [] [] t46885 = true := by
  decide +kernel
def t46884 : CertTree := (.conflictDup 3 5 8 11)
theorem t46884_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,0,6,7,4] [] [] t46884 = true := by
  decide +kernel
def t46883 : CertTree := (.conflictDup 1 3 9 11)
theorem t46883_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,0,6,7,4] [] [] t46883 = true := by
  decide +kernel
def t46882 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46882_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,0,6,7,4] [9] [] t46882 = true := by
  decide +kernel
def t46881 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t46881_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,9,6,7,4] [] [] t46881 = true := by
  decide +kernel
def t46880 : CertTree := (.branch false t82629 [(2,t82630),(4,t82631),(7,t82632)])
theorem t46880_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,5,0,6,7,4] [] [] t46880 = true := by
  dsimp only [t46880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82629_ok,t82630_ok,t82631_ok,t82632_ok]
  decide +kernel
def t46879 : CertTree := (.conflictDup 3 5 8 11)
theorem t46879_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,5,0,6,7,4] [] [] t46879 = true := by
  decide +kernel
def t46878 : CertTree := (.conflictDup 1 3 9 11)
theorem t46878_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,5,0,6,7,4] [] [] t46878 = true := by
  decide +kernel
def t46877 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t46877_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,0,6,7,4] [9] [] t46877 = true := by
  decide +kernel
def t46876 : CertTree := (.conflictDup 4 6 8 10)
theorem t46876_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,6,9,4] [] [] t46876 = true := by
  decide +kernel
def t46875 : CertTree := (.conflictDup 4 6 7 9)
theorem t46875_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,9,6,0,4] [] [] t46875 = true := by
  decide +kernel
def t46874 : CertTree := (.branch false t82625 [(2,t82626),(7,t82627),(9,t82628)])
theorem t46874_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,5,0,6,0,4] [] [] t46874 = true := by
  dsimp only [t46874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82625_ok,t82626_ok,t82627_ok,t82628_ok]
  decide +kernel
def t46873 : CertTree := (.conflictDup 0 3 5 7)
theorem t46873_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,5,0,6,0,4] [] [] t46873 = true := by
  decide +kernel
def t46872 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46872_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,6,0,4] [9] [] t46872 = true := by
  decide +kernel
def t46871 : CertTree := (.branch false t82621 [(2,t82622),(4,t82623),(7,t82624)])
theorem t46871_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,0,6,9,4] [] [] t46871 = true := by
  dsimp only [t46871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82621_ok,t82622_ok,t82623_ok,t82624_ok]
  decide +kernel
def t46870 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46870_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,9,6,0,4] [] [] t46870 = true := by
  decide +kernel
def t46869 : CertTree := (.branch false t82617 [(2,t82618),(7,t82619),(9,t82620)])
theorem t46869_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,5,0,6,0,4] [] [] t46869 = true := by
  dsimp only [t46869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82617_ok,t82618_ok,t82619_ok,t82620_ok]
  decide +kernel
def t46868 : CertTree := (.conflictDup 0 3 5 7)
theorem t46868_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,5,0,6,0,4] [] [] t46868 = true := by
  decide +kernel
def t46867 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46867_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,0,6,0,4] [9] [] t46867 = true := by
  decide +kernel
def t46866 : CertTree := (.conflictDup 6 8 8 10)
theorem t46866_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,9,6,8,4] [] [] t46866 = true := by
  decide +kernel
def t46865 : CertTree := (.conflictDup 5 7 8 10)
theorem t46865_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,5,0,6,8,4] [] [] t46865 = true := by
  decide +kernel
def t46864 : CertTree := (.branch false t82613 [(2,t82614),(5,t82615),(7,t82616)])
theorem t46864_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,5,0,6,8,4] [] [] t46864 = true := by
  dsimp only [t46864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82613_ok,t82614_ok,t82615_ok,t82616_ok]
  decide +kernel
def t46863 : CertTree := (.conflictDup 0 3 9 11)
theorem t46863_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,5,0,6,8,4] [] [] t46863 = true := by
  decide +kernel
def t46862 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46862_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,0,6,8,4] [9] [] t46862 = true := by
  decide +kernel
def t46861 : CertTree := (.conflictDup 5 7 9 11)
theorem t46861_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,6,9,4] [] [] t46861 = true := by
  decide +kernel
def t46860 : CertTree := (.conflictDup 4 6 7 9)
theorem t46860_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,9,6,0,4] [] [] t46860 = true := by
  decide +kernel
def t46859 : CertTree := (.branch false t82609 [(2,t82610),(7,t82611),(9,t82612)])
theorem t46859_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,5,0,6,0,4] [] [] t46859 = true := by
  dsimp only [t46859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82609_ok,t82610_ok,t82611_ok,t82612_ok]
  decide +kernel
def t46858 : CertTree := (.branch false t82605 [(3,t82606),(7,t82607),(9,t82608)])
theorem t46858_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,5,0,6,0,4] [] [] t46858 = true := by
  dsimp only [t46858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82605_ok,t82606_ok,t82607_ok,t82608_ok]
  decide +kernel
def t46857 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46857_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,6,0,4] [9] [] t46857 = true := by
  decide +kernel
def t46856 : CertTree := (.conflictDup 3 5 8 10)
theorem t46856_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,0,6,9,4] [] [] t46856 = true := by
  decide +kernel
def t46855 : CertTree := (.conflictDup 3 5 7 9)
theorem t46855_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,9,6,0,4] [] [] t46855 = true := by
  decide +kernel
def t46854 : CertTree := (.branch false t82601 [(2,t82602),(7,t82603),(9,t82604)])
theorem t46854_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,5,0,6,0,4] [] [] t46854 = true := by
  dsimp only [t46854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82601_ok,t82602_ok,t82603_ok,t82604_ok]
  decide +kernel
def t46853 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46853_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,5,0,6,0,4] [] [] t46853 = true := by
  decide +kernel
def t46852 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46852_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,0,6,0,4] [9] [] t46852 = true := by
  decide +kernel
def t46851 : CertTree := (.advance 1 3 t82600)
theorem t46851_ok : checkTreeNode 12 85 10 [1,2,8,0,7,0,5,0,6,9,4] [] [] t46851 = true := by
  dsimp only [t46851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82600_ok]
  decide +kernel
def t46850 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t46850_ok : checkTreeNode 12 85 10 [1,2,8,0,7,0,5,9,6,0,4] [] [] t46850 = true := by
  decide +kernel
def t46849 : CertTree := (.advance 1 3 t82599)
theorem t46849_ok : checkTreeNode 12 85 10 [1,2,8,0,7,9,5,0,6,0,4] [] [] t46849 = true := by
  dsimp only [t46849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82599_ok]
  decide +kernel
def t46848 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46848_ok : checkTreeNode 12 85 10 [1,2,8,9,7,0,5,0,6,0,4] [] [] t46848 = true := by
  decide +kernel
def t46847 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t46847_ok : checkTreeNode 12 85 10 [1,2,8,0,7,0,5,0,6,0,4] [9] [] t46847 = true := by
  decide +kernel
def t46846 : CertTree := (.conflictDup 6 8 8 10)
theorem t46846_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,9,6,8,4] [] [] t46846 = true := by
  decide +kernel
def t46845 : CertTree := (.conflictDup 5 7 8 10)
theorem t46845_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,5,0,6,8,4] [] [] t46845 = true := by
  decide +kernel
def t46844 : CertTree := (.branch false t82595 [(2,t82596),(5,t82597),(7,t82598)])
theorem t46844_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,5,0,6,8,4] [] [] t46844 = true := by
  dsimp only [t46844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82595_ok,t82596_ok,t82597_ok,t82598_ok]
  decide +kernel
def t46843 : CertTree := (.conflictDup 0 3 9 11)
theorem t46843_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,5,0,6,8,4] [] [] t46843 = true := by
  decide +kernel
def t46842 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t46842_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,0,6,8,4] [9] [] t46842 = true := by
  decide +kernel
def t46841 : CertTree := (.conflictDup 5 7 9 11)
theorem t46841_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,0,6,9,4] [] [] t46841 = true := by
  decide +kernel
def t46840 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46840_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,9,6,0,4] [] [] t46840 = true := by
  decide +kernel
def t46839 : CertTree := (.branch false t82591 [(2,t82592),(7,t82593),(9,t82594)])
theorem t46839_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,5,0,6,0,4] [] [] t46839 = true := by
  dsimp only [t46839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82591_ok,t82592_ok,t82593_ok,t82594_ok]
  decide +kernel
def t46838 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t46838_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,5,0,6,0,4] [] [] t46838 = true := by
  decide +kernel
def t46837 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46837_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,0,6,0,4] [9] [] t46837 = true := by
  decide +kernel
def t46836 : CertTree := (.conflictDup 3 5 8 10)
theorem t46836_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,0,6,9,4] [] [] t46836 = true := by
  decide +kernel
def t46835 : CertTree := (.conflictDup 3 5 7 9)
theorem t46835_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,9,6,0,4] [] [] t46835 = true := by
  decide +kernel
def t46834 : CertTree := (.branch false t82587 [(2,t82588),(7,t82589),(9,t82590)])
theorem t46834_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,5,0,6,0,4] [] [] t46834 = true := by
  dsimp only [t46834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82587_ok,t82588_ok,t82589_ok,t82590_ok]
  decide +kernel
def t46833 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46833_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,5,0,6,0,4] [] [] t46833 = true := by
  decide +kernel
def t46832 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46832_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,0,6,0,4] [9] [] t46832 = true := by
  decide +kernel
def t23822 : CertTree := (.conflictDup 6 8 8 10)
theorem t23822_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,8,6,7,4] [] [] t23822 = true := by
  decide +kernel
def t23821 : CertTree := (.conflictDup 5 7 8 10)
theorem t23821_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,0,6,7,4] [] [] t23821 = true := by
  decide +kernel
def t23820 : CertTree := (.branch false t46882 [(2,t46883),(3,t46884),(5,t46885),(7,t46886)])
theorem t23820_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,0,6,7,4] [] [] t23820 = true := by
  dsimp only [t23820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46882_ok,t46883_ok,t46884_ok,t46885_ok,t46886_ok]
  decide +kernel
def t23819 : CertTree := (.branch false t46877 [(2,t46878),(4,t46879),(5,t46880),(7,t46881)])
theorem t23819_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,0,6,7,4] [] [] t23819 = true := by
  dsimp only [t23819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46877_ok,t46878_ok,t46879_ok,t46880_ok,t46881_ok]
  decide +kernel
def t23818 : CertTree := (.conflictDup 0 3 9 11)
theorem t23818_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,0,6,7,4] [] [] t23818 = true := by
  decide +kernel
def t23817 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t23817_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,0,6,7,4] [8] [] t23817 = true := by
  decide +kernel
def t23816 : CertTree := (.conflictDup 5 7 9 11)
theorem t23816_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,6,8,4] [] [] t23816 = true := by
  decide +kernel
def t23815 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t23815_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,8,6,0,4] [] [] t23815 = true := by
  decide +kernel
def t23814 : CertTree := (.branch false t46872 [(2,t46873),(3,t46874),(7,t46875),(9,t46876)])
theorem t23814_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,5,0,6,0,4] [] [] t23814 = true := by
  dsimp only [t23814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46872_ok,t46873_ok,t46874_ok,t46875_ok,t46876_ok]
  decide +kernel
def t23813 : CertTree := (.branch false t46867 [(2,t46868),(4,t46869),(7,t46870),(9,t46871)])
theorem t23813_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,5,0,6,0,4] [] [] t23813 = true := by
  dsimp only [t23813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46867_ok,t46868_ok,t46869_ok,t46870_ok,t46871_ok]
  decide +kernel
def t23812 : CertTree := (.dual 11 [(2,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e529221081a2108)] [])
theorem t23812_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,5,0,6,0,4] [] [] t23812 = true := by
  decide +kernel
def t23811 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t23811_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,6,0,4] [8] [] t23811 = true := by
  decide +kernel
def t23810 : CertTree := (.branch false t46862 [(2,t46863),(3,t46864),(5,t46865),(7,t46866)])
theorem t23810_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,6,8,4] [] [] t23810 = true := by
  dsimp only [t23810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46862_ok,t46863_ok,t46864_ok,t46865_ok,t46866_ok]
  decide +kernel
def t23809 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23809_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,8,6,0,4] [] [] t23809 = true := by
  decide +kernel
def t23808 : CertTree := (.branch false t46857 [(2,t46858),(3,t46859),(7,t46860),(9,t46861)])
theorem t23808_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,5,0,6,0,4] [] [] t23808 = true := by
  dsimp only [t23808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46857_ok,t46858_ok,t46859_ok,t46860_ok,t46861_ok]
  decide +kernel
def t23807 : CertTree := (.branch false t46852 [(2,t46853),(5,t46854),(7,t46855),(9,t46856)])
theorem t23807_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,5,0,6,0,4] [] [] t23807 = true := by
  dsimp only [t23807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46852_ok,t46853_ok,t46854_ok,t46855_ok,t46856_ok]
  decide +kernel
def t23806 : CertTree := (.branch false t46847 [(3,t46848),(5,t46849),(7,t46850),(9,t46851)])
theorem t23806_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,5,0,6,0,4] [] [] t23806 = true := by
  dsimp only [t23806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46847_ok,t46848_ok,t46849_ok,t46850_ok,t46851_ok]
  decide +kernel
def t23805 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t23805_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,6,0,4] [8] [] t23805 = true := by
  decide +kernel
def t23804 : CertTree := (.branch false t46842 [(2,t46843),(4,t46844),(5,t46845),(7,t46846)])
theorem t23804_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,0,6,8,4] [] [] t23804 = true := by
  dsimp only [t23804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46842_ok,t46843_ok,t46844_ok,t46845_ok,t46846_ok]
  decide +kernel
def t23803 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23803_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,8,6,0,4] [] [] t23803 = true := by
  decide +kernel
def t23802 : CertTree := (.branch false t46837 [(2,t46838),(4,t46839),(7,t46840),(9,t46841)])
theorem t23802_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,5,0,6,0,4] [] [] t23802 = true := by
  dsimp only [t23802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46837_ok,t46838_ok,t46839_ok,t46840_ok,t46841_ok]
  decide +kernel
def t23801 : CertTree := (.branch false t46832 [(2,t46833),(5,t46834),(7,t46835),(9,t46836)])
theorem t23801_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,5,0,6,0,4] [] [] t23801 = true := by
  dsimp only [t23801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46832_ok,t46833_ok,t46834_ok,t46835_ok,t46836_ok]
  decide +kernel
def t23800 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t23800_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,5,0,6,0,4] [] [] t23800 = true := by
  decide +kernel
def t23799 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t23799_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,0,6,0,4] [8] [] t23799 = true := by
  decide +kernel
def t11371 : CertTree := (.branch false t23817 [(2,t23818),(3,t23819),(4,t23820),(5,t23821),(7,t23822)])
theorem t11371_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,6,7,4] [] [] t11371 = true := by
  dsimp only [t11371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23817_ok,t23818_ok,t23819_ok,t23820_ok,t23821_ok,t23822_ok]
  decide +kernel
def t11370 : CertTree := (.dual 10000 [(227,p 0x2e5a922d4816a39344f34518828c2),(455,p 0x2e5a922d4816a39344d2c518828c2),(113,p 0x2e5a922d4816a39344d24418820c2),(455,p 0x2e5a922d4816a3933cd24418820c2)] [])
theorem t11370_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,7,6,0,4] [] [] t11370 = true := by
  decide +kernel
def t11369 : CertTree := (.branch false t23811 [(2,t23812),(3,t23813),(4,t23814),(7,t23815),(9,t23816)])
theorem t11369_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,5,0,6,0,4] [] [] t11369 = true := by
  dsimp only [t11369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23811_ok,t23812_ok,t23813_ok,t23814_ok,t23815_ok,t23816_ok]
  decide +kernel
def t11368 : CertTree := (.branch false t23805 [(2,t23806),(3,t23807),(5,t23808),(7,t23809),(9,t23810)])
theorem t11368_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,5,0,6,0,4] [] [] t11368 = true := by
  dsimp only [t11368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23805_ok,t23806_ok,t23807_ok,t23808_ok,t23809_ok,t23810_ok]
  decide +kernel
def t11367 : CertTree := (.branch false t23799 [(2,t23800),(4,t23801),(5,t23802),(7,t23803),(9,t23804)])
theorem t11367_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,5,0,6,0,4] [] [] t11367 = true := by
  dsimp only [t11367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23799_ok,t23800_ok,t23801_ok,t23802_ok,t23803_ok,t23804_ok]
  decide +kernel
def t11366 : CertTree := (.dual 11 [(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e52924c841c79a2108)] [])
theorem t11366_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,5,0,6,0,4] [] [] t11366 = true := by
  decide +kernel
def t11365 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t11365_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,6,0,4] [7] [] t11365 = true := by
  decide +kernel
def t4581 : CertTree := (.dual 10002 [(484,p 0x5d72d282689e68a41852082902),(161,p 0x5d72d282689a58a41842082102),(807,p 0x5d525282289a58841842082102),(645,p 0x1725291e6962108),(2419,p 0x5494a479a294a)] [])
theorem t4581_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,5,0,0,4] [] [] t4581 = true := by
  decide +kernel
def t4580 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t4580_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,5,0,0,4] [6] [] t4580 = true := by
  decide +kernel
def t4578 : CertTree := (.branch false t11365 [(2,t11366),(3,t11367),(4,t11368),(5,t11369),(7,t11370),(9,t11371)])
theorem t4578_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,6,0,4] [] [] t4578 = true := by
  dsimp only [t4578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11365_ok,t11366_ok,t11367_ok,t11368_ok,t11369_ok,t11370_ok,t11371_ok]
  decide +kernel
end Pure12L85
