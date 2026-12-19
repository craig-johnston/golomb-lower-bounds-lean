import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227706 : CertTree := (.conflictDup 2 4 7 10)
theorem t227706_ok : checkTreeNode 11 72 16 [4,1,12,11,3,7,9,15,2,6] [] [] t227706 = true := by
  decide +kernel
def t227705 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227705_ok : checkTreeNode 11 72 16 [4,1,12,11,3,7,9,0,2,6] [15] [] t227705 = true := by
  decide +kernel
def t224340 : CertTree := (.conflictDup 2 4 6 10)
theorem t224340_ok : checkTreeNode 11 72 15 [4,1,14,10,3,12,7,9,2,6] [] [] t224340 = true := by
  decide +kernel
def t224339 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224339_ok : checkTreeNode 11 72 15 [4,1,0,10,3,12,7,9,2,6] [14] [] t224339 = true := by
  decide +kernel
def t224338 : CertTree := (.branch false t227705 [(7,t227706)])
theorem t224338_ok : checkTreeNode 11 72 15 [4,1,12,11,3,7,9,0,2,6] [] [] t224338 = true := by
  dsimp only [t224338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227705_ok,t227706_ok]
  decide +kernel
def t224337 : CertTree := (.conflictDup 2 4 7 10)
theorem t224337_ok : checkTreeNode 11 72 15 [4,1,14,7,3,9,11,13,2,6] [] [] t224337 = true := by
  decide +kernel
def t224336 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224336_ok : checkTreeNode 11 72 15 [4,1,0,7,3,9,11,13,2,6] [14] [] t224336 = true := by
  decide +kernel
def t216595 : CertTree := (.branch false t224339 [(2,t224340)])
theorem t216595_ok : checkTreeNode 11 72 14 [4,1,0,10,3,12,7,9,2,6] [] [] t216595 = true := by
  dsimp only [t216595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224339_ok,t224340_ok]
  decide +kernel
def t216594 : CertTree := (.conflictDup 0 3 7 9)
theorem t216594_ok : checkTreeNode 11 72 14 [4,1,10,0,3,9,7,13,2,6] [] [] t216594 = true := by
  decide +kernel
def t216593 : CertTree := (.conflictDup 3 5 5 7)
theorem t216593_ok : checkTreeNode 11 72 14 [4,1,10,13,3,9,7,0,2,6] [] [] t216593 = true := by
  decide +kernel
def t216592 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t216592_ok : checkTreeNode 11 72 14 [4,1,10,0,3,9,7,0,2,6] [13] [] t216592 = true := by
  decide +kernel
def t216591 : CertTree := (.conflictDup 3 6 6 9)
theorem t216591_ok : checkTreeNode 11 72 14 [4,1,0,13,3,7,12,9,2,6] [] [] t216591 = true := by
  decide +kernel
def t216590 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t216590_ok : checkTreeNode 11 72 14 [4,1,13,0,3,7,12,9,2,6] [] [] t216590 = true := by
  decide +kernel
def t216589 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216589_ok : checkTreeNode 11 72 14 [4,1,0,0,3,7,12,9,2,6] [13] [] t216589 = true := by
  decide +kernel
def t216588 : CertTree := (.advance 3 5 t224338)
theorem t216588_ok : checkTreeNode 11 72 14 [4,1,12,11,3,7,9,0,2,6] [] [] t216588 = true := by
  dsimp only [t216588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224338_ok]
  decide +kernel
def t216587 : CertTree := (.conflictDup 4 7 7 10)
theorem t216587_ok : checkTreeNode 11 72 14 [4,1,0,9,3,7,11,13,2,6] [] [] t216587 = true := by
  decide +kernel
def t216586 : CertTree := (.conflictDup 0 3 5 7)
theorem t216586_ok : checkTreeNode 11 72 14 [4,1,13,9,3,7,11,0,2,6] [] [] t216586 = true := by
  decide +kernel
def t216585 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216585_ok : checkTreeNode 11 72 14 [4,1,0,9,3,7,11,0,2,6] [13] [] t216585 = true := by
  decide +kernel
def t216584 : CertTree := (.conflictDup 3 6 6 9)
theorem t216584_ok : checkTreeNode 11 72 14 [4,1,0,7,3,13,12,9,2,6] [] [] t216584 = true := by
  decide +kernel
def t216583 : CertTree := (.conflictDup 2 5 6 9)
theorem t216583_ok : checkTreeNode 11 72 14 [4,1,13,7,3,0,12,9,2,6] [] [] t216583 = true := by
  decide +kernel
def t216582 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216582_ok : checkTreeNode 11 72 14 [4,1,0,7,3,0,12,9,2,6] [13] [] t216582 = true := by
  decide +kernel
def t216581 : CertTree := (.branch false t224336 [(2,t224337)])
theorem t216581_ok : checkTreeNode 11 72 14 [4,1,0,7,3,9,11,13,2,6] [] [] t216581 = true := by
  dsimp only [t216581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224336_ok,t224337_ok]
  decide +kernel
def t216580 : CertTree := (.conflictDup 2 4 5 7)
theorem t216580_ok : checkTreeNode 11 72 14 [4,1,13,7,3,9,11,0,2,6] [] [] t216580 = true := by
  decide +kernel
def t216579 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216579_ok : checkTreeNode 11 72 14 [4,1,0,7,3,9,11,0,2,6] [13] [] t216579 = true := by
  decide +kernel
def t216578 : CertTree := (.conflictDup 5 7 7 10)
theorem t216578_ok : checkTreeNode 11 72 14 [4,1,0,8,3,13,6,10,2,7] [] [] t216578 = true := by
  decide +kernel
def t216577 : CertTree := (.conflictDup 1 5 6 10)
theorem t216577_ok : checkTreeNode 11 72 14 [4,1,13,8,3,0,6,10,2,7] [] [] t216577 = true := by
  decide +kernel
def t216576 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216576_ok : checkTreeNode 11 72 14 [4,1,0,8,3,0,6,10,2,7] [13] [] t216576 = true := by
  decide +kernel
def t200606 : CertTree := (.advance 3 5 t216595)
theorem t200606_ok : checkTreeNode 11 72 13 [4,1,0,10,3,12,7,9,2,6] [] [] t200606 = true := by
  dsimp only [t200606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216595_ok]
  decide +kernel
def t200605 : CertTree := (.conflictDup 0 3 7 10)
theorem t200605_ok : checkTreeNode 11 72 13 [4,1,12,10,3,0,7,9,2,6] [] [] t200605 = true := by
  decide +kernel
def t200604 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200604_ok : checkTreeNode 11 72 13 [4,1,0,10,3,0,7,9,2,6] [12] [] t200604 = true := by
  decide +kernel
def t200603 : CertTree := (.branch false t216592 [(3,t216593),(7,t216594)])
theorem t200603_ok : checkTreeNode 11 72 13 [4,1,10,0,3,9,7,0,2,6] [] [] t200603 = true := by
  dsimp only [t200603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216592_ok,t216593_ok,t216594_ok]
  decide +kernel
def t200602 : CertTree := (.conflictDup 5 7 7 10)
theorem t200602_ok : checkTreeNode 11 72 13 [4,1,9,0,3,12,7,11,2,6] [] [] t200602 = true := by
  decide +kernel
def t200601 : CertTree := (.conflictDup 0 4 6 10)
theorem t200601_ok : checkTreeNode 11 72 13 [4,1,9,12,3,0,7,11,2,6] [] [] t200601 = true := by
  decide +kernel
def t200600 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200600_ok : checkTreeNode 11 72 13 [4,1,9,0,3,0,7,11,2,6] [12] [] t200600 = true := by
  decide +kernel
def t200599 : CertTree := (.branch false t216589 [(2,t216590),(3,t216591)])
theorem t200599_ok : checkTreeNode 11 72 13 [4,1,0,0,3,7,12,9,2,6] [] [] t200599 = true := by
  dsimp only [t200599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216589_ok,t216590_ok,t216591_ok]
  decide +kernel
def t200598 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t200598_ok : checkTreeNode 11 72 13 [4,1,0,12,3,7,0,9,2,6] [] [] t200598 = true := by
  decide +kernel
def t200597 : CertTree := (.conflictDup 0 3 7 10)
theorem t200597_ok : checkTreeNode 11 72 13 [4,1,12,0,3,7,0,9,2,6] [] [] t200597 = true := by
  decide +kernel
def t200596 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t200596_ok : checkTreeNode 11 72 13 [4,1,0,0,3,7,0,9,2,6] [12] [] t200596 = true := by
  decide +kernel
def t200595 : CertTree := (.conflictDup 3 5 7 9)
theorem t200595_ok : checkTreeNode 11 72 13 [4,1,0,11,3,7,9,12,2,6] [] [] t200595 = true := by
  decide +kernel
def t200594 : CertTree := (.advance 1 3 t216588)
theorem t200594_ok : checkTreeNode 11 72 13 [4,1,12,11,3,7,9,0,2,6] [] [] t200594 = true := by
  dsimp only [t200594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216588_ok]
  decide +kernel
def t200593 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200593_ok : checkTreeNode 11 72 13 [4,1,0,11,3,7,9,0,2,6] [12] [] t200593 = true := by
  decide +kernel
def t200592 : CertTree := (.branch false t216585 [(2,t216586),(7,t216587)])
theorem t200592_ok : checkTreeNode 11 72 13 [4,1,0,9,3,7,11,0,2,6] [] [] t200592 = true := by
  dsimp only [t200592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216585_ok,t216586_ok,t216587_ok]
  decide +kernel
def t200591 : CertTree := (.branch false t216582 [(2,t216583),(5,t216584)])
theorem t200591_ok : checkTreeNode 11 72 13 [4,1,0,7,3,0,12,9,2,6] [] [] t200591 = true := by
  dsimp only [t200591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216582_ok,t216583_ok,t216584_ok]
  decide +kernel
def t200590 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t200590_ok : checkTreeNode 11 72 13 [4,1,0,7,3,12,0,9,2,6] [] [] t200590 = true := by
  decide +kernel
def t200589 : CertTree := (.conflictDup 0 3 7 10)
theorem t200589_ok : checkTreeNode 11 72 13 [4,1,12,7,3,0,0,9,2,6] [] [] t200589 = true := by
  decide +kernel
def t200588 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t200588_ok : checkTreeNode 11 72 13 [4,1,0,7,3,0,0,9,2,6] [12] [] t200588 = true := by
  decide +kernel
def t200587 : CertTree := (.conflictDup 3 6 6 9)
theorem t200587_ok : checkTreeNode 11 72 13 [4,1,0,7,3,12,9,11,2,6] [] [] t200587 = true := by
  decide +kernel
def t200586 : CertTree := (.conflictDup 2 4 7 10)
theorem t200586_ok : checkTreeNode 11 72 13 [4,1,12,7,3,0,9,11,2,6] [] [] t200586 = true := by
  decide +kernel
def t200585 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200585_ok : checkTreeNode 11 72 13 [4,1,0,7,3,0,9,11,2,6] [12] [] t200585 = true := by
  decide +kernel
def t200584 : CertTree := (.conflictDup 5 7 7 10)
theorem t200584_ok : checkTreeNode 11 72 13 [4,1,0,7,3,11,9,12,2,6] [] [] t200584 = true := by
  decide +kernel
def t200583 : CertTree := (.conflictDup 1 4 5 7)
theorem t200583_ok : checkTreeNode 11 72 13 [4,1,12,7,3,11,9,0,2,6] [] [] t200583 = true := by
  decide +kernel
def t200582 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200582_ok : checkTreeNode 11 72 13 [4,1,0,7,3,11,9,0,2,6] [12] [] t200582 = true := by
  decide +kernel
def t200581 : CertTree := (.branch false t216579 [(2,t216580),(7,t216581)])
theorem t200581_ok : checkTreeNode 11 72 13 [4,1,0,7,3,9,11,0,2,6] [] [] t200581 = true := by
  dsimp only [t200581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216579_ok,t216580_ok,t216581_ok]
  decide +kernel
def t200580 : CertTree := (.conflictDup 3 6 7 10)
theorem t200580_ok : checkTreeNode 11 72 13 [4,1,0,10,3,8,6,12,2,7] [] [] t200580 = true := by
  decide +kernel
def t200579 : CertTree := (.conflictDup 0 3 4 7)
theorem t200579_ok : checkTreeNode 11 72 13 [4,1,12,10,3,8,6,0,2,7] [] [] t200579 = true := by
  decide +kernel
def t200578 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200578_ok : checkTreeNode 11 72 13 [4,1,0,10,3,8,6,0,2,7] [12] [] t200578 = true := by
  decide +kernel
def t200577 : CertTree := (.branch false t216576 [(2,t216577),(5,t216578)])
theorem t200577_ok : checkTreeNode 11 72 13 [4,1,0,8,3,0,6,10,2,7] [] [] t200577 = true := by
  dsimp only [t200577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216576_ok,t216577_ok,t216578_ok]
  decide +kernel
def t200576 : CertTree := (.conflictDup 3 6 7 10)
theorem t200576_ok : checkTreeNode 11 72 13 [4,1,0,8,3,10,6,12,2,7] [] [] t200576 = true := by
  decide +kernel
def t200575 : CertTree := (.conflictDup 1 3 4 6)
theorem t200575_ok : checkTreeNode 11 72 13 [4,1,12,8,3,10,6,0,2,7] [] [] t200575 = true := by
  decide +kernel
def t200574 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200574_ok : checkTreeNode 11 72 13 [4,1,0,8,3,10,6,0,2,7] [12] [] t200574 = true := by
  decide +kernel
def t173811 : CertTree := (.branch false t200604 [(2,t200605),(5,t200606)])
theorem t173811_ok : checkTreeNode 11 72 12 [4,1,0,10,3,0,7,9,2,6] [] [] t173811 = true := by
  dsimp only [t173811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200604_ok,t200605_ok,t200606_ok]
  decide +kernel
def t173810 : CertTree := (.conflictDup 4 7 7 10)
theorem t173810_ok : checkTreeNode 11 72 12 [4,1,0,10,3,9,7,11,2,6] [] [] t173810 = true := by
  decide +kernel
def t173809 : CertTree := (.conflictDup 0 3 5 7)
theorem t173809_ok : checkTreeNode 11 72 12 [4,1,11,10,3,9,7,0,2,6] [] [] t173809 = true := by
  decide +kernel
def t173808 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173808_ok : checkTreeNode 11 72 12 [4,1,0,10,3,9,7,0,2,6] [11] [] t173808 = true := by
  decide +kernel
def t173807 : CertTree := (.advance 4 6 t200603)
theorem t173807_ok : checkTreeNode 11 72 12 [4,1,10,0,3,9,7,0,2,6] [] [] t173807 = true := by
  dsimp only [t173807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200603_ok]
  decide +kernel
def t173806 : CertTree := (.conflictDup 4 6 7 9)
theorem t173806_ok : checkTreeNode 11 72 12 [4,1,0,9,3,10,7,11,2,6] [] [] t173806 = true := by
  decide +kernel
def t173805 : CertTree := (.conflictDup 2 4 4 7)
theorem t173805_ok : checkTreeNode 11 72 12 [4,1,11,9,3,10,7,0,2,6] [] [] t173805 = true := by
  decide +kernel
def t173804 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173804_ok : checkTreeNode 11 72 12 [4,1,0,9,3,10,7,0,2,6] [11] [] t173804 = true := by
  decide +kernel
def t173803 : CertTree := (.branch false t200600 [(3,t200601),(5,t200602)])
theorem t173803_ok : checkTreeNode 11 72 12 [4,1,9,0,3,0,7,11,2,6] [] [] t173803 = true := by
  dsimp only [t173803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200600_ok,t200601_ok,t200602_ok]
  decide +kernel
def t173802 : CertTree := (.conflictDup 0 3 4 6)
theorem t173802_ok : checkTreeNode 11 72 12 [4,1,9,0,3,11,7,0,2,6] [] [] t173802 = true := by
  decide +kernel
def t173801 : CertTree := (.conflictDup 0 3 3 5)
theorem t173801_ok : checkTreeNode 11 72 12 [4,1,9,11,3,0,7,0,2,6] [] [] t173801 = true := by
  decide +kernel
def t173800 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173800_ok : checkTreeNode 11 72 12 [4,1,9,0,3,0,7,0,2,6] [11] [] t173800 = true := by
  decide +kernel
def t173799 : CertTree := (.branch false t200596 [(2,t200597),(3,t200598),(6,t200599)])
theorem t173799_ok : checkTreeNode 11 72 12 [4,1,0,0,3,7,0,9,2,6] [] [] t173799 = true := by
  dsimp only [t173799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200596_ok,t200597_ok,t200598_ok,t200599_ok]
  decide +kernel
def t173798 : CertTree := (.conflictDup 4 7 7 10)
theorem t173798_ok : checkTreeNode 11 72 12 [4,1,0,0,3,7,9,11,2,6] [] [] t173798 = true := by
  decide +kernel
def t173797 : CertTree := (.branch false t200593 [(2,t200594),(7,t200595)])
theorem t173797_ok : checkTreeNode 11 72 12 [4,1,0,11,3,7,9,0,2,6] [] [] t173797 = true := by
  dsimp only [t173797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200593_ok,t200594_ok,t200595_ok]
  decide +kernel
def t173796 : CertTree := (.conflictDup 0 3 5 7)
theorem t173796_ok : checkTreeNode 11 72 12 [4,1,11,0,3,7,9,0,2,6] [] [] t173796 = true := by
  decide +kernel
def t173795 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t173795_ok : checkTreeNode 11 72 12 [4,1,0,0,3,7,9,0,2,6] [11] [] t173795 = true := by
  decide +kernel
def t173794 : CertTree := (.conflictDup 3 6 7 10)
theorem t173794_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,0,11,2,6] [] [] t173794 = true := by
  decide +kernel
def t173793 : CertTree := (.advance 3 5 t200592)
theorem t173793_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,11,0,2,6] [] [] t173793 = true := by
  dsimp only [t173793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200592_ok]
  decide +kernel
def t173792 : CertTree := (.conflictDup 1 3 3 5)
theorem t173792_ok : checkTreeNode 11 72 12 [4,1,11,9,3,7,0,0,2,6] [] [] t173792 = true := by
  decide +kernel
def t173791 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173791_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,0,0,2,6] [11] [] t173791 = true := by
  decide +kernel
def t173790 : CertTree := (.branch false t200588 [(2,t200589),(5,t200590),(6,t200591)])
theorem t173790_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,0,9,2,6] [] [] t173790 = true := by
  dsimp only [t173790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200588_ok,t200589_ok,t200590_ok,t200591_ok]
  decide +kernel
def t173789 : CertTree := (.branch false t200585 [(2,t200586),(5,t200587)])
theorem t173789_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,9,11,2,6] [] [] t173789 = true := by
  dsimp only [t173789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200585_ok,t200586_ok,t200587_ok]
  decide +kernel
def t173788 : CertTree := (.branch false t200582 [(2,t200583),(7,t200584)])
theorem t173788_ok : checkTreeNode 11 72 12 [4,1,0,7,3,11,9,0,2,6] [] [] t173788 = true := by
  dsimp only [t173788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200582_ok,t200583_ok,t200584_ok]
  decide +kernel
def t173787 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t173787_ok : checkTreeNode 11 72 12 [4,1,11,7,3,0,9,0,2,6] [] [] t173787 = true := by
  decide +kernel
def t173786 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t173786_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,9,0,2,6] [11] [] t173786 = true := by
  decide +kernel
def t173785 : CertTree := (.conflictDup 3 6 7 10)
theorem t173785_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,0,11,2,6] [] [] t173785 = true := by
  decide +kernel
def t173784 : CertTree := (.advance 4 6 t200581)
theorem t173784_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,11,0,2,6] [] [] t173784 = true := by
  dsimp only [t173784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200581_ok]
  decide +kernel
def t173783 : CertTree := (.conflictDup 1 3 4 6)
theorem t173783_ok : checkTreeNode 11 72 12 [4,1,11,7,3,9,0,0,2,6] [] [] t173783 = true := by
  decide +kernel
def t173782 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173782_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,0,0,2,6] [11] [] t173782 = true := by
  decide +kernel
def t173781 : CertTree := (.branch false t200578 [(2,t200579),(7,t200580)])
theorem t173781_ok : checkTreeNode 11 72 12 [4,1,0,10,3,8,6,0,2,7] [] [] t173781 = true := by
  dsimp only [t173781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200578_ok,t200579_ok,t200580_ok]
  decide +kernel
def t173780 : CertTree := (.advance 7 9 t200577)
theorem t173780_ok : checkTreeNode 11 72 12 [4,1,0,8,3,0,6,10,2,7] [] [] t173780 = true := by
  dsimp only [t173780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200577_ok]
  decide +kernel
def t173779 : CertTree := (.branch false t200574 [(2,t200575),(7,t200576)])
theorem t173779_ok : checkTreeNode 11 72 12 [4,1,0,8,3,10,6,0,2,7] [] [] t173779 = true := by
  dsimp only [t173779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200574_ok,t200575_ok,t200576_ok]
  decide +kernel
def t139119 : CertTree := (.conflictDup 5 7 7 9)
theorem t139119_ok : checkTreeNode 11 72 11 [5,1,0,0,3,8,4,10,2,7] [] [] t139119 = true := by
  decide +kernel
def t139118 : CertTree := (.dual 9997 [(714,p 0x15290714830a41442083c718830c2),(715,p 0x4210)] [])
theorem t139118_ok : checkTreeNode 11 72 11 [5,1,0,10,3,8,4,0,2,7] [] [] t139118 = true := by
  decide +kernel
def t139117 : CertTree := (.conflictDup 1 3 4 6)
theorem t139117_ok : checkTreeNode 11 72 11 [5,1,10,0,3,8,4,0,2,7] [] [] t139117 = true := by
  decide +kernel
def t139116 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139116_ok : checkTreeNode 11 72 11 [5,1,0,0,3,8,4,0,2,7] [10] [] t139116 = true := by
  decide +kernel
def t139115 : CertTree := (.conflictDup 5 7 7 10)
theorem t139115_ok : checkTreeNode 11 72 11 [4,1,0,0,3,10,7,9,2,6] [] [] t139115 = true := by
  decide +kernel
def t139114 : CertTree := (.advance 7 9 t173811)
theorem t139114_ok : checkTreeNode 11 72 11 [4,1,0,10,3,0,7,9,2,6] [] [] t139114 = true := by
  dsimp only [t139114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173811_ok]
  decide +kernel
def t139113 : CertTree := (.conflictDup 1 3 7 9)
theorem t139113_ok : checkTreeNode 11 72 11 [4,1,10,0,3,0,7,9,2,6] [] [] t139113 = true := by
  decide +kernel
def t139112 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139112_ok : checkTreeNode 11 72 11 [4,1,0,0,3,0,7,9,2,6] [10] [] t139112 = true := by
  decide +kernel
def t139111 : CertTree := (.conflictDup 4 6 7 9)
theorem t139111_ok : checkTreeNode 11 72 11 [4,1,0,0,3,9,7,10,2,6] [] [] t139111 = true := by
  decide +kernel
def t139110 : CertTree := (.branch false t173808 [(2,t173809),(7,t173810)])
theorem t139110_ok : checkTreeNode 11 72 11 [4,1,0,10,3,9,7,0,2,6] [] [] t139110 = true := by
  dsimp only [t139110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173808_ok,t173809_ok,t173810_ok]
  decide +kernel
def t139109 : CertTree := (.advance 1 3 t173807)
theorem t139109_ok : checkTreeNode 11 72 11 [4,1,10,0,3,9,7,0,2,6] [] [] t139109 = true := by
  dsimp only [t139109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173807_ok]
  decide +kernel
def t139108 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139108_ok : checkTreeNode 11 72 11 [4,1,0,0,3,9,7,0,2,6] [10] [] t139108 = true := by
  decide +kernel
def t139107 : CertTree := (.conflictDup 3 5 7 9)
theorem t139107_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,7,10,2,6] [] [] t139107 = true := by
  decide +kernel
def t139106 : CertTree := (.branch false t173804 [(2,t173805),(7,t173806)])
theorem t139106_ok : checkTreeNode 11 72 11 [4,1,0,9,3,10,7,0,2,6] [] [] t139106 = true := by
  dsimp only [t139106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173804_ok,t173805_ok,t173806_ok]
  decide +kernel
def t139105 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t139105_ok : checkTreeNode 11 72 11 [4,1,10,9,3,0,7,0,2,6] [] [] t139105 = true := by
  decide +kernel
def t139104 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139104_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,7,0,2,6] [10] [] t139104 = true := by
  decide +kernel
def t139103 : CertTree := (.branch false t173800 [(3,t173801),(5,t173802),(7,t173803)])
theorem t139103_ok : checkTreeNode 11 72 11 [4,1,9,0,3,0,7,0,2,6] [] [] t139103 = true := by
  dsimp only [t139103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173800_ok,t173801_ok,t173802_ok,t173803_ok]
  decide +kernel
def t139102 : CertTree := (.advance 7 9 t173799)
theorem t139102_ok : checkTreeNode 11 72 11 [4,1,0,0,3,7,0,9,2,6] [] [] t139102 = true := by
  dsimp only [t139102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173799_ok]
  decide +kernel
def t139101 : CertTree := (.branch false t173795 [(2,t173796),(3,t173797),(7,t173798)])
theorem t139101_ok : checkTreeNode 11 72 11 [4,1,0,0,3,7,9,0,2,6] [] [] t139101 = true := by
  dsimp only [t139101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173795_ok,t173796_ok,t173797_ok,t173798_ok]
  decide +kernel
def t139100 : CertTree := (.branch false t173791 [(2,t173792),(6,t173793),(7,t173794)])
theorem t139100_ok : checkTreeNode 11 72 11 [4,1,0,9,3,7,0,0,2,6] [] [] t139100 = true := by
  dsimp only [t139100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173791_ok,t173792_ok,t173793_ok,t173794_ok]
  decide +kernel
def t139099 : CertTree := (.advance 7 9 t173790)
theorem t139099_ok : checkTreeNode 11 72 11 [4,1,0,7,3,0,0,9,2,6] [] [] t139099 = true := by
  dsimp only [t139099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173790_ok]
  decide +kernel
def t139098 : CertTree := (.branch false t173786 [(2,t173787),(5,t173788),(7,t173789)])
theorem t139098_ok : checkTreeNode 11 72 11 [4,1,0,7,3,0,9,0,2,6] [] [] t139098 = true := by
  dsimp only [t139098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173786_ok,t173787_ok,t173788_ok,t173789_ok]
  decide +kernel
def t139097 : CertTree := (.branch false t173782 [(2,t173783),(6,t173784),(7,t173785)])
theorem t139097_ok : checkTreeNode 11 72 11 [4,1,0,7,3,9,0,0,2,6] [] [] t139097 = true := by
  dsimp only [t139097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173782_ok,t173783_ok,t173784_ok,t173785_ok]
  decide +kernel
def t139096 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t139096_ok : checkTreeNode 11 72 11 [4,1,0,0,3,8,6,10,2,7] [] [] t139096 = true := by
  decide +kernel
def t139095 : CertTree := (.advance 4 6 t173781)
theorem t139095_ok : checkTreeNode 11 72 11 [4,1,0,10,3,8,6,0,2,7] [] [] t139095 = true := by
  dsimp only [t139095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173781_ok]
  decide +kernel
def t139094 : CertTree := (.conflictDup 1 3 4 6)
theorem t139094_ok : checkTreeNode 11 72 11 [4,1,10,0,3,8,6,0,2,7] [] [] t139094 = true := by
  decide +kernel
def t139093 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139093_ok : checkTreeNode 11 72 11 [4,1,0,0,3,8,6,0,2,7] [10] [] t139093 = true := by
  decide +kernel
def t139092 : CertTree := (.advance 3 5 t173780)
theorem t139092_ok : checkTreeNode 11 72 11 [4,1,0,8,3,0,6,10,2,7] [] [] t139092 = true := by
  dsimp only [t139092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173780_ok]
  decide +kernel
def t139091 : CertTree := (.advance 3 5 t173779)
theorem t139091_ok : checkTreeNode 11 72 11 [4,1,0,8,3,10,6,0,2,7] [] [] t139091 = true := by
  dsimp only [t139091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173779_ok]
  decide +kernel
def t139090 : CertTree := (.conflictDup 1 3 3 5)
theorem t139090_ok : checkTreeNode 11 72 11 [4,1,10,8,3,0,6,0,2,7] [] [] t139090 = true := by
  decide +kernel
def t139089 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139089_ok : checkTreeNode 11 72 11 [4,1,0,8,3,0,6,0,2,7] [10] [] t139089 = true := by
  decide +kernel
def t139088 : CertTree := (.conflictDup 0 3 7 9)
theorem t139088_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,6,10,2,9] [] [] t139088 = true := by
  decide +kernel
def t139087 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t139087_ok : checkTreeNode 11 72 11 [4,1,7,0,3,10,6,0,2,9] [] [] t139087 = true := by
  decide +kernel
def t139086 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t139086_ok : checkTreeNode 11 72 11 [4,1,7,10,3,0,6,0,2,9] [] [] t139086 = true := by
  decide +kernel
def t139085 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t139085_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,6,0,2,9] [10] [] t139085 = true := by
  decide +kernel
def t100164 : CertTree := (.branch false t139116 [(2,t139117),(3,t139118),(7,t139119)])
theorem t100164_ok : checkTreeNode 11 72 10 [5,1,0,0,3,8,4,0,2,7] [] [] t100164 = true := by
  dsimp only [t100164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139116_ok,t139117_ok,t139118_ok,t139119_ok]
  decide +kernel
def t100163 : CertTree := (.branch false t139112 [(2,t139113),(3,t139114),(5,t139115)])
theorem t100163_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,7,9,2,6] [] [] t100163 = true := by
  dsimp only [t100163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139112_ok,t139113_ok,t139114_ok,t139115_ok]
  decide +kernel
def t100162 : CertTree := (.branch false t139108 [(2,t139109),(3,t139110),(7,t139111)])
theorem t100162_ok : checkTreeNode 11 72 10 [4,1,0,0,3,9,7,0,2,6] [] [] t100162 = true := by
  dsimp only [t100162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139108_ok,t139109_ok,t139110_ok,t139111_ok]
  decide +kernel
def t100161 : CertTree := (.branch false t139104 [(2,t139105),(5,t139106),(7,t139107)])
theorem t100161_ok : checkTreeNode 11 72 10 [4,1,0,9,3,0,7,0,2,6] [] [] t100161 = true := by
  dsimp only [t100161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139104_ok,t139105_ok,t139106_ok,t139107_ok]
  decide +kernel
def t100160 : CertTree := (.advance 1 3 t139103)
theorem t100160_ok : checkTreeNode 11 72 10 [4,1,9,0,3,0,7,0,2,6] [] [] t100160 = true := by
  dsimp only [t100160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139103_ok]
  decide +kernel
def t100159 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100159_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,7,0,2,6] [9] [] t100159 = true := by
  decide +kernel
def t100158 : CertTree := (.advance 4 6 t139102)
theorem t100158_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,0,9,2,6] [] [] t100158 = true := by
  dsimp only [t100158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139102_ok]
  decide +kernel
def t100157 : CertTree := (.advance 4 6 t139101)
theorem t100157_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,9,0,2,6] [] [] t100157 = true := by
  dsimp only [t100157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139101_ok]
  decide +kernel
def t100156 : CertTree := (.advance 4 6 t139100)
theorem t100156_ok : checkTreeNode 11 72 10 [4,1,0,9,3,7,0,0,2,6] [] [] t100156 = true := by
  dsimp only [t100156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139100_ok]
  decide +kernel
def t100155 : CertTree := (.conflictDup 1 3 4 6)
theorem t100155_ok : checkTreeNode 11 72 10 [4,1,9,0,3,7,0,0,2,6] [] [] t100155 = true := by
  decide +kernel
def t100154 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100154_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,0,0,2,6] [9] [] t100154 = true := by
  decide +kernel
def t100153 : CertTree := (.advance 3 5 t139099)
theorem t100153_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,0,9,2,6] [] [] t100153 = true := by
  dsimp only [t100153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139099_ok]
  decide +kernel
def t100152 : CertTree := (.advance 3 5 t139098)
theorem t100152_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,9,0,2,6] [] [] t100152 = true := by
  dsimp only [t100152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139098_ok]
  decide +kernel
def t100151 : CertTree := (.advance 3 5 t139097)
theorem t100151_ok : checkTreeNode 11 72 10 [4,1,0,7,3,9,0,0,2,6] [] [] t100151 = true := by
  dsimp only [t100151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139097_ok]
  decide +kernel
def t100150 : CertTree := (.conflictDup 1 3 3 5)
theorem t100150_ok : checkTreeNode 11 72 10 [4,1,9,7,3,0,0,0,2,6] [] [] t100150 = true := by
  decide +kernel
def t100149 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100149_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,0,0,2,6] [9] [] t100149 = true := by
  decide +kernel
def t100148 : CertTree := (.branch false t139093 [(2,t139094),(3,t139095),(7,t139096)])
theorem t100148_ok : checkTreeNode 11 72 10 [4,1,0,0,3,8,6,0,2,7] [] [] t100148 = true := by
  dsimp only [t100148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139093_ok,t139094_ok,t139095_ok,t139096_ok]
  decide +kernel
def t100147 : CertTree := (.branch false t139089 [(2,t139090),(5,t139091),(7,t139092)])
theorem t100147_ok : checkTreeNode 11 72 10 [4,1,0,8,3,0,6,0,2,7] [] [] t100147 = true := by
  dsimp only [t100147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139089_ok,t139090_ok,t139091_ok,t139092_ok]
  decide +kernel
def t100146 : CertTree := (.branch false t139085 [(3,t139086),(5,t139087),(7,t139088)])
theorem t100146_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,6,0,2,9] [] [] t100146 = true := by
  dsimp only [t100146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139085_ok,t139086_ok,t139087_ok,t139088_ok]
  decide +kernel
def t100145 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t100145_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,6,9,2,0] [] [] t100145 = true := by
  decide +kernel
def t100144 : CertTree := (.conflictDup 0 3 4 6)
theorem t100144_ok : checkTreeNode 11 72 10 [4,1,7,0,3,9,6,0,2,0] [] [] t100144 = true := by
  decide +kernel
def t100143 : CertTree := (.conflictDup 0 3 3 5)
theorem t100143_ok : checkTreeNode 11 72 10 [4,1,7,9,3,0,6,0,2,0] [] [] t100143 = true := by
  decide +kernel
def t100142 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t100142_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,6,0,2,0] [9] [] t100142 = true := by
  decide +kernel
def t61790 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t61790_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,4,8,2,7] [] [] t61790 = true := by
  decide +kernel
def t61789 : CertTree := (.advance 8 10 t100164)
theorem t61789_ok : checkTreeNode 11 72 9 [5,1,0,0,3,8,4,0,2,7] [] [] t61789 = true := by
  dsimp only [t61789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100164_ok]
  decide +kernel
def t61788 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t61788_ok : checkTreeNode 11 72 9 [5,1,0,8,3,0,4,0,2,7] [] [] t61788 = true := by
  decide +kernel
def t61787 : CertTree := (.conflictDup 1 3 8 10)
theorem t61787_ok : checkTreeNode 11 72 9 [5,1,8,0,3,0,4,0,2,7] [] [] t61787 = true := by
  decide +kernel
def t61786 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61786_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,4,0,2,7] [8] [] t61786 = true := by
  decide +kernel
def t61785 : CertTree := (.branch false t100159 [(2,t100160),(3,t100161),(5,t100162),(7,t100163)])
theorem t61785_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,7,0,2,6] [] [] t61785 = true := by
  dsimp only [t61785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100159_ok,t100160_ok,t100161_ok,t100162_ok,t100163_ok]
  decide +kernel
def t61784 : CertTree := (.branch false t100154 [(2,t100155),(3,t100156),(6,t100157),(7,t100158)])
theorem t61784_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,0,0,2,6] [] [] t61784 = true := by
  dsimp only [t61784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100154_ok,t100155_ok,t100156_ok,t100157_ok,t100158_ok]
  decide +kernel
def t61783 : CertTree := (.branch false t100149 [(2,t100150),(5,t100151),(6,t100152),(7,t100153)])
theorem t61783_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,0,0,2,6] [] [] t61783 = true := by
  dsimp only [t61783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100149_ok,t100150_ok,t100151_ok,t100152_ok,t100153_ok]
  decide +kernel
def t61782 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t61782_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,6,8,2,7] [] [] t61782 = true := by
  decide +kernel
def t61781 : CertTree := (.advance 8 10 t100148)
theorem t61781_ok : checkTreeNode 11 72 9 [4,1,0,0,3,8,6,0,2,7] [] [] t61781 = true := by
  dsimp only [t61781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100148_ok]
  decide +kernel
def t61780 : CertTree := (.advance 8 10 t100147)
theorem t61780_ok : checkTreeNode 11 72 9 [4,1,0,8,3,0,6,0,2,7] [] [] t61780 = true := by
  dsimp only [t61780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100147_ok]
  decide +kernel
def t61779 : CertTree := (.conflictDup 1 3 8 10)
theorem t61779_ok : checkTreeNode 11 72 9 [4,1,8,0,3,0,6,0,2,7] [] [] t61779 = true := by
  decide +kernel
def t61778 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61778_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,6,0,2,7] [8] [] t61778 = true := by
  decide +kernel
def t61777 : CertTree := (.conflictDup 4 6 8 10)
theorem t61777_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,6,0,2,8] [] [] t61777 = true := by
  decide +kernel
def t61776 : CertTree := (.conflictDup 4 6 7 9)
theorem t61776_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,6,8,2,0] [] [] t61776 = true := by
  decide +kernel
def t61775 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61775_ok : checkTreeNode 11 72 9 [4,1,0,8,3,7,6,0,2,0] [] [] t61775 = true := by
  decide +kernel
def t61774 : CertTree := (.conflictDup 0 3 5 7)
theorem t61774_ok : checkTreeNode 11 72 9 [4,1,8,0,3,7,6,0,2,0] [] [] t61774 = true := by
  decide +kernel
def t61773 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61773_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,6,0,2,0] [8] [] t61773 = true := by
  decide +kernel
def t61772 : CertTree := (.branch false t100142 [(3,t100143),(5,t100144),(7,t100145),(9,t100146)])
theorem t61772_ok : checkTreeNode 11 72 9 [4,1,7,0,3,0,6,0,2,0] [] [] t61772 = true := by
  dsimp only [t61772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100142_ok,t100143_ok,t100144_ok,t100145_ok,t100146_ok]
  decide +kernel
def t31554 : CertTree := (.branch false t61786 [(2,t61787),(3,t61788),(5,t61789),(7,t61790)])
theorem t31554_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,4,0,2,7] [] [] t31554 = true := by
  dsimp only [t31554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61786_ok,t61787_ok,t61788_ok,t61789_ok,t61790_ok]
  decide +kernel
def t31553 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31553_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,4,7,2,0] [] [] t31553 = true := by
  decide +kernel
def t31552 : CertTree := (.dual 9999 [(714,p 0x1529492a520e290612828f34618828c2),(238,p 0x54a524a92838b1c318818c2),(477,p 0x15294912840b1c318818c2)] [])
theorem t31552_ok : checkTreeNode 11 72 8 [5,1,0,0,3,7,4,0,2,0] [] [] t31552 = true := by
  decide +kernel
def t31551 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e4c731439882c518828c2),(556,p 0xa94a489420318c),(555,p 0x54a524318c)] [])
theorem t31551_ok : checkTreeNode 11 72 8 [5,1,0,7,3,0,4,0,2,0] [] [] t31551 = true := by
  decide +kernel
def t31550 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t31550_ok : checkTreeNode 11 72 8 [5,1,7,0,3,0,4,0,2,0] [] [] t31550 = true := by
  decide +kernel
def t31549 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31549_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,4,0,2,0] [7] [] t31549 = true := by
  decide +kernel
def t31548 : CertTree := (.dual 5 [(1,p 0x2668c628b1c318818c2),(1,p 0xf34631458e18c4),(1,p 0x3c63182108)] [])
theorem t31548_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,7,2,6] [] [] t31548 = true := by
  decide +kernel
def t31547 : CertTree := (.advance 8 10 t61785)
theorem t31547_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,7,0,2,6] [] [] t31547 = true := by
  dsimp only [t31547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61785_ok]
  decide +kernel
def t31546 : CertTree := (.advance 8 10 t61784)
theorem t31546_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,0,0,2,6] [] [] t31546 = true := by
  dsimp only [t31546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61784_ok]
  decide +kernel
def t31545 : CertTree := (.advance 8 10 t61783)
theorem t31545_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,0,0,2,6] [] [] t31545 = true := by
  dsimp only [t31545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61783_ok]
  decide +kernel
def t31544 : CertTree := (.conflictDup 1 3 8 10)
theorem t31544_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,0,0,2,6] [] [] t31544 = true := by
  decide +kernel
def t31543 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t31543_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,0,2,6] [7] [] t31543 = true := by
  decide +kernel
def t31542 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t31542_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,6,2,7] [] [] t31542 = true := by
  decide +kernel
def t31541 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t31541_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,7,6,2,0] [] [] t31541 = true := by
  decide +kernel
def t31540 : CertTree := (.dual 10002 [(213,p 0x15294914a41528e612728f34618828c2),(851,p 0x15294914a4131ce60e728b1c318818c2),(2553,p 0xa94a48739c58e18c4),(638,p 0xa94a48739c2108)] [])
theorem t31540_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,0,6,2,0] [] [] t31540 = true := by
  decide +kernel
def t31539 : CertTree := (.dual 10001 [(114,p 0x15294914a4154c931439882c518828c2),(795,p 0x15294914a41544731431882c518828c2),(909,p 0x2a52923cd18c50e18c4),(2273,p 0x1529491e318c)] [])
theorem t31539_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,0,6,2,0] [] [] t31539 = true := by
  decide +kernel
def t31538 : CertTree := (.conflictDup 1 3 7 9)
theorem t31538_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,0,6,2,0] [] [] t31538 = true := by
  decide +kernel
def t31537 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t31537_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,6,2,0] [7] [] t31537 = true := by
  decide +kernel
def t31536 : CertTree := (.branch false t61778 [(2,t61779),(3,t61780),(5,t61781),(7,t61782)])
theorem t31536_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,6,0,2,7] [] [] t31536 = true := by
  dsimp only [t31536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61778_ok,t61779_ok,t61780_ok,t61781_ok,t61782_ok]
  decide +kernel
def t31535 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t31535_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,6,7,2,0] [] [] t31535 = true := by
  decide +kernel
def t31534 : CertTree := (.branch false t61773 [(2,t61774),(3,t61775),(7,t61776),(9,t61777)])
theorem t31534_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,6,0,2,0] [] [] t31534 = true := by
  dsimp only [t31534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61773_ok,t61774_ok,t61775_ok,t61776_ok,t61777_ok]
  decide +kernel
def t31533 : CertTree := (.dual 10000 [(741,p 0x1529492a520e4c931439882c518828c2),(370,p 0x1529492a520e44731439882c518828c2)] [])
theorem t31533_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,6,0,2,0] [] [] t31533 = true := by
  decide +kernel
def t31532 : CertTree := (.advance 1 3 t61772)
theorem t31532_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,6,0,2,0] [] [] t31532 = true := by
  dsimp only [t31532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61772_ok]
  decide +kernel
def t31531 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31531_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,6,0,2,0] [7] [] t31531 = true := by
  decide +kernel
def t31530 : CertTree := (.conflictDup 4 6 8 10)
theorem t31530_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,0,2,7] [] [] t31530 = true := by
  decide +kernel
def t31529 : CertTree := (.conflictDup 4 6 7 9)
theorem t31529_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,7,2,0] [] [] t31529 = true := by
  decide +kernel
def t31528 : CertTree := (.dual 9999 [(714,p 0x1529492a520e290612828f34618828c2),(238,p 0x54a524a92838b1c318818c2),(477,p 0x15294912840b1c318818c2)] [])
theorem t31528_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,7,0,2,0] [] [] t31528 = true := by
  decide +kernel
def t31527 : CertTree := (.dual 10000 [(909,p 0x1529492aa92730739439c834618828c2),(1364,p 0x1529492639ce),(454,p 0x54a52439ce)] [])
theorem t31527_ok : checkTreeNode 11 72 8 [4,1,0,7,3,6,0,0,2,0] [] [] t31527 = true := by
  decide +kernel
def t31526 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t31526_ok : checkTreeNode 11 72 8 [4,1,7,0,3,6,0,0,2,0] [] [] t31526 = true := by
  decide +kernel
def t31525 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t31525_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,0,2,0] [7] [] t31525 = true := by
  decide +kernel
def t31524 : CertTree := (.conflictDup 3 5 8 10)
theorem t31524_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,0,0,2,7] [] [] t31524 = true := by
  decide +kernel
def t31523 : CertTree := (.conflictDup 3 5 7 9)
theorem t31523_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,0,7,2,0] [] [] t31523 = true := by
  decide +kernel
def t31522 : CertTree := (.dual 10000 [(741,p 0x1529492a520e4c931439882c518828c2),(370,p 0x1529492a520e44731439882c518828c2)] [])
theorem t31522_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,7,0,2,0] [] [] t31522 = true := by
  decide +kernel
def t31521 : CertTree := (.dual 10000 [(909,p 0x1529492aa92730739439c834618828c2),(1364,p 0x1529492639ce),(454,p 0x54a52439ce)] [])
theorem t31521_ok : checkTreeNode 11 72 8 [4,1,0,6,3,7,0,0,2,0] [] [] t31521 = true := by
  decide +kernel
def t31520 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t31520_ok : checkTreeNode 11 72 8 [4,1,7,6,3,0,0,0,2,0] [] [] t31520 = true := by
  decide +kernel
def t31519 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t31519_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,0,0,2,0] [7] [] t31519 = true := by
  decide +kernel
def t13251 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13251_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,4,6,2,5] [] [] t13251 = true := by
  decide +kernel
def t13250 : CertTree := (.dual 100 [(6,p 0x54a41c520c29051e78e310b),(4,p 0x2a520e2106164883107),(1,p 0x3863105),(56,p 0x3)] [])
theorem t13250_ok : checkTreeNode 11 72 7 [0,1,0,0,3,6,4,0,2,5] [] [] t13250 = true := by
  decide +kernel
def t13249 : CertTree := (.dual 16 [(1,p 0x54a41c990628731058a3109),(1,p 0x54a41c88e628731058a3109),(4,p 0x5)] [])
theorem t13249_ok : checkTreeNode 11 72 7 [0,1,0,6,3,0,4,0,2,5] [] [] t13249 = true := by
  decide +kernel
def t13248 : CertTree := (.conflictDup 1 3 8 10)
theorem t13248_ok : checkTreeNode 11 72 7 [0,1,6,0,3,0,4,0,2,5] [] [] t13248 = true := by
  decide +kernel
def t13247 : CertTree := (.conflictDup 0 2 8 10)
theorem t13247_ok : checkTreeNode 11 72 7 [6,1,0,0,3,0,4,0,2,5] [] [] t13247 = true := by
  decide +kernel
def t13246 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13246_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,4,0,2,5] [6] [] t13246 = true := by
  decide +kernel
def t13245 : CertTree := (.branch false t31549 [(2,t31550),(3,t31551),(5,t31552),(7,t31553),(9,t31554)])
theorem t13245_ok : checkTreeNode 11 72 7 [5,1,0,0,3,0,4,0,2,0] [] [] t13245 = true := by
  dsimp only [t13245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31549_ok,t31550_ok,t31551_ok,t31552_ok,t31553_ok,t31554_ok]
  decide +kernel
def t13244 : CertTree := (.branch false t31543 [(2,t31544),(3,t31545),(5,t31546),(6,t31547),(7,t31548)])
theorem t13244_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,0,2,6] [] [] t13244 = true := by
  dsimp only [t13244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31543_ok,t31544_ok,t31545_ok,t31546_ok,t31547_ok,t31548_ok]
  decide +kernel
def t13243 : CertTree := (.branch false t31537 [(2,t31538),(3,t31539),(5,t31540),(6,t31541),(9,t31542)])
theorem t13243_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,6,2,0] [] [] t13243 = true := by
  dsimp only [t13243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31537_ok,t31538_ok,t31539_ok,t31540_ok,t31541_ok,t31542_ok]
  decide +kernel
def t13242 : CertTree := (.branch false t31531 [(2,t31532),(3,t31533),(5,t31534),(7,t31535),(9,t31536)])
theorem t13242_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,6,0,2,0] [] [] t13242 = true := by
  dsimp only [t13242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31531_ok,t31532_ok,t31533_ok,t31534_ok,t31535_ok,t31536_ok]
  decide +kernel
def t13241 : CertTree := (.branch false t31525 [(2,t31526),(3,t31527),(6,t31528),(7,t31529),(9,t31530)])
theorem t13241_ok : checkTreeNode 11 72 7 [4,1,0,0,3,6,0,0,2,0] [] [] t13241 = true := by
  dsimp only [t13241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31525_ok,t31526_ok,t31527_ok,t31528_ok,t31529_ok,t31530_ok]
  decide +kernel
def t13240 : CertTree := (.branch false t31519 [(2,t31520),(5,t31521),(6,t31522),(7,t31523),(9,t31524)])
theorem t13240_ok : checkTreeNode 11 72 7 [4,1,0,6,3,0,0,0,2,0] [] [] t13240 = true := by
  dsimp only [t13240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31519_ok,t31520_ok,t31521_ok,t31522_ok,t31523_ok,t31524_ok]
  decide +kernel
def t13239 : CertTree := (.dual 20 [(2,p 0x2a52925533c731458a41852082102),(2,p 0x2a52924cf3c63142108),(3,p 0xa94a4933c63182108),(1,p 0x2a52923c63182108),(2,p 0x294a1e318c)] [])
theorem t13239_ok : checkTreeNode 11 72 7 [4,1,6,0,3,0,0,0,2,0] [] [] t13239 = true := by
  decide +kernel
def t13238 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t13238_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,0,2,0] [6] [] t13238 = true := by
  decide +kernel
def t4274 : CertTree := (.branch false t13246 [(0,t13247),(2,t13248),(3,t13249),(5,t13250),(7,t13251)])
theorem t4274_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,4,0,2,5] [] [] t4274 = true := by
  dsimp only [t4274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13246_ok,t13247_ok,t13248_ok,t13249_ok,t13250_ok,t13251_ok]
  decide +kernel
def t4273 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4273_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,4,5,2,0] [] [] t4273 = true := by
  decide +kernel
def t4272 : CertTree := (.dual 9999 [(571,p 0x2a529254a41c520c29051e68c310d),(858,p 0x2a529229081a3863107),(285,p 0xa94a4884203863105),(286,p 0x294a108405),(2857,p 0x14a503)] [])
theorem t4272_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,4,0,2,0] [] [] t4272 = true := by
  decide +kernel
def t4271 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t4271_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,4,0,2,0] [] [] t4271 = true := by
  decide +kernel
def t4270 : CertTree := (.dual 10000 [(769,p 0x2a529254a41c992628f18830a410b),(385,p 0x1529492a520e3c731458a4187),(5000,p 0x14a503)] [])
theorem t4270_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,4,0,2,0] [] [] t4270 = true := by
  decide +kernel
def t4269 : CertTree := (.advance 0 2 t13245)
theorem t4269_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,4,0,2,0] [] [] t4269 = true := by
  dsimp only [t4269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13245_ok]
  decide +kernel
def t4268 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4268_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,4,0,2,0] [5] [] t4268 = true := by
  decide +kernel
def t4267 : CertTree := (.branch false t13238 [(2,t13239),(3,t13240),(5,t13241),(6,t13242),(7,t13243),(9,t13244)])
theorem t4267_ok : checkTreeNode 11 72 6 [4,1,0,0,3,0,0,0,2,0] [] [] t4267 = true := by
  dsimp only [t4267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13238_ok,t13239_ok,t13240_ok,t13241_ok,t13242_ok,t13243_ok,t13244_ok]
  decide +kernel
def t1060 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t1060_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,4,2,0] [] [] t1060 = true := by
  decide +kernel
def t1059 : CertTree := (.branch false t4268 [(0,t4269),(2,t4270),(3,t4271),(5,t4272),(7,t4273),(9,t4274)])
theorem t1059_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,4,0,2,0] [] [] t1059 = true := by
  dsimp only [t1059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4268_ok,t4269_ok,t4270_ok,t4271_ok,t4272_ok,t4273_ok,t4274_ok]
  decide +kernel
def t1058 : CertTree := (.dual 2 [(1,p 0x2a52924cf1ce6163863105)] [])
theorem t1058_ok : checkTreeNode 11 72 5 [0,1,0,0,3,4,0,0,2,0] [] [] t1058 = true := by
  decide +kernel
def t1057 : CertTree := (.dual 9999 [(135,p 0x54a524aaaa92628931068c310b),(946,p 0x54a524aaa78e628731058a310b),(1284,p 0x1529492678c6305),(203,p 0x54a52478c6305),(810,p 0x1529490c6305)] [])
theorem t1057_ok : checkTreeNode 11 72 5 [0,1,0,4,3,0,0,0,2,0] [] [] t1057 = true := by
  decide +kernel
def t1056 : CertTree := (.dual 10001 [(667,p 0x54a524aaa890628d14830a410b),(666,p 0x54a524aa678e628b14830a4107),(1334,p 0x54a52489e68c6287),(666,p 0x14a503)] [])
theorem t1056_ok : checkTreeNode 11 72 5 [0,1,4,0,3,0,0,0,2,0] [] [] t1056 = true := by
  decide +kernel
def t1055 : CertTree := (.advance 0 2 t4267)
theorem t1055_ok : checkTreeNode 11 72 5 [4,1,0,0,3,0,0,0,2,0] [] [] t1055 = true := by
  dsimp only [t1055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4267_ok]
  decide +kernel
end Pure11L72
