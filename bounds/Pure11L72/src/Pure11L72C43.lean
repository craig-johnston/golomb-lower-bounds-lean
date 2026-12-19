import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230300 : CertTree := (.conflictDup 2 5 7 10)
theorem t230300_ok : checkTreeNode 11 72 18 [4,3,13,11,1,9,5,17,2,6] [] [] t230300 = true := by
  decide +kernel
def t230299 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230299_ok : checkTreeNode 11 72 18 [4,3,13,11,1,9,5,0,2,6] [17] [] t230299 = true := by
  decide +kernel
def t229786 : CertTree := (.branch false t230299 [(7,t230300)])
theorem t229786_ok : checkTreeNode 11 72 17 [4,3,13,11,1,9,5,0,2,6] [] [] t229786 = true := by
  dsimp only [t229786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230299_ok,t230300_ok]
  decide +kernel
def t228378 : CertTree := (.conflictDup 4 7 7 9)
theorem t228378_ok : checkTreeNode 11 72 16 [5,3,11,12,1,9,7,15,2,4] [] [] t228378 = true := by
  decide +kernel
def t228377 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228377_ok : checkTreeNode 11 72 16 [5,3,11,12,1,9,7,0,2,4] [15] [] t228377 = true := by
  decide +kernel
def t228376 : CertTree := (.advance 1 3 t229786)
theorem t228376_ok : checkTreeNode 11 72 16 [4,3,13,11,1,9,5,0,2,6] [] [] t228376 = true := by
  dsimp only [t228376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229786_ok]
  decide +kernel
def t225565 : CertTree := (.conflictDup 2 5 6 10)
theorem t225565_ok : checkTreeNode 11 72 15 [5,3,14,11,1,9,7,13,2,4] [] [] t225565 = true := by
  decide +kernel
def t225564 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225564_ok : checkTreeNode 11 72 15 [5,3,0,11,1,9,7,13,2,4] [14] [] t225564 = true := by
  decide +kernel
def t225563 : CertTree := (.branch false t228377 [(7,t228378)])
theorem t225563_ok : checkTreeNode 11 72 15 [5,3,11,12,1,9,7,0,2,4] [] [] t225563 = true := by
  dsimp only [t225563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228377_ok,t228378_ok]
  decide +kernel
def t225562 : CertTree := (.advance 4 7 t228376)
theorem t225562_ok : checkTreeNode 11 72 15 [4,3,13,11,1,9,5,0,2,6] [] [] t225562 = true := by
  dsimp only [t225562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228376_ok]
  decide +kernel
def t219810 : CertTree := (.conflictDup 0 3 7 9)
theorem t219810_ok : checkTreeNode 11 72 14 [7,3,5,0,1,11,9,13,2,4] [] [] t219810 = true := by
  decide +kernel
def t219809 : CertTree := (.conflictDup 1 4 4 7)
theorem t219809_ok : checkTreeNode 11 72 14 [7,3,5,13,1,11,9,0,2,4] [] [] t219809 = true := by
  decide +kernel
def t219808 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219808_ok : checkTreeNode 11 72 14 [7,3,5,0,1,11,9,0,2,4] [13] [] t219808 = true := by
  decide +kernel
def t219807 : CertTree := (.branch false t225564 [(2,t225565)])
theorem t219807_ok : checkTreeNode 11 72 14 [5,3,0,11,1,9,7,13,2,4] [] [] t219807 = true := by
  dsimp only [t219807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225564_ok,t225565_ok]
  decide +kernel
def t219806 : CertTree := (.conflictDup 1 3 5 7)
theorem t219806_ok : checkTreeNode 11 72 14 [5,3,13,11,1,9,7,0,2,4] [] [] t219806 = true := by
  decide +kernel
def t219805 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219805_ok : checkTreeNode 11 72 14 [5,3,0,11,1,9,7,0,2,4] [13] [] t219805 = true := by
  decide +kernel
def t219804 : CertTree := (.advance 1 3 t225563)
theorem t219804_ok : checkTreeNode 11 72 14 [5,3,11,12,1,9,7,0,2,4] [] [] t219804 = true := by
  dsimp only [t219804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225563_ok]
  decide +kernel
def t219803 : CertTree := (.conflictDup 4 7 7 10)
theorem t219803_ok : checkTreeNode 11 72 14 [5,3,0,9,1,11,7,13,2,4] [] [] t219803 = true := by
  decide +kernel
def t219802 : CertTree := (.conflictDup 0 3 3 6)
theorem t219802_ok : checkTreeNode 11 72 14 [5,3,13,9,1,11,7,0,2,4] [] [] t219802 = true := by
  decide +kernel
def t219801 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219801_ok : checkTreeNode 11 72 14 [5,3,0,9,1,11,7,0,2,4] [13] [] t219801 = true := by
  decide +kernel
def t219800 : CertTree := (.conflictDup 2 4 7 10)
theorem t219800_ok : checkTreeNode 11 72 14 [5,3,9,10,1,0,7,13,2,4] [] [] t219800 = true := by
  decide +kernel
def t219799 : CertTree := (.conflictDup 2 5 5 7)
theorem t219799_ok : checkTreeNode 11 72 14 [5,3,9,10,1,13,7,0,2,4] [] [] t219799 = true := by
  decide +kernel
def t219798 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t219798_ok : checkTreeNode 11 72 14 [5,3,9,10,1,0,7,0,2,4] [13] [] t219798 = true := by
  decide +kernel
def t219797 : CertTree := (.conflictDup 0 3 7 9)
theorem t219797_ok : checkTreeNode 11 72 14 [5,3,7,0,1,11,9,13,2,4] [] [] t219797 = true := by
  decide +kernel
def t219796 : CertTree := (.conflictDup 2 4 5 7)
theorem t219796_ok : checkTreeNode 11 72 14 [5,3,7,13,1,11,9,0,2,4] [] [] t219796 = true := by
  decide +kernel
def t219795 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219795_ok : checkTreeNode 11 72 14 [5,3,7,0,1,11,9,0,2,4] [13] [] t219795 = true := by
  decide +kernel
def t219794 : CertTree := (.conflictDup 3 6 7 10)
theorem t219794_ok : checkTreeNode 11 72 14 [4,3,0,11,1,9,5,13,2,6] [] [] t219794 = true := by
  decide +kernel
def t219793 : CertTree := (.advance 5 7 t225562)
theorem t219793_ok : checkTreeNode 11 72 14 [4,3,13,11,1,9,5,0,2,6] [] [] t219793 = true := by
  dsimp only [t219793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225562_ok]
  decide +kernel
def t219792 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219792_ok : checkTreeNode 11 72 14 [4,3,0,11,1,9,5,0,2,6] [13] [] t219792 = true := by
  decide +kernel
def t219791 : CertTree := (.conflictDup 3 6 7 10)
theorem t219791_ok : checkTreeNode 11 72 14 [4,3,0,9,1,11,5,13,2,6] [] [] t219791 = true := by
  decide +kernel
def t219790 : CertTree := (.conflictDup 1 3 5 7)
theorem t219790_ok : checkTreeNode 11 72 14 [4,3,13,9,1,11,5,0,2,6] [] [] t219790 = true := by
  decide +kernel
def t219789 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219789_ok : checkTreeNode 11 72 14 [4,3,0,9,1,11,5,0,2,6] [13] [] t219789 = true := by
  decide +kernel
def t206804 : CertTree := (.conflictDup 5 7 7 10)
theorem t206804_ok : checkTreeNode 11 72 13 [7,3,0,8,1,12,5,11,2,4] [] [] t206804 = true := by
  decide +kernel
def t206803 : CertTree := (.conflictDup 0 3 6 10)
theorem t206803_ok : checkTreeNode 11 72 13 [7,3,12,8,1,0,5,11,2,4] [] [] t206803 = true := by
  decide +kernel
def t206802 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206802_ok : checkTreeNode 11 72 13 [7,3,0,8,1,0,5,11,2,4] [12] [] t206802 = true := by
  decide +kernel
def t206801 : CertTree := (.branch false t219808 [(3,t219809),(7,t219810)])
theorem t206801_ok : checkTreeNode 11 72 13 [7,3,5,0,1,11,9,0,2,4] [] [] t206801 = true := by
  dsimp only [t206801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219808_ok,t219809_ok,t219810_ok]
  decide +kernel
def t206800 : CertTree := (.branch false t219805 [(2,t219806),(7,t219807)])
theorem t206800_ok : checkTreeNode 11 72 13 [5,3,0,11,1,9,7,0,2,4] [] [] t206800 = true := by
  dsimp only [t206800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219805_ok,t219806_ok,t219807_ok]
  decide +kernel
def t206799 : CertTree := (.conflictDup 1 3 7 9)
theorem t206799_ok : checkTreeNode 11 72 13 [5,3,11,0,1,9,7,12,2,4] [] [] t206799 = true := by
  decide +kernel
def t206798 : CertTree := (.advance 3 5 t219804)
theorem t206798_ok : checkTreeNode 11 72 13 [5,3,11,12,1,9,7,0,2,4] [] [] t206798 = true := by
  dsimp only [t206798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219804_ok]
  decide +kernel
def t206797 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206797_ok : checkTreeNode 11 72 13 [5,3,11,0,1,9,7,0,2,4] [12] [] t206797 = true := by
  decide +kernel
def t206796 : CertTree := (.conflictDup 4 6 7 9)
theorem t206796_ok : checkTreeNode 11 72 13 [5,3,0,9,1,12,7,11,2,4] [] [] t206796 = true := by
  decide +kernel
def t206795 : CertTree := (.conflictDup 1 4 6 10)
theorem t206795_ok : checkTreeNode 11 72 13 [5,3,12,9,1,0,7,11,2,4] [] [] t206795 = true := by
  decide +kernel
def t206794 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206794_ok : checkTreeNode 11 72 13 [5,3,0,9,1,0,7,11,2,4] [12] [] t206794 = true := by
  decide +kernel
def t206793 : CertTree := (.branch false t219801 [(2,t219802),(7,t219803)])
theorem t206793_ok : checkTreeNode 11 72 13 [5,3,0,9,1,11,7,0,2,4] [] [] t206793 = true := by
  dsimp only [t206793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219801_ok,t219802_ok,t219803_ok]
  decide +kernel
def t206792 : CertTree := (.conflictDup 1 3 7 9)
theorem t206792_ok : checkTreeNode 11 72 13 [5,3,11,9,1,0,7,12,2,4] [] [] t206792 = true := by
  decide +kernel
def t206791 : CertTree := (.conflictDup 0 3 5 7)
theorem t206791_ok : checkTreeNode 11 72 13 [5,3,11,9,1,12,7,0,2,4] [] [] t206791 = true := by
  decide +kernel
def t206790 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206790_ok : checkTreeNode 11 72 13 [5,3,11,9,1,0,7,0,2,4] [12] [] t206790 = true := by
  decide +kernel
def t206789 : CertTree := (.branch false t219798 [(5,t219799),(7,t219800)])
theorem t206789_ok : checkTreeNode 11 72 13 [5,3,9,10,1,0,7,0,2,4] [] [] t206789 = true := by
  dsimp only [t206789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219798_ok,t219799_ok,t219800_ok]
  decide +kernel
def t206788 : CertTree := (.conflictDup 4 6 7 9)
theorem t206788_ok : checkTreeNode 11 72 13 [5,3,7,0,1,12,9,11,2,4] [] [] t206788 = true := by
  decide +kernel
def t206787 : CertTree := (.conflictDup 3 5 7 9)
theorem t206787_ok : checkTreeNode 11 72 13 [5,3,7,12,1,0,9,11,2,4] [] [] t206787 = true := by
  decide +kernel
def t206786 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206786_ok : checkTreeNode 11 72 13 [5,3,7,0,1,0,9,11,2,4] [12] [] t206786 = true := by
  decide +kernel
def t206785 : CertTree := (.branch false t219795 [(3,t219796),(7,t219797)])
theorem t206785_ok : checkTreeNode 11 72 13 [5,3,7,0,1,11,9,0,2,4] [] [] t206785 = true := by
  dsimp only [t206785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219795_ok,t219796_ok,t219797_ok]
  decide +kernel
def t206784 : CertTree := (.branch false t219792 [(2,t219793),(7,t219794)])
theorem t206784_ok : checkTreeNode 11 72 13 [4,3,0,11,1,9,5,0,2,6] [] [] t206784 = true := by
  dsimp only [t206784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219792_ok,t219793_ok,t219794_ok]
  decide +kernel
def t206783 : CertTree := (.conflictDup 4 6 7 9)
theorem t206783_ok : checkTreeNode 11 72 13 [4,3,0,9,1,12,5,11,2,6] [] [] t206783 = true := by
  decide +kernel
def t206782 : CertTree := (.conflictDup 0 3 7 10)
theorem t206782_ok : checkTreeNode 11 72 13 [4,3,12,9,1,0,5,11,2,6] [] [] t206782 = true := by
  decide +kernel
def t206781 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206781_ok : checkTreeNode 11 72 13 [4,3,0,9,1,0,5,11,2,6] [12] [] t206781 = true := by
  decide +kernel
def t206780 : CertTree := (.branch false t219789 [(2,t219790),(7,t219791)])
theorem t206780_ok : checkTreeNode 11 72 13 [4,3,0,9,1,11,5,0,2,6] [] [] t206780 = true := by
  dsimp only [t206780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219789_ok,t219790_ok,t219791_ok]
  decide +kernel
def t182185 : CertTree := (.branch false t206802 [(2,t206803),(5,t206804)])
theorem t182185_ok : checkTreeNode 11 72 12 [7,3,0,8,1,0,5,11,2,4] [] [] t182185 = true := by
  dsimp only [t182185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206802_ok,t206803_ok,t206804_ok]
  decide +kernel
def t182184 : CertTree := (.dual 10004 [(385,p 0x15290714830a4144a083c618828c2),(769,p 0x2a520e2c518818c2)] [])
theorem t182184_ok : checkTreeNode 11 72 12 [7,3,0,8,1,11,5,0,2,4] [] [] t182184 = true := by
  decide +kernel
def t182183 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t182183_ok : checkTreeNode 11 72 12 [7,3,11,8,1,0,5,0,2,4] [] [] t182183 = true := by
  decide +kernel
def t182182 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182182_ok : checkTreeNode 11 72 12 [7,3,0,8,1,0,5,0,2,4] [11] [] t182182 = true := by
  decide +kernel
def t182181 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t182181_ok : checkTreeNode 11 72 12 [7,3,5,0,1,0,9,11,2,4] [] [] t182181 = true := by
  decide +kernel
def t182180 : CertTree := (.advance 4 6 t206801)
theorem t182180_ok : checkTreeNode 11 72 12 [7,3,5,0,1,11,9,0,2,4] [] [] t182180 = true := by
  dsimp only [t182180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206801_ok]
  decide +kernel
def t182179 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182179_ok : checkTreeNode 11 72 12 [7,3,5,11,1,0,9,0,2,4] [] [] t182179 = true := by
  decide +kernel
def t182178 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182178_ok : checkTreeNode 11 72 12 [7,3,5,0,1,0,9,0,2,4] [11] [] t182178 = true := by
  decide +kernel
def t182177 : CertTree := (.conflictDup 4 7 7 10)
theorem t182177_ok : checkTreeNode 11 72 12 [5,3,0,0,1,9,7,11,2,4] [] [] t182177 = true := by
  decide +kernel
def t182176 : CertTree := (.advance 3 5 t206800)
theorem t182176_ok : checkTreeNode 11 72 12 [5,3,0,11,1,9,7,0,2,4] [] [] t182176 = true := by
  dsimp only [t182176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206800_ok]
  decide +kernel
def t182175 : CertTree := (.branch false t206797 [(3,t206798),(7,t206799)])
theorem t182175_ok : checkTreeNode 11 72 12 [5,3,11,0,1,9,7,0,2,4] [] [] t182175 = true := by
  dsimp only [t182175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206797_ok,t206798_ok,t206799_ok]
  decide +kernel
def t182174 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t182174_ok : checkTreeNode 11 72 12 [5,3,0,0,1,9,7,0,2,4] [11] [] t182174 = true := by
  decide +kernel
def t182173 : CertTree := (.branch false t206794 [(2,t206795),(5,t206796)])
theorem t182173_ok : checkTreeNode 11 72 12 [5,3,0,9,1,0,7,11,2,4] [] [] t182173 = true := by
  dsimp only [t182173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206794_ok,t206795_ok,t206796_ok]
  decide +kernel
def t182172 : CertTree := (.advance 4 6 t206793)
theorem t182172_ok : checkTreeNode 11 72 12 [5,3,0,9,1,11,7,0,2,4] [] [] t182172 = true := by
  dsimp only [t182172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206793_ok]
  decide +kernel
def t182171 : CertTree := (.branch false t206790 [(5,t206791),(7,t206792)])
theorem t182171_ok : checkTreeNode 11 72 12 [5,3,11,9,1,0,7,0,2,4] [] [] t182171 = true := by
  dsimp only [t182171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206790_ok,t206791_ok,t206792_ok]
  decide +kernel
def t182170 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182170_ok : checkTreeNode 11 72 12 [5,3,0,9,1,0,7,0,2,4] [11] [] t182170 = true := by
  decide +kernel
def t182169 : CertTree := (.advance 1 3 t206789)
theorem t182169_ok : checkTreeNode 11 72 12 [5,3,9,10,1,0,7,0,2,4] [] [] t182169 = true := by
  dsimp only [t182169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206789_ok]
  decide +kernel
def t182168 : CertTree := (.branch false t206786 [(3,t206787),(5,t206788)])
theorem t182168_ok : checkTreeNode 11 72 12 [5,3,7,0,1,0,9,11,2,4] [] [] t182168 = true := by
  dsimp only [t182168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206786_ok,t206787_ok,t206788_ok]
  decide +kernel
def t182167 : CertTree := (.advance 4 6 t206785)
theorem t182167_ok : checkTreeNode 11 72 12 [5,3,7,0,1,11,9,0,2,4] [] [] t182167 = true := by
  dsimp only [t182167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206785_ok]
  decide +kernel
def t182166 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t182166_ok : checkTreeNode 11 72 12 [5,3,7,11,1,0,9,0,2,4] [] [] t182166 = true := by
  decide +kernel
def t182165 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182165_ok : checkTreeNode 11 72 12 [5,3,7,0,1,0,9,0,2,4] [11] [] t182165 = true := by
  decide +kernel
def t182164 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t182164_ok : checkTreeNode 11 72 12 [4,3,0,0,1,9,5,11,2,6] [] [] t182164 = true := by
  decide +kernel
def t182163 : CertTree := (.advance 3 5 t206784)
theorem t182163_ok : checkTreeNode 11 72 12 [4,3,0,11,1,9,5,0,2,6] [] [] t182163 = true := by
  dsimp only [t182163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206784_ok]
  decide +kernel
def t182162 : CertTree := (.conflictDup 1 3 5 7)
theorem t182162_ok : checkTreeNode 11 72 12 [4,3,11,0,1,9,5,0,2,6] [] [] t182162 = true := by
  decide +kernel
def t182161 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t182161_ok : checkTreeNode 11 72 12 [4,3,0,0,1,9,5,0,2,6] [11] [] t182161 = true := by
  decide +kernel
def t182160 : CertTree := (.branch false t206781 [(2,t206782),(5,t206783)])
theorem t182160_ok : checkTreeNode 11 72 12 [4,3,0,9,1,0,5,11,2,6] [] [] t182160 = true := by
  dsimp only [t182160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206781_ok,t206782_ok,t206783_ok]
  decide +kernel
def t182159 : CertTree := (.advance 4 6 t206780)
theorem t182159_ok : checkTreeNode 11 72 12 [4,3,0,9,1,11,5,0,2,6] [] [] t182159 = true := by
  dsimp only [t182159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206780_ok]
  decide +kernel
def t182158 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t182158_ok : checkTreeNode 11 72 12 [4,3,11,9,1,0,5,0,2,6] [] [] t182158 = true := by
  decide +kernel
def t182157 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182157_ok : checkTreeNode 11 72 12 [4,3,0,9,1,0,5,0,2,6] [11] [] t182157 = true := by
  decide +kernel
def t182156 : CertTree := (.conflictDup 0 3 7 9)
theorem t182156_ok : checkTreeNode 11 72 12 [4,3,6,0,1,0,5,11,2,8] [] [] t182156 = true := by
  decide +kernel
def t182155 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t182155_ok : checkTreeNode 11 72 12 [4,3,6,0,1,11,5,0,2,8] [] [] t182155 = true := by
  decide +kernel
def t182154 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182154_ok : checkTreeNode 11 72 12 [4,3,6,11,1,0,5,0,2,8] [] [] t182154 = true := by
  decide +kernel
def t182153 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182153_ok : checkTreeNode 11 72 12 [4,3,6,0,1,0,5,0,2,8] [11] [] t182153 = true := by
  decide +kernel
def t149036 : CertTree := (.branch false t182182 [(2,t182183),(5,t182184),(7,t182185)])
theorem t149036_ok : checkTreeNode 11 72 11 [7,3,0,8,1,0,5,0,2,4] [] [] t149036 = true := by
  dsimp only [t149036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182182_ok,t182183_ok,t182184_ok,t182185_ok]
  decide +kernel
def t149035 : CertTree := (.branch false t182178 [(3,t182179),(5,t182180),(7,t182181)])
theorem t149035_ok : checkTreeNode 11 72 11 [7,3,5,0,1,0,9,0,2,4] [] [] t149035 = true := by
  dsimp only [t149035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182178_ok,t182179_ok,t182180_ok,t182181_ok]
  decide +kernel
def t149034 : CertTree := (.conflictDup 4 6 7 9)
theorem t149034_ok : checkTreeNode 11 72 11 [5,3,0,0,1,10,7,9,2,4] [] [] t149034 = true := by
  decide +kernel
def t149033 : CertTree := (.conflictDup 3 5 7 9)
theorem t149033_ok : checkTreeNode 11 72 11 [5,3,0,10,1,0,7,9,2,4] [] [] t149033 = true := by
  decide +kernel
def t149032 : CertTree := (.conflictDup 0 3 6 9)
theorem t149032_ok : checkTreeNode 11 72 11 [5,3,10,0,1,0,7,9,2,4] [] [] t149032 = true := by
  decide +kernel
def t149031 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149031_ok : checkTreeNode 11 72 11 [5,3,0,0,1,0,7,9,2,4] [10] [] t149031 = true := by
  decide +kernel
def t149030 : CertTree := (.branch false t182174 [(2,t182175),(3,t182176),(7,t182177)])
theorem t149030_ok : checkTreeNode 11 72 11 [5,3,0,0,1,9,7,0,2,4] [] [] t149030 = true := by
  dsimp only [t149030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182174_ok,t182175_ok,t182176_ok,t182177_ok]
  decide +kernel
def t149029 : CertTree := (.branch false t182170 [(2,t182171),(5,t182172),(7,t182173)])
theorem t149029_ok : checkTreeNode 11 72 11 [5,3,0,9,1,0,7,0,2,4] [] [] t149029 = true := by
  dsimp only [t149029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182170_ok,t182171_ok,t182172_ok,t182173_ok]
  decide +kernel
def t149028 : CertTree := (.conflictDup 1 3 7 9)
theorem t149028_ok : checkTreeNode 11 72 11 [5,3,9,0,1,0,7,10,2,4] [] [] t149028 = true := by
  decide +kernel
def t149027 : CertTree := (.conflictDup 0 3 5 7)
theorem t149027_ok : checkTreeNode 11 72 11 [5,3,9,0,1,10,7,0,2,4] [] [] t149027 = true := by
  decide +kernel
def t149026 : CertTree := (.advance 3 5 t182169)
theorem t149026_ok : checkTreeNode 11 72 11 [5,3,9,10,1,0,7,0,2,4] [] [] t149026 = true := by
  dsimp only [t149026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182169_ok]
  decide +kernel
def t149025 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149025_ok : checkTreeNode 11 72 11 [5,3,9,0,1,0,7,0,2,4] [10] [] t149025 = true := by
  decide +kernel
def t149024 : CertTree := (.branch false t182165 [(3,t182166),(5,t182167),(7,t182168)])
theorem t149024_ok : checkTreeNode 11 72 11 [5,3,7,0,1,0,9,0,2,4] [] [] t149024 = true := by
  dsimp only [t149024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182165_ok,t182166_ok,t182167_ok,t182168_ok]
  decide +kernel
def t149023 : CertTree := (.conflictDup 0 3 7 10)
theorem t149023_ok : checkTreeNode 11 72 11 [6,3,8,0,1,0,4,10,2,5] [] [] t149023 = true := by
  decide +kernel
def t149022 : CertTree := (.conflictDup 1 3 4 6)
theorem t149022_ok : checkTreeNode 11 72 11 [6,3,8,0,1,10,4,0,2,5] [] [] t149022 = true := by
  decide +kernel
def t149021 : CertTree := (.conflictDup 1 3 3 5)
theorem t149021_ok : checkTreeNode 11 72 11 [6,3,8,10,1,0,4,0,2,5] [] [] t149021 = true := by
  decide +kernel
def t149020 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149020_ok : checkTreeNode 11 72 11 [6,3,8,0,1,0,4,0,2,5] [10] [] t149020 = true := by
  decide +kernel
def t149019 : CertTree := (.conflictDup 4 6 7 9)
theorem t149019_ok : checkTreeNode 11 72 11 [4,3,0,0,1,10,5,9,2,6] [] [] t149019 = true := by
  decide +kernel
def t149018 : CertTree := (.conflictDup 3 5 7 9)
theorem t149018_ok : checkTreeNode 11 72 11 [4,3,0,10,1,0,5,9,2,6] [] [] t149018 = true := by
  decide +kernel
def t149017 : CertTree := (.conflictDup 0 3 7 10)
theorem t149017_ok : checkTreeNode 11 72 11 [4,3,10,0,1,0,5,9,2,6] [] [] t149017 = true := by
  decide +kernel
def t149016 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149016_ok : checkTreeNode 11 72 11 [4,3,0,0,1,0,5,9,2,6] [10] [] t149016 = true := by
  decide +kernel
def t149015 : CertTree := (.branch false t182161 [(2,t182162),(3,t182163),(7,t182164)])
theorem t149015_ok : checkTreeNode 11 72 11 [4,3,0,0,1,9,5,0,2,6] [] [] t149015 = true := by
  dsimp only [t149015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182161_ok,t182162_ok,t182163_ok,t182164_ok]
  decide +kernel
def t149014 : CertTree := (.branch false t182157 [(2,t182158),(5,t182159),(7,t182160)])
theorem t149014_ok : checkTreeNode 11 72 11 [4,3,0,9,1,0,5,0,2,6] [] [] t149014 = true := by
  dsimp only [t149014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182157_ok,t182158_ok,t182159_ok,t182160_ok]
  decide +kernel
def t149013 : CertTree := (.conflictDup 1 3 7 9)
theorem t149013_ok : checkTreeNode 11 72 11 [4,3,9,0,1,0,5,10,2,6] [] [] t149013 = true := by
  decide +kernel
def t149012 : CertTree := (.conflictDup 0 3 4 7)
theorem t149012_ok : checkTreeNode 11 72 11 [4,3,9,0,1,10,5,0,2,6] [] [] t149012 = true := by
  decide +kernel
def t149011 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149011_ok : checkTreeNode 11 72 11 [4,3,9,10,1,0,5,0,2,6] [] [] t149011 = true := by
  decide +kernel
def t149010 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149010_ok : checkTreeNode 11 72 11 [4,3,9,0,1,0,5,0,2,6] [10] [] t149010 = true := by
  decide +kernel
def t149009 : CertTree := (.branch false t182153 [(3,t182154),(5,t182155),(7,t182156)])
theorem t149009_ok : checkTreeNode 11 72 11 [4,3,6,0,1,0,5,0,2,8] [] [] t149009 = true := by
  dsimp only [t149009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182153_ok,t182154_ok,t182155_ok,t182156_ok]
  decide +kernel
def t109829 : CertTree := (.conflictDup 0 2 7 9)
theorem t109829_ok : checkTreeNode 11 72 10 [8,3,7,0,1,0,5,9,2,4] [] [] t109829 = true := by
  decide +kernel
def t109828 : CertTree := (.conflictDup 1 3 4 6)
theorem t109828_ok : checkTreeNode 11 72 10 [8,3,7,0,1,9,5,0,2,4] [] [] t109828 = true := by
  decide +kernel
def t109827 : CertTree := (.conflictDup 1 3 3 5)
theorem t109827_ok : checkTreeNode 11 72 10 [8,3,7,9,1,0,5,0,2,4] [] [] t109827 = true := by
  decide +kernel
def t109826 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109826_ok : checkTreeNode 11 72 10 [8,3,7,0,1,0,5,0,2,4] [9] [] t109826 = true := by
  decide +kernel
def t109825 : CertTree := (.advance 0 2 t149036)
theorem t109825_ok : checkTreeNode 11 72 10 [7,3,0,8,1,0,5,0,2,4] [] [] t109825 = true := by
  dsimp only [t109825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149036_ok]
  decide +kernel
def t109824 : CertTree := (.conflictDup 1 3 7 9)
theorem t109824_ok : checkTreeNode 11 72 10 [7,3,8,0,1,0,5,9,2,4] [] [] t109824 = true := by
  decide +kernel
def t109823 : CertTree := (.conflictDup 0 2 4 6)
theorem t109823_ok : checkTreeNode 11 72 10 [7,3,8,0,1,9,5,0,2,4] [] [] t109823 = true := by
  decide +kernel
def t109822 : CertTree := (.conflictDup 0 2 3 5)
theorem t109822_ok : checkTreeNode 11 72 10 [7,3,8,9,1,0,5,0,2,4] [] [] t109822 = true := by
  decide +kernel
def t109821 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109821_ok : checkTreeNode 11 72 10 [7,3,8,0,1,0,5,0,2,4] [9] [] t109821 = true := by
  decide +kernel
def t109820 : CertTree := (.conflictDup 0 3 7 10)
theorem t109820_ok : checkTreeNode 11 72 10 [7,3,5,0,1,0,0,9,2,4] [] [] t109820 = true := by
  decide +kernel
def t109819 : CertTree := (.advance 0 2 t149035)
theorem t109819_ok : checkTreeNode 11 72 10 [7,3,5,0,1,0,9,0,2,4] [] [] t109819 = true := by
  dsimp only [t109819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149035_ok]
  decide +kernel
def t109818 : CertTree := (.conflictDup 0 2 4 6)
theorem t109818_ok : checkTreeNode 11 72 10 [7,3,5,0,1,9,0,0,2,4] [] [] t109818 = true := by
  decide +kernel
def t109817 : CertTree := (.conflictDup 0 2 3 5)
theorem t109817_ok : checkTreeNode 11 72 10 [7,3,5,9,1,0,0,0,2,4] [] [] t109817 = true := by
  decide +kernel
def t109816 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t109816_ok : checkTreeNode 11 72 10 [7,3,5,0,1,0,0,0,2,4] [9] [] t109816 = true := by
  decide +kernel
def t109815 : CertTree := (.branch false t149031 [(2,t149032),(3,t149033),(5,t149034)])
theorem t109815_ok : checkTreeNode 11 72 10 [5,3,0,0,1,0,7,9,2,4] [] [] t109815 = true := by
  dsimp only [t109815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149031_ok,t149032_ok,t149033_ok,t149034_ok]
  decide +kernel
def t109814 : CertTree := (.advance 4 6 t149030)
theorem t109814_ok : checkTreeNode 11 72 10 [5,3,0,0,1,9,7,0,2,4] [] [] t109814 = true := by
  dsimp only [t109814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149030_ok]
  decide +kernel
def t109813 : CertTree := (.advance 3 5 t149029)
theorem t109813_ok : checkTreeNode 11 72 10 [5,3,0,9,1,0,7,0,2,4] [] [] t109813 = true := by
  dsimp only [t109813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149029_ok]
  decide +kernel
def t109812 : CertTree := (.branch false t149025 [(3,t149026),(5,t149027),(7,t149028)])
theorem t109812_ok : checkTreeNode 11 72 10 [5,3,9,0,1,0,7,0,2,4] [] [] t109812 = true := by
  dsimp only [t109812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149025_ok,t149026_ok,t149027_ok,t149028_ok]
  decide +kernel
def t109811 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109811_ok : checkTreeNode 11 72 10 [5,3,0,0,1,0,7,0,2,4] [9] [] t109811 = true := by
  decide +kernel
def t109810 : CertTree := (.conflictDup 0 3 7 10)
theorem t109810_ok : checkTreeNode 11 72 10 [5,3,7,0,1,0,0,9,2,4] [] [] t109810 = true := by
  decide +kernel
def t109809 : CertTree := (.advance 1 3 t149024)
theorem t109809_ok : checkTreeNode 11 72 10 [5,3,7,0,1,0,9,0,2,4] [] [] t109809 = true := by
  dsimp only [t109809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149024_ok]
  decide +kernel
def t109808 : CertTree := (.conflictDup 1 3 4 6)
theorem t109808_ok : checkTreeNode 11 72 10 [5,3,7,0,1,9,0,0,2,4] [] [] t109808 = true := by
  decide +kernel
def t109807 : CertTree := (.conflictDup 1 3 3 5)
theorem t109807_ok : checkTreeNode 11 72 10 [5,3,7,9,1,0,0,0,2,4] [] [] t109807 = true := by
  decide +kernel
def t109806 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t109806_ok : checkTreeNode 11 72 10 [5,3,7,0,1,0,0,0,2,4] [9] [] t109806 = true := by
  decide +kernel
def t109805 : CertTree := (.branch false t149020 [(3,t149021),(5,t149022),(7,t149023)])
theorem t109805_ok : checkTreeNode 11 72 10 [6,3,8,0,1,0,4,0,2,5] [] [] t109805 = true := by
  dsimp only [t109805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149020_ok,t149021_ok,t149022_ok,t149023_ok]
  decide +kernel
def t109804 : CertTree := (.branch false t149016 [(2,t149017),(3,t149018),(5,t149019)])
theorem t109804_ok : checkTreeNode 11 72 10 [4,3,0,0,1,0,5,9,2,6] [] [] t109804 = true := by
  dsimp only [t109804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149016_ok,t149017_ok,t149018_ok,t149019_ok]
  decide +kernel
def t109803 : CertTree := (.advance 4 6 t149015)
theorem t109803_ok : checkTreeNode 11 72 10 [4,3,0,0,1,9,5,0,2,6] [] [] t109803 = true := by
  dsimp only [t109803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149015_ok]
  decide +kernel
def t109802 : CertTree := (.advance 3 5 t149014)
theorem t109802_ok : checkTreeNode 11 72 10 [4,3,0,9,1,0,5,0,2,6] [] [] t109802 = true := by
  dsimp only [t109802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149014_ok]
  decide +kernel
def t109801 : CertTree := (.branch false t149010 [(3,t149011),(5,t149012),(7,t149013)])
theorem t109801_ok : checkTreeNode 11 72 10 [4,3,9,0,1,0,5,0,2,6] [] [] t109801 = true := by
  dsimp only [t109801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149010_ok,t149011_ok,t149012_ok,t149013_ok]
  decide +kernel
def t109800 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109800_ok : checkTreeNode 11 72 10 [4,3,0,0,1,0,5,0,2,6] [9] [] t109800 = true := by
  decide +kernel
def t109799 : CertTree := (.advance 8 10 t149009)
theorem t109799_ok : checkTreeNode 11 72 10 [4,3,6,0,1,0,5,0,2,8] [] [] t109799 = true := by
  dsimp only [t109799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149009_ok]
  decide +kernel
def t70235 : CertTree := (.conflictDup 1 3 7 9)
theorem t70235_ok : checkTreeNode 11 72 9 [0,3,7,0,1,0,5,8,2,4] [] [] t70235 = true := by
  decide +kernel
def t70234 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t70234_ok : checkTreeNode 11 72 9 [0,3,7,0,1,8,5,0,2,4] [] [] t70234 = true := by
  decide +kernel
def t70233 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t70233_ok : checkTreeNode 11 72 9 [0,3,7,8,1,0,5,0,2,4] [] [] t70233 = true := by
  decide +kernel
def t70232 : CertTree := (.branch false t109826 [(3,t109827),(5,t109828),(7,t109829)])
theorem t70232_ok : checkTreeNode 11 72 9 [8,3,7,0,1,0,5,0,2,4] [] [] t70232 = true := by
  dsimp only [t70232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109826_ok,t109827_ok,t109828_ok,t109829_ok]
  decide +kernel
def t70231 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t70231_ok : checkTreeNode 11 72 9 [0,3,7,0,1,0,5,0,2,4] [8] [] t70231 = true := by
  decide +kernel
def t70230 : CertTree := (.conflictDup 0 2 7 9)
theorem t70230_ok : checkTreeNode 11 72 9 [7,3,0,0,1,0,5,8,2,4] [] [] t70230 = true := by
  decide +kernel
def t70229 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t70229_ok : checkTreeNode 11 72 9 [7,3,0,0,1,8,5,0,2,4] [] [] t70229 = true := by
  decide +kernel
def t70228 : CertTree := (.advance 3 5 t109825)
theorem t70228_ok : checkTreeNode 11 72 9 [7,3,0,8,1,0,5,0,2,4] [] [] t70228 = true := by
  dsimp only [t70228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109825_ok]
  decide +kernel
def t70227 : CertTree := (.branch false t109821 [(3,t109822),(5,t109823),(7,t109824)])
theorem t70227_ok : checkTreeNode 11 72 9 [7,3,8,0,1,0,5,0,2,4] [] [] t70227 = true := by
  dsimp only [t70227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109821_ok,t109822_ok,t109823_ok,t109824_ok]
  decide +kernel
def t70226 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70226_ok : checkTreeNode 11 72 9 [7,3,0,0,1,0,5,0,2,4] [8] [] t70226 = true := by
  decide +kernel
def t70225 : CertTree := (.branch false t109816 [(3,t109817),(5,t109818),(6,t109819),(7,t109820)])
theorem t70225_ok : checkTreeNode 11 72 9 [7,3,5,0,1,0,0,0,2,4] [] [] t70225 = true := by
  dsimp only [t70225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109816_ok,t109817_ok,t109818_ok,t109819_ok,t109820_ok]
  decide +kernel
def t70224 : CertTree := (.branch false t109811 [(2,t109812),(3,t109813),(5,t109814),(7,t109815)])
theorem t70224_ok : checkTreeNode 11 72 9 [5,3,0,0,1,0,7,0,2,4] [] [] t70224 = true := by
  dsimp only [t70224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109811_ok,t109812_ok,t109813_ok,t109814_ok,t109815_ok]
  decide +kernel
def t70223 : CertTree := (.branch false t109806 [(3,t109807),(5,t109808),(6,t109809),(7,t109810)])
theorem t70223_ok : checkTreeNode 11 72 9 [5,3,7,0,1,0,0,0,2,4] [] [] t70223 = true := by
  dsimp only [t70223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109806_ok,t109807_ok,t109808_ok,t109809_ok,t109810_ok]
  decide +kernel
def t70222 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t70222_ok : checkTreeNode 11 72 9 [6,3,0,0,1,0,4,8,2,5] [] [] t70222 = true := by
  decide +kernel
def t70221 : CertTree := (.conflictDup 0 2 4 6)
theorem t70221_ok : checkTreeNode 11 72 9 [6,3,0,0,1,8,4,0,2,5] [] [] t70221 = true := by
  decide +kernel
def t70220 : CertTree := (.conflictDup 0 2 3 5)
theorem t70220_ok : checkTreeNode 11 72 9 [6,3,0,8,1,0,4,0,2,5] [] [] t70220 = true := by
  decide +kernel
def t70219 : CertTree := (.advance 0 2 t109805)
theorem t70219_ok : checkTreeNode 11 72 9 [6,3,8,0,1,0,4,0,2,5] [] [] t70219 = true := by
  dsimp only [t70219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109805_ok]
  decide +kernel
def t70218 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70218_ok : checkTreeNode 11 72 9 [6,3,0,0,1,0,4,0,2,5] [8] [] t70218 = true := by
  decide +kernel
def t70217 : CertTree := (.branch false t109800 [(2,t109801),(3,t109802),(5,t109803),(7,t109804)])
theorem t70217_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,5,0,2,6] [] [] t70217 = true := by
  dsimp only [t70217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109800_ok,t109801_ok,t109802_ok,t109803_ok,t109804_ok]
  decide +kernel
def t70216 : CertTree := (.advance 1 3 t109799)
theorem t70216_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,5,0,2,8] [] [] t70216 = true := by
  dsimp only [t70216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109799_ok]
  decide +kernel
def t70215 : CertTree := (.conflictDup 0 3 6 8)
theorem t70215_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,5,8,2,0] [] [] t70215 = true := by
  decide +kernel
def t70214 : CertTree := (.conflictDup 0 3 5 7)
theorem t70214_ok : checkTreeNode 11 72 9 [4,3,6,0,1,8,5,0,2,0] [] [] t70214 = true := by
  decide +kernel
def t70213 : CertTree := (.conflictDup 1 3 3 5)
theorem t70213_ok : checkTreeNode 11 72 9 [4,3,6,8,1,0,5,0,2,0] [] [] t70213 = true := by
  decide +kernel
def t70212 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t70212_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,5,0,2,0] [8] [] t70212 = true := by
  decide +kernel
def t38464 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t38464_ok : checkTreeNode 11 72 8 [0,3,0,0,1,0,5,7,2,4] [] [] t38464 = true := by
  decide +kernel
def t38463 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t38463_ok : checkTreeNode 11 72 8 [0,3,0,0,1,7,5,0,2,4] [] [] t38463 = true := by
  decide +kernel
def t38462 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t38462_ok : checkTreeNode 11 72 8 [0,3,0,7,1,0,5,0,2,4] [] [] t38462 = true := by
  decide +kernel
def t38461 : CertTree := (.branch false t70231 [(0,t70232),(3,t70233),(5,t70234),(7,t70235)])
theorem t38461_ok : checkTreeNode 11 72 8 [0,3,7,0,1,0,5,0,2,4] [] [] t38461 = true := by
  dsimp only [t38461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70231_ok,t70232_ok,t70233_ok,t70234_ok,t70235_ok]
  decide +kernel
def t38460 : CertTree := (.branch false t70226 [(2,t70227),(3,t70228),(5,t70229),(7,t70230)])
theorem t38460_ok : checkTreeNode 11 72 8 [7,3,0,0,1,0,5,0,2,4] [] [] t38460 = true := by
  dsimp only [t38460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70226_ok,t70227_ok,t70228_ok,t70229_ok,t70230_ok]
  decide +kernel
def t38459 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38459_ok : checkTreeNode 11 72 8 [0,3,0,0,1,0,5,0,2,4] [7] [] t38459 = true := by
  decide +kernel
def t38458 : CertTree := (.dual 10001 [(667,p 0x2a890628d14830a410b),(666,p 0x2678e628b14830a4107),(1334,p 0x1e68c6287),(666,p 0x3)] [])
theorem t38458_ok : checkTreeNode 11 72 8 [0,3,5,0,1,0,0,7,2,4] [] [] t38458 = true := by
  decide +kernel
def t38457 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t38457_ok : checkTreeNode 11 72 8 [0,3,5,0,1,0,7,0,2,4] [] [] t38457 = true := by
  decide +kernel
def t38456 : CertTree := (.conflictDup 1 3 4 6)
theorem t38456_ok : checkTreeNode 11 72 8 [0,3,5,0,1,7,0,0,2,4] [] [] t38456 = true := by
  decide +kernel
def t38455 : CertTree := (.conflictDup 1 3 3 5)
theorem t38455_ok : checkTreeNode 11 72 8 [0,3,5,7,1,0,0,0,2,4] [] [] t38455 = true := by
  decide +kernel
def t38454 : CertTree := (.advance 1 3 t70225)
theorem t38454_ok : checkTreeNode 11 72 8 [7,3,5,0,1,0,0,0,2,4] [] [] t38454 = true := by
  dsimp only [t38454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70225_ok]
  decide +kernel
def t38453 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t38453_ok : checkTreeNode 11 72 8 [0,3,5,0,1,0,0,0,2,4] [7] [] t38453 = true := by
  decide +kernel
def t38452 : CertTree := (.dual 4 [(1,p 0x2668c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t38452_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,0,7,2,4] [] [] t38452 = true := by
  decide +kernel
def t38451 : CertTree := (.advance 0 2 t70224)
theorem t38451_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,7,0,2,4] [] [] t38451 = true := by
  dsimp only [t38451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70224_ok]
  decide +kernel
def t38450 : CertTree := (.conflictDup 0 2 4 6)
theorem t38450_ok : checkTreeNode 11 72 8 [5,3,0,0,1,7,0,0,2,4] [] [] t38450 = true := by
  decide +kernel
def t38449 : CertTree := (.conflictDup 0 2 3 5)
theorem t38449_ok : checkTreeNode 11 72 8 [5,3,0,7,1,0,0,0,2,4] [] [] t38449 = true := by
  decide +kernel
def t38448 : CertTree := (.advance 0 2 t70223)
theorem t38448_ok : checkTreeNode 11 72 8 [5,3,7,0,1,0,0,0,2,4] [] [] t38448 = true := by
  dsimp only [t38448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70223_ok]
  decide +kernel
def t38447 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38447_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,0,0,2,4] [7] [] t38447 = true := by
  decide +kernel
def t38446 : CertTree := (.branch false t70218 [(2,t70219),(3,t70220),(5,t70221),(7,t70222)])
theorem t38446_ok : checkTreeNode 11 72 8 [6,3,0,0,1,0,4,0,2,5] [] [] t38446 = true := by
  dsimp only [t38446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70218_ok,t70219_ok,t70220_ok,t70221_ok,t70222_ok]
  decide +kernel
def t38445 : CertTree := (.advance 8 10 t70217)
theorem t38445_ok : checkTreeNode 11 72 8 [4,3,0,0,1,0,5,0,2,6] [] [] t38445 = true := by
  dsimp only [t38445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70217_ok]
  decide +kernel
def t38444 : CertTree := (.branch false t70212 [(3,t70213),(5,t70214),(7,t70215),(9,t70216)])
theorem t38444_ok : checkTreeNode 11 72 8 [4,3,6,0,1,0,5,0,2,0] [] [] t38444 = true := by
  dsimp only [t38444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70212_ok,t70213_ok,t70214_ok,t70215_ok,t70216_ok]
  decide +kernel
def t18428 : CertTree := (.branch false t38459 [(0,t38460),(2,t38461),(3,t38462),(5,t38463),(7,t38464)])
theorem t18428_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,5,0,2,4] [] [] t18428 = true := by
  dsimp only [t18428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38459_ok,t38460_ok,t38461_ok,t38462_ok,t38463_ok,t38464_ok]
  decide +kernel
def t18427 : CertTree := (.branch false t38453 [(0,t38454),(3,t38455),(5,t38456),(6,t38457),(7,t38458)])
theorem t18427_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,0,0,2,4] [] [] t18427 = true := by
  dsimp only [t18427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38453_ok,t38454_ok,t38455_ok,t38456_ok,t38457_ok,t38458_ok]
  decide +kernel
def t18426 : CertTree := (.branch false t38447 [(2,t38448),(3,t38449),(5,t38450),(6,t38451),(7,t38452)])
theorem t18426_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,0,0,2,4] [] [] t18426 = true := by
  dsimp only [t18426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38447_ok,t38448_ok,t38449_ok,t38450_ok,t38451_ok,t38452_ok]
  decide +kernel
def t18425 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18425_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,4,6,2,5] [] [] t18425 = true := by
  decide +kernel
def t18424 : CertTree := (.conflictDup 4 6 8 10)
theorem t18424_ok : checkTreeNode 11 72 7 [0,3,0,0,1,6,4,0,2,5] [] [] t18424 = true := by
  decide +kernel
def t18423 : CertTree := (.conflictDup 3 5 8 10)
theorem t18423_ok : checkTreeNode 11 72 7 [0,3,0,6,1,0,4,0,2,5] [] [] t18423 = true := by
  decide +kernel
def t18422 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t18422_ok : checkTreeNode 11 72 7 [0,3,6,0,1,0,4,0,2,5] [] [] t18422 = true := by
  decide +kernel
def t18421 : CertTree := (.advance 8 10 t38446)
theorem t18421_ok : checkTreeNode 11 72 7 [6,3,0,0,1,0,4,0,2,5] [] [] t18421 = true := by
  dsimp only [t18421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38446_ok]
  decide +kernel
def t18420 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18420_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,4,0,2,5] [6] [] t18420 = true := by
  decide +kernel
def t18419 : CertTree := (.conflictDup 0 2 8 10)
theorem t18419_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,4,0,2,6] [] [] t18419 = true := by
  decide +kernel
def t18418 : CertTree := (.conflictDup 0 2 7 9)
theorem t18418_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,4,6,2,0] [] [] t18418 = true := by
  decide +kernel
def t18417 : CertTree := (.dual 9998 [(769,p 0x1529492a520e290614828f34618830c2),(385,p 0xa94a48942018c6),(384,p 0x54a52418c6)] [])
theorem t18417_ok : checkTreeNode 11 72 7 [5,3,0,0,1,6,4,0,2,0] [] [] t18417 = true := by
  decide +kernel
def t18416 : CertTree := (.dual 9999 [(270,p 0x1529492a520e4c9314398834518828c2),(811,p 0x1529492a520e3c731439882c518828c2),(1081,p 0x2a529225081a318a),(270,p 0x54a5244210)] [])
theorem t18416_ok : checkTreeNode 11 72 7 [5,3,0,6,1,0,4,0,2,0] [] [] t18416 = true := by
  decide +kernel
def t18415 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931478a41852082902),(3,p 0x2a5292)] [])
theorem t18415_ok : checkTreeNode 11 72 7 [5,3,6,0,1,0,4,0,2,0] [] [] t18415 = true := by
  decide +kernel
def t18414 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18414_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,4,0,2,0] [6] [] t18414 = true := by
  decide +kernel
def t18413 : CertTree := (.advance 0 2 t38445)
theorem t18413_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,5,0,2,6] [] [] t18413 = true := by
  dsimp only [t18413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38445_ok]
  decide +kernel
def t18412 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18412_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,5,6,2,0] [] [] t18412 = true := by
  decide +kernel
def t18411 : CertTree := (.conflictDup 0 2 4 6)
theorem t18411_ok : checkTreeNode 11 72 7 [4,3,0,0,1,6,5,0,2,0] [] [] t18411 = true := by
  decide +kernel
def t18410 : CertTree := (.conflictDup 0 2 3 5)
theorem t18410_ok : checkTreeNode 11 72 7 [4,3,0,6,1,0,5,0,2,0] [] [] t18410 = true := by
  decide +kernel
def t18409 : CertTree := (.advance 0 2 t38444)
theorem t18409_ok : checkTreeNode 11 72 7 [4,3,6,0,1,0,5,0,2,0] [] [] t18409 = true := by
  dsimp only [t18409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38444_ok]
  decide +kernel
def t18408 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18408_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,5,0,2,0] [6] [] t18408 = true := by
  decide +kernel
def t6701 : CertTree := (.dual 10000 [(714,p 0x54f1cc5163863105),(715,p 0x4cd18c5163863105),(2857,p 0x3cd18c5163863105),(714,p 0x1ce7163863105)] [])
theorem t6701_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,5,2,4] [] [] t6701 = true := by
  decide +kernel
def t6700 : CertTree := (.advance 8 10 t18428)
theorem t6700_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,5,0,2,4] [] [] t6700 = true := by
  dsimp only [t6700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18428_ok]
  decide +kernel
def t6699 : CertTree := (.conflictDup 4 6 8 10)
theorem t6699_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,0,0,2,4] [] [] t6699 = true := by
  decide +kernel
def t6698 : CertTree := (.conflictDup 3 5 8 10)
theorem t6698_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,0,0,2,4] [] [] t6698 = true := by
  decide +kernel
def t6697 : CertTree := (.advance 8 10 t18427)
theorem t6697_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,0,0,2,4] [] [] t6697 = true := by
  dsimp only [t6697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18427_ok]
  decide +kernel
def t6696 : CertTree := (.advance 8 10 t18426)
theorem t6696_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,0,0,2,4] [] [] t6696 = true := by
  dsimp only [t6696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18426_ok]
  decide +kernel
def t6695 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t6695_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,0,2,4] [5] [] t6695 = true := by
  decide +kernel
def t6694 : CertTree := (.branch false t18420 [(0,t18421),(2,t18422),(3,t18423),(5,t18424),(7,t18425)])
theorem t6694_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,4,0,2,5] [] [] t6694 = true := by
  dsimp only [t6694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18420_ok,t18421_ok,t18422_ok,t18423_ok,t18424_ok,t18425_ok]
  decide +kernel
def t6693 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6693_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,4,5,2,0] [] [] t6693 = true := by
  decide +kernel
def t6692 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t6692_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,4,0,2,0] [] [] t6692 = true := by
  decide +kernel
def t6691 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t6691_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,4,0,2,0] [] [] t6691 = true := by
  decide +kernel
def t6690 : CertTree := (.dual 20 [(1,p 0x2a529254a41ca92628f18830a410b),(1,p 0x2a529254a41c990628d14830a410b),(5,p 0xa94a485)] [])
theorem t6690_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,4,0,2,0] [] [] t6690 = true := by
  decide +kernel
def t6689 : CertTree := (.branch false t18414 [(2,t18415),(3,t18416),(5,t18417),(7,t18418),(9,t18419)])
theorem t6689_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,4,0,2,0] [] [] t6689 = true := by
  dsimp only [t6689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18414_ok,t18415_ok,t18416_ok,t18417_ok,t18418_ok,t18419_ok]
  decide +kernel
def t6688 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6688_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,4,0,2,0] [5] [] t6688 = true := by
  decide +kernel
def t6687 : CertTree := (.conflictDup 0 2 8 10)
theorem t6687_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,0,2,5] [] [] t6687 = true := by
  decide +kernel
def t6686 : CertTree := (.conflictDup 0 2 7 9)
theorem t6686_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,5,2,0] [] [] t6686 = true := by
  decide +kernel
def t6685 : CertTree := (.branch false t18408 [(2,t18409),(3,t18410),(5,t18411),(7,t18412),(9,t18413)])
theorem t6685_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,5,0,2,0] [] [] t6685 = true := by
  dsimp only [t6685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18408_ok,t18409_ok,t18410_ok,t18411_ok,t18412_ok,t18413_ok]
  decide +kernel
def t6684 : CertTree := (.dual 9997 [(571,p 0x2a529255528e614728f34618830c2),(858,p 0x2a529254f1ce60e728d1c318818c2),(285,p 0x2a529221080e18c4),(286,p 0xa5284210),(2857,p 0x5294)] [])
theorem t6684_ok : checkTreeNode 11 72 6 [4,3,0,0,1,5,0,0,2,0] [] [] t6684 = true := by
  decide +kernel
def t6683 : CertTree := (.dual 10000 [(1111,p 0x2a52925553c731439882c518828c2),(1389,p 0x1529492679a318a),(278,p 0x54a52499e318c),(278,p 0x1529491e318c),(277,p 0x54a52439ce),(1111,p 0x5294)] [])
theorem t6683_ok : checkTreeNode 11 72 6 [4,3,0,5,1,0,0,0,2,0] [] [] t6683 = true := by
  decide +kernel
def t6682 : CertTree := (.dual 10002 [(1429,p 0x1529492a99e398a2c520c2904),(714,p 0x2a52924cf3463142908),(1428,p 0x1529492279a318a),(715,p 0x54a52439ce)] [])
theorem t6682_ok : checkTreeNode 11 72 6 [4,3,5,0,1,0,0,0,2,0] [] [] t6682 = true := by
  decide +kernel
def t6681 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t6681_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,0,2,0] [5] [] t6681 = true := by
  decide +kernel
def t1900 : CertTree := (.branch false t6695 [(0,t6696),(2,t6697),(3,t6698),(5,t6699),(6,t6700),(7,t6701)])
theorem t1900_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,0,2,4] [] [] t1900 = true := by
  dsimp only [t1900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6695_ok,t6696_ok,t6697_ok,t6698_ok,t6699_ok,t6700_ok,t6701_ok]
  decide +kernel
def t1899 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t1899_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,4,2,0] [] [] t1899 = true := by
  decide +kernel
def t1898 : CertTree := (.branch false t6688 [(0,t6689),(2,t6690),(3,t6691),(5,t6692),(7,t6693),(9,t6694)])
theorem t1898_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,4,0,2,0] [] [] t1898 = true := by
  dsimp only [t1898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6688_ok,t6689_ok,t6690_ok,t6691_ok,t6692_ok,t6693_ok,t6694_ok]
  decide +kernel
def t1897 : CertTree := (.dual 2 [(1,p 0x2a52924cf1ce6163863105)] [])
theorem t1897_ok : checkTreeNode 11 72 5 [0,3,0,0,1,4,0,0,2,0] [] [] t1897 = true := by
  decide +kernel
def t1896 : CertTree := (.dual 9999 [(135,p 0x54a524aaaa92628931068c310b),(946,p 0x54a524aaa78e628731058a310b),(1284,p 0x1529492678c6305),(203,p 0x54a52478c6305),(810,p 0x1529490c6305)] [])
theorem t1896_ok : checkTreeNode 11 72 5 [0,3,0,4,1,0,0,0,2,0] [] [] t1896 = true := by
  decide +kernel
def t1895 : CertTree := (.dual 10000 [(282,p 0x54a524aaa992628f18830c410b),(202,p 0x54a524aa678e628d18830a410b),(766,p 0x54a524aa678e628b14830a4107),(1169,p 0x54a52499e68c6287),(887,p 0x1529490e7385)] [])
theorem t1895_ok : checkTreeNode 11 72 5 [0,3,4,0,1,0,0,0,2,0] [] [] t1895 = true := by
  decide +kernel
def t1894 : CertTree := (.branch false t6681 [(2,t6682),(3,t6683),(5,t6684),(6,t6685),(7,t6686),(9,t6687)])
theorem t1894_ok : checkTreeNode 11 72 5 [4,3,0,0,1,0,0,0,2,0] [] [] t1894 = true := by
  dsimp only [t1894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6681_ok,t6682_ok,t6683_ok,t6684_ok,t6685_ok,t6686_ok,t6687_ok]
  decide +kernel
def t1893 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e68a310b),(2,p 0xa94a4955511cc51a5883109),(2,p 0xa94a4953cf18c5163863107),(1,p 0xa94a48f18c6084205),(9,p 0x14a503)] [])
theorem t1893_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,0,2,0] [4] [] t1893 = true := by
  decide +kernel
def t367 : CertTree := (.branch false t1893 [(0,t1894),(2,t1895),(3,t1896),(5,t1897),(6,t1898),(7,t1899),(9,t1900)])
theorem t367_ok : checkTreeNode 11 72 4 [0,3,0,0,1,0,0,0,2,0] [] [] t367 = true := by
  dsimp only [t367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1893_ok,t1894_ok,t1895_ok,t1896_ok,t1897_ok,t1898_ok,t1899_ok,t1900_ok]
  decide +kernel
end Pure11L72
