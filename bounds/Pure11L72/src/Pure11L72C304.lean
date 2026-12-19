import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229668 : CertTree := (.conflictDup 2 6 6 10)
theorem t229668_ok : checkTreeNode 11 72 17 [3,4,16,1,9,5,12,11,2,6] [] [] t229668 = true := by
  decide +kernel
def t229667 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229667_ok : checkTreeNode 11 72 17 [3,4,0,1,9,5,12,11,2,6] [16] [] t229667 = true := by
  decide +kernel
def t228177 : CertTree := (.branch false t229667 [(2,t229668)])
theorem t228177_ok : checkTreeNode 11 72 16 [3,4,0,1,9,5,12,11,2,6] [] [] t228177 = true := by
  dsimp only [t228177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229667_ok,t229668_ok]
  decide +kernel
def t225185 : CertTree := (.conflictDup 0 3 6 9)
theorem t225185_ok : checkTreeNode 11 72 15 [3,9,10,1,0,4,14,6,2,5] [] [] t225185 = true := by
  decide +kernel
def t225184 : CertTree := (.conflictDup 1 3 3 6)
theorem t225184_ok : checkTreeNode 11 72 15 [3,9,10,1,14,4,0,6,2,5] [] [] t225184 = true := by
  decide +kernel
def t225183 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t225183_ok : checkTreeNode 11 72 15 [3,9,10,1,0,4,0,6,2,5] [14] [] t225183 = true := by
  decide +kernel
def t225182 : CertTree := (.conflictDup 2 5 7 10)
theorem t225182_ok : checkTreeNode 11 72 15 [3,7,14,1,4,12,9,11,2,6] [] [] t225182 = true := by
  decide +kernel
def t225181 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225181_ok : checkTreeNode 11 72 15 [3,7,0,1,4,12,9,11,2,6] [14] [] t225181 = true := by
  decide +kernel
def t225180 : CertTree := (.conflictDup 1 4 7 10)
theorem t225180_ok : checkTreeNode 11 72 15 [3,4,14,1,9,12,5,11,2,6] [] [] t225180 = true := by
  decide +kernel
def t225179 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225179_ok : checkTreeNode 11 72 15 [3,4,0,1,9,12,5,11,2,6] [14] [] t225179 = true := by
  decide +kernel
def t225178 : CertTree := (.advance 3 6 t228177)
theorem t225178_ok : checkTreeNode 11 72 15 [3,4,0,1,9,5,12,11,2,6] [] [] t225178 = true := by
  dsimp only [t225178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228177_ok]
  decide +kernel
def t218808 : CertTree := (.branch false t225183 [(4,t225184),(6,t225185)])
theorem t218808_ok : checkTreeNode 11 72 14 [3,9,10,1,0,4,0,6,2,5] [] [] t218808 = true := by
  dsimp only [t218808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225183_ok,t225184_ok,t225185_ok]
  decide +kernel
def t218807 : CertTree := (.conflictDup 0 4 6 8)
theorem t218807_ok : checkTreeNode 11 72 14 [3,6,11,1,0,4,13,8,2,5] [] [] t218807 = true := by
  decide +kernel
def t218806 : CertTree := (.conflictDup 1 3 4 6)
theorem t218806_ok : checkTreeNode 11 72 14 [3,6,11,1,13,4,0,8,2,5] [] [] t218806 = true := by
  decide +kernel
def t218805 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t218805_ok : checkTreeNode 11 72 14 [3,6,11,1,0,4,0,8,2,5] [13] [] t218805 = true := by
  decide +kernel
def t218804 : CertTree := (.conflictDup 3 6 7 9)
theorem t218804_ok : checkTreeNode 11 72 14 [3,6,0,1,10,4,8,13,2,5] [] [] t218804 = true := by
  decide +kernel
def t218803 : CertTree := (.conflictDup 0 3 4 7)
theorem t218803_ok : checkTreeNode 11 72 14 [3,6,13,1,10,4,8,0,2,5] [] [] t218803 = true := by
  decide +kernel
def t218802 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218802_ok : checkTreeNode 11 72 14 [3,6,0,1,10,4,8,0,2,5] [13] [] t218802 = true := by
  decide +kernel
def t218801 : CertTree := (.conflictDup 0 4 7 10)
theorem t218801_ok : checkTreeNode 11 72 14 [3,6,10,1,0,4,8,13,2,5] [] [] t218801 = true := by
  decide +kernel
def t218800 : CertTree := (.conflictDup 1 4 4 6)
theorem t218800_ok : checkTreeNode 11 72 14 [3,6,10,1,13,4,8,0,2,5] [] [] t218800 = true := by
  decide +kernel
def t218799 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218799_ok : checkTreeNode 11 72 14 [3,6,10,1,0,4,8,0,2,5] [13] [] t218799 = true := by
  decide +kernel
def t218798 : CertTree := (.branch false t225181 [(2,t225182)])
theorem t218798_ok : checkTreeNode 11 72 14 [3,7,0,1,4,12,9,11,2,6] [] [] t218798 = true := by
  dsimp only [t218798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225181_ok,t225182_ok]
  decide +kernel
def t218797 : CertTree := (.branch false t225179 [(2,t225180)])
theorem t218797_ok : checkTreeNode 11 72 14 [3,4,0,1,9,12,5,11,2,6] [] [] t218797 = true := by
  dsimp only [t218797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225179_ok,t225180_ok]
  decide +kernel
def t218796 : CertTree := (.advance 4 6 t225178)
theorem t218796_ok : checkTreeNode 11 72 14 [3,4,0,1,9,5,12,11,2,6] [] [] t218796 = true := by
  dsimp only [t218796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225178_ok]
  decide +kernel
def t204818 : CertTree := (.conflictDup 1 3 6 9)
theorem t204818_ok : checkTreeNode 11 72 13 [3,11,9,1,0,4,12,6,2,5] [] [] t204818 = true := by
  decide +kernel
def t204817 : CertTree := (.conflictDup 3 5 7 10)
theorem t204817_ok : checkTreeNode 11 72 13 [3,11,9,1,12,4,0,6,2,5] [] [] t204817 = true := by
  decide +kernel
def t204816 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t204816_ok : checkTreeNode 11 72 13 [3,11,9,1,0,4,0,6,2,5] [12] [] t204816 = true := by
  decide +kernel
def t204815 : CertTree := (.advance 7 10 t218808)
theorem t204815_ok : checkTreeNode 11 72 13 [3,9,10,1,0,4,0,6,2,5] [] [] t204815 = true := by
  dsimp only [t204815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218808_ok]
  decide +kernel
def t204814 : CertTree := (.branch false t218805 [(4,t218806),(6,t218807)])
theorem t204814_ok : checkTreeNode 11 72 13 [3,6,11,1,0,4,0,8,2,5] [] [] t204814 = true := by
  dsimp only [t204814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218805_ok,t218806_ok,t218807_ok]
  decide +kernel
def t204813 : CertTree := (.branch false t218802 [(2,t218803),(7,t218804)])
theorem t204813_ok : checkTreeNode 11 72 13 [3,6,0,1,10,4,8,0,2,5] [] [] t204813 = true := by
  dsimp only [t204813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218802_ok,t218803_ok,t218804_ok]
  decide +kernel
def t204812 : CertTree := (.branch false t218799 [(4,t218800),(7,t218801)])
theorem t204812_ok : checkTreeNode 11 72 13 [3,6,10,1,0,4,8,0,2,5] [] [] t204812 = true := by
  dsimp only [t204812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218799_ok,t218800_ok,t218801_ok]
  decide +kernel
def t204811 : CertTree := (.advance 7 9 t218798)
theorem t204811_ok : checkTreeNode 11 72 13 [3,7,0,1,4,12,9,11,2,6] [] [] t204811 = true := by
  dsimp only [t204811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218798_ok]
  decide +kernel
def t204810 : CertTree := (.conflictDup 1 3 7 10)
theorem t204810_ok : checkTreeNode 11 72 13 [3,7,12,1,4,0,9,11,2,6] [] [] t204810 = true := by
  decide +kernel
def t204809 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204809_ok : checkTreeNode 11 72 13 [3,7,0,1,4,0,9,11,2,6] [12] [] t204809 = true := by
  decide +kernel
def t204808 : CertTree := (.conflictDup 5 7 7 10)
theorem t204808_ok : checkTreeNode 11 72 13 [3,7,0,1,4,11,9,12,2,6] [] [] t204808 = true := by
  decide +kernel
def t204807 : CertTree := (.conflictDup 1 4 5 7)
theorem t204807_ok : checkTreeNode 11 72 13 [3,7,12,1,4,11,9,0,2,6] [] [] t204807 = true := by
  decide +kernel
def t204806 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204806_ok : checkTreeNode 11 72 13 [3,7,0,1,4,11,9,0,2,6] [12] [] t204806 = true := by
  decide +kernel
def t204805 : CertTree := (.conflictDup 3 6 7 10)
theorem t204805_ok : checkTreeNode 11 72 13 [3,4,0,1,10,9,5,12,2,6] [] [] t204805 = true := by
  decide +kernel
def t204804 : CertTree := (.conflictDup 0 3 4 6)
theorem t204804_ok : checkTreeNode 11 72 13 [3,4,12,1,10,9,5,0,2,6] [] [] t204804 = true := by
  decide +kernel
def t204803 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204803_ok : checkTreeNode 11 72 13 [3,4,0,1,10,9,5,0,2,6] [12] [] t204803 = true := by
  decide +kernel
def t204802 : CertTree := (.advance 7 9 t218797)
theorem t204802_ok : checkTreeNode 11 72 13 [3,4,0,1,9,12,5,11,2,6] [] [] t204802 = true := by
  dsimp only [t204802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218797_ok]
  decide +kernel
def t204801 : CertTree := (.conflictDup 0 3 7 10)
theorem t204801_ok : checkTreeNode 11 72 13 [3,4,12,1,9,0,5,11,2,6] [] [] t204801 = true := by
  decide +kernel
def t204800 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204800_ok : checkTreeNode 11 72 13 [3,4,0,1,9,0,5,11,2,6] [12] [] t204800 = true := by
  decide +kernel
def t204799 : CertTree := (.conflictDup 4 6 7 10)
theorem t204799_ok : checkTreeNode 11 72 13 [3,4,0,1,9,11,5,12,2,6] [] [] t204799 = true := by
  decide +kernel
def t204798 : CertTree := (.conflictDup 1 3 5 7)
theorem t204798_ok : checkTreeNode 11 72 13 [3,4,12,1,9,11,5,0,2,6] [] [] t204798 = true := by
  decide +kernel
def t204797 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204797_ok : checkTreeNode 11 72 13 [3,4,0,1,9,11,5,0,2,6] [12] [] t204797 = true := by
  decide +kernel
def t204796 : CertTree := (.conflictDup 4 6 7 10)
theorem t204796_ok : checkTreeNode 11 72 13 [3,4,0,1,12,5,10,9,2,6] [] [] t204796 = true := by
  decide +kernel
def t204795 : CertTree := (.conflictDup 1 4 7 10)
theorem t204795_ok : checkTreeNode 11 72 13 [3,4,12,1,0,5,10,9,2,6] [] [] t204795 = true := by
  decide +kernel
def t204794 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204794_ok : checkTreeNode 11 72 13 [3,4,0,1,0,5,10,9,2,6] [12] [] t204794 = true := by
  decide +kernel
def t204793 : CertTree := (.conflictDup 5 7 7 9)
theorem t204793_ok : checkTreeNode 11 72 13 [3,4,0,1,10,5,9,12,2,6] [] [] t204793 = true := by
  decide +kernel
def t204792 : CertTree := (.conflictDup 1 3 3 6)
theorem t204792_ok : checkTreeNode 11 72 13 [3,4,12,1,10,5,9,0,2,6] [] [] t204792 = true := by
  decide +kernel
def t204791 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204791_ok : checkTreeNode 11 72 13 [3,4,0,1,10,5,9,0,2,6] [12] [] t204791 = true := by
  decide +kernel
def t204790 : CertTree := (.advance 7 9 t218796)
theorem t204790_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,12,11,2,6] [] [] t204790 = true := by
  dsimp only [t204790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218796_ok]
  decide +kernel
def t204789 : CertTree := (.conflictDup 0 3 7 10)
theorem t204789_ok : checkTreeNode 11 72 13 [3,4,12,1,9,5,0,11,2,6] [] [] t204789 = true := by
  decide +kernel
def t204788 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204788_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,0,11,2,6] [12] [] t204788 = true := by
  decide +kernel
def t204787 : CertTree := (.conflictDup 4 6 7 9)
theorem t204787_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,11,12,2,6] [] [] t204787 = true := by
  decide +kernel
def t204786 : CertTree := (.conflictDup 1 3 5 7)
theorem t204786_ok : checkTreeNode 11 72 13 [3,4,12,1,9,5,11,0,2,6] [] [] t204786 = true := by
  decide +kernel
def t204785 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204785_ok : checkTreeNode 11 72 13 [3,4,0,1,9,5,11,0,2,6] [12] [] t204785 = true := by
  decide +kernel
def t179622 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t179622_ok : checkTreeNode 11 72 12 [3,0,9,1,0,4,11,6,2,5] [] [] t179622 = true := by
  decide +kernel
def t179621 : CertTree := (.dual 16 [(1,p 0x2a51cc24e5122082),(5,p 0x1ce70a1082)] [])
theorem t179621_ok : checkTreeNode 11 72 12 [3,0,9,1,11,4,0,6,2,5] [] [] t179621 = true := by
  decide +kernel
def t179620 : CertTree := (.branch false t204816 [(4,t204817),(6,t204818)])
theorem t179620_ok : checkTreeNode 11 72 12 [3,11,9,1,0,4,0,6,2,5] [] [] t179620 = true := by
  dsimp only [t179620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204816_ok,t204817_ok,t204818_ok]
  decide +kernel
def t179619 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t179619_ok : checkTreeNode 11 72 12 [3,0,9,1,0,4,0,6,2,5] [11] [] t179619 = true := by
  decide +kernel
def t179618 : CertTree := (.advance 0 2 t204815)
theorem t179618_ok : checkTreeNode 11 72 12 [3,9,10,1,0,4,0,6,2,5] [] [] t179618 = true := by
  dsimp only [t179618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204815_ok]
  decide +kernel
def t179617 : CertTree := (.conflictDup 5 7 7 10)
theorem t179617_ok : checkTreeNode 11 72 12 [3,6,0,1,0,4,11,8,2,5] [] [] t179617 = true := by
  decide +kernel
def t179616 : CertTree := (.conflictDup 4 6 7 10)
theorem t179616_ok : checkTreeNode 11 72 12 [3,6,0,1,11,4,0,8,2,5] [] [] t179616 = true := by
  decide +kernel
def t179615 : CertTree := (.advance 2 4 t204814)
theorem t179615_ok : checkTreeNode 11 72 12 [3,6,11,1,0,4,0,8,2,5] [] [] t179615 = true := by
  dsimp only [t179615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204814_ok]
  decide +kernel
def t179614 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179614_ok : checkTreeNode 11 72 12 [3,6,0,1,0,4,0,8,2,5] [11] [] t179614 = true := by
  decide +kernel
def t179613 : CertTree := (.advance 5 7 t204813)
theorem t179613_ok : checkTreeNode 11 72 12 [3,6,0,1,10,4,8,0,2,5] [] [] t179613 = true := by
  dsimp only [t179613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204813_ok]
  decide +kernel
def t179612 : CertTree := (.advance 5 7 t204812)
theorem t179612_ok : checkTreeNode 11 72 12 [3,6,10,1,0,4,8,0,2,5] [] [] t179612 = true := by
  dsimp only [t179612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204812_ok]
  decide +kernel
def t179611 : CertTree := (.conflictDup 5 7 7 10)
theorem t179611_ok : checkTreeNode 11 72 12 [3,6,0,1,0,4,11,5,2,8] [] [] t179611 = true := by
  decide +kernel
def t179610 : CertTree := (.conflictDup 4 6 7 10)
theorem t179610_ok : checkTreeNode 11 72 12 [3,6,0,1,11,4,0,5,2,8] [] [] t179610 = true := by
  decide +kernel
def t179609 : CertTree := (.dual 10001 [(833,p 0x2a49cc3462903146),(834,p 0x2641cc3462902946)] [])
theorem t179609_ok : checkTreeNode 11 72 12 [3,6,11,1,0,4,0,5,2,8] [] [] t179609 = true := by
  decide +kernel
def t179608 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179608_ok : checkTreeNode 11 72 12 [3,6,0,1,0,4,0,5,2,8] [11] [] t179608 = true := by
  decide +kernel
def t179607 : CertTree := (.branch false t204809 [(2,t204810),(5,t204811)])
theorem t179607_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,9,11,2,6] [] [] t179607 = true := by
  dsimp only [t179607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204809_ok,t204810_ok,t204811_ok]
  decide +kernel
def t179606 : CertTree := (.branch false t204806 [(2,t204807),(7,t204808)])
theorem t179606_ok : checkTreeNode 11 72 12 [3,7,0,1,4,11,9,0,2,6] [] [] t179606 = true := by
  dsimp only [t179606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204806_ok,t204807_ok,t204808_ok]
  decide +kernel
def t179605 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t179605_ok : checkTreeNode 11 72 12 [3,7,11,1,4,0,9,0,2,6] [] [] t179605 = true := by
  decide +kernel
def t179604 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179604_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,9,0,2,6] [11] [] t179604 = true := by
  decide +kernel
def t179603 : CertTree := (.branch false t204803 [(2,t204804),(7,t204805)])
theorem t179603_ok : checkTreeNode 11 72 12 [3,4,0,1,10,9,5,0,2,6] [] [] t179603 = true := by
  dsimp only [t179603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204803_ok,t204804_ok,t204805_ok]
  decide +kernel
def t179602 : CertTree := (.branch false t204800 [(2,t204801),(5,t204802)])
theorem t179602_ok : checkTreeNode 11 72 12 [3,4,0,1,9,0,5,11,2,6] [] [] t179602 = true := by
  dsimp only [t179602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204800_ok,t204801_ok,t204802_ok]
  decide +kernel
def t179601 : CertTree := (.branch false t204797 [(2,t204798),(7,t204799)])
theorem t179601_ok : checkTreeNode 11 72 12 [3,4,0,1,9,11,5,0,2,6] [] [] t179601 = true := by
  dsimp only [t179601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204797_ok,t204798_ok,t204799_ok]
  decide +kernel
def t179600 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t179600_ok : checkTreeNode 11 72 12 [3,4,11,1,9,0,5,0,2,6] [] [] t179600 = true := by
  decide +kernel
def t179599 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179599_ok : checkTreeNode 11 72 12 [3,4,0,1,9,0,5,0,2,6] [11] [] t179599 = true := by
  decide +kernel
def t179598 : CertTree := (.branch false t204794 [(2,t204795),(4,t204796)])
theorem t179598_ok : checkTreeNode 11 72 12 [3,4,0,1,0,5,10,9,2,6] [] [] t179598 = true := by
  dsimp only [t179598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204794_ok,t204795_ok,t204796_ok]
  decide +kernel
def t179597 : CertTree := (.conflictDup 3 5 7 9)
theorem t179597_ok : checkTreeNode 11 72 12 [3,4,0,1,11,5,9,10,2,6] [] [] t179597 = true := by
  decide +kernel
def t179596 : CertTree := (.conflictDup 0 3 7 10)
theorem t179596_ok : checkTreeNode 11 72 12 [3,4,11,1,0,5,9,10,2,6] [] [] t179596 = true := by
  decide +kernel
def t179595 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179595_ok : checkTreeNode 11 72 12 [3,4,0,1,0,5,9,10,2,6] [11] [] t179595 = true := by
  decide +kernel
def t179594 : CertTree := (.branch false t204791 [(2,t204792),(7,t204793)])
theorem t179594_ok : checkTreeNode 11 72 12 [3,4,0,1,10,5,9,0,2,6] [] [] t179594 = true := by
  dsimp only [t179594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204791_ok,t204792_ok,t204793_ok]
  decide +kernel
def t179593 : CertTree := (.branch false t204788 [(2,t204789),(6,t204790)])
theorem t179593_ok : checkTreeNode 11 72 12 [3,4,0,1,9,5,0,11,2,6] [] [] t179593 = true := by
  dsimp only [t179593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204788_ok,t204789_ok,t204790_ok]
  decide +kernel
def t179592 : CertTree := (.branch false t204785 [(2,t204786),(7,t204787)])
theorem t179592_ok : checkTreeNode 11 72 12 [3,4,0,1,9,5,11,0,2,6] [] [] t179592 = true := by
  dsimp only [t179592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204785_ok,t204786_ok,t204787_ok]
  decide +kernel
def t179591 : CertTree := (.conflictDup 1 3 3 6)
theorem t179591_ok : checkTreeNode 11 72 12 [3,4,11,1,9,5,0,0,2,6] [] [] t179591 = true := by
  decide +kernel
def t179590 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179590_ok : checkTreeNode 11 72 12 [3,4,0,1,9,5,0,0,2,6] [11] [] t179590 = true := by
  decide +kernel
def t145867 : CertTree := (.branch false t179619 [(1,t179620),(4,t179621),(6,t179622)])
theorem t145867_ok : checkTreeNode 11 72 11 [3,0,9,1,0,4,0,6,2,5] [] [] t145867 = true := by
  dsimp only [t145867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179619_ok,t179620_ok,t179621_ok,t179622_ok]
  decide +kernel
def t145866 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t145866_ok : checkTreeNode 11 72 11 [3,9,0,1,0,4,10,6,2,5] [] [] t145866 = true := by
  decide +kernel
def t145865 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t145865_ok : checkTreeNode 11 72 11 [3,9,0,1,10,4,0,6,2,5] [] [] t145865 = true := by
  decide +kernel
def t145864 : CertTree := (.advance 2 4 t179618)
theorem t145864_ok : checkTreeNode 11 72 11 [3,9,10,1,0,4,0,6,2,5] [] [] t145864 = true := by
  dsimp only [t145864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179618_ok]
  decide +kernel
def t145863 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145863_ok : checkTreeNode 11 72 11 [3,9,0,1,0,4,0,6,2,5] [10] [] t145863 = true := by
  decide +kernel
def t145862 : CertTree := (.branch false t179614 [(2,t179615),(4,t179616),(6,t179617)])
theorem t145862_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,0,8,2,5] [] [] t145862 = true := by
  dsimp only [t145862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179614_ok,t179615_ok,t179616_ok,t179617_ok]
  decide +kernel
def t145861 : CertTree := (.conflictDup 5 7 7 9)
theorem t145861_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,8,10,2,5] [] [] t145861 = true := by
  decide +kernel
def t145860 : CertTree := (.advance 3 5 t179613)
theorem t145860_ok : checkTreeNode 11 72 11 [3,6,0,1,10,4,8,0,2,5] [] [] t145860 = true := by
  dsimp only [t145860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179613_ok]
  decide +kernel
def t145859 : CertTree := (.advance 2 4 t179612)
theorem t145859_ok : checkTreeNode 11 72 11 [3,6,10,1,0,4,8,0,2,5] [] [] t145859 = true := by
  dsimp only [t145859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179612_ok]
  decide +kernel
def t145858 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145858_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,8,0,2,5] [10] [] t145858 = true := by
  decide +kernel
def t145857 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t145857_ok : checkTreeNode 11 72 11 [3,9,0,1,0,4,10,5,2,6] [] [] t145857 = true := by
  decide +kernel
def t145856 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t145856_ok : checkTreeNode 11 72 11 [3,9,0,1,10,4,0,5,2,6] [] [] t145856 = true := by
  decide +kernel
def t145855 : CertTree := (.dual 10001 [(833,p 0x2a49cc3462903146),(834,p 0x2641cc3462902946)] [])
theorem t145855_ok : checkTreeNode 11 72 11 [3,9,10,1,0,4,0,5,2,6] [] [] t145855 = true := by
  decide +kernel
def t145854 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145854_ok : checkTreeNode 11 72 11 [3,9,0,1,0,4,0,5,2,6] [10] [] t145854 = true := by
  decide +kernel
def t145853 : CertTree := (.branch false t179608 [(2,t179609),(4,t179610),(6,t179611)])
theorem t145853_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,0,5,2,8] [] [] t145853 = true := by
  dsimp only [t145853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179608_ok,t179609_ok,t179610_ok,t179611_ok]
  decide +kernel
def t145852 : CertTree := (.conflictDup 0 2 7 9)
theorem t145852_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,7,10,2,6] [] [] t145852 = true := by
  decide +kernel
def t145851 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t145851_ok : checkTreeNode 11 72 11 [3,9,0,1,4,10,7,0,2,6] [] [] t145851 = true := by
  decide +kernel
def t145850 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t145850_ok : checkTreeNode 11 72 11 [3,9,10,1,4,0,7,0,2,6] [] [] t145850 = true := by
  decide +kernel
def t145849 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t145849_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,7,0,2,6] [10] [] t145849 = true := by
  decide +kernel
def t145848 : CertTree := (.branch false t179604 [(2,t179605),(5,t179606),(7,t179607)])
theorem t145848_ok : checkTreeNode 11 72 11 [3,7,0,1,4,0,9,0,2,6] [] [] t145848 = true := by
  dsimp only [t145848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179604_ok,t179605_ok,t179606_ok,t179607_ok]
  decide +kernel
def t145847 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t145847_ok : checkTreeNode 11 72 11 [3,4,0,1,0,10,5,9,2,6] [] [] t145847 = true := by
  decide +kernel
def t145846 : CertTree := (.conflictDup 3 5 7 9)
theorem t145846_ok : checkTreeNode 11 72 11 [3,4,0,1,10,0,5,9,2,6] [] [] t145846 = true := by
  decide +kernel
def t145845 : CertTree := (.conflictDup 0 3 7 10)
theorem t145845_ok : checkTreeNode 11 72 11 [3,4,10,1,0,0,5,9,2,6] [] [] t145845 = true := by
  decide +kernel
def t145844 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145844_ok : checkTreeNode 11 72 11 [3,4,0,1,0,0,5,9,2,6] [10] [] t145844 = true := by
  decide +kernel
def t145843 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t145843_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,5,10,2,6] [] [] t145843 = true := by
  decide +kernel
def t145842 : CertTree := (.advance 3 5 t179603)
theorem t145842_ok : checkTreeNode 11 72 11 [3,4,0,1,10,9,5,0,2,6] [] [] t145842 = true := by
  dsimp only [t145842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179603_ok]
  decide +kernel
def t145841 : CertTree := (.conflictDup 1 3 5 7)
theorem t145841_ok : checkTreeNode 11 72 11 [3,4,10,1,0,9,5,0,2,6] [] [] t145841 = true := by
  decide +kernel
def t145840 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145840_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,5,0,2,6] [10] [] t145840 = true := by
  decide +kernel
def t145839 : CertTree := (.branch false t179599 [(2,t179600),(5,t179601),(7,t179602)])
theorem t145839_ok : checkTreeNode 11 72 11 [3,4,0,1,9,0,5,0,2,6] [] [] t145839 = true := by
  dsimp only [t145839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179599_ok,t179600_ok,t179601_ok,t179602_ok]
  decide +kernel
def t145838 : CertTree := (.advance 7 9 t179598)
theorem t145838_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,10,9,2,6] [] [] t145838 = true := by
  dsimp only [t145838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179598_ok]
  decide +kernel
def t145837 : CertTree := (.conflictDup 3 5 7 9)
theorem t145837_ok : checkTreeNode 11 72 11 [3,4,0,1,10,5,0,9,2,6] [] [] t145837 = true := by
  decide +kernel
def t145836 : CertTree := (.conflictDup 0 3 7 10)
theorem t145836_ok : checkTreeNode 11 72 11 [3,4,10,1,0,5,0,9,2,6] [] [] t145836 = true := by
  decide +kernel
def t145835 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145835_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,0,9,2,6] [10] [] t145835 = true := by
  decide +kernel
def t145834 : CertTree := (.branch false t179595 [(2,t179596),(4,t179597)])
theorem t145834_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,9,10,2,6] [] [] t145834 = true := by
  dsimp only [t145834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179595_ok,t179596_ok,t179597_ok]
  decide +kernel
def t145833 : CertTree := (.advance 3 5 t179594)
theorem t145833_ok : checkTreeNode 11 72 11 [3,4,0,1,10,5,9,0,2,6] [] [] t145833 = true := by
  dsimp only [t145833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179594_ok]
  decide +kernel
def t145832 : CertTree := (.conflictDup 1 3 5 7)
theorem t145832_ok : checkTreeNode 11 72 11 [3,4,10,1,0,5,9,0,2,6] [] [] t145832 = true := by
  decide +kernel
def t145831 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145831_ok : checkTreeNode 11 72 11 [3,4,0,1,0,5,9,0,2,6] [10] [] t145831 = true := by
  decide +kernel
def t145830 : CertTree := (.branch false t179590 [(2,t179591),(6,t179592),(7,t179593)])
theorem t145830_ok : checkTreeNode 11 72 11 [3,4,0,1,9,5,0,0,2,6] [] [] t145830 = true := by
  dsimp only [t145830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179590_ok,t179591_ok,t179592_ok,t179593_ok]
  decide +kernel
def t106790 : CertTree := (.conflictDup 5 7 7 10)
theorem t106790_ok : checkTreeNode 11 72 10 [3,0,0,1,0,4,9,6,2,5] [] [] t106790 = true := by
  decide +kernel
def t106789 : CertTree := (.conflictDup 4 6 7 10)
theorem t106789_ok : checkTreeNode 11 72 10 [3,0,0,1,9,4,0,6,2,5] [] [] t106789 = true := by
  decide +kernel
def t106788 : CertTree := (.advance 2 4 t145867)
theorem t106788_ok : checkTreeNode 11 72 10 [3,0,9,1,0,4,0,6,2,5] [] [] t106788 = true := by
  dsimp only [t106788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145867_ok]
  decide +kernel
def t106787 : CertTree := (.branch false t145863 [(2,t145864),(4,t145865),(6,t145866)])
theorem t106787_ok : checkTreeNode 11 72 10 [3,9,0,1,0,4,0,6,2,5] [] [] t106787 = true := by
  dsimp only [t106787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145863_ok,t145864_ok,t145865_ok,t145866_ok]
  decide +kernel
def t106786 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106786_ok : checkTreeNode 11 72 10 [3,0,0,1,0,4,0,6,2,5] [9] [] t106786 = true := by
  decide +kernel
def t106785 : CertTree := (.conflictDup 0 2 7 9)
theorem t106785_ok : checkTreeNode 11 72 10 [3,8,0,1,0,4,6,9,2,5] [] [] t106785 = true := by
  decide +kernel
def t106784 : CertTree := (.conflictDup 3 5 5 7)
theorem t106784_ok : checkTreeNode 11 72 10 [3,8,0,1,9,4,6,0,2,5] [] [] t106784 = true := by
  decide +kernel
def t106783 : CertTree := (.conflictDup 2 4 5 7)
theorem t106783_ok : checkTreeNode 11 72 10 [3,8,9,1,0,4,6,0,2,5] [] [] t106783 = true := by
  decide +kernel
def t106782 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106782_ok : checkTreeNode 11 72 10 [3,8,0,1,0,4,6,0,2,5] [9] [] t106782 = true := by
  decide +kernel
def t106781 : CertTree := (.advance 7 9 t145862)
theorem t106781_ok : checkTreeNode 11 72 10 [3,6,0,1,0,4,0,8,2,5] [] [] t106781 = true := by
  dsimp only [t106781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145862_ok]
  decide +kernel
def t106780 : CertTree := (.branch false t145858 [(2,t145859),(4,t145860),(7,t145861)])
theorem t106780_ok : checkTreeNode 11 72 10 [3,6,0,1,0,4,8,0,2,5] [] [] t106780 = true := by
  dsimp only [t106780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145858_ok,t145859_ok,t145860_ok,t145861_ok]
  decide +kernel
def t106779 : CertTree := (.conflictDup 5 7 7 10)
theorem t106779_ok : checkTreeNode 11 72 10 [3,0,0,1,0,4,9,5,2,6] [] [] t106779 = true := by
  decide +kernel
def t106778 : CertTree := (.conflictDup 4 6 7 10)
theorem t106778_ok : checkTreeNode 11 72 10 [3,0,0,1,9,4,0,5,2,6] [] [] t106778 = true := by
  decide +kernel
def t106777 : CertTree := (.dual 10002 [(833,p 0x1528e61a314818a3122082),(834,p 0x131ce61a314818a3122082)] [])
theorem t106777_ok : checkTreeNode 11 72 10 [3,0,9,1,0,4,0,5,2,6] [] [] t106777 = true := by
  decide +kernel
def t106776 : CertTree := (.branch false t145854 [(2,t145855),(4,t145856),(6,t145857)])
theorem t106776_ok : checkTreeNode 11 72 10 [3,9,0,1,0,4,0,5,2,6] [] [] t106776 = true := by
  dsimp only [t106776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145854_ok,t145855_ok,t145856_ok,t145857_ok]
  decide +kernel
def t106775 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106775_ok : checkTreeNode 11 72 10 [3,0,0,1,0,4,0,5,2,6] [9] [] t106775 = true := by
  decide +kernel
def t106774 : CertTree := (.advance 8 10 t145853)
theorem t106774_ok : checkTreeNode 11 72 10 [3,6,0,1,0,4,0,5,2,8] [] [] t106774 = true := by
  dsimp only [t106774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145853_ok]
  decide +kernel
def t106773 : CertTree := (.dual 42 [(1,p 0xa9262893106962882),(4,p 0x88e62873105962082)] [])
theorem t106773_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,7,9,2,6] [] [] t106773 = true := by
  decide +kernel
def t106772 : CertTree := (.dual 33 [(2,p 0x2a520e29061282894107962882),(1,p 0xa9483884187962882)] [])
theorem t106772_ok : checkTreeNode 11 72 10 [3,0,0,1,4,9,7,0,2,6] [] [] t106772 = true := by
  decide +kernel
def t106771 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t106771_ok : checkTreeNode 11 72 10 [3,0,9,1,4,0,7,0,2,6] [] [] t106771 = true := by
  decide +kernel
def t106770 : CertTree := (.branch false t145849 [(2,t145850),(5,t145851),(7,t145852)])
theorem t106770_ok : checkTreeNode 11 72 10 [3,9,0,1,4,0,7,0,2,6] [] [] t106770 = true := by
  dsimp only [t106770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145849_ok,t145850_ok,t145851_ok,t145852_ok]
  decide +kernel
def t106769 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t106769_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,7,0,2,6] [9] [] t106769 = true := by
  decide +kernel
def t106768 : CertTree := (.dual 10 [(1,p 0x153c7314398834518828c2),(3,p 0x1e318c)] [])
theorem t106768_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,0,9,2,6] [] [] t106768 = true := by
  decide +kernel
def t106767 : CertTree := (.advance 0 2 t145848)
theorem t106767_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,9,0,2,6] [] [] t106767 = true := by
  dsimp only [t106767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145848_ok]
  decide +kernel
def t106766 : CertTree := (.dual 20 [(2,p 0x2aa90730739439c834518828c2),(3,p 0x2639ce),(1,p 0x39ce)] [])
theorem t106766_ok : checkTreeNode 11 72 10 [3,7,0,1,4,9,0,0,2,6] [] [] t106766 = true := by
  decide +kernel
def t106765 : CertTree := (.conflictDup 0 2 2 4)
theorem t106765_ok : checkTreeNode 11 72 10 [3,7,9,1,4,0,0,0,2,6] [] [] t106765 = true := by
  decide +kernel
def t106764 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106764_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,0,0,2,6] [9] [] t106764 = true := by
  decide +kernel
def t106763 : CertTree := (.branch false t145844 [(2,t145845),(4,t145846),(5,t145847)])
theorem t106763_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,5,9,2,6] [] [] t106763 = true := by
  dsimp only [t106763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145844_ok,t145845_ok,t145846_ok,t145847_ok]
  decide +kernel
def t106762 : CertTree := (.branch false t145840 [(2,t145841),(4,t145842),(7,t145843)])
theorem t106762_ok : checkTreeNode 11 72 10 [3,4,0,1,0,9,5,0,2,6] [] [] t106762 = true := by
  dsimp only [t106762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145840_ok,t145841_ok,t145842_ok,t145843_ok]
  decide +kernel
def t106761 : CertTree := (.advance 3 5 t145839)
theorem t106761_ok : checkTreeNode 11 72 10 [3,4,0,1,9,0,5,0,2,6] [] [] t106761 = true := by
  dsimp only [t106761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145839_ok]
  decide +kernel
def t106760 : CertTree := (.dual 5 [(1,p 0xa92838f3452902946),(1,p 0x1a294a),(1,p 0x318c)] [])
theorem t106760_ok : checkTreeNode 11 72 10 [3,4,9,1,0,0,5,0,2,6] [] [] t106760 = true := by
  decide +kernel
def t106759 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106759_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,5,0,2,6] [9] [] t106759 = true := by
  decide +kernel
def t106758 : CertTree := (.branch false t145835 [(2,t145836),(4,t145837),(6,t145838)])
theorem t106758_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,0,9,2,6] [] [] t106758 = true := by
  dsimp only [t106758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145835_ok,t145836_ok,t145837_ok,t145838_ok]
  decide +kernel
def t106757 : CertTree := (.branch false t145831 [(2,t145832),(4,t145833),(7,t145834)])
theorem t106757_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,9,0,2,6] [] [] t106757 = true := by
  dsimp only [t106757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145831_ok,t145832_ok,t145833_ok,t145834_ok]
  decide +kernel
def t106756 : CertTree := (.advance 3 5 t145830)
theorem t106756_ok : checkTreeNode 11 72 10 [3,4,0,1,9,5,0,0,2,6] [] [] t106756 = true := by
  dsimp only [t106756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145830_ok]
  decide +kernel
def t106755 : CertTree := (.dual 10000 [(2222,p 0xa9e39cc3452902946),(1111,p 0x153c7398294a),(3334,p 0x39ce)] [])
theorem t106755_ok : checkTreeNode 11 72 10 [3,4,9,1,0,5,0,0,2,6] [] [] t106755 = true := by
  decide +kernel
def t106754 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106754_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,0,0,2,6] [9] [] t106754 = true := by
  decide +kernel
def t67478 : CertTree := (.branch false t106786 [(1,t106787),(2,t106788),(4,t106789),(6,t106790)])
theorem t67478_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,0,6,2,5] [] [] t67478 = true := by
  dsimp only [t67478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106786_ok,t106787_ok,t106788_ok,t106789_ok,t106790_ok]
  decide +kernel
def t67477 : CertTree := (.conflictDup 5 7 7 9)
theorem t67477_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,6,8,2,5] [] [] t67477 = true := by
  decide +kernel
def t67476 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t67476_ok : checkTreeNode 11 72 9 [3,0,0,1,8,4,6,0,2,5] [] [] t67476 = true := by
  decide +kernel
def t67475 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394818a3122082),(2,p 0x1084)] [])
theorem t67475_ok : checkTreeNode 11 72 9 [3,0,8,1,0,4,6,0,2,5] [] [] t67475 = true := by
  decide +kernel
def t67474 : CertTree := (.branch false t106782 [(2,t106783),(4,t106784),(7,t106785)])
theorem t67474_ok : checkTreeNode 11 72 9 [3,8,0,1,0,4,6,0,2,5] [] [] t67474 = true := by
  dsimp only [t67474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106782_ok,t106783_ok,t106784_ok,t106785_ok]
  decide +kernel
def t67473 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t67473_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,6,0,2,5] [8] [] t67473 = true := by
  decide +kernel
def t67472 : CertTree := (.advance 0 2 t106781)
theorem t67472_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,0,8,2,5] [] [] t67472 = true := by
  dsimp only [t67472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106781_ok]
  decide +kernel
def t67471 : CertTree := (.advance 0 2 t106780)
theorem t67471_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,8,0,2,5] [] [] t67471 = true := by
  dsimp only [t67471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106780_ok]
  decide +kernel
def t67470 : CertTree := (.conflictDup 0 2 3 5)
theorem t67470_ok : checkTreeNode 11 72 9 [3,6,0,1,8,4,0,0,2,5] [] [] t67470 = true := by
  decide +kernel
def t67469 : CertTree := (.conflictDup 0 2 2 4)
theorem t67469_ok : checkTreeNode 11 72 9 [3,6,8,1,0,4,0,0,2,5] [] [] t67469 = true := by
  decide +kernel
def t67468 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67468_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,0,0,2,5] [8] [] t67468 = true := by
  decide +kernel
def t67467 : CertTree := (.branch false t106775 [(1,t106776),(2,t106777),(4,t106778),(6,t106779)])
theorem t67467_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,0,5,2,6] [] [] t67467 = true := by
  dsimp only [t67467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106775_ok,t106776_ok,t106777_ok,t106778_ok,t106779_ok]
  decide +kernel
def t67466 : CertTree := (.advance 0 2 t106774)
theorem t67466_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,0,5,2,8] [] [] t67466 = true := by
  dsimp only [t67466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106774_ok]
  decide +kernel
def t67465 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t67465_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,8,5,2,0] [] [] t67465 = true := by
  decide +kernel
def t67464 : CertTree := (.conflictDup 0 2 3 5)
theorem t67464_ok : checkTreeNode 11 72 9 [3,6,0,1,8,4,0,5,2,0] [] [] t67464 = true := by
  decide +kernel
def t67463 : CertTree := (.conflictDup 0 2 2 4)
theorem t67463_ok : checkTreeNode 11 72 9 [3,6,8,1,0,4,0,5,2,0] [] [] t67463 = true := by
  decide +kernel
def t67462 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t67462_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,0,5,2,0] [8] [] t67462 = true := by
  decide +kernel
def t67461 : CertTree := (.branch false t106769 [(1,t106770),(2,t106771),(5,t106772),(7,t106773)])
theorem t67461_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,7,0,2,6] [] [] t67461 = true := by
  dsimp only [t67461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106769_ok,t106770_ok,t106771_ok,t106772_ok,t106773_ok]
  decide +kernel
def t67460 : CertTree := (.branch false t106764 [(2,t106765),(5,t106766),(6,t106767),(7,t106768)])
theorem t67460_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,0,0,2,6] [] [] t67460 = true := by
  dsimp only [t67460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106764_ok,t106765_ok,t106766_ok,t106767_ok,t106768_ok]
  decide +kernel
def t67459 : CertTree := (.branch false t106759 [(2,t106760),(4,t106761),(5,t106762),(7,t106763)])
theorem t67459_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,5,0,2,6] [] [] t67459 = true := by
  dsimp only [t67459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106759_ok,t106760_ok,t106761_ok,t106762_ok,t106763_ok]
  decide +kernel
def t67458 : CertTree := (.branch false t106754 [(2,t106755),(4,t106756),(6,t106757),(7,t106758)])
theorem t67458_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,0,0,2,6] [] [] t67458 = true := by
  dsimp only [t67458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106754_ok,t106755_ok,t106756_ok,t106757_ok,t106758_ok]
  decide +kernel
def t36075 : CertTree := (.advance 7 9 t67478)
theorem t36075_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,0,6,2,5] [] [] t36075 = true := by
  dsimp only [t36075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67478_ok]
  decide +kernel
def t36074 : CertTree := (.branch false t67473 [(1,t67474),(2,t67475),(4,t67476),(7,t67477)])
theorem t36074_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,6,0,2,5] [] [] t36074 = true := by
  dsimp only [t36074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67473_ok,t67474_ok,t67475_ok,t67476_ok,t67477_ok]
  decide +kernel
def t36073 : CertTree := (.branch false t67468 [(2,t67469),(4,t67470),(6,t67471),(7,t67472)])
theorem t36073_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,0,0,2,5] [] [] t36073 = true := by
  dsimp only [t36073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67468_ok,t67469_ok,t67470_ok,t67471_ok,t67472_ok]
  decide +kernel
def t36072 : CertTree := (.advance 8 10 t67467)
theorem t36072_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,0,5,2,6] [] [] t36072 = true := by
  dsimp only [t36072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67467_ok]
  decide +kernel
def t36071 : CertTree := (.branch false t67462 [(2,t67463),(4,t67464),(6,t67465),(9,t67466)])
theorem t36071_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,0,5,2,0] [] [] t36071 = true := by
  dsimp only [t36071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67462_ok,t67463_ok,t67464_ok,t67465_ok,t67466_ok]
  decide +kernel
def t36070 : CertTree := (.dual 10000 [(3333,p 0x2668c628631058a1082),(3334,p 0x1084)] [])
theorem t36070_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,0,7,2,6] [] [] t36070 = true := by
  decide +kernel
def t36069 : CertTree := (.advance 8 10 t67461)
theorem t36069_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,7,0,2,6] [] [] t36069 = true := by
  dsimp only [t36069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67461_ok]
  decide +kernel
def t36068 : CertTree := (.dual 10002 [(323,p 0x55528e614728a39079a3082),(561,p 0x5531ce60e72873906962882),(64,p 0x54739c58a1082),(1078,p 0x131ce70a1082)] [])
theorem t36068_ok : checkTreeNode 11 72 8 [3,0,0,1,4,7,0,0,2,6] [] [] t36068 = true := by
  decide +kernel
def t36067 : CertTree := (.conflictDup 2 4 8 10)
theorem t36067_ok : checkTreeNode 11 72 8 [3,0,7,1,4,0,0,0,2,6] [] [] t36067 = true := by
  decide +kernel
def t36066 : CertTree := (.advance 8 10 t67460)
theorem t36066_ok : checkTreeNode 11 72 8 [3,7,0,1,4,0,0,0,2,6] [] [] t36066 = true := by
  dsimp only [t36066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67460_ok]
  decide +kernel
def t36065 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36065_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,0,0,2,6] [7] [] t36065 = true := by
  decide +kernel
def t36064 : CertTree := (.advance 8 10 t67459)
theorem t36064_ok : checkTreeNode 11 72 8 [3,4,0,1,0,0,5,0,2,6] [] [] t36064 = true := by
  dsimp only [t36064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67459_ok]
  decide +kernel
def t36063 : CertTree := (.advance 8 10 t67458)
theorem t36063_ok : checkTreeNode 11 72 8 [3,4,0,1,0,5,0,0,2,6] [] [] t36063 = true := by
  dsimp only [t36063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67458_ok]
  decide +kernel
def t16613 : CertTree := (.advance 8 10 t36075)
theorem t16613_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,6,2,5] [] [] t16613 = true := by
  dsimp only [t16613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36075_ok]
  decide +kernel
def t16612 : CertTree := (.advance 8 10 t36074)
theorem t16612_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,6,0,2,5] [] [] t16612 = true := by
  dsimp only [t16612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36074_ok]
  decide +kernel
def t16611 : CertTree := (.conflictDup 3 5 8 10)
theorem t16611_ok : checkTreeNode 11 72 7 [3,0,0,1,6,4,0,0,2,5] [] [] t16611 = true := by
  decide +kernel
def t16610 : CertTree := (.conflictDup 2 4 8 10)
theorem t16610_ok : checkTreeNode 11 72 7 [3,0,6,1,0,4,0,0,2,5] [] [] t16610 = true := by
  decide +kernel
def t16609 : CertTree := (.advance 8 10 t36073)
theorem t16609_ok : checkTreeNode 11 72 7 [3,6,0,1,0,4,0,0,2,5] [] [] t16609 = true := by
  dsimp only [t16609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36073_ok]
  decide +kernel
def t16608 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16608_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,0,2,5] [6] [] t16608 = true := by
  decide +kernel
def t16607 : CertTree := (.advance 7 9 t36072)
theorem t16607_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,5,2,6] [] [] t16607 = true := by
  dsimp only [t16607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36072_ok]
  decide +kernel
def t16606 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t16606_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,6,5,2,0] [] [] t16606 = true := by
  decide +kernel
def t16605 : CertTree := (.conflictDup 3 5 7 9)
theorem t16605_ok : checkTreeNode 11 72 7 [3,0,0,1,6,4,0,5,2,0] [] [] t16605 = true := by
  decide +kernel
def t16604 : CertTree := (.conflictDup 2 4 7 9)
theorem t16604_ok : checkTreeNode 11 72 7 [3,0,6,1,0,4,0,5,2,0] [] [] t16604 = true := by
  decide +kernel
def t16603 : CertTree := (.advance 7 9 t36071)
theorem t16603_ok : checkTreeNode 11 72 7 [3,6,0,1,0,4,0,5,2,0] [] [] t16603 = true := by
  dsimp only [t16603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36071_ok]
  decide +kernel
def t16602 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t16602_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,5,2,0] [6] [] t16602 = true := by
  decide +kernel
def t16601 : CertTree := (.conflictDup 0 2 8 10)
theorem t16601_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,0,2,6] [] [] t16601 = true := by
  decide +kernel
def t16600 : CertTree := (.conflictDup 0 2 7 9)
theorem t16600_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,6,2,0] [] [] t16600 = true := by
  decide +kernel
def t16599 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16599_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,6,0,2,0] [] [] t16599 = true := by
  decide +kernel
def t16598 : CertTree := (.dual 10 [(1,p 0x1529492aa92730739439c834518828c2),(1,p 0x1529492639ce)] [])
theorem t16598_ok : checkTreeNode 11 72 7 [3,5,0,1,6,4,0,0,2,0] [] [] t16598 = true := by
  decide +kernel
def t16597 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16597_ok : checkTreeNode 11 72 7 [3,5,6,1,0,4,0,0,2,0] [] [] t16597 = true := by
  decide +kernel
def t16596 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16596_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,0,2,0] [6] [] t16596 = true := by
  decide +kernel
def t16595 : CertTree := (.branch false t36065 [(1,t36066),(2,t36067),(5,t36068),(6,t36069),(7,t36070)])
theorem t16595_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,0,0,2,6] [] [] t16595 = true := by
  dsimp only [t16595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36065_ok,t36066_ok,t36067_ok,t36068_ok,t36069_ok,t36070_ok]
  decide +kernel
def t16594 : CertTree := (.dual 10004 [(455,p 0x2a529229482a88e62873106962882),(1818,p 0x2a529229482668c628631058a1082),(909,p 0xa94a48f18c60a1082),(454,p 0x1529490a1082)] [])
theorem t16594_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,0,6,2,0] [] [] t16594 = true := by
  decide +kernel
def t16593 : CertTree := (.dual 9998 [(357,p 0x2a529254a41ca9262893106962882),(714,p 0x2a529254a41c88e62873105962882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t16593_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,6,0,2,0] [] [] t16593 = true := by
  decide +kernel
def t16592 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t16592_ok : checkTreeNode 11 72 7 [3,0,0,1,4,6,0,0,2,0] [] [] t16592 = true := by
  decide +kernel
def t16591 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t16591_ok : checkTreeNode 11 72 7 [3,0,6,1,4,0,0,0,2,0] [] [] t16591 = true := by
  decide +kernel
def t16590 : CertTree := (.dual 10 [(1,p 0x2a52925554c7314398834518828c2),(1,p 0x54a52499e318c)] [])
theorem t16590_ok : checkTreeNode 11 72 7 [3,6,0,1,4,0,0,0,2,0] [] [] t16590 = true := by
  decide +kernel
def t16589 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t16589_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,0,0,2,0] [6] [] t16589 = true := by
  decide +kernel
def t16588 : CertTree := (.advance 0 2 t36064)
theorem t16588_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,5,0,2,6] [] [] t16588 = true := by
  dsimp only [t16588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36064_ok]
  decide +kernel
def t16587 : CertTree := (.dual 10002 [(417,p 0xa94a48a52099a314824418820c2),(1250,p 0xa94a48a52079a314824418820c2),(833,p 0x54a5246962948),(1667,p 0x1529491a294a)] [])
theorem t16587_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,5,6,2,0] [] [] t16587 = true := by
  decide +kernel
def t16586 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e39482c518820c2),(666,p 0x1529492a520e21061e39482c418820c2),(4667,p 0x5294)] [])
theorem t16586_ok : checkTreeNode 11 72 7 [3,4,0,1,0,6,5,0,2,0] [] [] t16586 = true := by
  decide +kernel
def t16585 : CertTree := (.conflictDup 0 2 3 5)
theorem t16585_ok : checkTreeNode 11 72 7 [3,4,0,1,6,0,5,0,2,0] [] [] t16585 = true := by
  decide +kernel
def t16584 : CertTree := (.conflictDup 0 2 2 4)
theorem t16584_ok : checkTreeNode 11 72 7 [3,4,6,1,0,0,5,0,2,0] [] [] t16584 = true := by
  decide +kernel
def t16583 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t16583_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,5,0,2,0] [6] [] t16583 = true := by
  decide +kernel
def t16582 : CertTree := (.advance 0 2 t36063)
theorem t16582_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,0,2,6] [] [] t16582 = true := by
  dsimp only [t16582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36063_ok]
  decide +kernel
def t16581 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16581_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,6,2,0] [] [] t16581 = true := by
  decide +kernel
def t16580 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e39482c518820c2),(666,p 0x1529492a520e21061e39482c418820c2),(4667,p 0x5294)] [])
theorem t16580_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,6,0,2,0] [] [] t16580 = true := by
  decide +kernel
def t16579 : CertTree := (.conflictDup 0 2 3 5)
theorem t16579_ok : checkTreeNode 11 72 7 [3,4,0,1,6,5,0,0,2,0] [] [] t16579 = true := by
  decide +kernel
def t16578 : CertTree := (.conflictDup 0 2 2 4)
theorem t16578_ok : checkTreeNode 11 72 7 [3,4,6,1,0,5,0,0,2,0] [] [] t16578 = true := by
  decide +kernel
def t16577 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16577_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,0,2,0] [6] [] t16577 = true := by
  decide +kernel
def t5832 : CertTree := (.branch false t16608 [(1,t16609),(2,t16610),(4,t16611),(6,t16612),(7,t16613)])
theorem t5832_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,0,2,5] [] [] t5832 = true := by
  dsimp only [t5832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16608_ok,t16609_ok,t16610_ok,t16611_ok,t16612_ok,t16613_ok]
  decide +kernel
def t5831 : CertTree := (.branch false t16602 [(1,t16603),(2,t16604),(4,t16605),(6,t16606),(9,t16607)])
theorem t5831_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,5,2,0] [] [] t5831 = true := by
  dsimp only [t5831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16602_ok,t16603_ok,t16604_ok,t16605_ok,t16606_ok,t16607_ok]
  decide +kernel
def t5830 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(2,p 0xa5281084)] [])
theorem t5830_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,5,0,2,0] [] [] t5830 = true := by
  decide +kernel
def t5829 : CertTree := (.dual 50 [(2,p 0x2a529255528e612728939069a2882),(1,p 0x2a529255520e60e72873906962882),(2,p 0x2a52925551ce60e72873905962882),(3,p 0xa94a4884201084),(2,p 0x14a5084201084),(3,p 0xa5281084),(17,p 0x5294)] [])
theorem t5829_ok : checkTreeNode 11 72 6 [3,0,0,1,5,4,0,0,2,0] [] [] t5829 = true := by
  decide +kernel
def t5828 : CertTree := (.dual 10000 [(385,p 0x2a529255524e61e39481ca3162882),(1153,p 0x2a529255320e61a314814a3122082),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t5828_ok : checkTreeNode 11 72 6 [3,0,5,1,0,4,0,0,2,0] [] [] t5828 = true := by
  decide +kernel
def t5827 : CertTree := (.branch false t16596 [(2,t16597),(4,t16598),(6,t16599),(7,t16600),(9,t16601)])
theorem t5827_ok : checkTreeNode 11 72 6 [3,5,0,1,0,4,0,0,2,0] [] [] t5827 = true := by
  dsimp only [t5827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16596_ok,t16597_ok,t16598_ok,t16599_ok,t16600_ok,t16601_ok]
  decide +kernel
def t5826 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t5826_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,0,2,0] [5] [] t5826 = true := by
  decide +kernel
def t5825 : CertTree := (.branch false t16589 [(1,t16590),(2,t16591),(5,t16592),(6,t16593),(7,t16594),(9,t16595)])
theorem t5825_ok : checkTreeNode 11 72 6 [3,0,0,1,4,0,0,0,2,0] [] [] t5825 = true := by
  dsimp only [t5825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16589_ok,t16590_ok,t16591_ok,t16592_ok,t16593_ok,t16594_ok,t16595_ok]
  decide +kernel
def t5824 : CertTree := (.conflictDup 0 2 8 10)
theorem t5824_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,0,2,5] [] [] t5824 = true := by
  decide +kernel
def t5823 : CertTree := (.conflictDup 0 2 7 9)
theorem t5823_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,5,2,0] [] [] t5823 = true := by
  decide +kernel
def t5822 : CertTree := (.branch false t16583 [(2,t16584),(4,t16585),(5,t16586),(7,t16587),(9,t16588)])
theorem t5822_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,5,0,2,0] [] [] t5822 = true := by
  dsimp only [t5822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16583_ok,t16584_ok,t16585_ok,t16586_ok,t16587_ok,t16588_ok]
  decide +kernel
def t5821 : CertTree := (.branch false t16577 [(2,t16578),(4,t16579),(6,t16580),(7,t16581),(9,t16582)])
theorem t5821_ok : checkTreeNode 11 72 6 [3,4,0,1,0,5,0,0,2,0] [] [] t5821 = true := by
  dsimp only [t5821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16577_ok,t16578_ok,t16579_ok,t16580_ok,t16581_ok,t16582_ok]
  decide +kernel
def t5820 : CertTree := (.dual 10001 [(154,p 0x2a52925554c7314398834618828c2),(769,p 0x2a52925554c731439882c518828c2),(154,p 0x2a529255544731439882c518828c2),(461,p 0x54a52499e318c),(308,p 0xa94a489420318c),(462,p 0x54a524318c),(3230,p 0x5294)] [])
theorem t5820_ok : checkTreeNode 11 72 6 [3,4,0,1,5,0,0,0,2,0] [] [] t5820 = true := by
  decide +kernel
def t5819 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t5819_ok : checkTreeNode 11 72 6 [3,4,5,1,0,0,0,0,2,0] [] [] t5819 = true := by
  decide +kernel
def t5818 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t5818_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,0,2,0] [5] [] t5818 = true := by
  decide +kernel
def t1598 : CertTree := (.branch false t5826 [(1,t5827),(2,t5828),(4,t5829),(6,t5830),(7,t5831),(9,t5832)])
theorem t1598_ok : checkTreeNode 11 72 5 [3,0,0,1,0,4,0,0,2,0] [] [] t1598 = true := by
  dsimp only [t1598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5826_ok,t5827_ok,t5828_ok,t5829_ok,t5830_ok,t5831_ok,t5832_ok]
  decide +kernel
def t1597 : CertTree := (.advance 3 5 t5825)
theorem t1597_ok : checkTreeNode 11 72 5 [3,0,0,1,4,0,0,0,2,0] [] [] t1597 = true := by
  dsimp only [t1597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5825_ok]
  decide +kernel
def t1596 : CertTree := (.dual 10000 [(385,p 0x54a524aaa99e39481ca3162882),(1153,p 0x54a524aa689a314814a3122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t1596_ok : checkTreeNode 11 72 5 [3,0,4,1,0,0,0,0,2,0] [] [] t1596 = true := by
  decide +kernel
def t1595 : CertTree := (.branch false t5818 [(2,t5819),(4,t5820),(5,t5821),(6,t5822),(7,t5823),(9,t5824)])
theorem t1595_ok : checkTreeNode 11 72 5 [3,4,0,1,0,0,0,0,2,0] [] [] t1595 = true := by
  dsimp only [t1595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5818_ok,t5819_ok,t5820_ok,t5821_ok,t5822_ok,t5823_ok,t5824_ok]
  decide +kernel
end Pure11L72
