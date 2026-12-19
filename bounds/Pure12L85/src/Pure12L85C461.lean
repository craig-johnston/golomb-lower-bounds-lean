import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186967 : CertTree := (.conflictDup 5 7 8 11)
theorem t186967_ok : checkTreeNode 12 85 14 [1,2,0,9,5,6,13,10,7,8,4] [] [] t186967 = true := by
  decide +kernel
def t186966 : CertTree := (.conflictDup 1 3 8 10)
theorem t186966_ok : checkTreeNode 12 85 14 [1,2,13,9,5,6,0,10,7,8,4] [] [] t186966 = true := by
  decide +kernel
def t186965 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186965_ok : checkTreeNode 12 85 14 [1,2,0,9,5,6,0,10,7,8,4] [13] [] t186965 = true := by
  decide +kernel
def t186964 : CertTree := (.conflictDup 3 6 7 9)
theorem t186964_ok : checkTreeNode 12 85 14 [1,2,0,9,5,6,10,13,7,8,4] [] [] t186964 = true := by
  decide +kernel
def t186963 : CertTree := (.conflictDup 1 3 8 10)
theorem t186963_ok : checkTreeNode 12 85 14 [1,2,13,9,5,6,10,0,7,8,4] [] [] t186963 = true := by
  decide +kernel
def t186962 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186962_ok : checkTreeNode 12 85 14 [1,2,0,9,5,6,10,0,7,8,4] [13] [] t186962 = true := by
  decide +kernel
def t186961 : CertTree := (.conflictDup 3 6 6 8)
theorem t186961_ok : checkTreeNode 12 85 14 [1,2,0,9,5,6,13,7,10,8,4] [] [] t186961 = true := by
  decide +kernel
def t186960 : CertTree := (.conflictDup 2 4 8 11)
theorem t186960_ok : checkTreeNode 12 85 14 [1,2,13,9,5,6,0,7,10,8,4] [] [] t186960 = true := by
  decide +kernel
def t186959 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186959_ok : checkTreeNode 12 85 14 [1,2,0,9,5,6,0,7,10,8,4] [13] [] t186959 = true := by
  decide +kernel
def t158769 : CertTree := (.branch false t186965 [(2,t186966),(6,t186967)])
theorem t158769_ok : checkTreeNode 12 85 13 [1,2,0,9,5,6,0,10,7,8,4] [] [] t158769 = true := by
  dsimp only [t158769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186965_ok,t186966_ok,t186967_ok]
  decide +kernel
def t158768 : CertTree := (.branch false t186962 [(2,t186963),(7,t186964)])
theorem t158768_ok : checkTreeNode 12 85 13 [1,2,0,9,5,6,10,0,7,8,4] [] [] t158768 = true := by
  dsimp only [t158768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186962_ok,t186963_ok,t186964_ok]
  decide +kernel
def t158767 : CertTree := (.conflictDup 6 8 8 11)
theorem t158767_ok : checkTreeNode 12 85 13 [1,2,0,10,5,6,8,12,7,9,4] [] [] t158767 = true := by
  decide +kernel
def t158766 : CertTree := (.conflictDup 1 3 5 7)
theorem t158766_ok : checkTreeNode 12 85 13 [1,2,12,10,5,6,8,0,7,9,4] [] [] t158766 = true := by
  decide +kernel
def t158765 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158765_ok : checkTreeNode 12 85 13 [1,2,0,10,5,6,8,0,7,9,4] [12] [] t158765 = true := by
  decide +kernel
def t158764 : CertTree := (.branch false t186959 [(2,t186960),(6,t186961)])
theorem t158764_ok : checkTreeNode 12 85 13 [1,2,0,9,5,6,0,7,10,8,4] [] [] t158764 = true := by
  dsimp only [t158764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186959_ok,t186960_ok,t186961_ok]
  decide +kernel
def t119571 : CertTree := (.advance 9 11 t158769)
theorem t119571_ok : checkTreeNode 12 85 12 [1,2,0,9,5,6,0,10,7,8,4] [] [] t119571 = true := by
  dsimp only [t119571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158769_ok]
  decide +kernel
def t119570 : CertTree := (.advance 9 11 t158768)
theorem t119570_ok : checkTreeNode 12 85 12 [1,2,0,9,5,6,10,0,7,8,4] [] [] t119570 = true := by
  dsimp only [t119570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158768_ok]
  decide +kernel
def t119569 : CertTree := (.branch false t158765 [(2,t158766),(7,t158767)])
theorem t119569_ok : checkTreeNode 12 85 12 [1,2,0,10,5,6,8,0,7,9,4] [] [] t119569 = true := by
  dsimp only [t119569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158765_ok,t158766_ok,t158767_ok]
  decide +kernel
def t119568 : CertTree := (.advance 9 11 t158764)
theorem t119568_ok : checkTreeNode 12 85 12 [1,2,0,9,5,6,0,7,10,8,4] [] [] t119568 = true := by
  dsimp only [t119568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158764_ok]
  decide +kernel
def t81815 : CertTree := (.conflictDup 6 8 8 11)
theorem t81815_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,10,9,7,8,4] [] [] t81815 = true := by
  decide +kernel
def t81814 : CertTree := (.conflictDup 3 5 8 10)
theorem t81814_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,0,9,7,8,4] [] [] t81814 = true := by
  decide +kernel
def t81813 : CertTree := (.conflictDup 1 3 9 11)
theorem t81813_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,0,9,7,8,4] [] [] t81813 = true := by
  decide +kernel
def t81812 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81812_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,0,9,7,8,4] [10] [] t81812 = true := by
  decide +kernel
def t81811 : CertTree := (.advance 4 6 t119571)
theorem t81811_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,0,10,7,8,4] [] [] t81811 = true := by
  dsimp only [t81811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119571_ok]
  decide +kernel
def t81810 : CertTree := (.advance 4 6 t119570)
theorem t81810_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,10,0,7,8,4] [] [] t81810 = true := by
  dsimp only [t81810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119570_ok]
  decide +kernel
def t81809 : CertTree := (.conflictDup 1 3 9 11)
theorem t81809_ok : checkTreeNode 12 85 11 [1,2,10,9,5,6,0,0,7,8,4] [] [] t81809 = true := by
  decide +kernel
def t81808 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81808_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,0,0,7,8,4] [10] [] t81808 = true := by
  decide +kernel
def t81807 : CertTree := (.conflictDup 5 7 8 10)
theorem t81807_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,10,8,7,9,4] [] [] t81807 = true := by
  decide +kernel
def t81806 : CertTree := (.conflictDup 3 5 7 9)
theorem t81806_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,0,8,7,9,4] [] [] t81806 = true := by
  decide +kernel
def t81805 : CertTree := (.conflictDup 0 3 9 11)
theorem t81805_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,0,8,7,9,4] [] [] t81805 = true := by
  decide +kernel
def t81804 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81804_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,0,8,7,9,4] [10] [] t81804 = true := by
  decide +kernel
def t81803 : CertTree := (.conflictDup 3 5 9 11)
theorem t81803_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,0,8,7,10,4] [] [] t81803 = true := by
  decide +kernel
def t81802 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t81802_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,10,8,7,0,4] [] [] t81802 = true := by
  decide +kernel
def t81801 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t81801_ok : checkTreeNode 12 85 11 [1,2,10,9,5,6,0,8,7,0,4] [] [] t81801 = true := by
  decide +kernel
def t81800 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81800_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,0,8,7,0,4] [10] [] t81800 = true := by
  decide +kernel
def t81799 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t81799_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,8,10,7,9,4] [] [] t81799 = true := by
  decide +kernel
def t81798 : CertTree := (.advance 4 6 t119569)
theorem t81798_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,8,0,7,9,4] [] [] t81798 = true := by
  dsimp only [t81798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119569_ok]
  decide +kernel
def t81797 : CertTree := (.conflictDup 0 3 9 11)
theorem t81797_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,8,0,7,9,4] [] [] t81797 = true := by
  decide +kernel
def t81796 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81796_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,8,0,7,9,4] [10] [] t81796 = true := by
  decide +kernel
def t81795 : CertTree := (.conflictDup 4 7 8 11)
theorem t81795_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,10,7,9,8,4] [] [] t81795 = true := by
  decide +kernel
def t81794 : CertTree := (.conflictDup 3 6 8 11)
theorem t81794_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,0,7,9,8,4] [] [] t81794 = true := by
  decide +kernel
def t81793 : CertTree := (.conflictDup 1 3 9 11)
theorem t81793_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,0,7,9,8,4] [] [] t81793 = true := by
  decide +kernel
def t81792 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81792_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,0,7,9,8,4] [10] [] t81792 = true := by
  decide +kernel
def t81791 : CertTree := (.conflictDup 5 8 8 11)
theorem t81791_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,9,7,10,8,4] [] [] t81791 = true := by
  decide +kernel
def t81790 : CertTree := (.conflictDup 3 5 5 7)
theorem t81790_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,9,7,0,8,4] [] [] t81790 = true := by
  decide +kernel
def t81789 : CertTree := (.conflictDup 1 3 9 11)
theorem t81789_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,9,7,0,8,4] [] [] t81789 = true := by
  decide +kernel
def t81788 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t81788_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,9,7,0,8,4] [10] [] t81788 = true := by
  decide +kernel
def t81787 : CertTree := (.advance 4 6 t119568)
theorem t81787_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,0,7,10,8,4] [] [] t81787 = true := by
  dsimp only [t81787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119568_ok]
  decide +kernel
def t81786 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81786_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,10,7,0,8,4] [] [] t81786 = true := by
  decide +kernel
def t81785 : CertTree := (.conflictDup 1 3 9 11)
theorem t81785_ok : checkTreeNode 12 85 11 [1,2,10,9,5,6,0,7,0,8,4] [] [] t81785 = true := by
  decide +kernel
def t81784 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81784_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,0,7,0,8,4] [10] [] t81784 = true := by
  decide +kernel
def t81783 : CertTree := (.conflictDup 4 7 8 11)
theorem t81783_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,10,7,8,9,4] [] [] t81783 = true := by
  decide +kernel
def t81782 : CertTree := (.conflictDup 3 6 8 11)
theorem t81782_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,0,7,8,9,4] [] [] t81782 = true := by
  decide +kernel
def t81781 : CertTree := (.conflictDup 0 3 9 11)
theorem t81781_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,0,7,8,9,4] [] [] t81781 = true := by
  decide +kernel
def t81780 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81780_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,0,7,8,9,4] [10] [] t81780 = true := by
  decide +kernel
def t81779 : CertTree := (.conflictDup 6 8 8 10)
theorem t81779_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,7,10,9,8,4] [] [] t81779 = true := by
  decide +kernel
def t81778 : CertTree := (.conflictDup 3 6 8 11)
theorem t81778_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,7,0,9,8,4] [] [] t81778 = true := by
  decide +kernel
def t81777 : CertTree := (.conflictDup 1 3 9 11)
theorem t81777_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,7,0,9,8,4] [] [] t81777 = true := by
  decide +kernel
def t81776 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81776_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,7,0,9,8,4] [10] [] t81776 = true := by
  decide +kernel
def t81775 : CertTree := (.conflictDup 5 8 8 11)
theorem t81775_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,7,9,10,8,4] [] [] t81775 = true := by
  decide +kernel
def t81774 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81774_ok : checkTreeNode 12 85 11 [1,2,0,10,5,6,7,9,0,8,4] [] [] t81774 = true := by
  decide +kernel
def t81773 : CertTree := (.conflictDup 1 3 9 11)
theorem t81773_ok : checkTreeNode 12 85 11 [1,2,10,0,5,6,7,9,0,8,4] [] [] t81773 = true := by
  decide +kernel
def t81772 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t81772_ok : checkTreeNode 12 85 11 [1,2,0,0,5,6,7,9,0,8,4] [10] [] t81772 = true := by
  decide +kernel
def t81771 : CertTree := (.conflictDup 4 7 8 10)
theorem t81771_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,7,0,10,8,4] [] [] t81771 = true := by
  decide +kernel
def t81770 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81770_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,7,10,0,8,4] [] [] t81770 = true := by
  decide +kernel
def t81769 : CertTree := (.conflictDup 1 3 9 11)
theorem t81769_ok : checkTreeNode 12 85 11 [1,2,10,9,5,6,7,0,0,8,4] [] [] t81769 = true := by
  decide +kernel
def t81768 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81768_ok : checkTreeNode 12 85 11 [1,2,0,9,5,6,7,0,0,8,4] [10] [] t81768 = true := by
  decide +kernel
def t81767 : CertTree := (.conflictDup 3 6 7 9)
theorem t81767_ok : checkTreeNode 12 85 11 [1,2,0,7,5,6,0,10,8,9,4] [] [] t81767 = true := by
  decide +kernel
def t81766 : CertTree := (.conflictDup 4 7 8 11)
theorem t81766_ok : checkTreeNode 12 85 11 [1,2,0,7,5,6,10,0,8,9,4] [] [] t81766 = true := by
  decide +kernel
def t81765 : CertTree := (.conflictDup 0 3 9 11)
theorem t81765_ok : checkTreeNode 12 85 11 [1,2,10,7,5,6,0,0,8,9,4] [] [] t81765 = true := by
  decide +kernel
def t81764 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81764_ok : checkTreeNode 12 85 11 [1,2,0,7,5,6,0,0,8,9,4] [10] [] t81764 = true := by
  decide +kernel
def t45983 : CertTree := (.branch false t81812 [(2,t81813),(3,t81814),(6,t81815)])
theorem t45983_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,9,7,8,4] [] [] t45983 = true := by
  dsimp only [t45983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81812_ok,t81813_ok,t81814_ok,t81815_ok]
  decide +kernel
def t45982 : CertTree := (.conflictDup 5 7 8 10)
theorem t45982_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,9,0,7,8,4] [] [] t45982 = true := by
  decide +kernel
def t45981 : CertTree := (.branch false t81808 [(2,t81809),(6,t81810),(7,t81811)])
theorem t45981_ok : checkTreeNode 12 85 10 [1,2,0,9,5,6,0,0,7,8,4] [] [] t45981 = true := by
  dsimp only [t45981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81808_ok,t81809_ok,t81810_ok,t81811_ok]
  decide +kernel
def t45980 : CertTree := (.conflictDup 0 3 9 11)
theorem t45980_ok : checkTreeNode 12 85 10 [1,2,9,0,5,6,0,0,7,8,4] [] [] t45980 = true := by
  decide +kernel
def t45979 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t45979_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,0,7,8,4] [9] [] t45979 = true := by
  decide +kernel
def t45978 : CertTree := (.branch false t81804 [(2,t81805),(3,t81806),(6,t81807)])
theorem t45978_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,8,7,9,4] [] [] t45978 = true := by
  dsimp only [t45978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81804_ok,t81805_ok,t81806_ok,t81807_ok]
  decide +kernel
def t45977 : CertTree := (.conflictDup 5 7 7 9)
theorem t45977_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,9,8,7,0,4] [] [] t45977 = true := by
  decide +kernel
def t45976 : CertTree := (.branch false t81800 [(2,t81801),(6,t81802),(9,t81803)])
theorem t45976_ok : checkTreeNode 12 85 10 [1,2,0,9,5,6,0,8,7,0,4] [] [] t45976 = true := by
  dsimp only [t45976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81800_ok,t81801_ok,t81802_ok,t81803_ok]
  decide +kernel
def t45975 : CertTree := (.conflictDup 1 3 4 6)
theorem t45975_ok : checkTreeNode 12 85 10 [1,2,9,0,5,6,0,8,7,0,4] [] [] t45975 = true := by
  decide +kernel
def t45974 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t45974_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,8,7,0,4] [9] [] t45974 = true := by
  decide +kernel
def t45973 : CertTree := (.branch false t81796 [(2,t81797),(3,t81798),(7,t81799)])
theorem t45973_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,8,0,7,9,4] [] [] t45973 = true := by
  dsimp only [t45973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81796_ok,t81797_ok,t81798_ok,t81799_ok]
  decide +kernel
def t45972 : CertTree := (.dual 10002 [(654,p 0x2e5a922d4816a38f34518828c2),(94,p 0x2e5a922d4816a38f2c518828c2),(841,p 0xb96a48b1c318818c2),(93,p 0x172d491618c6),(94,p 0x2e5292)] [])
theorem t45972_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,8,9,7,0,4] [] [] t45972 = true := by
  decide +kernel
def t45971 : CertTree := (.conflictDup 3 5 5 7)
theorem t45971_ok : checkTreeNode 12 85 10 [1,2,0,9,5,6,8,0,7,0,4] [] [] t45971 = true := by
  decide +kernel
def t45970 : CertTree := (.conflictDup 1 3 4 6)
theorem t45970_ok : checkTreeNode 12 85 10 [1,2,9,0,5,6,8,0,7,0,4] [] [] t45970 = true := by
  decide +kernel
def t45969 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t45969_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,8,0,7,0,4] [9] [] t45969 = true := by
  decide +kernel
def t45968 : CertTree := (.conflictDup 3 5 9 11)
theorem t45968_ok : checkTreeNode 12 85 10 [1,2,0,8,5,6,0,0,7,9,4] [] [] t45968 = true := by
  decide +kernel
def t45967 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45967_ok : checkTreeNode 12 85 10 [1,2,0,8,5,6,0,9,7,0,4] [] [] t45967 = true := by
  decide +kernel
def t45966 : CertTree := (.dual 12 [(1,p 0xb96a4972907128309414420834618830c2)] [])
theorem t45966_ok : checkTreeNode 12 85 10 [1,2,0,8,5,6,9,0,7,0,4] [] [] t45966 = true := by
  decide +kernel
def t45965 : CertTree := (.conflictDup 1 3 4 6)
theorem t45965_ok : checkTreeNode 12 85 10 [1,2,9,8,5,6,0,0,7,0,4] [] [] t45965 = true := by
  decide +kernel
def t45964 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45964_ok : checkTreeNode 12 85 10 [1,2,0,8,5,6,0,0,7,0,4] [9] [] t45964 = true := by
  decide +kernel
def t45963 : CertTree := (.branch false t81792 [(2,t81793),(3,t81794),(6,t81795)])
theorem t45963_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,7,9,8,4] [] [] t45963 = true := by
  dsimp only [t45963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81792_ok,t81793_ok,t81794_ok,t81795_ok]
  decide +kernel
def t45962 : CertTree := (.branch false t81788 [(2,t81789),(3,t81790),(8,t81791)])
theorem t45962_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,9,7,0,8,4] [] [] t45962 = true := by
  dsimp only [t45962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81788_ok,t81789_ok,t81790_ok,t81791_ok]
  decide +kernel
def t45961 : CertTree := (.branch false t81784 [(2,t81785),(6,t81786),(8,t81787)])
theorem t45961_ok : checkTreeNode 12 85 10 [1,2,0,9,5,6,0,7,0,8,4] [] [] t45961 = true := by
  dsimp only [t45961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81784_ok,t81785_ok,t81786_ok,t81787_ok]
  decide +kernel
def t45960 : CertTree := (.conflictDup 0 3 9 11)
theorem t45960_ok : checkTreeNode 12 85 10 [1,2,9,0,5,6,0,7,0,8,4] [] [] t45960 = true := by
  decide +kernel
def t45959 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45959_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,7,0,8,4] [9] [] t45959 = true := by
  decide +kernel
def t45958 : CertTree := (.branch false t81780 [(2,t81781),(3,t81782),(6,t81783)])
theorem t45958_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,7,8,9,4] [] [] t45958 = true := by
  dsimp only [t45958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81780_ok,t81781_ok,t81782_ok,t81783_ok]
  decide +kernel
def t45957 : CertTree := (.conflictDup 5 7 7 9)
theorem t45957_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,9,7,8,0,4] [] [] t45957 = true := by
  decide +kernel
def t45956 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45956_ok : checkTreeNode 12 85 10 [1,2,0,9,5,6,0,7,8,0,4] [] [] t45956 = true := by
  decide +kernel
def t45955 : CertTree := (.conflictDup 1 3 4 6)
theorem t45955_ok : checkTreeNode 12 85 10 [1,2,9,0,5,6,0,7,8,0,4] [] [] t45955 = true := by
  decide +kernel
def t45954 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t45954_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,0,7,8,0,4] [9] [] t45954 = true := by
  decide +kernel
def t45953 : CertTree := (.branch false t81776 [(2,t81777),(3,t81778),(7,t81779)])
theorem t45953_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,7,0,9,8,4] [] [] t45953 = true := by
  dsimp only [t45953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81776_ok,t81777_ok,t81778_ok,t81779_ok]
  decide +kernel
def t45952 : CertTree := (.branch false t81772 [(2,t81773),(3,t81774),(8,t81775)])
theorem t45952_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,7,9,0,8,4] [] [] t45952 = true := by
  dsimp only [t45952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81772_ok,t81773_ok,t81774_ok,t81775_ok]
  decide +kernel
def t45951 : CertTree := (.branch false t81768 [(2,t81769),(7,t81770),(8,t81771)])
theorem t45951_ok : checkTreeNode 12 85 10 [1,2,0,9,5,6,7,0,0,8,4] [] [] t45951 = true := by
  dsimp only [t45951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81768_ok,t81769_ok,t81770_ok,t81771_ok]
  decide +kernel
def t45950 : CertTree := (.conflictDup 0 3 9 11)
theorem t45950_ok : checkTreeNode 12 85 10 [1,2,9,0,5,6,7,0,0,8,4] [] [] t45950 = true := by
  decide +kernel
def t45949 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t45949_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,7,0,0,8,4] [9] [] t45949 = true := by
  decide +kernel
def t45948 : CertTree := (.conflictDup 5 7 9 11)
theorem t45948_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,7,0,8,9,4] [] [] t45948 = true := by
  decide +kernel
def t45947 : CertTree := (.dual 10003 [(105,p 0x5cb5245a902d4716a30f3c718838c2),(93,p 0x5cb5245a902d4714a30f2c518828c2),(513,p 0x2e5a922d4816a38f2c518828c2),(93,p 0x2e5a922d4816a38f24418820c2),(24,p 0xb96a48f24418820c2),(652,p 0xb96a48b1c318818c2),(105,p 0xb96a4891c318818c2),(35,p 0x5cb5242108)] [])
theorem t45947_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,7,9,8,0,4] [] [] t45947 = true := by
  decide +kernel
def t45946 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t45946_ok : checkTreeNode 12 85 10 [1,2,0,9,5,6,7,0,8,0,4] [] [] t45946 = true := by
  decide +kernel
def t45945 : CertTree := (.conflictDup 1 3 4 6)
theorem t45945_ok : checkTreeNode 12 85 10 [1,2,9,0,5,6,7,0,8,0,4] [] [] t45945 = true := by
  decide +kernel
def t45944 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t45944_ok : checkTreeNode 12 85 10 [1,2,0,0,5,6,7,0,8,0,4] [9] [] t45944 = true := by
  decide +kernel
def t45943 : CertTree := (.branch false t81764 [(2,t81765),(6,t81766),(7,t81767)])
theorem t45943_ok : checkTreeNode 12 85 10 [1,2,0,7,5,6,0,0,8,9,4] [] [] t45943 = true := by
  dsimp only [t45943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81764_ok,t81765_ok,t81766_ok,t81767_ok]
  decide +kernel
def t45942 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45942_ok : checkTreeNode 12 85 10 [1,2,0,7,5,6,0,9,8,0,4] [] [] t45942 = true := by
  decide +kernel
def t45941 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t45941_ok : checkTreeNode 12 85 10 [1,2,0,7,5,6,9,0,8,0,4] [] [] t45941 = true := by
  decide +kernel
def t45940 : CertTree := (.conflictDup 1 3 4 6)
theorem t45940_ok : checkTreeNode 12 85 10 [1,2,9,7,5,6,0,0,8,0,4] [] [] t45940 = true := by
  decide +kernel
def t45939 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45939_ok : checkTreeNode 12 85 10 [1,2,0,7,5,6,0,0,8,0,4] [9] [] t45939 = true := by
  decide +kernel
def t23384 : CertTree := (.branch false t45979 [(2,t45980),(3,t45981),(6,t45982),(7,t45983)])
theorem t23384_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,0,0,7,8,4] [] [] t23384 = true := by
  dsimp only [t23384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45979_ok,t45980_ok,t45981_ok,t45982_ok,t45983_ok]
  decide +kernel
def t23383 : CertTree := (.branch false t45974 [(2,t45975),(3,t45976),(6,t45977),(9,t45978)])
theorem t23383_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,0,8,7,0,4] [] [] t23383 = true := by
  dsimp only [t23383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45974_ok,t45975_ok,t45976_ok,t45977_ok,t45978_ok]
  decide +kernel
def t23382 : CertTree := (.branch false t45969 [(2,t45970),(3,t45971),(7,t45972),(9,t45973)])
theorem t23382_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,8,0,7,0,4] [] [] t23382 = true := by
  dsimp only [t23382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45969_ok,t45970_ok,t45971_ok,t45972_ok,t45973_ok]
  decide +kernel
def t23381 : CertTree := (.branch false t45964 [(2,t45965),(6,t45966),(7,t45967),(9,t45968)])
theorem t23381_ok : checkTreeNode 12 85 9 [1,2,0,8,5,6,0,0,7,0,4] [] [] t23381 = true := by
  dsimp only [t23381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45964_ok,t45965_ok,t45966_ok,t45967_ok,t45968_ok]
  decide +kernel
def t23380 : CertTree := (.conflictDup 0 3 4 6)
theorem t23380_ok : checkTreeNode 12 85 9 [1,2,8,0,5,6,0,0,7,0,4] [] [] t23380 = true := by
  decide +kernel
def t23379 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t23379_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,0,0,7,0,4] [8] [] t23379 = true := by
  decide +kernel
def t23378 : CertTree := (.branch false t45959 [(2,t45960),(3,t45961),(6,t45962),(8,t45963)])
theorem t23378_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,0,7,0,8,4] [] [] t23378 = true := by
  dsimp only [t23378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45959_ok,t45960_ok,t45961_ok,t45962_ok,t45963_ok]
  decide +kernel
def t23377 : CertTree := (.branch false t45954 [(2,t45955),(3,t45956),(6,t45957),(9,t45958)])
theorem t23377_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,0,7,8,0,4] [] [] t23377 = true := by
  dsimp only [t23377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45954_ok,t45955_ok,t45956_ok,t45957_ok,t45958_ok]
  decide +kernel
def t23376 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23376_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,8,7,0,0,4] [] [] t23376 = true := by
  decide +kernel
def t23375 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730939441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t23375_ok : checkTreeNode 12 85 9 [1,2,0,8,5,6,0,7,0,0,4] [] [] t23375 = true := by
  decide +kernel
def t23374 : CertTree := (.conflictDup 0 3 4 6)
theorem t23374_ok : checkTreeNode 12 85 9 [1,2,8,0,5,6,0,7,0,0,4] [] [] t23374 = true := by
  decide +kernel
def t23373 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t23373_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,0,7,0,0,4] [8] [] t23373 = true := by
  decide +kernel
def t23372 : CertTree := (.branch false t45949 [(2,t45950),(3,t45951),(7,t45952),(8,t45953)])
theorem t23372_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,7,0,0,8,4] [] [] t23372 = true := by
  dsimp only [t23372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45949_ok,t45950_ok,t45951_ok,t45952_ok,t45953_ok]
  decide +kernel
def t23371 : CertTree := (.branch false t45944 [(2,t45945),(3,t45946),(7,t45947),(9,t45948)])
theorem t23371_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,7,0,8,0,4] [] [] t23371 = true := by
  dsimp only [t23371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45944_ok,t45945_ok,t45946_ok,t45947_ok,t45948_ok]
  decide +kernel
def t23370 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23370_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,7,8,0,0,4] [] [] t23370 = true := by
  decide +kernel
def t23369 : CertTree := (.conflictDup 3 5 5 7)
theorem t23369_ok : checkTreeNode 12 85 9 [1,2,0,8,5,6,7,0,0,0,4] [] [] t23369 = true := by
  decide +kernel
def t23368 : CertTree := (.conflictDup 0 3 4 6)
theorem t23368_ok : checkTreeNode 12 85 9 [1,2,8,0,5,6,7,0,0,0,4] [] [] t23368 = true := by
  decide +kernel
def t23367 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t23367_ok : checkTreeNode 12 85 9 [1,2,0,0,5,6,7,0,0,0,4] [8] [] t23367 = true := by
  decide +kernel
def t23366 : CertTree := (.conflictDup 3 5 9 11)
theorem t23366_ok : checkTreeNode 12 85 9 [1,2,0,7,5,6,0,0,0,8,4] [] [] t23366 = true := by
  decide +kernel
def t23365 : CertTree := (.branch false t45939 [(2,t45940),(6,t45941),(7,t45942),(9,t45943)])
theorem t23365_ok : checkTreeNode 12 85 9 [1,2,0,7,5,6,0,0,8,0,4] [] [] t23365 = true := by
  dsimp only [t23365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45939_ok,t45940_ok,t45941_ok,t45942_ok,t45943_ok]
  decide +kernel
def t23364 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1666,p 0x2a4a52)] [])
theorem t23364_ok : checkTreeNode 12 85 9 [1,2,0,7,5,6,0,8,0,0,4] [] [] t23364 = true := by
  decide +kernel
def t23363 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23363_ok : checkTreeNode 12 85 9 [1,2,0,7,5,6,8,0,0,0,4] [] [] t23363 = true := by
  decide +kernel
def t23362 : CertTree := (.conflictDup 0 3 4 6)
theorem t23362_ok : checkTreeNode 12 85 9 [1,2,8,7,5,6,0,0,0,0,4] [] [] t23362 = true := by
  decide +kernel
def t23361 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t23361_ok : checkTreeNode 12 85 9 [1,2,0,7,5,6,0,0,0,0,4] [8] [] t23361 = true := by
  decide +kernel
def t11266 : CertTree := (.conflictDup 4 6 9 11)
theorem t11266_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,0,0,7,4] [] [] t11266 = true := by
  decide +kernel
def t11265 : CertTree := (.branch false t23379 [(2,t23380),(3,t23381),(6,t23382),(7,t23383),(9,t23384)])
theorem t11265_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,0,7,0,4] [] [] t11265 = true := by
  dsimp only [t11265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23379_ok,t23380_ok,t23381_ok,t23382_ok,t23383_ok,t23384_ok]
  decide +kernel
def t11264 : CertTree := (.branch false t23373 [(2,t23374),(3,t23375),(6,t23376),(8,t23377),(9,t23378)])
theorem t11264_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,7,0,0,4] [] [] t11264 = true := by
  dsimp only [t11264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23373_ok,t23374_ok,t23375_ok,t23376_ok,t23377_ok,t23378_ok]
  decide +kernel
def t11263 : CertTree := (.branch false t23367 [(2,t23368),(3,t23369),(7,t23370),(8,t23371),(9,t23372)])
theorem t11263_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,7,0,0,0,4] [] [] t11263 = true := by
  dsimp only [t11263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23367_ok,t23368_ok,t23369_ok,t23370_ok,t23371_ok,t23372_ok]
  decide +kernel
def t11262 : CertTree := (.branch false t23361 [(2,t23362),(6,t23363),(7,t23364),(8,t23365),(9,t23366)])
theorem t11262_ok : checkTreeNode 12 85 8 [1,2,0,7,5,6,0,0,0,0,4] [] [] t11262 = true := by
  dsimp only [t11262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23361_ok,t23362_ok,t23363_ok,t23364_ok,t23365_ok,t23366_ok]
  decide +kernel
def t11261 : CertTree := (.dual 20 [(1,p 0x2ebae992730839478c41862083102),(7,p 0x5d344739c2108),(4,p 0x9a239ce)] [])
theorem t11261_ok : checkTreeNode 12 85 8 [1,2,7,0,5,6,0,0,0,0,4] [] [] t11261 = true := by
  decide +kernel
def t11260 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t11260_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,0,0,0,4] [7] [] t11260 = true := by
  decide +kernel
def t4559 : CertTree := (.branch false t11260 [(2,t11261),(3,t11262),(6,t11263),(7,t11264),(8,t11265),(9,t11266)])
theorem t4559_ok : checkTreeNode 12 85 7 [1,2,0,0,5,6,0,0,0,0,4] [] [] t4559 = true := by
  dsimp only [t4559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11260_ok,t11261_ok,t11262_ok,t11263_ok,t11264_ok,t11265_ok,t11266_ok]
  decide +kernel
end Pure12L85
