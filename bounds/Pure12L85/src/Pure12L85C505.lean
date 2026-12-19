import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208486 : CertTree := (.conflictDup 4 7 8 11)
theorem t208486_ok : checkTreeNode 12 85 16 [1,4,8,0,7,2,15,6,10,11,3] [] [] t208486 = true := by
  decide +kernel
def t208485 : CertTree := (.conflictDup 3 6 8 11)
theorem t208485_ok : checkTreeNode 12 85 16 [1,4,8,15,7,2,0,6,10,11,3] [] [] t208485 = true := by
  decide +kernel
def t208484 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208484_ok : checkTreeNode 12 85 16 [1,4,8,0,7,2,0,6,10,11,3] [15] [] t208484 = true := by
  decide +kernel
def t202405 : CertTree := (.branch false t208484 [(3,t208485),(6,t208486)])
theorem t202405_ok : checkTreeNode 12 85 15 [1,4,8,0,7,2,0,6,10,11,3] [] [] t202405 = true := by
  dsimp only [t202405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208484_ok,t208485_ok,t208486_ok]
  decide +kernel
def t188681 : CertTree := (.conflictDup 5 7 8 10)
theorem t188681_ok : checkTreeNode 12 85 14 [1,4,12,0,9,2,13,6,8,7,3] [] [] t188681 = true := by
  decide +kernel
def t188680 : CertTree := (.conflictDup 3 6 7 11)
theorem t188680_ok : checkTreeNode 12 85 14 [1,4,12,13,9,2,0,6,8,7,3] [] [] t188680 = true := by
  decide +kernel
def t188679 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188679_ok : checkTreeNode 12 85 14 [1,4,12,0,9,2,0,6,8,7,3] [13] [] t188679 = true := by
  decide +kernel
def t188678 : CertTree := (.conflictDup 4 7 8 11)
theorem t188678_ok : checkTreeNode 12 85 14 [1,4,0,8,12,2,9,6,13,7,3] [] [] t188678 = true := by
  decide +kernel
def t188677 : CertTree := (.conflictDup 1 3 5 8)
theorem t188677_ok : checkTreeNode 12 85 14 [1,4,13,8,12,2,9,6,0,7,3] [] [] t188677 = true := by
  decide +kernel
def t188676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188676_ok : checkTreeNode 12 85 14 [1,4,0,8,12,2,9,6,0,7,3] [13] [] t188676 = true := by
  decide +kernel
def t188675 : CertTree := (.conflictDup 4 7 8 11)
theorem t188675_ok : checkTreeNode 12 85 14 [1,4,0,8,9,2,12,6,13,7,3] [] [] t188675 = true := by
  decide +kernel
def t188674 : CertTree := (.conflictDup 0 3 6 8)
theorem t188674_ok : checkTreeNode 12 85 14 [1,4,13,8,9,2,12,6,0,7,3] [] [] t188674 = true := by
  decide +kernel
def t188673 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188673_ok : checkTreeNode 12 85 14 [1,4,0,8,9,2,12,6,0,7,3] [13] [] t188673 = true := by
  decide +kernel
def t188672 : CertTree := (.conflictDup 3 6 6 8)
theorem t188672_ok : checkTreeNode 12 85 14 [1,4,0,10,7,2,13,6,12,8,3] [] [] t188672 = true := by
  decide +kernel
def t188671 : CertTree := (.conflictDup 2 4 8 11)
theorem t188671_ok : checkTreeNode 12 85 14 [1,4,13,10,7,2,0,6,12,8,3] [] [] t188671 = true := by
  decide +kernel
def t188670 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188670_ok : checkTreeNode 12 85 14 [1,4,0,10,7,2,0,6,12,8,3] [13] [] t188670 = true := by
  decide +kernel
def t188669 : CertTree := (.conflictDup 0 3 5 7)
theorem t188669_ok : checkTreeNode 12 85 14 [1,4,10,0,7,2,13,6,12,8,3] [] [] t188669 = true := by
  decide +kernel
def t188668 : CertTree := (.conflictDup 2 4 8 11)
theorem t188668_ok : checkTreeNode 12 85 14 [1,4,10,13,7,2,0,6,12,8,3] [] [] t188668 = true := by
  decide +kernel
def t188667 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188667_ok : checkTreeNode 12 85 14 [1,4,10,0,7,2,0,6,12,8,3] [13] [] t188667 = true := by
  decide +kernel
def t188666 : CertTree := (.advance 9 11 t202405)
theorem t188666_ok : checkTreeNode 12 85 14 [1,4,8,0,7,2,0,6,10,11,3] [] [] t188666 = true := by
  dsimp only [t188666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202405_ok]
  decide +kernel
def t161818 : CertTree := (.conflictDup 6 8 8 11)
theorem t161818_ok : checkTreeNode 12 85 13 [1,4,0,0,9,2,12,6,8,7,3] [] [] t161818 = true := by
  decide +kernel
def t161817 : CertTree := (.conflictDup 3 5 7 10)
theorem t161817_ok : checkTreeNode 12 85 13 [1,4,0,12,9,2,0,6,8,7,3] [] [] t161817 = true := by
  decide +kernel
def t161816 : CertTree := (.branch false t188679 [(3,t188680),(6,t188681)])
theorem t161816_ok : checkTreeNode 12 85 13 [1,4,12,0,9,2,0,6,8,7,3] [] [] t161816 = true := by
  dsimp only [t161816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188679_ok,t188680_ok,t188681_ok]
  decide +kernel
def t161815 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161815_ok : checkTreeNode 12 85 13 [1,4,0,0,9,2,0,6,8,7,3] [12] [] t161815 = true := by
  decide +kernel
def t161814 : CertTree := (.conflictDup 6 8 8 11)
theorem t161814_ok : checkTreeNode 12 85 13 [1,4,0,9,11,2,12,6,8,7,3] [] [] t161814 = true := by
  decide +kernel
def t161813 : CertTree := (.conflictDup 2 4 7 10)
theorem t161813_ok : checkTreeNode 12 85 13 [1,4,12,9,11,2,0,6,8,7,3] [] [] t161813 = true := by
  decide +kernel
def t161812 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161812_ok : checkTreeNode 12 85 13 [1,4,0,9,11,2,0,6,8,7,3] [12] [] t161812 = true := by
  decide +kernel
def t161811 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t161811_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,9,6,12,7,3] [] [] t161811 = true := by
  decide +kernel
def t161810 : CertTree := (.branch false t188676 [(2,t188677),(8,t188678)])
theorem t161810_ok : checkTreeNode 12 85 13 [1,4,0,8,12,2,9,6,0,7,3] [] [] t161810 = true := by
  dsimp only [t161810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188676_ok,t188677_ok,t188678_ok]
  decide +kernel
def t161809 : CertTree := (.conflictDup 0 3 5 8)
theorem t161809_ok : checkTreeNode 12 85 13 [1,4,12,8,0,2,9,6,0,7,3] [] [] t161809 = true := by
  decide +kernel
def t161808 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161808_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,9,6,0,7,3] [12] [] t161808 = true := by
  decide +kernel
def t161807 : CertTree := (.conflictDup 3 6 8 10)
theorem t161807_ok : checkTreeNode 12 85 13 [1,4,0,8,9,2,0,6,12,7,3] [] [] t161807 = true := by
  decide +kernel
def t161806 : CertTree := (.branch false t188673 [(2,t188674),(8,t188675)])
theorem t161806_ok : checkTreeNode 12 85 13 [1,4,0,8,9,2,12,6,0,7,3] [] [] t161806 = true := by
  dsimp only [t161806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188673_ok,t188674_ok,t188675_ok]
  decide +kernel
def t161805 : CertTree := (.conflictDup 0 3 3 5)
theorem t161805_ok : checkTreeNode 12 85 13 [1,4,12,8,9,2,0,6,0,7,3] [] [] t161805 = true := by
  decide +kernel
def t161804 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161804_ok : checkTreeNode 12 85 13 [1,4,0,8,9,2,0,6,0,7,3] [12] [] t161804 = true := by
  decide +kernel
def t161803 : CertTree := (.conflictDup 5 7 9 11)
theorem t161803_ok : checkTreeNode 12 85 13 [1,4,0,9,8,2,12,6,7,11,3] [] [] t161803 = true := by
  decide +kernel
def t161802 : CertTree := (.conflictDup 2 4 8 11)
theorem t161802_ok : checkTreeNode 12 85 13 [1,4,12,9,8,2,0,6,7,11,3] [] [] t161802 = true := by
  decide +kernel
def t161801 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161801_ok : checkTreeNode 12 85 13 [1,4,0,9,8,2,0,6,7,11,3] [12] [] t161801 = true := by
  decide +kernel
def t161800 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t161800_ok : checkTreeNode 12 85 13 [1,4,0,10,0,2,7,6,12,8,3] [] [] t161800 = true := by
  decide +kernel
def t161799 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t161799_ok : checkTreeNode 12 85 13 [1,4,0,10,12,2,7,6,0,8,3] [] [] t161799 = true := by
  decide +kernel
def t161798 : CertTree := (.dual 10 [(1,p 0x5cb4a04a4e2526223148),(2,p 0x94a4314a)] [])
theorem t161798_ok : checkTreeNode 12 85 13 [1,4,12,10,0,2,7,6,0,8,3] [] [] t161798 = true := by
  decide +kernel
def t161797 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161797_ok : checkTreeNode 12 85 13 [1,4,0,10,0,2,7,6,0,8,3] [12] [] t161797 = true := by
  decide +kernel
def t161796 : CertTree := (.conflictDup 4 7 8 11)
theorem t161796_ok : checkTreeNode 12 85 13 [1,4,0,0,7,2,12,6,10,8,3] [] [] t161796 = true := by
  decide +kernel
def t161795 : CertTree := (.conflictDup 3 6 8 11)
theorem t161795_ok : checkTreeNode 12 85 13 [1,4,0,12,7,2,0,6,10,8,3] [] [] t161795 = true := by
  decide +kernel
def t161794 : CertTree := (.conflictDup 1 3 7 9)
theorem t161794_ok : checkTreeNode 12 85 13 [1,4,12,0,7,2,0,6,10,8,3] [] [] t161794 = true := by
  decide +kernel
def t161793 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161793_ok : checkTreeNode 12 85 13 [1,4,0,0,7,2,0,6,10,8,3] [12] [] t161793 = true := by
  decide +kernel
def t161792 : CertTree := (.branch false t188670 [(2,t188671),(6,t188672)])
theorem t161792_ok : checkTreeNode 12 85 13 [1,4,0,10,7,2,0,6,12,8,3] [] [] t161792 = true := by
  dsimp only [t161792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188670_ok,t188671_ok,t188672_ok]
  decide +kernel
def t161791 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t161791_ok : checkTreeNode 12 85 13 [1,4,0,10,7,2,12,6,0,8,3] [] [] t161791 = true := by
  decide +kernel
def t161790 : CertTree := (.conflictDup 0 3 3 5)
theorem t161790_ok : checkTreeNode 12 85 13 [1,4,12,10,7,2,0,6,0,8,3] [] [] t161790 = true := by
  decide +kernel
def t161789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161789_ok : checkTreeNode 12 85 13 [1,4,0,10,7,2,0,6,0,8,3] [12] [] t161789 = true := by
  decide +kernel
def t161788 : CertTree := (.branch false t188667 [(3,t188668),(6,t188669)])
theorem t161788_ok : checkTreeNode 12 85 13 [1,4,10,0,7,2,0,6,12,8,3] [] [] t161788 = true := by
  dsimp only [t161788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188667_ok,t188668_ok,t188669_ok]
  decide +kernel
def t161787 : CertTree := (.conflictDup 1 3 5 7)
theorem t161787_ok : checkTreeNode 12 85 13 [1,4,10,0,7,2,12,6,0,8,3] [] [] t161787 = true := by
  decide +kernel
def t161786 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161786_ok : checkTreeNode 12 85 13 [1,4,10,12,7,2,0,6,0,8,3] [] [] t161786 = true := by
  decide +kernel
def t161785 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161785_ok : checkTreeNode 12 85 13 [1,4,10,0,7,2,0,6,0,8,3] [12] [] t161785 = true := by
  decide +kernel
def t161784 : CertTree := (.conflictDup 4 7 8 11)
theorem t161784_ok : checkTreeNode 12 85 13 [1,4,11,0,7,2,12,6,8,10,3] [] [] t161784 = true := by
  decide +kernel
def t161783 : CertTree := (.conflictDup 3 6 8 11)
theorem t161783_ok : checkTreeNode 12 85 13 [1,4,11,12,7,2,0,6,8,10,3] [] [] t161783 = true := by
  decide +kernel
def t161782 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t161782_ok : checkTreeNode 12 85 13 [1,4,11,0,7,2,0,6,8,10,3] [12] [] t161782 = true := by
  decide +kernel
def t161781 : CertTree := (.advance 0 3 t188666)
theorem t161781_ok : checkTreeNode 12 85 13 [1,4,8,0,7,2,0,6,10,11,3] [] [] t161781 = true := by
  dsimp only [t161781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188666_ok]
  decide +kernel
def t123727 : CertTree := (.branch false t161815 [(2,t161816),(3,t161817),(6,t161818)])
theorem t123727_ok : checkTreeNode 12 85 12 [1,4,0,0,9,2,0,6,8,7,3] [] [] t123727 = true := by
  dsimp only [t123727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161815_ok,t161816_ok,t161817_ok,t161818_ok]
  decide +kernel
def t123726 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t123726_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,11,6,8,7,3] [] [] t123726 = true := by
  decide +kernel
def t123725 : CertTree := (.branch false t161812 [(2,t161813),(6,t161814)])
theorem t123725_ok : checkTreeNode 12 85 12 [1,4,0,9,11,2,0,6,8,7,3] [] [] t123725 = true := by
  dsimp only [t123725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161812_ok,t161813_ok,t161814_ok]
  decide +kernel
def t123724 : CertTree := (.conflictDup 1 3 8 10)
theorem t123724_ok : checkTreeNode 12 85 12 [1,4,11,9,0,2,0,6,8,7,3] [] [] t123724 = true := by
  decide +kernel
def t123723 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123723_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,0,6,8,7,3] [11] [] t123723 = true := by
  decide +kernel
def t123722 : CertTree := (.conflictDup 5 8 8 11)
theorem t123722_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,11,6,9,7,3] [] [] t123722 = true := by
  decide +kernel
def t123721 : CertTree := (.conflictDup 3 5 8 11)
theorem t123721_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,0,6,9,7,3] [] [] t123721 = true := by
  decide +kernel
def t123720 : CertTree := (.conflictDup 2 4 8 11)
theorem t123720_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,0,6,9,7,3] [] [] t123720 = true := by
  decide +kernel
def t123719 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123719_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,0,6,9,7,3] [11] [] t123719 = true := by
  decide +kernel
def t123718 : CertTree := (.branch false t161808 [(2,t161809),(4,t161810),(8,t161811)])
theorem t123718_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,9,6,0,7,3] [] [] t123718 = true := by
  dsimp only [t123718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161808_ok,t161809_ok,t161810_ok,t161811_ok]
  decide +kernel
def t123717 : CertTree := (.branch false t161804 [(2,t161805),(6,t161806),(8,t161807)])
theorem t123717_ok : checkTreeNode 12 85 12 [1,4,0,8,9,2,0,6,0,7,3] [] [] t123717 = true := by
  dsimp only [t123717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161804_ok,t161805_ok,t161806_ok,t161807_ok]
  decide +kernel
def t123716 : CertTree := (.conflictDup 5 8 8 11)
theorem t123716_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,11,6,7,9,3] [] [] t123716 = true := by
  decide +kernel
def t123715 : CertTree := (.conflictDup 3 5 8 11)
theorem t123715_ok : checkTreeNode 12 85 12 [1,4,0,11,8,2,0,6,7,9,3] [] [] t123715 = true := by
  decide +kernel
def t123714 : CertTree := (.conflictDup 0 3 8 10)
theorem t123714_ok : checkTreeNode 12 85 12 [1,4,11,0,8,2,0,6,7,9,3] [] [] t123714 = true := by
  decide +kernel
def t123713 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123713_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,6,7,9,3] [11] [] t123713 = true := by
  decide +kernel
def t123712 : CertTree := (.branch false t161801 [(2,t161802),(6,t161803)])
theorem t123712_ok : checkTreeNode 12 85 12 [1,4,0,9,8,2,0,6,7,11,3] [] [] t123712 = true := by
  dsimp only [t123712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161801_ok,t161802_ok,t161803_ok]
  decide +kernel
def t123711 : CertTree := (.conflictDup 5 7 7 9)
theorem t123711_ok : checkTreeNode 12 85 12 [1,4,0,9,8,2,11,6,7,0,3] [] [] t123711 = true := by
  decide +kernel
def t123710 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t123710_ok : checkTreeNode 12 85 12 [1,4,11,9,8,2,0,6,7,0,3] [] [] t123710 = true := by
  decide +kernel
def t123709 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t123709_ok : checkTreeNode 12 85 12 [1,4,0,9,8,2,0,6,7,0,3] [11] [] t123709 = true := by
  decide +kernel
def t123708 : CertTree := (.branch false t161797 [(2,t161798),(4,t161799),(8,t161800)])
theorem t123708_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,7,6,0,8,3] [] [] t123708 = true := by
  dsimp only [t123708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161797_ok,t161798_ok,t161799_ok,t161800_ok]
  decide +kernel
def t123707 : CertTree := (.branch false t161793 [(2,t161794),(3,t161795),(6,t161796)])
theorem t123707_ok : checkTreeNode 12 85 12 [1,4,0,0,7,2,0,6,10,8,3] [] [] t123707 = true := by
  dsimp only [t123707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161793_ok,t161794_ok,t161795_ok,t161796_ok]
  decide +kernel
def t123706 : CertTree := (.branch false t161789 [(2,t161790),(6,t161791),(8,t161792)])
theorem t123706_ok : checkTreeNode 12 85 12 [1,4,0,10,7,2,0,6,0,8,3] [] [] t123706 = true := by
  dsimp only [t123706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161789_ok,t161790_ok,t161791_ok,t161792_ok]
  decide +kernel
def t123705 : CertTree := (.branch false t161785 [(3,t161786),(6,t161787),(8,t161788)])
theorem t123705_ok : checkTreeNode 12 85 12 [1,4,10,0,7,2,0,6,0,8,3] [] [] t123705 = true := by
  dsimp only [t123705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161785_ok,t161786_ok,t161787_ok,t161788_ok]
  decide +kernel
def t123704 : CertTree := (.conflictDup 5 7 9 11)
theorem t123704_ok : checkTreeNode 12 85 12 [1,4,0,0,7,2,11,6,8,10,3] [] [] t123704 = true := by
  decide +kernel
def t123703 : CertTree := (.conflictDup 3 5 8 10)
theorem t123703_ok : checkTreeNode 12 85 12 [1,4,0,11,7,2,0,6,8,10,3] [] [] t123703 = true := by
  decide +kernel
def t123702 : CertTree := (.branch false t161782 [(3,t161783),(6,t161784)])
theorem t123702_ok : checkTreeNode 12 85 12 [1,4,11,0,7,2,0,6,8,10,3] [] [] t123702 = true := by
  dsimp only [t123702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161782_ok,t161783_ok,t161784_ok]
  decide +kernel
def t123701 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123701_ok : checkTreeNode 12 85 12 [1,4,0,0,7,2,0,6,8,10,3] [11] [] t123701 = true := by
  decide +kernel
def t123700 : CertTree := (.advance 1 3 t161781)
theorem t123700_ok : checkTreeNode 12 85 12 [1,4,8,0,7,2,0,6,10,11,3] [] [] t123700 = true := by
  dsimp only [t123700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161781_ok]
  decide +kernel
def t123699 : CertTree := (.conflictDup 0 3 5 7)
theorem t123699_ok : checkTreeNode 12 85 12 [1,4,8,0,7,2,11,6,10,0,3] [] [] t123699 = true := by
  decide +kernel
def t123698 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t123698_ok : checkTreeNode 12 85 12 [1,4,8,11,7,2,0,6,10,0,3] [] [] t123698 = true := by
  decide +kernel
def t123697 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t123697_ok : checkTreeNode 12 85 12 [1,4,8,0,7,2,0,6,10,0,3] [11] [] t123697 = true := by
  decide +kernel
def t123696 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t123696_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,6,11,9,3] [] [] t123696 = true := by
  decide +kernel
def t123695 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a34618830c2),(1429,p 0x94a418c6)] [])
theorem t123695_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,8,6,0,9,3] [] [] t123695 = true := by
  decide +kernel
def t123694 : CertTree := (.conflictDup 0 3 5 8)
theorem t123694_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,8,6,0,9,3] [] [] t123694 = true := by
  decide +kernel
def t123693 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123693_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,6,0,9,3] [11] [] t123693 = true := by
  decide +kernel
def t86673 : CertTree := (.advance 4 6 t123727)
theorem t86673_ok : checkTreeNode 12 85 11 [1,4,0,0,9,2,0,6,8,7,3] [] [] t86673 = true := by
  dsimp only [t86673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123727_ok]
  decide +kernel
def t86672 : CertTree := (.branch false t123723 [(2,t123724),(4,t123725),(6,t123726)])
theorem t86672_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,0,6,8,7,3] [] [] t86672 = true := by
  dsimp only [t86672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123723_ok,t123724_ok,t123725_ok,t123726_ok]
  decide +kernel
def t86671 : CertTree := (.branch false t123719 [(2,t123720),(4,t123721),(6,t123722)])
theorem t86671_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,6,9,7,3] [] [] t86671 = true := by
  dsimp only [t86671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123719_ok,t123720_ok,t123721_ok,t123722_ok]
  decide +kernel
def t86670 : CertTree := (.advance 5 7 t123718)
theorem t86670_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,9,6,0,7,3] [] [] t86670 = true := by
  dsimp only [t86670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123718_ok]
  decide +kernel
def t86669 : CertTree := (.advance 4 6 t123717)
theorem t86669_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,0,6,0,7,3] [] [] t86669 = true := by
  dsimp only [t86669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123717_ok]
  decide +kernel
def t86668 : CertTree := (.conflictDup 5 8 8 11)
theorem t86668_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,10,6,7,8,3] [] [] t86668 = true := by
  decide +kernel
def t86667 : CertTree := (.conflictDup 3 6 7 10)
theorem t86667_ok : checkTreeNode 12 85 11 [1,4,0,9,10,2,0,6,7,8,3] [] [] t86667 = true := by
  decide +kernel
def t86666 : CertTree := (.conflictDup 0 3 8 10)
theorem t86666_ok : checkTreeNode 12 85 11 [1,4,10,9,0,2,0,6,7,8,3] [] [] t86666 = true := by
  decide +kernel
def t86665 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86665_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,0,6,7,8,3] [10] [] t86665 = true := by
  decide +kernel
def t86664 : CertTree := (.branch false t123713 [(2,t123714),(3,t123715),(6,t123716)])
theorem t86664_ok : checkTreeNode 12 85 11 [1,4,0,0,8,2,0,6,7,9,3] [] [] t86664 = true := by
  dsimp only [t86664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123713_ok,t123714_ok,t123715_ok,t123716_ok]
  decide +kernel
def t86663 : CertTree := (.branch false t123709 [(2,t123710),(6,t123711),(9,t123712)])
theorem t86663_ok : checkTreeNode 12 85 11 [1,4,0,9,8,2,0,6,7,0,3] [] [] t86663 = true := by
  dsimp only [t86663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123709_ok,t123710_ok,t123711_ok,t123712_ok]
  decide +kernel
def t86662 : CertTree := (.conflictDup 5 7 9 11)
theorem t86662_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,10,6,7,9,3] [] [] t86662 = true := by
  decide +kernel
def t86661 : CertTree := (.conflictDup 4 6 9 11)
theorem t86661_ok : checkTreeNode 12 85 11 [1,4,0,8,10,2,0,6,7,9,3] [] [] t86661 = true := by
  decide +kernel
def t86660 : CertTree := (.conflictDup 1 4 7 10)
theorem t86660_ok : checkTreeNode 12 85 11 [1,4,10,8,0,2,0,6,7,9,3] [] [] t86660 = true := by
  decide +kernel
def t86659 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86659_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,6,7,9,3] [10] [] t86659 = true := by
  decide +kernel
def t86658 : CertTree := (.conflictDup 7 9 9 11)
theorem t86658_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,0,6,7,10,3] [] [] t86658 = true := by
  decide +kernel
def t86657 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t86657_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,10,6,7,0,3] [] [] t86657 = true := by
  decide +kernel
def t86656 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t86656_ok : checkTreeNode 12 85 11 [1,4,10,8,9,2,0,6,7,0,3] [] [] t86656 = true := by
  decide +kernel
def t86655 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t86655_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,0,6,7,0,3] [10] [] t86655 = true := by
  decide +kernel
def t86654 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t86654_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,7,6,10,8,3] [] [] t86654 = true := by
  decide +kernel
def t86653 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t86653_ok : checkTreeNode 12 85 11 [1,4,0,0,10,2,7,6,0,8,3] [] [] t86653 = true := by
  decide +kernel
def t86652 : CertTree := (.advance 9 11 t123708)
theorem t86652_ok : checkTreeNode 12 85 11 [1,4,0,10,0,2,7,6,0,8,3] [] [] t86652 = true := by
  dsimp only [t86652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123708_ok]
  decide +kernel
def t86651 : CertTree := (.conflictDup 0 3 5 8)
theorem t86651_ok : checkTreeNode 12 85 11 [1,4,10,0,0,2,7,6,0,8,3] [] [] t86651 = true := by
  decide +kernel
def t86650 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t86650_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,7,6,0,8,3] [10] [] t86650 = true := by
  decide +kernel
def t86649 : CertTree := (.advance 9 11 t123707)
theorem t86649_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,6,10,8,3] [] [] t86649 = true := by
  dsimp only [t86649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123707_ok]
  decide +kernel
def t86648 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t86648_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,10,6,0,8,3] [] [] t86648 = true := by
  decide +kernel
def t86647 : CertTree := (.advance 9 11 t123706)
theorem t86647_ok : checkTreeNode 12 85 11 [1,4,0,10,7,2,0,6,0,8,3] [] [] t86647 = true := by
  dsimp only [t86647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123706_ok]
  decide +kernel
def t86646 : CertTree := (.advance 9 11 t123705)
theorem t86646_ok : checkTreeNode 12 85 11 [1,4,10,0,7,2,0,6,0,8,3] [] [] t86646 = true := by
  dsimp only [t86646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123705_ok]
  decide +kernel
def t86645 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86645_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,6,0,8,3] [10] [] t86645 = true := by
  decide +kernel
def t86644 : CertTree := (.branch false t123701 [(2,t123702),(3,t123703),(6,t123704)])
theorem t86644_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,6,8,10,3] [] [] t86644 = true := by
  dsimp only [t86644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123701_ok,t123702_ok,t123703_ok,t123704_ok]
  decide +kernel
def t86643 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t86643_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,10,6,8,0,3] [] [] t86643 = true := by
  decide +kernel
def t86642 : CertTree := (.dual 9997 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2)] [])
theorem t86642_ok : checkTreeNode 12 85 11 [1,4,0,10,7,2,0,6,8,0,3] [] [] t86642 = true := by
  decide +kernel
def t86641 : CertTree := (.conflictDup 1 3 7 9)
theorem t86641_ok : checkTreeNode 12 85 11 [1,4,10,0,7,2,0,6,8,0,3] [] [] t86641 = true := by
  decide +kernel
def t86640 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t86640_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,6,8,0,3] [10] [] t86640 = true := by
  decide +kernel
def t86639 : CertTree := (.conflictDup 0 3 9 11)
theorem t86639_ok : checkTreeNode 12 85 11 [1,4,8,0,7,2,0,6,0,10,3] [] [] t86639 = true := by
  decide +kernel
def t86638 : CertTree := (.branch false t123697 [(3,t123698),(6,t123699),(9,t123700)])
theorem t86638_ok : checkTreeNode 12 85 11 [1,4,8,0,7,2,0,6,10,0,3] [] [] t86638 = true := by
  dsimp only [t86638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123697_ok,t123698_ok,t123699_ok,t123700_ok]
  decide +kernel
def t86637 : CertTree := (.conflictDup 1 3 5 7)
theorem t86637_ok : checkTreeNode 12 85 11 [1,4,8,0,7,2,10,6,0,0,3] [] [] t86637 = true := by
  decide +kernel
def t86636 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t86636_ok : checkTreeNode 12 85 11 [1,4,8,10,7,2,0,6,0,0,3] [] [] t86636 = true := by
  decide +kernel
def t86635 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t86635_ok : checkTreeNode 12 85 11 [1,4,8,0,7,2,0,6,0,0,3] [10] [] t86635 = true := by
  decide +kernel
def t86634 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t86634_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,6,9,8,3] [] [] t86634 = true := by
  decide +kernel
def t86633 : CertTree := (.conflictDup 3 5 8 10)
theorem t86633_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,6,9,8,3] [] [] t86633 = true := by
  decide +kernel
def t86632 : CertTree := (.conflictDup 2 4 8 10)
theorem t86632_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,6,9,8,3] [] [] t86632 = true := by
  decide +kernel
def t86631 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86631_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,6,9,8,3] [10] [] t86631 = true := by
  decide +kernel
def t86630 : CertTree := (.conflictDup 5 7 9 11)
theorem t86630_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,6,8,9,3] [] [] t86630 = true := by
  decide +kernel
def t86629 : CertTree := (.conflictDup 4 6 9 11)
theorem t86629_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,6,8,9,3] [] [] t86629 = true := by
  decide +kernel
def t86628 : CertTree := (.conflictDup 2 4 8 10)
theorem t86628_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,6,8,9,3] [] [] t86628 = true := by
  decide +kernel
def t86627 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86627_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,6,8,9,3] [10] [] t86627 = true := by
  decide +kernel
def t86626 : CertTree := (.conflictDup 3 6 8 10)
theorem t86626_ok : checkTreeNode 12 85 11 [1,4,0,7,9,2,0,6,8,10,3] [] [] t86626 = true := by
  decide +kernel
def t86625 : CertTree := (.conflictDup 3 5 6 8)
theorem t86625_ok : checkTreeNode 12 85 11 [1,4,0,7,9,2,10,6,8,0,3] [] [] t86625 = true := by
  decide +kernel
def t86624 : CertTree := (.conflictDup 1 3 7 9)
theorem t86624_ok : checkTreeNode 12 85 11 [1,4,10,7,9,2,0,6,8,0,3] [] [] t86624 = true := by
  decide +kernel
def t86623 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t86623_ok : checkTreeNode 12 85 11 [1,4,0,7,9,2,0,6,8,0,3] [10] [] t86623 = true := by
  decide +kernel
def t86622 : CertTree := (.branch false t123693 [(2,t123694),(4,t123695),(8,t123696)])
theorem t86622_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,8,6,0,9,3] [] [] t86622 = true := by
  dsimp only [t86622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123693_ok,t123694_ok,t123695_ok,t123696_ok]
  decide +kernel
def t50772 : CertTree := (.conflictDup 6 8 8 10)
theorem t50772_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,9,6,8,7,3] [] [] t50772 = true := by
  decide +kernel
def t50771 : CertTree := (.advance 9 11 t86673)
theorem t50771_ok : checkTreeNode 12 85 10 [1,4,0,0,9,2,0,6,8,7,3] [] [] t50771 = true := by
  dsimp only [t50771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86673_ok]
  decide +kernel
def t50770 : CertTree := (.advance 9 11 t86672)
theorem t50770_ok : checkTreeNode 12 85 10 [1,4,0,9,0,2,0,6,8,7,3] [] [] t50770 = true := by
  dsimp only [t50770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86672_ok]
  decide +kernel
def t50769 : CertTree := (.conflictDup 0 3 7 9)
theorem t50769_ok : checkTreeNode 12 85 10 [1,4,9,0,0,2,0,6,8,7,3] [] [] t50769 = true := by
  decide +kernel
def t50768 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50768_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,0,6,8,7,3] [9] [] t50768 = true := by
  decide +kernel
def t50767 : CertTree := (.advance 9 11 t86671)
theorem t50767_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,6,9,7,3] [] [] t50767 = true := by
  dsimp only [t50767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86671_ok]
  decide +kernel
def t50766 : CertTree := (.advance 9 11 t86670)
theorem t50766_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,9,6,0,7,3] [] [] t50766 = true := by
  dsimp only [t50766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86670_ok]
  decide +kernel
def t50765 : CertTree := (.advance 9 11 t86669)
theorem t50765_ok : checkTreeNode 12 85 10 [1,4,0,8,9,2,0,6,0,7,3] [] [] t50765 = true := by
  dsimp only [t50765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86669_ok]
  decide +kernel
def t50764 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t50764_ok : checkTreeNode 12 85 10 [1,4,9,8,0,2,0,6,0,7,3] [] [] t50764 = true := by
  decide +kernel
def t50763 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50763_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,6,0,7,3] [9] [] t50763 = true := by
  decide +kernel
def t50762 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t50762_ok : checkTreeNode 12 85 10 [1,4,8,0,0,2,0,6,9,7,3] [] [] t50762 = true := by
  decide +kernel
def t50761 : CertTree := (.dual 2 [(1,p 0x25291a2108),(1,p 0x94a42108)] [])
theorem t50761_ok : checkTreeNode 12 85 10 [1,4,8,0,0,2,9,6,0,7,3] [] [] t50761 = true := by
  decide +kernel
def t50760 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t50760_ok : checkTreeNode 12 85 10 [1,4,8,0,9,2,0,6,0,7,3] [] [] t50760 = true := by
  decide +kernel
def t50759 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t50759_ok : checkTreeNode 12 85 10 [1,4,8,9,0,2,0,6,0,7,3] [] [] t50759 = true := by
  decide +kernel
def t50758 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t50758_ok : checkTreeNode 12 85 10 [1,4,8,0,0,2,0,6,0,7,3] [9] [] t50758 = true := by
  decide +kernel
def t50757 : CertTree := (.conflictDup 5 7 9 11)
theorem t50757_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,9,6,7,8,3] [] [] t50757 = true := by
  decide +kernel
def t50756 : CertTree := (.conflictDup 4 6 9 11)
theorem t50756_ok : checkTreeNode 12 85 10 [1,4,0,0,9,2,0,6,7,8,3] [] [] t50756 = true := by
  decide +kernel
def t50755 : CertTree := (.branch false t86665 [(2,t86666),(4,t86667),(6,t86668)])
theorem t50755_ok : checkTreeNode 12 85 10 [1,4,0,9,0,2,0,6,7,8,3] [] [] t50755 = true := by
  dsimp only [t50755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86665_ok,t86666_ok,t86667_ok,t86668_ok]
  decide +kernel
def t50754 : CertTree := (.conflictDup 1 3 7 9)
theorem t50754_ok : checkTreeNode 12 85 10 [1,4,9,0,0,2,0,6,7,8,3] [] [] t50754 = true := by
  decide +kernel
def t50753 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50753_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,0,6,7,8,3] [9] [] t50753 = true := by
  decide +kernel
def t50752 : CertTree := (.advance 4 6 t86664)
theorem t50752_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,0,6,7,9,3] [] [] t50752 = true := by
  dsimp only [t50752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86664_ok]
  decide +kernel
def t50751 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t50751_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,9,6,7,0,3] [] [] t50751 = true := by
  decide +kernel
def t50750 : CertTree := (.advance 4 6 t86663)
theorem t50750_ok : checkTreeNode 12 85 10 [1,4,0,9,8,2,0,6,7,0,3] [] [] t50750 = true := by
  dsimp only [t50750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86663_ok]
  decide +kernel
def t50749 : CertTree := (.conflictDup 1 3 7 9)
theorem t50749_ok : checkTreeNode 12 85 10 [1,4,9,0,8,2,0,6,7,0,3] [] [] t50749 = true := by
  decide +kernel
def t50748 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t50748_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,0,6,7,0,3] [9] [] t50748 = true := by
  decide +kernel
def t50747 : CertTree := (.branch false t86659 [(2,t86660),(4,t86661),(6,t86662)])
theorem t50747_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,6,7,9,3] [] [] t50747 = true := by
  dsimp only [t50747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86659_ok,t86660_ok,t86661_ok,t86662_ok]
  decide +kernel
def t50746 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50746_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,9,6,7,0,3] [] [] t50746 = true := by
  decide +kernel
def t50745 : CertTree := (.branch false t86655 [(2,t86656),(6,t86657),(9,t86658)])
theorem t50745_ok : checkTreeNode 12 85 10 [1,4,0,8,9,2,0,6,7,0,3] [] [] t50745 = true := by
  dsimp only [t50745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86655_ok,t86656_ok,t86657_ok,t86658_ok]
  decide +kernel
def t50744 : CertTree := (.conflictDup 1 3 7 9)
theorem t50744_ok : checkTreeNode 12 85 10 [1,4,9,8,0,2,0,6,7,0,3] [] [] t50744 = true := by
  decide +kernel
def t50743 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50743_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,6,7,0,3] [9] [] t50743 = true := by
  decide +kernel
def t50742 : CertTree := (.branch false t86650 [(2,t86651),(3,t86652),(4,t86653),(8,t86654)])
theorem t50742_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,7,6,0,8,3] [] [] t50742 = true := by
  dsimp only [t50742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86650_ok,t86651_ok,t86652_ok,t86653_ok,t86654_ok]
  decide +kernel
def t50741 : CertTree := (.branch false t86645 [(2,t86646),(3,t86647),(6,t86648),(8,t86649)])
theorem t50741_ok : checkTreeNode 12 85 10 [1,4,0,0,7,2,0,6,0,8,3] [] [] t50741 = true := by
  dsimp only [t50741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86645_ok,t86646_ok,t86647_ok,t86648_ok,t86649_ok]
  decide +kernel
def t50740 : CertTree := (.branch false t86640 [(2,t86641),(3,t86642),(6,t86643),(9,t86644)])
theorem t50740_ok : checkTreeNode 12 85 10 [1,4,0,0,7,2,0,6,8,0,3] [] [] t50740 = true := by
  dsimp only [t50740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86640_ok,t86641_ok,t86642_ok,t86643_ok,t86644_ok]
  decide +kernel
def t50739 : CertTree := (.branch false t86635 [(3,t86636),(6,t86637),(8,t86638),(9,t86639)])
theorem t50739_ok : checkTreeNode 12 85 10 [1,4,8,0,7,2,0,6,0,0,3] [] [] t50739 = true := by
  dsimp only [t50739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86635_ok,t86636_ok,t86637_ok,t86638_ok,t86639_ok]
  decide +kernel
def t50738 : CertTree := (.branch false t86631 [(2,t86632),(4,t86633),(6,t86634)])
theorem t50738_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,6,9,8,3] [] [] t50738 = true := by
  dsimp only [t50738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86631_ok,t86632_ok,t86633_ok,t86634_ok]
  decide +kernel
def t50737 : CertTree := (.conflictDup 5 7 9 11)
theorem t50737_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,9,6,0,8,3] [] [] t50737 = true := by
  decide +kernel
def t50736 : CertTree := (.conflictDup 4 6 9 11)
theorem t50736_ok : checkTreeNode 12 85 10 [1,4,0,7,9,2,0,6,0,8,3] [] [] t50736 = true := by
  decide +kernel
def t50735 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t50735_ok : checkTreeNode 12 85 10 [1,4,9,7,0,2,0,6,0,8,3] [] [] t50735 = true := by
  decide +kernel
def t50734 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50734_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,6,0,8,3] [9] [] t50734 = true := by
  decide +kernel
def t50733 : CertTree := (.branch false t86627 [(2,t86628),(4,t86629),(6,t86630)])
theorem t50733_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,6,8,9,3] [] [] t50733 = true := by
  dsimp only [t50733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86627_ok,t86628_ok,t86629_ok,t86630_ok]
  decide +kernel
def t50732 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50732_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,9,6,8,0,3] [] [] t50732 = true := by
  decide +kernel
def t50731 : CertTree := (.branch false t86623 [(2,t86624),(6,t86625),(9,t86626)])
theorem t50731_ok : checkTreeNode 12 85 10 [1,4,0,7,9,2,0,6,8,0,3] [] [] t50731 = true := by
  dsimp only [t50731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86623_ok,t86624_ok,t86625_ok,t86626_ok]
  decide +kernel
def t50730 : CertTree := (.conflictDup 0 3 7 9)
theorem t50730_ok : checkTreeNode 12 85 10 [1,4,9,7,0,2,0,6,8,0,3] [] [] t50730 = true := by
  decide +kernel
def t50729 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50729_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,6,8,0,3] [9] [] t50729 = true := by
  decide +kernel
def t50728 : CertTree := (.advance 5 7 t86622)
theorem t50728_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,6,0,9,3] [] [] t50728 = true := by
  dsimp only [t50728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86622_ok]
  decide +kernel
def t50727 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50727_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,6,9,0,3] [] [] t50727 = true := by
  decide +kernel
def t50726 : CertTree := (.conflictDup 3 5 5 8)
theorem t50726_ok : checkTreeNode 12 85 10 [1,4,0,7,9,2,8,6,0,0,3] [] [] t50726 = true := by
  decide +kernel
def t50725 : CertTree := (.conflictDup 0 3 6 8)
theorem t50725_ok : checkTreeNode 12 85 10 [1,4,9,7,0,2,8,6,0,0,3] [] [] t50725 = true := by
  decide +kernel
def t50724 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t50724_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,6,0,0,3] [9] [] t50724 = true := by
  decide +kernel
def t50723 : CertTree := (.conflictDup 0 3 9 11)
theorem t50723_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,0,6,8,9,3] [] [] t50723 = true := by
  decide +kernel
def t50722 : CertTree := (.conflictDup 1 3 5 7)
theorem t50722_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,9,6,8,0,3] [] [] t50722 = true := by
  decide +kernel
def t50721 : CertTree := (.conflictDup 1 3 4 6)
theorem t50721_ok : checkTreeNode 12 85 10 [1,4,7,0,9,2,0,6,8,0,3] [] [] t50721 = true := by
  decide +kernel
def t50720 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t50720_ok : checkTreeNode 12 85 10 [1,4,7,9,0,2,0,6,8,0,3] [] [] t50720 = true := by
  decide +kernel
def t50719 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t50719_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,0,6,8,0,3] [9] [] t50719 = true := by
  decide +kernel
def t26489 : CertTree := (.branch false t50768 [(2,t50769),(3,t50770),(4,t50771),(6,t50772)])
theorem t26489_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,6,8,7,3] [] [] t26489 = true := by
  dsimp only [t26489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50768_ok,t50769_ok,t50770_ok,t50771_ok,t50772_ok]
  decide +kernel
def t26488 : CertTree := (.conflictDup 5 7 9 11)
theorem t26488_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,6,0,7,3] [] [] t26488 = true := by
  decide +kernel
def t26487 : CertTree := (.conflictDup 4 6 9 11)
theorem t26487_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,6,0,7,3] [] [] t26487 = true := by
  decide +kernel
def t26486 : CertTree := (.branch false t50763 [(2,t50764),(4,t50765),(6,t50766),(8,t50767)])
theorem t26486_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,6,0,7,3] [] [] t26486 = true := by
  dsimp only [t26486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50763_ok,t50764_ok,t50765_ok,t50766_ok,t50767_ok]
  decide +kernel
def t26485 : CertTree := (.branch false t50758 [(3,t50759),(4,t50760),(6,t50761),(8,t50762)])
theorem t26485_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,6,0,7,3] [] [] t26485 = true := by
  dsimp only [t26485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50758_ok,t50759_ok,t50760_ok,t50761_ok,t50762_ok]
  decide +kernel
def t26484 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26484_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,6,0,7,3] [8] [] t26484 = true := by
  decide +kernel
def t26483 : CertTree := (.branch false t50753 [(2,t50754),(3,t50755),(4,t50756),(6,t50757)])
theorem t26483_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,6,7,8,3] [] [] t26483 = true := by
  dsimp only [t26483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50753_ok,t50754_ok,t50755_ok,t50756_ok,t50757_ok]
  decide +kernel
def t26482 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26482_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,6,7,0,3] [] [] t26482 = true := by
  decide +kernel
def t26481 : CertTree := (.branch false t50748 [(2,t50749),(3,t50750),(6,t50751),(9,t50752)])
theorem t26481_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,6,7,0,3] [] [] t26481 = true := by
  dsimp only [t26481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50748_ok,t50749_ok,t50750_ok,t50751_ok,t50752_ok]
  decide +kernel
def t26480 : CertTree := (.branch false t50743 [(2,t50744),(4,t50745),(6,t50746),(9,t50747)])
theorem t26480_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,6,7,0,3] [] [] t26480 = true := by
  dsimp only [t26480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50743_ok,t50744_ok,t50745_ok,t50746_ok,t50747_ok]
  decide +kernel
def t26479 : CertTree := (.conflictDup 0 3 7 9)
theorem t26479_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,6,7,0,3] [] [] t26479 = true := by
  decide +kernel
def t26478 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t26478_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,6,7,0,3] [8] [] t26478 = true := by
  decide +kernel
def t26477 : CertTree := (.advance 5 7 t50742)
theorem t26477_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,7,6,0,8,3] [] [] t26477 = true := by
  dsimp only [t26477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50742_ok]
  decide +kernel
def t26476 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26476_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,7,6,8,0,3] [] [] t26476 = true := by
  decide +kernel
def t26475 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492913c618830c2),(294,p 0x175cb4a0524e252612928f34618830c2),(588,p 0x2eb92940d1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t26475_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,7,6,0,0,3] [] [] t26475 = true := by
  decide +kernel
def t26474 : CertTree := (.dual 10003 [(233,p 0x175cb4a05a4e2d262641483c618830c2),(697,p 0x175cb4a04a4e252622394824418820c2),(698,p 0x174c94a0314a24318818c2),(2093,p 0x5294)] [])
theorem t26474_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,7,6,0,0,3] [] [] t26474 = true := by
  decide +kernel
def t26473 : CertTree := (.conflictDup 0 3 6 8)
theorem t26473_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,7,6,0,0,3] [] [] t26473 = true := by
  decide +kernel
def t26472 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26472_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,7,6,0,0,3] [8] [] t26472 = true := by
  decide +kernel
def t26471 : CertTree := (.advance 4 6 t50741)
theorem t26471_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,0,6,0,8,3] [] [] t26471 = true := by
  dsimp only [t26471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50741_ok]
  decide +kernel
def t26470 : CertTree := (.advance 4 6 t50740)
theorem t26470_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,0,6,8,0,3] [] [] t26470 = true := by
  dsimp only [t26470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50740_ok]
  decide +kernel
def t26469 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492913c618830c2),(294,p 0x175cb4a0524e252612928f34618830c2),(588,p 0x2eb92940d1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t26469_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,8,6,0,0,3] [] [] t26469 = true := by
  decide +kernel
def t26468 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26468_ok : checkTreeNode 12 85 9 [1,4,0,8,7,2,0,6,0,0,3] [] [] t26468 = true := by
  decide +kernel
def t26467 : CertTree := (.advance 4 6 t50739)
theorem t26467_ok : checkTreeNode 12 85 9 [1,4,8,0,7,2,0,6,0,0,3] [] [] t26467 = true := by
  dsimp only [t26467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50739_ok]
  decide +kernel
def t26466 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t26466_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,0,6,0,0,3] [8] [] t26466 = true := by
  decide +kernel
def t26465 : CertTree := (.branch false t50734 [(2,t50735),(4,t50736),(6,t50737),(8,t50738)])
theorem t26465_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,6,0,8,3] [] [] t26465 = true := by
  dsimp only [t26465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50734_ok,t50735_ok,t50736_ok,t50737_ok,t50738_ok]
  decide +kernel
def t26464 : CertTree := (.branch false t50729 [(2,t50730),(4,t50731),(6,t50732),(9,t50733)])
theorem t26464_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,6,8,0,3] [] [] t26464 = true := by
  dsimp only [t26464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50729_ok,t50730_ok,t50731_ok,t50732_ok,t50733_ok]
  decide +kernel
def t26463 : CertTree := (.branch false t50724 [(2,t50725),(4,t50726),(8,t50727),(9,t50728)])
theorem t26463_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,8,6,0,0,3] [] [] t26463 = true := by
  dsimp only [t26463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50724_ok,t50725_ok,t50726_ok,t50727_ok,t50728_ok]
  decide +kernel
def t26462 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26462_ok : checkTreeNode 12 85 9 [1,4,0,7,8,2,0,6,0,0,3] [] [] t26462 = true := by
  decide +kernel
def t26461 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26461_ok : checkTreeNode 12 85 9 [1,4,8,7,0,2,0,6,0,0,3] [] [] t26461 = true := by
  decide +kernel
def t26460 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26460_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,6,0,0,3] [8] [] t26460 = true := by
  decide +kernel
def t26459 : CertTree := (.conflictDup 1 3 9 11)
theorem t26459_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,6,0,8,3] [] [] t26459 = true := by
  decide +kernel
def t26458 : CertTree := (.branch false t50719 [(3,t50720),(4,t50721),(6,t50722),(9,t50723)])
theorem t26458_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,6,8,0,3] [] [] t26458 = true := by
  dsimp only [t26458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50719_ok,t50720_ok,t50721_ok,t50722_ok,t50723_ok]
  decide +kernel
def t26457 : CertTree := (.dual 9999 [(227,p 0x175cb4a05a4e2d262689041872083902),(966,p 0x5d525281a48841842082102),(739,p 0x5d525281a2108),(966,p 0x5d325281a2108),(341,p 0x2d4a162108)] [])
theorem t26457_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,8,6,0,0,3] [] [] t26457 = true := by
  decide +kernel
def t26456 : CertTree := (.dual 16 [(1,p 0x175cb4a0992730839468c41862083102),(3,p 0xba64a503c73982108),(1,p 0x2e4a523c73982108),(1,p 0x2e4a52)] [])
theorem t26456_ok : checkTreeNode 12 85 9 [1,4,7,0,8,2,0,6,0,0,3] [] [] t26456 = true := by
  decide +kernel
def t26455 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26455_ok : checkTreeNode 12 85 9 [1,4,7,8,0,2,0,6,0,0,3] [] [] t26455 = true := by
  decide +kernel
def t26454 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t26454_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,6,0,0,3] [8] [] t26454 = true := by
  decide +kernel
def t13121 : CertTree := (.branch false t26484 [(2,t26485),(3,t26486),(4,t26487),(6,t26488),(8,t26489)])
theorem t13121_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,6,0,7,3] [] [] t13121 = true := by
  dsimp only [t13121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26484_ok,t26485_ok,t26486_ok,t26487_ok,t26488_ok,t26489_ok]
  decide +kernel
def t13120 : CertTree := (.branch false t26478 [(2,t26479),(3,t26480),(4,t26481),(6,t26482),(9,t26483)])
theorem t13120_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,6,7,0,3] [] [] t13120 = true := by
  dsimp only [t13120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26478_ok,t26479_ok,t26480_ok,t26481_ok,t26482_ok,t26483_ok]
  decide +kernel
def t13119 : CertTree := (.branch false t26472 [(2,t26473),(3,t26474),(4,t26475),(8,t26476),(9,t26477)])
theorem t13119_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,7,6,0,0,3] [] [] t13119 = true := by
  dsimp only [t13119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26472_ok,t26473_ok,t26474_ok,t26475_ok,t26476_ok,t26477_ok]
  decide +kernel
def t13118 : CertTree := (.branch false t26466 [(2,t26467),(3,t26468),(6,t26469),(8,t26470),(9,t26471)])
theorem t13118_ok : checkTreeNode 12 85 8 [1,4,0,0,7,2,0,6,0,0,3] [] [] t13118 = true := by
  dsimp only [t13118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26466_ok,t26467_ok,t26468_ok,t26469_ok,t26470_ok,t26471_ok]
  decide +kernel
def t13117 : CertTree := (.branch false t26460 [(2,t26461),(4,t26462),(6,t26463),(8,t26464),(9,t26465)])
theorem t13117_ok : checkTreeNode 12 85 8 [1,4,0,7,0,2,0,6,0,0,3] [] [] t13117 = true := by
  dsimp only [t13117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26460_ok,t26461_ok,t26462_ok,t26463_ok,t26464_ok,t26465_ok]
  decide +kernel
def t13116 : CertTree := (.branch false t26454 [(3,t26455),(4,t26456),(6,t26457),(8,t26458),(9,t26459)])
theorem t13116_ok : checkTreeNode 12 85 8 [1,4,7,0,0,2,0,6,0,0,3] [] [] t13116 = true := by
  dsimp only [t13116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26454_ok,t26455_ok,t26456_ok,t26457_ok,t26458_ok,t26459_ok]
  decide +kernel
def t13115 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t13115_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,6,0,0,3] [7] [] t13115 = true := by
  decide +kernel
def t5780 : CertTree := (.branch false t13115 [(2,t13116),(3,t13117),(4,t13118),(6,t13119),(8,t13120),(9,t13121)])
theorem t5780_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,6,0,0,3] [] [] t5780 = true := by
  dsimp only [t5780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13115_ok,t13116_ok,t13117_ok,t13118_ok,t13119_ok,t13120_ok,t13121_ok]
  decide +kernel
end Pure12L85
