import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202031 : CertTree := (.conflictDup 4 7 7 10)
theorem t202031_ok : checkTreeNode 12 85 15 [1,6,0,2,9,4,14,10,12,5,3] [] [] t202031 = true := by
  decide +kernel
def t202030 : CertTree := (.conflictDup 1 3 8 11)
theorem t202030_ok : checkTreeNode 12 85 15 [1,6,14,2,9,4,0,10,12,5,3] [] [] t202030 = true := by
  decide +kernel
def t202029 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202029_ok : checkTreeNode 12 85 15 [1,6,0,2,9,4,0,10,12,5,3] [14] [] t202029 = true := by
  decide +kernel
def t202028 : CertTree := (.conflictDup 6 8 8 11)
theorem t202028_ok : checkTreeNode 12 85 15 [1,6,0,2,9,4,12,10,14,5,3] [] [] t202028 = true := by
  decide +kernel
def t202027 : CertTree := (.conflictDup 1 4 6 8)
theorem t202027_ok : checkTreeNode 12 85 15 [1,6,14,2,9,4,12,10,0,5,3] [] [] t202027 = true := by
  decide +kernel
def t202026 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202026_ok : checkTreeNode 12 85 15 [1,6,0,2,9,4,12,10,0,5,3] [14] [] t202026 = true := by
  decide +kernel
def t187664 : CertTree := (.conflictDup 3 7 7 10)
theorem t187664_ok : checkTreeNode 12 85 14 [1,6,0,2,10,4,11,9,13,5,3] [] [] t187664 = true := by
  decide +kernel
def t187663 : CertTree := (.conflictDup 0 3 6 8)
theorem t187663_ok : checkTreeNode 12 85 14 [1,6,13,2,10,4,11,9,0,5,3] [] [] t187663 = true := by
  decide +kernel
def t187662 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187662_ok : checkTreeNode 12 85 14 [1,6,0,2,10,4,11,9,0,5,3] [13] [] t187662 = true := by
  decide +kernel
def t187661 : CertTree := (.branch false t202029 [(2,t202030),(6,t202031)])
theorem t187661_ok : checkTreeNode 12 85 14 [1,6,0,2,9,4,0,10,12,5,3] [] [] t187661 = true := by
  dsimp only [t187661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202029_ok,t202030_ok,t202031_ok]
  decide +kernel
def t187660 : CertTree := (.branch false t202026 [(2,t202027),(8,t202028)])
theorem t187660_ok : checkTreeNode 12 85 14 [1,6,0,2,9,4,12,10,0,5,3] [] [] t187660 = true := by
  dsimp only [t187660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202026_ok,t202027_ok,t202028_ok]
  decide +kernel
def t160248 : CertTree := (.conflictDup 3 5 8 10)
theorem t160248_ok : checkTreeNode 12 85 13 [1,6,0,2,12,4,11,10,9,5,3] [] [] t160248 = true := by
  decide +kernel
def t160247 : CertTree := (.conflictDup 2 4 8 10)
theorem t160247_ok : checkTreeNode 12 85 13 [1,6,12,2,0,4,11,10,9,5,3] [] [] t160247 = true := by
  decide +kernel
def t160246 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160246_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,11,10,9,5,3] [12] [] t160246 = true := by
  decide +kernel
def t160245 : CertTree := (.conflictDup 3 6 8 10)
theorem t160245_ok : checkTreeNode 12 85 13 [1,6,0,2,11,4,10,9,12,5,3] [] [] t160245 = true := by
  decide +kernel
def t160244 : CertTree := (.conflictDup 0 3 6 8)
theorem t160244_ok : checkTreeNode 12 85 13 [1,6,12,2,11,4,10,9,0,5,3] [] [] t160244 = true := by
  decide +kernel
def t160243 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160243_ok : checkTreeNode 12 85 13 [1,6,0,2,11,4,10,9,0,5,3] [12] [] t160243 = true := by
  decide +kernel
def t160242 : CertTree := (.branch false t187662 [(2,t187663),(8,t187664)])
theorem t160242_ok : checkTreeNode 12 85 13 [1,6,0,2,10,4,11,9,0,5,3] [] [] t160242 = true := by
  dsimp only [t160242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187662_ok,t187663_ok,t187664_ok]
  decide +kernel
def t160241 : CertTree := (.conflictDup 3 6 8 11)
theorem t160241_ok : checkTreeNode 12 85 13 [1,6,0,2,12,4,9,11,10,5,3] [] [] t160241 = true := by
  decide +kernel
def t160240 : CertTree := (.conflictDup 1 3 8 11)
theorem t160240_ok : checkTreeNode 12 85 13 [1,6,12,2,0,4,9,11,10,5,3] [] [] t160240 = true := by
  decide +kernel
def t160239 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160239_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,9,11,10,5,3] [12] [] t160239 = true := by
  decide +kernel
def t160238 : CertTree := (.advance 4 6 t187661)
theorem t160238_ok : checkTreeNode 12 85 13 [1,6,0,2,9,4,0,10,12,5,3] [] [] t160238 = true := by
  dsimp only [t160238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187661_ok]
  decide +kernel
def t160237 : CertTree := (.advance 4 6 t187660)
theorem t160237_ok : checkTreeNode 12 85 13 [1,6,0,2,9,4,12,10,0,5,3] [] [] t160237 = true := by
  dsimp only [t160237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187660_ok]
  decide +kernel
def t160236 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t160236_ok : checkTreeNode 12 85 13 [1,6,12,2,9,4,0,10,0,5,3] [] [] t160236 = true := by
  decide +kernel
def t160235 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160235_ok : checkTreeNode 12 85 13 [1,6,0,2,9,4,0,10,0,5,3] [12] [] t160235 = true := by
  decide +kernel
def t160234 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t160234_ok : checkTreeNode 12 85 13 [1,7,0,2,0,4,12,10,5,6,3] [] [] t160234 = true := by
  decide +kernel
def t160233 : CertTree := (.conflictDup 3 5 8 11)
theorem t160233_ok : checkTreeNode 12 85 13 [1,7,0,2,12,4,0,10,5,6,3] [] [] t160233 = true := by
  decide +kernel
def t160232 : CertTree := (.conflictDup 2 4 8 11)
theorem t160232_ok : checkTreeNode 12 85 13 [1,7,12,2,0,4,0,10,5,6,3] [] [] t160232 = true := by
  decide +kernel
def t160231 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160231_ok : checkTreeNode 12 85 13 [1,7,0,2,0,4,0,10,5,6,3] [12] [] t160231 = true := by
  decide +kernel
def t121823 : CertTree := (.branch false t160246 [(2,t160247),(4,t160248)])
theorem t121823_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,11,10,9,5,3] [] [] t121823 = true := by
  dsimp only [t121823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160246_ok,t160247_ok,t160248_ok]
  decide +kernel
def t121822 : CertTree := (.conflictDup 3 6 8 11)
theorem t121822_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,0,10,9,5,3] [] [] t121822 = true := by
  decide +kernel
def t121821 : CertTree := (.conflictDup 1 3 8 11)
theorem t121821_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,0,10,9,5,3] [] [] t121821 = true := by
  decide +kernel
def t121820 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121820_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,0,10,9,5,3] [11] [] t121820 = true := by
  decide +kernel
def t121819 : CertTree := (.conflictDup 5 7 8 10)
theorem t121819_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,11,9,10,5,3] [] [] t121819 = true := by
  decide +kernel
def t121818 : CertTree := (.conflictDup 4 6 8 10)
theorem t121818_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,0,9,10,5,3] [] [] t121818 = true := by
  decide +kernel
def t121817 : CertTree := (.conflictDup 0 3 8 11)
theorem t121817_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,0,9,10,5,3] [] [] t121817 = true := by
  decide +kernel
def t121816 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121816_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,0,9,10,5,3] [11] [] t121816 = true := by
  decide +kernel
def t121815 : CertTree := (.conflictDup 6 8 8 11)
theorem t121815_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,10,9,11,5,3] [] [] t121815 = true := by
  decide +kernel
def t121814 : CertTree := (.branch false t160243 [(2,t160244),(8,t160245)])
theorem t121814_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,10,9,0,5,3] [] [] t121814 = true := by
  dsimp only [t121814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160243_ok,t160244_ok,t160245_ok]
  decide +kernel
def t121813 : CertTree := (.conflictDup 1 4 6 8)
theorem t121813_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,10,9,0,5,3] [] [] t121813 = true := by
  decide +kernel
def t121812 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121812_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,10,9,0,5,3] [11] [] t121812 = true := by
  decide +kernel
def t121811 : CertTree := (.conflictDup 3 6 8 10)
theorem t121811_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,0,9,11,5,3] [] [] t121811 = true := by
  decide +kernel
def t121810 : CertTree := (.advance 3 5 t160242)
theorem t121810_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,11,9,0,5,3] [] [] t121810 = true := by
  dsimp only [t121810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160242_ok]
  decide +kernel
def t121809 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t121809_ok : checkTreeNode 12 85 12 [1,6,11,2,10,4,0,9,0,5,3] [] [] t121809 = true := by
  decide +kernel
def t121808 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121808_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,0,9,0,5,3] [11] [] t121808 = true := by
  decide +kernel
def t121807 : CertTree := (.branch false t160239 [(2,t160240),(4,t160241)])
theorem t121807_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,9,11,10,5,3] [] [] t121807 = true := by
  dsimp only [t121807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160239_ok,t160240_ok,t160241_ok]
  decide +kernel
def t121806 : CertTree := (.conflictDup 4 6 8 10)
theorem t121806_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,9,0,10,5,3] [] [] t121806 = true := by
  decide +kernel
def t121805 : CertTree := (.conflictDup 0 3 8 11)
theorem t121805_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,9,0,10,5,3] [] [] t121805 = true := by
  decide +kernel
def t121804 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121804_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,9,0,10,5,3] [11] [] t121804 = true := by
  decide +kernel
def t121803 : CertTree := (.conflictDup 6 8 8 11)
theorem t121803_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,9,10,11,5,3] [] [] t121803 = true := by
  decide +kernel
def t121802 : CertTree := (.conflictDup 3 5 5 7)
theorem t121802_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,9,10,0,5,3] [] [] t121802 = true := by
  decide +kernel
def t121801 : CertTree := (.conflictDup 1 4 6 8)
theorem t121801_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,9,10,0,5,3] [] [] t121801 = true := by
  decide +kernel
def t121800 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121800_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,9,10,0,5,3] [11] [] t121800 = true := by
  decide +kernel
def t121799 : CertTree := (.conflictDup 3 6 8 10)
theorem t121799_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,9,0,11,5,3] [] [] t121799 = true := by
  decide +kernel
def t121798 : CertTree := (.dual 9998 [(769,p 0xb96940b49c524c3c618830c2),(1539,p 0x4a52)] [])
theorem t121798_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,9,11,0,5,3] [] [] t121798 = true := by
  decide +kernel
def t121797 : CertTree := (.conflictDup 2 4 5 7)
theorem t121797_ok : checkTreeNode 12 85 12 [1,6,11,2,10,4,9,0,0,5,3] [] [] t121797 = true := by
  decide +kernel
def t121796 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121796_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,9,0,0,5,3] [11] [] t121796 = true := by
  decide +kernel
def t121795 : CertTree := (.branch false t160235 [(2,t160236),(6,t160237),(8,t160238)])
theorem t121795_ok : checkTreeNode 12 85 12 [1,6,0,2,9,4,0,10,0,5,3] [] [] t121795 = true := by
  dsimp only [t121795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160235_ok,t160236_ok,t160237_ok,t160238_ok]
  decide +kernel
def t121794 : CertTree := (.branch false t160231 [(2,t160232),(4,t160233),(6,t160234)])
theorem t121794_ok : checkTreeNode 12 85 12 [1,7,0,2,0,4,0,10,5,6,3] [] [] t121794 = true := by
  dsimp only [t121794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160231_ok,t160232_ok,t160233_ok,t160234_ok]
  decide +kernel
def t121793 : CertTree := (.conflictDup 6 8 8 10)
theorem t121793_ok : checkTreeNode 12 85 12 [1,7,0,2,0,4,11,5,10,6,3] [] [] t121793 = true := by
  decide +kernel
def t121792 : CertTree := (.conflictDup 4 6 7 9)
theorem t121792_ok : checkTreeNode 12 85 12 [1,7,0,2,11,4,0,5,10,6,3] [] [] t121792 = true := by
  decide +kernel
def t121791 : CertTree := (.conflictDup 0 3 8 11)
theorem t121791_ok : checkTreeNode 12 85 12 [1,7,11,2,0,4,0,5,10,6,3] [] [] t121791 = true := by
  decide +kernel
def t121790 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121790_ok : checkTreeNode 12 85 12 [1,7,0,2,0,4,0,5,10,6,3] [11] [] t121790 = true := by
  decide +kernel
def t121789 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121789_ok : checkTreeNode 12 85 12 [1,7,0,2,0,4,10,5,11,6,3] [] [] t121789 = true := by
  decide +kernel
def t121788 : CertTree := (.conflictDup 4 6 6 8)
theorem t121788_ok : checkTreeNode 12 85 12 [1,7,0,2,11,4,10,5,0,6,3] [] [] t121788 = true := by
  decide +kernel
def t121787 : CertTree := (.conflictDup 0 3 5 8)
theorem t121787_ok : checkTreeNode 12 85 12 [1,7,11,2,0,4,10,5,0,6,3] [] [] t121787 = true := by
  decide +kernel
def t121786 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121786_ok : checkTreeNode 12 85 12 [1,7,0,2,0,4,10,5,0,6,3] [11] [] t121786 = true := by
  decide +kernel
def t121785 : CertTree := (.conflictDup 3 6 7 9)
theorem t121785_ok : checkTreeNode 12 85 12 [1,7,0,2,10,4,0,5,11,6,3] [] [] t121785 = true := by
  decide +kernel
def t121784 : CertTree := (.conflictDup 3 6 6 8)
theorem t121784_ok : checkTreeNode 12 85 12 [1,7,0,2,10,4,11,5,0,6,3] [] [] t121784 = true := by
  decide +kernel
def t121783 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t121783_ok : checkTreeNode 12 85 12 [1,7,11,2,10,4,0,5,0,6,3] [] [] t121783 = true := by
  decide +kernel
def t121782 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121782_ok : checkTreeNode 12 85 12 [1,7,0,2,10,4,0,5,0,6,3] [11] [] t121782 = true := by
  decide +kernel
def t84848 : CertTree := (.branch false t121820 [(2,t121821),(4,t121822),(6,t121823)])
theorem t84848_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,10,9,5,3] [] [] t84848 = true := by
  dsimp only [t84848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121820_ok,t121821_ok,t121822_ok,t121823_ok]
  decide +kernel
def t84847 : CertTree := (.conflictDup 5 7 8 10)
theorem t84847_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,0,9,5,3] [] [] t84847 = true := by
  decide +kernel
def t84846 : CertTree := (.conflictDup 4 6 8 10)
theorem t84846_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,0,9,5,3] [] [] t84846 = true := by
  decide +kernel
def t84845 : CertTree := (.conflictDup 0 3 8 11)
theorem t84845_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,0,9,5,3] [] [] t84845 = true := by
  decide +kernel
def t84844 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84844_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,0,9,5,3] [10] [] t84844 = true := by
  decide +kernel
def t84843 : CertTree := (.branch false t121816 [(2,t121817),(4,t121818),(6,t121819)])
theorem t84843_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,9,10,5,3] [] [] t84843 = true := by
  dsimp only [t84843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121816_ok,t121817_ok,t121818_ok,t121819_ok]
  decide +kernel
def t84842 : CertTree := (.branch false t121812 [(2,t121813),(4,t121814),(8,t121815)])
theorem t84842_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,9,0,5,3] [] [] t84842 = true := by
  dsimp only [t84842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121812_ok,t121813_ok,t121814_ok,t121815_ok]
  decide +kernel
def t84841 : CertTree := (.branch false t121808 [(2,t121809),(6,t121810),(8,t121811)])
theorem t84841_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,9,0,5,3] [] [] t84841 = true := by
  dsimp only [t84841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121808_ok,t121809_ok,t121810_ok,t121811_ok]
  decide +kernel
def t84840 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t84840_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,9,0,5,3] [] [] t84840 = true := by
  decide +kernel
def t84839 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84839_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,9,0,5,3] [10] [] t84839 = true := by
  decide +kernel
def t84838 : CertTree := (.branch false t121804 [(2,t121805),(4,t121806),(7,t121807)])
theorem t84838_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,0,10,5,3] [] [] t84838 = true := by
  dsimp only [t84838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121804_ok,t121805_ok,t121806_ok,t121807_ok]
  decide +kernel
def t84837 : CertTree := (.branch false t121800 [(2,t121801),(4,t121802),(8,t121803)])
theorem t84837_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,10,0,5,3] [] [] t84837 = true := by
  dsimp only [t84837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121800_ok,t121801_ok,t121802_ok,t121803_ok]
  decide +kernel
def t84836 : CertTree := (.branch false t121796 [(2,t121797),(7,t121798),(8,t121799)])
theorem t84836_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,9,0,0,5,3] [] [] t84836 = true := by
  dsimp only [t84836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121796_ok,t121797_ok,t121798_ok,t121799_ok]
  decide +kernel
def t84835 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t84835_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,9,0,0,5,3] [] [] t84835 = true := by
  decide +kernel
def t84834 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84834_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,0,0,5,3] [10] [] t84834 = true := by
  decide +kernel
def t84833 : CertTree := (.conflictDup 3 6 8 10)
theorem t84833_ok : checkTreeNode 12 85 11 [1,6,0,2,9,4,0,0,10,5,3] [] [] t84833 = true := by
  decide +kernel
def t84832 : CertTree := (.advance 3 5 t121795)
theorem t84832_ok : checkTreeNode 12 85 11 [1,6,0,2,9,4,0,10,0,5,3] [] [] t84832 = true := by
  dsimp only [t84832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121795_ok]
  decide +kernel
def t84831 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c2c418820c2),(4285,p 0x264210)] [])
theorem t84831_ok : checkTreeNode 12 85 11 [1,6,0,2,9,4,10,0,0,5,3] [] [] t84831 = true := by
  decide +kernel
def t84830 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t84830_ok : checkTreeNode 12 85 11 [1,6,10,2,9,4,0,0,0,5,3] [] [] t84830 = true := by
  decide +kernel
def t84829 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t84829_ok : checkTreeNode 12 85 11 [1,6,0,2,9,4,0,0,0,5,3] [10] [] t84829 = true := by
  decide +kernel
def t84828 : CertTree := (.advance 8 10 t121794)
theorem t84828_ok : checkTreeNode 12 85 11 [1,7,0,2,0,4,0,10,5,6,3] [] [] t84828 = true := by
  dsimp only [t84828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121794_ok]
  decide +kernel
def t84827 : CertTree := (.conflictDup 5 7 8 11)
theorem t84827_ok : checkTreeNode 12 85 11 [1,7,0,2,0,4,10,0,5,6,3] [] [] t84827 = true := by
  decide +kernel
def t84826 : CertTree := (.conflictDup 4 6 8 11)
theorem t84826_ok : checkTreeNode 12 85 11 [1,7,0,2,10,4,0,0,5,6,3] [] [] t84826 = true := by
  decide +kernel
def t84825 : CertTree := (.dual 8 [(1,p 0x5d120e61e3148),(1,p 0x4511ce61a2948)] [])
theorem t84825_ok : checkTreeNode 12 85 11 [1,7,10,2,0,4,0,0,5,6,3] [] [] t84825 = true := by
  decide +kernel
def t84824 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84824_ok : checkTreeNode 12 85 11 [1,7,0,2,0,4,0,0,5,6,3] [10] [] t84824 = true := by
  decide +kernel
def t84823 : CertTree := (.conflictDup 5 7 7 9)
theorem t84823_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,9,5,8,3] [] [] t84823 = true := by
  decide +kernel
def t84822 : CertTree := (.conflictDup 3 6 8 11)
theorem t84822_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,9,5,8,3] [] [] t84822 = true := by
  decide +kernel
def t84821 : CertTree := (.conflictDup 1 3 8 11)
theorem t84821_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,9,5,8,3] [] [] t84821 = true := by
  decide +kernel
def t84820 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84820_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,9,5,8,3] [10] [] t84820 = true := by
  decide +kernel
def t84819 : CertTree := (.conflictDup 5 7 8 10)
theorem t84819_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,8,5,9,3] [] [] t84819 = true := by
  decide +kernel
def t84818 : CertTree := (.conflictDup 3 5 9 11)
theorem t84818_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,8,5,9,3] [] [] t84818 = true := by
  decide +kernel
def t84817 : CertTree := (.conflictDup 2 4 9 11)
theorem t84817_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,8,5,9,3] [] [] t84817 = true := by
  decide +kernel
def t84816 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84816_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,8,5,9,3] [10] [] t84816 = true := by
  decide +kernel
def t84815 : CertTree := (.branch false t121790 [(2,t121791),(4,t121792),(6,t121793)])
theorem t84815_ok : checkTreeNode 12 85 11 [1,7,0,2,0,4,0,5,10,6,3] [] [] t84815 = true := by
  dsimp only [t84815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121790_ok,t121791_ok,t121792_ok,t121793_ok]
  decide +kernel
def t84814 : CertTree := (.branch false t121786 [(2,t121787),(4,t121788),(8,t121789)])
theorem t84814_ok : checkTreeNode 12 85 11 [1,7,0,2,0,4,10,5,0,6,3] [] [] t84814 = true := by
  dsimp only [t84814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121786_ok,t121787_ok,t121788_ok,t121789_ok]
  decide +kernel
def t84813 : CertTree := (.branch false t121782 [(2,t121783),(6,t121784),(8,t121785)])
theorem t84813_ok : checkTreeNode 12 85 11 [1,7,0,2,10,4,0,5,0,6,3] [] [] t84813 = true := by
  dsimp only [t84813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121782_ok,t121783_ok,t121784_ok,t121785_ok]
  decide +kernel
def t84812 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t84812_ok : checkTreeNode 12 85 11 [1,7,10,2,0,4,0,5,0,6,3] [] [] t84812 = true := by
  decide +kernel
def t84811 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84811_ok : checkTreeNode 12 85 11 [1,7,0,2,0,4,0,5,0,6,3] [10] [] t84811 = true := by
  decide +kernel
def t84810 : CertTree := (.conflictDup 5 7 7 9)
theorem t84810_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,5,9,8,3] [] [] t84810 = true := by
  decide +kernel
def t84809 : CertTree := (.conflictDup 4 6 7 9)
theorem t84809_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,5,9,8,3] [] [] t84809 = true := by
  decide +kernel
def t84808 : CertTree := (.conflictDup 0 3 8 10)
theorem t84808_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,5,9,8,3] [] [] t84808 = true := by
  decide +kernel
def t84807 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84807_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,5,9,8,3] [10] [] t84807 = true := by
  decide +kernel
def t84806 : CertTree := (.conflictDup 5 8 8 10)
theorem t84806_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,5,10,8,3] [] [] t84806 = true := by
  decide +kernel
def t84805 : CertTree := (.conflictDup 4 6 6 8)
theorem t84805_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,9,5,0,8,3] [] [] t84805 = true := by
  decide +kernel
def t84804 : CertTree := (.conflictDup 1 4 5 8)
theorem t84804_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,9,5,0,8,3] [] [] t84804 = true := by
  decide +kernel
def t84803 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84803_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,5,0,8,3] [10] [] t84803 = true := by
  decide +kernel
def t84802 : CertTree := (.dual 8 [(1,p 0x1a314824418820c2),(1,p 0x34629020c6)] [])
theorem t84802_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,5,8,9,3] [] [] t84802 = true := by
  decide +kernel
def t84801 : CertTree := (.conflictDup 3 5 9 11)
theorem t84801_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,5,8,9,3] [] [] t84801 = true := by
  decide +kernel
def t84800 : CertTree := (.conflictDup 2 4 9 11)
theorem t84800_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,5,8,9,3] [] [] t84800 = true := by
  decide +kernel
def t84799 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84799_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,5,8,9,3] [10] [] t84799 = true := by
  decide +kernel
def t48830 : CertTree := (.conflictDup 6 8 8 11)
theorem t48830_ok : checkTreeNode 12 85 10 [1,0,0,2,0,4,6,9,7,5,3] [] [] t48830 = true := by
  decide +kernel
def t48829 : CertTree := (.conflictDup 3 6 8 11)
theorem t48829_ok : checkTreeNode 12 85 10 [1,0,0,2,9,4,6,0,7,5,3] [] [] t48829 = true := by
  decide +kernel
def t48828 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t48828_ok : checkTreeNode 12 85 10 [1,0,9,2,0,4,6,0,7,5,3] [] [] t48828 = true := by
  decide +kernel
def t48827 : CertTree := (.conflictDup 0 2 5 7)
theorem t48827_ok : checkTreeNode 12 85 10 [1,9,0,2,0,4,6,0,7,5,3] [] [] t48827 = true := by
  decide +kernel
def t48826 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t48826_ok : checkTreeNode 12 85 10 [1,0,0,2,0,4,6,0,7,5,3] [9] [] t48826 = true := by
  decide +kernel
def t48825 : CertTree := (.branch false t84844 [(2,t84845),(4,t84846),(6,t84847),(7,t84848)])
theorem t48825_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,0,9,5,3] [] [] t48825 = true := by
  dsimp only [t48825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84844_ok,t84845_ok,t84846_ok,t84847_ok,t84848_ok]
  decide +kernel
def t48824 : CertTree := (.branch false t84839 [(2,t84840),(4,t84841),(6,t84842),(8,t84843)])
theorem t48824_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,9,0,5,3] [] [] t48824 = true := by
  dsimp only [t48824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84839_ok,t84840_ok,t84841_ok,t84842_ok,t84843_ok]
  decide +kernel
def t48823 : CertTree := (.branch false t84834 [(2,t84835),(4,t84836),(7,t84837),(8,t84838)])
theorem t48823_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,9,0,0,5,3] [] [] t48823 = true := by
  dsimp only [t48823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84834_ok,t84835_ok,t84836_ok,t84837_ok,t84838_ok]
  decide +kernel
def t48822 : CertTree := (.branch false t84829 [(2,t84830),(6,t84831),(7,t84832),(8,t84833)])
theorem t48822_ok : checkTreeNode 12 85 10 [1,6,0,2,9,4,0,0,0,5,3] [] [] t48822 = true := by
  dsimp only [t48822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84829_ok,t84830_ok,t84831_ok,t84832_ok,t84833_ok]
  decide +kernel
def t48821 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t48821_ok : checkTreeNode 12 85 10 [1,6,9,2,0,4,0,0,0,5,3] [] [] t48821 = true := by
  decide +kernel
def t48820 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48820_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,0,0,5,3] [9] [] t48820 = true := by
  decide +kernel
def t48819 : CertTree := (.branch false t84824 [(2,t84825),(4,t84826),(6,t84827),(7,t84828)])
theorem t48819_ok : checkTreeNode 12 85 10 [1,7,0,2,0,4,0,0,5,6,3] [] [] t48819 = true := by
  dsimp only [t48819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84824_ok,t84825_ok,t84826_ok,t84827_ok,t84828_ok]
  decide +kernel
def t48818 : CertTree := (.branch false t84820 [(2,t84821),(4,t84822),(6,t84823)])
theorem t48818_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,9,5,8,3] [] [] t48818 = true := by
  dsimp only [t48818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84820_ok,t84821_ok,t84822_ok,t84823_ok]
  decide +kernel
def t48817 : CertTree := (.conflictDup 5 7 8 10)
theorem t48817_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,9,0,5,8,3] [] [] t48817 = true := by
  decide +kernel
def t48816 : CertTree := (.conflictDup 3 5 9 11)
theorem t48816_ok : checkTreeNode 12 85 10 [1,6,0,2,9,4,0,0,5,8,3] [] [] t48816 = true := by
  decide +kernel
def t48815 : CertTree := (.conflictDup 2 4 9 11)
theorem t48815_ok : checkTreeNode 12 85 10 [1,6,9,2,0,4,0,0,5,8,3] [] [] t48815 = true := by
  decide +kernel
def t48814 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48814_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,0,5,8,3] [9] [] t48814 = true := by
  decide +kernel
def t48813 : CertTree := (.branch false t84816 [(2,t84817),(4,t84818),(6,t84819)])
theorem t48813_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,8,5,9,3] [] [] t48813 = true := by
  dsimp only [t48813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84816_ok,t84817_ok,t84818_ok,t84819_ok]
  decide +kernel
def t48812 : CertTree := (.conflictDup 5 7 7 9)
theorem t48812_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,9,8,5,0,3] [] [] t48812 = true := by
  decide +kernel
def t48811 : CertTree := (.conflictDup 4 6 7 9)
theorem t48811_ok : checkTreeNode 12 85 10 [1,6,0,2,9,4,0,8,5,0,3] [] [] t48811 = true := by
  decide +kernel
def t48810 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t48810_ok : checkTreeNode 12 85 10 [1,6,9,2,0,4,0,8,5,0,3] [] [] t48810 = true := by
  decide +kernel
def t48809 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48809_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,8,5,0,3] [9] [] t48809 = true := by
  decide +kernel
def t48808 : CertTree := (.conflictDup 5 7 9 11)
theorem t48808_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,8,0,5,9,3] [] [] t48808 = true := by
  decide +kernel
def t48807 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48807_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,8,9,5,0,3] [] [] t48807 = true := by
  decide +kernel
def t48806 : CertTree := (.dual 10005 [(667,p 0xb96a4972d071483094144a083c718838c2),(4000,p 0x5294)] [])
theorem t48806_ok : checkTreeNode 12 85 10 [1,6,0,2,9,4,8,0,5,0,3] [] [] t48806 = true := by
  decide +kernel
def t48805 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t48805_ok : checkTreeNode 12 85 10 [1,6,9,2,0,4,8,0,5,0,3] [] [] t48805 = true := by
  decide +kernel
def t48804 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48804_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,8,0,5,0,3] [9] [] t48804 = true := by
  decide +kernel
def t48803 : CertTree := (.branch false t84811 [(2,t84812),(4,t84813),(6,t84814),(8,t84815)])
theorem t48803_ok : checkTreeNode 12 85 10 [1,7,0,2,0,4,0,5,0,6,3] [] [] t48803 = true := by
  dsimp only [t48803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84811_ok,t84812_ok,t84813_ok,t84814_ok,t84815_ok]
  decide +kernel
def t48802 : CertTree := (.branch false t84807 [(2,t84808),(4,t84809),(6,t84810)])
theorem t48802_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,5,9,8,3] [] [] t48802 = true := by
  dsimp only [t48802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84807_ok,t84808_ok,t84809_ok,t84810_ok]
  decide +kernel
def t48801 : CertTree := (.branch false t84803 [(2,t84804),(4,t84805),(8,t84806)])
theorem t48801_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,9,5,0,8,3] [] [] t48801 = true := by
  dsimp only [t48801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84803_ok,t84804_ok,t84805_ok,t84806_ok]
  decide +kernel
def t48800 : CertTree := (.conflictDup 3 5 9 11)
theorem t48800_ok : checkTreeNode 12 85 10 [1,6,0,2,9,4,0,5,0,8,3] [] [] t48800 = true := by
  decide +kernel
def t48799 : CertTree := (.conflictDup 2 4 9 11)
theorem t48799_ok : checkTreeNode 12 85 10 [1,6,9,2,0,4,0,5,0,8,3] [] [] t48799 = true := by
  decide +kernel
def t48798 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48798_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,5,0,8,3] [9] [] t48798 = true := by
  decide +kernel
def t48797 : CertTree := (.branch false t84799 [(2,t84800),(4,t84801),(6,t84802)])
theorem t48797_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,5,8,9,3] [] [] t48797 = true := by
  dsimp only [t48797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84799_ok,t84800_ok,t84801_ok,t84802_ok]
  decide +kernel
def t48796 : CertTree := (.conflictDup 5 7 7 9)
theorem t48796_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,9,5,8,0,3] [] [] t48796 = true := by
  decide +kernel
def t48795 : CertTree := (.conflictDup 4 6 7 9)
theorem t48795_ok : checkTreeNode 12 85 10 [1,6,0,2,9,4,0,5,8,0,3] [] [] t48795 = true := by
  decide +kernel
def t48794 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t48794_ok : checkTreeNode 12 85 10 [1,6,9,2,0,4,0,5,8,0,3] [] [] t48794 = true := by
  decide +kernel
def t48793 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48793_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,5,8,0,3] [9] [] t48793 = true := by
  decide +kernel
def t25094 : CertTree := (.branch false t48826 [(1,t48827),(2,t48828),(4,t48829),(7,t48830)])
theorem t25094_ok : checkTreeNode 12 85 9 [1,0,0,2,0,4,6,0,7,5,3] [] [] t25094 = true := by
  dsimp only [t25094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48826_ok,t48827_ok,t48828_ok,t48829_ok,t48830_ok]
  decide +kernel
def t25093 : CertTree := (.branch false t48820 [(2,t48821),(4,t48822),(6,t48823),(7,t48824),(8,t48825)])
theorem t25093_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,0,0,5,3] [] [] t25093 = true := by
  dsimp only [t25093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48820_ok,t48821_ok,t48822_ok,t48823_ok,t48824_ok,t48825_ok]
  decide +kernel
def t25092 : CertTree := (.advance 9 11 t48819)
theorem t25092_ok : checkTreeNode 12 85 9 [1,7,0,2,0,4,0,0,5,6,3] [] [] t25092 = true := by
  dsimp only [t25092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48819_ok]
  decide +kernel
def t25091 : CertTree := (.branch false t48814 [(2,t48815),(4,t48816),(6,t48817),(7,t48818)])
theorem t25091_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,0,5,8,3] [] [] t25091 = true := by
  dsimp only [t25091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48814_ok,t48815_ok,t48816_ok,t48817_ok,t48818_ok]
  decide +kernel
def t25090 : CertTree := (.branch false t48809 [(2,t48810),(4,t48811),(6,t48812),(9,t48813)])
theorem t25090_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,8,5,0,3] [] [] t25090 = true := by
  dsimp only [t25090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48809_ok,t48810_ok,t48811_ok,t48812_ok,t48813_ok]
  decide +kernel
def t25089 : CertTree := (.branch false t48804 [(2,t48805),(4,t48806),(7,t48807),(9,t48808)])
theorem t25089_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,8,0,5,0,3] [] [] t25089 = true := by
  dsimp only [t25089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48804_ok,t48805_ok,t48806_ok,t48807_ok,t48808_ok]
  decide +kernel
def t25088 : CertTree := (.dual 11 [(1,p 0x172d492ea92730739439c834518828c2),(1,p 0xb96a4933c739818c6)] [])
theorem t25088_ok : checkTreeNode 12 85 9 [1,6,0,2,8,4,0,0,5,0,3] [] [] t25088 = true := by
  decide +kernel
def t25087 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t25087_ok : checkTreeNode 12 85 9 [1,6,8,2,0,4,0,0,5,0,3] [] [] t25087 = true := by
  decide +kernel
def t25086 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t25086_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,0,5,0,3] [8] [] t25086 = true := by
  decide +kernel
def t25085 : CertTree := (.advance 9 11 t48803)
theorem t25085_ok : checkTreeNode 12 85 9 [1,7,0,2,0,4,0,5,0,6,3] [] [] t25085 = true := by
  dsimp only [t25085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48803_ok]
  decide +kernel
def t25084 : CertTree := (.branch false t48798 [(2,t48799),(4,t48800),(6,t48801),(8,t48802)])
theorem t25084_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,5,0,8,3] [] [] t25084 = true := by
  dsimp only [t25084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48798_ok,t48799_ok,t48800_ok,t48801_ok,t48802_ok]
  decide +kernel
def t25083 : CertTree := (.branch false t48793 [(2,t48794),(4,t48795),(6,t48796),(9,t48797)])
theorem t25083_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,5,8,0,3] [] [] t25083 = true := by
  dsimp only [t25083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48793_ok,t48794_ok,t48795_ok,t48796_ok,t48797_ok]
  decide +kernel
def t25082 : CertTree := (.dual 10000 [(286,p 0x175cb4a05a4e2d262241483c618830c2),(285,p 0x175cb4a05a4e292622414834518828c2),(572,p 0xbae525025271a314824418820c2)] [])
theorem t25082_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,8,5,0,0,3] [] [] t25082 = true := by
  decide +kernel
def t25081 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25081_ok : checkTreeNode 12 85 9 [1,6,0,2,8,4,0,5,0,0,3] [] [] t25081 = true := by
  decide +kernel
def t25080 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t25080_ok : checkTreeNode 12 85 9 [1,6,8,2,0,4,0,5,0,0,3] [] [] t25080 = true := by
  decide +kernel
def t25079 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t25079_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,5,0,0,3] [8] [] t25079 = true := by
  decide +kernel
def t12213 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12213_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,7,6,5,3] [] [] t12213 = true := by
  decide +kernel
def t12212 : CertTree := (.conflictDup 5 7 8 10)
theorem t12212_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,7,0,6,5,3] [] [] t12212 = true := by
  decide +kernel
def t12211 : CertTree := (.conflictDup 4 6 8 10)
theorem t12211_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,0,0,6,5,3] [] [] t12211 = true := by
  decide +kernel
def t12210 : CertTree := (.dual 9998 [(563,p 0x5d320e61e394818a3122082),(845,p 0x5d320e61e314814a3122082),(141,p 0x2278e730d14a4122082),(352,p 0xf1ce60a1082)] [])
theorem t12210_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,0,0,6,5,3] [] [] t12210 = true := by
  decide +kernel
def t12209 : CertTree := (.conflictDup 0 2 9 11)
theorem t12209_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,0,0,6,5,3] [] [] t12209 = true := by
  decide +kernel
def t12208 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12208_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,0,6,5,3] [7] [] t12208 = true := by
  decide +kernel
def t12207 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12207_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,6,7,5,3] [] [] t12207 = true := by
  decide +kernel
def t12206 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12206_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,7,6,0,5,3] [] [] t12206 = true := by
  decide +kernel
def t12205 : CertTree := (.dual 10001 [(211,p 0xb9694172ce612728939069a3082),(578,p 0xb96941524e610728839069a3082),(264,p 0xb92940739c48a1082),(789,p 0x25290a1082)] [])
theorem t12205_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,0,6,0,5,3] [] [] t12205 = true := by
  decide +kernel
def t12204 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(556,p 0xb92941120e61a294814a3122082),(1111,p 0x39ce)] [])
theorem t12204_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,0,6,0,5,3] [] [] t12204 = true := by
  decide +kernel
def t12203 : CertTree := (.conflictDup 0 2 9 11)
theorem t12203_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,0,6,0,5,3] [] [] t12203 = true := by
  decide +kernel
def t12202 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t12202_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,6,0,5,3] [7] [] t12202 = true := by
  decide +kernel
def t12201 : CertTree := (.advance 9 11 t25094)
theorem t12201_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,0,7,5,3] [] [] t12201 = true := by
  dsimp only [t12201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25094_ok]
  decide +kernel
def t12200 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12200_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,7,0,5,3] [] [] t12200 = true := by
  decide +kernel
def t12199 : CertTree := (.dual 9998 [(294,p 0xbae5a0e290614828841079a3082),(294,p 0x5d7290712830941469a3082),(294,p 0x174c841c38e1882),(294,p 0x5c942038e1882),(883,p 0x4c842038a1082)] [])
theorem t12199_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,6,0,0,5,3] [] [] t12199 = true := by
  decide +kernel
def t12198 : CertTree := (.dual 8 [(1,p 0xbae4a0e21061e394818a3122082),(1,p 0x1321080a1082)] [])
theorem t12198_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,6,0,0,5,3] [] [] t12198 = true := by
  decide +kernel
def t12197 : CertTree := (.conflictDup 0 2 9 11)
theorem t12197_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,6,0,0,5,3] [] [] t12197 = true := by
  decide +kernel
def t12196 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t12196_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,0,0,5,3] [7] [] t12196 = true := by
  decide +kernel
def t12195 : CertTree := (.advance 9 11 t25093)
theorem t12195_ok : checkTreeNode 12 85 8 [1,6,0,2,0,4,0,0,0,5,3] [] [] t12195 = true := by
  dsimp only [t12195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25093_ok]
  decide +kernel
def t12194 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12194_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,7,5,6,3] [] [] t12194 = true := by
  decide +kernel
def t12193 : CertTree := (.conflictDup 5 7 8 10)
theorem t12193_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,7,0,5,6,3] [] [] t12193 = true := by
  decide +kernel
def t12192 : CertTree := (.conflictDup 3 5 9 11)
theorem t12192_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,0,0,5,6,3] [] [] t12192 = true := by
  decide +kernel
def t12191 : CertTree := (.conflictDup 2 4 9 11)
theorem t12191_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,0,0,5,6,3] [] [] t12191 = true := by
  decide +kernel
def t12190 : CertTree := (.advance 0 2 t25092)
theorem t12190_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,0,0,5,6,3] [] [] t12190 = true := by
  dsimp only [t12190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25092_ok]
  decide +kernel
def t12189 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12189_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,0,5,6,3] [7] [] t12189 = true := by
  decide +kernel
def t12188 : CertTree := (.conflictDup 5 7 9 11)
theorem t12188_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,0,5,7,3] [] [] t12188 = true := by
  decide +kernel
def t12187 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t12187_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,7,5,0,3] [] [] t12187 = true := by
  decide +kernel
def t12186 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283084146962882),(1,p 0x5cb524b9283884185922082),(2,p 0x5cb524b9083884184922082),(3,p 0x2e5a9244841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t12186_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,6,0,5,0,3] [] [] t12186 = true := by
  decide +kernel
def t12185 : CertTree := (.dual 10002 [(882,p 0x172d492e4a0e25061e394818a3122082),(294,p 0x172d492e4a0e21061e314814a3122082),(295,p 0x5cb524990838d18a4122082),(588,p 0x1729490a1082)] [])
theorem t12185_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,6,0,5,0,3] [] [] t12185 = true := by
  decide +kernel
def t12184 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e39482c418820c2),(2857,p 0x5294)] [])
theorem t12184_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,6,0,5,0,3] [] [] t12184 = true := by
  decide +kernel
def t12183 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t12183_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,0,5,0,3] [7] [] t12183 = true := by
  decide +kernel
def t12182 : CertTree := (.branch false t25086 [(2,t25087),(4,t25088),(6,t25089),(7,t25090),(9,t25091)])
theorem t12182_ok : checkTreeNode 12 85 8 [1,6,0,2,0,4,0,0,5,0,3] [] [] t12182 = true := by
  dsimp only [t12182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25086_ok,t25087_ok,t25088_ok,t25089_ok,t25090_ok,t25091_ok]
  decide +kernel
def t12181 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12181_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,5,7,6,3] [] [] t12181 = true := by
  decide +kernel
def t12180 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12180_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,7,5,0,6,3] [] [] t12180 = true := by
  decide +kernel
def t12179 : CertTree := (.conflictDup 3 5 9 11)
theorem t12179_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,0,5,0,6,3] [] [] t12179 = true := by
  decide +kernel
def t12178 : CertTree := (.conflictDup 2 4 9 11)
theorem t12178_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,0,5,0,6,3] [] [] t12178 = true := by
  decide +kernel
def t12177 : CertTree := (.advance 0 2 t25085)
theorem t12177_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,0,5,0,6,3] [] [] t12177 = true := by
  dsimp only [t12177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25085_ok]
  decide +kernel
def t12176 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t12176_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,5,0,6,3] [7] [] t12176 = true := by
  decide +kernel
def t12175 : CertTree := (.branch false t25079 [(2,t25080),(4,t25081),(6,t25082),(8,t25083),(9,t25084)])
theorem t12175_ok : checkTreeNode 12 85 8 [1,6,0,2,0,4,0,5,0,0,3] [] [] t12175 = true := by
  dsimp only [t12175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25079_ok,t25080_ok,t25081_ok,t25082_ok,t25083_ok,t25084_ok]
  decide +kernel
def t5137 : CertTree := (.branch false t12208 [(1,t12209),(2,t12210),(4,t12211),(6,t12212),(7,t12213)])
theorem t5137_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,0,6,5,3] [] [] t5137 = true := by
  dsimp only [t5137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12208_ok,t12209_ok,t12210_ok,t12211_ok,t12212_ok,t12213_ok]
  decide +kernel
def t5136 : CertTree := (.branch false t12202 [(1,t12203),(2,t12204),(4,t12205),(6,t12206),(8,t12207)])
theorem t5136_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,6,0,5,3] [] [] t5136 = true := by
  dsimp only [t5136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12202_ok,t12203_ok,t12204_ok,t12205_ok,t12206_ok,t12207_ok]
  decide +kernel
def t5135 : CertTree := (.branch false t12196 [(1,t12197),(2,t12198),(4,t12199),(7,t12200),(8,t12201)])
theorem t5135_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,6,0,0,5,3] [] [] t5135 = true := by
  dsimp only [t5135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12196_ok,t12197_ok,t12198_ok,t12199_ok,t12200_ok,t12201_ok]
  decide +kernel
def t5134 : CertTree := (.conflictDup 3 5 9 11)
theorem t5134_ok : checkTreeNode 12 85 7 [1,0,0,2,6,4,0,0,0,5,3] [] [] t5134 = true := by
  decide +kernel
def t5133 : CertTree := (.conflictDup 2 4 9 11)
theorem t5133_ok : checkTreeNode 12 85 7 [1,0,6,2,0,4,0,0,0,5,3] [] [] t5133 = true := by
  decide +kernel
def t5132 : CertTree := (.advance 0 2 t12195)
theorem t5132_ok : checkTreeNode 12 85 7 [1,6,0,2,0,4,0,0,0,5,3] [] [] t5132 = true := by
  dsimp only [t5132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12195_ok]
  decide +kernel
def t5131 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5131_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,0,0,5,3] [6] [] t5131 = true := by
  decide +kernel
def t5130 : CertTree := (.branch false t12189 [(1,t12190),(2,t12191),(4,t12192),(6,t12193),(7,t12194)])
theorem t5130_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,0,5,6,3] [] [] t5130 = true := by
  dsimp only [t5130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12189_ok,t12190_ok,t12191_ok,t12192_ok,t12193_ok,t12194_ok]
  decide +kernel
def t5129 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5129_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,6,5,0,3] [] [] t5129 = true := by
  decide +kernel
def t5128 : CertTree := (.branch false t12183 [(1,t12184),(2,t12185),(4,t12186),(7,t12187),(9,t12188)])
theorem t5128_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,6,0,5,0,3] [] [] t5128 = true := by
  dsimp only [t5128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12183_ok,t12184_ok,t12185_ok,t12186_ok,t12187_ok,t12188_ok]
  decide +kernel
def t5127 : CertTree := (.dual 10002 [(531,p 0x2e5a925d724e61072873906962882),(439,p 0x2e5a925d320e60e72873906962882),(151,p 0x2e5a9254739c48a1082),(19,p 0xb96a4931ce70a1082),(15,p 0xb94a4931ce70a1082),(370,p 0xb94a4911ce70a1082),(195,p 0x16a5111ce70a1082),(337,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t5127_ok : checkTreeNode 12 85 7 [1,0,0,2,6,4,0,0,5,0,3] [] [] t5127 = true := by
  decide +kernel
def t5126 : CertTree := (.dual 10004 [(152,p 0x2e5a925d524e61e39481ca31a3082),(1212,p 0x2e5a925d320e61e314814a3122082),(151,p 0x2e5a9244f1ce61a314814a3122082),(152,p 0xb94a48f1ce60a1082),(606,p 0xa52839ce)] [])
theorem t5126_ok : checkTreeNode 12 85 7 [1,0,6,2,0,4,0,0,5,0,3] [] [] t5126 = true := by
  decide +kernel
def t5125 : CertTree := (.advance 0 2 t12182)
theorem t5125_ok : checkTreeNode 12 85 7 [1,6,0,2,0,4,0,0,5,0,3] [] [] t5125 = true := by
  dsimp only [t5125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12182_ok]
  decide +kernel
def t5124 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t5124_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,0,5,0,3] [6] [] t5124 = true := by
  decide +kernel
def t5123 : CertTree := (.branch false t12176 [(1,t12177),(2,t12178),(4,t12179),(6,t12180),(8,t12181)])
theorem t5123_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,5,0,6,3] [] [] t5123 = true := by
  dsimp only [t5123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12176_ok,t12177_ok,t12178_ok,t12179_ok,t12180_ok,t12181_ok]
  decide +kernel
def t5122 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5122_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,5,6,0,3] [] [] t5122 = true := by
  decide +kernel
def t5121 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t5121_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,6,5,0,0,3] [] [] t5121 = true := by
  decide +kernel
def t5120 : CertTree := (.dual 9998 [(476,p 0x2eb9694172ce616728839069a3082),(238,p 0x175cb4a0992730839469a3082),(476,p 0x174c94a038a1082),(953,p 0xb52838a1082)] [])
theorem t5120_ok : checkTreeNode 12 85 7 [1,0,0,2,6,4,0,5,0,0,3] [] [] t5120 = true := by
  decide +kernel
def t5119 : CertTree := (.dual 10000 [(84,p 0x2eb9694172ce622414820a31e3882),(64,p 0x2eb96941320e62239481ca31a3082),(1139,p 0x2eb96941320e61e314814a3122082),(63,p 0x2eb96941120e61e314814a3122082),(190,p 0x1725292241cc18a5122082)] [])
theorem t5119_ok : checkTreeNode 12 85 7 [1,0,6,2,0,4,0,5,0,0,3] [] [] t5119 = true := by
  decide +kernel
def t5118 : CertTree := (.advance 0 2 t12175)
theorem t5118_ok : checkTreeNode 12 85 7 [1,6,0,2,0,4,0,5,0,0,3] [] [] t5118 = true := by
  dsimp only [t5118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12175_ok]
  decide +kernel
def t5117 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t5117_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,5,0,0,3] [6] [] t5117 = true := by
  decide +kernel
def t1817 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t1817_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,0,0,0,3] [5] [] t1817 = true := by
  decide +kernel
def t1816 : CertTree := (.branch false t5131 [(1,t5132),(2,t5133),(4,t5134),(6,t5135),(7,t5136),(8,t5137)])
theorem t1816_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,0,0,5,3] [] [] t1816 = true := by
  dsimp only [t1816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5131_ok,t5132_ok,t5133_ok,t5134_ok,t5135_ok,t5136_ok,t5137_ok]
  decide +kernel
def t1815 : CertTree := (.branch false t5124 [(1,t5125),(2,t5126),(4,t5127),(6,t5128),(7,t5129),(9,t5130)])
theorem t1815_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,0,5,0,3] [] [] t1815 = true := by
  dsimp only [t1815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5124_ok,t5125_ok,t5126_ok,t5127_ok,t5128_ok,t5129_ok,t5130_ok]
  decide +kernel
def t1814 : CertTree := (.branch false t5117 [(1,t5118),(2,t5119),(4,t5120),(6,t5121),(8,t5122),(9,t5123)])
theorem t1814_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,5,0,0,3] [] [] t1814 = true := by
  dsimp only [t1814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5117_ok,t5118_ok,t5119_ok,t5120_ok,t5121_ok,t5122_ok,t5123_ok]
  decide +kernel
end Pure12L85
