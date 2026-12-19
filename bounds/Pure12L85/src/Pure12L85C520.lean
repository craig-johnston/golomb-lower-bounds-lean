import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202898 : CertTree := (.conflictDup 0 4 8 11)
theorem t202898_ok : checkTreeNode 12 85 15 [1,4,8,11,9,6,0,2,14,7,3] [] [] t202898 = true := by
  decide +kernel
def t202897 : CertTree := (.conflictDup 3 5 5 7)
theorem t202897_ok : checkTreeNode 12 85 15 [1,4,8,11,9,6,14,2,0,7,3] [] [] t202897 = true := by
  decide +kernel
def t202896 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202896_ok : checkTreeNode 12 85 15 [1,4,8,11,9,6,0,2,0,7,3] [14] [] t202896 = true := by
  decide +kernel
def t202895 : CertTree := (.conflictDup 4 7 8 11)
theorem t202895_ok : checkTreeNode 12 85 15 [1,4,0,10,12,6,7,2,14,8,3] [] [] t202895 = true := by
  decide +kernel
def t202894 : CertTree := (.conflictDup 1 3 4 6)
theorem t202894_ok : checkTreeNode 12 85 15 [1,4,14,10,12,6,7,2,0,8,3] [] [] t202894 = true := by
  decide +kernel
def t202893 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202893_ok : checkTreeNode 12 85 15 [1,4,0,10,12,6,7,2,0,8,3] [14] [] t202893 = true := by
  decide +kernel
def t202892 : CertTree := (.conflictDup 5 7 7 10)
theorem t202892_ok : checkTreeNode 12 85 15 [1,4,0,9,7,6,14,2,10,8,3] [] [] t202892 = true := by
  decide +kernel
def t202891 : CertTree := (.conflictDup 1 3 8 10)
theorem t202891_ok : checkTreeNode 12 85 15 [1,4,14,9,7,6,0,2,10,8,3] [] [] t202891 = true := by
  decide +kernel
def t202890 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202890_ok : checkTreeNode 12 85 15 [1,4,0,9,7,6,0,2,10,8,3] [14] [] t202890 = true := by
  decide +kernel
def t202889 : CertTree := (.conflictDup 5 7 8 11)
theorem t202889_ok : checkTreeNode 12 85 15 [1,4,0,11,7,6,14,2,8,9,3] [] [] t202889 = true := by
  decide +kernel
def t202888 : CertTree := (.conflictDup 0 3 7 10)
theorem t202888_ok : checkTreeNode 12 85 15 [1,4,14,11,7,6,0,2,8,9,3] [] [] t202888 = true := by
  decide +kernel
def t202887 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202887_ok : checkTreeNode 12 85 15 [1,4,0,11,7,6,0,2,8,9,3] [14] [] t202887 = true := by
  decide +kernel
def t189695 : CertTree := (.conflictDup 4 7 8 11)
theorem t189695_ok : checkTreeNode 12 85 14 [1,4,0,12,8,6,9,2,13,7,3] [] [] t189695 = true := by
  decide +kernel
def t189694 : CertTree := (.conflictDup 1 3 5 8)
theorem t189694_ok : checkTreeNode 12 85 14 [1,4,13,12,8,6,9,2,0,7,3] [] [] t189694 = true := by
  decide +kernel
def t189693 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189693_ok : checkTreeNode 12 85 14 [1,4,0,12,8,6,9,2,0,7,3] [13] [] t189693 = true := by
  decide +kernel
def t189692 : CertTree := (.conflictDup 3 5 8 10)
theorem t189692_ok : checkTreeNode 12 85 14 [1,4,0,8,12,6,9,2,13,7,3] [] [] t189692 = true := by
  decide +kernel
def t189691 : CertTree := (.conflictDup 1 3 5 8)
theorem t189691_ok : checkTreeNode 12 85 14 [1,4,13,8,12,6,9,2,0,7,3] [] [] t189691 = true := by
  decide +kernel
def t189690 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189690_ok : checkTreeNode 12 85 14 [1,4,0,8,12,6,9,2,0,7,3] [13] [] t189690 = true := by
  decide +kernel
def t189689 : CertTree := (.branch false t202896 [(6,t202897),(8,t202898)])
theorem t189689_ok : checkTreeNode 12 85 14 [1,4,8,11,9,6,0,2,0,7,3] [] [] t189689 = true := by
  dsimp only [t189689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202896_ok,t202897_ok,t202898_ok]
  decide +kernel
def t189688 : CertTree := (.branch false t202893 [(2,t202894),(8,t202895)])
theorem t189688_ok : checkTreeNode 12 85 14 [1,4,0,10,12,6,7,2,0,8,3] [] [] t189688 = true := by
  dsimp only [t189688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202893_ok,t202894_ok,t202895_ok]
  decide +kernel
def t189687 : CertTree := (.branch false t202890 [(2,t202891),(6,t202892)])
theorem t189687_ok : checkTreeNode 12 85 14 [1,4,0,9,7,6,0,2,10,8,3] [] [] t189687 = true := by
  dsimp only [t189687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202890_ok,t202891_ok,t202892_ok]
  decide +kernel
def t189686 : CertTree := (.branch false t202887 [(2,t202888),(6,t202889)])
theorem t189686_ok : checkTreeNode 12 85 14 [1,4,0,11,7,6,0,2,8,9,3] [] [] t189686 = true := by
  dsimp only [t189686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202887_ok,t202888_ok,t202889_ok]
  decide +kernel
def t189685 : CertTree := (.conflictDup 5 8 8 11)
theorem t189685_ok : checkTreeNode 12 85 14 [1,4,0,7,9,6,13,2,10,8,3] [] [] t189685 = true := by
  decide +kernel
def t189684 : CertTree := (.conflictDup 0 3 8 10)
theorem t189684_ok : checkTreeNode 12 85 14 [1,4,13,7,9,6,0,2,10,8,3] [] [] t189684 = true := by
  decide +kernel
def t189683 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t189683_ok : checkTreeNode 12 85 14 [1,4,0,7,9,6,0,2,10,8,3] [13] [] t189683 = true := by
  decide +kernel
def t163487 : CertTree := (.conflictDup 4 6 7 9)
theorem t163487_ok : checkTreeNode 12 85 13 [1,4,0,0,8,6,9,2,12,7,3] [] [] t163487 = true := by
  decide +kernel
def t163486 : CertTree := (.branch false t189693 [(2,t189694),(8,t189695)])
theorem t163486_ok : checkTreeNode 12 85 13 [1,4,0,12,8,6,9,2,0,7,3] [] [] t163486 = true := by
  dsimp only [t163486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189693_ok,t189694_ok,t189695_ok]
  decide +kernel
def t163485 : CertTree := (.conflictDup 0 3 5 8)
theorem t163485_ok : checkTreeNode 12 85 13 [1,4,12,0,8,6,9,2,0,7,3] [] [] t163485 = true := by
  decide +kernel
def t163484 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163484_ok : checkTreeNode 12 85 13 [1,4,0,0,8,6,9,2,0,7,3] [12] [] t163484 = true := by
  decide +kernel
def t163483 : CertTree := (.conflictDup 1 4 7 11)
theorem t163483_ok : checkTreeNode 12 85 13 [1,4,11,9,8,6,0,2,12,7,3] [] [] t163483 = true := by
  decide +kernel
def t163482 : CertTree := (.conflictDup 4 6 6 8)
theorem t163482_ok : checkTreeNode 12 85 13 [1,4,11,9,8,6,12,2,0,7,3] [] [] t163482 = true := by
  decide +kernel
def t163481 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163481_ok : checkTreeNode 12 85 13 [1,4,11,9,8,6,0,2,0,7,3] [12] [] t163481 = true := by
  decide +kernel
def t163480 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163480_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,9,2,12,7,3] [] [] t163480 = true := by
  decide +kernel
def t163479 : CertTree := (.branch false t189690 [(2,t189691),(8,t189692)])
theorem t163479_ok : checkTreeNode 12 85 13 [1,4,0,8,12,6,9,2,0,7,3] [] [] t163479 = true := by
  dsimp only [t163479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189690_ok,t189691_ok,t189692_ok]
  decide +kernel
def t163478 : CertTree := (.conflictDup 0 3 5 8)
theorem t163478_ok : checkTreeNode 12 85 13 [1,4,12,8,0,6,9,2,0,7,3] [] [] t163478 = true := by
  decide +kernel
def t163477 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163477_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,9,2,0,7,3] [12] [] t163477 = true := by
  decide +kernel
def t163476 : CertTree := (.advance 0 3 t189689)
theorem t163476_ok : checkTreeNode 12 85 13 [1,4,8,11,9,6,0,2,0,7,3] [] [] t163476 = true := by
  dsimp only [t163476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189689_ok]
  decide +kernel
def t163475 : CertTree := (.conflictDup 5 8 8 11)
theorem t163475_ok : checkTreeNode 12 85 13 [1,4,11,0,8,6,12,2,7,10,3] [] [] t163475 = true := by
  decide +kernel
def t163474 : CertTree := (.conflictDup 3 5 8 11)
theorem t163474_ok : checkTreeNode 12 85 13 [1,4,11,12,8,6,0,2,7,10,3] [] [] t163474 = true := by
  decide +kernel
def t163473 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t163473_ok : checkTreeNode 12 85 13 [1,4,11,0,8,6,0,2,7,10,3] [12] [] t163473 = true := by
  decide +kernel
def t163472 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163472_ok : checkTreeNode 12 85 13 [1,4,0,10,0,6,7,2,12,8,3] [] [] t163472 = true := by
  decide +kernel
def t163471 : CertTree := (.advance 5 7 t189688)
theorem t163471_ok : checkTreeNode 12 85 13 [1,4,0,10,12,6,7,2,0,8,3] [] [] t163471 = true := by
  dsimp only [t163471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189688_ok]
  decide +kernel
def t163470 : CertTree := (.dual 2 [(1,p 0x4c94a0294a),(1,p 0x294a)] [])
theorem t163470_ok : checkTreeNode 12 85 13 [1,4,12,10,0,6,7,2,0,8,3] [] [] t163470 = true := by
  decide +kernel
def t163469 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163469_ok : checkTreeNode 12 85 13 [1,4,0,10,0,6,7,2,0,8,3] [12] [] t163469 = true := by
  decide +kernel
def t163468 : CertTree := (.advance 4 6 t189687)
theorem t163468_ok : checkTreeNode 12 85 13 [1,4,0,9,7,6,0,2,10,8,3] [] [] t163468 = true := by
  dsimp only [t163468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189687_ok]
  decide +kernel
def t163467 : CertTree := (.advance 4 6 t189686)
theorem t163467_ok : checkTreeNode 12 85 13 [1,4,0,11,7,6,0,2,8,9,3] [] [] t163467 = true := by
  dsimp only [t163467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189686_ok]
  decide +kernel
def t163466 : CertTree := (.branch false t189683 [(2,t189684),(6,t189685)])
theorem t163466_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,0,2,10,8,3] [] [] t163466 = true := by
  dsimp only [t163466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189683_ok,t189684_ok,t189685_ok]
  decide +kernel
def t125810 : CertTree := (.branch false t163484 [(2,t163485),(3,t163486),(8,t163487)])
theorem t125810_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,9,2,0,7,3] [] [] t125810 = true := by
  dsimp only [t125810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163484_ok,t163485_ok,t163486_ok,t163487_ok]
  decide +kernel
def t125809 : CertTree := (.conflictDup 3 6 7 11)
theorem t125809_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,0,2,11,7,3] [] [] t125809 = true := by
  decide +kernel
def t125808 : CertTree := (.conflictDup 3 5 5 7)
theorem t125808_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,11,2,0,7,3] [] [] t125808 = true := by
  decide +kernel
def t125807 : CertTree := (.branch false t163481 [(6,t163482),(8,t163483)])
theorem t125807_ok : checkTreeNode 12 85 12 [1,4,11,9,8,6,0,2,0,7,3] [] [] t125807 = true := by
  dsimp only [t125807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163481_ok,t163482_ok,t163483_ok]
  decide +kernel
def t125806 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125806_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,0,2,0,7,3] [11] [] t125806 = true := by
  decide +kernel
def t125805 : CertTree := (.branch false t163477 [(2,t163478),(4,t163479),(8,t163480)])
theorem t125805_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,9,2,0,7,3] [] [] t125805 = true := by
  dsimp only [t125805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163477_ok,t163478_ok,t163479_ok,t163480_ok]
  decide +kernel
def t125804 : CertTree := (.conflictDup 3 6 7 11)
theorem t125804_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,0,2,11,7,3] [] [] t125804 = true := by
  decide +kernel
def t125803 : CertTree := (.conflictDup 3 5 5 7)
theorem t125803_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,11,2,0,7,3] [] [] t125803 = true := by
  decide +kernel
def t125802 : CertTree := (.conflictDup 1 3 4 6)
theorem t125802_ok : checkTreeNode 12 85 12 [1,4,11,8,9,6,0,2,0,7,3] [] [] t125802 = true := by
  decide +kernel
def t125801 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125801_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,0,2,0,7,3] [11] [] t125801 = true := by
  decide +kernel
def t125800 : CertTree := (.conflictDup 1 4 8 11)
theorem t125800_ok : checkTreeNode 12 85 12 [1,4,9,8,0,6,0,2,11,7,3] [] [] t125800 = true := by
  decide +kernel
def t125799 : CertTree := (.conflictDup 1 3 6 8)
theorem t125799_ok : checkTreeNode 12 85 12 [1,4,9,8,0,6,11,2,0,7,3] [] [] t125799 = true := by
  decide +kernel
def t125798 : CertTree := (.conflictDup 2 4 4 6)
theorem t125798_ok : checkTreeNode 12 85 12 [1,4,9,8,11,6,0,2,0,7,3] [] [] t125798 = true := by
  decide +kernel
def t125797 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125797_ok : checkTreeNode 12 85 12 [1,4,9,8,0,6,0,2,0,7,3] [11] [] t125797 = true := by
  decide +kernel
def t125796 : CertTree := (.conflictDup 0 3 7 9)
theorem t125796_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,0,2,11,7,3] [] [] t125796 = true := by
  decide +kernel
def t125795 : CertTree := (.conflictDup 0 3 6 8)
theorem t125795_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,11,2,0,7,3] [] [] t125795 = true := by
  decide +kernel
def t125794 : CertTree := (.advance 1 3 t163476)
theorem t125794_ok : checkTreeNode 12 85 12 [1,4,8,11,9,6,0,2,0,7,3] [] [] t125794 = true := by
  dsimp only [t125794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163476_ok]
  decide +kernel
def t125793 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125793_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,0,2,0,7,3] [11] [] t125793 = true := by
  decide +kernel
def t125792 : CertTree := (.conflictDup 1 4 8 11)
theorem t125792_ok : checkTreeNode 12 85 12 [1,4,8,9,0,6,0,2,11,7,3] [] [] t125792 = true := by
  decide +kernel
def t125791 : CertTree := (.conflictDup 0 3 6 8)
theorem t125791_ok : checkTreeNode 12 85 12 [1,4,8,9,0,6,11,2,0,7,3] [] [] t125791 = true := by
  decide +kernel
def t125790 : CertTree := (.conflictDup 2 4 4 6)
theorem t125790_ok : checkTreeNode 12 85 12 [1,4,8,9,11,6,0,2,0,7,3] [] [] t125790 = true := by
  decide +kernel
def t125789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125789_ok : checkTreeNode 12 85 12 [1,4,8,9,0,6,0,2,0,7,3] [11] [] t125789 = true := by
  decide +kernel
def t125788 : CertTree := (.conflictDup 6 8 9 11)
theorem t125788_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,11,2,7,10,3] [] [] t125788 = true := by
  decide +kernel
def t125787 : CertTree := (.conflictDup 3 5 7 10)
theorem t125787_ok : checkTreeNode 12 85 12 [1,4,0,11,8,6,0,2,7,10,3] [] [] t125787 = true := by
  decide +kernel
def t125786 : CertTree := (.branch false t163473 [(3,t163474),(6,t163475)])
theorem t125786_ok : checkTreeNode 12 85 12 [1,4,11,0,8,6,0,2,7,10,3] [] [] t125786 = true := by
  dsimp only [t125786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163473_ok,t163474_ok,t163475_ok]
  decide +kernel
def t125785 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125785_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,0,2,7,10,3] [11] [] t125785 = true := by
  decide +kernel
def t125784 : CertTree := (.conflictDup 4 6 9 11)
theorem t125784_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,2,7,11,3] [] [] t125784 = true := by
  decide +kernel
def t125783 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t125783_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,11,2,7,0,3] [] [] t125783 = true := by
  decide +kernel
def t125782 : CertTree := (.dual 8 [(1,p 0x5cb5245a904c939841ca)] [])
theorem t125782_ok : checkTreeNode 12 85 12 [1,4,11,10,8,6,0,2,7,0,3] [] [] t125782 = true := by
  decide +kernel
def t125781 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125781_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,2,7,0,3] [11] [] t125781 = true := by
  decide +kernel
def t125780 : CertTree := (.branch false t163469 [(2,t163470),(4,t163471),(8,t163472)])
theorem t125780_ok : checkTreeNode 12 85 12 [1,4,0,10,0,6,7,2,0,8,3] [] [] t125780 = true := by
  dsimp only [t125780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163469_ok,t163470_ok,t163471_ok,t163472_ok]
  decide +kernel
def t125779 : CertTree := (.advance 7 9 t163468)
theorem t125779_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,2,10,8,3] [] [] t125779 = true := by
  dsimp only [t125779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163468_ok]
  decide +kernel
def t125778 : CertTree := (.conflictDup 5 7 8 10)
theorem t125778_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,11,2,8,9,3] [] [] t125778 = true := by
  decide +kernel
def t125777 : CertTree := (.advance 9 11 t163467)
theorem t125777_ok : checkTreeNode 12 85 12 [1,4,0,11,7,6,0,2,8,9,3] [] [] t125777 = true := by
  dsimp only [t125777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163467_ok]
  decide +kernel
def t125776 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t125776_ok : checkTreeNode 12 85 12 [1,4,11,0,7,6,0,2,8,9,3] [] [] t125776 = true := by
  decide +kernel
def t125775 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125775_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,0,2,8,9,3] [11] [] t125775 = true := by
  decide +kernel
def t125774 : CertTree := (.conflictDup 3 6 8 11)
theorem t125774_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,2,8,11,3] [] [] t125774 = true := by
  decide +kernel
def t125773 : CertTree := (.conflictDup 4 6 6 8)
theorem t125773_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,11,2,8,0,3] [] [] t125773 = true := by
  decide +kernel
def t125772 : CertTree := (.conflictDup 0 3 3 5)
theorem t125772_ok : checkTreeNode 12 85 12 [1,4,11,9,7,6,0,2,8,0,3] [] [] t125772 = true := by
  decide +kernel
def t125771 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125771_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,2,8,0,3] [11] [] t125771 = true := by
  decide +kernel
def t125770 : CertTree := (.advance 7 9 t163466)
theorem t125770_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,2,10,8,3] [] [] t125770 = true := by
  dsimp only [t125770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163466_ok]
  decide +kernel
def t125769 : CertTree := (.conflictDup 3 6 8 11)
theorem t125769_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,2,8,11,3] [] [] t125769 = true := by
  decide +kernel
def t125768 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t125768_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,11,2,8,0,3] [] [] t125768 = true := by
  decide +kernel
def t125767 : CertTree := (.conflictDup 1 3 4 6)
theorem t125767_ok : checkTreeNode 12 85 12 [1,4,11,7,9,6,0,2,8,0,3] [] [] t125767 = true := by
  decide +kernel
def t125766 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125766_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,2,8,0,3] [11] [] t125766 = true := by
  decide +kernel
def t125765 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125765_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,8,2,11,9,3] [] [] t125765 = true := by
  decide +kernel
def t125764 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t125764_ok : checkTreeNode 12 85 12 [1,4,0,7,11,6,8,2,0,9,3] [] [] t125764 = true := by
  decide +kernel
def t125763 : CertTree := (.conflictDup 0 3 5 8)
theorem t125763_ok : checkTreeNode 12 85 12 [1,4,11,7,0,6,8,2,0,9,3] [] [] t125763 = true := by
  decide +kernel
def t125762 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125762_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,8,2,0,9,3] [11] [] t125762 = true := by
  decide +kernel
def t88868 : CertTree := (.advance 6 8 t125810)
theorem t88868_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,9,2,0,7,3] [] [] t88868 = true := by
  dsimp only [t88868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125810_ok]
  decide +kernel
def t88867 : CertTree := (.branch false t125806 [(2,t125807),(6,t125808),(8,t125809)])
theorem t88867_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,0,2,0,7,3] [] [] t88867 = true := by
  dsimp only [t88867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125806_ok,t125807_ok,t125808_ok,t125809_ok]
  decide +kernel
def t88866 : CertTree := (.advance 6 8 t125805)
theorem t88866_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,9,2,0,7,3] [] [] t88866 = true := by
  dsimp only [t88866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125805_ok]
  decide +kernel
def t88865 : CertTree := (.branch false t125801 [(2,t125802),(6,t125803),(8,t125804)])
theorem t88865_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,0,2,0,7,3] [] [] t88865 = true := by
  dsimp only [t88865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125801_ok,t125802_ok,t125803_ok,t125804_ok]
  decide +kernel
def t88864 : CertTree := (.branch false t125797 [(4,t125798),(6,t125799),(8,t125800)])
theorem t88864_ok : checkTreeNode 12 85 11 [1,4,9,8,0,6,0,2,0,7,3] [] [] t88864 = true := by
  dsimp only [t88864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125797_ok,t125798_ok,t125799_ok,t125800_ok]
  decide +kernel
def t88863 : CertTree := (.branch false t125793 [(3,t125794),(6,t125795),(8,t125796)])
theorem t88863_ok : checkTreeNode 12 85 11 [1,4,8,0,9,6,0,2,0,7,3] [] [] t88863 = true := by
  dsimp only [t88863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125793_ok,t125794_ok,t125795_ok,t125796_ok]
  decide +kernel
def t88862 : CertTree := (.branch false t125789 [(4,t125790),(6,t125791),(8,t125792)])
theorem t88862_ok : checkTreeNode 12 85 11 [1,4,8,9,0,6,0,2,0,7,3] [] [] t88862 = true := by
  dsimp only [t88862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125789_ok,t125790_ok,t125791_ok,t125792_ok]
  decide +kernel
def t88861 : CertTree := (.branch false t125785 [(2,t125786),(3,t125787),(6,t125788)])
theorem t88861_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,2,7,10,3] [] [] t88861 = true := by
  dsimp only [t88861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125785_ok,t125786_ok,t125787_ok,t125788_ok]
  decide +kernel
def t88860 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t88860_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,10,2,7,0,3] [] [] t88860 = true := by
  decide +kernel
def t88859 : CertTree := (.branch false t125781 [(2,t125782),(6,t125783),(9,t125784)])
theorem t88859_ok : checkTreeNode 12 85 11 [1,4,0,10,8,6,0,2,7,0,3] [] [] t88859 = true := by
  dsimp only [t88859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125781_ok,t125782_ok,t125783_ok,t125784_ok]
  decide +kernel
def t88858 : CertTree := (.conflictDup 1 3 4 6)
theorem t88858_ok : checkTreeNode 12 85 11 [1,4,10,0,8,6,0,2,7,0,3] [] [] t88858 = true := by
  decide +kernel
def t88857 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t88857_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,2,7,0,3] [10] [] t88857 = true := by
  decide +kernel
def t88856 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t88856_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,7,2,10,8,3] [] [] t88856 = true := by
  decide +kernel
def t88855 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e2d2612929134518828c2),(1579,p 0x99294091c318818c2),(2106,p 0x2108)] [])
theorem t88855_ok : checkTreeNode 12 85 11 [1,4,0,0,10,6,7,2,0,8,3] [] [] t88855 = true := by
  decide +kernel
def t88854 : CertTree := (.advance 9 11 t125780)
theorem t88854_ok : checkTreeNode 12 85 11 [1,4,0,10,0,6,7,2,0,8,3] [] [] t88854 = true := by
  dsimp only [t88854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125780_ok]
  decide +kernel
def t88853 : CertTree := (.conflictDup 0 3 5 8)
theorem t88853_ok : checkTreeNode 12 85 11 [1,4,10,0,0,6,7,2,0,8,3] [] [] t88853 = true := by
  decide +kernel
def t88852 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t88852_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,7,2,0,8,3] [10] [] t88852 = true := by
  decide +kernel
def t88851 : CertTree := (.advance 9 11 t125779)
theorem t88851_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,2,10,8,3] [] [] t88851 = true := by
  dsimp only [t88851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125779_ok]
  decide +kernel
def t88850 : CertTree := (.conflictDup 3 5 5 7)
theorem t88850_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,10,2,0,8,3] [] [] t88850 = true := by
  decide +kernel
def t88849 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t88849_ok : checkTreeNode 12 85 11 [1,4,10,9,7,6,0,2,0,8,3] [] [] t88849 = true := by
  decide +kernel
def t88848 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88848_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,2,0,8,3] [10] [] t88848 = true := by
  decide +kernel
def t88847 : CertTree := (.branch false t125775 [(2,t125776),(3,t125777),(6,t125778)])
theorem t88847_ok : checkTreeNode 12 85 11 [1,4,0,0,7,6,0,2,8,9,3] [] [] t88847 = true := by
  dsimp only [t88847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125775_ok,t125776_ok,t125777_ok,t125778_ok]
  decide +kernel
def t88846 : CertTree := (.branch false t125771 [(2,t125772),(6,t125773),(9,t125774)])
theorem t88846_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,2,8,0,3] [] [] t88846 = true := by
  dsimp only [t88846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125771_ok,t125772_ok,t125773_ok,t125774_ok]
  decide +kernel
def t88845 : CertTree := (.conflictDup 7 9 9 11)
theorem t88845_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,2,10,9,3] [] [] t88845 = true := by
  decide +kernel
def t88844 : CertTree := (.conflictDup 6 8 9 11)
theorem t88844_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,10,2,0,9,3] [] [] t88844 = true := by
  decide +kernel
def t88843 : CertTree := (.conflictDup 0 3 3 5)
theorem t88843_ok : checkTreeNode 12 85 11 [1,4,10,8,7,6,0,2,0,9,3] [] [] t88843 = true := by
  decide +kernel
def t88842 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88842_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,2,0,9,3] [10] [] t88842 = true := by
  decide +kernel
def t88841 : CertTree := (.conflictDup 4 6 9 11)
theorem t88841_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,2,9,10,3] [] [] t88841 = true := by
  decide +kernel
def t88840 : CertTree := (.conflictDup 3 6 6 9)
theorem t88840_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,10,2,9,0,3] [] [] t88840 = true := by
  decide +kernel
def t88839 : CertTree := (.conflictDup 0 3 3 5)
theorem t88839_ok : checkTreeNode 12 85 11 [1,4,10,8,7,6,0,2,9,0,3] [] [] t88839 = true := by
  decide +kernel
def t88838 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t88838_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,2,9,0,3] [10] [] t88838 = true := by
  decide +kernel
def t88837 : CertTree := (.advance 9 11 t125770)
theorem t88837_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,2,10,8,3] [] [] t88837 = true := by
  dsimp only [t88837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125770_ok]
  decide +kernel
def t88836 : CertTree := (.conflictDup 3 5 5 7)
theorem t88836_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,10,2,0,8,3] [] [] t88836 = true := by
  decide +kernel
def t88835 : CertTree := (.conflictDup 0 3 4 6)
theorem t88835_ok : checkTreeNode 12 85 11 [1,4,10,7,9,6,0,2,0,8,3] [] [] t88835 = true := by
  decide +kernel
def t88834 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88834_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,2,0,8,3] [10] [] t88834 = true := by
  decide +kernel
def t88833 : CertTree := (.conflictDup 0 4 8 11)
theorem t88833_ok : checkTreeNode 12 85 11 [1,4,9,7,0,6,0,2,10,8,3] [] [] t88833 = true := by
  decide +kernel
def t88832 : CertTree := (.conflictDup 2 4 5 7)
theorem t88832_ok : checkTreeNode 12 85 11 [1,4,9,7,0,6,10,2,0,8,3] [] [] t88832 = true := by
  decide +kernel
def t88831 : CertTree := (.conflictDup 2 4 4 6)
theorem t88831_ok : checkTreeNode 12 85 11 [1,4,9,7,10,6,0,2,0,8,3] [] [] t88831 = true := by
  decide +kernel
def t88830 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t88830_ok : checkTreeNode 12 85 11 [1,4,9,7,0,6,0,2,0,8,3] [10] [] t88830 = true := by
  decide +kernel
def t88829 : CertTree := (.branch false t125766 [(2,t125767),(6,t125768),(9,t125769)])
theorem t88829_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,2,8,0,3] [] [] t88829 = true := by
  dsimp only [t88829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125766_ok,t125767_ok,t125768_ok,t125769_ok]
  decide +kernel
def t88828 : CertTree := (.branch false t125762 [(2,t125763),(4,t125764),(8,t125765)])
theorem t88828_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,8,2,0,9,3] [] [] t88828 = true := by
  dsimp only [t88828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125762_ok,t125763_ok,t125764_ok,t125765_ok]
  decide +kernel
def t88827 : CertTree := (.conflictDup 7 9 9 11)
theorem t88827_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,2,10,9,3] [] [] t88827 = true := by
  decide +kernel
def t88826 : CertTree := (.conflictDup 6 8 9 11)
theorem t88826_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,10,2,0,9,3] [] [] t88826 = true := by
  decide +kernel
def t88825 : CertTree := (.conflictDup 1 3 4 6)
theorem t88825_ok : checkTreeNode 12 85 11 [1,4,10,7,8,6,0,2,0,9,3] [] [] t88825 = true := by
  decide +kernel
def t88824 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88824_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,2,0,9,3] [10] [] t88824 = true := by
  decide +kernel
def t88823 : CertTree := (.conflictDup 3 6 7 10)
theorem t88823_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,2,9,10,3] [] [] t88823 = true := by
  decide +kernel
def t88822 : CertTree := (.conflictDup 3 6 6 9)
theorem t88822_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,10,2,9,0,3] [] [] t88822 = true := by
  decide +kernel
def t88821 : CertTree := (.conflictDup 1 3 4 6)
theorem t88821_ok : checkTreeNode 12 85 11 [1,4,10,7,8,6,0,2,9,0,3] [] [] t88821 = true := by
  decide +kernel
def t88820 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t88820_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,2,9,0,3] [10] [] t88820 = true := by
  decide +kernel
def t52854 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t52854_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,2,9,7,3] [] [] t52854 = true := by
  decide +kernel
def t52853 : CertTree := (.advance 9 11 t88868)
theorem t52853_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,9,2,0,7,3] [] [] t52853 = true := by
  dsimp only [t52853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88868_ok]
  decide +kernel
def t52852 : CertTree := (.advance 9 11 t88867)
theorem t52852_ok : checkTreeNode 12 85 10 [1,4,0,9,8,6,0,2,0,7,3] [] [] t52852 = true := by
  dsimp only [t52852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88867_ok]
  decide +kernel
def t52851 : CertTree := (.conflictDup 0 3 4 6)
theorem t52851_ok : checkTreeNode 12 85 10 [1,4,9,0,8,6,0,2,0,7,3] [] [] t52851 = true := by
  decide +kernel
def t52850 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52850_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,2,0,7,3] [9] [] t52850 = true := by
  decide +kernel
def t52849 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t52849_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,2,9,7,3] [] [] t52849 = true := by
  decide +kernel
def t52848 : CertTree := (.advance 9 11 t88866)
theorem t52848_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,9,2,0,7,3] [] [] t52848 = true := by
  dsimp only [t52848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88866_ok]
  decide +kernel
def t52847 : CertTree := (.advance 9 11 t88865)
theorem t52847_ok : checkTreeNode 12 85 10 [1,4,0,8,9,6,0,2,0,7,3] [] [] t52847 = true := by
  dsimp only [t52847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88865_ok]
  decide +kernel
def t52846 : CertTree := (.advance 9 11 t88864)
theorem t52846_ok : checkTreeNode 12 85 10 [1,4,9,8,0,6,0,2,0,7,3] [] [] t52846 = true := by
  dsimp only [t52846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88864_ok]
  decide +kernel
def t52845 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52845_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,2,0,7,3] [9] [] t52845 = true := by
  decide +kernel
def t52844 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t52844_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,2,9,7,3] [] [] t52844 = true := by
  decide +kernel
def t52843 : CertTree := (.dual 9999 [(769,p 0x2e5a502d271e58a41842082102),(3077,p 0x2529162108),(2308,p 0x162108),(769,p 0x294a)] [])
theorem t52843_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,9,2,0,7,3] [] [] t52843 = true := by
  decide +kernel
def t52842 : CertTree := (.advance 9 11 t88863)
theorem t52842_ok : checkTreeNode 12 85 10 [1,4,8,0,9,6,0,2,0,7,3] [] [] t52842 = true := by
  dsimp only [t52842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88863_ok]
  decide +kernel
def t52841 : CertTree := (.advance 9 11 t88862)
theorem t52841_ok : checkTreeNode 12 85 10 [1,4,8,9,0,6,0,2,0,7,3] [] [] t52841 = true := by
  dsimp only [t52841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88862_ok]
  decide +kernel
def t52840 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t52840_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,2,0,7,3] [9] [] t52840 = true := by
  decide +kernel
def t52839 : CertTree := (.branch false t88857 [(2,t88858),(3,t88859),(6,t88860),(9,t88861)])
theorem t52839_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,2,7,0,3] [] [] t52839 = true := by
  dsimp only [t52839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88857_ok,t88858_ok,t88859_ok,t88860_ok,t88861_ok]
  decide +kernel
def t52838 : CertTree := (.branch false t88852 [(2,t88853),(3,t88854),(4,t88855),(8,t88856)])
theorem t52838_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,7,2,0,8,3] [] [] t52838 = true := by
  dsimp only [t52838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88852_ok,t88853_ok,t88854_ok,t88855_ok,t88856_ok]
  decide +kernel
def t52837 : CertTree := (.conflictDup 7 9 9 11)
theorem t52837_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,2,9,8,3] [] [] t52837 = true := by
  decide +kernel
def t52836 : CertTree := (.conflictDup 6 8 9 11)
theorem t52836_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,9,2,0,8,3] [] [] t52836 = true := by
  decide +kernel
def t52835 : CertTree := (.branch false t88848 [(2,t88849),(6,t88850),(8,t88851)])
theorem t52835_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,0,2,0,8,3] [] [] t52835 = true := by
  dsimp only [t52835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88848_ok,t88849_ok,t88850_ok,t88851_ok]
  decide +kernel
def t52834 : CertTree := (.conflictDup 1 3 4 6)
theorem t52834_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,0,2,0,8,3] [] [] t52834 = true := by
  decide +kernel
def t52833 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52833_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,2,0,8,3] [9] [] t52833 = true := by
  decide +kernel
def t52832 : CertTree := (.advance 7 9 t88847)
theorem t52832_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,2,8,9,3] [] [] t52832 = true := by
  dsimp only [t52832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88847_ok]
  decide +kernel
def t52831 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t52831_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,9,2,8,0,3] [] [] t52831 = true := by
  decide +kernel
def t52830 : CertTree := (.advance 7 9 t88846)
theorem t52830_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,0,2,8,0,3] [] [] t52830 = true := by
  dsimp only [t52830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88846_ok]
  decide +kernel
def t52829 : CertTree := (.conflictDup 1 3 4 6)
theorem t52829_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,0,2,8,0,3] [] [] t52829 = true := by
  decide +kernel
def t52828 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t52828_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,2,8,0,3] [9] [] t52828 = true := by
  decide +kernel
def t52827 : CertTree := (.branch false t88842 [(2,t88843),(6,t88844),(8,t88845)])
theorem t52827_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,2,0,9,3] [] [] t52827 = true := by
  dsimp only [t52827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88842_ok,t88843_ok,t88844_ok,t88845_ok]
  decide +kernel
def t52826 : CertTree := (.branch false t88838 [(2,t88839),(6,t88840),(9,t88841)])
theorem t52826_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,2,9,0,3] [] [] t52826 = true := by
  dsimp only [t52826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88838_ok,t88839_ok,t88840_ok,t88841_ok]
  decide +kernel
def t52825 : CertTree := (.conflictDup 3 5 5 7)
theorem t52825_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,9,2,0,0,3] [] [] t52825 = true := by
  decide +kernel
def t52824 : CertTree := (.conflictDup 1 3 4 6)
theorem t52824_ok : checkTreeNode 12 85 10 [1,4,9,8,7,6,0,2,0,0,3] [] [] t52824 = true := by
  decide +kernel
def t52823 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t52823_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,2,0,0,3] [9] [] t52823 = true := by
  decide +kernel
def t52822 : CertTree := (.conflictDup 7 9 9 11)
theorem t52822_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,2,9,8,3] [] [] t52822 = true := by
  decide +kernel
def t52821 : CertTree := (.conflictDup 6 8 9 11)
theorem t52821_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,2,0,8,3] [] [] t52821 = true := by
  decide +kernel
def t52820 : CertTree := (.branch false t88834 [(2,t88835),(6,t88836),(8,t88837)])
theorem t52820_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,2,0,8,3] [] [] t52820 = true := by
  dsimp only [t52820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88834_ok,t88835_ok,t88836_ok,t88837_ok]
  decide +kernel
def t52819 : CertTree := (.branch false t88830 [(4,t88831),(6,t88832),(8,t88833)])
theorem t52819_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,2,0,8,3] [] [] t52819 = true := by
  dsimp only [t52819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88830_ok,t88831_ok,t88832_ok,t88833_ok]
  decide +kernel
def t52818 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52818_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,2,0,8,3] [9] [] t52818 = true := by
  decide +kernel
def t52817 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t52817_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,2,8,9,3] [] [] t52817 = true := by
  decide +kernel
def t52816 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52816_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,2,8,0,3] [] [] t52816 = true := by
  decide +kernel
def t52815 : CertTree := (.advance 7 9 t88829)
theorem t52815_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,2,8,0,3] [] [] t52815 = true := by
  dsimp only [t52815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88829_ok]
  decide +kernel
def t52814 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t52814_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,2,8,0,3] [] [] t52814 = true := by
  decide +kernel
def t52813 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t52813_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,2,8,0,3] [9] [] t52813 = true := by
  decide +kernel
def t52812 : CertTree := (.advance 6 8 t88828)
theorem t52812_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,2,0,9,3] [] [] t52812 = true := by
  dsimp only [t52812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88828_ok]
  decide +kernel
def t52811 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52811_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,2,9,0,3] [] [] t52811 = true := by
  decide +kernel
def t52810 : CertTree := (.conflictDup 3 5 5 8)
theorem t52810_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,8,2,0,0,3] [] [] t52810 = true := by
  decide +kernel
def t52809 : CertTree := (.conflictDup 2 4 5 8)
theorem t52809_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,8,2,0,0,3] [] [] t52809 = true := by
  decide +kernel
def t52808 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52808_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,2,0,0,3] [9] [] t52808 = true := by
  decide +kernel
def t52807 : CertTree := (.branch false t88824 [(2,t88825),(6,t88826),(8,t88827)])
theorem t52807_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,2,0,9,3] [] [] t52807 = true := by
  dsimp only [t52807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88824_ok,t88825_ok,t88826_ok,t88827_ok]
  decide +kernel
def t52806 : CertTree := (.branch false t88820 [(2,t88821),(6,t88822),(9,t88823)])
theorem t52806_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,2,9,0,3] [] [] t52806 = true := by
  dsimp only [t52806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88820_ok,t88821_ok,t88822_ok,t88823_ok]
  decide +kernel
def t52805 : CertTree := (.conflictDup 3 5 5 7)
theorem t52805_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,9,2,0,0,3] [] [] t52805 = true := by
  decide +kernel
def t52804 : CertTree := (.conflictDup 0 3 4 6)
theorem t52804_ok : checkTreeNode 12 85 10 [1,4,9,7,8,6,0,2,0,0,3] [] [] t52804 = true := by
  decide +kernel
def t52803 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t52803_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,2,0,0,3] [9] [] t52803 = true := by
  decide +kernel
def t52802 : CertTree := (.conflictDup 0 3 9 11)
theorem t52802_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,2,0,9,3] [] [] t52802 = true := by
  decide +kernel
def t52801 : CertTree := (.conflictDup 1 3 7 9)
theorem t52801_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,2,9,0,3] [] [] t52801 = true := by
  decide +kernel
def t52800 : CertTree := (.conflictDup 1 3 6 8)
theorem t52800_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,9,2,0,0,3] [] [] t52800 = true := by
  decide +kernel
def t52799 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t52799_ok : checkTreeNode 12 85 10 [1,4,7,9,8,6,0,2,0,0,3] [] [] t52799 = true := by
  decide +kernel
def t52798 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t52798_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,2,0,0,3] [9] [] t52798 = true := by
  decide +kernel
def t27954 : CertTree := (.conflictDup 7 9 9 11)
theorem t27954_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,2,8,7,3] [] [] t27954 = true := by
  decide +kernel
def t27953 : CertTree := (.conflictDup 6 8 9 11)
theorem t27953_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,2,0,7,3] [] [] t27953 = true := by
  decide +kernel
def t27952 : CertTree := (.branch false t52850 [(2,t52851),(3,t52852),(6,t52853),(8,t52854)])
theorem t27952_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,2,0,7,3] [] [] t27952 = true := by
  dsimp only [t27952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52850_ok,t52851_ok,t52852_ok,t52853_ok,t52854_ok]
  decide +kernel
def t27951 : CertTree := (.branch false t52845 [(2,t52846),(4,t52847),(6,t52848),(8,t52849)])
theorem t27951_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,2,0,7,3] [] [] t27951 = true := by
  dsimp only [t27951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52845_ok,t52846_ok,t52847_ok,t52848_ok,t52849_ok]
  decide +kernel
def t27950 : CertTree := (.branch false t52840 [(3,t52841),(4,t52842),(6,t52843),(8,t52844)])
theorem t27950_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,2,0,7,3] [] [] t27950 = true := by
  dsimp only [t27950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52840_ok,t52841_ok,t52842_ok,t52843_ok,t52844_ok]
  decide +kernel
def t27949 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27949_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,2,0,7,3] [8] [] t27949 = true := by
  decide +kernel
def t27948 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t27948_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,2,7,8,3] [] [] t27948 = true := by
  decide +kernel
def t27947 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t27947_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,2,7,0,3] [] [] t27947 = true := by
  decide +kernel
def t27946 : CertTree := (.advance 7 9 t52839)
theorem t27946_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,2,7,0,3] [] [] t27946 = true := by
  dsimp only [t27946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52839_ok]
  decide +kernel
def t27945 : CertTree := (.dual 9998 [(769,p 0x172d4916a41324e61e31482c418820c2),(769,p 0x172d4916a41320e61e314824418820c2),(770,p 0xa528294a),(769,p 0x294a)] [])
theorem t27945_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,2,7,0,3] [] [] t27945 = true := by
  decide +kernel
def t27944 : CertTree := (.dual 9999 [(508,p 0x172d4916a41324e62268a41842082102),(848,p 0x172d4916a41320e61e68a41842082102),(169,p 0x5cb5245a904c83986962106),(848,p 0xa528294a)] [])
theorem t27944_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,2,7,0,3] [] [] t27944 = true := by
  decide +kernel
def t27943 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t27943_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,2,7,0,3] [8] [] t27943 = true := by
  decide +kernel
def t27942 : CertTree := (.advance 6 8 t52838)
theorem t27942_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,2,0,8,3] [] [] t27942 = true := by
  dsimp only [t27942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52838_ok]
  decide +kernel
def t27941 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t27941_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,2,8,0,3] [] [] t27941 = true := by
  decide +kernel
def t27940 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t27940_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,7,2,0,0,3] [] [] t27940 = true := by
  decide +kernel
def t27939 : CertTree := (.dual 10000 [(588,p 0x175cb4a05a4e292622414834518828c2),(294,p 0x175cb4a04a4e252622314824418820c2),(589,p 0x174c94a0314a24318818c2),(1764,p 0x5294)] [])
theorem t27939_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,7,2,0,0,3] [] [] t27939 = true := by
  decide +kernel
def t27938 : CertTree := (.conflictDup 0 3 5 7)
theorem t27938_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,7,2,0,0,3] [] [] t27938 = true := by
  decide +kernel
def t27937 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t27937_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,2,0,0,3] [8] [] t27937 = true := by
  decide +kernel
def t27936 : CertTree := (.branch false t52833 [(2,t52834),(3,t52835),(6,t52836),(8,t52837)])
theorem t27936_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,2,0,8,3] [] [] t27936 = true := by
  dsimp only [t27936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52833_ok,t52834_ok,t52835_ok,t52836_ok,t52837_ok]
  decide +kernel
def t27935 : CertTree := (.branch false t52828 [(2,t52829),(3,t52830),(6,t52831),(9,t52832)])
theorem t27935_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,2,8,0,3] [] [] t27935 = true := by
  dsimp only [t27935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52828_ok,t52829_ok,t52830_ok,t52831_ok,t52832_ok]
  decide +kernel
def t27934 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t27934_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,8,2,0,0,3] [] [] t27934 = true := by
  decide +kernel
def t27933 : CertTree := (.branch false t52823 [(2,t52824),(6,t52825),(8,t52826),(9,t52827)])
theorem t27933_ok : checkTreeNode 12 85 9 [1,4,0,8,7,6,0,2,0,0,3] [] [] t27933 = true := by
  dsimp only [t27933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52823_ok,t52824_ok,t52825_ok,t52826_ok,t52827_ok]
  decide +kernel
def t27932 : CertTree := (.conflictDup 0 3 4 6)
theorem t27932_ok : checkTreeNode 12 85 9 [1,4,8,0,7,6,0,2,0,0,3] [] [] t27932 = true := by
  decide +kernel
def t27931 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t27931_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,2,0,0,3] [8] [] t27931 = true := by
  decide +kernel
def t27930 : CertTree := (.branch false t52818 [(2,t52819),(4,t52820),(6,t52821),(8,t52822)])
theorem t27930_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,2,0,8,3] [] [] t27930 = true := by
  dsimp only [t27930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52818_ok,t52819_ok,t52820_ok,t52821_ok,t52822_ok]
  decide +kernel
def t27929 : CertTree := (.branch false t52813 [(2,t52814),(4,t52815),(6,t52816),(9,t52817)])
theorem t27929_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,2,8,0,3] [] [] t27929 = true := by
  dsimp only [t27929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52813_ok,t52814_ok,t52815_ok,t52816_ok,t52817_ok]
  decide +kernel
def t27928 : CertTree := (.branch false t52808 [(2,t52809),(4,t52810),(8,t52811),(9,t52812)])
theorem t27928_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,8,2,0,0,3] [] [] t27928 = true := by
  dsimp only [t27928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52808_ok,t52809_ok,t52810_ok,t52811_ok,t52812_ok]
  decide +kernel
def t27927 : CertTree := (.branch false t52803 [(2,t52804),(6,t52805),(8,t52806),(9,t52807)])
theorem t27927_ok : checkTreeNode 12 85 9 [1,4,0,7,8,6,0,2,0,0,3] [] [] t27927 = true := by
  dsimp only [t27927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52803_ok,t52804_ok,t52805_ok,t52806_ok,t52807_ok]
  decide +kernel
def t27926 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t27926_ok : checkTreeNode 12 85 9 [1,4,8,7,0,6,0,2,0,0,3] [] [] t27926 = true := by
  decide +kernel
def t27925 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t27925_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,2,0,0,3] [8] [] t27925 = true := by
  decide +kernel
def t27924 : CertTree := (.conflictDup 1 3 9 11)
theorem t27924_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,2,0,8,3] [] [] t27924 = true := by
  decide +kernel
def t27923 : CertTree := (.dual 9999 [(508,p 0x172d4916a41324e62268a41842082102),(848,p 0x172d4916a41320e61e68a41842082102),(169,p 0x5cb5245a904c83986962106),(848,p 0xa528294a)] [])
theorem t27923_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,2,8,0,3] [] [] t27923 = true := by
  decide +kernel
def t27922 : CertTree := (.dual 9999 [(227,p 0x175cb4a05a4e2d262689041872083902),(966,p 0x5d525281a48841842082102),(739,p 0x5d525281a2108),(966,p 0x5d325281a2108),(341,p 0x2d4a162108)] [])
theorem t27922_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,8,2,0,0,3] [] [] t27922 = true := by
  decide +kernel
def t27921 : CertTree := (.branch false t52798 [(3,t52799),(6,t52800),(8,t52801),(9,t52802)])
theorem t27921_ok : checkTreeNode 12 85 9 [1,4,7,0,8,6,0,2,0,0,3] [] [] t27921 = true := by
  dsimp only [t27921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52798_ok,t52799_ok,t52800_ok,t52801_ok,t52802_ok]
  decide +kernel
def t27920 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t27920_ok : checkTreeNode 12 85 9 [1,4,7,8,0,6,0,2,0,0,3] [] [] t27920 = true := by
  decide +kernel
def t27919 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t27919_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,2,0,0,3] [8] [] t27919 = true := by
  decide +kernel
def t14064 : CertTree := (.branch false t27949 [(2,t27950),(3,t27951),(4,t27952),(6,t27953),(8,t27954)])
theorem t14064_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,2,0,7,3] [] [] t14064 = true := by
  dsimp only [t14064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27949_ok,t27950_ok,t27951_ok,t27952_ok,t27953_ok,t27954_ok]
  decide +kernel
def t14063 : CertTree := (.branch false t27943 [(2,t27944),(3,t27945),(4,t27946),(6,t27947),(9,t27948)])
theorem t14063_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,2,7,0,3] [] [] t14063 = true := by
  dsimp only [t14063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27943_ok,t27944_ok,t27945_ok,t27946_ok,t27947_ok,t27948_ok]
  decide +kernel
def t14062 : CertTree := (.branch false t27937 [(2,t27938),(3,t27939),(4,t27940),(8,t27941),(9,t27942)])
theorem t14062_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,7,2,0,0,3] [] [] t14062 = true := by
  dsimp only [t14062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27937_ok,t27938_ok,t27939_ok,t27940_ok,t27941_ok,t27942_ok]
  decide +kernel
def t14061 : CertTree := (.branch false t27931 [(2,t27932),(3,t27933),(6,t27934),(8,t27935),(9,t27936)])
theorem t14061_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,0,2,0,0,3] [] [] t14061 = true := by
  dsimp only [t14061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27931_ok,t27932_ok,t27933_ok,t27934_ok,t27935_ok,t27936_ok]
  decide +kernel
def t14060 : CertTree := (.branch false t27925 [(2,t27926),(4,t27927),(6,t27928),(8,t27929),(9,t27930)])
theorem t14060_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,0,2,0,0,3] [] [] t14060 = true := by
  dsimp only [t14060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27925_ok,t27926_ok,t27927_ok,t27928_ok,t27929_ok,t27930_ok]
  decide +kernel
def t14059 : CertTree := (.branch false t27919 [(3,t27920),(4,t27921),(6,t27922),(8,t27923),(9,t27924)])
theorem t14059_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,0,2,0,0,3] [] [] t14059 = true := by
  dsimp only [t14059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27919_ok,t27920_ok,t27921_ok,t27922_ok,t27923_ok,t27924_ok]
  decide +kernel
def t14058 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t14058_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,2,0,0,3] [7] [] t14058 = true := by
  decide +kernel
def t6443 : CertTree := (.branch false t14058 [(2,t14059),(3,t14060),(4,t14061),(6,t14062),(8,t14063),(9,t14064)])
theorem t6443_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,0,2,0,0,3] [] [] t6443 = true := by
  dsimp only [t6443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14058_ok,t14059_ok,t14060_ok,t14061_ok,t14062_ok,t14063_ok,t14064_ok]
  decide +kernel
end Pure12L85
