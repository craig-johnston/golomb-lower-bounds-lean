import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210962 : CertTree := (.conflictDup 4 7 8 11)
theorem t210962_ok : checkTreeNode 12 85 18 [1,6,14,10,12,4,9,2,17,5,3] [] [] t210962 = true := by
  decide +kernel
def t210961 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210961_ok : checkTreeNode 12 85 18 [1,6,14,10,12,4,9,2,0,5,3] [17] [] t210961 = true := by
  decide +kernel
def t210960 : CertTree := (.conflictDup 4 8 8 11)
theorem t210960_ok : checkTreeNode 12 85 18 [1,6,15,11,9,4,10,2,17,5,3] [] [] t210960 = true := by
  decide +kernel
def t210959 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210959_ok : checkTreeNode 12 85 18 [1,6,15,11,9,4,10,2,0,5,3] [17] [] t210959 = true := by
  decide +kernel
def t210320 : CertTree := (.branch false t210961 [(8,t210962)])
theorem t210320_ok : checkTreeNode 12 85 17 [1,6,14,10,12,4,9,2,0,5,3] [] [] t210320 = true := by
  dsimp only [t210320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210961_ok,t210962_ok]
  decide +kernel
def t210319 : CertTree := (.branch false t210959 [(8,t210960)])
theorem t210319_ok : checkTreeNode 12 85 17 [1,6,15,11,9,4,10,2,0,5,3] [] [] t210319 = true := by
  dsimp only [t210319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210959_ok,t210960_ok]
  decide +kernel
def t208650 : CertTree := (.advance 4 6 t210320)
theorem t208650_ok : checkTreeNode 12 85 16 [1,6,14,10,12,4,9,2,0,5,3] [] [] t208650 = true := by
  dsimp only [t208650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210320_ok]
  decide +kernel
def t208649 : CertTree := (.conflictDup 4 7 8 11)
theorem t208649_ok : checkTreeNode 12 85 16 [1,6,0,11,9,4,10,2,15,5,3] [] [] t208649 = true := by
  decide +kernel
def t208648 : CertTree := (.advance 5 8 t210319)
theorem t208648_ok : checkTreeNode 12 85 16 [1,6,15,11,9,4,10,2,0,5,3] [] [] t208648 = true := by
  dsimp only [t208648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210319_ok]
  decide +kernel
def t208647 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208647_ok : checkTreeNode 12 85 16 [1,6,0,11,9,4,10,2,0,5,3] [15] [] t208647 = true := by
  decide +kernel
def t202964 : CertTree := (.conflictDup 3 5 8 11)
theorem t202964_ok : checkTreeNode 12 85 15 [1,6,0,10,12,4,9,2,14,5,3] [] [] t202964 = true := by
  decide +kernel
def t202963 : CertTree := (.advance 5 8 t208650)
theorem t202963_ok : checkTreeNode 12 85 15 [1,6,14,10,12,4,9,2,0,5,3] [] [] t202963 = true := by
  dsimp only [t202963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208650_ok]
  decide +kernel
def t202962 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202962_ok : checkTreeNode 12 85 15 [1,6,0,10,12,4,9,2,0,5,3] [14] [] t202962 = true := by
  decide +kernel
def t202961 : CertTree := (.conflictDup 2 4 8 11)
theorem t202961_ok : checkTreeNode 12 85 15 [1,6,12,10,0,4,9,2,14,5,3] [] [] t202961 = true := by
  decide +kernel
def t202960 : CertTree := (.conflictDup 0 4 4 8)
theorem t202960_ok : checkTreeNode 12 85 15 [1,6,12,10,14,4,9,2,0,5,3] [] [] t202960 = true := by
  decide +kernel
def t202959 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202959_ok : checkTreeNode 12 85 15 [1,6,12,10,0,4,9,2,0,5,3] [14] [] t202959 = true := by
  decide +kernel
def t202958 : CertTree := (.branch false t208647 [(2,t208648),(8,t208649)])
theorem t202958_ok : checkTreeNode 12 85 15 [1,6,0,11,9,4,10,2,0,5,3] [] [] t202958 = true := by
  dsimp only [t202958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208647_ok,t208648_ok,t208649_ok]
  decide +kernel
def t189842 : CertTree := (.branch false t202962 [(2,t202963),(8,t202964)])
theorem t189842_ok : checkTreeNode 12 85 14 [1,6,0,10,12,4,9,2,0,5,3] [] [] t189842 = true := by
  dsimp only [t189842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202962_ok,t202963_ok,t202964_ok]
  decide +kernel
def t189841 : CertTree := (.branch false t202959 [(4,t202960),(8,t202961)])
theorem t189841_ok : checkTreeNode 12 85 14 [1,6,12,10,0,4,9,2,0,5,3] [] [] t189841 = true := by
  dsimp only [t189841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202959_ok,t202960_ok,t202961_ok]
  decide +kernel
def t189840 : CertTree := (.advance 5 7 t202958)
theorem t189840_ok : checkTreeNode 12 85 14 [1,6,0,11,9,4,10,2,0,5,3] [] [] t189840 = true := by
  dsimp only [t189840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202958_ok]
  decide +kernel
def t189839 : CertTree := (.conflictDup 3 5 7 10)
theorem t189839_ok : checkTreeNode 12 85 14 [1,6,0,9,11,4,10,2,13,5,3] [] [] t189839 = true := by
  decide +kernel
def t189838 : CertTree := (.conflictDup 0 3 3 5)
theorem t189838_ok : checkTreeNode 12 85 14 [1,6,13,9,11,4,10,2,0,5,3] [] [] t189838 = true := by
  decide +kernel
def t189837 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189837_ok : checkTreeNode 12 85 14 [1,6,0,9,11,4,10,2,0,5,3] [13] [] t189837 = true := by
  decide +kernel
def t189836 : CertTree := (.conflictDup 0 3 8 10)
theorem t189836_ok : checkTreeNode 12 85 14 [1,6,11,9,0,4,10,2,13,5,3] [] [] t189836 = true := by
  decide +kernel
def t189835 : CertTree := (.conflictDup 0 4 4 7)
theorem t189835_ok : checkTreeNode 12 85 14 [1,6,11,9,13,4,10,2,0,5,3] [] [] t189835 = true := by
  decide +kernel
def t189834 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189834_ok : checkTreeNode 12 85 14 [1,6,11,9,0,4,10,2,0,5,3] [13] [] t189834 = true := by
  decide +kernel
def t163687 : CertTree := (.conflictDup 3 6 8 10)
theorem t163687_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,0,2,12,5,3] [] [] t163687 = true := by
  decide +kernel
def t163686 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t163686_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,12,2,0,5,3] [] [] t163686 = true := by
  decide +kernel
def t163685 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t163685_ok : checkTreeNode 12 85 13 [1,9,12,6,7,4,0,2,0,5,3] [] [] t163685 = true := by
  decide +kernel
def t163684 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163684_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,0,2,0,5,3] [12] [] t163684 = true := by
  decide +kernel
def t163683 : CertTree := (.dual 8 [(1,p 0x1120e61a2906),(1,p 0x1120e6162106)] [])
theorem t163683_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,0,2,12,5,3] [] [] t163683 = true := by
  decide +kernel
def t163682 : CertTree := (.conflictDup 0 3 5 7)
theorem t163682_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,12,2,0,5,3] [] [] t163682 = true := by
  decide +kernel
def t163681 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t163681_ok : checkTreeNode 12 85 13 [1,9,6,12,7,4,0,2,0,5,3] [] [] t163681 = true := by
  decide +kernel
def t163680 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163680_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,0,2,0,5,3] [12] [] t163680 = true := by
  decide +kernel
def t163679 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163679_ok : checkTreeNode 12 85 13 [1,6,0,10,0,4,9,2,12,5,3] [] [] t163679 = true := by
  decide +kernel
def t163678 : CertTree := (.advance 5 7 t189842)
theorem t163678_ok : checkTreeNode 12 85 13 [1,6,0,10,12,4,9,2,0,5,3] [] [] t163678 = true := by
  dsimp only [t163678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189842_ok]
  decide +kernel
def t163677 : CertTree := (.advance 5 7 t189841)
theorem t163677_ok : checkTreeNode 12 85 13 [1,6,12,10,0,4,9,2,0,5,3] [] [] t163677 = true := by
  dsimp only [t163677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189841_ok]
  decide +kernel
def t163676 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163676_ok : checkTreeNode 12 85 13 [1,6,0,10,0,4,9,2,0,5,3] [12] [] t163676 = true := by
  decide +kernel
def t163675 : CertTree := (.advance 4 6 t189840)
theorem t163675_ok : checkTreeNode 12 85 13 [1,6,0,11,9,4,10,2,0,5,3] [] [] t163675 = true := by
  dsimp only [t163675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189840_ok]
  decide +kernel
def t163674 : CertTree := (.conflictDup 1 3 8 10)
theorem t163674_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,2,12,5,3] [] [] t163674 = true := by
  decide +kernel
def t163673 : CertTree := (.conflictDup 0 3 5 8)
theorem t163673_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,12,2,0,5,3] [] [] t163673 = true := by
  decide +kernel
def t163672 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163672_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,2,0,5,3] [12] [] t163672 = true := by
  decide +kernel
def t163671 : CertTree := (.conflictDup 3 5 8 11)
theorem t163671_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,2,12,5,3] [] [] t163671 = true := by
  decide +kernel
def t163670 : CertTree := (.conflictDup 1 3 5 7)
theorem t163670_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,12,2,0,5,3] [] [] t163670 = true := by
  decide +kernel
def t163669 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163669_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,2,0,5,3] [12] [] t163669 = true := by
  decide +kernel
def t163668 : CertTree := (.branch false t189837 [(2,t189838),(8,t189839)])
theorem t163668_ok : checkTreeNode 12 85 13 [1,6,0,9,11,4,10,2,0,5,3] [] [] t163668 = true := by
  dsimp only [t163668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189837_ok,t189838_ok,t189839_ok]
  decide +kernel
def t163667 : CertTree := (.branch false t189834 [(4,t189835),(8,t189836)])
theorem t163667_ok : checkTreeNode 12 85 13 [1,6,11,9,0,4,10,2,0,5,3] [] [] t163667 = true := by
  dsimp only [t163667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189834_ok,t189835_ok,t189836_ok]
  decide +kernel
def t163666 : CertTree := (.conflictDup 5 8 8 10)
theorem t163666_ok : checkTreeNode 12 85 13 [1,6,0,9,10,4,11,2,12,5,3] [] [] t163666 = true := by
  decide +kernel
def t163665 : CertTree := (.conflictDup 1 4 4 8)
theorem t163665_ok : checkTreeNode 12 85 13 [1,6,12,9,10,4,11,2,0,5,3] [] [] t163665 = true := by
  decide +kernel
def t163664 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163664_ok : checkTreeNode 12 85 13 [1,6,0,9,10,4,11,2,0,5,3] [12] [] t163664 = true := by
  decide +kernel
def t163663 : CertTree := (.conflictDup 2 4 8 11)
theorem t163663_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,2,12,5,3] [] [] t163663 = true := by
  decide +kernel
def t163662 : CertTree := (.conflictDup 4 6 6 8)
theorem t163662_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,12,2,0,5,3] [] [] t163662 = true := by
  decide +kernel
def t163661 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163661_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,2,0,5,3] [12] [] t163661 = true := by
  decide +kernel
def t163660 : CertTree := (.conflictDup 3 5 8 11)
theorem t163660_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,2,12,5,3] [] [] t163660 = true := by
  decide +kernel
def t163659 : CertTree := (.conflictDup 1 3 5 7)
theorem t163659_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,12,2,0,5,3] [] [] t163659 = true := by
  decide +kernel
def t163658 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163658_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,2,0,5,3] [12] [] t163658 = true := by
  decide +kernel
def t163657 : CertTree := (.conflictDup 2 4 8 11)
theorem t163657_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,2,12,5,3] [] [] t163657 = true := by
  decide +kernel
def t163656 : CertTree := (.conflictDup 4 6 6 8)
theorem t163656_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,12,2,0,5,3] [] [] t163656 = true := by
  decide +kernel
def t163655 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163655_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,2,0,5,3] [12] [] t163655 = true := by
  decide +kernel
def t126151 : CertTree := (.branch false t163684 [(2,t163685),(6,t163686),(8,t163687)])
theorem t126151_ok : checkTreeNode 12 85 12 [1,9,0,6,7,4,0,2,0,5,3] [] [] t126151 = true := by
  dsimp only [t126151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163684_ok,t163685_ok,t163686_ok,t163687_ok]
  decide +kernel
def t126150 : CertTree := (.conflictDup 1 3 8 10)
theorem t126150_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,0,2,11,5,3] [] [] t126150 = true := by
  decide +kernel
def t126149 : CertTree := (.conflictDup 2 4 6 8)
theorem t126149_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,11,2,0,5,3] [] [] t126149 = true := by
  decide +kernel
def t126148 : CertTree := (.conflictDup 0 3 3 5)
theorem t126148_ok : checkTreeNode 12 85 12 [1,9,7,6,11,4,0,2,0,5,3] [] [] t126148 = true := by
  decide +kernel
def t126147 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126147_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,0,2,0,5,3] [11] [] t126147 = true := by
  decide +kernel
def t126146 : CertTree := (.branch false t163680 [(3,t163681),(6,t163682),(8,t163683)])
theorem t126146_ok : checkTreeNode 12 85 12 [1,9,6,0,7,4,0,2,0,5,3] [] [] t126146 = true := by
  dsimp only [t126146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163680_ok,t163681_ok,t163682_ok,t163683_ok]
  decide +kernel
def t126145 : CertTree := (.conflictDup 0 3 8 10)
theorem t126145_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,0,2,11,5,3] [] [] t126145 = true := by
  decide +kernel
def t126144 : CertTree := (.conflictDup 2 4 6 8)
theorem t126144_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,11,2,0,5,3] [] [] t126144 = true := by
  decide +kernel
def t126143 : CertTree := (.conflictDup 1 3 4 6)
theorem t126143_ok : checkTreeNode 12 85 12 [1,9,6,7,11,4,0,2,0,5,3] [] [] t126143 = true := by
  decide +kernel
def t126142 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126142_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,0,2,0,5,3] [11] [] t126142 = true := by
  decide +kernel
def t126141 : CertTree := (.branch false t163676 [(2,t163677),(4,t163678),(8,t163679)])
theorem t126141_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,9,2,0,5,3] [] [] t126141 = true := by
  dsimp only [t126141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163676_ok,t163677_ok,t163678_ok,t163679_ok]
  decide +kernel
def t126140 : CertTree := (.conflictDup 5 8 8 10)
theorem t126140_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,10,2,11,5,3] [] [] t126140 = true := by
  decide +kernel
def t126139 : CertTree := (.advance 6 8 t163675)
theorem t126139_ok : checkTreeNode 12 85 12 [1,6,0,11,9,4,10,2,0,5,3] [] [] t126139 = true := by
  dsimp only [t126139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163675_ok]
  decide +kernel
def t126138 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t126138_ok : checkTreeNode 12 85 12 [1,6,11,0,9,4,10,2,0,5,3] [] [] t126138 = true := by
  decide +kernel
def t126137 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126137_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,10,2,0,5,3] [11] [] t126137 = true := by
  decide +kernel
def t126136 : CertTree := (.conflictDup 3 5 8 11)
theorem t126136_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,2,11,5,3] [] [] t126136 = true := by
  decide +kernel
def t126135 : CertTree := (.conflictDup 4 6 6 8)
theorem t126135_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,11,2,0,5,3] [] [] t126135 = true := by
  decide +kernel
def t126134 : CertTree := (.branch false t163672 [(6,t163673),(8,t163674)])
theorem t126134_ok : checkTreeNode 12 85 12 [1,6,11,10,9,4,0,2,0,5,3] [] [] t126134 = true := by
  dsimp only [t126134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163672_ok,t163673_ok,t163674_ok]
  decide +kernel
def t126133 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126133_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,2,0,5,3] [11] [] t126133 = true := by
  decide +kernel
def t126132 : CertTree := (.conflictDup 1 3 8 10)
theorem t126132_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,2,11,5,3] [] [] t126132 = true := by
  decide +kernel
def t126131 : CertTree := (.conflictDup 4 6 6 8)
theorem t126131_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,11,2,0,5,3] [] [] t126131 = true := by
  decide +kernel
def t126130 : CertTree := (.branch false t163669 [(6,t163670),(8,t163671)])
theorem t126130_ok : checkTreeNode 12 85 12 [1,6,10,11,9,4,0,2,0,5,3] [] [] t126130 = true := by
  dsimp only [t126130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163669_ok,t163670_ok,t163671_ok]
  decide +kernel
def t126129 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126129_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,2,0,5,3] [11] [] t126129 = true := by
  decide +kernel
def t126128 : CertTree := (.conflictDup 5 8 8 10)
theorem t126128_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,2,11,5,3] [] [] t126128 = true := by
  decide +kernel
def t126127 : CertTree := (.advance 6 8 t163668)
theorem t126127_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,10,2,0,5,3] [] [] t126127 = true := by
  dsimp only [t126127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163668_ok]
  decide +kernel
def t126126 : CertTree := (.advance 6 8 t163667)
theorem t126126_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,10,2,0,5,3] [] [] t126126 = true := by
  dsimp only [t126126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163667_ok]
  decide +kernel
def t126125 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126125_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,2,0,5,3] [11] [] t126125 = true := by
  decide +kernel
def t126124 : CertTree := (.conflictDup 3 5 8 11)
theorem t126124_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,2,11,5,3] [] [] t126124 = true := by
  decide +kernel
def t126123 : CertTree := (.branch false t163664 [(2,t163665),(8,t163666)])
theorem t126123_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,11,2,0,5,3] [] [] t126123 = true := by
  dsimp only [t126123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163664_ok,t163665_ok,t163666_ok]
  decide +kernel
def t126122 : CertTree := (.branch false t163661 [(6,t163662),(8,t163663)])
theorem t126122_ok : checkTreeNode 12 85 12 [1,6,11,9,10,4,0,2,0,5,3] [] [] t126122 = true := by
  dsimp only [t126122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163661_ok,t163662_ok,t163663_ok]
  decide +kernel
def t126121 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126121_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,2,0,5,3] [11] [] t126121 = true := by
  decide +kernel
def t126120 : CertTree := (.conflictDup 2 4 8 11)
theorem t126120_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,2,11,5,3] [] [] t126120 = true := by
  decide +kernel
def t126119 : CertTree := (.conflictDup 0 3 5 8)
theorem t126119_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,11,2,0,5,3] [] [] t126119 = true := by
  decide +kernel
def t126118 : CertTree := (.branch false t163658 [(6,t163659),(8,t163660)])
theorem t126118_ok : checkTreeNode 12 85 12 [1,6,10,9,11,4,0,2,0,5,3] [] [] t126118 = true := by
  dsimp only [t126118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163658_ok,t163659_ok,t163660_ok]
  decide +kernel
def t126117 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126117_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,2,0,5,3] [11] [] t126117 = true := by
  decide +kernel
def t126116 : CertTree := (.conflictDup 0 3 8 10)
theorem t126116_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,2,11,5,3] [] [] t126116 = true := by
  decide +kernel
def t126115 : CertTree := (.conflictDup 1 3 5 7)
theorem t126115_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,11,2,0,5,3] [] [] t126115 = true := by
  decide +kernel
def t126114 : CertTree := (.branch false t163655 [(6,t163656),(8,t163657)])
theorem t126114_ok : checkTreeNode 12 85 12 [1,6,9,11,10,4,0,2,0,5,3] [] [] t126114 = true := by
  dsimp only [t126114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163655_ok,t163656_ok,t163657_ok]
  decide +kernel
def t126113 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126113_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,2,0,5,3] [11] [] t126113 = true := by
  decide +kernel
def t126112 : CertTree := (.conflictDup 2 4 8 11)
theorem t126112_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,2,11,5,3] [] [] t126112 = true := by
  decide +kernel
def t126111 : CertTree := (.conflictDup 1 3 5 7)
theorem t126111_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,11,2,0,5,3] [] [] t126111 = true := by
  decide +kernel
def t126110 : CertTree := (.conflictDup 1 3 4 6)
theorem t126110_ok : checkTreeNode 12 85 12 [1,6,9,10,11,4,0,2,0,5,3] [] [] t126110 = true := by
  decide +kernel
def t126109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126109_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,2,0,5,3] [11] [] t126109 = true := by
  decide +kernel
def t89143 : CertTree := (.advance 4 6 t126151)
theorem t89143_ok : checkTreeNode 12 85 11 [1,9,0,6,7,4,0,2,0,5,3] [] [] t89143 = true := by
  dsimp only [t89143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126151_ok]
  decide +kernel
def t89142 : CertTree := (.branch false t126147 [(4,t126148),(6,t126149),(8,t126150)])
theorem t89142_ok : checkTreeNode 12 85 11 [1,9,7,6,0,4,0,2,0,5,3] [] [] t89142 = true := by
  dsimp only [t89142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126147_ok,t126148_ok,t126149_ok,t126150_ok]
  decide +kernel
def t89141 : CertTree := (.advance 4 6 t126146)
theorem t89141_ok : checkTreeNode 12 85 11 [1,9,6,0,7,4,0,2,0,5,3] [] [] t89141 = true := by
  dsimp only [t89141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126146_ok]
  decide +kernel
def t89140 : CertTree := (.branch false t126142 [(4,t126143),(6,t126144),(8,t126145)])
theorem t89140_ok : checkTreeNode 12 85 11 [1,9,6,7,0,4,0,2,0,5,3] [] [] t89140 = true := by
  dsimp only [t89140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126142_ok,t126143_ok,t126144_ok,t126145_ok]
  decide +kernel
def t89139 : CertTree := (.conflictDup 5 8 8 10)
theorem t89139_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,9,2,10,5,3] [] [] t89139 = true := by
  decide +kernel
def t89138 : CertTree := (.dual 10003 [(1429,p 0x172d2812938d24318818c2),(4285,p 0x1218c6)] [])
theorem t89138_ok : checkTreeNode 12 85 11 [1,6,0,0,10,4,9,2,0,5,3] [] [] t89138 = true := by
  decide +kernel
def t89137 : CertTree := (.advance 6 8 t126141)
theorem t89137_ok : checkTreeNode 12 85 11 [1,6,0,10,0,4,9,2,0,5,3] [] [] t89137 = true := by
  dsimp only [t89137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126141_ok]
  decide +kernel
def t89136 : CertTree := (.dual 2 [(1,p 0x1325281a2108),(1,p 0x2108)] [])
theorem t89136_ok : checkTreeNode 12 85 11 [1,6,10,0,0,4,9,2,0,5,3] [] [] t89136 = true := by
  decide +kernel
def t89135 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t89135_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,9,2,0,5,3] [10] [] t89135 = true := by
  decide +kernel
def t89134 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t89134_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,2,10,5,3] [] [] t89134 = true := by
  decide +kernel
def t89133 : CertTree := (.branch false t126137 [(2,t126138),(3,t126139),(8,t126140)])
theorem t89133_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,10,2,0,5,3] [] [] t89133 = true := by
  dsimp only [t89133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126137_ok,t126138_ok,t126139_ok,t126140_ok]
  decide +kernel
def t89132 : CertTree := (.branch false t126133 [(2,t126134),(6,t126135),(8,t126136)])
theorem t89132_ok : checkTreeNode 12 85 11 [1,6,0,10,9,4,0,2,0,5,3] [] [] t89132 = true := by
  dsimp only [t89132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126133_ok,t126134_ok,t126135_ok,t126136_ok]
  decide +kernel
def t89131 : CertTree := (.branch false t126129 [(3,t126130),(6,t126131),(8,t126132)])
theorem t89131_ok : checkTreeNode 12 85 11 [1,6,10,0,9,4,0,2,0,5,3] [] [] t89131 = true := by
  dsimp only [t89131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126129_ok,t126130_ok,t126131_ok,t126132_ok]
  decide +kernel
def t89130 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89130_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,2,0,5,3] [10] [] t89130 = true := by
  decide +kernel
def t89129 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89129_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,2,10,5,3] [] [] t89129 = true := by
  decide +kernel
def t89128 : CertTree := (.branch false t126125 [(2,t126126),(4,t126127),(8,t126128)])
theorem t89128_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,10,2,0,5,3] [] [] t89128 = true := by
  dsimp only [t89128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126125_ok,t126126_ok,t126127_ok,t126128_ok]
  decide +kernel
def t89127 : CertTree := (.branch false t126121 [(2,t126122),(6,t126123),(8,t126124)])
theorem t89127_ok : checkTreeNode 12 85 11 [1,6,0,9,10,4,0,2,0,5,3] [] [] t89127 = true := by
  dsimp only [t89127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126121_ok,t126122_ok,t126123_ok,t126124_ok]
  decide +kernel
def t89126 : CertTree := (.branch false t126117 [(4,t126118),(6,t126119),(8,t126120)])
theorem t89126_ok : checkTreeNode 12 85 11 [1,6,10,9,0,4,0,2,0,5,3] [] [] t89126 = true := by
  dsimp only [t89126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126117_ok,t126118_ok,t126119_ok,t126120_ok]
  decide +kernel
def t89125 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89125_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,2,0,5,3] [10] [] t89125 = true := by
  decide +kernel
def t89124 : CertTree := (.conflictDup 1 3 8 10)
theorem t89124_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,2,10,5,3] [] [] t89124 = true := by
  decide +kernel
def t89123 : CertTree := (.conflictDup 0 3 5 8)
theorem t89123_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,10,2,0,5,3] [] [] t89123 = true := by
  decide +kernel
def t89122 : CertTree := (.branch false t126113 [(3,t126114),(6,t126115),(8,t126116)])
theorem t89122_ok : checkTreeNode 12 85 11 [1,6,9,0,10,4,0,2,0,5,3] [] [] t89122 = true := by
  dsimp only [t89122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126113_ok,t126114_ok,t126115_ok,t126116_ok]
  decide +kernel
def t89121 : CertTree := (.branch false t126109 [(4,t126110),(6,t126111),(8,t126112)])
theorem t89121_ok : checkTreeNode 12 85 11 [1,6,9,10,0,4,0,2,0,5,3] [] [] t89121 = true := by
  dsimp only [t89121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126109_ok,t126110_ok,t126111_ok,t126112_ok]
  decide +kernel
def t89120 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t89120_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,2,0,5,3] [10] [] t89120 = true := by
  decide +kernel
def t53102 : CertTree := (.dual 10001 [(1667,p 0x1120e60e728d10830e1882),(833,p 0x78e730d10830e1882)] [])
theorem t53102_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,2,9,5,3] [] [] t53102 = true := by
  decide +kernel
def t53101 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t53101_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,9,2,0,5,3] [] [] t53101 = true := by
  decide +kernel
def t53100 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t53100_ok : checkTreeNode 12 85 10 [1,0,7,9,6,4,0,2,0,5,3] [] [] t53100 = true := by
  decide +kernel
def t53099 : CertTree := (.conflictDup 0 2 4 6)
theorem t53099_ok : checkTreeNode 12 85 10 [1,9,7,0,6,4,0,2,0,5,3] [] [] t53099 = true := by
  decide +kernel
def t53098 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53098_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,2,0,5,3] [9] [] t53098 = true := by
  decide +kernel
def t53097 : CertTree := (.conflictDup 3 6 8 11)
theorem t53097_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,0,2,9,5,3] [] [] t53097 = true := by
  decide +kernel
def t53096 : CertTree := (.conflictDup 4 6 6 8)
theorem t53096_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,9,2,0,5,3] [] [] t53096 = true := by
  decide +kernel
def t53095 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t53095_ok : checkTreeNode 12 85 10 [1,0,9,6,7,4,0,2,0,5,3] [] [] t53095 = true := by
  decide +kernel
def t53094 : CertTree := (.advance 0 2 t89143)
theorem t53094_ok : checkTreeNode 12 85 10 [1,9,0,6,7,4,0,2,0,5,3] [] [] t53094 = true := by
  dsimp only [t53094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89143_ok]
  decide +kernel
def t53093 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t53093_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,0,2,0,5,3] [9] [] t53093 = true := by
  decide +kernel
def t53092 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53092_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,0,2,9,5,3] [] [] t53092 = true := by
  decide +kernel
def t53091 : CertTree := (.conflictDup 2 4 5 7)
theorem t53091_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,9,2,0,5,3] [] [] t53091 = true := by
  decide +kernel
def t53090 : CertTree := (.conflictDup 2 4 4 6)
theorem t53090_ok : checkTreeNode 12 85 10 [1,0,7,6,9,4,0,2,0,5,3] [] [] t53090 = true := by
  decide +kernel
def t53089 : CertTree := (.advance 0 2 t89142)
theorem t53089_ok : checkTreeNode 12 85 10 [1,9,7,6,0,4,0,2,0,5,3] [] [] t53089 = true := by
  dsimp only [t53089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89142_ok]
  decide +kernel
def t53088 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53088_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,0,2,0,5,3] [9] [] t53088 = true := by
  decide +kernel
def t53087 : CertTree := (.conflictDup 4 6 7 9)
theorem t53087_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,2,9,5,3] [] [] t53087 = true := by
  decide +kernel
def t53086 : CertTree := (.conflictDup 4 6 6 8)
theorem t53086_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,9,2,0,5,3] [] [] t53086 = true := by
  decide +kernel
def t53085 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t53085_ok : checkTreeNode 12 85 10 [1,0,6,9,7,4,0,2,0,5,3] [] [] t53085 = true := by
  decide +kernel
def t53084 : CertTree := (.advance 0 2 t89141)
theorem t53084_ok : checkTreeNode 12 85 10 [1,9,6,0,7,4,0,2,0,5,3] [] [] t53084 = true := by
  dsimp only [t53084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89141_ok]
  decide +kernel
def t53083 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53083_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,2,0,5,3] [9] [] t53083 = true := by
  decide +kernel
def t53082 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53082_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,0,2,9,5,3] [] [] t53082 = true := by
  decide +kernel
def t53081 : CertTree := (.conflictDup 2 4 5 7)
theorem t53081_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,9,2,0,5,3] [] [] t53081 = true := by
  decide +kernel
def t53080 : CertTree := (.conflictDup 2 4 4 6)
theorem t53080_ok : checkTreeNode 12 85 10 [1,0,6,7,9,4,0,2,0,5,3] [] [] t53080 = true := by
  decide +kernel
def t53079 : CertTree := (.advance 0 2 t89140)
theorem t53079_ok : checkTreeNode 12 85 10 [1,9,6,7,0,4,0,2,0,5,3] [] [] t53079 = true := by
  dsimp only [t53079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89140_ok]
  decide +kernel
def t53078 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53078_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,0,2,0,5,3] [9] [] t53078 = true := by
  decide +kernel
def t53077 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t53077_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,2,9,5,3] [] [] t53077 = true := by
  decide +kernel
def t53076 : CertTree := (.branch false t89135 [(2,t89136),(3,t89137),(4,t89138),(8,t89139)])
theorem t53076_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,9,2,0,5,3] [] [] t53076 = true := by
  dsimp only [t53076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89135_ok,t89136_ok,t89137_ok,t89138_ok,t89139_ok]
  decide +kernel
def t53075 : CertTree := (.branch false t89130 [(2,t89131),(3,t89132),(6,t89133),(8,t89134)])
theorem t53075_ok : checkTreeNode 12 85 10 [1,6,0,0,9,4,0,2,0,5,3] [] [] t53075 = true := by
  dsimp only [t53075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89130_ok,t89131_ok,t89132_ok,t89133_ok,t89134_ok]
  decide +kernel
def t53074 : CertTree := (.branch false t89125 [(2,t89126),(4,t89127),(6,t89128),(8,t89129)])
theorem t53074_ok : checkTreeNode 12 85 10 [1,6,0,9,0,4,0,2,0,5,3] [] [] t53074 = true := by
  dsimp only [t53074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89125_ok,t89126_ok,t89127_ok,t89128_ok,t89129_ok]
  decide +kernel
def t53073 : CertTree := (.branch false t89120 [(3,t89121),(4,t89122),(6,t89123),(8,t89124)])
theorem t53073_ok : checkTreeNode 12 85 10 [1,6,9,0,0,4,0,2,0,5,3] [] [] t53073 = true := by
  dsimp only [t53073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89120_ok,t89121_ok,t89122_ok,t89123_ok,t89124_ok]
  decide +kernel
def t53072 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t53072_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,2,0,5,3] [9] [] t53072 = true := by
  decide +kernel
def t28165 : CertTree := (.branch false t53098 [(1,t53099),(3,t53100),(6,t53101),(8,t53102)])
theorem t28165_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,0,2,0,5,3] [] [] t28165 = true := by
  dsimp only [t28165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53098_ok,t53099_ok,t53100_ok,t53101_ok,t53102_ok]
  decide +kernel
def t28164 : CertTree := (.branch false t53093 [(1,t53094),(2,t53095),(6,t53096),(8,t53097)])
theorem t28164_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,0,2,0,5,3] [] [] t28164 = true := by
  dsimp only [t28164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53093_ok,t53094_ok,t53095_ok,t53096_ok,t53097_ok]
  decide +kernel
def t28163 : CertTree := (.branch false t53088 [(1,t53089),(4,t53090),(6,t53091),(8,t53092)])
theorem t28163_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,0,2,0,5,3] [] [] t28163 = true := by
  dsimp only [t28163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53088_ok,t53089_ok,t53090_ok,t53091_ok,t53092_ok]
  decide +kernel
def t28162 : CertTree := (.branch false t53083 [(1,t53084),(3,t53085),(6,t53086),(8,t53087)])
theorem t28162_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,0,2,0,5,3] [] [] t28162 = true := by
  dsimp only [t28162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53083_ok,t53084_ok,t53085_ok,t53086_ok,t53087_ok]
  decide +kernel
def t28161 : CertTree := (.branch false t53078 [(1,t53079),(4,t53080),(6,t53081),(8,t53082)])
theorem t28161_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,0,2,0,5,3] [] [] t28161 = true := by
  dsimp only [t28161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53078_ok,t53079_ok,t53080_ok,t53081_ok,t53082_ok]
  decide +kernel
def t28160 : CertTree := (.branch false t53072 [(2,t53073),(3,t53074),(4,t53075),(6,t53076),(8,t53077)])
theorem t28160_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,2,0,5,3] [] [] t28160 = true := by
  dsimp only [t28160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53072_ok,t53073_ok,t53074_ok,t53075_ok,t53076_ok,t53077_ok]
  decide +kernel
def t14247 : CertTree := (.dual 9998 [(205,p 0x2e59cc2ce52279a3082),(137,p 0x2239cc1ce51a58e1882),(206,p 0x2239cc1ce51a48e1882),(890,p 0x1e39cc1ce51a48e1882),(343,p 0x1e39cc1ce51a38e1882),(411,p 0x1e39cc1ce51638e1882)] [])
theorem t14247_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,2,7,5,3] [] [] t14247 = true := by
  decide +kernel
def t14246 : CertTree := (.dual 10006 [(385,p 0xb96940b49c5a4c2d252a79e3882),(1153,p 0x2d291638e1882),(385,p 0x10840a1082)] [])
theorem t14246_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,7,2,0,5,3] [] [] t14246 = true := by
  decide +kernel
def t14245 : CertTree := (.dual 10002 [(417,p 0xb96941728e612728839069a3082),(416,p 0x5cb4a089073083946922082),(417,p 0x2e5a5044839848e1882),(833,p 0xa1082)] [])
theorem t14245_ok : checkTreeNode 12 85 8 [1,0,0,7,6,4,0,2,0,5,3] [] [] t14245 = true := by
  decide +kernel
def t14244 : CertTree := (.advance 9 11 t28165)
theorem t14244_ok : checkTreeNode 12 85 8 [1,0,7,0,6,4,0,2,0,5,3] [] [] t14244 = true := by
  dsimp only [t14244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28165_ok]
  decide +kernel
def t14243 : CertTree := (.conflictDup 0 2 9 11)
theorem t14243_ok : checkTreeNode 12 85 8 [1,7,0,0,6,4,0,2,0,5,3] [] [] t14243 = true := by
  decide +kernel
def t14242 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t14242_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,2,0,5,3] [7] [] t14242 = true := by
  decide +kernel
def t14241 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t14241_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,2,7,5,3] [] [] t14241 = true := by
  decide +kernel
def t14240 : CertTree := (.dual 80 [(4,p 0xb96940b49c5a4c44829079a3082),(2,p 0xb96940b49c524c4472907922082),(5,p 0xa4a438a1082),(5,p 0x38a1082),(4,p 0xa1082)] [])
theorem t14240_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,7,2,0,5,3] [] [] t14240 = true := by
  decide +kernel
def t14239 : CertTree := (.advance 9 11 t28164)
theorem t14239_ok : checkTreeNode 12 85 8 [1,0,0,6,7,4,0,2,0,5,3] [] [] t14239 = true := by
  dsimp only [t14239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28164_ok]
  decide +kernel
def t14238 : CertTree := (.advance 9 11 t28163)
theorem t14238_ok : checkTreeNode 12 85 8 [1,0,7,6,0,4,0,2,0,5,3] [] [] t14238 = true := by
  dsimp only [t14238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28163_ok]
  decide +kernel
def t14237 : CertTree := (.conflictDup 0 2 9 11)
theorem t14237_ok : checkTreeNode 12 85 8 [1,7,0,6,0,4,0,2,0,5,3] [] [] t14237 = true := by
  decide +kernel
def t14236 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t14236_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,2,0,5,3] [7] [] t14236 = true := by
  decide +kernel
def t14235 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t14235_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,2,7,5,3] [] [] t14235 = true := by
  decide +kernel
def t14234 : CertTree := (.dual 10002 [(268,p 0xb96940b49c5a4c4d120831a3082),(357,p 0xb96940b49c524c44d1883122082),(1295,p 0x264a5034910830e1882)] [])
theorem t14234_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,7,2,0,5,3] [] [] t14234 = true := by
  decide +kernel
def t14233 : CertTree := (.advance 9 11 t28162)
theorem t14233_ok : checkTreeNode 12 85 8 [1,0,6,0,7,4,0,2,0,5,3] [] [] t14233 = true := by
  dsimp only [t14233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28162_ok]
  decide +kernel
def t14232 : CertTree := (.advance 9 11 t28161)
theorem t14232_ok : checkTreeNode 12 85 8 [1,0,6,7,0,4,0,2,0,5,3] [] [] t14232 = true := by
  dsimp only [t14232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28161_ok]
  decide +kernel
def t14231 : CertTree := (.conflictDup 0 2 9 11)
theorem t14231_ok : checkTreeNode 12 85 8 [1,7,6,0,0,4,0,2,0,5,3] [] [] t14231 = true := by
  decide +kernel
def t14230 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14230_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,2,0,5,3] [7] [] t14230 = true := by
  decide +kernel
def t14229 : CertTree := (.advance 9 11 t28160)
theorem t14229_ok : checkTreeNode 12 85 8 [1,6,0,0,0,4,0,2,0,5,3] [] [] t14229 = true := by
  dsimp only [t14229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28160_ok]
  decide +kernel
def t6533 : CertTree := (.conflictDup 7 9 9 11)
theorem t6533_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,2,6,5,3] [] [] t6533 = true := by
  decide +kernel
def t6532 : CertTree := (.conflictDup 6 8 9 11)
theorem t6532_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,2,0,5,3] [] [] t6532 = true := by
  decide +kernel
def t6531 : CertTree := (.branch false t14242 [(1,t14243),(2,t14244),(3,t14245),(6,t14246),(8,t14247)])
theorem t6531_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,2,0,5,3] [] [] t6531 = true := by
  dsimp only [t6531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14242_ok,t14243_ok,t14244_ok,t14245_ok,t14246_ok,t14247_ok]
  decide +kernel
def t6530 : CertTree := (.branch false t14236 [(1,t14237),(2,t14238),(4,t14239),(6,t14240),(8,t14241)])
theorem t6530_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,0,2,0,5,3] [] [] t6530 = true := by
  dsimp only [t6530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14236_ok,t14237_ok,t14238_ok,t14239_ok,t14240_ok,t14241_ok]
  decide +kernel
def t6529 : CertTree := (.branch false t14230 [(1,t14231),(3,t14232),(4,t14233),(6,t14234),(8,t14235)])
theorem t6529_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,2,0,5,3] [] [] t6529 = true := by
  dsimp only [t6529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14230_ok,t14231_ok,t14232_ok,t14233_ok,t14234_ok,t14235_ok]
  decide +kernel
def t6528 : CertTree := (.advance 0 2 t14229)
theorem t6528_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,2,0,5,3] [] [] t6528 = true := by
  dsimp only [t6528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14229_ok]
  decide +kernel
def t6527 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6527_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,2,0,5,3] [6] [] t6527 = true := by
  decide +kernel
def t2456 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e6962882),(1,p 0x5cb4a09a279a5922082),(2,p 0x5cb4a08a279a4922082),(3,p 0xb4a489e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t2456_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,2,0,4,3] [5] [] t2456 = true := by
  decide +kernel
def t2455 : CertTree := (.branch false t6527 [(1,t6528),(2,t6529),(3,t6530),(4,t6531),(6,t6532),(8,t6533)])
theorem t2455_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,2,0,5,3] [] [] t2455 = true := by
  dsimp only [t2455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6527_ok,t6528_ok,t6529_ok,t6530_ok,t6531_ok,t6532_ok,t6533_ok]
  decide +kernel
end Pure12L85
