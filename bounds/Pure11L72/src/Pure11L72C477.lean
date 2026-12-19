import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230429 : CertTree := (.conflictDup 2 4 7 9)
theorem t230429_ok : checkTreeNode 11 72 19 [1,10,3,18,4,5,7,15,6,2] [17] [] t230429 = true := by
  decide +kernel
def t230428 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230428_ok : checkTreeNode 11 72 19 [1,10,3,0,4,5,7,15,6,2] [18,17] [] t230428 = true := by
  decide +kernel
def t230031 : CertTree := (.conflictDup 2 6 6 10)
theorem t230031_ok : checkTreeNode 11 72 18 [1,6,3,17,4,8,14,5,11,2] [15] [] t230031 = true := by
  decide +kernel
def t230030 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230030_ok : checkTreeNode 11 72 18 [1,6,3,0,4,8,14,5,11,2] [17,15] [] t230030 = true := by
  decide +kernel
def t230029 : CertTree := (.conflictDup 2 4 7 10)
theorem t230029_ok : checkTreeNode 11 72 18 [1,6,3,17,4,8,11,5,13,2] [14] [] t230029 = true := by
  decide +kernel
def t230028 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230028_ok : checkTreeNode 11 72 18 [1,6,3,0,4,8,11,5,13,2] [17,14] [] t230028 = true := by
  decide +kernel
def t230027 : CertTree := (.conflictDup 3 5 7 9)
theorem t230027_ok : checkTreeNode 11 72 18 [1,10,3,17,4,5,7,15,6,2] [] [] t230027 = true := by
  decide +kernel
def t230026 : CertTree := (.branch false t230428 [(3,t230429)])
theorem t230026_ok : checkTreeNode 11 72 18 [1,10,3,0,4,5,7,15,6,2] [17] [] t230026 = true := by
  dsimp only [t230026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230428_ok,t230429_ok]
  decide +kernel
def t230025 : CertTree := (.conflictDup 1 5 6 10)
theorem t230025_ok : checkTreeNode 11 72 18 [1,10,3,15,4,5,7,17,6,2] [] [] t230025 = true := by
  decide +kernel
def t230024 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t230024_ok : checkTreeNode 11 72 18 [1,10,3,15,4,5,7,0,6,2] [17] [] t230024 = true := by
  decide +kernel
def t229083 : CertTree := (.branch false t230030 [(3,t230031)])
theorem t229083_ok : checkTreeNode 11 72 17 [1,6,3,0,4,8,14,5,11,2] [15] [] t229083 = true := by
  dsimp only [t229083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230030_ok,t230031_ok]
  decide +kernel
def t229082 : CertTree := (.branch false t230028 [(3,t230029)])
theorem t229082_ok : checkTreeNode 11 72 17 [1,6,3,0,4,8,11,5,13,2] [14] [] t229082 = true := by
  dsimp only [t229082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230028_ok,t230029_ok]
  decide +kernel
def t229081 : CertTree := (.branch false t230026 [(3,t230027)])
theorem t229081_ok : checkTreeNode 11 72 17 [1,10,3,0,4,5,7,15,6,2] [] [] t229081 = true := by
  dsimp only [t229081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230026_ok,t230027_ok]
  decide +kernel
def t229080 : CertTree := (.branch false t230024 [(7,t230025)])
theorem t229080_ok : checkTreeNode 11 72 17 [1,10,3,15,4,5,7,0,6,2] [] [] t229080 = true := by
  dsimp only [t229080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230024_ok,t230025_ok]
  decide +kernel
def t226879 : CertTree := (.conflictDup 2 4 7 10)
theorem t226879_ok : checkTreeNode 11 72 16 [1,6,3,15,4,8,14,5,11,2] [] [] t226879 = true := by
  decide +kernel
def t226878 : CertTree := (.advance 7 9 t229083)
theorem t226878_ok : checkTreeNode 11 72 16 [1,6,3,0,4,8,14,5,11,2] [15] [] t226878 = true := by
  dsimp only [t226878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229083_ok]
  decide +kernel
def t226877 : CertTree := (.advance 6 8 t229082)
theorem t226877_ok : checkTreeNode 11 72 16 [1,6,3,0,4,8,11,5,13,2] [14] [] t226877 = true := by
  dsimp only [t226877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229082_ok]
  decide +kernel
def t226876 : CertTree := (.advance 4 7 t229081)
theorem t226876_ok : checkTreeNode 11 72 16 [1,10,3,0,4,5,7,15,6,2] [] [] t226876 = true := by
  dsimp only [t226876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229081_ok]
  decide +kernel
def t226875 : CertTree := (.advance 4 7 t229080)
theorem t226875_ok : checkTreeNode 11 72 16 [1,10,3,15,4,5,7,0,6,2] [] [] t226875 = true := by
  dsimp only [t226875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229080_ok]
  decide +kernel
def t226874 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t226874_ok : checkTreeNode 11 72 16 [1,10,3,0,4,5,7,0,6,2] [15] [] t226874 = true := by
  decide +kernel
def t222679 : CertTree := (.branch false t226878 [(3,t226879)])
theorem t222679_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,14,5,11,2] [] [] t222679 = true := by
  dsimp only [t222679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226878_ok,t226879_ok]
  decide +kernel
def t222678 : CertTree := (.conflictDup 3 5 7 10)
theorem t222678_ok : checkTreeNode 11 72 15 [1,6,3,14,4,8,0,5,11,2] [] [] t222678 = true := by
  decide +kernel
def t222677 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t222677_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,0,5,11,2] [14] [] t222677 = true := by
  decide +kernel
def t222676 : CertTree := (.conflictDup 3 5 7 9)
theorem t222676_ok : checkTreeNode 11 72 15 [1,6,3,14,4,8,11,5,13,2] [] [] t222676 = true := by
  decide +kernel
def t222675 : CertTree := (.advance 8 10 t226877)
theorem t222675_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,11,5,13,2] [14] [] t222675 = true := by
  dsimp only [t222675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226877_ok]
  decide +kernel
def t222674 : CertTree := (.conflictDup 6 8 8 10)
theorem t222674_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,5,11,14,2] [] [] t222674 = true := by
  decide +kernel
def t222673 : CertTree := (.conflictDup 0 4 5 8)
theorem t222673_ok : checkTreeNode 11 72 15 [1,6,3,14,4,8,5,11,0,2] [] [] t222673 = true := by
  decide +kernel
def t222672 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t222672_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,5,11,0,2] [14] [] t222672 = true := by
  decide +kernel
def t222671 : CertTree := (.branch false t226874 [(3,t226875),(7,t226876)])
theorem t222671_ok : checkTreeNode 11 72 15 [1,10,3,0,4,5,7,0,6,2] [] [] t222671 = true := by
  dsimp only [t222671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226874_ok,t226875_ok,t226876_ok]
  decide +kernel
def t212883 : CertTree := (.branch false t222677 [(3,t222678),(6,t222679)])
theorem t212883_ok : checkTreeNode 11 72 14 [1,6,3,0,4,8,0,5,11,2] [] [] t212883 = true := by
  dsimp only [t212883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222677_ok,t222678_ok,t222679_ok]
  decide +kernel
def t212882 : CertTree := (.branch false t222675 [(3,t222676)])
theorem t212882_ok : checkTreeNode 11 72 14 [1,6,3,0,4,8,11,5,13,2] [] [] t212882 = true := by
  dsimp only [t212882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222675_ok,t222676_ok]
  decide +kernel
def t212881 : CertTree := (.conflictDup 2 4 6 8)
theorem t212881_ok : checkTreeNode 11 72 14 [1,6,3,13,4,8,11,5,0,2] [] [] t212881 = true := by
  decide +kernel
def t212880 : CertTree := (.dual 10 [(1,p 0xa94940a49c68c41852082902)] [])
theorem t212880_ok : checkTreeNode 11 72 14 [1,6,3,0,4,8,11,5,0,2] [13] [] t212880 = true := by
  decide +kernel
def t212879 : CertTree := (.branch false t222672 [(3,t222673),(8,t222674)])
theorem t212879_ok : checkTreeNode 11 72 14 [1,6,3,0,4,8,5,11,0,2] [] [] t212879 = true := by
  dsimp only [t212879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222672_ok,t222673_ok,t222674_ok]
  decide +kernel
def t212878 : CertTree := (.advance 0 3 t222671)
theorem t212878_ok : checkTreeNode 11 72 14 [1,10,3,0,4,5,7,0,6,2] [] [] t212878 = true := by
  dsimp only [t212878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222671_ok]
  decide +kernel
def t212877 : CertTree := (.conflictDup 5 7 7 9)
theorem t212877_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,13,6,12,2] [] [] t212877 = true := by
  decide +kernel
def t212876 : CertTree := (.conflictDup 2 5 7 10)
theorem t212876_ok : checkTreeNode 11 72 14 [1,7,3,13,4,5,0,6,12,2] [] [] t212876 = true := by
  decide +kernel
def t212875 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t212875_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,0,6,12,2] [13] [] t212875 = true := by
  decide +kernel
def t212874 : CertTree := (.conflictDup 4 7 7 10)
theorem t212874_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,12,6,13,2] [] [] t212874 = true := by
  decide +kernel
def t212873 : CertTree := (.conflictDup 1 4 5 8)
theorem t212873_ok : checkTreeNode 11 72 14 [1,7,3,13,4,5,12,6,0,2] [] [] t212873 = true := by
  decide +kernel
def t212872 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t212872_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,12,6,0,2] [13] [] t212872 = true := by
  decide +kernel
def t193693 : CertTree := (.conflictDup 5 7 7 10)
theorem t193693_ok : checkTreeNode 11 72 13 [1,6,3,0,4,11,8,5,12,2] [] [] t193693 = true := by
  decide +kernel
def t193692 : CertTree := (.conflictDup 2 5 5 7)
theorem t193692_ok : checkTreeNode 11 72 13 [1,6,3,12,4,11,8,5,0,2] [] [] t193692 = true := by
  decide +kernel
def t193691 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t193691_ok : checkTreeNode 11 72 13 [1,6,3,0,4,11,8,5,0,2] [12] [] t193691 = true := by
  decide +kernel
def t193690 : CertTree := (.conflictDup 2 4 8 10)
theorem t193690_ok : checkTreeNode 11 72 13 [1,6,3,11,4,0,8,5,12,2] [] [] t193690 = true := by
  decide +kernel
def t193689 : CertTree := (.conflictDup 0 5 5 8)
theorem t193689_ok : checkTreeNode 11 72 13 [1,6,3,11,4,12,8,5,0,2] [] [] t193689 = true := by
  decide +kernel
def t193688 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t193688_ok : checkTreeNode 11 72 13 [1,6,3,11,4,0,8,5,0,2] [12] [] t193688 = true := by
  decide +kernel
def t193687 : CertTree := (.advance 8 10 t212883)
theorem t193687_ok : checkTreeNode 11 72 13 [1,6,3,0,4,8,0,5,11,2] [] [] t193687 = true := by
  dsimp only [t193687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212883_ok]
  decide +kernel
def t193686 : CertTree := (.branch false t212880 [(3,t212881),(8,t212882)])
theorem t193686_ok : checkTreeNode 11 72 13 [1,6,3,0,4,8,11,5,0,2] [] [] t193686 = true := by
  dsimp only [t193686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212880_ok,t212881_ok,t212882_ok]
  decide +kernel
def t193685 : CertTree := (.conflictDup 4 7 7 9)
theorem t193685_ok : checkTreeNode 11 72 13 [1,6,3,0,4,11,5,8,12,2] [] [] t193685 = true := by
  decide +kernel
def t193684 : CertTree := (.conflictDup 3 5 5 7)
theorem t193684_ok : checkTreeNode 11 72 13 [1,6,3,12,4,11,5,8,0,2] [] [] t193684 = true := by
  decide +kernel
def t193683 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t193683_ok : checkTreeNode 11 72 13 [1,6,3,0,4,11,5,8,0,2] [12] [] t193683 = true := by
  decide +kernel
def t193682 : CertTree := (.conflictDup 2 4 8 10)
theorem t193682_ok : checkTreeNode 11 72 13 [1,6,3,11,4,0,5,8,12,2] [] [] t193682 = true := by
  decide +kernel
def t193681 : CertTree := (.conflictDup 0 5 5 8)
theorem t193681_ok : checkTreeNode 11 72 13 [1,6,3,11,4,12,5,8,0,2] [] [] t193681 = true := by
  decide +kernel
def t193680 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t193680_ok : checkTreeNode 11 72 13 [1,6,3,11,4,0,5,8,0,2] [12] [] t193680 = true := by
  decide +kernel
def t193679 : CertTree := (.advance 5 7 t212879)
theorem t193679_ok : checkTreeNode 11 72 13 [1,6,3,0,4,8,5,11,0,2] [] [] t193679 = true := by
  dsimp only [t193679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212879_ok]
  decide +kernel
def t193678 : CertTree := (.advance 1 3 t212878)
theorem t193678_ok : checkTreeNode 11 72 13 [1,10,3,0,4,5,7,0,6,2] [] [] t193678 = true := by
  dsimp only [t193678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212878_ok]
  decide +kernel
def t193677 : CertTree := (.branch false t212875 [(3,t212876),(6,t212877)])
theorem t193677_ok : checkTreeNode 11 72 13 [1,7,3,0,4,5,0,6,12,2] [] [] t193677 = true := by
  dsimp only [t193677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212875_ok,t212876_ok,t212877_ok]
  decide +kernel
def t193676 : CertTree := (.branch false t212872 [(3,t212873),(8,t212874)])
theorem t193676_ok : checkTreeNode 11 72 13 [1,7,3,0,4,5,12,6,0,2] [] [] t193676 = true := by
  dsimp only [t193676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212872_ok,t212873_ok,t212874_ok]
  decide +kernel
def t193675 : CertTree := (.dual 6 [(1,p 0x2a525044839841ca)] [])
theorem t193675_ok : checkTreeNode 11 72 13 [1,7,3,12,4,5,0,6,0,2] [] [] t193675 = true := by
  decide +kernel
def t193674 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t193674_ok : checkTreeNode 11 72 13 [1,7,3,0,4,5,0,6,0,2] [12] [] t193674 = true := by
  decide +kernel
def t164681 : CertTree := (.conflictDup 6 8 8 10)
theorem t164681_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,8,5,11,2] [] [] t164681 = true := by
  decide +kernel
def t164680 : CertTree := (.branch false t193691 [(3,t193692),(8,t193693)])
theorem t164680_ok : checkTreeNode 11 72 12 [1,6,3,0,4,11,8,5,0,2] [] [] t164680 = true := by
  dsimp only [t164680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193691_ok,t193692_ok,t193693_ok]
  decide +kernel
def t164679 : CertTree := (.branch false t193688 [(5,t193689),(8,t193690)])
theorem t164679_ok : checkTreeNode 11 72 12 [1,6,3,11,4,0,8,5,0,2] [] [] t164679 = true := by
  dsimp only [t164679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193688_ok,t193689_ok,t193690_ok]
  decide +kernel
def t164678 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164678_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,8,5,0,2] [11] [] t164678 = true := by
  decide +kernel
def t164677 : CertTree := (.advance 4 6 t193687)
theorem t164677_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,0,5,11,2] [] [] t164677 = true := by
  dsimp only [t164677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193687_ok]
  decide +kernel
def t164676 : CertTree := (.advance 4 6 t193686)
theorem t164676_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,11,5,0,2] [] [] t164676 = true := by
  dsimp only [t164676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193686_ok]
  decide +kernel
def t164675 : CertTree := (.dual 5 [(1,p 0x1529282641cc)] [])
theorem t164675_ok : checkTreeNode 11 72 12 [1,6,3,11,4,8,0,5,0,2] [] [] t164675 = true := by
  decide +kernel
def t164674 : CertTree := (.dual 10000 [(667,p 0x54a4a0a90730839468a41852082902),(666,p 0x2a52504c739839ca2c520c2904),(1334,p 0xa4a439ce)] [])
theorem t164674_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,0,5,0,2] [11] [] t164674 = true := by
  decide +kernel
def t164673 : CertTree := (.conflictDup 6 8 8 10)
theorem t164673_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,5,8,11,2] [] [] t164673 = true := by
  decide +kernel
def t164672 : CertTree := (.branch false t193683 [(3,t193684),(8,t193685)])
theorem t164672_ok : checkTreeNode 11 72 12 [1,6,3,0,4,11,5,8,0,2] [] [] t164672 = true := by
  dsimp only [t164672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193683_ok,t193684_ok,t193685_ok]
  decide +kernel
def t164671 : CertTree := (.branch false t193680 [(5,t193681),(8,t193682)])
theorem t164671_ok : checkTreeNode 11 72 12 [1,6,3,11,4,0,5,8,0,2] [] [] t164671 = true := by
  dsimp only [t164671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193680_ok,t193681_ok,t193682_ok]
  decide +kernel
def t164670 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164670_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,5,8,0,2] [11] [] t164670 = true := by
  decide +kernel
def t164669 : CertTree := (.conflictDup 5 7 8 10)
theorem t164669_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,5,0,11,2] [] [] t164669 = true := by
  decide +kernel
def t164668 : CertTree := (.advance 4 6 t193679)
theorem t164668_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,5,11,0,2] [] [] t164668 = true := by
  dsimp only [t164668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193679_ok]
  decide +kernel
def t164667 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t164667_ok : checkTreeNode 11 72 12 [1,6,3,11,4,8,5,0,0,2] [] [] t164667 = true := by
  decide +kernel
def t164666 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t164666_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,5,0,0,2] [11] [] t164666 = true := by
  decide +kernel
def t164665 : CertTree := (.conflictDup 3 6 7 10)
theorem t164665_ok : checkTreeNode 11 72 12 [1,0,3,10,4,5,7,11,6,2] [] [] t164665 = true := by
  decide +kernel
def t164664 : CertTree := (.conflictDup 0 2 5 7)
theorem t164664_ok : checkTreeNode 11 72 12 [1,11,3,10,4,5,7,0,6,2] [] [] t164664 = true := by
  decide +kernel
def t164663 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164663_ok : checkTreeNode 11 72 12 [1,0,3,10,4,5,7,0,6,2] [11] [] t164663 = true := by
  decide +kernel
def t164662 : CertTree := (.advance 5 7 t193678)
theorem t164662_ok : checkTreeNode 11 72 12 [1,10,3,0,4,5,7,0,6,2] [] [] t164662 = true := by
  dsimp only [t164662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193678_ok]
  decide +kernel
def t164661 : CertTree := (.branch false t193674 [(3,t193675),(6,t193676),(8,t193677)])
theorem t164661_ok : checkTreeNode 11 72 12 [1,7,3,0,4,5,0,6,0,2] [] [] t164661 = true := by
  dsimp only [t164661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193674_ok,t193675_ok,t193676_ok,t193677_ok]
  decide +kernel
def t128099 : CertTree := (.branch false t164678 [(3,t164679),(5,t164680),(8,t164681)])
theorem t128099_ok : checkTreeNode 11 72 11 [1,6,3,0,4,0,8,5,0,2] [] [] t128099 = true := by
  dsimp only [t128099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164678_ok,t164679_ok,t164680_ok,t164681_ok]
  decide +kernel
def t128098 : CertTree := (.branch false t164674 [(3,t164675),(6,t164676),(8,t164677)])
theorem t128098_ok : checkTreeNode 11 72 11 [1,6,3,0,4,8,0,5,0,2] [] [] t128098 = true := by
  dsimp only [t128098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164674_ok,t164675_ok,t164676_ok,t164677_ok]
  decide +kernel
def t128097 : CertTree := (.branch false t164670 [(3,t164671),(5,t164672),(8,t164673)])
theorem t128097_ok : checkTreeNode 11 72 11 [1,6,3,0,4,0,5,8,0,2] [] [] t128097 = true := by
  dsimp only [t128097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164670_ok,t164671_ok,t164672_ok,t164673_ok]
  decide +kernel
def t128096 : CertTree := (.branch false t164666 [(3,t164667),(7,t164668),(8,t164669)])
theorem t128096_ok : checkTreeNode 11 72 11 [1,6,3,0,4,8,5,0,0,2] [] [] t128096 = true := by
  dsimp only [t128096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164666_ok,t164667_ok,t164668_ok,t164669_ok]
  decide +kernel
def t128095 : CertTree := (.conflictDup 5 7 7 10)
theorem t128095_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,10,7,6,2] [] [] t128095 = true := by
  decide +kernel
def t128094 : CertTree := (.conflictDup 2 4 7 9)
theorem t128094_ok : checkTreeNode 11 72 11 [1,0,3,10,4,5,0,7,6,2] [] [] t128094 = true := by
  decide +kernel
def t128093 : CertTree := (.conflictDup 1 3 7 9)
theorem t128093_ok : checkTreeNode 11 72 11 [1,10,3,0,4,5,0,7,6,2] [] [] t128093 = true := by
  decide +kernel
def t128092 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t128092_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,0,7,6,2] [10] [] t128092 = true := by
  decide +kernel
def t128091 : CertTree := (.conflictDup 4 7 7 9)
theorem t128091_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,7,10,6,2] [] [] t128091 = true := by
  decide +kernel
def t128090 : CertTree := (.branch false t164663 [(1,t164664),(7,t164665)])
theorem t128090_ok : checkTreeNode 11 72 11 [1,0,3,10,4,5,7,0,6,2] [] [] t128090 = true := by
  dsimp only [t128090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164663_ok,t164664_ok,t164665_ok]
  decide +kernel
def t128089 : CertTree := (.advance 0 2 t164662)
theorem t128089_ok : checkTreeNode 11 72 11 [1,10,3,0,4,5,7,0,6,2] [] [] t128089 = true := by
  dsimp only [t128089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164662_ok]
  decide +kernel
def t128088 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t128088_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,7,0,6,2] [10] [] t128088 = true := by
  decide +kernel
def t128087 : CertTree := (.advance 0 3 t164661)
theorem t128087_ok : checkTreeNode 11 72 11 [1,7,3,0,4,5,0,6,0,2] [] [] t128087 = true := by
  dsimp only [t128087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164661_ok]
  decide +kernel
def t88601 : CertTree := (.conflictDup 4 6 7 10)
theorem t88601_ok : checkTreeNode 11 72 10 [1,0,3,0,4,9,7,5,6,2] [] [] t88601 = true := by
  decide +kernel
def t88600 : CertTree := (.conflictDup 3 5 7 10)
theorem t88600_ok : checkTreeNode 11 72 10 [1,0,3,9,4,0,7,5,6,2] [] [] t88600 = true := by
  decide +kernel
def t88599 : CertTree := (.conflictDup 0 3 7 10)
theorem t88599_ok : checkTreeNode 11 72 10 [1,9,3,0,4,0,7,5,6,2] [] [] t88599 = true := by
  decide +kernel
def t88598 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88598_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,7,5,6,2] [9] [] t88598 = true := by
  decide +kernel
def t88597 : CertTree := (.advance 0 3 t128099)
theorem t88597_ok : checkTreeNode 11 72 10 [1,6,3,0,4,0,8,5,0,2] [] [] t88597 = true := by
  dsimp only [t88597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128099_ok]
  decide +kernel
def t88596 : CertTree := (.advance 0 3 t128098)
theorem t88596_ok : checkTreeNode 11 72 10 [1,6,3,0,4,8,0,5,0,2] [] [] t88596 = true := by
  dsimp only [t88596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128098_ok]
  decide +kernel
def t88595 : CertTree := (.conflictDup 4 6 7 9)
theorem t88595_ok : checkTreeNode 11 72 10 [1,0,3,0,4,9,5,7,6,2] [] [] t88595 = true := by
  decide +kernel
def t88594 : CertTree := (.conflictDup 3 5 7 9)
theorem t88594_ok : checkTreeNode 11 72 10 [1,0,3,9,4,0,5,7,6,2] [] [] t88594 = true := by
  decide +kernel
def t88593 : CertTree := (.conflictDup 0 3 7 9)
theorem t88593_ok : checkTreeNode 11 72 10 [1,9,3,0,4,0,5,7,6,2] [] [] t88593 = true := by
  decide +kernel
def t88592 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88592_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,5,7,6,2] [9] [] t88592 = true := by
  decide +kernel
def t88591 : CertTree := (.dual 8 [(2,p 0xb14830e1882)] [])
theorem t88591_ok : checkTreeNode 11 72 10 [1,0,3,0,4,7,5,9,6,2] [] [] t88591 = true := by
  decide +kernel
def t88590 : CertTree := (.conflictDup 2 4 5 7)
theorem t88590_ok : checkTreeNode 11 72 10 [1,0,3,9,4,7,5,0,6,2] [] [] t88590 = true := by
  decide +kernel
def t88589 : CertTree := (.conflictDup 1 3 5 7)
theorem t88589_ok : checkTreeNode 11 72 10 [1,9,3,0,4,7,5,0,6,2] [] [] t88589 = true := by
  decide +kernel
def t88588 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t88588_ok : checkTreeNode 11 72 10 [1,0,3,0,4,7,5,0,6,2] [9] [] t88588 = true := by
  decide +kernel
def t88587 : CertTree := (.conflictDup 2 5 6 8)
theorem t88587_ok : checkTreeNode 11 72 10 [1,0,3,7,4,0,5,9,6,2] [] [] t88587 = true := by
  decide +kernel
def t88586 : CertTree := (.conflictDup 2 5 5 7)
theorem t88586_ok : checkTreeNode 11 72 10 [1,0,3,7,4,9,5,0,6,2] [] [] t88586 = true := by
  decide +kernel
def t88585 : CertTree := (.conflictDup 0 2 2 4)
theorem t88585_ok : checkTreeNode 11 72 10 [1,9,3,7,4,0,5,0,6,2] [] [] t88585 = true := by
  decide +kernel
def t88584 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88584_ok : checkTreeNode 11 72 10 [1,0,3,7,4,0,5,0,6,2] [9] [] t88584 = true := by
  decide +kernel
def t88583 : CertTree := (.advance 0 3 t128097)
theorem t88583_ok : checkTreeNode 11 72 10 [1,6,3,0,4,0,5,8,0,2] [] [] t88583 = true := by
  dsimp only [t88583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128097_ok]
  decide +kernel
def t88582 : CertTree := (.advance 0 3 t128096)
theorem t88582_ok : checkTreeNode 11 72 10 [1,6,3,0,4,8,5,0,0,2] [] [] t88582 = true := by
  dsimp only [t88582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128096_ok]
  decide +kernel
def t88581 : CertTree := (.branch false t128092 [(1,t128093),(3,t128094),(6,t128095)])
theorem t88581_ok : checkTreeNode 11 72 10 [1,0,3,0,4,5,0,7,6,2] [] [] t88581 = true := by
  dsimp only [t88581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128092_ok,t128093_ok,t128094_ok,t128095_ok]
  decide +kernel
def t88580 : CertTree := (.branch false t128088 [(1,t128089),(3,t128090),(7,t128091)])
theorem t88580_ok : checkTreeNode 11 72 10 [1,0,3,0,4,5,7,0,6,2] [] [] t88580 = true := by
  dsimp only [t88580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128088_ok,t128089_ok,t128090_ok,t128091_ok]
  decide +kernel
def t88579 : CertTree := (.advance 1 3 t128087)
theorem t88579_ok : checkTreeNode 11 72 10 [1,7,3,0,4,5,0,6,0,2] [] [] t88579 = true := by
  dsimp only [t88579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128087_ok]
  decide +kernel
def t53127 : CertTree := (.branch false t88598 [(1,t88599),(3,t88600),(5,t88601)])
theorem t53127_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,7,5,6,2] [] [] t53127 = true := by
  dsimp only [t53127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88598_ok,t88599_ok,t88600_ok,t88601_ok]
  decide +kernel
def t53126 : CertTree := (.conflictDup 5 7 7 10)
theorem t53126_ok : checkTreeNode 11 72 9 [1,0,3,0,4,8,6,5,7,2] [] [] t53126 = true := by
  decide +kernel
def t53125 : CertTree := (.conflictDup 3 5 7 9)
theorem t53125_ok : checkTreeNode 11 72 9 [1,0,3,8,4,0,6,5,7,2] [] [] t53125 = true := by
  decide +kernel
def t53124 : CertTree := (.conflictDup 0 2 8 10)
theorem t53124_ok : checkTreeNode 11 72 9 [1,8,3,0,4,0,6,5,7,2] [] [] t53124 = true := by
  decide +kernel
def t53123 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53123_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,6,5,7,2] [8] [] t53123 = true := by
  decide +kernel
def t53122 : CertTree := (.conflictDup 5 7 7 10)
theorem t53122_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,8,5,7,2] [] [] t53122 = true := by
  decide +kernel
def t53121 : CertTree := (.conflictDup 3 5 7 9)
theorem t53121_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,0,5,7,2] [] [] t53121 = true := by
  decide +kernel
def t53120 : CertTree := (.conflictDup 0 2 8 10)
theorem t53120_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,0,5,7,2] [] [] t53120 = true := by
  decide +kernel
def t53119 : CertTree := (.dual 8 [(1,p 0x131ce60e728b14830e1882),(1,p 0xf1ce60e728b14830e1882)] [])
theorem t53119_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,5,7,2] [8] [] t53119 = true := by
  decide +kernel
def t53118 : CertTree := (.conflictDup 4 6 8 10)
theorem t53118_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,7,5,8,2] [] [] t53118 = true := by
  decide +kernel
def t53117 : CertTree := (.conflictDup 3 5 6 8)
theorem t53117_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,7,5,0,2] [] [] t53117 = true := by
  decide +kernel
def t53116 : CertTree := (.conflictDup 0 3 6 8)
theorem t53116_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,7,5,0,2] [] [] t53116 = true := by
  decide +kernel
def t53115 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53115_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,7,5,0,2] [8] [] t53115 = true := by
  decide +kernel
def t53114 : CertTree := (.conflictDup 3 5 8 10)
theorem t53114_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,7,5,8,2] [] [] t53114 = true := by
  decide +kernel
def t53113 : CertTree := (.conflictDup 4 6 6 8)
theorem t53113_ok : checkTreeNode 11 72 9 [1,0,3,6,4,8,7,5,0,2] [] [] t53113 = true := by
  decide +kernel
def t53112 : CertTree := (.conflictDup 0 3 6 8)
theorem t53112_ok : checkTreeNode 11 72 9 [1,8,3,6,4,0,7,5,0,2] [] [] t53112 = true := by
  decide +kernel
def t53111 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t53111_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,7,5,0,2] [8] [] t53111 = true := by
  decide +kernel
def t53110 : CertTree := (.conflictDup 0 3 8 10)
theorem t53110_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,0,5,8,2] [] [] t53110 = true := by
  decide +kernel
def t53109 : CertTree := (.advance 1 3 t88597)
theorem t53109_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,8,5,0,2] [] [] t53109 = true := by
  dsimp only [t53109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88597_ok]
  decide +kernel
def t53108 : CertTree := (.advance 1 3 t88596)
theorem t53108_ok : checkTreeNode 11 72 9 [1,6,3,0,4,8,0,5,0,2] [] [] t53108 = true := by
  dsimp only [t53108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88596_ok]
  decide +kernel
def t53107 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t53107_ok : checkTreeNode 11 72 9 [1,6,3,8,4,0,0,5,0,2] [] [] t53107 = true := by
  decide +kernel
def t53106 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t53106_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,0,5,0,2] [8] [] t53106 = true := by
  decide +kernel
def t53105 : CertTree := (.branch false t88592 [(1,t88593),(3,t88594),(5,t88595)])
theorem t53105_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,5,7,6,2] [] [] t53105 = true := by
  dsimp only [t53105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88592_ok,t88593_ok,t88594_ok,t88595_ok]
  decide +kernel
def t53104 : CertTree := (.branch false t88588 [(1,t88589),(3,t88590),(7,t88591)])
theorem t53104_ok : checkTreeNode 11 72 9 [1,0,3,0,4,7,5,0,6,2] [] [] t53104 = true := by
  dsimp only [t53104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88588_ok,t88589_ok,t88590_ok,t88591_ok]
  decide +kernel
def t53103 : CertTree := (.branch false t88584 [(1,t88585),(5,t88586),(7,t88587)])
theorem t53103_ok : checkTreeNode 11 72 9 [1,0,3,7,4,0,5,0,6,2] [] [] t53103 = true := by
  dsimp only [t53103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88584_ok,t88585_ok,t88586_ok,t88587_ok]
  decide +kernel
def t53102 : CertTree := (.conflictDup 5 7 7 9)
theorem t53102_ok : checkTreeNode 11 72 9 [1,0,3,0,4,8,5,6,7,2] [] [] t53102 = true := by
  decide +kernel
def t53101 : CertTree := (.conflictDup 2 5 7 10)
theorem t53101_ok : checkTreeNode 11 72 9 [1,0,3,8,4,0,5,6,7,2] [] [] t53101 = true := by
  decide +kernel
def t53100 : CertTree := (.conflictDup 0 2 8 10)
theorem t53100_ok : checkTreeNode 11 72 9 [1,8,3,0,4,0,5,6,7,2] [] [] t53100 = true := by
  decide +kernel
def t53099 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53099_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,5,6,7,2] [8] [] t53099 = true := by
  decide +kernel
def t53098 : CertTree := (.conflictDup 4 7 7 9)
theorem t53098_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,5,8,7,2] [] [] t53098 = true := by
  decide +kernel
def t53097 : CertTree := (.conflictDup 2 4 5 7)
theorem t53097_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,5,0,7,2] [] [] t53097 = true := by
  decide +kernel
def t53096 : CertTree := (.conflictDup 0 2 8 10)
theorem t53096_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,5,0,7,2] [] [] t53096 = true := by
  decide +kernel
def t53095 : CertTree := (.dual 10000 [(333,p 0x2a520e290610828f1883162882),(1334,p 0xa92838b14830e1882),(1000,p 0x10840a1082)] [])
theorem t53095_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,5,0,7,2] [8] [] t53095 = true := by
  decide +kernel
def t53094 : CertTree := (.conflictDup 4 6 8 10)
theorem t53094_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,5,7,8,2] [] [] t53094 = true := by
  decide +kernel
def t53093 : CertTree := (.conflictDup 3 5 6 8)
theorem t53093_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,5,7,0,2] [] [] t53093 = true := by
  decide +kernel
def t53092 : CertTree := (.conflictDup 0 3 6 8)
theorem t53092_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,5,7,0,2] [] [] t53092 = true := by
  decide +kernel
def t53091 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53091_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,5,7,0,2] [8] [] t53091 = true := by
  decide +kernel
def t53090 : CertTree := (.conflictDup 3 5 8 10)
theorem t53090_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,5,7,8,2] [] [] t53090 = true := by
  decide +kernel
def t53089 : CertTree := (.conflictDup 4 6 6 8)
theorem t53089_ok : checkTreeNode 11 72 9 [1,0,3,6,4,8,5,7,0,2] [] [] t53089 = true := by
  decide +kernel
def t53088 : CertTree := (.conflictDup 0 3 6 8)
theorem t53088_ok : checkTreeNode 11 72 9 [1,8,3,6,4,0,5,7,0,2] [] [] t53088 = true := by
  decide +kernel
def t53087 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t53087_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,5,7,0,2] [8] [] t53087 = true := by
  decide +kernel
def t53086 : CertTree := (.conflictDup 0 3 8 10)
theorem t53086_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,5,0,8,2] [] [] t53086 = true := by
  decide +kernel
def t53085 : CertTree := (.advance 1 3 t88583)
theorem t53085_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,5,8,0,2] [] [] t53085 = true := by
  dsimp only [t53085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88583_ok]
  decide +kernel
def t53084 : CertTree := (.advance 1 3 t88582)
theorem t53084_ok : checkTreeNode 11 72 9 [1,6,3,0,4,8,5,0,0,2] [] [] t53084 = true := by
  dsimp only [t53084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88582_ok]
  decide +kernel
def t53083 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t53083_ok : checkTreeNode 11 72 9 [1,6,3,8,4,0,5,0,0,2] [] [] t53083 = true := by
  decide +kernel
def t53082 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t53082_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,5,0,0,2] [8] [] t53082 = true := by
  decide +kernel
def t53081 : CertTree := (.advance 4 6 t88581)
theorem t53081_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,0,7,6,2] [] [] t53081 = true := by
  dsimp only [t53081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88581_ok]
  decide +kernel
def t53080 : CertTree := (.advance 4 6 t88580)
theorem t53080_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,7,0,6,2] [] [] t53080 = true := by
  dsimp only [t53080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88580_ok]
  decide +kernel
def t53079 : CertTree := (.conflictDup 4 7 7 10)
theorem t53079_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,7,6,8,2] [] [] t53079 = true := by
  decide +kernel
def t53078 : CertTree := (.conflictDup 3 5 5 7)
theorem t53078_ok : checkTreeNode 11 72 9 [1,0,3,8,4,5,7,6,0,2] [] [] t53078 = true := by
  decide +kernel
def t53077 : CertTree := (.conflictDup 0 3 5 7)
theorem t53077_ok : checkTreeNode 11 72 9 [1,8,3,0,4,5,7,6,0,2] [] [] t53077 = true := by
  decide +kernel
def t53076 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53076_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,7,6,0,2] [8] [] t53076 = true := by
  decide +kernel
def t53075 : CertTree := (.advance 4 6 t88579)
theorem t53075_ok : checkTreeNode 11 72 9 [1,7,3,0,4,5,0,6,0,2] [] [] t53075 = true := by
  dsimp only [t53075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88579_ok]
  decide +kernel
def t53074 : CertTree := (.conflictDup 4 7 7 9)
theorem t53074_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,6,7,8,2] [] [] t53074 = true := by
  decide +kernel
def t53073 : CertTree := (.conflictDup 2 4 5 7)
theorem t53073_ok : checkTreeNode 11 72 9 [1,0,3,8,4,5,6,7,0,2] [] [] t53073 = true := by
  decide +kernel
def t53072 : CertTree := (.conflictDup 1 3 5 7)
theorem t53072_ok : checkTreeNode 11 72 9 [1,8,3,0,4,5,6,7,0,2] [] [] t53072 = true := by
  decide +kernel
def t53071 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53071_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,6,7,0,2] [8] [] t53071 = true := by
  decide +kernel
def t27150 : CertTree := (.advance 8 10 t53127)
theorem t27150_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,7,5,6,2] [] [] t27150 = true := by
  dsimp only [t27150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53127_ok]
  decide +kernel
def t27149 : CertTree := (.conflictDup 4 6 7 9)
theorem t27149_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,0,5,6,2] [] [] t27149 = true := by
  decide +kernel
def t27148 : CertTree := (.conflictDup 3 5 7 9)
theorem t27148_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,0,5,6,2] [] [] t27148 = true := by
  decide +kernel
def t27147 : CertTree := (.conflictDup 0 2 8 10)
theorem t27147_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,0,5,6,2] [] [] t27147 = true := by
  decide +kernel
def t27146 : CertTree := (.dual 8 [(1,p 0x2678e628b14830e1882),(1,p 0x1e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t27146_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,0,5,6,2] [7] [] t27146 = true := by
  decide +kernel
def t27145 : CertTree := (.branch false t53123 [(1,t53124),(3,t53125),(5,t53126)])
theorem t27145_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,6,5,7,2] [] [] t27145 = true := by
  dsimp only [t27145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53123_ok,t53124_ok,t53125_ok,t53126_ok]
  decide +kernel
def t27144 : CertTree := (.conflictDup 4 6 6 8)
theorem t27144_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,6,5,0,2] [] [] t27144 = true := by
  decide +kernel
def t27143 : CertTree := (.conflictDup 3 5 6 8)
theorem t27143_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,6,5,0,2] [] [] t27143 = true := by
  decide +kernel
def t27142 : CertTree := (.conflictDup 0 3 6 8)
theorem t27142_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,6,5,0,2] [] [] t27142 = true := by
  decide +kernel
def t27141 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27141_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,6,5,0,2] [7] [] t27141 = true := by
  decide +kernel
def t27140 : CertTree := (.branch false t53119 [(1,t53120),(3,t53121),(6,t53122)])
theorem t27140_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,5,7,2] [] [] t27140 = true := by
  dsimp only [t27140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53119_ok,t53120_ok,t53121_ok,t53122_ok]
  decide +kernel
def t27139 : CertTree := (.branch false t53115 [(1,t53116),(3,t53117),(8,t53118)])
theorem t27139_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,7,5,0,2] [] [] t27139 = true := by
  dsimp only [t27139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53115_ok,t53116_ok,t53117_ok,t53118_ok]
  decide +kernel
def t27138 : CertTree := (.conflictDup 2 4 4 6)
theorem t27138_ok : checkTreeNode 11 72 8 [1,0,3,7,4,6,0,5,0,2] [] [] t27138 = true := by
  decide +kernel
def t27137 : CertTree := (.conflictDup 1 3 4 6)
theorem t27137_ok : checkTreeNode 11 72 8 [1,7,3,0,4,6,0,5,0,2] [] [] t27137 = true := by
  decide +kernel
def t27136 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27136_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,5,0,2] [7] [] t27136 = true := by
  decide +kernel
def t27135 : CertTree := (.conflictDup 2 4 8 10)
theorem t27135_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,0,5,7,2] [] [] t27135 = true := by
  decide +kernel
def t27134 : CertTree := (.branch false t53111 [(1,t53112),(5,t53113),(8,t53114)])
theorem t27134_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,7,5,0,2] [] [] t27134 = true := by
  dsimp only [t27134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53111_ok,t53112_ok,t53113_ok,t53114_ok]
  decide +kernel
def t27133 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27133_ok : checkTreeNode 11 72 8 [1,0,3,6,4,7,0,5,0,2] [] [] t27133 = true := by
  decide +kernel
def t27132 : CertTree := (.conflictDup 1 3 3 5)
theorem t27132_ok : checkTreeNode 11 72 8 [1,7,3,6,4,0,0,5,0,2] [] [] t27132 = true := by
  decide +kernel
def t27131 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27131_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,0,5,0,2] [7] [] t27131 = true := by
  decide +kernel
def t27130 : CertTree := (.branch false t53106 [(3,t53107),(5,t53108),(6,t53109),(8,t53110)])
theorem t27130_ok : checkTreeNode 11 72 8 [1,6,3,0,4,0,0,5,0,2] [] [] t27130 = true := by
  dsimp only [t27130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53106_ok,t53107_ok,t53108_ok,t53109_ok,t53110_ok]
  decide +kernel
def t27129 : CertTree := (.advance 8 10 t53105)
theorem t27129_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,5,7,6,2] [] [] t27129 = true := by
  dsimp only [t27129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53105_ok]
  decide +kernel
def t27128 : CertTree := (.advance 8 10 t53104)
theorem t27128_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,5,0,6,2] [] [] t27128 = true := by
  dsimp only [t27128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53104_ok]
  decide +kernel
def t27127 : CertTree := (.advance 8 10 t53103)
theorem t27127_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,5,0,6,2] [] [] t27127 = true := by
  dsimp only [t27127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53103_ok]
  decide +kernel
def t27126 : CertTree := (.conflictDup 0 2 8 10)
theorem t27126_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,5,0,6,2] [] [] t27126 = true := by
  decide +kernel
def t27125 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d1483122082),(1,p 0x4c841c78e628b10830e1882)] [])
theorem t27125_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,5,0,6,2] [7] [] t27125 = true := by
  decide +kernel
def t27124 : CertTree := (.branch false t53099 [(1,t53100),(3,t53101),(5,t53102)])
theorem t27124_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,5,6,7,2] [] [] t27124 = true := by
  dsimp only [t27124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53099_ok,t53100_ok,t53101_ok,t53102_ok]
  decide +kernel
def t27123 : CertTree := (.conflictDup 4 6 6 8)
theorem t27123_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,5,6,0,2] [] [] t27123 = true := by
  decide +kernel
def t27122 : CertTree := (.conflictDup 3 5 6 8)
theorem t27122_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,5,6,0,2] [] [] t27122 = true := by
  decide +kernel
def t27121 : CertTree := (.conflictDup 0 3 6 8)
theorem t27121_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,5,6,0,2] [] [] t27121 = true := by
  decide +kernel
def t27120 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27120_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,5,6,0,2] [7] [] t27120 = true := by
  decide +kernel
def t27119 : CertTree := (.branch false t53095 [(1,t53096),(3,t53097),(7,t53098)])
theorem t27119_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,5,0,7,2] [] [] t27119 = true := by
  dsimp only [t27119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53095_ok,t53096_ok,t53097_ok,t53098_ok]
  decide +kernel
def t27118 : CertTree := (.branch false t53091 [(1,t53092),(3,t53093),(8,t53094)])
theorem t27118_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,5,7,0,2] [] [] t27118 = true := by
  dsimp only [t27118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53091_ok,t53092_ok,t53093_ok,t53094_ok]
  decide +kernel
def t27117 : CertTree := (.conflictDup 3 5 5 7)
theorem t27117_ok : checkTreeNode 11 72 8 [1,0,3,7,4,6,5,0,0,2] [] [] t27117 = true := by
  decide +kernel
def t27116 : CertTree := (.conflictDup 0 3 5 7)
theorem t27116_ok : checkTreeNode 11 72 8 [1,7,3,0,4,6,5,0,0,2] [] [] t27116 = true := by
  decide +kernel
def t27115 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27115_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,5,0,0,2] [7] [] t27115 = true := by
  decide +kernel
def t27114 : CertTree := (.conflictDup 2 4 8 10)
theorem t27114_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,5,0,7,2] [] [] t27114 = true := by
  decide +kernel
def t27113 : CertTree := (.branch false t53087 [(1,t53088),(5,t53089),(8,t53090)])
theorem t27113_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,5,7,0,2] [] [] t27113 = true := by
  dsimp only [t27113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53087_ok,t53088_ok,t53089_ok,t53090_ok]
  decide +kernel
def t27112 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27112_ok : checkTreeNode 11 72 8 [1,0,3,6,4,7,5,0,0,2] [] [] t27112 = true := by
  decide +kernel
def t27111 : CertTree := (.conflictDup 1 3 3 5)
theorem t27111_ok : checkTreeNode 11 72 8 [1,7,3,6,4,0,5,0,0,2] [] [] t27111 = true := by
  decide +kernel
def t27110 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27110_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,5,0,0,2] [7] [] t27110 = true := by
  decide +kernel
def t27109 : CertTree := (.branch false t53082 [(3,t53083),(5,t53084),(7,t53085),(8,t53086)])
theorem t27109_ok : checkTreeNode 11 72 8 [1,6,3,0,4,0,5,0,0,2] [] [] t27109 = true := by
  dsimp only [t27109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53082_ok,t53083_ok,t53084_ok,t53085_ok,t53086_ok]
  decide +kernel
def t27108 : CertTree := (.advance 8 10 t53081)
theorem t27108_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,7,6,2] [] [] t27108 = true := by
  dsimp only [t27108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53081_ok]
  decide +kernel
def t27107 : CertTree := (.advance 8 10 t53080)
theorem t27107_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,7,0,6,2] [] [] t27107 = true := by
  dsimp only [t27107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53080_ok]
  decide +kernel
def t27106 : CertTree := (.dual 10004 [(385,p 0x2aa94730939441c81ce31a3082),(1538,p 0xa9e39cc1ce50e1882),(769,p 0x4210)] [])
theorem t27106_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,0,0,6,2] [] [] t27106 = true := by
  decide +kernel
def t27105 : CertTree := (.conflictDup 0 2 8 10)
theorem t27105_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,0,0,6,2] [] [] t27105 = true := by
  decide +kernel
def t27104 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x2a78e730b14830e1882),(1,p 0x39ce)] [])
theorem t27104_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,0,6,2] [7] [] t27104 = true := by
  decide +kernel
def t27103 : CertTree := (.conflictDup 4 6 8 10)
theorem t27103_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,6,7,2] [] [] t27103 = true := by
  decide +kernel
def t27102 : CertTree := (.branch false t53076 [(1,t53077),(3,t53078),(8,t53079)])
theorem t27102_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,7,6,0,2] [] [] t27102 = true := by
  dsimp only [t27102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53076_ok,t53077_ok,t53078_ok,t53079_ok]
  decide +kernel
def t27101 : CertTree := (.dual 10006 [(455,p 0x54a4a0a94730a39441c820e31a3082),(1363,p 0xa94940f1ce60e1882)] [])
theorem t27101_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,0,6,0,2] [] [] t27101 = true := by
  decide +kernel
def t27100 : CertTree := (.advance 0 2 t53075)
theorem t27100_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,0,6,0,2] [] [] t27100 = true := by
  dsimp only [t27100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53075_ok]
  decide +kernel
def t27099 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27099_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,6,0,2] [7] [] t27099 = true := by
  decide +kernel
def t27098 : CertTree := (.conflictDup 4 6 8 10)
theorem t27098_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,6,0,7,2] [] [] t27098 = true := by
  decide +kernel
def t27097 : CertTree := (.branch false t53071 [(1,t53072),(3,t53073),(8,t53074)])
theorem t27097_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,6,7,0,2] [] [] t27097 = true := by
  dsimp only [t27097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53071_ok,t53072_ok,t53073_ok,t53074_ok]
  decide +kernel
def t27096 : CertTree := (.conflictDup 3 5 5 7)
theorem t27096_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,6,0,0,2] [] [] t27096 = true := by
  decide +kernel
def t27095 : CertTree := (.conflictDup 0 3 5 7)
theorem t27095_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,6,0,0,2] [] [] t27095 = true := by
  decide +kernel
def t27094 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27094_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,6,0,0,2] [7] [] t27094 = true := by
  decide +kernel
def t27093 : CertTree := (.conflictDup 3 5 8 10)
theorem t27093_ok : checkTreeNode 11 72 8 [1,0,3,5,4,0,0,6,7,2] [] [] t27093 = true := by
  decide +kernel
def t27092 : CertTree := (.dual 16 [(1,p 0x54a4a0524e448314398818c3162882),(1,p 0x54a4a0524e447314318818c3162882),(4,p 0x4a52)] [])
theorem t27092_ok : checkTreeNode 11 72 8 [1,0,3,5,4,0,7,6,0,2] [] [] t27092 = true := by
  decide +kernel
def t27091 : CertTree := (.dual 10006 [(455,p 0x54a4a0a94730a39441c820e31a3082),(1363,p 0xa94940f1ce60e1882)] [])
theorem t27091_ok : checkTreeNode 11 72 8 [1,0,3,5,4,7,0,6,0,2] [] [] t27091 = true := by
  decide +kernel
def t27090 : CertTree := (.conflictDup 0 2 2 4)
theorem t27090_ok : checkTreeNode 11 72 8 [1,7,3,5,4,0,0,6,0,2] [] [] t27090 = true := by
  decide +kernel
def t27089 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27089_ok : checkTreeNode 11 72 8 [1,0,3,5,4,0,0,6,0,2] [7] [] t27089 = true := by
  decide +kernel
def t11163 : CertTree := (.branch false t27146 [(1,t27147),(3,t27148),(5,t27149),(6,t27150)])
theorem t11163_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,5,6,2] [] [] t11163 = true := by
  dsimp only [t11163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27146_ok,t27147_ok,t27148_ok,t27149_ok,t27150_ok]
  decide +kernel
def t11162 : CertTree := (.branch false t27141 [(1,t27142),(3,t27143),(5,t27144),(8,t27145)])
theorem t11162_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,6,5,0,2] [] [] t11162 = true := by
  dsimp only [t11162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27141_ok,t27142_ok,t27143_ok,t27144_ok,t27145_ok]
  decide +kernel
def t11161 : CertTree := (.branch false t27136 [(1,t27137),(3,t27138),(6,t27139),(8,t27140)])
theorem t11161_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,0,5,0,2] [] [] t11161 = true := by
  dsimp only [t11161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27136_ok,t27137_ok,t27138_ok,t27139_ok,t27140_ok]
  decide +kernel
def t11160 : CertTree := (.branch false t27131 [(1,t27132),(5,t27133),(6,t27134),(8,t27135)])
theorem t11160_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,0,5,0,2] [] [] t11160 = true := by
  dsimp only [t11160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27131_ok,t27132_ok,t27133_ok,t27134_ok,t27135_ok]
  decide +kernel
def t11159 : CertTree := (.advance 0 2 t27130)
theorem t11159_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,0,5,0,2] [] [] t11159 = true := by
  dsimp only [t11159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27130_ok]
  decide +kernel
def t11158 : CertTree := (.dual 16 [(2,p 0x1529282a88e628d1483122082),(1,p 0x54a4a079e318a14840e1882)] [])
theorem t11158_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,5,0,2] [6] [] t11158 = true := by
  decide +kernel
def t11157 : CertTree := (.branch false t27125 [(1,t27126),(3,t27127),(5,t27128),(7,t27129)])
theorem t11157_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,5,0,6,2] [] [] t11157 = true := by
  dsimp only [t11157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27125_ok,t27126_ok,t27127_ok,t27128_ok,t27129_ok]
  decide +kernel
def t11156 : CertTree := (.branch false t27120 [(1,t27121),(3,t27122),(5,t27123),(8,t27124)])
theorem t11156_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,5,6,0,2] [] [] t11156 = true := by
  dsimp only [t11156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27120_ok,t27121_ok,t27122_ok,t27123_ok,t27124_ok]
  decide +kernel
def t11155 : CertTree := (.branch false t27115 [(1,t27116),(3,t27117),(7,t27118),(8,t27119)])
theorem t11155_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,5,0,0,2] [] [] t11155 = true := by
  dsimp only [t11155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27115_ok,t27116_ok,t27117_ok,t27118_ok,t27119_ok]
  decide +kernel
def t11154 : CertTree := (.branch false t27110 [(1,t27111),(5,t27112),(7,t27113),(8,t27114)])
theorem t11154_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,5,0,0,2] [] [] t11154 = true := by
  dsimp only [t11154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27110_ok,t27111_ok,t27112_ok,t27113_ok,t27114_ok]
  decide +kernel
def t11153 : CertTree := (.advance 0 2 t27109)
theorem t11153_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,5,0,0,2] [] [] t11153 = true := by
  dsimp only [t11153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27109_ok]
  decide +kernel
def t11152 : CertTree := (.dual 5001 [(682,p 0x1554a41c88e628d1483122082),(227,p 0x1521081e398a10840e1882)] [])
theorem t11152_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,5,0,0,2] [6] [] t11152 = true := by
  decide +kernel
def t11151 : CertTree := (.branch false t27104 [(1,t27105),(3,t27106),(6,t27107),(7,t27108)])
theorem t11151_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,0,6,2] [] [] t11151 = true := by
  dsimp only [t11151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27104_ok,t27105_ok,t27106_ok,t27107_ok,t27108_ok]
  decide +kernel
def t11150 : CertTree := (.branch false t27099 [(1,t27100),(3,t27101),(6,t27102),(8,t27103)])
theorem t11150_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,6,0,2] [] [] t11150 = true := by
  dsimp only [t11150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27099_ok,t27100_ok,t27101_ok,t27102_ok,t27103_ok]
  decide +kernel
def t11149 : CertTree := (.branch false t27094 [(1,t27095),(3,t27096),(7,t27097),(8,t27098)])
theorem t11149_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,6,0,0,2] [] [] t11149 = true := by
  dsimp only [t11149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27094_ok,t27095_ok,t27096_ok,t27097_ok,t27098_ok]
  decide +kernel
def t11148 : CertTree := (.conflictDup 2 4 4 6)
theorem t11148_ok : checkTreeNode 11 72 7 [1,0,3,6,4,5,0,0,0,2] [] [] t11148 = true := by
  decide +kernel
def t11147 : CertTree := (.conflictDup 1 3 4 6)
theorem t11147_ok : checkTreeNode 11 72 7 [1,6,3,0,4,5,0,0,0,2] [] [] t11147 = true := by
  decide +kernel
def t11146 : CertTree := (.dual 10005 [(556,p 0x1555528e614728f18831a3082),(555,p 0x5553c739839ca18840e1882),(556,p 0x2aa9e39cc14840e1882)] [])
theorem t11146_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,0,0,2] [6] [] t11146 = true := by
  decide +kernel
def t11145 : CertTree := (.conflictDup 2 4 8 10)
theorem t11145_ok : checkTreeNode 11 72 7 [1,0,3,5,4,0,0,0,6,2] [] [] t11145 = true := by
  decide +kernel
def t11144 : CertTree := (.branch false t27089 [(1,t27090),(5,t27091),(6,t27092),(8,t27093)])
theorem t11144_ok : checkTreeNode 11 72 7 [1,0,3,5,4,0,0,6,0,2] [] [] t11144 = true := by
  dsimp only [t11144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27089_ok,t27090_ok,t27091_ok,t27092_ok,t27093_ok]
  decide +kernel
def t11143 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t11143_ok : checkTreeNode 11 72 7 [1,0,3,5,4,0,6,0,0,2] [] [] t11143 = true := by
  decide +kernel
def t11142 : CertTree := (.dual 10005 [(556,p 0xaaaa94730839441c81ce31a3082),(1111,p 0x1554f1ce60e1882),(555,p 0xa4a439ce)] [])
theorem t11142_ok : checkTreeNode 11 72 7 [1,0,3,5,4,6,0,0,0,2] [] [] t11142 = true := by
  decide +kernel
def t11141 : CertTree := (.conflictDup 1 3 3 5)
theorem t11141_ok : checkTreeNode 11 72 7 [1,6,3,5,4,0,0,0,0,2] [] [] t11141 = true := by
  decide +kernel
def t11140 : CertTree := (.dual 30 [(1,p 0x15555548314398818c3162882),(2,p 0xaaaaa2398a18c4122082),(2,p 0x5553cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t11140_ok : checkTreeNode 11 72 7 [1,0,3,5,4,0,0,0,0,2] [6] [] t11140 = true := by
  decide +kernel
def t3551 : CertTree := (.branch false t11158 [(1,t11159),(3,t11160),(5,t11161),(6,t11162),(8,t11163)])
theorem t3551_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,5,0,2] [] [] t3551 = true := by
  dsimp only [t3551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11158_ok,t11159_ok,t11160_ok,t11161_ok,t11162_ok,t11163_ok]
  decide +kernel
def t3550 : CertTree := (.branch false t11152 [(1,t11153),(3,t11154),(5,t11155),(7,t11156),(8,t11157)])
theorem t3550_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,5,0,0,2] [] [] t3550 = true := by
  dsimp only [t3550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11152_ok,t11153_ok,t11154_ok,t11155_ok,t11156_ok,t11157_ok]
  decide +kernel
def t3549 : CertTree := (.branch false t11146 [(1,t11147),(3,t11148),(6,t11149),(7,t11150),(8,t11151)])
theorem t3549_ok : checkTreeNode 11 72 6 [1,0,3,0,4,5,0,0,0,2] [] [] t3549 = true := by
  dsimp only [t3549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11146_ok,t11147_ok,t11148_ok,t11149_ok,t11150_ok,t11151_ok]
  decide +kernel
def t3548 : CertTree := (.branch false t11140 [(1,t11141),(5,t11142),(6,t11143),(7,t11144),(8,t11145)])
theorem t3548_ok : checkTreeNode 11 72 6 [1,0,3,5,4,0,0,0,0,2] [] [] t3548 = true := by
  dsimp only [t3548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11140_ok,t11141_ok,t11142_ok,t11143_ok,t11144_ok,t11145_ok]
  decide +kernel
end Pure11L72
