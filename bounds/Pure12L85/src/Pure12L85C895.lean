import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207335 : CertTree := (.conflictDup 1 3 8 10)
theorem t207335_ok : checkTreeNode 12 85 15 [3,1,14,10,11,5,7,13,9,6,2] [] [] t207335 = true := by
  decide +kernel
def t207334 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207334_ok : checkTreeNode 12 85 15 [3,1,0,10,11,5,7,13,9,6,2] [14] [] t207334 = true := by
  decide +kernel
def t207333 : CertTree := (.conflictDup 2 5 7 10)
theorem t207333_ok : checkTreeNode 12 85 15 [3,1,14,9,7,5,10,13,11,6,2] [] [] t207333 = true := by
  decide +kernel
def t207332 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207332_ok : checkTreeNode 12 85 15 [3,1,0,9,7,5,10,13,11,6,2] [14] [] t207332 = true := by
  decide +kernel
def t199915 : CertTree := (.conflictDup 3 6 7 11)
theorem t199915_ok : checkTreeNode 12 85 14 [3,1,0,10,13,5,7,11,9,6,2] [] [] t199915 = true := by
  decide +kernel
def t199914 : CertTree := (.conflictDup 0 3 8 11)
theorem t199914_ok : checkTreeNode 12 85 14 [3,1,13,10,0,5,7,11,9,6,2] [] [] t199914 = true := by
  decide +kernel
def t199913 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199913_ok : checkTreeNode 12 85 14 [3,1,0,10,0,5,7,11,9,6,2] [13] [] t199913 = true := by
  decide +kernel
def t199912 : CertTree := (.branch false t207334 [(2,t207335)])
theorem t199912_ok : checkTreeNode 12 85 14 [3,1,0,10,11,5,7,13,9,6,2] [] [] t199912 = true := by
  dsimp only [t199912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207334_ok,t207335_ok]
  decide +kernel
def t199911 : CertTree := (.conflictDup 0 3 8 11)
theorem t199911_ok : checkTreeNode 12 85 14 [3,1,13,10,11,5,7,0,9,6,2] [] [] t199911 = true := by
  decide +kernel
def t199910 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199910_ok : checkTreeNode 12 85 14 [3,1,0,10,11,5,7,0,9,6,2] [13] [] t199910 = true := by
  decide +kernel
def t199909 : CertTree := (.conflictDup 3 6 7 11)
theorem t199909_ok : checkTreeNode 12 85 14 [3,1,0,13,10,5,7,9,11,6,2] [] [] t199909 = true := by
  decide +kernel
def t199908 : CertTree := (.conflictDup 0 3 8 10)
theorem t199908_ok : checkTreeNode 12 85 14 [3,1,13,0,10,5,7,9,11,6,2] [] [] t199908 = true := by
  decide +kernel
def t199907 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199907_ok : checkTreeNode 12 85 14 [3,1,0,0,10,5,7,9,11,6,2] [13] [] t199907 = true := by
  decide +kernel
def t199906 : CertTree := (.conflictDup 3 6 7 11)
theorem t199906_ok : checkTreeNode 12 85 14 [3,1,0,10,13,5,7,9,11,6,2] [] [] t199906 = true := by
  decide +kernel
def t199905 : CertTree := (.conflictDup 0 3 8 10)
theorem t199905_ok : checkTreeNode 12 85 14 [3,1,13,10,0,5,7,9,11,6,2] [] [] t199905 = true := by
  decide +kernel
def t199904 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199904_ok : checkTreeNode 12 85 14 [3,1,0,10,0,5,7,9,11,6,2] [13] [] t199904 = true := by
  decide +kernel
def t199903 : CertTree := (.conflictDup 3 5 6 8)
theorem t199903_ok : checkTreeNode 12 85 14 [3,1,0,11,9,5,7,13,10,6,2] [] [] t199903 = true := by
  decide +kernel
def t199902 : CertTree := (.conflictDup 1 3 4 6)
theorem t199902_ok : checkTreeNode 12 85 14 [3,1,13,11,9,5,7,0,10,6,2] [] [] t199902 = true := by
  decide +kernel
def t199901 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199901_ok : checkTreeNode 12 85 14 [3,1,0,11,9,5,7,0,10,6,2] [13] [] t199901 = true := by
  decide +kernel
def t199900 : CertTree := (.conflictDup 4 7 8 11)
theorem t199900_ok : checkTreeNode 12 85 14 [3,1,0,11,9,5,7,10,13,6,2] [] [] t199900 = true := by
  decide +kernel
def t199899 : CertTree := (.conflictDup 0 3 6 8)
theorem t199899_ok : checkTreeNode 12 85 14 [3,1,13,11,9,5,7,10,0,6,2] [] [] t199899 = true := by
  decide +kernel
def t199898 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199898_ok : checkTreeNode 12 85 14 [3,1,0,11,9,5,7,10,0,6,2] [13] [] t199898 = true := by
  decide +kernel
def t199897 : CertTree := (.conflictDup 4 7 8 11)
theorem t199897_ok : checkTreeNode 12 85 14 [3,1,0,10,9,5,7,11,13,6,2] [] [] t199897 = true := by
  decide +kernel
def t199896 : CertTree := (.conflictDup 2 4 5 8)
theorem t199896_ok : checkTreeNode 12 85 14 [3,1,13,10,9,5,7,11,0,6,2] [] [] t199896 = true := by
  decide +kernel
def t199895 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199895_ok : checkTreeNode 12 85 14 [3,1,0,10,9,5,7,11,0,6,2] [13] [] t199895 = true := by
  decide +kernel
def t199894 : CertTree := (.conflictDup 4 7 7 9)
theorem t199894_ok : checkTreeNode 12 85 14 [3,1,0,9,11,5,7,10,13,6,2] [] [] t199894 = true := by
  decide +kernel
def t199893 : CertTree := (.conflictDup 0 3 6 8)
theorem t199893_ok : checkTreeNode 12 85 14 [3,1,13,9,11,5,7,10,0,6,2] [] [] t199893 = true := by
  decide +kernel
def t199892 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199892_ok : checkTreeNode 12 85 14 [3,1,0,9,11,5,7,10,0,6,2] [13] [] t199892 = true := by
  decide +kernel
def t199891 : CertTree := (.conflictDup 3 5 8 10)
theorem t199891_ok : checkTreeNode 12 85 14 [3,1,0,9,10,5,7,11,13,6,2] [] [] t199891 = true := by
  decide +kernel
def t199890 : CertTree := (.conflictDup 1 4 5 8)
theorem t199890_ok : checkTreeNode 12 85 14 [3,1,13,9,10,5,7,11,0,6,2] [] [] t199890 = true := by
  decide +kernel
def t199889 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199889_ok : checkTreeNode 12 85 14 [3,1,0,9,10,5,7,11,0,6,2] [13] [] t199889 = true := by
  decide +kernel
def t199888 : CertTree := (.conflictDup 3 6 7 10)
theorem t199888_ok : checkTreeNode 12 85 14 [3,1,0,13,7,5,11,10,9,6,2] [] [] t199888 = true := by
  decide +kernel
def t199887 : CertTree := (.conflictDup 0 3 8 11)
theorem t199887_ok : checkTreeNode 12 85 14 [3,1,13,0,7,5,11,10,9,6,2] [] [] t199887 = true := by
  decide +kernel
def t199886 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199886_ok : checkTreeNode 12 85 14 [3,1,0,0,7,5,11,10,9,6,2] [13] [] t199886 = true := by
  decide +kernel
def t199885 : CertTree := (.conflictDup 4 7 7 10)
theorem t199885_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,13,10,9,6,2] [] [] t199885 = true := by
  decide +kernel
def t199884 : CertTree := (.conflictDup 0 3 8 11)
theorem t199884_ok : checkTreeNode 12 85 14 [3,1,13,11,7,5,0,10,9,6,2] [] [] t199884 = true := by
  decide +kernel
def t199883 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199883_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,0,10,9,6,2] [13] [] t199883 = true := by
  decide +kernel
def t199882 : CertTree := (.conflictDup 6 8 8 10)
theorem t199882_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,10,9,13,6,2] [] [] t199882 = true := by
  decide +kernel
def t199881 : CertTree := (.conflictDup 2 4 5 8)
theorem t199881_ok : checkTreeNode 12 85 14 [3,1,13,11,7,5,10,9,0,6,2] [] [] t199881 = true := by
  decide +kernel
def t199880 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199880_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,10,9,0,6,2] [13] [] t199880 = true := by
  decide +kernel
def t199879 : CertTree := (.conflictDup 3 6 7 9)
theorem t199879_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,11,9,13,6,2] [] [] t199879 = true := by
  decide +kernel
def t199878 : CertTree := (.conflictDup 2 4 4 7)
theorem t199878_ok : checkTreeNode 12 85 14 [3,1,13,10,7,5,11,9,0,6,2] [] [] t199878 = true := by
  decide +kernel
def t199877 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199877_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,11,9,0,6,2] [13] [] t199877 = true := by
  decide +kernel
def t199876 : CertTree := (.conflictDup 4 7 8 11)
theorem t199876_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,9,10,13,6,2] [] [] t199876 = true := by
  decide +kernel
def t199875 : CertTree := (.conflictDup 2 4 5 8)
theorem t199875_ok : checkTreeNode 12 85 14 [3,1,13,11,7,5,9,10,0,6,2] [] [] t199875 = true := by
  decide +kernel
def t199874 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199874_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,9,10,0,6,2] [13] [] t199874 = true := by
  decide +kernel
def t199873 : CertTree := (.conflictDup 4 7 8 11)
theorem t199873_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,9,11,13,6,2] [] [] t199873 = true := by
  decide +kernel
def t199872 : CertTree := (.conflictDup 1 3 5 7)
theorem t199872_ok : checkTreeNode 12 85 14 [3,1,13,10,7,5,9,11,0,6,2] [] [] t199872 = true := by
  decide +kernel
def t199871 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199871_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,9,11,0,6,2] [13] [] t199871 = true := by
  decide +kernel
def t199870 : CertTree := (.branch false t207332 [(2,t207333)])
theorem t199870_ok : checkTreeNode 12 85 14 [3,1,0,9,7,5,10,13,11,6,2] [] [] t199870 = true := by
  dsimp only [t199870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207332_ok,t207333_ok]
  decide +kernel
def t199869 : CertTree := (.conflictDup 0 3 8 10)
theorem t199869_ok : checkTreeNode 12 85 14 [3,1,13,9,7,5,10,0,11,6,2] [] [] t199869 = true := by
  decide +kernel
def t199868 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199868_ok : checkTreeNode 12 85 14 [3,1,0,9,7,5,10,0,11,6,2] [13] [] t199868 = true := by
  decide +kernel
def t199867 : CertTree := (.conflictDup 1 4 7 9)
theorem t199867_ok : checkTreeNode 12 85 14 [3,1,13,7,12,5,9,11,10,6,2] [] [] t199867 = true := by
  decide +kernel
def t199866 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199866_ok : checkTreeNode 12 85 14 [3,1,0,7,12,5,9,11,10,6,2] [13] [] t199866 = true := by
  decide +kernel
def t182725 : CertTree := (.branch false t199913 [(2,t199914),(4,t199915)])
theorem t182725_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,7,11,9,6,2] [] [] t182725 = true := by
  dsimp only [t182725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199913_ok,t199914_ok,t199915_ok]
  decide +kernel
def t182724 : CertTree := (.branch false t199910 [(2,t199911),(7,t199912)])
theorem t182724_ok : checkTreeNode 12 85 13 [3,1,0,10,11,5,7,0,9,6,2] [] [] t182724 = true := by
  dsimp only [t182724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199910_ok,t199911_ok,t199912_ok]
  decide +kernel
def t182723 : CertTree := (.branch false t199907 [(2,t199908),(3,t199909)])
theorem t182723_ok : checkTreeNode 12 85 13 [3,1,0,0,10,5,7,9,11,6,2] [] [] t182723 = true := by
  dsimp only [t182723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199907_ok,t199908_ok,t199909_ok]
  decide +kernel
def t182722 : CertTree := (.branch false t199904 [(2,t199905),(4,t199906)])
theorem t182722_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,7,9,11,6,2] [] [] t182722 = true := by
  dsimp only [t182722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199904_ok,t199905_ok,t199906_ok]
  decide +kernel
def t182721 : CertTree := (.branch false t199901 [(2,t199902),(7,t199903)])
theorem t182721_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,7,0,10,6,2] [] [] t182721 = true := by
  dsimp only [t182721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199901_ok,t199902_ok,t199903_ok]
  decide +kernel
def t182720 : CertTree := (.branch false t199898 [(2,t199899),(8,t199900)])
theorem t182720_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,7,10,0,6,2] [] [] t182720 = true := by
  dsimp only [t182720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199898_ok,t199899_ok,t199900_ok]
  decide +kernel
def t182719 : CertTree := (.branch false t199895 [(2,t199896),(8,t199897)])
theorem t182719_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,7,11,0,6,2] [] [] t182719 = true := by
  dsimp only [t182719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199895_ok,t199896_ok,t199897_ok]
  decide +kernel
def t182718 : CertTree := (.branch false t199892 [(2,t199893),(8,t199894)])
theorem t182718_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,7,10,0,6,2] [] [] t182718 = true := by
  dsimp only [t182718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199892_ok,t199893_ok,t199894_ok]
  decide +kernel
def t182717 : CertTree := (.branch false t199889 [(2,t199890),(8,t199891)])
theorem t182717_ok : checkTreeNode 12 85 13 [3,1,0,9,10,5,7,11,0,6,2] [] [] t182717 = true := by
  dsimp only [t182717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199889_ok,t199890_ok,t199891_ok]
  decide +kernel
def t182716 : CertTree := (.branch false t199886 [(2,t199887),(3,t199888)])
theorem t182716_ok : checkTreeNode 12 85 13 [3,1,0,0,7,5,11,10,9,6,2] [] [] t182716 = true := by
  dsimp only [t182716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199886_ok,t199887_ok,t199888_ok]
  decide +kernel
def t182715 : CertTree := (.branch false t199883 [(2,t199884),(6,t199885)])
theorem t182715_ok : checkTreeNode 12 85 13 [3,1,0,11,7,5,0,10,9,6,2] [] [] t182715 = true := by
  dsimp only [t182715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199883_ok,t199884_ok,t199885_ok]
  decide +kernel
def t182714 : CertTree := (.branch false t199880 [(2,t199881),(8,t199882)])
theorem t182714_ok : checkTreeNode 12 85 13 [3,1,0,11,7,5,10,9,0,6,2] [] [] t182714 = true := by
  dsimp only [t182714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199880_ok,t199881_ok,t199882_ok]
  decide +kernel
def t182713 : CertTree := (.branch false t199877 [(2,t199878),(8,t199879)])
theorem t182713_ok : checkTreeNode 12 85 13 [3,1,0,10,7,5,11,9,0,6,2] [] [] t182713 = true := by
  dsimp only [t182713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199877_ok,t199878_ok,t199879_ok]
  decide +kernel
def t182712 : CertTree := (.branch false t199874 [(2,t199875),(8,t199876)])
theorem t182712_ok : checkTreeNode 12 85 13 [3,1,0,11,7,5,9,10,0,6,2] [] [] t182712 = true := by
  dsimp only [t182712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199874_ok,t199875_ok,t199876_ok]
  decide +kernel
def t182711 : CertTree := (.branch false t199871 [(2,t199872),(8,t199873)])
theorem t182711_ok : checkTreeNode 12 85 13 [3,1,0,10,7,5,9,11,0,6,2] [] [] t182711 = true := by
  dsimp only [t182711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199871_ok,t199872_ok,t199873_ok]
  decide +kernel
def t182710 : CertTree := (.branch false t199868 [(2,t199869),(7,t199870)])
theorem t182710_ok : checkTreeNode 12 85 13 [3,1,0,9,7,5,10,0,11,6,2] [] [] t182710 = true := by
  dsimp only [t182710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199868_ok,t199869_ok,t199870_ok]
  decide +kernel
def t182709 : CertTree := (.conflictDup 4 6 8 11)
theorem t182709_ok : checkTreeNode 12 85 13 [3,1,0,7,12,5,11,10,9,6,2] [] [] t182709 = true := by
  decide +kernel
def t182708 : CertTree := (.conflictDup 2 4 7 9)
theorem t182708_ok : checkTreeNode 12 85 13 [3,1,12,7,0,5,11,10,9,6,2] [] [] t182708 = true := by
  decide +kernel
def t182707 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182707_ok : checkTreeNode 12 85 13 [3,1,0,7,0,5,11,10,9,6,2] [12] [] t182707 = true := by
  decide +kernel
def t182706 : CertTree := (.conflictDup 5 7 8 11)
theorem t182706_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,12,10,9,6,2] [] [] t182706 = true := by
  decide +kernel
def t182705 : CertTree := (.conflictDup 2 4 7 9)
theorem t182705_ok : checkTreeNode 12 85 13 [3,1,12,7,11,5,0,10,9,6,2] [] [] t182705 = true := by
  decide +kernel
def t182704 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182704_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,0,10,9,6,2] [12] [] t182704 = true := by
  decide +kernel
def t182703 : CertTree := (.conflictDup 3 5 8 10)
theorem t182703_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,10,9,12,6,2] [] [] t182703 = true := by
  decide +kernel
def t182702 : CertTree := (.conflictDup 2 4 6 8)
theorem t182702_ok : checkTreeNode 12 85 13 [3,1,12,7,11,5,10,9,0,6,2] [] [] t182702 = true := by
  decide +kernel
def t182701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182701_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,10,9,0,6,2] [12] [] t182701 = true := by
  decide +kernel
def t182700 : CertTree := (.conflictDup 6 8 8 11)
theorem t182700_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,11,9,12,6,2] [] [] t182700 = true := by
  decide +kernel
def t182699 : CertTree := (.conflictDup 1 4 6 8)
theorem t182699_ok : checkTreeNode 12 85 13 [3,1,12,7,10,5,11,9,0,6,2] [] [] t182699 = true := by
  decide +kernel
def t182698 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182698_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,11,9,0,6,2] [12] [] t182698 = true := by
  decide +kernel
def t182697 : CertTree := (.branch false t199866 [(2,t199867)])
theorem t182697_ok : checkTreeNode 12 85 13 [3,1,0,7,12,5,9,11,10,6,2] [] [] t182697 = true := by
  dsimp only [t182697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199866_ok,t199867_ok]
  decide +kernel
def t182696 : CertTree := (.conflictDup 0 3 8 10)
theorem t182696_ok : checkTreeNode 12 85 13 [3,1,12,7,0,5,9,11,10,6,2] [] [] t182696 = true := by
  decide +kernel
def t182695 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182695_ok : checkTreeNode 12 85 13 [3,1,0,7,0,5,9,11,10,6,2] [12] [] t182695 = true := by
  decide +kernel
def t182694 : CertTree := (.conflictDup 3 5 8 10)
theorem t182694_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,9,10,12,6,2] [] [] t182694 = true := by
  decide +kernel
def t182693 : CertTree := (.conflictDup 2 4 6 8)
theorem t182693_ok : checkTreeNode 12 85 13 [3,1,12,7,11,5,9,10,0,6,2] [] [] t182693 = true := by
  decide +kernel
def t182692 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182692_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,9,10,0,6,2] [12] [] t182692 = true := by
  decide +kernel
def t182691 : CertTree := (.conflictDup 6 8 8 11)
theorem t182691_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,9,11,12,6,2] [] [] t182691 = true := by
  decide +kernel
def t182690 : CertTree := (.conflictDup 1 4 6 8)
theorem t182690_ok : checkTreeNode 12 85 13 [3,1,12,7,10,5,9,11,0,6,2] [] [] t182690 = true := by
  decide +kernel
def t182689 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182689_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,9,11,0,6,2] [12] [] t182689 = true := by
  decide +kernel
def t182688 : CertTree := (.conflictDup 3 7 7 11)
theorem t182688_ok : checkTreeNode 12 85 13 [3,1,0,7,9,5,10,12,11,6,2] [] [] t182688 = true := by
  decide +kernel
def t182687 : CertTree := (.conflictDup 2 4 8 11)
theorem t182687_ok : checkTreeNode 12 85 13 [3,1,12,7,9,5,10,0,11,6,2] [] [] t182687 = true := by
  decide +kernel
def t182686 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182686_ok : checkTreeNode 12 85 13 [3,1,0,7,9,5,10,0,11,6,2] [12] [] t182686 = true := by
  decide +kernel
def t152548 : CertTree := (.advance 5 7 t182725)
theorem t152548_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,7,11,9,6,2] [] [] t152548 = true := by
  dsimp only [t152548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182725_ok]
  decide +kernel
def t152547 : CertTree := (.advance 5 7 t182724)
theorem t152547_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,7,0,9,6,2] [] [] t152547 = true := by
  dsimp only [t152547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182724_ok]
  decide +kernel
def t152546 : CertTree := (.conflictDup 0 3 8 10)
theorem t152546_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,7,0,9,6,2] [] [] t152546 = true := by
  decide +kernel
def t152545 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152545_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,7,0,9,6,2] [11] [] t152545 = true := by
  decide +kernel
def t152544 : CertTree := (.advance 5 7 t182723)
theorem t152544_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,7,9,11,6,2] [] [] t152544 = true := by
  dsimp only [t152544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182723_ok]
  decide +kernel
def t152543 : CertTree := (.conflictDup 3 5 5 8)
theorem t152543_ok : checkTreeNode 12 85 12 [3,1,0,11,10,5,7,9,0,6,2] [] [] t152543 = true := by
  decide +kernel
def t152542 : CertTree := (.conflictDup 1 3 5 7)
theorem t152542_ok : checkTreeNode 12 85 12 [3,1,11,0,10,5,7,9,0,6,2] [] [] t152542 = true := by
  decide +kernel
def t152541 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152541_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,7,9,0,6,2] [11] [] t152541 = true := by
  decide +kernel
def t152540 : CertTree := (.advance 5 7 t182722)
theorem t152540_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,7,9,11,6,2] [] [] t152540 = true := by
  dsimp only [t152540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182722_ok]
  decide +kernel
def t152539 : CertTree := (.conflictDup 4 6 6 8)
theorem t152539_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,7,9,0,6,2] [] [] t152539 = true := by
  decide +kernel
def t152538 : CertTree := (.conflictDup 2 4 5 8)
theorem t152538_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,7,9,0,6,2] [] [] t152538 = true := by
  decide +kernel
def t152537 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152537_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,7,9,0,6,2] [11] [] t152537 = true := by
  decide +kernel
def t152536 : CertTree := (.conflictDup 6 8 8 11)
theorem t152536_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,11,10,6,2] [] [] t152536 = true := by
  decide +kernel
def t152535 : CertTree := (.advance 5 7 t182721)
theorem t152535_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,7,0,10,6,2] [] [] t152535 = true := by
  dsimp only [t152535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182721_ok]
  decide +kernel
def t152534 : CertTree := (.conflictDup 1 3 5 7)
theorem t152534_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,7,0,10,6,2] [] [] t152534 = true := by
  decide +kernel
def t152533 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t152533_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,0,10,6,2] [11] [] t152533 = true := by
  decide +kernel
def t152532 : CertTree := (.conflictDup 6 8 8 10)
theorem t152532_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,10,11,6,2] [] [] t152532 = true := by
  decide +kernel
def t152531 : CertTree := (.advance 5 7 t182720)
theorem t152531_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,7,10,0,6,2] [] [] t152531 = true := by
  dsimp only [t152531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182720_ok]
  decide +kernel
def t152530 : CertTree := (.conflictDup 1 3 5 7)
theorem t152530_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,7,10,0,6,2] [] [] t152530 = true := by
  decide +kernel
def t152529 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152529_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,10,0,6,2] [11] [] t152529 = true := by
  decide +kernel
def t152528 : CertTree := (.conflictDup 3 5 8 11)
theorem t152528_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,7,0,11,6,2] [] [] t152528 = true := by
  decide +kernel
def t152527 : CertTree := (.advance 5 7 t182719)
theorem t152527_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,7,11,0,6,2] [] [] t152527 = true := by
  dsimp only [t152527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182719_ok]
  decide +kernel
def t152526 : CertTree := (.conflictDup 1 3 5 7)
theorem t152526_ok : checkTreeNode 12 85 12 [3,1,11,10,9,5,7,0,0,6,2] [] [] t152526 = true := by
  decide +kernel
def t152525 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152525_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,7,0,0,6,2] [11] [] t152525 = true := by
  decide +kernel
def t152524 : CertTree := (.conflictDup 6 8 8 11)
theorem t152524_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,11,10,6,2] [] [] t152524 = true := by
  decide +kernel
def t152523 : CertTree := (.conflictDup 4 6 8 10)
theorem t152523_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,7,0,10,6,2] [] [] t152523 = true := by
  decide +kernel
def t152522 : CertTree := (.conflictDup 1 3 5 7)
theorem t152522_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,7,0,10,6,2] [] [] t152522 = true := by
  decide +kernel
def t152521 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152521_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,0,10,6,2] [11] [] t152521 = true := by
  decide +kernel
def t152520 : CertTree := (.conflictDup 6 8 8 10)
theorem t152520_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,10,11,6,2] [] [] t152520 = true := by
  decide +kernel
def t152519 : CertTree := (.advance 5 7 t182718)
theorem t152519_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,7,10,0,6,2] [] [] t152519 = true := by
  dsimp only [t152519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182718_ok]
  decide +kernel
def t152518 : CertTree := (.conflictDup 1 3 5 7)
theorem t152518_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,7,10,0,6,2] [] [] t152518 = true := by
  decide +kernel
def t152517 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152517_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,10,0,6,2] [11] [] t152517 = true := by
  decide +kernel
def t152516 : CertTree := (.conflictDup 3 5 8 11)
theorem t152516_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,7,0,11,6,2] [] [] t152516 = true := by
  decide +kernel
def t152515 : CertTree := (.advance 5 7 t182717)
theorem t152515_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,7,11,0,6,2] [] [] t152515 = true := by
  dsimp only [t152515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182717_ok]
  decide +kernel
def t152514 : CertTree := (.conflictDup 1 3 5 7)
theorem t152514_ok : checkTreeNode 12 85 12 [3,1,11,9,10,5,7,0,0,6,2] [] [] t152514 = true := by
  decide +kernel
def t152513 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152513_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,7,0,0,6,2] [11] [] t152513 = true := by
  decide +kernel
def t152512 : CertTree := (.advance 4 6 t182716)
theorem t152512_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,11,10,9,6,2] [] [] t152512 = true := by
  dsimp only [t152512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182716_ok]
  decide +kernel
def t152511 : CertTree := (.advance 4 6 t182715)
theorem t152511_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,0,10,9,6,2] [] [] t152511 = true := by
  dsimp only [t152511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182715_ok]
  decide +kernel
def t152510 : CertTree := (.conflictDup 0 3 8 10)
theorem t152510_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,0,10,9,6,2] [] [] t152510 = true := by
  decide +kernel
def t152509 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152509_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,0,10,9,6,2] [11] [] t152509 = true := by
  decide +kernel
def t152508 : CertTree := (.conflictDup 5 7 8 10)
theorem t152508_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,11,9,10,6,2] [] [] t152508 = true := by
  decide +kernel
def t152507 : CertTree := (.conflictDup 3 5 8 11)
theorem t152507_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,0,9,10,6,2] [] [] t152507 = true := by
  decide +kernel
def t152506 : CertTree := (.conflictDup 1 3 4 6)
theorem t152506_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,0,9,10,6,2] [] [] t152506 = true := by
  decide +kernel
def t152505 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152505_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,0,9,10,6,2] [11] [] t152505 = true := by
  decide +kernel
def t152504 : CertTree := (.conflictDup 6 8 8 11)
theorem t152504_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,10,9,11,6,2] [] [] t152504 = true := by
  decide +kernel
def t152503 : CertTree := (.advance 4 6 t182714)
theorem t152503_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,10,9,0,6,2] [] [] t152503 = true := by
  dsimp only [t152503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182714_ok]
  decide +kernel
def t152502 : CertTree := (.conflictDup 0 3 5 7)
theorem t152502_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,10,9,0,6,2] [] [] t152502 = true := by
  decide +kernel
def t152501 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152501_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,10,9,0,6,2] [11] [] t152501 = true := by
  decide +kernel
def t152500 : CertTree := (.conflictDup 3 5 8 10)
theorem t152500_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,0,9,11,6,2] [] [] t152500 = true := by
  decide +kernel
def t152499 : CertTree := (.advance 4 6 t182713)
theorem t152499_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,11,9,0,6,2] [] [] t152499 = true := by
  dsimp only [t152499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182713_ok]
  decide +kernel
def t152498 : CertTree := (.conflictDup 1 3 4 6)
theorem t152498_ok : checkTreeNode 12 85 12 [3,1,11,10,7,5,0,9,0,6,2] [] [] t152498 = true := by
  decide +kernel
def t152497 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152497_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,0,9,0,6,2] [11] [] t152497 = true := by
  decide +kernel
def t152496 : CertTree := (.conflictDup 4 7 7 9)
theorem t152496_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,11,10,6,2] [] [] t152496 = true := by
  decide +kernel
def t152495 : CertTree := (.conflictDup 3 5 8 11)
theorem t152495_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,9,0,10,6,2] [] [] t152495 = true := by
  decide +kernel
def t152494 : CertTree := (.conflictDup 1 3 4 6)
theorem t152494_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,9,0,10,6,2] [] [] t152494 = true := by
  decide +kernel
def t152493 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t152493_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,0,10,6,2] [11] [] t152493 = true := by
  decide +kernel
def t152492 : CertTree := (.conflictDup 6 8 8 11)
theorem t152492_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,10,11,6,2] [] [] t152492 = true := by
  decide +kernel
def t152491 : CertTree := (.advance 4 6 t182712)
theorem t152491_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,9,10,0,6,2] [] [] t152491 = true := by
  dsimp only [t152491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182712_ok]
  decide +kernel
def t152490 : CertTree := (.conflictDup 1 3 4 6)
theorem t152490_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,9,10,0,6,2] [] [] t152490 = true := by
  decide +kernel
def t152489 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152489_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,10,0,6,2] [11] [] t152489 = true := by
  decide +kernel
def t152488 : CertTree := (.conflictDup 3 5 8 10)
theorem t152488_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,9,0,11,6,2] [] [] t152488 = true := by
  decide +kernel
def t152487 : CertTree := (.advance 4 6 t182711)
theorem t152487_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,9,11,0,6,2] [] [] t152487 = true := by
  dsimp only [t152487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182711_ok]
  decide +kernel
def t152486 : CertTree := (.conflictDup 2 4 4 7)
theorem t152486_ok : checkTreeNode 12 85 12 [3,1,11,10,7,5,9,0,0,6,2] [] [] t152486 = true := by
  decide +kernel
def t152485 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152485_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,9,0,0,6,2] [11] [] t152485 = true := by
  decide +kernel
def t152484 : CertTree := (.conflictDup 3 6 7 9)
theorem t152484_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,0,10,11,6,2] [] [] t152484 = true := by
  decide +kernel
def t152483 : CertTree := (.conflictDup 3 6 6 8)
theorem t152483_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,11,10,0,6,2] [] [] t152483 = true := by
  decide +kernel
def t152482 : CertTree := (.conflictDup 1 3 4 6)
theorem t152482_ok : checkTreeNode 12 85 12 [3,1,11,9,7,5,0,10,0,6,2] [] [] t152482 = true := by
  decide +kernel
def t152481 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152481_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,0,10,0,6,2] [11] [] t152481 = true := by
  decide +kernel
def t152480 : CertTree := (.advance 4 6 t182710)
theorem t152480_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,10,0,11,6,2] [] [] t152480 = true := by
  dsimp only [t152480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182710_ok]
  decide +kernel
def t152479 : CertTree := (.conflictDup 3 6 6 8)
theorem t152479_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,10,11,0,6,2] [] [] t152479 = true := by
  decide +kernel
def t152478 : CertTree := (.conflictDup 0 3 5 7)
theorem t152478_ok : checkTreeNode 12 85 12 [3,1,11,9,7,5,10,0,0,6,2] [] [] t152478 = true := by
  decide +kernel
def t152477 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152477_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,10,0,0,6,2] [11] [] t152477 = true := by
  decide +kernel
def t152476 : CertTree := (.branch false t182707 [(2,t182708),(4,t182709)])
theorem t152476_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,11,10,9,6,2] [] [] t152476 = true := by
  dsimp only [t152476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182707_ok,t182708_ok,t182709_ok]
  decide +kernel
def t152475 : CertTree := (.branch false t182704 [(2,t182705),(6,t182706)])
theorem t152475_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,0,10,9,6,2] [] [] t152475 = true := by
  dsimp only [t152475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182704_ok,t182705_ok,t182706_ok]
  decide +kernel
def t152474 : CertTree := (.conflictDup 0 3 8 10)
theorem t152474_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,0,10,9,6,2] [] [] t152474 = true := by
  decide +kernel
def t152473 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152473_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,0,10,9,6,2] [11] [] t152473 = true := by
  decide +kernel
def t152472 : CertTree := (.conflictDup 5 7 8 10)
theorem t152472_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,11,9,10,6,2] [] [] t152472 = true := by
  decide +kernel
def t152471 : CertTree := (.conflictDup 3 5 8 11)
theorem t152471_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,0,9,10,6,2] [] [] t152471 = true := by
  decide +kernel
def t152470 : CertTree := (.conflictDup 2 4 8 11)
theorem t152470_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,0,9,10,6,2] [] [] t152470 = true := by
  decide +kernel
def t152469 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152469_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,0,9,10,6,2] [11] [] t152469 = true := by
  decide +kernel
def t152468 : CertTree := (.conflictDup 6 8 8 11)
theorem t152468_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,10,9,11,6,2] [] [] t152468 = true := by
  decide +kernel
def t152467 : CertTree := (.branch false t182701 [(2,t182702),(8,t182703)])
theorem t152467_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,10,9,0,6,2] [] [] t152467 = true := by
  dsimp only [t152467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182701_ok,t182702_ok,t182703_ok]
  decide +kernel
def t152466 : CertTree := (.conflictDup 1 4 6 8)
theorem t152466_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,10,9,0,6,2] [] [] t152466 = true := by
  decide +kernel
def t152465 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152465_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,10,9,0,6,2] [11] [] t152465 = true := by
  decide +kernel
def t152464 : CertTree := (.conflictDup 3 5 8 10)
theorem t152464_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,0,9,11,6,2] [] [] t152464 = true := by
  decide +kernel
def t152463 : CertTree := (.branch false t182698 [(2,t182699),(8,t182700)])
theorem t152463_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,11,9,0,6,2] [] [] t152463 = true := by
  dsimp only [t152463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182698_ok,t182699_ok,t182700_ok]
  decide +kernel
def t152462 : CertTree := (.conflictDup 0 3 4 6)
theorem t152462_ok : checkTreeNode 12 85 12 [3,1,11,7,10,5,0,9,0,6,2] [] [] t152462 = true := by
  decide +kernel
def t152461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152461_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,0,9,0,6,2] [11] [] t152461 = true := by
  decide +kernel
def t152460 : CertTree := (.branch false t182695 [(2,t182696),(4,t182697)])
theorem t152460_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,11,10,6,2] [] [] t152460 = true := by
  dsimp only [t152460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182695_ok,t182696_ok,t182697_ok]
  decide +kernel
def t152459 : CertTree := (.conflictDup 3 5 8 11)
theorem t152459_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,9,0,10,6,2] [] [] t152459 = true := by
  decide +kernel
def t152458 : CertTree := (.conflictDup 2 4 8 11)
theorem t152458_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,9,0,10,6,2] [] [] t152458 = true := by
  decide +kernel
def t152457 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152457_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,0,10,6,2] [11] [] t152457 = true := by
  decide +kernel
def t152456 : CertTree := (.conflictDup 6 8 8 11)
theorem t152456_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,10,11,6,2] [] [] t152456 = true := by
  decide +kernel
def t152455 : CertTree := (.branch false t182692 [(2,t182693),(8,t182694)])
theorem t152455_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,9,10,0,6,2] [] [] t152455 = true := by
  dsimp only [t152455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182692_ok,t182693_ok,t182694_ok]
  decide +kernel
def t152454 : CertTree := (.conflictDup 1 4 6 8)
theorem t152454_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,9,10,0,6,2] [] [] t152454 = true := by
  decide +kernel
def t152453 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152453_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,10,0,6,2] [11] [] t152453 = true := by
  decide +kernel
def t152452 : CertTree := (.conflictDup 3 5 8 10)
theorem t152452_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,9,0,11,6,2] [] [] t152452 = true := by
  decide +kernel
def t152451 : CertTree := (.branch false t182689 [(2,t182690),(8,t182691)])
theorem t152451_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,9,11,0,6,2] [] [] t152451 = true := by
  dsimp only [t152451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182689_ok,t182690_ok,t182691_ok]
  decide +kernel
def t152450 : CertTree := (.conflictDup 0 3 4 6)
theorem t152450_ok : checkTreeNode 12 85 12 [3,1,11,7,10,5,9,0,0,6,2] [] [] t152450 = true := by
  decide +kernel
def t152449 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152449_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,9,0,0,6,2] [11] [] t152449 = true := by
  decide +kernel
def t152448 : CertTree := (.conflictDup 3 6 7 9)
theorem t152448_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,10,11,6,2] [] [] t152448 = true := by
  decide +kernel
def t152447 : CertTree := (.conflictDup 3 6 6 8)
theorem t152447_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,11,10,0,6,2] [] [] t152447 = true := by
  decide +kernel
def t152446 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t152446_ok : checkTreeNode 12 85 12 [3,1,11,7,9,5,0,10,0,6,2] [] [] t152446 = true := by
  decide +kernel
def t152445 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152445_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,10,0,6,2] [11] [] t152445 = true := by
  decide +kernel
def t152444 : CertTree := (.branch false t182686 [(2,t182687),(7,t182688)])
theorem t152444_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,10,0,11,6,2] [] [] t152444 = true := by
  dsimp only [t152444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182686_ok,t182687_ok,t182688_ok]
  decide +kernel
def t152443 : CertTree := (.conflictDup 3 6 6 8)
theorem t152443_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,10,11,0,6,2] [] [] t152443 = true := by
  decide +kernel
def t152442 : CertTree := (.conflictDup 0 3 5 7)
theorem t152442_ok : checkTreeNode 12 85 12 [3,1,11,7,9,5,10,0,0,6,2] [] [] t152442 = true := by
  decide +kernel
def t152441 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152441_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,10,0,0,6,2] [11] [] t152441 = true := by
  decide +kernel
def t112900 : CertTree := (.conflictDup 6 8 8 11)
theorem t112900_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,7,10,9,6,2] [] [] t112900 = true := by
  decide +kernel
def t112899 : CertTree := (.conflictDup 4 6 8 10)
theorem t112899_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,7,0,9,6,2] [] [] t112899 = true := by
  decide +kernel
def t112898 : CertTree := (.branch false t152545 [(2,t152546),(4,t152547),(7,t152548)])
theorem t112898_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,7,0,9,6,2] [] [] t112898 = true := by
  dsimp only [t112898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152545_ok,t152546_ok,t152547_ok,t152548_ok]
  decide +kernel
def t112897 : CertTree := (.dual 2 [(1,p 0x44841c6922106)] [])
theorem t112897_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,7,0,9,6,2] [] [] t112897 = true := by
  decide +kernel
def t112896 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t112896_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,7,0,9,6,2] [10] [] t112896 = true := by
  decide +kernel
def t112895 : CertTree := (.conflictDup 6 8 8 10)
theorem t112895_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,7,9,10,6,2] [] [] t112895 = true := by
  decide +kernel
def t112894 : CertTree := (.branch false t152541 [(2,t152542),(3,t152543),(8,t152544)])
theorem t112894_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,7,9,0,6,2] [] [] t112894 = true := by
  dsimp only [t112894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152541_ok,t152542_ok,t152543_ok,t152544_ok]
  decide +kernel
def t112893 : CertTree := (.branch false t152537 [(2,t152538),(4,t152539),(8,t152540)])
theorem t112893_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,7,9,0,6,2] [] [] t112893 = true := by
  dsimp only [t112893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152537_ok,t152538_ok,t152539_ok,t152540_ok]
  decide +kernel
def t112892 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t112892_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,7,9,0,6,2] [] [] t112892 = true := by
  decide +kernel
def t112891 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t112891_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,7,9,0,6,2] [10] [] t112891 = true := by
  decide +kernel
def t112890 : CertTree := (.branch false t152533 [(2,t152534),(3,t152535),(7,t152536)])
theorem t112890_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,7,0,10,6,2] [] [] t112890 = true := by
  dsimp only [t112890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152533_ok,t152534_ok,t152535_ok,t152536_ok]
  decide +kernel
def t112889 : CertTree := (.branch false t152529 [(2,t152530),(3,t152531),(8,t152532)])
theorem t112889_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,7,10,0,6,2] [] [] t112889 = true := by
  dsimp only [t112889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152529_ok,t152530_ok,t152531_ok,t152532_ok]
  decide +kernel
def t112888 : CertTree := (.branch false t152525 [(2,t152526),(7,t152527),(8,t152528)])
theorem t112888_ok : checkTreeNode 12 85 11 [3,1,0,10,9,5,7,0,0,6,2] [] [] t112888 = true := by
  dsimp only [t112888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152525_ok,t152526_ok,t152527_ok,t152528_ok]
  decide +kernel
def t112887 : CertTree := (.conflictDup 0 3 4 6)
theorem t112887_ok : checkTreeNode 12 85 11 [3,1,10,0,9,5,7,0,0,6,2] [] [] t112887 = true := by
  decide +kernel
def t112886 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112886_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,7,0,0,6,2] [10] [] t112886 = true := by
  decide +kernel
def t112885 : CertTree := (.branch false t152521 [(2,t152522),(4,t152523),(7,t152524)])
theorem t112885_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,0,10,6,2] [] [] t112885 = true := by
  dsimp only [t112885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152521_ok,t152522_ok,t152523_ok,t152524_ok]
  decide +kernel
def t112884 : CertTree := (.branch false t152517 [(2,t152518),(4,t152519),(8,t152520)])
theorem t112884_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,10,0,6,2] [] [] t112884 = true := by
  dsimp only [t112884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152517_ok,t152518_ok,t152519_ok,t152520_ok]
  decide +kernel
def t112883 : CertTree := (.branch false t152513 [(2,t152514),(7,t152515),(8,t152516)])
theorem t112883_ok : checkTreeNode 12 85 11 [3,1,0,9,10,5,7,0,0,6,2] [] [] t112883 = true := by
  dsimp only [t112883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152513_ok,t152514_ok,t152515_ok,t152516_ok]
  decide +kernel
def t112882 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t112882_ok : checkTreeNode 12 85 11 [3,1,10,9,0,5,7,0,0,6,2] [] [] t112882 = true := by
  decide +kernel
def t112881 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112881_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,0,0,6,2] [10] [] t112881 = true := by
  decide +kernel
def t112880 : CertTree := (.branch false t152509 [(2,t152510),(3,t152511),(6,t152512)])
theorem t112880_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,10,9,6,2] [] [] t112880 = true := by
  dsimp only [t112880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152509_ok,t152510_ok,t152511_ok,t152512_ok]
  decide +kernel
def t112879 : CertTree := (.conflictDup 5 7 8 10)
theorem t112879_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,10,0,9,6,2] [] [] t112879 = true := by
  decide +kernel
def t112878 : CertTree := (.conflictDup 3 5 8 11)
theorem t112878_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,0,0,9,6,2] [] [] t112878 = true := by
  decide +kernel
def t112877 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t112877_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,0,0,9,6,2] [] [] t112877 = true := by
  decide +kernel
def t112876 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t112876_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,0,9,6,2] [10] [] t112876 = true := by
  decide +kernel
def t112875 : CertTree := (.branch false t152505 [(2,t152506),(3,t152507),(6,t152508)])
theorem t112875_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,9,10,6,2] [] [] t112875 = true := by
  dsimp only [t112875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152505_ok,t152506_ok,t152507_ok,t152508_ok]
  decide +kernel
def t112874 : CertTree := (.branch false t152501 [(2,t152502),(3,t152503),(8,t152504)])
theorem t112874_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,10,9,0,6,2] [] [] t112874 = true := by
  dsimp only [t112874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152501_ok,t152502_ok,t152503_ok,t152504_ok]
  decide +kernel
def t112873 : CertTree := (.branch false t152497 [(2,t152498),(6,t152499),(8,t152500)])
theorem t112873_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,0,9,0,6,2] [] [] t112873 = true := by
  dsimp only [t112873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152497_ok,t152498_ok,t152499_ok,t152500_ok]
  decide +kernel
def t112872 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t112872_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,0,9,0,6,2] [] [] t112872 = true := by
  decide +kernel
def t112871 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112871_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,9,0,6,2] [10] [] t112871 = true := by
  decide +kernel
def t112870 : CertTree := (.branch false t152493 [(2,t152494),(3,t152495),(7,t152496)])
theorem t112870_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,9,0,10,6,2] [] [] t112870 = true := by
  dsimp only [t112870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152493_ok,t152494_ok,t152495_ok,t152496_ok]
  decide +kernel
def t112869 : CertTree := (.branch false t152489 [(2,t152490),(3,t152491),(8,t152492)])
theorem t112869_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,9,10,0,6,2] [] [] t112869 = true := by
  dsimp only [t112869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152489_ok,t152490_ok,t152491_ok,t152492_ok]
  decide +kernel
def t112868 : CertTree := (.branch false t152485 [(2,t152486),(7,t152487),(8,t152488)])
theorem t112868_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,9,0,0,6,2] [] [] t112868 = true := by
  dsimp only [t112868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152485_ok,t152486_ok,t152487_ok,t152488_ok]
  decide +kernel
def t112867 : CertTree := (.conflictDup 0 3 5 7)
theorem t112867_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,9,0,0,6,2] [] [] t112867 = true := by
  decide +kernel
def t112866 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112866_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,9,0,0,6,2] [10] [] t112866 = true := by
  decide +kernel
def t112865 : CertTree := (.conflictDup 3 5 8 10)
theorem t112865_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,0,10,6,2] [] [] t112865 = true := by
  decide +kernel
def t112864 : CertTree := (.branch false t152481 [(2,t152482),(6,t152483),(8,t152484)])
theorem t112864_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,10,0,6,2] [] [] t112864 = true := by
  dsimp only [t112864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152481_ok,t152482_ok,t152483_ok,t152484_ok]
  decide +kernel
def t112863 : CertTree := (.branch false t152477 [(2,t152478),(7,t152479),(8,t152480)])
theorem t112863_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,10,0,0,6,2] [] [] t112863 = true := by
  dsimp only [t112863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152477_ok,t152478_ok,t152479_ok,t152480_ok]
  decide +kernel
def t112862 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t112862_ok : checkTreeNode 12 85 11 [3,1,10,9,7,5,0,0,0,6,2] [] [] t112862 = true := by
  decide +kernel
def t112861 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112861_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,0,0,6,2] [10] [] t112861 = true := by
  decide +kernel
def t112860 : CertTree := (.branch false t152473 [(2,t152474),(4,t152475),(6,t152476)])
theorem t112860_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,10,9,6,2] [] [] t112860 = true := by
  dsimp only [t112860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152473_ok,t152474_ok,t152475_ok,t152476_ok]
  decide +kernel
def t112859 : CertTree := (.conflictDup 5 7 8 10)
theorem t112859_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,10,0,9,6,2] [] [] t112859 = true := by
  decide +kernel
def t112858 : CertTree := (.conflictDup 3 5 8 11)
theorem t112858_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,0,0,9,6,2] [] [] t112858 = true := by
  decide +kernel
def t112857 : CertTree := (.conflictDup 2 4 8 11)
theorem t112857_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,0,0,9,6,2] [] [] t112857 = true := by
  decide +kernel
def t112856 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t112856_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,0,9,6,2] [10] [] t112856 = true := by
  decide +kernel
def t112855 : CertTree := (.branch false t152469 [(2,t152470),(4,t152471),(6,t152472)])
theorem t112855_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,9,10,6,2] [] [] t112855 = true := by
  dsimp only [t112855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152469_ok,t152470_ok,t152471_ok,t152472_ok]
  decide +kernel
def t112854 : CertTree := (.branch false t152465 [(2,t152466),(4,t152467),(8,t152468)])
theorem t112854_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,10,9,0,6,2] [] [] t112854 = true := by
  dsimp only [t112854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152465_ok,t152466_ok,t152467_ok,t152468_ok]
  decide +kernel
def t112853 : CertTree := (.branch false t152461 [(2,t152462),(6,t152463),(8,t152464)])
theorem t112853_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,0,9,0,6,2] [] [] t112853 = true := by
  dsimp only [t112853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152461_ok,t152462_ok,t152463_ok,t152464_ok]
  decide +kernel
def t112852 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t112852_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,0,9,0,6,2] [] [] t112852 = true := by
  decide +kernel
def t112851 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112851_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,9,0,6,2] [10] [] t112851 = true := by
  decide +kernel
def t112850 : CertTree := (.branch false t152457 [(2,t152458),(4,t152459),(7,t152460)])
theorem t112850_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,9,0,10,6,2] [] [] t112850 = true := by
  dsimp only [t112850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152457_ok,t152458_ok,t152459_ok,t152460_ok]
  decide +kernel
def t112849 : CertTree := (.branch false t152453 [(2,t152454),(4,t152455),(8,t152456)])
theorem t112849_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,9,10,0,6,2] [] [] t112849 = true := by
  dsimp only [t112849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152453_ok,t152454_ok,t152455_ok,t152456_ok]
  decide +kernel
def t112848 : CertTree := (.branch false t152449 [(2,t152450),(7,t152451),(8,t152452)])
theorem t112848_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,9,0,0,6,2] [] [] t112848 = true := by
  dsimp only [t112848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152449_ok,t152450_ok,t152451_ok,t152452_ok]
  decide +kernel
def t112847 : CertTree := (.conflictDup 0 3 5 7)
theorem t112847_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,9,0,0,6,2] [] [] t112847 = true := by
  decide +kernel
def t112846 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112846_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,9,0,0,6,2] [10] [] t112846 = true := by
  decide +kernel
def t112845 : CertTree := (.conflictDup 3 5 8 10)
theorem t112845_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,0,0,10,6,2] [] [] t112845 = true := by
  decide +kernel
def t112844 : CertTree := (.branch false t152445 [(2,t152446),(6,t152447),(8,t152448)])
theorem t112844_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,0,10,0,6,2] [] [] t112844 = true := by
  dsimp only [t112844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152445_ok,t152446_ok,t152447_ok,t152448_ok]
  decide +kernel
def t112843 : CertTree := (.branch false t152441 [(2,t152442),(7,t152443),(8,t152444)])
theorem t112843_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,10,0,0,6,2] [] [] t112843 = true := by
  dsimp only [t112843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152441_ok,t152442_ok,t152443_ok,t152444_ok]
  decide +kernel
def t112842 : CertTree := (.conflictDup 0 3 4 6)
theorem t112842_ok : checkTreeNode 12 85 11 [3,1,10,7,9,5,0,0,0,6,2] [] [] t112842 = true := by
  decide +kernel
def t112841 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112841_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,0,0,0,6,2] [10] [] t112841 = true := by
  decide +kernel
def t74211 : CertTree := (.branch false t112896 [(2,t112897),(3,t112898),(4,t112899),(7,t112900)])
theorem t74211_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,0,9,6,2] [] [] t74211 = true := by
  dsimp only [t74211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112896_ok,t112897_ok,t112898_ok,t112899_ok,t112900_ok]
  decide +kernel
def t74210 : CertTree := (.branch false t112891 [(2,t112892),(3,t112893),(4,t112894),(8,t112895)])
theorem t74210_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,9,0,6,2] [] [] t74210 = true := by
  dsimp only [t74210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112891_ok,t112892_ok,t112893_ok,t112894_ok,t112895_ok]
  decide +kernel
def t74209 : CertTree := (.branch false t112886 [(2,t112887),(3,t112888),(7,t112889),(8,t112890)])
theorem t74209_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,7,0,0,6,2] [] [] t74209 = true := by
  dsimp only [t74209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112886_ok,t112887_ok,t112888_ok,t112889_ok,t112890_ok]
  decide +kernel
def t74208 : CertTree := (.branch false t112881 [(2,t112882),(4,t112883),(7,t112884),(8,t112885)])
theorem t74208_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,7,0,0,6,2] [] [] t74208 = true := by
  dsimp only [t74208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112881_ok,t112882_ok,t112883_ok,t112884_ok,t112885_ok]
  decide +kernel
def t74207 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t74207_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,7,0,0,6,2] [] [] t74207 = true := by
  decide +kernel
def t74206 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t74206_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,0,0,6,2] [9] [] t74206 = true := by
  decide +kernel
def t74205 : CertTree := (.branch false t112876 [(2,t112877),(3,t112878),(6,t112879),(7,t112880)])
theorem t74205_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,0,9,6,2] [] [] t74205 = true := by
  dsimp only [t74205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112876_ok,t112877_ok,t112878_ok,t112879_ok,t112880_ok]
  decide +kernel
def t74204 : CertTree := (.branch false t112871 [(2,t112872),(3,t112873),(6,t112874),(8,t112875)])
theorem t74204_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,9,0,6,2] [] [] t74204 = true := by
  dsimp only [t74204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112871_ok,t112872_ok,t112873_ok,t112874_ok,t112875_ok]
  decide +kernel
def t74203 : CertTree := (.branch false t112866 [(2,t112867),(3,t112868),(7,t112869),(8,t112870)])
theorem t74203_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,9,0,0,6,2] [] [] t74203 = true := by
  dsimp only [t74203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112866_ok,t112867_ok,t112868_ok,t112869_ok,t112870_ok]
  decide +kernel
def t74202 : CertTree := (.branch false t112861 [(2,t112862),(6,t112863),(7,t112864),(8,t112865)])
theorem t74202_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,0,0,0,6,2] [] [] t74202 = true := by
  dsimp only [t74202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112861_ok,t112862_ok,t112863_ok,t112864_ok,t112865_ok]
  decide +kernel
def t74201 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t74201_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,0,0,0,6,2] [] [] t74201 = true := by
  decide +kernel
def t74200 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t74200_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,0,0,6,2] [9] [] t74200 = true := by
  decide +kernel
def t74199 : CertTree := (.branch false t112856 [(2,t112857),(4,t112858),(6,t112859),(7,t112860)])
theorem t74199_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,0,9,6,2] [] [] t74199 = true := by
  dsimp only [t74199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112856_ok,t112857_ok,t112858_ok,t112859_ok,t112860_ok]
  decide +kernel
def t74198 : CertTree := (.branch false t112851 [(2,t112852),(4,t112853),(6,t112854),(8,t112855)])
theorem t74198_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,9,0,6,2] [] [] t74198 = true := by
  dsimp only [t74198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112851_ok,t112852_ok,t112853_ok,t112854_ok,t112855_ok]
  decide +kernel
def t74197 : CertTree := (.branch false t112846 [(2,t112847),(4,t112848),(7,t112849),(8,t112850)])
theorem t74197_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,9,0,0,6,2] [] [] t74197 = true := by
  dsimp only [t74197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112846_ok,t112847_ok,t112848_ok,t112849_ok,t112850_ok]
  decide +kernel
def t74196 : CertTree := (.branch false t112841 [(2,t112842),(6,t112843),(7,t112844),(8,t112845)])
theorem t74196_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,0,0,0,6,2] [] [] t74196 = true := by
  dsimp only [t74196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112841_ok,t112842_ok,t112843_ok,t112844_ok,t112845_ok]
  decide +kernel
def t74195 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t74195_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,0,0,0,6,2] [] [] t74195 = true := by
  decide +kernel
def t74194 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t74194_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,0,0,6,2] [9] [] t74194 = true := by
  decide +kernel
def t39955 : CertTree := (.branch false t74206 [(2,t74207),(3,t74208),(4,t74209),(7,t74210),(8,t74211)])
theorem t39955_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,0,0,6,2] [] [] t39955 = true := by
  dsimp only [t39955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74206_ok,t74207_ok,t74208_ok,t74209_ok,t74210_ok,t74211_ok]
  decide +kernel
def t39954 : CertTree := (.branch false t74200 [(2,t74201),(3,t74202),(6,t74203),(7,t74204),(8,t74205)])
theorem t39954_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,0,0,6,2] [] [] t39954 = true := by
  dsimp only [t39954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74200_ok,t74201_ok,t74202_ok,t74203_ok,t74204_ok,t74205_ok]
  decide +kernel
def t39953 : CertTree := (.branch false t74194 [(2,t74195),(4,t74196),(6,t74197),(7,t74198),(8,t74199)])
theorem t39953_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,0,0,6,2] [] [] t39953 = true := by
  dsimp only [t39953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74194_ok,t74195_ok,t74196_ok,t74197_ok,t74198_ok,t74199_ok]
  decide +kernel
def t19732 : CertTree := (.advance 9 11 t39955)
theorem t19732_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,7,0,0,6,2] [] [] t19732 = true := by
  dsimp only [t19732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39955_ok]
  decide +kernel
def t19731 : CertTree := (.advance 9 11 t39954)
theorem t19731_ok : checkTreeNode 12 85 8 [3,1,0,0,7,5,0,0,0,6,2] [] [] t19731 = true := by
  dsimp only [t19731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39954_ok]
  decide +kernel
def t19730 : CertTree := (.advance 9 11 t39953)
theorem t19730_ok : checkTreeNode 12 85 8 [3,1,0,7,0,5,0,0,0,6,2] [] [] t19730 = true := by
  dsimp only [t19730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39953_ok]
  decide +kernel
end Pure12L85
