import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211150 : CertTree := (.conflictDup 1 4 8 11)
theorem t211150_ok : checkTreeNode 12 85 19 [1,8,5,11,10,7,12,3,18,2,4] [] [] t211150 = true := by
  decide +kernel
def t211149 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211149_ok : checkTreeNode 12 85 19 [1,8,5,11,10,7,12,3,0,2,4] [18] [] t211149 = true := by
  decide +kernel
def t210974 : CertTree := (.branch false t211149 [(8,t211150)])
theorem t210974_ok : checkTreeNode 12 85 18 [1,8,5,11,10,7,12,3,0,2,4] [] [] t210974 = true := by
  dsimp only [t210974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211149_ok,t211150_ok]
  decide +kernel
def t210394 : CertTree := (.advance 4 6 t210974)
theorem t210394_ok : checkTreeNode 12 85 17 [1,8,5,11,10,7,12,3,0,2,4] [] [] t210394 = true := by
  dsimp only [t210394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210974_ok]
  decide +kernel
def t208824 : CertTree := (.advance 2 4 t210394)
theorem t208824_ok : checkTreeNode 12 85 16 [1,8,5,11,10,7,12,3,0,2,4] [] [] t208824 = true := by
  dsimp only [t208824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210394_ok]
  decide +kernel
def t208823 : CertTree := (.conflictDup 5 7 7 10)
theorem t208823_ok : checkTreeNode 12 85 16 [1,7,5,0,10,9,11,3,15,2,4] [] [] t208823 = true := by
  decide +kernel
def t208822 : CertTree := (.conflictDup 2 4 5 7)
theorem t208822_ok : checkTreeNode 12 85 16 [1,7,5,15,10,9,11,3,0,2,4] [] [] t208822 = true := by
  decide +kernel
def t208821 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208821_ok : checkTreeNode 12 85 16 [1,7,5,0,10,9,11,3,0,2,4] [15] [] t208821 = true := by
  decide +kernel
def t208820 : CertTree := (.conflictDup 5 7 8 11)
theorem t208820_ok : checkTreeNode 12 85 16 [1,7,5,0,9,10,11,3,15,2,4] [] [] t208820 = true := by
  decide +kernel
def t208819 : CertTree := (.conflictDup 3 5 5 8)
theorem t208819_ok : checkTreeNode 12 85 16 [1,7,5,15,9,10,11,3,0,2,4] [] [] t208819 = true := by
  decide +kernel
def t208818 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208818_ok : checkTreeNode 12 85 16 [1,7,5,0,9,10,11,3,0,2,4] [15] [] t208818 = true := by
  decide +kernel
def t203486 : CertTree := (.advance 6 8 t208824)
theorem t203486_ok : checkTreeNode 12 85 15 [1,8,5,11,10,7,12,3,0,2,4] [] [] t203486 = true := by
  dsimp only [t203486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208824_ok]
  decide +kernel
def t203485 : CertTree := (.branch false t208821 [(3,t208822),(8,t208823)])
theorem t203485_ok : checkTreeNode 12 85 15 [1,7,5,0,10,9,11,3,0,2,4] [] [] t203485 = true := by
  dsimp only [t203485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208821_ok,t208822_ok,t208823_ok]
  decide +kernel
def t203484 : CertTree := (.branch false t208818 [(3,t208819),(8,t208820)])
theorem t203484_ok : checkTreeNode 12 85 15 [1,7,5,0,9,10,11,3,0,2,4] [] [] t203484 = true := by
  dsimp only [t203484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208818_ok,t208819_ok,t208820_ok]
  decide +kernel
def t190906 : CertTree := (.conflictDup 5 7 8 10)
theorem t190906_ok : checkTreeNode 12 85 14 [1,11,5,9,0,8,7,3,13,2,4] [] [] t190906 = true := by
  decide +kernel
def t190905 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c)] [])
theorem t190905_ok : checkTreeNode 12 85 14 [1,11,5,9,13,8,7,3,0,2,4] [] [] t190905 = true := by
  decide +kernel
def t190904 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190904_ok : checkTreeNode 12 85 14 [1,11,5,9,0,8,7,3,0,2,4] [13] [] t190904 = true := by
  decide +kernel
def t190903 : CertTree := (.advance 0 3 t203486)
theorem t190903_ok : checkTreeNode 12 85 14 [1,8,5,11,10,7,12,3,0,2,4] [] [] t190903 = true := by
  dsimp only [t190903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203486_ok]
  decide +kernel
def t190902 : CertTree := (.conflictDup 4 6 8 11)
theorem t190902_ok : checkTreeNode 12 85 14 [1,9,5,0,7,12,8,3,13,2,4] [] [] t190902 = true := by
  decide +kernel
def t190901 : CertTree := (.conflictDup 3 5 5 7)
theorem t190901_ok : checkTreeNode 12 85 14 [1,9,5,13,7,12,8,3,0,2,4] [] [] t190901 = true := by
  decide +kernel
def t190900 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190900_ok : checkTreeNode 12 85 14 [1,9,5,0,7,12,8,3,0,2,4] [13] [] t190900 = true := by
  decide +kernel
def t190899 : CertTree := (.advance 6 8 t203485)
theorem t190899_ok : checkTreeNode 12 85 14 [1,7,5,0,10,9,11,3,0,2,4] [] [] t190899 = true := by
  dsimp only [t190899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203485_ok]
  decide +kernel
def t190898 : CertTree := (.advance 6 8 t203484)
theorem t190898_ok : checkTreeNode 12 85 14 [1,7,5,0,9,10,11,3,0,2,4] [] [] t190898 = true := by
  dsimp only [t190898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203484_ok]
  decide +kernel
def t165934 : CertTree := (.branch false t190904 [(4,t190905),(8,t190906)])
theorem t165934_ok : checkTreeNode 12 85 13 [1,11,5,9,0,8,7,3,0,2,4] [] [] t165934 = true := by
  dsimp only [t165934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190904_ok,t190905_ok,t190906_ok]
  decide +kernel
def t165933 : CertTree := (.conflictDup 0 3 8 10)
theorem t165933_ok : checkTreeNode 12 85 13 [1,8,5,11,10,7,0,3,12,2,4] [] [] t165933 = true := by
  decide +kernel
def t165932 : CertTree := (.advance 1 3 t190903)
theorem t165932_ok : checkTreeNode 12 85 13 [1,8,5,11,10,7,12,3,0,2,4] [] [] t165932 = true := by
  dsimp only [t165932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190903_ok]
  decide +kernel
def t165931 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165931_ok : checkTreeNode 12 85 13 [1,8,5,11,10,7,0,3,0,2,4] [12] [] t165931 = true := by
  decide +kernel
def t165930 : CertTree := (.conflictDup 4 6 8 11)
theorem t165930_ok : checkTreeNode 12 85 13 [1,8,5,10,11,7,0,3,12,2,4] [] [] t165930 = true := by
  decide +kernel
def t165929 : CertTree := (.conflictDup 2 4 6 8)
theorem t165929_ok : checkTreeNode 12 85 13 [1,8,5,10,11,7,12,3,0,2,4] [] [] t165929 = true := by
  decide +kernel
def t165928 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165928_ok : checkTreeNode 12 85 13 [1,8,5,10,11,7,0,3,0,2,4] [12] [] t165928 = true := by
  decide +kernel
def t165927 : CertTree := (.conflictDup 1 3 8 10)
theorem t165927_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,8,3,12,2,4] [] [] t165927 = true := by
  decide +kernel
def t165926 : CertTree := (.branch false t190900 [(3,t190901),(8,t190902)])
theorem t165926_ok : checkTreeNode 12 85 13 [1,9,5,0,7,12,8,3,0,2,4] [] [] t165926 = true := by
  dsimp only [t165926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190900_ok,t190901_ok,t190902_ok]
  decide +kernel
def t165925 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t165925_ok : checkTreeNode 12 85 13 [1,9,5,12,7,0,8,3,0,2,4] [] [] t165925 = true := by
  decide +kernel
def t165924 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165924_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,8,3,0,2,4] [12] [] t165924 = true := by
  decide +kernel
def t165923 : CertTree := (.advance 0 3 t190899)
theorem t165923_ok : checkTreeNode 12 85 13 [1,7,5,0,10,9,11,3,0,2,4] [] [] t165923 = true := by
  dsimp only [t165923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190899_ok]
  decide +kernel
def t165922 : CertTree := (.advance 0 3 t190898)
theorem t165922_ok : checkTreeNode 12 85 13 [1,7,5,0,9,10,11,3,0,2,4] [] [] t165922 = true := by
  dsimp only [t165922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190898_ok]
  decide +kernel
def t129650 : CertTree := (.conflictDup 4 6 8 11)
theorem t129650_ok : checkTreeNode 12 85 12 [1,0,5,0,9,8,7,3,11,2,4] [] [] t129650 = true := by
  decide +kernel
def t129649 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t129649_ok : checkTreeNode 12 85 12 [1,0,5,11,9,8,7,3,0,2,4] [] [] t129649 = true := by
  decide +kernel
def t129648 : CertTree := (.conflictDup 0 3 4 6)
theorem t129648_ok : checkTreeNode 12 85 12 [1,11,5,0,9,8,7,3,0,2,4] [] [] t129648 = true := by
  decide +kernel
def t129647 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t129647_ok : checkTreeNode 12 85 12 [1,0,5,0,9,8,7,3,0,2,4] [11] [] t129647 = true := by
  decide +kernel
def t129646 : CertTree := (.conflictDup 2 4 7 9)
theorem t129646_ok : checkTreeNode 12 85 12 [1,0,5,9,0,8,7,3,11,2,4] [] [] t129646 = true := by
  decide +kernel
def t129645 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t129645_ok : checkTreeNode 12 85 12 [1,0,5,9,11,8,7,3,0,2,4] [] [] t129645 = true := by
  decide +kernel
def t129644 : CertTree := (.advance 0 2 t165934)
theorem t129644_ok : checkTreeNode 12 85 12 [1,11,5,9,0,8,7,3,0,2,4] [] [] t129644 = true := by
  dsimp only [t129644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165934_ok]
  decide +kernel
def t129643 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129643_ok : checkTreeNode 12 85 12 [1,0,5,9,0,8,7,3,0,2,4] [11] [] t129643 = true := by
  decide +kernel
def t129642 : CertTree := (.conflictDup 4 6 8 11)
theorem t129642_ok : checkTreeNode 12 85 12 [1,0,5,0,8,9,7,3,11,2,4] [] [] t129642 = true := by
  decide +kernel
def t129641 : CertTree := (.conflictDup 3 5 5 8)
theorem t129641_ok : checkTreeNode 12 85 12 [1,0,5,11,8,9,7,3,0,2,4] [] [] t129641 = true := by
  decide +kernel
def t129640 : CertTree := (.conflictDup 1 3 5 7)
theorem t129640_ok : checkTreeNode 12 85 12 [1,11,5,0,8,9,7,3,0,2,4] [] [] t129640 = true := by
  decide +kernel
def t129639 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t129639_ok : checkTreeNode 12 85 12 [1,0,5,0,8,9,7,3,0,2,4] [11] [] t129639 = true := by
  decide +kernel
def t129638 : CertTree := (.conflictDup 2 4 8 10)
theorem t129638_ok : checkTreeNode 12 85 12 [1,0,5,8,0,9,7,3,11,2,4] [] [] t129638 = true := by
  decide +kernel
def t129637 : CertTree := (.conflictDup 3 5 5 8)
theorem t129637_ok : checkTreeNode 12 85 12 [1,0,5,8,11,9,7,3,0,2,4] [] [] t129637 = true := by
  decide +kernel
def t129636 : CertTree := (.conflictDup 1 3 5 7)
theorem t129636_ok : checkTreeNode 12 85 12 [1,11,5,8,0,9,7,3,0,2,4] [] [] t129636 = true := by
  decide +kernel
def t129635 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129635_ok : checkTreeNode 12 85 12 [1,0,5,8,0,9,7,3,0,2,4] [11] [] t129635 = true := by
  decide +kernel
def t129634 : CertTree := (.conflictDup 4 6 8 11)
theorem t129634_ok : checkTreeNode 12 85 12 [1,8,5,0,10,7,0,3,11,2,4] [] [] t129634 = true := by
  decide +kernel
def t129633 : CertTree := (.conflictDup 0 3 6 8)
theorem t129633_ok : checkTreeNode 12 85 12 [1,8,5,0,10,7,11,3,0,2,4] [] [] t129633 = true := by
  decide +kernel
def t129632 : CertTree := (.branch false t165931 [(6,t165932),(8,t165933)])
theorem t129632_ok : checkTreeNode 12 85 12 [1,8,5,11,10,7,0,3,0,2,4] [] [] t129632 = true := by
  dsimp only [t129632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165931_ok,t165932_ok,t165933_ok]
  decide +kernel
def t129631 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129631_ok : checkTreeNode 12 85 12 [1,8,5,0,10,7,0,3,0,2,4] [11] [] t129631 = true := by
  decide +kernel
def t129630 : CertTree := (.conflictDup 1 3 8 10)
theorem t129630_ok : checkTreeNode 12 85 12 [1,8,5,10,0,7,0,3,11,2,4] [] [] t129630 = true := by
  decide +kernel
def t129629 : CertTree := (.conflictDup 0 3 6 8)
theorem t129629_ok : checkTreeNode 12 85 12 [1,8,5,10,0,7,11,3,0,2,4] [] [] t129629 = true := by
  decide +kernel
def t129628 : CertTree := (.branch false t165928 [(6,t165929),(8,t165930)])
theorem t129628_ok : checkTreeNode 12 85 12 [1,8,5,10,11,7,0,3,0,2,4] [] [] t129628 = true := by
  dsimp only [t129628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165928_ok,t165929_ok,t165930_ok]
  decide +kernel
def t129627 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129627_ok : checkTreeNode 12 85 12 [1,8,5,10,0,7,0,3,0,2,4] [11] [] t129627 = true := by
  decide +kernel
def t129626 : CertTree := (.branch false t165924 [(3,t165925),(5,t165926),(8,t165927)])
theorem t129626_ok : checkTreeNode 12 85 12 [1,9,5,0,7,0,8,3,0,2,4] [] [] t129626 = true := by
  dsimp only [t129626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165924_ok,t165925_ok,t165926_ok,t165927_ok]
  decide +kernel
def t129625 : CertTree := (.conflictDup 4 6 8 11)
theorem t129625_ok : checkTreeNode 12 85 12 [1,8,5,0,7,10,0,3,11,2,4] [] [] t129625 = true := by
  decide +kernel
def t129624 : CertTree := (.conflictDup 0 3 6 8)
theorem t129624_ok : checkTreeNode 12 85 12 [1,8,5,0,7,10,11,3,0,2,4] [] [] t129624 = true := by
  decide +kernel
def t129623 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129623_ok : checkTreeNode 12 85 12 [1,8,5,11,7,10,0,3,0,2,4] [] [] t129623 = true := by
  decide +kernel
def t129622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129622_ok : checkTreeNode 12 85 12 [1,8,5,0,7,10,0,3,0,2,4] [11] [] t129622 = true := by
  decide +kernel
def t129621 : CertTree := (.conflictDup 0 3 8 10)
theorem t129621_ok : checkTreeNode 12 85 12 [1,7,5,0,10,9,0,3,11,2,4] [] [] t129621 = true := by
  decide +kernel
def t129620 : CertTree := (.advance 1 3 t165923)
theorem t129620_ok : checkTreeNode 12 85 12 [1,7,5,0,10,9,11,3,0,2,4] [] [] t129620 = true := by
  dsimp only [t129620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165923_ok]
  decide +kernel
def t129619 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t129619_ok : checkTreeNode 12 85 12 [1,7,5,11,10,9,0,3,0,2,4] [] [] t129619 = true := by
  decide +kernel
def t129618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129618_ok : checkTreeNode 12 85 12 [1,7,5,0,10,9,0,3,0,2,4] [11] [] t129618 = true := by
  decide +kernel
def t129617 : CertTree := (.conflictDup 0 3 8 10)
theorem t129617_ok : checkTreeNode 12 85 12 [1,7,5,0,9,10,0,3,11,2,4] [] [] t129617 = true := by
  decide +kernel
def t129616 : CertTree := (.advance 1 3 t165922)
theorem t129616_ok : checkTreeNode 12 85 12 [1,7,5,0,9,10,11,3,0,2,4] [] [] t129616 = true := by
  dsimp only [t129616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165922_ok]
  decide +kernel
def t129615 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t129615_ok : checkTreeNode 12 85 12 [1,7,5,11,9,10,0,3,0,2,4] [] [] t129615 = true := by
  decide +kernel
def t129614 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129614_ok : checkTreeNode 12 85 12 [1,7,5,0,9,10,0,3,0,2,4] [11] [] t129614 = true := by
  decide +kernel
def t92054 : CertTree := (.branch false t129647 [(1,t129648),(3,t129649),(8,t129650)])
theorem t92054_ok : checkTreeNode 12 85 11 [1,0,5,0,9,8,7,3,0,2,4] [] [] t92054 = true := by
  dsimp only [t92054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129647_ok,t129648_ok,t129649_ok,t129650_ok]
  decide +kernel
def t92053 : CertTree := (.branch false t129643 [(1,t129644),(4,t129645),(8,t129646)])
theorem t92053_ok : checkTreeNode 12 85 11 [1,0,5,9,0,8,7,3,0,2,4] [] [] t92053 = true := by
  dsimp only [t92053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129643_ok,t129644_ok,t129645_ok,t129646_ok]
  decide +kernel
def t92052 : CertTree := (.branch false t129639 [(1,t129640),(3,t129641),(8,t129642)])
theorem t92052_ok : checkTreeNode 12 85 11 [1,0,5,0,8,9,7,3,0,2,4] [] [] t92052 = true := by
  dsimp only [t92052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129639_ok,t129640_ok,t129641_ok,t129642_ok]
  decide +kernel
def t92051 : CertTree := (.branch false t129635 [(1,t129636),(4,t129637),(8,t129638)])
theorem t92051_ok : checkTreeNode 12 85 11 [1,0,5,8,0,9,7,3,0,2,4] [] [] t92051 = true := by
  dsimp only [t92051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129635_ok,t129636_ok,t129637_ok,t129638_ok]
  decide +kernel
def t92050 : CertTree := (.conflictDup 4 6 8 11)
theorem t92050_ok : checkTreeNode 12 85 11 [1,0,5,0,9,7,8,3,10,2,4] [] [] t92050 = true := by
  decide +kernel
def t92049 : CertTree := (.conflictDup 2 4 5 7)
theorem t92049_ok : checkTreeNode 12 85 11 [1,0,5,10,9,7,8,3,0,2,4] [] [] t92049 = true := by
  decide +kernel
def t92048 : CertTree := (.conflictDup 0 2 6 8)
theorem t92048_ok : checkTreeNode 12 85 11 [1,10,5,0,9,7,8,3,0,2,4] [] [] t92048 = true := by
  decide +kernel
def t92047 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92047_ok : checkTreeNode 12 85 11 [1,0,5,0,9,7,8,3,0,2,4] [10] [] t92047 = true := by
  decide +kernel
def t92046 : CertTree := (.conflictDup 5 7 7 10)
theorem t92046_ok : checkTreeNode 12 85 11 [1,0,5,9,0,7,8,3,10,2,4] [] [] t92046 = true := by
  decide +kernel
def t92045 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e2526162882),(555,p 0x2e5a502927122082)] [])
theorem t92045_ok : checkTreeNode 12 85 11 [1,0,5,9,10,7,8,3,0,2,4] [] [] t92045 = true := by
  decide +kernel
def t92044 : CertTree := (.conflictDup 0 2 6 8)
theorem t92044_ok : checkTreeNode 12 85 11 [1,10,5,9,0,7,8,3,0,2,4] [] [] t92044 = true := by
  decide +kernel
def t92043 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92043_ok : checkTreeNode 12 85 11 [1,0,5,9,0,7,8,3,0,2,4] [10] [] t92043 = true := by
  decide +kernel
def t92042 : CertTree := (.conflictDup 5 7 8 11)
theorem t92042_ok : checkTreeNode 12 85 11 [1,0,5,0,8,7,9,3,10,2,4] [] [] t92042 = true := by
  decide +kernel
def t92041 : CertTree := (.conflictDup 2 4 4 6)
theorem t92041_ok : checkTreeNode 12 85 11 [1,0,5,10,8,7,9,3,0,2,4] [] [] t92041 = true := by
  decide +kernel
def t92040 : CertTree := (.conflictDup 0 3 5 7)
theorem t92040_ok : checkTreeNode 12 85 11 [1,10,5,0,8,7,9,3,0,2,4] [] [] t92040 = true := by
  decide +kernel
def t92039 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92039_ok : checkTreeNode 12 85 11 [1,0,5,0,8,7,9,3,0,2,4] [10] [] t92039 = true := by
  decide +kernel
def t92038 : CertTree := (.conflictDup 5 7 8 11)
theorem t92038_ok : checkTreeNode 12 85 11 [1,0,5,8,0,7,9,3,10,2,4] [] [] t92038 = true := by
  decide +kernel
def t92037 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t92037_ok : checkTreeNode 12 85 11 [1,0,5,8,10,7,9,3,0,2,4] [] [] t92037 = true := by
  decide +kernel
def t92036 : CertTree := (.conflictDup 0 3 5 7)
theorem t92036_ok : checkTreeNode 12 85 11 [1,10,5,8,0,7,9,3,0,2,4] [] [] t92036 = true := by
  decide +kernel
def t92035 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92035_ok : checkTreeNode 12 85 11 [1,0,5,8,0,7,9,3,0,2,4] [10] [] t92035 = true := by
  decide +kernel
def t92034 : CertTree := (.conflictDup 1 3 7 9)
theorem t92034_ok : checkTreeNode 12 85 11 [1,8,5,0,0,7,0,3,10,2,4] [] [] t92034 = true := by
  decide +kernel
def t92033 : CertTree := (.conflictDup 1 3 6 8)
theorem t92033_ok : checkTreeNode 12 85 11 [1,8,5,0,0,7,10,3,0,2,4] [] [] t92033 = true := by
  decide +kernel
def t92032 : CertTree := (.branch false t129631 [(3,t129632),(6,t129633),(8,t129634)])
theorem t92032_ok : checkTreeNode 12 85 11 [1,8,5,0,10,7,0,3,0,2,4] [] [] t92032 = true := by
  dsimp only [t92032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129631_ok,t129632_ok,t129633_ok,t129634_ok]
  decide +kernel
def t92031 : CertTree := (.branch false t129627 [(4,t129628),(6,t129629),(8,t129630)])
theorem t92031_ok : checkTreeNode 12 85 11 [1,8,5,10,0,7,0,3,0,2,4] [] [] t92031 = true := by
  dsimp only [t92031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129627_ok,t129628_ok,t129629_ok,t129630_ok]
  decide +kernel
def t92030 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92030_ok : checkTreeNode 12 85 11 [1,8,5,0,0,7,0,3,0,2,4] [10] [] t92030 = true := by
  decide +kernel
def t92029 : CertTree := (.conflictDup 4 6 8 11)
theorem t92029_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,8,3,10,2,4] [] [] t92029 = true := by
  decide +kernel
def t92028 : CertTree := (.conflictDup 3 5 5 7)
theorem t92028_ok : checkTreeNode 12 85 11 [1,0,5,10,7,9,8,3,0,2,4] [] [] t92028 = true := by
  decide +kernel
def t92027 : CertTree := (.conflictDup 0 2 6 8)
theorem t92027_ok : checkTreeNode 12 85 11 [1,10,5,0,7,9,8,3,0,2,4] [] [] t92027 = true := by
  decide +kernel
def t92026 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92026_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,8,3,0,2,4] [10] [] t92026 = true := by
  decide +kernel
def t92025 : CertTree := (.advance 6 8 t129626)
theorem t92025_ok : checkTreeNode 12 85 11 [1,9,5,0,7,0,8,3,0,2,4] [] [] t92025 = true := by
  dsimp only [t92025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129626_ok]
  decide +kernel
def t92024 : CertTree := (.conflictDup 6 8 8 10)
theorem t92024_ok : checkTreeNode 12 85 11 [1,0,5,0,7,8,9,3,10,2,4] [] [] t92024 = true := by
  decide +kernel
def t92023 : CertTree := (.conflictDup 3 5 5 7)
theorem t92023_ok : checkTreeNode 12 85 11 [1,0,5,10,7,8,9,3,0,2,4] [] [] t92023 = true := by
  decide +kernel
def t92022 : CertTree := (.conflictDup 1 3 4 6)
theorem t92022_ok : checkTreeNode 12 85 11 [1,10,5,0,7,8,9,3,0,2,4] [] [] t92022 = true := by
  decide +kernel
def t92021 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92021_ok : checkTreeNode 12 85 11 [1,0,5,0,7,8,9,3,0,2,4] [10] [] t92021 = true := by
  decide +kernel
def t92020 : CertTree := (.conflictDup 1 3 7 9)
theorem t92020_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,0,3,10,2,4] [] [] t92020 = true := by
  decide +kernel
def t92019 : CertTree := (.conflictDup 1 3 6 8)
theorem t92019_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,10,3,0,2,4] [] [] t92019 = true := by
  decide +kernel
def t92018 : CertTree := (.branch false t129622 [(3,t129623),(6,t129624),(8,t129625)])
theorem t92018_ok : checkTreeNode 12 85 11 [1,8,5,0,7,10,0,3,0,2,4] [] [] t92018 = true := by
  dsimp only [t92018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129622_ok,t129623_ok,t129624_ok,t129625_ok]
  decide +kernel
def t92017 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t92017_ok : checkTreeNode 12 85 11 [1,8,5,10,7,0,0,3,0,2,4] [] [] t92017 = true := by
  decide +kernel
def t92016 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92016_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,0,3,0,2,4] [10] [] t92016 = true := by
  decide +kernel
def t92015 : CertTree := (.conflictDup 2 4 8 10)
theorem t92015_ok : checkTreeNode 12 85 11 [1,0,5,7,0,9,8,3,10,2,4] [] [] t92015 = true := by
  decide +kernel
def t92014 : CertTree := (.conflictDup 3 5 5 7)
theorem t92014_ok : checkTreeNode 12 85 11 [1,0,5,7,10,9,8,3,0,2,4] [] [] t92014 = true := by
  decide +kernel
def t92013 : CertTree := (.conflictDup 0 2 6 8)
theorem t92013_ok : checkTreeNode 12 85 11 [1,10,5,7,0,9,8,3,0,2,4] [] [] t92013 = true := by
  decide +kernel
def t92012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92012_ok : checkTreeNode 12 85 11 [1,0,5,7,0,9,8,3,0,2,4] [10] [] t92012 = true := by
  decide +kernel
def t92011 : CertTree := (.conflictDup 1 3 8 10)
theorem t92011_ok : checkTreeNode 12 85 11 [1,7,5,0,0,9,0,3,10,2,4] [] [] t92011 = true := by
  decide +kernel
def t92010 : CertTree := (.conflictDup 0 3 6 8)
theorem t92010_ok : checkTreeNode 12 85 11 [1,7,5,0,0,9,10,3,0,2,4] [] [] t92010 = true := by
  decide +kernel
def t92009 : CertTree := (.branch false t129618 [(3,t129619),(6,t129620),(8,t129621)])
theorem t92009_ok : checkTreeNode 12 85 11 [1,7,5,0,10,9,0,3,0,2,4] [] [] t92009 = true := by
  dsimp only [t92009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129618_ok,t129619_ok,t129620_ok,t129621_ok]
  decide +kernel
def t92008 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a)] [])
theorem t92008_ok : checkTreeNode 12 85 11 [1,7,5,10,0,9,0,3,0,2,4] [] [] t92008 = true := by
  decide +kernel
def t92007 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92007_ok : checkTreeNode 12 85 11 [1,7,5,0,0,9,0,3,0,2,4] [10] [] t92007 = true := by
  decide +kernel
def t92006 : CertTree := (.conflictDup 1 3 8 10)
theorem t92006_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,0,3,10,2,4] [] [] t92006 = true := by
  decide +kernel
def t92005 : CertTree := (.conflictDup 0 3 6 8)
theorem t92005_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,10,3,0,2,4] [] [] t92005 = true := by
  decide +kernel
def t92004 : CertTree := (.branch false t129614 [(3,t129615),(6,t129616),(8,t129617)])
theorem t92004_ok : checkTreeNode 12 85 11 [1,7,5,0,9,10,0,3,0,2,4] [] [] t92004 = true := by
  dsimp only [t92004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129614_ok,t129615_ok,t129616_ok,t129617_ok]
  decide +kernel
def t92003 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t92003_ok : checkTreeNode 12 85 11 [1,7,5,10,9,0,0,3,0,2,4] [] [] t92003 = true := by
  decide +kernel
def t92002 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92002_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,0,3,0,2,4] [10] [] t92002 = true := by
  decide +kernel
def t55585 : CertTree := (.conflictDup 5 7 8 11)
theorem t55585_ok : checkTreeNode 12 85 10 [1,0,5,0,0,8,7,3,9,2,4] [] [] t55585 = true := by
  decide +kernel
def t55584 : CertTree := (.advance 6 8 t92054)
theorem t55584_ok : checkTreeNode 12 85 10 [1,0,5,0,9,8,7,3,0,2,4] [] [] t55584 = true := by
  dsimp only [t55584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92054_ok]
  decide +kernel
def t55583 : CertTree := (.advance 6 8 t92053)
theorem t55583_ok : checkTreeNode 12 85 10 [1,0,5,9,0,8,7,3,0,2,4] [] [] t55583 = true := by
  dsimp only [t55583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92053_ok]
  decide +kernel
def t55582 : CertTree := (.conflictDup 0 2 6 8)
theorem t55582_ok : checkTreeNode 12 85 10 [1,9,5,0,0,8,7,3,0,2,4] [] [] t55582 = true := by
  decide +kernel
def t55581 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55581_ok : checkTreeNode 12 85 10 [1,0,5,0,0,8,7,3,0,2,4] [9] [] t55581 = true := by
  decide +kernel
def t55580 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55580_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,7,3,9,2,4] [] [] t55580 = true := by
  decide +kernel
def t55579 : CertTree := (.advance 6 8 t92052)
theorem t55579_ok : checkTreeNode 12 85 10 [1,0,5,0,8,9,7,3,0,2,4] [] [] t55579 = true := by
  dsimp only [t55579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92052_ok]
  decide +kernel
def t55578 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55578_ok : checkTreeNode 12 85 10 [1,0,5,9,8,0,7,3,0,2,4] [] [] t55578 = true := by
  decide +kernel
def t55577 : CertTree := (.conflictDup 0 2 6 8)
theorem t55577_ok : checkTreeNode 12 85 10 [1,9,5,0,8,0,7,3,0,2,4] [] [] t55577 = true := by
  decide +kernel
def t55576 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55576_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,7,3,0,2,4] [9] [] t55576 = true := by
  decide +kernel
def t55575 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55575_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,7,3,9,2,4] [] [] t55575 = true := by
  decide +kernel
def t55574 : CertTree := (.advance 6 8 t92051)
theorem t55574_ok : checkTreeNode 12 85 10 [1,0,5,8,0,9,7,3,0,2,4] [] [] t55574 = true := by
  dsimp only [t55574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92051_ok]
  decide +kernel
def t55573 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55573_ok : checkTreeNode 12 85 10 [1,0,5,8,9,0,7,3,0,2,4] [] [] t55573 = true := by
  decide +kernel
def t55572 : CertTree := (.conflictDup 0 2 6 8)
theorem t55572_ok : checkTreeNode 12 85 10 [1,9,5,8,0,0,7,3,0,2,4] [] [] t55572 = true := by
  decide +kernel
def t55571 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55571_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,7,3,0,2,4] [9] [] t55571 = true := by
  decide +kernel
def t55570 : CertTree := (.conflictDup 5 7 8 11)
theorem t55570_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,8,3,9,2,4] [] [] t55570 = true := by
  decide +kernel
def t55569 : CertTree := (.branch false t92047 [(1,t92048),(3,t92049),(8,t92050)])
theorem t55569_ok : checkTreeNode 12 85 10 [1,0,5,0,9,7,8,3,0,2,4] [] [] t55569 = true := by
  dsimp only [t55569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92047_ok,t92048_ok,t92049_ok,t92050_ok]
  decide +kernel
def t55568 : CertTree := (.branch false t92043 [(1,t92044),(4,t92045),(8,t92046)])
theorem t55568_ok : checkTreeNode 12 85 10 [1,0,5,9,0,7,8,3,0,2,4] [] [] t55568 = true := by
  dsimp only [t55568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92043_ok,t92044_ok,t92045_ok,t92046_ok]
  decide +kernel
def t55567 : CertTree := (.conflictDup 0 3 5 7)
theorem t55567_ok : checkTreeNode 12 85 10 [1,9,5,0,0,7,8,3,0,2,4] [] [] t55567 = true := by
  decide +kernel
def t55566 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55566_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,8,3,0,2,4] [9] [] t55566 = true := by
  decide +kernel
def t55565 : CertTree := (.conflictDup 4 6 8 11)
theorem t55565_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,0,3,9,2,4] [] [] t55565 = true := by
  decide +kernel
def t55564 : CertTree := (.branch false t92039 [(1,t92040),(3,t92041),(8,t92042)])
theorem t55564_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,9,3,0,2,4] [] [] t55564 = true := by
  dsimp only [t55564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92039_ok,t92040_ok,t92041_ok,t92042_ok]
  decide +kernel
def t55563 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55563_ok : checkTreeNode 12 85 10 [1,0,5,9,8,7,0,3,0,2,4] [] [] t55563 = true := by
  decide +kernel
def t55562 : CertTree := (.conflictDup 0 3 4 6)
theorem t55562_ok : checkTreeNode 12 85 10 [1,9,5,0,8,7,0,3,0,2,4] [] [] t55562 = true := by
  decide +kernel
def t55561 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55561_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,0,3,0,2,4] [9] [] t55561 = true := by
  decide +kernel
def t55560 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55560_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,0,3,9,2,4] [] [] t55560 = true := by
  decide +kernel
def t55559 : CertTree := (.branch false t92035 [(1,t92036),(4,t92037),(8,t92038)])
theorem t55559_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,9,3,0,2,4] [] [] t55559 = true := by
  dsimp only [t55559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92035_ok,t92036_ok,t92037_ok,t92038_ok]
  decide +kernel
def t55558 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55558_ok : checkTreeNode 12 85 10 [1,0,5,8,9,7,0,3,0,2,4] [] [] t55558 = true := by
  decide +kernel
def t55557 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x839c294a)] [])
theorem t55557_ok : checkTreeNode 12 85 10 [1,9,5,8,0,7,0,3,0,2,4] [] [] t55557 = true := by
  decide +kernel
def t55556 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55556_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,0,3,0,2,4] [9] [] t55556 = true := by
  decide +kernel
def t55555 : CertTree := (.branch false t92030 [(3,t92031),(4,t92032),(6,t92033),(8,t92034)])
theorem t55555_ok : checkTreeNode 12 85 10 [1,8,5,0,0,7,0,3,0,2,4] [] [] t55555 = true := by
  dsimp only [t55555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92030_ok,t92031_ok,t92032_ok,t92033_ok,t92034_ok]
  decide +kernel
def t55554 : CertTree := (.conflictDup 6 8 8 10)
theorem t55554_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,8,3,9,2,4] [] [] t55554 = true := by
  decide +kernel
def t55553 : CertTree := (.branch false t92026 [(1,t92027),(3,t92028),(8,t92029)])
theorem t55553_ok : checkTreeNode 12 85 10 [1,0,5,0,7,9,8,3,0,2,4] [] [] t55553 = true := by
  dsimp only [t55553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92026_ok,t92027_ok,t92028_ok,t92029_ok]
  decide +kernel
def t55552 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55552_ok : checkTreeNode 12 85 10 [1,0,5,9,7,0,8,3,0,2,4] [] [] t55552 = true := by
  decide +kernel
def t55551 : CertTree := (.advance 0 2 t92025)
theorem t55551_ok : checkTreeNode 12 85 10 [1,9,5,0,7,0,8,3,0,2,4] [] [] t55551 = true := by
  dsimp only [t55551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92025_ok]
  decide +kernel
def t55550 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55550_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,8,3,0,2,4] [9] [] t55550 = true := by
  decide +kernel
def t55549 : CertTree := (.conflictDup 4 6 8 11)
theorem t55549_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,0,3,9,2,4] [] [] t55549 = true := by
  decide +kernel
def t55548 : CertTree := (.branch false t92021 [(1,t92022),(3,t92023),(8,t92024)])
theorem t55548_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,9,3,0,2,4] [] [] t55548 = true := by
  dsimp only [t55548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92021_ok,t92022_ok,t92023_ok,t92024_ok]
  decide +kernel
def t55547 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55547_ok : checkTreeNode 12 85 10 [1,0,5,9,7,8,0,3,0,2,4] [] [] t55547 = true := by
  decide +kernel
def t55546 : CertTree := (.conflictDup 0 3 4 6)
theorem t55546_ok : checkTreeNode 12 85 10 [1,9,5,0,7,8,0,3,0,2,4] [] [] t55546 = true := by
  decide +kernel
def t55545 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55545_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,0,3,0,2,4] [9] [] t55545 = true := by
  decide +kernel
def t55544 : CertTree := (.branch false t92016 [(3,t92017),(5,t92018),(6,t92019),(8,t92020)])
theorem t55544_ok : checkTreeNode 12 85 10 [1,8,5,0,7,0,0,3,0,2,4] [] [] t55544 = true := by
  dsimp only [t55544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92016_ok,t92017_ok,t92018_ok,t92019_ok,t92020_ok]
  decide +kernel
def t55543 : CertTree := (.conflictDup 6 8 8 10)
theorem t55543_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,8,3,9,2,4] [] [] t55543 = true := by
  decide +kernel
def t55542 : CertTree := (.branch false t92012 [(1,t92013),(4,t92014),(8,t92015)])
theorem t55542_ok : checkTreeNode 12 85 10 [1,0,5,7,0,9,8,3,0,2,4] [] [] t55542 = true := by
  dsimp only [t55542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92012_ok,t92013_ok,t92014_ok,t92015_ok]
  decide +kernel
def t55541 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55541_ok : checkTreeNode 12 85 10 [1,0,5,7,9,0,8,3,0,2,4] [] [] t55541 = true := by
  decide +kernel
def t55540 : CertTree := (.dual 10002 [(1667,p 0xb9694113462902946),(1666,p 0x1a294a)] [])
theorem t55540_ok : checkTreeNode 12 85 10 [1,9,5,7,0,0,8,3,0,2,4] [] [] t55540 = true := by
  decide +kernel
def t55539 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55539_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,8,3,0,2,4] [9] [] t55539 = true := by
  decide +kernel
def t55538 : CertTree := (.conflictDup 2 4 7 9)
theorem t55538_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,0,3,9,2,4] [] [] t55538 = true := by
  decide +kernel
def t55537 : CertTree := (.conflictDup 2 4 6 8)
theorem t55537_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,9,3,0,2,4] [] [] t55537 = true := by
  decide +kernel
def t55536 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55536_ok : checkTreeNode 12 85 10 [1,0,5,7,9,8,0,3,0,2,4] [] [] t55536 = true := by
  decide +kernel
def t55535 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a)] [])
theorem t55535_ok : checkTreeNode 12 85 10 [1,9,5,7,0,8,0,3,0,2,4] [] [] t55535 = true := by
  decide +kernel
def t55534 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55534_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,0,3,0,2,4] [9] [] t55534 = true := by
  decide +kernel
def t55533 : CertTree := (.conflictDup 1 3 7 9)
theorem t55533_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,0,3,9,2,4] [] [] t55533 = true := by
  decide +kernel
def t55532 : CertTree := (.conflictDup 1 3 6 8)
theorem t55532_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,9,3,0,2,4] [] [] t55532 = true := by
  decide +kernel
def t55531 : CertTree := (.branch false t92007 [(3,t92008),(4,t92009),(6,t92010),(8,t92011)])
theorem t55531_ok : checkTreeNode 12 85 10 [1,7,5,0,0,9,0,3,0,2,4] [] [] t55531 = true := by
  dsimp only [t55531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92007_ok,t92008_ok,t92009_ok,t92010_ok,t92011_ok]
  decide +kernel
def t55530 : CertTree := (.branch false t92002 [(3,t92003),(5,t92004),(6,t92005),(8,t92006)])
theorem t55530_ok : checkTreeNode 12 85 10 [1,7,5,0,9,0,0,3,0,2,4] [] [] t55530 = true := by
  dsimp only [t55530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92002_ok,t92003_ok,t92004_ok,t92005_ok,t92006_ok]
  decide +kernel
def t55529 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x79a294a)] [])
theorem t55529_ok : checkTreeNode 12 85 10 [1,7,5,9,0,0,0,3,0,2,4] [] [] t55529 = true := by
  decide +kernel
def t55528 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t55528_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,0,3,0,2,4] [9] [] t55528 = true := by
  decide +kernel
def t29757 : CertTree := (.conflictDup 6 8 8 10)
theorem t29757_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,7,3,8,2,4] [] [] t29757 = true := by
  decide +kernel
def t29756 : CertTree := (.branch false t55581 [(1,t55582),(3,t55583),(4,t55584),(8,t55585)])
theorem t29756_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,7,3,0,2,4] [] [] t29756 = true := by
  dsimp only [t29756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55581_ok,t55582_ok,t55583_ok,t55584_ok,t55585_ok]
  decide +kernel
def t29755 : CertTree := (.branch false t55576 [(1,t55577),(3,t55578),(5,t55579),(8,t55580)])
theorem t29755_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,7,3,0,2,4] [] [] t29755 = true := by
  dsimp only [t29755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55576_ok,t55577_ok,t55578_ok,t55579_ok,t55580_ok]
  decide +kernel
def t29754 : CertTree := (.branch false t55571 [(1,t55572),(4,t55573),(5,t55574),(8,t55575)])
theorem t29754_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,7,3,0,2,4] [] [] t29754 = true := by
  dsimp only [t29754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55571_ok,t55572_ok,t55573_ok,t55574_ok,t55575_ok]
  decide +kernel
def t29753 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a258a41842082102),(3,p 0x6962108)] [])
theorem t29753_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,7,3,0,2,4] [] [] t29753 = true := by
  decide +kernel
def t29752 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29752_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,7,3,0,2,4] [8] [] t29752 = true := by
  decide +kernel
def t29751 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29751_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,0,3,8,2,4] [] [] t29751 = true := by
  decide +kernel
def t29750 : CertTree := (.branch false t55566 [(1,t55567),(3,t55568),(4,t55569),(8,t55570)])
theorem t29750_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,8,3,0,2,4] [] [] t29750 = true := by
  dsimp only [t29750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55566_ok,t55567_ok,t55568_ok,t55569_ok,t55570_ok]
  decide +kernel
def t29749 : CertTree := (.branch false t55561 [(1,t55562),(3,t55563),(6,t55564),(8,t55565)])
theorem t29749_ok : checkTreeNode 12 85 9 [1,0,5,0,8,7,0,3,0,2,4] [] [] t29749 = true := by
  dsimp only [t29749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55561_ok,t55562_ok,t55563_ok,t55564_ok,t55565_ok]
  decide +kernel
def t29748 : CertTree := (.branch false t55556 [(1,t55557),(4,t55558),(6,t55559),(8,t55560)])
theorem t29748_ok : checkTreeNode 12 85 9 [1,0,5,8,0,7,0,3,0,2,4] [] [] t29748 = true := by
  dsimp only [t29748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55556_ok,t55557_ok,t55558_ok,t55559_ok,t55560_ok]
  decide +kernel
def t29747 : CertTree := (.advance 0 2 t55555)
theorem t29747_ok : checkTreeNode 12 85 9 [1,8,5,0,0,7,0,3,0,2,4] [] [] t29747 = true := by
  dsimp only [t29747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55555_ok]
  decide +kernel
def t29746 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29746_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,0,3,0,2,4] [8] [] t29746 = true := by
  decide +kernel
def t29745 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29745_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,0,3,8,2,4] [] [] t29745 = true := by
  decide +kernel
def t29744 : CertTree := (.branch false t55550 [(1,t55551),(3,t55552),(5,t55553),(8,t55554)])
theorem t29744_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,8,3,0,2,4] [] [] t29744 = true := by
  dsimp only [t29744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55550_ok,t55551_ok,t55552_ok,t55553_ok,t55554_ok]
  decide +kernel
def t29743 : CertTree := (.branch false t55545 [(1,t55546),(3,t55547),(6,t55548),(8,t55549)])
theorem t29743_ok : checkTreeNode 12 85 9 [1,0,5,0,7,8,0,3,0,2,4] [] [] t29743 = true := by
  dsimp only [t29743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55545_ok,t55546_ok,t55547_ok,t55548_ok,t55549_ok]
  decide +kernel
def t29742 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29742_ok : checkTreeNode 12 85 9 [1,0,5,8,7,0,0,3,0,2,4] [] [] t29742 = true := by
  decide +kernel
def t29741 : CertTree := (.advance 0 2 t55544)
theorem t29741_ok : checkTreeNode 12 85 9 [1,8,5,0,7,0,0,3,0,2,4] [] [] t29741 = true := by
  dsimp only [t29741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55544_ok]
  decide +kernel
def t29740 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29740_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,0,3,0,2,4] [8] [] t29740 = true := by
  decide +kernel
def t29739 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29739_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,0,3,8,2,4] [] [] t29739 = true := by
  decide +kernel
def t29738 : CertTree := (.branch false t55539 [(1,t55540),(4,t55541),(5,t55542),(8,t55543)])
theorem t29738_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,8,3,0,2,4] [] [] t29738 = true := by
  dsimp only [t29738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55539_ok,t55540_ok,t55541_ok,t55542_ok,t55543_ok]
  decide +kernel
def t29737 : CertTree := (.branch false t55534 [(1,t55535),(4,t55536),(6,t55537),(8,t55538)])
theorem t29737_ok : checkTreeNode 12 85 9 [1,0,5,7,0,8,0,3,0,2,4] [] [] t29737 = true := by
  dsimp only [t29737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55534_ok,t55535_ok,t55536_ok,t55537_ok,t55538_ok]
  decide +kernel
def t29736 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29736_ok : checkTreeNode 12 85 9 [1,0,5,7,8,0,0,3,0,2,4] [] [] t29736 = true := by
  decide +kernel
def t29735 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t29735_ok : checkTreeNode 12 85 9 [1,8,5,7,0,0,0,3,0,2,4] [] [] t29735 = true := by
  decide +kernel
def t29734 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29734_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,0,3,0,2,4] [8] [] t29734 = true := by
  decide +kernel
def t29733 : CertTree := (.branch false t55528 [(3,t55529),(4,t55530),(5,t55531),(6,t55532),(8,t55533)])
theorem t29733_ok : checkTreeNode 12 85 9 [1,7,5,0,0,0,0,3,0,2,4] [] [] t29733 = true := by
  dsimp only [t29733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55528_ok,t55529_ok,t55530_ok,t55531_ok,t55532_ok,t55533_ok]
  decide +kernel
def t15142 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15142_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,0,3,7,2,4] [] [] t15142 = true := by
  decide +kernel
def t15141 : CertTree := (.branch false t29752 [(1,t29753),(3,t29754),(4,t29755),(5,t29756),(8,t29757)])
theorem t15141_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,7,3,0,2,4] [] [] t15141 = true := by
  dsimp only [t15141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29752_ok,t29753_ok,t29754_ok,t29755_ok,t29756_ok,t29757_ok]
  decide +kernel
def t15140 : CertTree := (.branch false t29746 [(1,t29747),(3,t29748),(4,t29749),(6,t29750),(8,t29751)])
theorem t15140_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,0,3,0,2,4] [] [] t15140 = true := by
  dsimp only [t15140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29746_ok,t29747_ok,t29748_ok,t29749_ok,t29750_ok,t29751_ok]
  decide +kernel
def t15139 : CertTree := (.branch false t29740 [(1,t29741),(3,t29742),(5,t29743),(6,t29744),(8,t29745)])
theorem t15139_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,0,3,0,2,4] [] [] t15139 = true := by
  dsimp only [t15139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29740_ok,t29741_ok,t29742_ok,t29743_ok,t29744_ok,t29745_ok]
  decide +kernel
def t15138 : CertTree := (.branch false t29734 [(1,t29735),(4,t29736),(5,t29737),(6,t29738),(8,t29739)])
theorem t15138_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,0,3,0,2,4] [] [] t15138 = true := by
  dsimp only [t15138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29734_ok,t29735_ok,t29736_ok,t29737_ok,t29738_ok,t29739_ok]
  decide +kernel
def t15137 : CertTree := (.advance 0 2 t29733)
theorem t15137_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,0,3,0,2,4] [] [] t15137 = true := by
  dsimp only [t15137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29733_ok]
  decide +kernel
def t15136 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15136_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,0,3,0,2,4] [7] [] t15136 = true := by
  decide +kernel
def t7141 : CertTree := (.branch false t15136 [(1,t15137),(3,t15138),(4,t15139),(5,t15140),(6,t15141),(8,t15142)])
theorem t7141_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,0,3,0,2,4] [] [] t7141 = true := by
  dsimp only [t7141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15136_ok,t15137_ok,t15138_ok,t15139_ok,t15140_ok,t15141_ok,t15142_ok]
  decide +kernel
def t2819 : CertTree := (.advance 9 11 t7141)
theorem t2819_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,3,0,2,4] [] [] t2819 = true := by
  dsimp only [t2819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7141_ok]
  decide +kernel
end Pure12L85
