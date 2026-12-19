import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227728 : CertTree := (.conflictDup 1 4 7 10)
theorem t227728_ok : checkTreeNode 11 72 16 [6,1,11,8,9,4,10,15,2,3] [] [] t227728 = true := by
  decide +kernel
def t227727 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227727_ok : checkTreeNode 11 72 16 [6,1,11,8,9,4,10,0,2,3] [15] [] t227727 = true := by
  decide +kernel
def t224386 : CertTree := (.conflictDup 0 3 7 9)
theorem t224386_ok : checkTreeNode 11 72 15 [6,1,9,11,13,4,8,14,2,3] [] [] t224386 = true := by
  decide +kernel
def t224385 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224385_ok : checkTreeNode 11 72 15 [6,1,9,11,13,4,8,0,2,3] [14] [] t224385 = true := by
  decide +kernel
def t224384 : CertTree := (.conflictDup 5 7 7 10)
theorem t224384_ok : checkTreeNode 11 72 15 [6,1,9,11,8,4,14,13,2,3] [] [] t224384 = true := by
  decide +kernel
def t224383 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t224383_ok : checkTreeNode 11 72 15 [6,1,9,11,8,4,0,13,2,3] [14] [] t224383 = true := by
  decide +kernel
def t224382 : CertTree := (.conflictDup 3 5 7 10)
theorem t224382_ok : checkTreeNode 11 72 15 [6,1,9,11,8,4,13,14,2,3] [] [] t224382 = true := by
  decide +kernel
def t224381 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224381_ok : checkTreeNode 11 72 15 [6,1,9,11,8,4,13,0,2,3] [14] [] t224381 = true := by
  decide +kernel
def t224380 : CertTree := (.branch false t227727 [(7,t227728)])
theorem t224380_ok : checkTreeNode 11 72 15 [6,1,11,8,9,4,10,0,2,3] [] [] t224380 = true := by
  dsimp only [t224380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227727_ok,t227728_ok]
  decide +kernel
def t224379 : CertTree := (.conflictDup 1 3 7 10)
theorem t224379_ok : checkTreeNode 11 72 15 [8,1,14,7,4,13,6,10,2,3] [] [] t224379 = true := by
  decide +kernel
def t224378 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224378_ok : checkTreeNode 11 72 15 [8,1,0,7,4,13,6,10,2,3] [14] [] t224378 = true := by
  decide +kernel
def t224377 : CertTree := (.conflictDup 4 7 7 10)
theorem t224377_ok : checkTreeNode 11 72 15 [7,1,10,12,4,9,6,14,2,3] [] [] t224377 = true := by
  decide +kernel
def t224376 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224376_ok : checkTreeNode 11 72 15 [7,1,10,12,4,9,6,0,2,3] [14] [] t224376 = true := by
  decide +kernel
def t216709 : CertTree := (.conflictDup 0 4 6 10)
theorem t216709_ok : checkTreeNode 11 72 14 [6,1,10,9,0,4,8,13,2,3] [] [] t216709 = true := by
  decide +kernel
def t216708 : CertTree := (.conflictDup 0 3 4 6)
theorem t216708_ok : checkTreeNode 11 72 14 [6,1,10,9,13,4,8,0,2,3] [] [] t216708 = true := by
  decide +kernel
def t216707 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216707_ok : checkTreeNode 11 72 14 [6,1,10,9,0,4,8,0,2,3] [13] [] t216707 = true := by
  decide +kernel
def t216706 : CertTree := (.conflictDup 1 4 6 8)
theorem t216706_ok : checkTreeNode 11 72 14 [6,1,9,11,0,4,8,13,2,3] [] [] t216706 = true := by
  decide +kernel
def t216705 : CertTree := (.branch false t224385 [(7,t224386)])
theorem t216705_ok : checkTreeNode 11 72 14 [6,1,9,11,13,4,8,0,2,3] [] [] t216705 = true := by
  dsimp only [t216705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224385_ok,t224386_ok]
  decide +kernel
def t216704 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216704_ok : checkTreeNode 11 72 14 [6,1,9,11,0,4,8,0,2,3] [13] [] t216704 = true := by
  decide +kernel
def t216703 : CertTree := (.conflictDup 3 6 6 8)
theorem t216703_ok : checkTreeNode 11 72 14 [6,1,0,10,8,4,13,9,2,3] [] [] t216703 = true := by
  decide +kernel
def t216702 : CertTree := (.conflictDup 1 3 7 10)
theorem t216702_ok : checkTreeNode 11 72 14 [6,1,13,10,8,4,0,9,2,3] [] [] t216702 = true := by
  decide +kernel
def t216701 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t216701_ok : checkTreeNode 11 72 14 [6,1,0,10,8,4,0,9,2,3] [13] [] t216701 = true := by
  decide +kernel
def t216700 : CertTree := (.branch false t224383 [(6,t224384)])
theorem t216700_ok : checkTreeNode 11 72 14 [6,1,9,11,8,4,0,13,2,3] [] [] t216700 = true := by
  dsimp only [t216700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224383_ok,t224384_ok]
  decide +kernel
def t216699 : CertTree := (.branch false t224381 [(7,t224382)])
theorem t216699_ok : checkTreeNode 11 72 14 [6,1,9,11,8,4,13,0,2,3] [] [] t216699 = true := by
  dsimp only [t216699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224381_ok,t224382_ok]
  decide +kernel
def t216698 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t216698_ok : checkTreeNode 11 72 14 [6,1,9,11,8,4,0,0,2,3] [13] [] t216698 = true := by
  decide +kernel
def t216697 : CertTree := (.advance 5 7 t224380)
theorem t216697_ok : checkTreeNode 11 72 14 [6,1,11,8,9,4,10,0,2,3] [] [] t216697 = true := by
  dsimp only [t216697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224380_ok]
  decide +kernel
def t216696 : CertTree := (.branch false t224378 [(2,t224379)])
theorem t216696_ok : checkTreeNode 11 72 14 [8,1,0,7,4,13,6,10,2,3] [] [] t216696 = true := by
  dsimp only [t216696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224378_ok,t224379_ok]
  decide +kernel
def t216695 : CertTree := (.conflictDup 1 4 6 10)
theorem t216695_ok : checkTreeNode 11 72 14 [8,1,13,7,4,0,6,10,2,3] [] [] t216695 = true := by
  decide +kernel
def t216694 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216694_ok : checkTreeNode 11 72 14 [8,1,0,7,4,0,6,10,2,3] [13] [] t216694 = true := by
  decide +kernel
def t216693 : CertTree := (.branch false t224376 [(7,t224377)])
theorem t216693_ok : checkTreeNode 11 72 14 [7,1,10,12,4,9,6,0,2,3] [] [] t216693 = true := by
  dsimp only [t216693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224376_ok,t224377_ok]
  decide +kernel
def t216692 : CertTree := (.conflictDup 5 7 7 10)
theorem t216692_ok : checkTreeNode 11 72 14 [7,1,9,11,4,12,6,13,2,3] [] [] t216692 = true := by
  decide +kernel
def t216691 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216691_ok : checkTreeNode 11 72 14 [7,1,9,11,4,12,6,0,2,3] [13] [] t216691 = true := by
  decide +kernel
def t200870 : CertTree := (.conflictDup 3 5 6 9)
theorem t200870_ok : checkTreeNode 11 72 13 [6,1,0,9,12,4,11,8,2,3] [] [] t200870 = true := by
  decide +kernel
def t200869 : CertTree := (.conflictDup 1 3 7 10)
theorem t200869_ok : checkTreeNode 11 72 13 [6,1,12,9,0,4,11,8,2,3] [] [] t200869 = true := by
  decide +kernel
def t200868 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200868_ok : checkTreeNode 11 72 13 [6,1,0,9,0,4,11,8,2,3] [12] [] t200868 = true := by
  decide +kernel
def t200867 : CertTree := (.conflictDup 3 5 6 8)
theorem t200867_ok : checkTreeNode 11 72 13 [6,1,0,9,11,4,12,8,2,3] [] [] t200867 = true := by
  decide +kernel
def t200866 : CertTree := (.conflictDup 1 3 7 10)
theorem t200866_ok : checkTreeNode 11 72 13 [6,1,12,9,11,4,0,8,2,3] [] [] t200866 = true := by
  decide +kernel
def t200865 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200865_ok : checkTreeNode 11 72 13 [6,1,0,9,11,4,0,8,2,3] [12] [] t200865 = true := by
  decide +kernel
def t200864 : CertTree := (.branch false t216707 [(4,t216708),(7,t216709)])
theorem t200864_ok : checkTreeNode 11 72 13 [6,1,10,9,0,4,8,0,2,3] [] [] t200864 = true := by
  dsimp only [t200864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216707_ok,t216708_ok,t216709_ok]
  decide +kernel
def t200863 : CertTree := (.branch false t216704 [(4,t216705),(7,t216706)])
theorem t200863_ok : checkTreeNode 11 72 13 [6,1,9,11,0,4,8,0,2,3] [] [] t200863 = true := by
  dsimp only [t200863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216704_ok,t216705_ok,t216706_ok]
  decide +kernel
def t200862 : CertTree := (.branch false t216701 [(2,t216702),(6,t216703)])
theorem t200862_ok : checkTreeNode 11 72 13 [6,1,0,10,8,4,0,9,2,3] [] [] t200862 = true := by
  dsimp only [t200862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216701_ok,t216702_ok,t216703_ok]
  decide +kernel
def t200861 : CertTree := (.branch false t216698 [(6,t216699),(7,t216700)])
theorem t200861_ok : checkTreeNode 11 72 13 [6,1,9,11,8,4,0,0,2,3] [] [] t200861 = true := by
  dsimp only [t200861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216698_ok,t216699_ok,t216700_ok]
  decide +kernel
def t200860 : CertTree := (.conflictDup 0 3 7 10)
theorem t200860_ok : checkTreeNode 11 72 13 [6,1,10,8,0,4,9,12,2,3] [] [] t200860 = true := by
  decide +kernel
def t200859 : CertTree := (.conflictDup 0 4 4 7)
theorem t200859_ok : checkTreeNode 11 72 13 [6,1,10,8,12,4,9,0,2,3] [] [] t200859 = true := by
  decide +kernel
def t200858 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200858_ok : checkTreeNode 11 72 13 [6,1,10,8,0,4,9,0,2,3] [12] [] t200858 = true := by
  decide +kernel
def t200857 : CertTree := (.advance 4 6 t216697)
theorem t200857_ok : checkTreeNode 11 72 13 [6,1,11,8,9,4,10,0,2,3] [] [] t200857 = true := by
  dsimp only [t200857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216697_ok]
  decide +kernel
def t200856 : CertTree := (.conflictDup 2 4 7 10)
theorem t200856_ok : checkTreeNode 11 72 13 [6,1,9,8,0,4,11,12,2,3] [] [] t200856 = true := by
  decide +kernel
def t200855 : CertTree := (.conflictDup 0 3 4 6)
theorem t200855_ok : checkTreeNode 11 72 13 [6,1,9,8,12,4,11,0,2,3] [] [] t200855 = true := by
  decide +kernel
def t200854 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200854_ok : checkTreeNode 11 72 13 [6,1,9,8,0,4,11,0,2,3] [12] [] t200854 = true := by
  decide +kernel
def t200853 : CertTree := (.conflictDup 2 4 7 10)
theorem t200853_ok : checkTreeNode 11 72 13 [6,1,9,8,11,4,0,12,2,3] [] [] t200853 = true := by
  decide +kernel
def t200852 : CertTree := (.conflictDup 0 3 5 7)
theorem t200852_ok : checkTreeNode 11 72 13 [6,1,9,8,11,4,12,0,2,3] [] [] t200852 = true := by
  decide +kernel
def t200851 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t200851_ok : checkTreeNode 11 72 13 [6,1,9,8,11,4,0,0,2,3] [12] [] t200851 = true := by
  decide +kernel
def t200850 : CertTree := (.conflictDup 5 7 7 9)
theorem t200850_ok : checkTreeNode 11 72 13 [6,1,8,11,0,4,10,12,2,3] [] [] t200850 = true := by
  decide +kernel
def t200849 : CertTree := (.conflictDup 0 4 4 7)
theorem t200849_ok : checkTreeNode 11 72 13 [6,1,8,11,12,4,10,0,2,3] [] [] t200849 = true := by
  decide +kernel
def t200848 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200848_ok : checkTreeNode 11 72 13 [6,1,8,11,0,4,10,0,2,3] [12] [] t200848 = true := by
  decide +kernel
def t200847 : CertTree := (.conflictDup 4 6 7 9)
theorem t200847_ok : checkTreeNode 11 72 13 [6,1,8,11,10,4,0,12,2,3] [] [] t200847 = true := by
  decide +kernel
def t200846 : CertTree := (.conflictDup 0 4 4 7)
theorem t200846_ok : checkTreeNode 11 72 13 [6,1,8,11,10,4,12,0,2,3] [] [] t200846 = true := by
  decide +kernel
def t200845 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t200845_ok : checkTreeNode 11 72 13 [6,1,8,11,10,4,0,0,2,3] [12] [] t200845 = true := by
  decide +kernel
def t200844 : CertTree := (.conflictDup 4 7 7 10)
theorem t200844_ok : checkTreeNode 11 72 13 [8,1,0,10,4,7,6,12,2,3] [] [] t200844 = true := by
  decide +kernel
def t200843 : CertTree := (.conflictDup 1 3 5 7)
theorem t200843_ok : checkTreeNode 11 72 13 [8,1,12,10,4,7,6,0,2,3] [] [] t200843 = true := by
  decide +kernel
def t200842 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200842_ok : checkTreeNode 11 72 13 [8,1,0,10,4,7,6,0,2,3] [12] [] t200842 = true := by
  decide +kernel
def t200841 : CertTree := (.branch false t216694 [(2,t216695),(5,t216696)])
theorem t200841_ok : checkTreeNode 11 72 13 [8,1,0,7,4,0,6,10,2,3] [] [] t200841 = true := by
  dsimp only [t200841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216694_ok,t216695_ok,t216696_ok]
  decide +kernel
def t200840 : CertTree := (.conflictDup 4 6 7 9)
theorem t200840_ok : checkTreeNode 11 72 13 [8,1,0,7,4,10,6,12,2,3] [] [] t200840 = true := by
  decide +kernel
def t200839 : CertTree := (.conflictDup 1 4 4 7)
theorem t200839_ok : checkTreeNode 11 72 13 [8,1,12,7,4,10,6,0,2,3] [] [] t200839 = true := by
  decide +kernel
def t200838 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200838_ok : checkTreeNode 11 72 13 [8,1,0,7,4,10,6,0,2,3] [12] [] t200838 = true := by
  decide +kernel
def t200837 : CertTree := (.conflictDup 0 3 6 8)
theorem t200837_ok : checkTreeNode 11 72 13 [10,1,7,0,4,9,6,12,2,3] [] [] t200837 = true := by
  decide +kernel
def t200836 : CertTree := (.conflictDup 2 4 4 7)
theorem t200836_ok : checkTreeNode 11 72 13 [10,1,7,12,4,9,6,0,2,3] [] [] t200836 = true := by
  decide +kernel
def t200835 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200835_ok : checkTreeNode 11 72 13 [10,1,7,0,4,9,6,0,2,3] [12] [] t200835 = true := by
  decide +kernel
def t200834 : CertTree := (.conflictDup 0 3 6 8)
theorem t200834_ok : checkTreeNode 11 72 13 [7,1,10,0,4,9,6,12,2,3] [] [] t200834 = true := by
  decide +kernel
def t200833 : CertTree := (.advance 4 6 t216693)
theorem t200833_ok : checkTreeNode 11 72 13 [7,1,10,12,4,9,6,0,2,3] [] [] t200833 = true := by
  dsimp only [t200833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216693_ok]
  decide +kernel
def t200832 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200832_ok : checkTreeNode 11 72 13 [7,1,10,0,4,9,6,0,2,3] [12] [] t200832 = true := by
  decide +kernel
def t200831 : CertTree := (.conflictDup 2 5 6 10)
theorem t200831_ok : checkTreeNode 11 72 13 [7,1,10,9,4,0,6,12,2,3] [] [] t200831 = true := by
  decide +kernel
def t200830 : CertTree := (.conflictDup 0 3 5 7)
theorem t200830_ok : checkTreeNode 11 72 13 [7,1,10,9,4,12,6,0,2,3] [] [] t200830 = true := by
  decide +kernel
def t200829 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200829_ok : checkTreeNode 11 72 13 [7,1,10,9,4,0,6,0,2,3] [12] [] t200829 = true := by
  decide +kernel
def t200828 : CertTree := (.conflictDup 0 3 7 10)
theorem t200828_ok : checkTreeNode 11 72 13 [7,1,9,11,4,0,6,12,2,3] [] [] t200828 = true := by
  decide +kernel
def t200827 : CertTree := (.branch false t216691 [(7,t216692)])
theorem t200827_ok : checkTreeNode 11 72 13 [7,1,9,11,4,12,6,0,2,3] [] [] t200827 = true := by
  dsimp only [t200827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216691_ok,t216692_ok]
  decide +kernel
def t200826 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200826_ok : checkTreeNode 11 72 13 [7,1,9,11,4,0,6,0,2,3] [12] [] t200826 = true := by
  decide +kernel
def t174211 : CertTree := (.branch false t200868 [(2,t200869),(4,t200870)])
theorem t174211_ok : checkTreeNode 11 72 12 [6,1,0,9,0,4,11,8,2,3] [] [] t174211 = true := by
  dsimp only [t174211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200868_ok,t200869_ok,t200870_ok]
  decide +kernel
def t174210 : CertTree := (.branch false t200865 [(2,t200866),(6,t200867)])
theorem t174210_ok : checkTreeNode 11 72 12 [6,1,0,9,11,4,0,8,2,3] [] [] t174210 = true := by
  dsimp only [t174210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200865_ok,t200866_ok,t200867_ok]
  decide +kernel
def t174209 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t174209_ok : checkTreeNode 11 72 12 [6,1,11,9,0,4,0,8,2,3] [] [] t174209 = true := by
  decide +kernel
def t174208 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t174208_ok : checkTreeNode 11 72 12 [6,1,0,9,0,4,0,8,2,3] [11] [] t174208 = true := by
  decide +kernel
def t174207 : CertTree := (.conflictDup 4 6 7 9)
theorem t174207_ok : checkTreeNode 11 72 12 [6,1,0,10,9,4,8,11,2,3] [] [] t174207 = true := by
  decide +kernel
def t174206 : CertTree := (.conflictDup 1 3 5 7)
theorem t174206_ok : checkTreeNode 11 72 12 [6,1,11,10,9,4,8,0,2,3] [] [] t174206 = true := by
  decide +kernel
def t174205 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174205_ok : checkTreeNode 11 72 12 [6,1,0,10,9,4,8,0,2,3] [11] [] t174205 = true := by
  decide +kernel
def t174204 : CertTree := (.conflictDup 3 5 6 8)
theorem t174204_ok : checkTreeNode 11 72 12 [6,1,0,9,10,4,8,11,2,3] [] [] t174204 = true := by
  decide +kernel
def t174203 : CertTree := (.conflictDup 1 3 5 7)
theorem t174203_ok : checkTreeNode 11 72 12 [6,1,11,9,10,4,8,0,2,3] [] [] t174203 = true := by
  decide +kernel
def t174202 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174202_ok : checkTreeNode 11 72 12 [6,1,0,9,10,4,8,0,2,3] [11] [] t174202 = true := by
  decide +kernel
def t174201 : CertTree := (.advance 5 7 t200864)
theorem t174201_ok : checkTreeNode 11 72 12 [6,1,10,9,0,4,8,0,2,3] [] [] t174201 = true := by
  dsimp only [t174201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200864_ok]
  decide +kernel
def t174200 : CertTree := (.conflictDup 0 3 7 10)
theorem t174200_ok : checkTreeNode 11 72 12 [6,1,9,0,0,4,8,11,2,3] [] [] t174200 = true := by
  decide +kernel
def t174199 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t174199_ok : checkTreeNode 11 72 12 [6,1,9,0,11,4,8,0,2,3] [] [] t174199 = true := by
  decide +kernel
def t174198 : CertTree := (.advance 5 7 t200863)
theorem t174198_ok : checkTreeNode 11 72 12 [6,1,9,11,0,4,8,0,2,3] [] [] t174198 = true := by
  dsimp only [t174198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200863_ok]
  decide +kernel
def t174197 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t174197_ok : checkTreeNode 11 72 12 [6,1,9,0,0,4,8,0,2,3] [11] [] t174197 = true := by
  decide +kernel
def t174196 : CertTree := (.advance 4 6 t200862)
theorem t174196_ok : checkTreeNode 11 72 12 [6,1,0,10,8,4,0,9,2,3] [] [] t174196 = true := by
  dsimp only [t174196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200862_ok]
  decide +kernel
def t174195 : CertTree := (.conflictDup 5 7 7 9)
theorem t174195_ok : checkTreeNode 11 72 12 [6,1,0,10,8,4,9,11,2,3] [] [] t174195 = true := by
  decide +kernel
def t174194 : CertTree := (.conflictDup 2 4 4 7)
theorem t174194_ok : checkTreeNode 11 72 12 [6,1,11,10,8,4,9,0,2,3] [] [] t174194 = true := by
  decide +kernel
def t174193 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174193_ok : checkTreeNode 11 72 12 [6,1,0,10,8,4,9,0,2,3] [11] [] t174193 = true := by
  decide +kernel
def t174192 : CertTree := (.conflictDup 3 6 6 8)
theorem t174192_ok : checkTreeNode 11 72 12 [6,1,0,9,8,4,10,11,2,3] [] [] t174192 = true := by
  decide +kernel
def t174191 : CertTree := (.conflictDup 1 3 4 6)
theorem t174191_ok : checkTreeNode 11 72 12 [6,1,11,9,8,4,10,0,2,3] [] [] t174191 = true := by
  decide +kernel
def t174190 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174190_ok : checkTreeNode 11 72 12 [6,1,0,9,8,4,10,0,2,3] [11] [] t174190 = true := by
  decide +kernel
def t174189 : CertTree := (.conflictDup 0 3 7 10)
theorem t174189_ok : checkTreeNode 11 72 12 [6,1,9,0,8,4,0,11,2,3] [] [] t174189 = true := by
  decide +kernel
def t174188 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t174188_ok : checkTreeNode 11 72 12 [6,1,9,0,8,4,11,0,2,3] [] [] t174188 = true := by
  decide +kernel
def t174187 : CertTree := (.advance 4 6 t200861)
theorem t174187_ok : checkTreeNode 11 72 12 [6,1,9,11,8,4,0,0,2,3] [] [] t174187 = true := by
  dsimp only [t174187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200861_ok]
  decide +kernel
def t174186 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t174186_ok : checkTreeNode 11 72 12 [6,1,9,0,8,4,0,0,2,3] [11] [] t174186 = true := by
  decide +kernel
def t174185 : CertTree := (.conflictDup 4 6 7 10)
theorem t174185_ok : checkTreeNode 11 72 12 [6,1,0,8,11,4,9,10,2,3] [] [] t174185 = true := by
  decide +kernel
def t174184 : CertTree := (.conflictDup 1 3 7 9)
theorem t174184_ok : checkTreeNode 11 72 12 [6,1,11,8,0,4,9,10,2,3] [] [] t174184 = true := by
  decide +kernel
def t174183 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174183_ok : checkTreeNode 11 72 12 [6,1,0,8,0,4,9,10,2,3] [11] [] t174183 = true := by
  decide +kernel
def t174182 : CertTree := (.conflictDup 5 7 7 9)
theorem t174182_ok : checkTreeNode 11 72 12 [6,1,0,8,10,4,9,11,2,3] [] [] t174182 = true := by
  decide +kernel
def t174181 : CertTree := (.conflictDup 0 3 3 5)
theorem t174181_ok : checkTreeNode 11 72 12 [6,1,11,8,10,4,9,0,2,3] [] [] t174181 = true := by
  decide +kernel
def t174180 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174180_ok : checkTreeNode 11 72 12 [6,1,0,8,10,4,9,0,2,3] [11] [] t174180 = true := by
  decide +kernel
def t174179 : CertTree := (.branch false t200858 [(4,t200859),(7,t200860)])
theorem t174179_ok : checkTreeNode 11 72 12 [6,1,10,8,0,4,9,0,2,3] [] [] t174179 = true := by
  dsimp only [t174179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200858_ok,t200859_ok,t200860_ok]
  decide +kernel
def t174178 : CertTree := (.conflictDup 5 7 7 10)
theorem t174178_ok : checkTreeNode 11 72 12 [6,1,0,8,9,4,11,10,2,3] [] [] t174178 = true := by
  decide +kernel
def t174177 : CertTree := (.conflictDup 1 3 7 9)
theorem t174177_ok : checkTreeNode 11 72 12 [6,1,11,8,9,4,0,10,2,3] [] [] t174177 = true := by
  decide +kernel
def t174176 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174176_ok : checkTreeNode 11 72 12 [6,1,0,8,9,4,0,10,2,3] [11] [] t174176 = true := by
  decide +kernel
def t174175 : CertTree := (.conflictDup 4 6 7 9)
theorem t174175_ok : checkTreeNode 11 72 12 [6,1,0,8,9,4,10,11,2,3] [] [] t174175 = true := by
  decide +kernel
def t174174 : CertTree := (.advance 1 3 t200857)
theorem t174174_ok : checkTreeNode 11 72 12 [6,1,11,8,9,4,10,0,2,3] [] [] t174174 = true := by
  dsimp only [t174174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200857_ok]
  decide +kernel
def t174173 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174173_ok : checkTreeNode 11 72 12 [6,1,0,8,9,4,10,0,2,3] [11] [] t174173 = true := by
  decide +kernel
def t174172 : CertTree := (.conflictDup 0 3 7 10)
theorem t174172_ok : checkTreeNode 11 72 12 [6,1,9,8,0,4,0,11,2,3] [] [] t174172 = true := by
  decide +kernel
def t174171 : CertTree := (.branch false t200854 [(4,t200855),(7,t200856)])
theorem t174171_ok : checkTreeNode 11 72 12 [6,1,9,8,0,4,11,0,2,3] [] [] t174171 = true := by
  dsimp only [t174171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200854_ok,t200855_ok,t200856_ok]
  decide +kernel
def t174170 : CertTree := (.branch false t200851 [(6,t200852),(7,t200853)])
theorem t174170_ok : checkTreeNode 11 72 12 [6,1,9,8,11,4,0,0,2,3] [] [] t174170 = true := by
  dsimp only [t174170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200851_ok,t200852_ok,t200853_ok]
  decide +kernel
def t174169 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t174169_ok : checkTreeNode 11 72 12 [6,1,9,8,0,4,0,0,2,3] [11] [] t174169 = true := by
  decide +kernel
def t174168 : CertTree := (.dual 10001 [(1667,p 0x1a48841842082102),(3333,p 0x1a2108)] [])
theorem t174168_ok : checkTreeNode 11 72 12 [6,1,8,0,0,4,10,11,2,3] [] [] t174168 = true := by
  decide +kernel
def t174167 : CertTree := (.conflictDup 0 3 4 6)
theorem t174167_ok : checkTreeNode 11 72 12 [6,1,8,0,11,4,10,0,2,3] [] [] t174167 = true := by
  decide +kernel
def t174166 : CertTree := (.branch false t200848 [(4,t200849),(7,t200850)])
theorem t174166_ok : checkTreeNode 11 72 12 [6,1,8,11,0,4,10,0,2,3] [] [] t174166 = true := by
  dsimp only [t174166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200848_ok,t200849_ok,t200850_ok]
  decide +kernel
def t174165 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t174165_ok : checkTreeNode 11 72 12 [6,1,8,0,0,4,10,0,2,3] [11] [] t174165 = true := by
  decide +kernel
def t174164 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t174164_ok : checkTreeNode 11 72 12 [6,1,8,0,10,4,0,11,2,3] [] [] t174164 = true := by
  decide +kernel
def t174163 : CertTree := (.conflictDup 0 3 5 7)
theorem t174163_ok : checkTreeNode 11 72 12 [6,1,8,0,10,4,11,0,2,3] [] [] t174163 = true := by
  decide +kernel
def t174162 : CertTree := (.branch false t200845 [(6,t200846),(7,t200847)])
theorem t174162_ok : checkTreeNode 11 72 12 [6,1,8,11,10,4,0,0,2,3] [] [] t174162 = true := by
  dsimp only [t174162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200845_ok,t200846_ok,t200847_ok]
  decide +kernel
def t174161 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t174161_ok : checkTreeNode 11 72 12 [6,1,8,0,10,4,0,0,2,3] [11] [] t174161 = true := by
  decide +kernel
def t174160 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t174160_ok : checkTreeNode 11 72 12 [6,1,8,10,0,4,0,11,2,3] [] [] t174160 = true := by
  decide +kernel
def t174159 : CertTree := (.conflictDup 0 3 5 7)
theorem t174159_ok : checkTreeNode 11 72 12 [6,1,8,10,0,4,11,0,2,3] [] [] t174159 = true := by
  decide +kernel
def t174158 : CertTree := (.conflictDup 0 3 4 6)
theorem t174158_ok : checkTreeNode 11 72 12 [6,1,8,10,11,4,0,0,2,3] [] [] t174158 = true := by
  decide +kernel
def t174157 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t174157_ok : checkTreeNode 11 72 12 [6,1,8,10,0,4,0,0,2,3] [11] [] t174157 = true := by
  decide +kernel
def t174156 : CertTree := (.branch false t200842 [(2,t200843),(7,t200844)])
theorem t174156_ok : checkTreeNode 11 72 12 [8,1,0,10,4,7,6,0,2,3] [] [] t174156 = true := by
  dsimp only [t174156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200842_ok,t200843_ok,t200844_ok]
  decide +kernel
def t174155 : CertTree := (.advance 7 9 t200841)
theorem t174155_ok : checkTreeNode 11 72 12 [8,1,0,7,4,0,6,10,2,3] [] [] t174155 = true := by
  dsimp only [t174155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200841_ok]
  decide +kernel
def t174154 : CertTree := (.branch false t200838 [(2,t200839),(7,t200840)])
theorem t174154_ok : checkTreeNode 11 72 12 [8,1,0,7,4,10,6,0,2,3] [] [] t174154 = true := by
  dsimp only [t174154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200838_ok,t200839_ok,t200840_ok]
  decide +kernel
def t174153 : CertTree := (.branch false t200835 [(3,t200836),(7,t200837)])
theorem t174153_ok : checkTreeNode 11 72 12 [10,1,7,0,4,9,6,0,2,3] [] [] t174153 = true := by
  dsimp only [t174153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200835_ok,t200836_ok,t200837_ok]
  decide +kernel
def t174152 : CertTree := (.conflictDup 0 3 6 8)
theorem t174152_ok : checkTreeNode 11 72 12 [9,1,7,0,4,0,6,11,2,3] [] [] t174152 = true := by
  decide +kernel
def t174151 : CertTree := (.conflictDup 0 3 5 7)
theorem t174151_ok : checkTreeNode 11 72 12 [9,1,7,0,4,11,6,0,2,3] [] [] t174151 = true := by
  decide +kernel
def t174150 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t174150_ok : checkTreeNode 11 72 12 [9,1,7,11,4,0,6,0,2,3] [] [] t174150 = true := by
  decide +kernel
def t174149 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174149_ok : checkTreeNode 11 72 12 [9,1,7,0,4,0,6,0,2,3] [11] [] t174149 = true := by
  decide +kernel
def t174148 : CertTree := (.conflictDup 4 6 7 9)
theorem t174148_ok : checkTreeNode 11 72 12 [7,1,0,10,4,9,6,11,2,3] [] [] t174148 = true := by
  decide +kernel
def t174147 : CertTree := (.conflictDup 0 3 4 7)
theorem t174147_ok : checkTreeNode 11 72 12 [7,1,11,10,4,9,6,0,2,3] [] [] t174147 = true := by
  decide +kernel
def t174146 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174146_ok : checkTreeNode 11 72 12 [7,1,0,10,4,9,6,0,2,3] [11] [] t174146 = true := by
  decide +kernel
def t174145 : CertTree := (.branch false t200832 [(3,t200833),(7,t200834)])
theorem t174145_ok : checkTreeNode 11 72 12 [7,1,10,0,4,9,6,0,2,3] [] [] t174145 = true := by
  dsimp only [t174145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200832_ok,t200833_ok,t200834_ok]
  decide +kernel
def t174144 : CertTree := (.conflictDup 4 6 7 10)
theorem t174144_ok : checkTreeNode 11 72 12 [7,1,0,9,4,11,6,10,2,3] [] [] t174144 = true := by
  decide +kernel
def t174143 : CertTree := (.conflictDup 1 3 7 9)
theorem t174143_ok : checkTreeNode 11 72 12 [7,1,11,9,4,0,6,10,2,3] [] [] t174143 = true := by
  decide +kernel
def t174142 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174142_ok : checkTreeNode 11 72 12 [7,1,0,9,4,0,6,10,2,3] [11] [] t174142 = true := by
  decide +kernel
def t174141 : CertTree := (.conflictDup 5 7 7 10)
theorem t174141_ok : checkTreeNode 11 72 12 [7,1,0,9,4,10,6,11,2,3] [] [] t174141 = true := by
  decide +kernel
def t174140 : CertTree := (.conflictDup 2 4 4 7)
theorem t174140_ok : checkTreeNode 11 72 12 [7,1,11,9,4,10,6,0,2,3] [] [] t174140 = true := by
  decide +kernel
def t174139 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174139_ok : checkTreeNode 11 72 12 [7,1,0,9,4,10,6,0,2,3] [11] [] t174139 = true := by
  decide +kernel
def t174138 : CertTree := (.branch false t200829 [(5,t200830),(7,t200831)])
theorem t174138_ok : checkTreeNode 11 72 12 [7,1,10,9,4,0,6,0,2,3] [] [] t174138 = true := by
  dsimp only [t174138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200829_ok,t200830_ok,t200831_ok]
  decide +kernel
def t174137 : CertTree := (.conflictDup 0 3 6 8)
theorem t174137_ok : checkTreeNode 11 72 12 [7,1,9,0,4,0,6,11,2,3] [] [] t174137 = true := by
  decide +kernel
def t174136 : CertTree := (.conflictDup 0 3 5 7)
theorem t174136_ok : checkTreeNode 11 72 12 [7,1,9,0,4,11,6,0,2,3] [] [] t174136 = true := by
  decide +kernel
def t174135 : CertTree := (.branch false t200826 [(5,t200827),(7,t200828)])
theorem t174135_ok : checkTreeNode 11 72 12 [7,1,9,11,4,0,6,0,2,3] [] [] t174135 = true := by
  dsimp only [t174135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200826_ok,t200827_ok,t200828_ok]
  decide +kernel
def t174134 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174134_ok : checkTreeNode 11 72 12 [7,1,9,0,4,0,6,0,2,3] [11] [] t174134 = true := by
  decide +kernel
def t139458 : CertTree := (.branch false t174208 [(2,t174209),(4,t174210),(6,t174211)])
theorem t139458_ok : checkTreeNode 11 72 11 [6,1,0,9,0,4,0,8,2,3] [] [] t139458 = true := by
  dsimp only [t139458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174208_ok,t174209_ok,t174210_ok,t174211_ok]
  decide +kernel
def t139457 : CertTree := (.conflictDup 5 7 7 9)
theorem t139457_ok : checkTreeNode 11 72 11 [6,1,0,0,9,4,8,10,2,3] [] [] t139457 = true := by
  decide +kernel
def t139456 : CertTree := (.branch false t174205 [(2,t174206),(7,t174207)])
theorem t139456_ok : checkTreeNode 11 72 11 [6,1,0,10,9,4,8,0,2,3] [] [] t139456 = true := by
  dsimp only [t139456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174205_ok,t174206_ok,t174207_ok]
  decide +kernel
def t139455 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t139455_ok : checkTreeNode 11 72 11 [6,1,10,0,9,4,8,0,2,3] [] [] t139455 = true := by
  decide +kernel
def t139454 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139454_ok : checkTreeNode 11 72 11 [6,1,0,0,9,4,8,0,2,3] [10] [] t139454 = true := by
  decide +kernel
def t139453 : CertTree := (.conflictDup 5 7 7 9)
theorem t139453_ok : checkTreeNode 11 72 11 [6,1,0,9,0,4,8,10,2,3] [] [] t139453 = true := by
  decide +kernel
def t139452 : CertTree := (.branch false t174202 [(2,t174203),(7,t174204)])
theorem t139452_ok : checkTreeNode 11 72 11 [6,1,0,9,10,4,8,0,2,3] [] [] t139452 = true := by
  dsimp only [t139452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174202_ok,t174203_ok,t174204_ok]
  decide +kernel
def t139451 : CertTree := (.advance 1 3 t174201)
theorem t139451_ok : checkTreeNode 11 72 11 [6,1,10,9,0,4,8,0,2,3] [] [] t139451 = true := by
  dsimp only [t139451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174201_ok]
  decide +kernel
def t139450 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139450_ok : checkTreeNode 11 72 11 [6,1,0,9,0,4,8,0,2,3] [10] [] t139450 = true := by
  decide +kernel
def t139449 : CertTree := (.branch false t174197 [(3,t174198),(4,t174199),(7,t174200)])
theorem t139449_ok : checkTreeNode 11 72 11 [6,1,9,0,0,4,8,0,2,3] [] [] t139449 = true := by
  dsimp only [t139449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174197_ok,t174198_ok,t174199_ok,t174200_ok]
  decide +kernel
def t139448 : CertTree := (.conflictDup 5 7 7 10)
theorem t139448_ok : checkTreeNode 11 72 11 [6,1,0,0,8,4,10,9,2,3] [] [] t139448 = true := by
  decide +kernel
def t139447 : CertTree := (.advance 7 9 t174196)
theorem t139447_ok : checkTreeNode 11 72 11 [6,1,0,10,8,4,0,9,2,3] [] [] t139447 = true := by
  dsimp only [t139447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174196_ok]
  decide +kernel
def t139446 : CertTree := (.conflictDup 1 3 7 9)
theorem t139446_ok : checkTreeNode 11 72 11 [6,1,10,0,8,4,0,9,2,3] [] [] t139446 = true := by
  decide +kernel
def t139445 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139445_ok : checkTreeNode 11 72 11 [6,1,0,0,8,4,0,9,2,3] [10] [] t139445 = true := by
  decide +kernel
def t139444 : CertTree := (.conflictDup 4 6 7 9)
theorem t139444_ok : checkTreeNode 11 72 11 [6,1,0,0,8,4,9,10,2,3] [] [] t139444 = true := by
  decide +kernel
def t139443 : CertTree := (.branch false t174193 [(2,t174194),(7,t174195)])
theorem t139443_ok : checkTreeNode 11 72 11 [6,1,0,10,8,4,9,0,2,3] [] [] t139443 = true := by
  dsimp only [t139443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174193_ok,t174194_ok,t174195_ok]
  decide +kernel
def t139442 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t139442_ok : checkTreeNode 11 72 11 [6,1,10,0,8,4,9,0,2,3] [] [] t139442 = true := by
  decide +kernel
def t139441 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139441_ok : checkTreeNode 11 72 11 [6,1,0,0,8,4,9,0,2,3] [10] [] t139441 = true := by
  decide +kernel
def t139440 : CertTree := (.conflictDup 4 6 7 9)
theorem t139440_ok : checkTreeNode 11 72 11 [6,1,0,9,8,4,0,10,2,3] [] [] t139440 = true := by
  decide +kernel
def t139439 : CertTree := (.branch false t174190 [(2,t174191),(7,t174192)])
theorem t139439_ok : checkTreeNode 11 72 11 [6,1,0,9,8,4,10,0,2,3] [] [] t139439 = true := by
  dsimp only [t139439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174190_ok,t174191_ok,t174192_ok]
  decide +kernel
def t139438 : CertTree := (.conflictDup 0 3 3 5)
theorem t139438_ok : checkTreeNode 11 72 11 [6,1,10,9,8,4,0,0,2,3] [] [] t139438 = true := by
  decide +kernel
def t139437 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139437_ok : checkTreeNode 11 72 11 [6,1,0,9,8,4,0,0,2,3] [10] [] t139437 = true := by
  decide +kernel
def t139436 : CertTree := (.branch false t174186 [(3,t174187),(6,t174188),(7,t174189)])
theorem t139436_ok : checkTreeNode 11 72 11 [6,1,9,0,8,4,0,0,2,3] [] [] t139436 = true := by
  dsimp only [t139436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174186_ok,t174187_ok,t174188_ok,t174189_ok]
  decide +kernel
def t139435 : CertTree := (.conflictDup 5 7 7 10)
theorem t139435_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,10,9,2,3] [] [] t139435 = true := by
  decide +kernel
def t139434 : CertTree := (.conflictDup 4 6 7 10)
theorem t139434_ok : checkTreeNode 11 72 11 [6,1,0,8,10,4,0,9,2,3] [] [] t139434 = true := by
  decide +kernel
def t139433 : CertTree := (.conflictDup 1 3 7 9)
theorem t139433_ok : checkTreeNode 11 72 11 [6,1,10,8,0,4,0,9,2,3] [] [] t139433 = true := by
  decide +kernel
def t139432 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139432_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,0,9,2,3] [10] [] t139432 = true := by
  decide +kernel
def t139431 : CertTree := (.branch false t174183 [(2,t174184),(4,t174185)])
theorem t139431_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,9,10,2,3] [] [] t139431 = true := by
  dsimp only [t139431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174183_ok,t174184_ok,t174185_ok]
  decide +kernel
def t139430 : CertTree := (.branch false t174180 [(2,t174181),(7,t174182)])
theorem t139430_ok : checkTreeNode 11 72 11 [6,1,0,8,10,4,9,0,2,3] [] [] t139430 = true := by
  dsimp only [t139430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174180_ok,t174181_ok,t174182_ok]
  decide +kernel
def t139429 : CertTree := (.advance 1 3 t174179)
theorem t139429_ok : checkTreeNode 11 72 11 [6,1,10,8,0,4,9,0,2,3] [] [] t139429 = true := by
  dsimp only [t139429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174179_ok]
  decide +kernel
def t139428 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139428_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,9,0,2,3] [10] [] t139428 = true := by
  decide +kernel
def t139427 : CertTree := (.branch false t174176 [(2,t174177),(6,t174178)])
theorem t139427_ok : checkTreeNode 11 72 11 [6,1,0,8,9,4,0,10,2,3] [] [] t139427 = true := by
  dsimp only [t139427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174176_ok,t174177_ok,t174178_ok]
  decide +kernel
def t139426 : CertTree := (.branch false t174173 [(2,t174174),(7,t174175)])
theorem t139426_ok : checkTreeNode 11 72 11 [6,1,0,8,9,4,10,0,2,3] [] [] t139426 = true := by
  dsimp only [t139426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174173_ok,t174174_ok,t174175_ok]
  decide +kernel
def t139425 : CertTree := (.conflictDup 0 3 3 5)
theorem t139425_ok : checkTreeNode 11 72 11 [6,1,10,8,9,4,0,0,2,3] [] [] t139425 = true := by
  decide +kernel
def t139424 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139424_ok : checkTreeNode 11 72 11 [6,1,0,8,9,4,0,0,2,3] [10] [] t139424 = true := by
  decide +kernel
def t139423 : CertTree := (.branch false t174169 [(4,t174170),(6,t174171),(7,t174172)])
theorem t139423_ok : checkTreeNode 11 72 11 [6,1,9,8,0,4,0,0,2,3] [] [] t139423 = true := by
  dsimp only [t139423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174169_ok,t174170_ok,t174171_ok,t174172_ok]
  decide +kernel
def t139422 : CertTree := (.conflictDup 0 3 7 10)
theorem t139422_ok : checkTreeNode 11 72 11 [6,1,8,0,0,4,0,10,2,3] [] [] t139422 = true := by
  decide +kernel
def t139421 : CertTree := (.branch false t174165 [(3,t174166),(4,t174167),(7,t174168)])
theorem t139421_ok : checkTreeNode 11 72 11 [6,1,8,0,0,4,10,0,2,3] [] [] t139421 = true := by
  dsimp only [t139421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174165_ok,t174166_ok,t174167_ok,t174168_ok]
  decide +kernel
def t139420 : CertTree := (.branch false t174161 [(3,t174162),(6,t174163),(7,t174164)])
theorem t139420_ok : checkTreeNode 11 72 11 [6,1,8,0,10,4,0,0,2,3] [] [] t139420 = true := by
  dsimp only [t139420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174161_ok,t174162_ok,t174163_ok,t174164_ok]
  decide +kernel
def t139419 : CertTree := (.branch false t174157 [(4,t174158),(6,t174159),(7,t174160)])
theorem t139419_ok : checkTreeNode 11 72 11 [6,1,8,10,0,4,0,0,2,3] [] [] t139419 = true := by
  dsimp only [t139419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174157_ok,t174158_ok,t174159_ok,t174160_ok]
  decide +kernel
def t139418 : CertTree := (.dual 30 [(1,p 0x55528e62278c41852082902),(2,p 0x55520e61e68a41842082102),(2,p 0x54f1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t139418_ok : checkTreeNode 11 72 11 [6,1,8,0,0,4,0,0,2,3] [10] [] t139418 = true := by
  decide +kernel
def t139417 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t139417_ok : checkTreeNode 11 72 11 [8,1,0,0,4,7,6,10,2,3] [] [] t139417 = true := by
  decide +kernel
def t139416 : CertTree := (.advance 4 6 t174156)
theorem t139416_ok : checkTreeNode 11 72 11 [8,1,0,10,4,7,6,0,2,3] [] [] t139416 = true := by
  dsimp only [t139416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174156_ok]
  decide +kernel
def t139415 : CertTree := (.conflictDup 1 3 4 6)
theorem t139415_ok : checkTreeNode 11 72 11 [8,1,10,0,4,7,6,0,2,3] [] [] t139415 = true := by
  decide +kernel
def t139414 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139414_ok : checkTreeNode 11 72 11 [8,1,0,0,4,7,6,0,2,3] [10] [] t139414 = true := by
  decide +kernel
def t139413 : CertTree := (.advance 3 5 t174155)
theorem t139413_ok : checkTreeNode 11 72 11 [8,1,0,7,4,0,6,10,2,3] [] [] t139413 = true := by
  dsimp only [t139413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174155_ok]
  decide +kernel
def t139412 : CertTree := (.advance 3 5 t174154)
theorem t139412_ok : checkTreeNode 11 72 11 [8,1,0,7,4,10,6,0,2,3] [] [] t139412 = true := by
  dsimp only [t139412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174154_ok]
  decide +kernel
def t139411 : CertTree := (.conflictDup 1 3 3 5)
theorem t139411_ok : checkTreeNode 11 72 11 [8,1,10,7,4,0,6,0,2,3] [] [] t139411 = true := by
  decide +kernel
def t139410 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139410_ok : checkTreeNode 11 72 11 [8,1,0,7,4,0,6,0,2,3] [10] [] t139410 = true := by
  decide +kernel
def t139409 : CertTree := (.conflictDup 5 7 7 10)
theorem t139409_ok : checkTreeNode 11 72 11 [0,1,7,0,4,9,6,10,2,3] [] [] t139409 = true := by
  decide +kernel
def t139408 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t139408_ok : checkTreeNode 11 72 11 [0,1,7,10,4,9,6,0,2,3] [] [] t139408 = true := by
  decide +kernel
def t139407 : CertTree := (.advance 0 2 t174153)
theorem t139407_ok : checkTreeNode 11 72 11 [10,1,7,0,4,9,6,0,2,3] [] [] t139407 = true := by
  dsimp only [t139407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174153_ok]
  decide +kernel
def t139406 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t139406_ok : checkTreeNode 11 72 11 [0,1,7,0,4,9,6,0,2,3] [10] [] t139406 = true := by
  decide +kernel
def t139405 : CertTree := (.branch false t174149 [(3,t174150),(5,t174151),(7,t174152)])
theorem t139405_ok : checkTreeNode 11 72 11 [9,1,7,0,4,0,6,0,2,3] [] [] t139405 = true := by
  dsimp only [t139405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174149_ok,t174150_ok,t174151_ok,t174152_ok]
  decide +kernel
def t139404 : CertTree := (.conflictDup 5 7 7 10)
theorem t139404_ok : checkTreeNode 11 72 11 [7,1,0,0,4,9,6,10,2,3] [] [] t139404 = true := by
  decide +kernel
def t139403 : CertTree := (.branch false t174146 [(2,t174147),(7,t174148)])
theorem t139403_ok : checkTreeNode 11 72 11 [7,1,0,10,4,9,6,0,2,3] [] [] t139403 = true := by
  dsimp only [t139403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174146_ok,t174147_ok,t174148_ok]
  decide +kernel
def t139402 : CertTree := (.advance 1 3 t174145)
theorem t139402_ok : checkTreeNode 11 72 11 [7,1,10,0,4,9,6,0,2,3] [] [] t139402 = true := by
  dsimp only [t139402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174145_ok]
  decide +kernel
def t139401 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139401_ok : checkTreeNode 11 72 11 [7,1,0,0,4,9,6,0,2,3] [10] [] t139401 = true := by
  decide +kernel
def t139400 : CertTree := (.branch false t174142 [(2,t174143),(5,t174144)])
theorem t139400_ok : checkTreeNode 11 72 11 [7,1,0,9,4,0,6,10,2,3] [] [] t139400 = true := by
  dsimp only [t139400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174142_ok,t174143_ok,t174144_ok]
  decide +kernel
def t139399 : CertTree := (.branch false t174139 [(2,t174140),(7,t174141)])
theorem t139399_ok : checkTreeNode 11 72 11 [7,1,0,9,4,10,6,0,2,3] [] [] t139399 = true := by
  dsimp only [t139399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174139_ok,t174140_ok,t174141_ok]
  decide +kernel
def t139398 : CertTree := (.advance 1 3 t174138)
theorem t139398_ok : checkTreeNode 11 72 11 [7,1,10,9,4,0,6,0,2,3] [] [] t139398 = true := by
  dsimp only [t139398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174138_ok]
  decide +kernel
def t139397 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139397_ok : checkTreeNode 11 72 11 [7,1,0,9,4,0,6,0,2,3] [10] [] t139397 = true := by
  decide +kernel
def t139396 : CertTree := (.branch false t174134 [(3,t174135),(5,t174136),(7,t174137)])
theorem t139396_ok : checkTreeNode 11 72 11 [7,1,9,0,4,0,6,0,2,3] [] [] t139396 = true := by
  dsimp only [t139396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174134_ok,t174135_ok,t174136_ok,t174137_ok]
  decide +kernel
def t100359 : CertTree := (.conflictDup 5 7 7 10)
theorem t100359_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,9,8,2,3] [] [] t100359 = true := by
  decide +kernel
def t100358 : CertTree := (.conflictDup 4 6 7 10)
theorem t100358_ok : checkTreeNode 11 72 10 [6,1,0,0,9,4,0,8,2,3] [] [] t100358 = true := by
  decide +kernel
def t100357 : CertTree := (.advance 7 9 t139458)
theorem t100357_ok : checkTreeNode 11 72 10 [6,1,0,9,0,4,0,8,2,3] [] [] t100357 = true := by
  dsimp only [t100357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139458_ok]
  decide +kernel
def t100356 : CertTree := (.conflictDup 1 3 7 9)
theorem t100356_ok : checkTreeNode 11 72 10 [6,1,9,0,0,4,0,8,2,3] [] [] t100356 = true := by
  decide +kernel
def t100355 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t100355_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,0,8,2,3] [9] [] t100355 = true := by
  decide +kernel
def t100354 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(2,p 0x162108)] [])
theorem t100354_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,8,9,2,3] [] [] t100354 = true := by
  decide +kernel
def t100353 : CertTree := (.branch false t139454 [(2,t139455),(3,t139456),(7,t139457)])
theorem t100353_ok : checkTreeNode 11 72 10 [6,1,0,0,9,4,8,0,2,3] [] [] t100353 = true := by
  dsimp only [t100353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139454_ok,t139455_ok,t139456_ok,t139457_ok]
  decide +kernel
def t100352 : CertTree := (.branch false t139450 [(2,t139451),(4,t139452),(7,t139453)])
theorem t100352_ok : checkTreeNode 11 72 10 [6,1,0,9,0,4,8,0,2,3] [] [] t100352 = true := by
  dsimp only [t100352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139450_ok,t139451_ok,t139452_ok,t139453_ok]
  decide +kernel
def t100351 : CertTree := (.advance 1 3 t139449)
theorem t100351_ok : checkTreeNode 11 72 10 [6,1,9,0,0,4,8,0,2,3] [] [] t100351 = true := by
  dsimp only [t100351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139449_ok]
  decide +kernel
def t100350 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100350_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,8,0,2,3] [9] [] t100350 = true := by
  decide +kernel
def t100349 : CertTree := (.branch false t139445 [(2,t139446),(3,t139447),(6,t139448)])
theorem t100349_ok : checkTreeNode 11 72 10 [6,1,0,0,8,4,0,9,2,3] [] [] t100349 = true := by
  dsimp only [t100349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139445_ok,t139446_ok,t139447_ok,t139448_ok]
  decide +kernel
def t100348 : CertTree := (.branch false t139441 [(2,t139442),(3,t139443),(7,t139444)])
theorem t100348_ok : checkTreeNode 11 72 10 [6,1,0,0,8,4,9,0,2,3] [] [] t100348 = true := by
  dsimp only [t100348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139441_ok,t139442_ok,t139443_ok,t139444_ok]
  decide +kernel
def t100347 : CertTree := (.branch false t139437 [(2,t139438),(6,t139439),(7,t139440)])
theorem t100347_ok : checkTreeNode 11 72 10 [6,1,0,9,8,4,0,0,2,3] [] [] t100347 = true := by
  dsimp only [t100347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139437_ok,t139438_ok,t139439_ok,t139440_ok]
  decide +kernel
def t100346 : CertTree := (.advance 1 3 t139436)
theorem t100346_ok : checkTreeNode 11 72 10 [6,1,9,0,8,4,0,0,2,3] [] [] t100346 = true := by
  dsimp only [t100346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139436_ok]
  decide +kernel
def t100345 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100345_ok : checkTreeNode 11 72 10 [6,1,0,0,8,4,0,0,2,3] [9] [] t100345 = true := by
  decide +kernel
def t100344 : CertTree := (.branch false t139432 [(2,t139433),(4,t139434),(6,t139435)])
theorem t100344_ok : checkTreeNode 11 72 10 [6,1,0,8,0,4,0,9,2,3] [] [] t100344 = true := by
  dsimp only [t100344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139432_ok,t139433_ok,t139434_ok,t139435_ok]
  decide +kernel
def t100343 : CertTree := (.branch false t139428 [(2,t139429),(4,t139430),(7,t139431)])
theorem t100343_ok : checkTreeNode 11 72 10 [6,1,0,8,0,4,9,0,2,3] [] [] t100343 = true := by
  dsimp only [t100343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139428_ok,t139429_ok,t139430_ok,t139431_ok]
  decide +kernel
def t100342 : CertTree := (.branch false t139424 [(2,t139425),(6,t139426),(7,t139427)])
theorem t100342_ok : checkTreeNode 11 72 10 [6,1,0,8,9,4,0,0,2,3] [] [] t100342 = true := by
  dsimp only [t100342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139424_ok,t139425_ok,t139426_ok,t139427_ok]
  decide +kernel
def t100341 : CertTree := (.advance 1 3 t139423)
theorem t100341_ok : checkTreeNode 11 72 10 [6,1,9,8,0,4,0,0,2,3] [] [] t100341 = true := by
  dsimp only [t100341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139423_ok]
  decide +kernel
def t100340 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100340_ok : checkTreeNode 11 72 10 [6,1,0,8,0,4,0,0,2,3] [9] [] t100340 = true := by
  decide +kernel
def t100339 : CertTree := (.branch false t139418 [(3,t139419),(4,t139420),(6,t139421),(7,t139422)])
theorem t100339_ok : checkTreeNode 11 72 10 [6,1,8,0,0,4,0,0,2,3] [] [] t100339 = true := by
  dsimp only [t100339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139418_ok,t139419_ok,t139420_ok,t139421_ok,t139422_ok]
  decide +kernel
def t100338 : CertTree := (.branch false t139414 [(2,t139415),(3,t139416),(7,t139417)])
theorem t100338_ok : checkTreeNode 11 72 10 [8,1,0,0,4,7,6,0,2,3] [] [] t100338 = true := by
  dsimp only [t100338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139414_ok,t139415_ok,t139416_ok,t139417_ok]
  decide +kernel
def t100337 : CertTree := (.branch false t139410 [(2,t139411),(5,t139412),(7,t139413)])
theorem t100337_ok : checkTreeNode 11 72 10 [8,1,0,7,4,0,6,0,2,3] [] [] t100337 = true := by
  dsimp only [t100337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139410_ok,t139411_ok,t139412_ok,t139413_ok]
  decide +kernel
def t100336 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t100336_ok : checkTreeNode 11 72 10 [0,1,7,0,4,0,6,9,2,3] [] [] t100336 = true := by
  decide +kernel
def t100335 : CertTree := (.branch false t139406 [(0,t139407),(3,t139408),(7,t139409)])
theorem t100335_ok : checkTreeNode 11 72 10 [0,1,7,0,4,9,6,0,2,3] [] [] t100335 = true := by
  dsimp only [t100335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139406_ok,t139407_ok,t139408_ok,t139409_ok]
  decide +kernel
def t100334 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t100334_ok : checkTreeNode 11 72 10 [0,1,7,9,4,0,6,0,2,3] [] [] t100334 = true := by
  decide +kernel
def t100333 : CertTree := (.advance 0 2 t139405)
theorem t100333_ok : checkTreeNode 11 72 10 [9,1,7,0,4,0,6,0,2,3] [] [] t100333 = true := by
  dsimp only [t100333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139405_ok]
  decide +kernel
def t100332 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t100332_ok : checkTreeNode 11 72 10 [0,1,7,0,4,0,6,0,2,3] [9] [] t100332 = true := by
  decide +kernel
def t100331 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t100331_ok : checkTreeNode 11 72 10 [7,1,0,0,4,0,6,9,2,3] [] [] t100331 = true := by
  decide +kernel
def t100330 : CertTree := (.branch false t139401 [(2,t139402),(3,t139403),(7,t139404)])
theorem t100330_ok : checkTreeNode 11 72 10 [7,1,0,0,4,9,6,0,2,3] [] [] t100330 = true := by
  dsimp only [t100330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139401_ok,t139402_ok,t139403_ok,t139404_ok]
  decide +kernel
def t100329 : CertTree := (.branch false t139397 [(2,t139398),(5,t139399),(7,t139400)])
theorem t100329_ok : checkTreeNode 11 72 10 [7,1,0,9,4,0,6,0,2,3] [] [] t100329 = true := by
  dsimp only [t100329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139397_ok,t139398_ok,t139399_ok,t139400_ok]
  decide +kernel
def t100328 : CertTree := (.advance 1 3 t139396)
theorem t100328_ok : checkTreeNode 11 72 10 [7,1,9,0,4,0,6,0,2,3] [] [] t100328 = true := by
  dsimp only [t100328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139396_ok]
  decide +kernel
def t100327 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100327_ok : checkTreeNode 11 72 10 [7,1,0,0,4,0,6,0,2,3] [9] [] t100327 = true := by
  decide +kernel
def t61964 : CertTree := (.branch false t100355 [(2,t100356),(3,t100357),(4,t100358),(6,t100359)])
theorem t61964_ok : checkTreeNode 11 72 9 [6,1,0,0,0,4,0,8,2,3] [] [] t61964 = true := by
  dsimp only [t61964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100355_ok,t100356_ok,t100357_ok,t100358_ok,t100359_ok]
  decide +kernel
def t61963 : CertTree := (.branch false t100350 [(2,t100351),(3,t100352),(4,t100353),(7,t100354)])
theorem t61963_ok : checkTreeNode 11 72 9 [6,1,0,0,0,4,8,0,2,3] [] [] t61963 = true := by
  dsimp only [t61963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100350_ok,t100351_ok,t100352_ok,t100353_ok,t100354_ok]
  decide +kernel
def t61962 : CertTree := (.branch false t100345 [(2,t100346),(3,t100347),(6,t100348),(7,t100349)])
theorem t61962_ok : checkTreeNode 11 72 9 [6,1,0,0,8,4,0,0,2,3] [] [] t61962 = true := by
  dsimp only [t61962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100345_ok,t100346_ok,t100347_ok,t100348_ok,t100349_ok]
  decide +kernel
def t61961 : CertTree := (.branch false t100340 [(2,t100341),(4,t100342),(6,t100343),(7,t100344)])
theorem t61961_ok : checkTreeNode 11 72 9 [6,1,0,8,0,4,0,0,2,3] [] [] t61961 = true := by
  dsimp only [t61961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100340_ok,t100341_ok,t100342_ok,t100343_ok,t100344_ok]
  decide +kernel
def t61960 : CertTree := (.advance 1 3 t100339)
theorem t61960_ok : checkTreeNode 11 72 9 [6,1,8,0,0,4,0,0,2,3] [] [] t61960 = true := by
  dsimp only [t61960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100339_ok]
  decide +kernel
def t61959 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61959_ok : checkTreeNode 11 72 9 [6,1,0,0,0,4,0,0,2,3] [8] [] t61959 = true := by
  decide +kernel
def t61958 : CertTree := (.conflictDup 5 7 7 10)
theorem t61958_ok : checkTreeNode 11 72 9 [0,1,0,0,4,7,6,8,2,3] [] [] t61958 = true := by
  decide +kernel
def t61957 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61957_ok : checkTreeNode 11 72 9 [0,1,0,8,4,7,6,0,2,3] [] [] t61957 = true := by
  decide +kernel
def t61956 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t61956_ok : checkTreeNode 11 72 9 [0,1,8,0,4,7,6,0,2,3] [] [] t61956 = true := by
  decide +kernel
def t61955 : CertTree := (.advance 0 2 t100338)
theorem t61955_ok : checkTreeNode 11 72 9 [8,1,0,0,4,7,6,0,2,3] [] [] t61955 = true := by
  dsimp only [t61955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100338_ok]
  decide +kernel
def t61954 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t61954_ok : checkTreeNode 11 72 9 [0,1,0,0,4,7,6,0,2,3] [8] [] t61954 = true := by
  decide +kernel
def t61953 : CertTree := (.dual 10000 [(455,p 0x98c62863104883109),(227,p 0x88c62863104883109),(454,p 0x88c62863104883107),(1819,p 0x3463143863105),(227,p 0xc6305)] [])
theorem t61953_ok : checkTreeNode 11 72 9 [0,1,0,7,4,0,6,8,2,3] [] [] t61953 = true := by
  decide +kernel
def t61952 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61952_ok : checkTreeNode 11 72 9 [0,1,0,7,4,8,6,0,2,3] [] [] t61952 = true := by
  decide +kernel
def t61951 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61951_ok : checkTreeNode 11 72 9 [0,1,8,7,4,0,6,0,2,3] [] [] t61951 = true := by
  decide +kernel
def t61950 : CertTree := (.advance 0 2 t100337)
theorem t61950_ok : checkTreeNode 11 72 9 [8,1,0,7,4,0,6,0,2,3] [] [] t61950 = true := by
  dsimp only [t61950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100337_ok]
  decide +kernel
def t61949 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61949_ok : checkTreeNode 11 72 9 [0,1,0,7,4,0,6,0,2,3] [8] [] t61949 = true := by
  decide +kernel
def t61948 : CertTree := (.branch false t100332 [(0,t100333),(3,t100334),(5,t100335),(7,t100336)])
theorem t61948_ok : checkTreeNode 11 72 9 [0,1,7,0,4,0,6,0,2,3] [] [] t61948 = true := by
  dsimp only [t61948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100332_ok,t100333_ok,t100334_ok,t100335_ok,t100336_ok]
  decide +kernel
def t61947 : CertTree := (.branch false t100327 [(2,t100328),(3,t100329),(5,t100330),(7,t100331)])
theorem t61947_ok : checkTreeNode 11 72 9 [7,1,0,0,4,0,6,0,2,3] [] [] t61947 = true := by
  dsimp only [t61947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100327_ok,t100328_ok,t100329_ok,t100330_ok,t100331_ok]
  decide +kernel
def t31708 : CertTree := (.branch false t61959 [(2,t61960),(3,t61961),(4,t61962),(6,t61963),(7,t61964)])
theorem t31708_ok : checkTreeNode 11 72 8 [6,1,0,0,0,4,0,0,2,3] [] [] t31708 = true := by
  dsimp only [t31708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61959_ok,t61960_ok,t61961_ok,t61962_ok,t61963_ok,t61964_ok]
  decide +kernel
def t31707 : CertTree := (.dual 10000 [(455,p 0x1318c51a4883109),(227,p 0x1118c51a4883109),(454,p 0x1118c51a4883107),(1591,p 0xd18c5163863105),(228,p 0xd18c5123863105),(227,p 0x18c6084205)] [])
theorem t31707_ok : checkTreeNode 11 72 8 [0,1,0,0,4,0,6,7,2,3] [] [] t31707 = true := by
  decide +kernel
def t31706 : CertTree := (.branch false t61954 [(0,t61955),(2,t61956),(3,t61957),(7,t61958)])
theorem t31706_ok : checkTreeNode 11 72 8 [0,1,0,0,4,7,6,0,2,3] [] [] t31706 = true := by
  dsimp only [t31706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61954_ok,t61955_ok,t61956_ok,t61957_ok,t61958_ok]
  decide +kernel
def t31705 : CertTree := (.branch false t61949 [(0,t61950),(2,t61951),(5,t61952),(7,t61953)])
theorem t31705_ok : checkTreeNode 11 72 8 [0,1,0,7,4,0,6,0,2,3] [] [] t31705 = true := by
  dsimp only [t31705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61949_ok,t61950_ok,t61951_ok,t61952_ok,t61953_ok]
  decide +kernel
def t31704 : CertTree := (.advance 1 3 t61948)
theorem t31704_ok : checkTreeNode 11 72 8 [0,1,7,0,4,0,6,0,2,3] [] [] t31704 = true := by
  dsimp only [t31704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61948_ok]
  decide +kernel
def t31703 : CertTree := (.advance 0 2 t61947)
theorem t31703_ok : checkTreeNode 11 72 8 [7,1,0,0,4,0,6,0,2,3] [] [] t31703 = true := by
  dsimp only [t31703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61947_ok]
  decide +kernel
def t31702 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t31702_ok : checkTreeNode 11 72 8 [0,1,0,0,4,0,6,0,2,3] [7] [] t31702 = true := by
  decide +kernel
def t13303 : CertTree := (.advance 0 2 t31708)
theorem t13303_ok : checkTreeNode 11 72 7 [6,1,0,0,0,4,0,0,2,3] [] [] t13303 = true := by
  dsimp only [t13303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31708_ok]
  decide +kernel
def t13302 : CertTree := (.dual 30 [(1,p 0x1554a39889e68a310b),(2,p 0x1554839879a5883109),(2,p 0x153c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t13302_ok : checkTreeNode 11 72 7 [0,1,0,0,0,4,0,0,2,3] [6] [] t13302 = true := by
  decide +kernel
def t13301 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t13301_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,0,6,2,3] [] [] t13301 = true := by
  decide +kernel
def t13300 : CertTree := (.branch false t31702 [(0,t31703),(2,t31704),(3,t31705),(5,t31706),(7,t31707)])
theorem t13300_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,6,0,2,3] [] [] t13300 = true := by
  dsimp only [t13300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31702_ok,t31703_ok,t31704_ok,t31705_ok,t31706_ok,t31707_ok]
  decide +kernel
end Pure11L72
