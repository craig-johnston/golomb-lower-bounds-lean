import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221315 : CertTree := (.conflictDup 0 3 7 10)
theorem t221315_ok : checkTreeNode 11 72 15 [1,9,12,7,11,2,4,14,5,3] [] [] t221315 = true := by
  decide +kernel
def t221314 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a)] [])
theorem t221314_ok : checkTreeNode 11 72 15 [1,9,12,7,11,2,4,0,5,3] [14] [] t221314 = true := by
  decide +kernel
def t221313 : CertTree := (.conflictDup 2 5 7 10)
theorem t221313_ok : checkTreeNode 11 72 15 [1,9,7,5,13,2,4,14,8,3] [] [] t221313 = true := by
  decide +kernel
def t221312 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221312_ok : checkTreeNode 11 72 15 [1,9,7,5,13,2,4,0,8,3] [14] [] t221312 = true := by
  decide +kernel
def t209933 : CertTree := (.branch false t221314 [(7,t221315)])
theorem t209933_ok : checkTreeNode 11 72 14 [1,9,12,7,11,2,4,0,5,3] [] [] t209933 = true := by
  dsimp only [t209933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221314_ok,t221315_ok]
  decide +kernel
def t209932 : CertTree := (.conflictDup 1 4 7 9)
theorem t209932_ok : checkTreeNode 11 72 14 [1,9,7,5,0,2,4,13,8,3] [] [] t209932 = true := by
  decide +kernel
def t209931 : CertTree := (.branch false t221312 [(7,t221313)])
theorem t209931_ok : checkTreeNode 11 72 14 [1,9,7,5,13,2,4,0,8,3] [] [] t209931 = true := by
  dsimp only [t209931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221312_ok,t221313_ok]
  decide +kernel
def t209930 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209930_ok : checkTreeNode 11 72 14 [1,9,7,5,0,2,4,0,8,3] [13] [] t209930 = true := by
  decide +kernel
def t209929 : CertTree := (.conflictDup 1 4 7 9)
theorem t209929_ok : checkTreeNode 11 72 14 [1,9,5,7,0,2,4,13,8,3] [] [] t209929 = true := by
  decide +kernel
def t209928 : CertTree := (.conflictDup 0 3 4 6)
theorem t209928_ok : checkTreeNode 11 72 14 [1,9,5,7,13,2,4,0,8,3] [] [] t209928 = true := by
  decide +kernel
def t209927 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209927_ok : checkTreeNode 11 72 14 [1,9,5,7,0,2,4,0,8,3] [13] [] t209927 = true := by
  decide +kernel
def t187856 : CertTree := (.conflictDup 2 4 7 9)
theorem t187856_ok : checkTreeNode 11 72 13 [1,0,10,7,9,2,4,12,5,3] [] [] t187856 = true := by
  decide +kernel
def t187855 : CertTree := (.conflictDup 1 3 3 7)
theorem t187855_ok : checkTreeNode 11 72 13 [1,12,10,7,9,2,4,0,5,3] [] [] t187855 = true := by
  decide +kernel
def t187854 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187854_ok : checkTreeNode 11 72 13 [1,0,10,7,9,2,4,0,5,3] [12] [] t187854 = true := by
  decide +kernel
def t187853 : CertTree := (.conflictDup 0 3 7 10)
theorem t187853_ok : checkTreeNode 11 72 13 [1,10,9,7,0,2,4,12,5,3] [] [] t187853 = true := by
  decide +kernel
def t187852 : CertTree := (.conflictDup 1 3 3 5)
theorem t187852_ok : checkTreeNode 11 72 13 [1,10,9,7,12,2,4,0,5,3] [] [] t187852 = true := by
  decide +kernel
def t187851 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187851_ok : checkTreeNode 11 72 13 [1,10,9,7,0,2,4,0,5,3] [12] [] t187851 = true := by
  decide +kernel
def t187850 : CertTree := (.conflictDup 3 6 7 10)
theorem t187850_ok : checkTreeNode 11 72 13 [1,9,0,7,11,2,4,12,5,3] [] [] t187850 = true := by
  decide +kernel
def t187849 : CertTree := (.advance 4 6 t209933)
theorem t187849_ok : checkTreeNode 11 72 13 [1,9,12,7,11,2,4,0,5,3] [] [] t187849 = true := by
  dsimp only [t187849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209933_ok]
  decide +kernel
def t187848 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t187848_ok : checkTreeNode 11 72 13 [1,9,0,7,11,2,4,0,5,3] [12] [] t187848 = true := by
  decide +kernel
def t187847 : CertTree := (.conflictDup 1 3 7 10)
theorem t187847_ok : checkTreeNode 11 72 13 [1,9,11,7,0,2,4,12,5,3] [] [] t187847 = true := by
  decide +kernel
def t187846 : CertTree := (.conflictDup 2 4 4 7)
theorem t187846_ok : checkTreeNode 11 72 13 [1,9,11,7,12,2,4,0,5,3] [] [] t187846 = true := by
  decide +kernel
def t187845 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187845_ok : checkTreeNode 11 72 13 [1,9,11,7,0,2,4,0,5,3] [12] [] t187845 = true := by
  decide +kernel
def t187844 : CertTree := (.conflictDup 2 4 7 9)
theorem t187844_ok : checkTreeNode 11 72 13 [1,0,7,10,9,2,4,12,5,3] [] [] t187844 = true := by
  decide +kernel
def t187843 : CertTree := (.conflictDup 1 3 3 5)
theorem t187843_ok : checkTreeNode 11 72 13 [1,12,7,10,9,2,4,0,5,3] [] [] t187843 = true := by
  decide +kernel
def t187842 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187842_ok : checkTreeNode 11 72 13 [1,0,7,10,9,2,4,0,5,3] [12] [] t187842 = true := by
  decide +kernel
def t187841 : CertTree := (.conflictDup 1 3 7 9)
theorem t187841_ok : checkTreeNode 11 72 13 [1,10,7,9,0,2,4,12,5,3] [] [] t187841 = true := by
  decide +kernel
def t187840 : CertTree := (.conflictDup 0 3 4 7)
theorem t187840_ok : checkTreeNode 11 72 13 [1,10,7,9,12,2,4,0,5,3] [] [] t187840 = true := by
  decide +kernel
def t187839 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187839_ok : checkTreeNode 11 72 13 [1,10,7,9,0,2,4,0,5,3] [12] [] t187839 = true := by
  decide +kernel
def t187838 : CertTree := (.conflictDup 0 3 7 9)
theorem t187838_ok : checkTreeNode 11 72 13 [1,9,7,11,0,2,4,12,5,3] [] [] t187838 = true := by
  decide +kernel
def t187837 : CertTree := (.conflictDup 2 4 4 7)
theorem t187837_ok : checkTreeNode 11 72 13 [1,9,7,11,12,2,4,0,5,3] [] [] t187837 = true := by
  decide +kernel
def t187836 : CertTree := (.dual 8 [(1,p 0x2a520e25061e3948),(2,p 0x294a)] [])
theorem t187836_ok : checkTreeNode 11 72 13 [1,9,7,11,0,2,4,0,5,3] [12] [] t187836 = true := by
  decide +kernel
def t187835 : CertTree := (.conflictDup 3 7 7 10)
theorem t187835_ok : checkTreeNode 11 72 13 [1,8,0,5,11,2,4,12,7,3] [] [] t187835 = true := by
  decide +kernel
def t187834 : CertTree := (.conflictDup 2 4 4 7)
theorem t187834_ok : checkTreeNode 11 72 13 [1,8,12,5,11,2,4,0,7,3] [] [] t187834 = true := by
  decide +kernel
def t187833 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187833_ok : checkTreeNode 11 72 13 [1,8,0,5,11,2,4,0,7,3] [12] [] t187833 = true := by
  decide +kernel
def t187832 : CertTree := (.conflictDup 1 3 7 9)
theorem t187832_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,4,12,7,3] [] [] t187832 = true := by
  decide +kernel
def t187831 : CertTree := (.conflictDup 1 3 3 6)
theorem t187831_ok : checkTreeNode 11 72 13 [1,8,11,5,12,2,4,0,7,3] [] [] t187831 = true := by
  decide +kernel
def t187830 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187830_ok : checkTreeNode 11 72 13 [1,8,11,5,0,2,4,0,7,3] [12] [] t187830 = true := by
  decide +kernel
def t187829 : CertTree := (.branch false t209930 [(4,t209931),(7,t209932)])
theorem t187829_ok : checkTreeNode 11 72 13 [1,9,7,5,0,2,4,0,8,3] [] [] t187829 = true := by
  dsimp only [t187829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209930_ok,t209931_ok,t209932_ok]
  decide +kernel
def t187828 : CertTree := (.conflictDup 3 6 6 8)
theorem t187828_ok : checkTreeNode 11 72 13 [1,7,0,5,9,2,4,12,10,3] [] [] t187828 = true := by
  decide +kernel
def t187827 : CertTree := (.conflictDup 0 3 3 7)
theorem t187827_ok : checkTreeNode 11 72 13 [1,7,12,5,9,2,4,0,10,3] [] [] t187827 = true := by
  decide +kernel
def t187826 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187826_ok : checkTreeNode 11 72 13 [1,7,0,5,9,2,4,0,10,3] [12] [] t187826 = true := by
  decide +kernel
def t187825 : CertTree := (.conflictDup 2 4 6 8)
theorem t187825_ok : checkTreeNode 11 72 13 [1,8,5,11,0,2,4,12,7,3] [] [] t187825 = true := by
  decide +kernel
def t187824 : CertTree := (.conflictDup 0 3 4 6)
theorem t187824_ok : checkTreeNode 11 72 13 [1,8,5,11,12,2,4,0,7,3] [] [] t187824 = true := by
  decide +kernel
def t187823 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187823_ok : checkTreeNode 11 72 13 [1,8,5,11,0,2,4,0,7,3] [12] [] t187823 = true := by
  decide +kernel
def t187822 : CertTree := (.branch false t209927 [(4,t209928),(7,t209929)])
theorem t187822_ok : checkTreeNode 11 72 13 [1,9,5,7,0,2,4,0,8,3] [] [] t187822 = true := by
  dsimp only [t187822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209927_ok,t209928_ok,t209929_ok]
  decide +kernel
def t157013 : CertTree := (.branch false t187854 [(1,t187855),(7,t187856)])
theorem t157013_ok : checkTreeNode 11 72 12 [1,0,10,7,9,2,4,0,5,3] [] [] t157013 = true := by
  dsimp only [t157013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187854_ok,t187855_ok,t187856_ok]
  decide +kernel
def t157012 : CertTree := (.branch false t187851 [(4,t187852),(7,t187853)])
theorem t157012_ok : checkTreeNode 11 72 12 [1,10,9,7,0,2,4,0,5,3] [] [] t157012 = true := by
  dsimp only [t157012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187851_ok,t187852_ok,t187853_ok]
  decide +kernel
def t157011 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t157011_ok : checkTreeNode 11 72 12 [1,9,0,7,0,2,4,11,5,3] [] [] t157011 = true := by
  decide +kernel
def t157010 : CertTree := (.branch false t187848 [(2,t187849),(7,t187850)])
theorem t157010_ok : checkTreeNode 11 72 12 [1,9,0,7,11,2,4,0,5,3] [] [] t157010 = true := by
  dsimp only [t157010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187848_ok,t187849_ok,t187850_ok]
  decide +kernel
def t157009 : CertTree := (.branch false t187845 [(4,t187846),(7,t187847)])
theorem t157009_ok : checkTreeNode 11 72 12 [1,9,11,7,0,2,4,0,5,3] [] [] t157009 = true := by
  dsimp only [t157009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187845_ok,t187846_ok,t187847_ok]
  decide +kernel
def t157008 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t157008_ok : checkTreeNode 11 72 12 [1,9,0,7,0,2,4,0,5,3] [11] [] t157008 = true := by
  decide +kernel
def t157007 : CertTree := (.branch false t187842 [(1,t187843),(7,t187844)])
theorem t157007_ok : checkTreeNode 11 72 12 [1,0,7,10,9,2,4,0,5,3] [] [] t157007 = true := by
  dsimp only [t157007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187842_ok,t187843_ok,t187844_ok]
  decide +kernel
def t157006 : CertTree := (.branch false t187839 [(4,t187840),(7,t187841)])
theorem t157006_ok : checkTreeNode 11 72 12 [1,10,7,9,0,2,4,0,5,3] [] [] t157006 = true := by
  dsimp only [t157006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187839_ok,t187840_ok,t187841_ok]
  decide +kernel
def t157005 : CertTree := (.conflictDup 1 3 7 9)
theorem t157005_ok : checkTreeNode 11 72 12 [1,9,7,0,0,2,4,11,5,3] [] [] t157005 = true := by
  decide +kernel
def t157004 : CertTree := (.conflictDup 0 3 4 7)
theorem t157004_ok : checkTreeNode 11 72 12 [1,9,7,0,11,2,4,0,5,3] [] [] t157004 = true := by
  decide +kernel
def t157003 : CertTree := (.branch false t187836 [(4,t187837),(7,t187838)])
theorem t157003_ok : checkTreeNode 11 72 12 [1,9,7,11,0,2,4,0,5,3] [] [] t157003 = true := by
  dsimp only [t157003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187836_ok,t187837_ok,t187838_ok]
  decide +kernel
def t157002 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t157002_ok : checkTreeNode 11 72 12 [1,9,7,0,0,2,4,0,5,3] [11] [] t157002 = true := by
  decide +kernel
def t157001 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t157001_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,4,11,7,3] [] [] t157001 = true := by
  decide +kernel
def t157000 : CertTree := (.branch false t187833 [(2,t187834),(7,t187835)])
theorem t157000_ok : checkTreeNode 11 72 12 [1,8,0,5,11,2,4,0,7,3] [] [] t157000 = true := by
  dsimp only [t157000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187833_ok,t187834_ok,t187835_ok]
  decide +kernel
def t156999 : CertTree := (.branch false t187830 [(4,t187831),(7,t187832)])
theorem t156999_ok : checkTreeNode 11 72 12 [1,8,11,5,0,2,4,0,7,3] [] [] t156999 = true := by
  dsimp only [t156999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187830_ok,t187831_ok,t187832_ok]
  decide +kernel
def t156998 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t156998_ok : checkTreeNode 11 72 12 [1,8,0,5,0,2,4,0,7,3] [11] [] t156998 = true := by
  decide +kernel
def t156997 : CertTree := (.advance 2 4 t187829)
theorem t156997_ok : checkTreeNode 11 72 12 [1,9,7,5,0,2,4,0,8,3] [] [] t156997 = true := by
  dsimp only [t156997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187829_ok]
  decide +kernel
def t156996 : CertTree := (.conflictDup 0 4 7 9)
theorem t156996_ok : checkTreeNode 11 72 12 [1,8,7,5,0,2,4,11,10,3] [] [] t156996 = true := by
  decide +kernel
def t156995 : CertTree := (.conflictDup 4 6 8 10)
theorem t156995_ok : checkTreeNode 11 72 12 [1,8,7,5,11,2,4,0,10,3] [] [] t156995 = true := by
  decide +kernel
def t156994 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e3948),(2500,p 0x8420314a)] [])
theorem t156994_ok : checkTreeNode 11 72 12 [1,8,7,5,0,2,4,0,10,3] [11] [] t156994 = true := by
  decide +kernel
def t156993 : CertTree := (.conflictDup 3 7 7 10)
theorem t156993_ok : checkTreeNode 11 72 12 [1,7,0,5,11,2,4,10,9,3] [] [] t156993 = true := by
  decide +kernel
def t156992 : CertTree := (.conflictDup 0 3 7 9)
theorem t156992_ok : checkTreeNode 11 72 12 [1,7,11,5,0,2,4,10,9,3] [] [] t156992 = true := by
  decide +kernel
def t156991 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156991_ok : checkTreeNode 11 72 12 [1,7,0,5,0,2,4,10,9,3] [11] [] t156991 = true := by
  decide +kernel
def t156990 : CertTree := (.conflictDup 0 4 7 10)
theorem t156990_ok : checkTreeNode 11 72 12 [1,7,10,5,0,2,4,11,9,3] [] [] t156990 = true := by
  decide +kernel
def t156989 : CertTree := (.conflictDup 1 3 4 7)
theorem t156989_ok : checkTreeNode 11 72 12 [1,7,10,5,11,2,4,0,9,3] [] [] t156989 = true := by
  decide +kernel
def t156988 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156988_ok : checkTreeNode 11 72 12 [1,7,10,5,0,2,4,0,9,3] [11] [] t156988 = true := by
  decide +kernel
def t156987 : CertTree := (.branch false t187826 [(2,t187827),(7,t187828)])
theorem t156987_ok : checkTreeNode 11 72 12 [1,7,0,5,9,2,4,0,10,3] [] [] t156987 = true := by
  dsimp only [t156987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187826_ok,t187827_ok,t187828_ok]
  decide +kernel
def t156986 : CertTree := (.conflictDup 1 4 7 9)
theorem t156986_ok : checkTreeNode 11 72 12 [1,7,9,5,0,2,4,11,10,3] [] [] t156986 = true := by
  decide +kernel
def t156985 : CertTree := (.conflictDup 4 6 8 10)
theorem t156985_ok : checkTreeNode 11 72 12 [1,7,9,5,11,2,4,0,10,3] [] [] t156985 = true := by
  decide +kernel
def t156984 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156984_ok : checkTreeNode 11 72 12 [1,7,9,5,0,2,4,0,10,3] [11] [] t156984 = true := by
  decide +kernel
def t156983 : CertTree := (.dual 10000 [(1667,p 0x1e48841842082102),(1666,p 0x7922106)] [])
theorem t156983_ok : checkTreeNode 11 72 12 [1,8,5,0,0,2,4,11,7,3] [] [] t156983 = true := by
  decide +kernel
def t156982 : CertTree := (.conflictDup 1 3 4 6)
theorem t156982_ok : checkTreeNode 11 72 12 [1,8,5,0,11,2,4,0,7,3] [] [] t156982 = true := by
  decide +kernel
def t156981 : CertTree := (.branch false t187823 [(4,t187824),(7,t187825)])
theorem t156981_ok : checkTreeNode 11 72 12 [1,8,5,11,0,2,4,0,7,3] [] [] t156981 = true := by
  dsimp only [t156981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187823_ok,t187824_ok,t187825_ok]
  decide +kernel
def t156980 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t156980_ok : checkTreeNode 11 72 12 [1,8,5,0,0,2,4,0,7,3] [11] [] t156980 = true := by
  decide +kernel
def t156979 : CertTree := (.advance 2 4 t187822)
theorem t156979_ok : checkTreeNode 11 72 12 [1,9,5,7,0,2,4,0,8,3] [] [] t156979 = true := by
  dsimp only [t156979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187822_ok]
  decide +kernel
def t119967 : CertTree := (.conflictDup 3 6 7 10)
theorem t119967_ok : checkTreeNode 11 72 11 [1,0,0,7,9,2,4,10,5,3] [] [] t119967 = true := by
  decide +kernel
def t119966 : CertTree := (.advance 4 6 t157013)
theorem t119966_ok : checkTreeNode 11 72 11 [1,0,10,7,9,2,4,0,5,3] [] [] t119966 = true := by
  dsimp only [t119966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157013_ok]
  decide +kernel
def t119965 : CertTree := (.conflictDup 0 2 4 6)
theorem t119965_ok : checkTreeNode 11 72 11 [1,10,0,7,9,2,4,0,5,3] [] [] t119965 = true := by
  decide +kernel
def t119964 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t119964_ok : checkTreeNode 11 72 11 [1,0,0,7,9,2,4,0,5,3] [10] [] t119964 = true := by
  decide +kernel
def t119963 : CertTree := (.conflictDup 2 4 5 8)
theorem t119963_ok : checkTreeNode 11 72 11 [1,0,9,7,0,2,4,10,5,3] [] [] t119963 = true := by
  decide +kernel
def t119962 : CertTree := (.conflictDup 2 4 4 7)
theorem t119962_ok : checkTreeNode 11 72 11 [1,0,9,7,10,2,4,0,5,3] [] [] t119962 = true := by
  decide +kernel
def t119961 : CertTree := (.advance 0 2 t157012)
theorem t119961_ok : checkTreeNode 11 72 11 [1,10,9,7,0,2,4,0,5,3] [] [] t119961 = true := by
  dsimp only [t119961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157012_ok]
  decide +kernel
def t119960 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t119960_ok : checkTreeNode 11 72 11 [1,0,9,7,0,2,4,0,5,3] [10] [] t119960 = true := by
  decide +kernel
def t119959 : CertTree := (.branch false t157008 [(2,t157009),(4,t157010),(7,t157011)])
theorem t119959_ok : checkTreeNode 11 72 11 [1,9,0,7,0,2,4,0,5,3] [] [] t119959 = true := by
  dsimp only [t119959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157008_ok,t157009_ok,t157010_ok,t157011_ok]
  decide +kernel
def t119958 : CertTree := (.conflictDup 4 7 7 9)
theorem t119958_ok : checkTreeNode 11 72 11 [1,0,7,0,9,2,4,10,5,3] [] [] t119958 = true := by
  decide +kernel
def t119957 : CertTree := (.advance 4 6 t157007)
theorem t119957_ok : checkTreeNode 11 72 11 [1,0,7,10,9,2,4,0,5,3] [] [] t119957 = true := by
  dsimp only [t119957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157007_ok]
  decide +kernel
def t119956 : CertTree := (.conflictDup 0 2 4 6)
theorem t119956_ok : checkTreeNode 11 72 11 [1,10,7,0,9,2,4,0,5,3] [] [] t119956 = true := by
  decide +kernel
def t119955 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t119955_ok : checkTreeNode 11 72 11 [1,0,7,0,9,2,4,0,5,3] [10] [] t119955 = true := by
  decide +kernel
def t119954 : CertTree := (.conflictDup 2 4 5 8)
theorem t119954_ok : checkTreeNode 11 72 11 [1,0,7,9,0,2,4,10,5,3] [] [] t119954 = true := by
  decide +kernel
def t119953 : CertTree := (.conflictDup 2 4 4 7)
theorem t119953_ok : checkTreeNode 11 72 11 [1,0,7,9,10,2,4,0,5,3] [] [] t119953 = true := by
  decide +kernel
def t119952 : CertTree := (.advance 0 2 t157006)
theorem t119952_ok : checkTreeNode 11 72 11 [1,10,7,9,0,2,4,0,5,3] [] [] t119952 = true := by
  dsimp only [t119952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157006_ok]
  decide +kernel
def t119951 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t119951_ok : checkTreeNode 11 72 11 [1,0,7,9,0,2,4,0,5,3] [10] [] t119951 = true := by
  decide +kernel
def t119950 : CertTree := (.branch false t157002 [(3,t157003),(4,t157004),(7,t157005)])
theorem t119950_ok : checkTreeNode 11 72 11 [1,9,7,0,0,2,4,0,5,3] [] [] t119950 = true := by
  dsimp only [t119950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157002_ok,t157003_ok,t157004_ok,t157005_ok]
  decide +kernel
def t119949 : CertTree := (.branch false t156998 [(2,t156999),(4,t157000),(7,t157001)])
theorem t119949_ok : checkTreeNode 11 72 11 [1,8,0,5,0,2,4,0,7,3] [] [] t119949 = true := by
  dsimp only [t119949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156998_ok,t156999_ok,t157000_ok,t157001_ok]
  decide +kernel
def t119948 : CertTree := (.advance 8 10 t156997)
theorem t119948_ok : checkTreeNode 11 72 11 [1,9,7,5,0,2,4,0,8,3] [] [] t119948 = true := by
  dsimp only [t119948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156997_ok]
  decide +kernel
def t119947 : CertTree := (.branch false t156994 [(4,t156995),(7,t156996)])
theorem t119947_ok : checkTreeNode 11 72 11 [1,8,7,5,0,2,4,0,10,3] [] [] t119947 = true := by
  dsimp only [t119947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156994_ok,t156995_ok,t156996_ok]
  decide +kernel
def t119946 : CertTree := (.conflictDup 0 3 5 8)
theorem t119946_ok : checkTreeNode 11 72 11 [1,8,7,5,0,2,4,10,0,3] [] [] t119946 = true := by
  decide +kernel
def t119945 : CertTree := (.conflictDup 0 3 4 7)
theorem t119945_ok : checkTreeNode 11 72 11 [1,8,7,5,10,2,4,0,0,3] [] [] t119945 = true := by
  decide +kernel
def t119944 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119944_ok : checkTreeNode 11 72 11 [1,8,7,5,0,2,4,0,0,3] [10] [] t119944 = true := by
  decide +kernel
def t119943 : CertTree := (.branch false t156991 [(2,t156992),(4,t156993)])
theorem t119943_ok : checkTreeNode 11 72 11 [1,7,0,5,0,2,4,10,9,3] [] [] t119943 = true := by
  dsimp only [t119943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156991_ok,t156992_ok,t156993_ok]
  decide +kernel
def t119942 : CertTree := (.conflictDup 4 6 8 10)
theorem t119942_ok : checkTreeNode 11 72 11 [1,7,0,5,10,2,4,0,9,3] [] [] t119942 = true := by
  decide +kernel
def t119941 : CertTree := (.branch false t156988 [(4,t156989),(7,t156990)])
theorem t119941_ok : checkTreeNode 11 72 11 [1,7,10,5,0,2,4,0,9,3] [] [] t119941 = true := by
  dsimp only [t119941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156988_ok,t156989_ok,t156990_ok]
  decide +kernel
def t119940 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t119940_ok : checkTreeNode 11 72 11 [1,7,0,5,0,2,4,0,9,3] [10] [] t119940 = true := by
  decide +kernel
def t119939 : CertTree := (.conflictDup 6 8 8 10)
theorem t119939_ok : checkTreeNode 11 72 11 [1,7,0,5,0,2,4,9,10,3] [] [] t119939 = true := by
  decide +kernel
def t119938 : CertTree := (.conflictDup 3 5 5 8)
theorem t119938_ok : checkTreeNode 11 72 11 [1,7,0,5,10,2,4,9,0,3] [] [] t119938 = true := by
  decide +kernel
def t119937 : CertTree := (.conflictDup 2 4 5 8)
theorem t119937_ok : checkTreeNode 11 72 11 [1,7,10,5,0,2,4,9,0,3] [] [] t119937 = true := by
  decide +kernel
def t119936 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t119936_ok : checkTreeNode 11 72 11 [1,7,0,5,0,2,4,9,0,3] [10] [] t119936 = true := by
  decide +kernel
def t119935 : CertTree := (.advance 4 6 t156987)
theorem t119935_ok : checkTreeNode 11 72 11 [1,7,0,5,9,2,4,0,10,3] [] [] t119935 = true := by
  dsimp only [t119935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156987_ok]
  decide +kernel
def t119934 : CertTree := (.conflictDup 3 5 6 8)
theorem t119934_ok : checkTreeNode 11 72 11 [1,7,0,5,9,2,4,10,0,3] [] [] t119934 = true := by
  decide +kernel
def t119933 : CertTree := (.conflictDup 2 4 4 7)
theorem t119933_ok : checkTreeNode 11 72 11 [1,7,10,5,9,2,4,0,0,3] [] [] t119933 = true := by
  decide +kernel
def t119932 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t119932_ok : checkTreeNode 11 72 11 [1,7,0,5,9,2,4,0,0,3] [10] [] t119932 = true := by
  decide +kernel
def t119931 : CertTree := (.branch false t156984 [(4,t156985),(7,t156986)])
theorem t119931_ok : checkTreeNode 11 72 11 [1,7,9,5,0,2,4,0,10,3] [] [] t119931 = true := by
  dsimp only [t119931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156984_ok,t156985_ok,t156986_ok]
  decide +kernel
def t119930 : CertTree := (.conflictDup 2 4 6 8)
theorem t119930_ok : checkTreeNode 11 72 11 [1,7,9,5,0,2,4,10,0,3] [] [] t119930 = true := by
  decide +kernel
def t119929 : CertTree := (.conflictDup 1 3 4 7)
theorem t119929_ok : checkTreeNode 11 72 11 [1,7,9,5,10,2,4,0,0,3] [] [] t119929 = true := by
  decide +kernel
def t119928 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t119928_ok : checkTreeNode 11 72 11 [1,7,9,5,0,2,4,0,0,3] [10] [] t119928 = true := by
  decide +kernel
def t119927 : CertTree := (.branch false t156980 [(3,t156981),(4,t156982),(7,t156983)])
theorem t119927_ok : checkTreeNode 11 72 11 [1,8,5,0,0,2,4,0,7,3] [] [] t119927 = true := by
  dsimp only [t119927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156980_ok,t156981_ok,t156982_ok,t156983_ok]
  decide +kernel
def t119926 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t119926_ok : checkTreeNode 11 72 11 [1,0,5,0,7,2,4,10,8,3] [] [] t119926 = true := by
  decide +kernel
def t119925 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t119925_ok : checkTreeNode 11 72 11 [1,0,5,10,7,2,4,0,8,3] [] [] t119925 = true := by
  decide +kernel
def t119924 : CertTree := (.conflictDup 0 2 8 10)
theorem t119924_ok : checkTreeNode 11 72 11 [1,10,5,0,7,2,4,0,8,3] [] [] t119924 = true := by
  decide +kernel
def t119923 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t119923_ok : checkTreeNode 11 72 11 [1,0,5,0,7,2,4,0,8,3] [10] [] t119923 = true := by
  decide +kernel
def t119922 : CertTree := (.advance 8 10 t156979)
theorem t119922_ok : checkTreeNode 11 72 11 [1,9,5,7,0,2,4,0,8,3] [] [] t119922 = true := by
  dsimp only [t119922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156979_ok]
  decide +kernel
def t119921 : CertTree := (.conflictDup 1 3 8 10)
theorem t119921_ok : checkTreeNode 11 72 11 [1,8,5,7,0,2,4,0,10,3] [] [] t119921 = true := by
  decide +kernel
def t119920 : CertTree := (.conflictDup 0 3 6 8)
theorem t119920_ok : checkTreeNode 11 72 11 [1,8,5,7,0,2,4,10,0,3] [] [] t119920 = true := by
  decide +kernel
def t119919 : CertTree := (.conflictDup 2 4 4 6)
theorem t119919_ok : checkTreeNode 11 72 11 [1,8,5,7,10,2,4,0,0,3] [] [] t119919 = true := by
  decide +kernel
def t119918 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119918_ok : checkTreeNode 11 72 11 [1,8,5,7,0,2,4,0,0,3] [10] [] t119918 = true := by
  decide +kernel
def t119917 : CertTree := (.conflictDup 0 3 8 10)
theorem t119917_ok : checkTreeNode 11 72 11 [1,7,5,9,0,2,4,0,10,3] [] [] t119917 = true := by
  decide +kernel
def t119916 : CertTree := (.conflictDup 2 4 6 8)
theorem t119916_ok : checkTreeNode 11 72 11 [1,7,5,9,0,2,4,10,0,3] [] [] t119916 = true := by
  decide +kernel
def t119915 : CertTree := (.conflictDup 1 3 4 6)
theorem t119915_ok : checkTreeNode 11 72 11 [1,7,5,9,10,2,4,0,0,3] [] [] t119915 = true := by
  decide +kernel
def t119914 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119914_ok : checkTreeNode 11 72 11 [1,7,5,9,0,2,4,0,0,3] [10] [] t119914 = true := by
  decide +kernel
def t81935 : CertTree := (.conflictDup 6 8 8 10)
theorem t81935_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,2,9,6,5] [] [] t81935 = true := by
  decide +kernel
def t81934 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t81934_ok : checkTreeNode 11 72 10 [1,0,3,4,9,8,2,0,6,5] [] [] t81934 = true := by
  decide +kernel
def t81933 : CertTree := (.conflictDup 0 2 5 7)
theorem t81933_ok : checkTreeNode 11 72 10 [1,9,3,4,0,8,2,0,6,5] [] [] t81933 = true := by
  decide +kernel
def t81932 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81932_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,2,0,6,5] [9] [] t81932 = true := by
  decide +kernel
def t81931 : CertTree := (.conflictDup 6 8 8 10)
theorem t81931_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,2,9,5,6] [] [] t81931 = true := by
  decide +kernel
def t81930 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t81930_ok : checkTreeNode 11 72 10 [1,0,3,4,9,8,2,0,5,6] [] [] t81930 = true := by
  decide +kernel
def t81929 : CertTree := (.conflictDup 0 2 5 7)
theorem t81929_ok : checkTreeNode 11 72 10 [1,9,3,4,0,8,2,0,5,6] [] [] t81929 = true := by
  decide +kernel
def t81928 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81928_ok : checkTreeNode 11 72 10 [1,0,3,4,0,8,2,0,5,6] [9] [] t81928 = true := by
  decide +kernel
def t81449 : CertTree := (.dual 10002 [(312,p 0x4c72905922082),(938,p 0x3c62905922082),(313,p 0x3c629048e1882)] [])
theorem t81449_ok : checkTreeNode 11 72 10 [1,0,0,7,0,2,4,9,5,3] [] [] t81449 = true := by
  decide +kernel
def t81448 : CertTree := (.branch false t119964 [(1,t119965),(2,t119966),(7,t119967)])
theorem t81448_ok : checkTreeNode 11 72 10 [1,0,0,7,9,2,4,0,5,3] [] [] t81448 = true := by
  dsimp only [t81448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119964_ok,t119965_ok,t119966_ok,t119967_ok]
  decide +kernel
def t81447 : CertTree := (.branch false t119960 [(1,t119961),(4,t119962),(7,t119963)])
theorem t81447_ok : checkTreeNode 11 72 10 [1,0,9,7,0,2,4,0,5,3] [] [] t81447 = true := by
  dsimp only [t81447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119960_ok,t119961_ok,t119962_ok,t119963_ok]
  decide +kernel
def t81446 : CertTree := (.advance 0 2 t119959)
theorem t81446_ok : checkTreeNode 11 72 10 [1,9,0,7,0,2,4,0,5,3] [] [] t81446 = true := by
  dsimp only [t81446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119959_ok]
  decide +kernel
def t81445 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t81445_ok : checkTreeNode 11 72 10 [1,0,0,7,0,2,4,0,5,3] [9] [] t81445 = true := by
  decide +kernel
def t81444 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cd10830e1882),(555,p 0xd14840e1882)] [])
theorem t81444_ok : checkTreeNode 11 72 10 [1,0,7,0,0,2,4,9,5,3] [] [] t81444 = true := by
  decide +kernel
def t81443 : CertTree := (.branch false t119955 [(1,t119956),(3,t119957),(7,t119958)])
theorem t81443_ok : checkTreeNode 11 72 10 [1,0,7,0,9,2,4,0,5,3] [] [] t81443 = true := by
  dsimp only [t81443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119955_ok,t119956_ok,t119957_ok,t119958_ok]
  decide +kernel
def t81442 : CertTree := (.branch false t119951 [(1,t119952),(4,t119953),(7,t119954)])
theorem t81442_ok : checkTreeNode 11 72 10 [1,0,7,9,0,2,4,0,5,3] [] [] t81442 = true := by
  dsimp only [t81442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119951_ok,t119952_ok,t119953_ok,t119954_ok]
  decide +kernel
def t81441 : CertTree := (.advance 0 2 t119950)
theorem t81441_ok : checkTreeNode 11 72 10 [1,9,7,0,0,2,4,0,5,3] [] [] t81441 = true := by
  dsimp only [t81441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119950_ok]
  decide +kernel
def t81440 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd1483122082),(1,p 0x10840d10840a1082)] [])
theorem t81440_ok : checkTreeNode 11 72 10 [1,0,7,0,0,2,4,0,5,3] [9] [] t81440 = true := by
  decide +kernel
def t81439 : CertTree := (.conflictDup 2 4 6 8)
theorem t81439_ok : checkTreeNode 11 72 10 [1,0,8,5,0,2,4,9,7,3] [] [] t81439 = true := by
  decide +kernel
def t81438 : CertTree := (.dual 10000 [(909,p 0x54a41c520c2505122082),(2273,p 0xa1082)] [])
theorem t81438_ok : checkTreeNode 11 72 10 [1,0,8,5,9,2,4,0,7,3] [] [] t81438 = true := by
  decide +kernel
def t81437 : CertTree := (.conflictDup 0 2 8 10)
theorem t81437_ok : checkTreeNode 11 72 10 [1,9,8,5,0,2,4,0,7,3] [] [] t81437 = true := by
  decide +kernel
def t81436 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t81436_ok : checkTreeNode 11 72 10 [1,0,8,5,0,2,4,0,7,3] [9] [] t81436 = true := by
  decide +kernel
def t81435 : CertTree := (.advance 8 10 t119949)
theorem t81435_ok : checkTreeNode 11 72 10 [1,8,0,5,0,2,4,0,7,3] [] [] t81435 = true := by
  dsimp only [t81435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119949_ok]
  decide +kernel
def t81434 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81434_ok : checkTreeNode 11 72 10 [1,0,7,5,0,2,4,9,8,3] [] [] t81434 = true := by
  decide +kernel
def t81433 : CertTree := (.conflictDup 4 6 8 10)
theorem t81433_ok : checkTreeNode 11 72 10 [1,0,7,5,9,2,4,0,8,3] [] [] t81433 = true := by
  decide +kernel
def t81432 : CertTree := (.advance 0 2 t119948)
theorem t81432_ok : checkTreeNode 11 72 10 [1,9,7,5,0,2,4,0,8,3] [] [] t81432 = true := by
  dsimp only [t81432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119948_ok]
  decide +kernel
def t81431 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81431_ok : checkTreeNode 11 72 10 [1,0,7,5,0,2,4,0,8,3] [9] [] t81431 = true := by
  decide +kernel
def t81430 : CertTree := (.branch false t119944 [(4,t119945),(7,t119946),(8,t119947)])
theorem t81430_ok : checkTreeNode 11 72 10 [1,8,7,5,0,2,4,0,0,3] [] [] t81430 = true := by
  dsimp only [t81430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119944_ok,t119945_ok,t119946_ok,t119947_ok]
  decide +kernel
def t81429 : CertTree := (.branch false t119940 [(2,t119941),(4,t119942),(7,t119943)])
theorem t81429_ok : checkTreeNode 11 72 10 [1,7,0,5,0,2,4,0,9,3] [] [] t81429 = true := by
  dsimp only [t81429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119940_ok,t119941_ok,t119942_ok,t119943_ok]
  decide +kernel
def t81428 : CertTree := (.branch false t119936 [(2,t119937),(4,t119938),(8,t119939)])
theorem t81428_ok : checkTreeNode 11 72 10 [1,7,0,5,0,2,4,9,0,3] [] [] t81428 = true := by
  dsimp only [t81428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119936_ok,t119937_ok,t119938_ok,t119939_ok]
  decide +kernel
def t81427 : CertTree := (.branch false t119932 [(2,t119933),(7,t119934),(8,t119935)])
theorem t81427_ok : checkTreeNode 11 72 10 [1,7,0,5,9,2,4,0,0,3] [] [] t81427 = true := by
  dsimp only [t81427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119932_ok,t119933_ok,t119934_ok,t119935_ok]
  decide +kernel
def t81426 : CertTree := (.branch false t119928 [(4,t119929),(7,t119930),(8,t119931)])
theorem t81426_ok : checkTreeNode 11 72 10 [1,7,9,5,0,2,4,0,0,3] [] [] t81426 = true := by
  dsimp only [t81426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119928_ok,t119929_ok,t119930_ok,t119931_ok]
  decide +kernel
def t81425 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t81425_ok : checkTreeNode 11 72 10 [1,7,0,5,0,2,4,0,0,3] [9] [] t81425 = true := by
  decide +kernel
def t81424 : CertTree := (.conflictDup 2 4 6 8)
theorem t81424_ok : checkTreeNode 11 72 10 [1,0,5,8,0,2,4,9,7,3] [] [] t81424 = true := by
  decide +kernel
def t81423 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t81423_ok : checkTreeNode 11 72 10 [1,0,5,8,9,2,4,0,7,3] [] [] t81423 = true := by
  decide +kernel
def t81422 : CertTree := (.conflictDup 0 2 8 10)
theorem t81422_ok : checkTreeNode 11 72 10 [1,9,5,8,0,2,4,0,7,3] [] [] t81422 = true := by
  decide +kernel
def t81421 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81421_ok : checkTreeNode 11 72 10 [1,0,5,8,0,2,4,0,7,3] [9] [] t81421 = true := by
  decide +kernel
def t81420 : CertTree := (.advance 8 10 t119927)
theorem t81420_ok : checkTreeNode 11 72 10 [1,8,5,0,0,2,4,0,7,3] [] [] t81420 = true := by
  dsimp only [t81420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119927_ok]
  decide +kernel
def t81419 : CertTree := (.branch false t119923 [(1,t119924),(3,t119925),(7,t119926)])
theorem t81419_ok : checkTreeNode 11 72 10 [1,0,5,0,7,2,4,0,8,3] [] [] t81419 = true := by
  dsimp only [t81419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119923_ok,t119924_ok,t119925_ok,t119926_ok]
  decide +kernel
def t81418 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t81418_ok : checkTreeNode 11 72 10 [1,0,5,7,0,2,4,9,8,3] [] [] t81418 = true := by
  decide +kernel
def t81417 : CertTree := (.conflictDup 4 6 8 10)
theorem t81417_ok : checkTreeNode 11 72 10 [1,0,5,7,9,2,4,0,8,3] [] [] t81417 = true := by
  decide +kernel
def t81416 : CertTree := (.advance 0 2 t119922)
theorem t81416_ok : checkTreeNode 11 72 10 [1,9,5,7,0,2,4,0,8,3] [] [] t81416 = true := by
  dsimp only [t81416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119922_ok]
  decide +kernel
def t81415 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81415_ok : checkTreeNode 11 72 10 [1,0,5,7,0,2,4,0,8,3] [9] [] t81415 = true := by
  decide +kernel
def t81414 : CertTree := (.branch false t119918 [(4,t119919),(7,t119920),(8,t119921)])
theorem t81414_ok : checkTreeNode 11 72 10 [1,8,5,7,0,2,4,0,0,3] [] [] t81414 = true := by
  dsimp only [t81414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119918_ok,t119919_ok,t119920_ok,t119921_ok]
  decide +kernel
def t81413 : CertTree := (.conflictDup 1 3 8 10)
theorem t81413_ok : checkTreeNode 11 72 10 [1,7,5,0,0,2,4,0,9,3] [] [] t81413 = true := by
  decide +kernel
def t81412 : CertTree := (.conflictDup 0 3 6 8)
theorem t81412_ok : checkTreeNode 11 72 10 [1,7,5,0,0,2,4,9,0,3] [] [] t81412 = true := by
  decide +kernel
def t81411 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(833,p 0x2a89083884182108),(2083,p 0x5484202108)] [])
theorem t81411_ok : checkTreeNode 11 72 10 [1,7,5,0,9,2,4,0,0,3] [] [] t81411 = true := by
  decide +kernel
def t81410 : CertTree := (.branch false t119914 [(4,t119915),(7,t119916),(8,t119917)])
theorem t81410_ok : checkTreeNode 11 72 10 [1,7,5,9,0,2,4,0,0,3] [] [] t81410 = true := by
  dsimp only [t81410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119914_ok,t119915_ok,t119916_ok,t119917_ok]
  decide +kernel
def t81409 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t81409_ok : checkTreeNode 11 72 10 [1,7,5,0,0,2,4,0,0,3] [9] [] t81409 = true := by
  decide +kernel
def t48019 : CertTree := (.dual 10000 [(385,p 0x99e39481ca3162882),(1153,p 0x89a314814a3122082),(385,p 0x318c)] [])
theorem t48019_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,2,8,6,5] [] [] t48019 = true := by
  decide +kernel
def t48018 : CertTree := (.branch false t81932 [(1,t81933),(4,t81934),(7,t81935)])
theorem t48018_ok : checkTreeNode 11 72 9 [1,0,3,4,0,8,2,0,6,5] [] [] t48018 = true := by
  dsimp only [t48018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81932_ok,t81933_ok,t81934_ok,t81935_ok]
  decide +kernel
def t48017 : CertTree := (.dual 10002 [(417,p 0x2a520e44731439881cc3162882),(972,p 0x15290722398a18c4122082),(139,p 0x890838f18c5122082)] [])
theorem t48017_ok : checkTreeNode 11 72 9 [1,0,3,4,8,0,2,0,6,5] [] [] t48017 = true := by
  decide +kernel
def t48016 : CertTree := (.conflictDup 1 3 8 10)
theorem t48016_ok : checkTreeNode 11 72 9 [1,8,3,4,0,0,2,0,6,5] [] [] t48016 = true := by
  decide +kernel
def t48015 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48015_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,2,0,6,5] [8] [] t48015 = true := by
  decide +kernel
def t48014 : CertTree := (.dual 10002 [(833,p 0x99a314814a3122082),(834,p 0x89a314814a3122082),(833,p 0x6962948)] [])
theorem t48014_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,2,8,5,6] [] [] t48014 = true := by
  decide +kernel
def t48013 : CertTree := (.branch false t81928 [(1,t81929),(4,t81930),(7,t81931)])
theorem t48013_ok : checkTreeNode 11 72 9 [1,0,3,4,0,8,2,0,5,6] [] [] t48013 = true := by
  dsimp only [t48013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81928_ok,t81929_ok,t81930_ok,t81931_ok]
  decide +kernel
def t48012 : CertTree := (.dual 10000 [(357,p 0x2a520e4c931441881cc3162882),(893,p 0x1529071e398a1cc4162882),(714,p 0x4210)] [])
theorem t48012_ok : checkTreeNode 11 72 9 [1,0,3,4,8,0,2,0,5,6] [] [] t48012 = true := by
  decide +kernel
def t48011 : CertTree := (.conflictDup 1 3 8 10)
theorem t48011_ok : checkTreeNode 11 72 9 [1,8,3,4,0,0,2,0,5,6] [] [] t48011 = true := by
  decide +kernel
def t48010 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48010_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,2,0,5,6] [8] [] t48010 = true := by
  decide +kernel
def t47636 : CertTree := (.branch false t81445 [(1,t81446),(2,t81447),(4,t81448),(7,t81449)])
theorem t47636_ok : checkTreeNode 11 72 9 [1,0,0,7,0,2,4,0,5,3] [] [] t47636 = true := by
  dsimp only [t47636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81445_ok,t81446_ok,t81447_ok,t81448_ok,t81449_ok]
  decide +kernel
def t47635 : CertTree := (.branch false t81440 [(1,t81441),(3,t81442),(4,t81443),(7,t81444)])
theorem t47635_ok : checkTreeNode 11 72 9 [1,0,7,0,0,2,4,0,5,3] [] [] t47635 = true := by
  dsimp only [t47635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81440_ok,t81441_ok,t81442_ok,t81443_ok,t81444_ok]
  decide +kernel
def t47634 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t47634_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,4,8,7,3] [] [] t47634 = true := by
  decide +kernel
def t47633 : CertTree := (.conflictDup 4 6 8 10)
theorem t47633_ok : checkTreeNode 11 72 9 [1,0,0,5,8,2,4,0,7,3] [] [] t47633 = true := by
  decide +kernel
def t47632 : CertTree := (.branch false t81436 [(1,t81437),(4,t81438),(7,t81439)])
theorem t47632_ok : checkTreeNode 11 72 9 [1,0,8,5,0,2,4,0,7,3] [] [] t47632 = true := by
  dsimp only [t47632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81436_ok,t81437_ok,t81438_ok,t81439_ok]
  decide +kernel
def t47631 : CertTree := (.advance 0 2 t81435)
theorem t47631_ok : checkTreeNode 11 72 9 [1,8,0,5,0,2,4,0,7,3] [] [] t47631 = true := by
  dsimp only [t47631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81435_ok]
  decide +kernel
def t47630 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t47630_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,4,0,7,3] [8] [] t47630 = true := by
  decide +kernel
def t47629 : CertTree := (.branch false t81431 [(1,t81432),(4,t81433),(7,t81434)])
theorem t47629_ok : checkTreeNode 11 72 9 [1,0,7,5,0,2,4,0,8,3] [] [] t47629 = true := by
  dsimp only [t47629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81431_ok,t81432_ok,t81433_ok,t81434_ok]
  decide +kernel
def t47628 : CertTree := (.conflictDup 2 4 6 8)
theorem t47628_ok : checkTreeNode 11 72 9 [1,0,7,5,0,2,4,8,0,3] [] [] t47628 = true := by
  decide +kernel
def t47627 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t47627_ok : checkTreeNode 11 72 9 [1,0,7,5,8,2,4,0,0,3] [] [] t47627 = true := by
  decide +kernel
def t47626 : CertTree := (.advance 0 2 t81430)
theorem t47626_ok : checkTreeNode 11 72 9 [1,8,7,5,0,2,4,0,0,3] [] [] t47626 = true := by
  dsimp only [t47626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81430_ok]
  decide +kernel
def t47625 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t47625_ok : checkTreeNode 11 72 9 [1,0,7,5,0,2,4,0,0,3] [8] [] t47625 = true := by
  decide +kernel
def t47624 : CertTree := (.branch false t81425 [(2,t81426),(4,t81427),(7,t81428),(8,t81429)])
theorem t47624_ok : checkTreeNode 11 72 9 [1,7,0,5,0,2,4,0,0,3] [] [] t47624 = true := by
  dsimp only [t47624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81425_ok,t81426_ok,t81427_ok,t81428_ok,t81429_ok]
  decide +kernel
def t47623 : CertTree := (.dual 10 [(1,p 0x3cd1883122082),(1,p 0x3c910830e1882)] [])
theorem t47623_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,4,8,7,3] [] [] t47623 = true := by
  decide +kernel
def t47622 : CertTree := (.conflictDup 4 6 8 10)
theorem t47622_ok : checkTreeNode 11 72 9 [1,0,5,0,8,2,4,0,7,3] [] [] t47622 = true := by
  decide +kernel
def t47621 : CertTree := (.branch false t81421 [(1,t81422),(4,t81423),(7,t81424)])
theorem t47621_ok : checkTreeNode 11 72 9 [1,0,5,8,0,2,4,0,7,3] [] [] t47621 = true := by
  dsimp only [t47621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81421_ok,t81422_ok,t81423_ok,t81424_ok]
  decide +kernel
def t47620 : CertTree := (.advance 0 2 t81420)
theorem t47620_ok : checkTreeNode 11 72 9 [1,8,5,0,0,2,4,0,7,3] [] [] t47620 = true := by
  dsimp only [t47620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81420_ok]
  decide +kernel
def t47619 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a103c910830e1882)] [])
theorem t47619_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,4,0,7,3] [8] [] t47619 = true := by
  decide +kernel
def t47618 : CertTree := (.conflictDup 6 8 8 10)
theorem t47618_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,4,7,8,3] [] [] t47618 = true := by
  decide +kernel
def t47617 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47617_ok : checkTreeNode 11 72 9 [1,0,5,0,8,2,4,7,0,3] [] [] t47617 = true := by
  decide +kernel
def t47616 : CertTree := (.conflictDup 2 4 5 8)
theorem t47616_ok : checkTreeNode 11 72 9 [1,0,5,8,0,2,4,7,0,3] [] [] t47616 = true := by
  decide +kernel
def t47615 : CertTree := (.conflictDup 1 3 5 8)
theorem t47615_ok : checkTreeNode 11 72 9 [1,8,5,0,0,2,4,7,0,3] [] [] t47615 = true := by
  decide +kernel
def t47614 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t47614_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,4,7,0,3] [8] [] t47614 = true := by
  decide +kernel
def t47613 : CertTree := (.advance 4 6 t81419)
theorem t47613_ok : checkTreeNode 11 72 9 [1,0,5,0,7,2,4,0,8,3] [] [] t47613 = true := by
  dsimp only [t47613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81419_ok]
  decide +kernel
def t47612 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47612_ok : checkTreeNode 11 72 9 [1,0,5,0,7,2,4,8,0,3] [] [] t47612 = true := by
  decide +kernel
def t47611 : CertTree := (.conflictDup 2 4 4 7)
theorem t47611_ok : checkTreeNode 11 72 9 [1,0,5,8,7,2,4,0,0,3] [] [] t47611 = true := by
  decide +kernel
def t47610 : CertTree := (.conflictDup 1 3 4 7)
theorem t47610_ok : checkTreeNode 11 72 9 [1,8,5,0,7,2,4,0,0,3] [] [] t47610 = true := by
  decide +kernel
def t47609 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t47609_ok : checkTreeNode 11 72 9 [1,0,5,0,7,2,4,0,0,3] [8] [] t47609 = true := by
  decide +kernel
def t47608 : CertTree := (.branch false t81415 [(1,t81416),(4,t81417),(7,t81418)])
theorem t47608_ok : checkTreeNode 11 72 9 [1,0,5,7,0,2,4,0,8,3] [] [] t47608 = true := by
  dsimp only [t47608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81415_ok,t81416_ok,t81417_ok,t81418_ok]
  decide +kernel
def t47607 : CertTree := (.conflictDup 2 4 6 8)
theorem t47607_ok : checkTreeNode 11 72 9 [1,0,5,7,0,2,4,8,0,3] [] [] t47607 = true := by
  decide +kernel
def t47606 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t47606_ok : checkTreeNode 11 72 9 [1,0,5,7,8,2,4,0,0,3] [] [] t47606 = true := by
  decide +kernel
def t47605 : CertTree := (.advance 0 2 t81414)
theorem t47605_ok : checkTreeNode 11 72 9 [1,8,5,7,0,2,4,0,0,3] [] [] t47605 = true := by
  dsimp only [t47605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81414_ok]
  decide +kernel
def t47604 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t47604_ok : checkTreeNode 11 72 9 [1,0,5,7,0,2,4,0,0,3] [8] [] t47604 = true := by
  decide +kernel
def t47603 : CertTree := (.branch false t81409 [(3,t81410),(4,t81411),(7,t81412),(8,t81413)])
theorem t47603_ok : checkTreeNode 11 72 9 [1,7,5,0,0,2,4,0,0,3] [] [] t47603 = true := by
  dsimp only [t47603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81409_ok,t81410_ok,t81411_ok,t81412_ok,t81413_ok]
  decide +kernel
def t24139 : CertTree := (.branch false t48015 [(1,t48016),(4,t48017),(5,t48018),(7,t48019)])
theorem t24139_ok : checkTreeNode 11 72 8 [1,0,3,4,0,0,2,0,6,5] [] [] t24139 = true := by
  dsimp only [t24139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48015_ok,t48016_ok,t48017_ok,t48018_ok,t48019_ok]
  decide +kernel
def t24138 : CertTree := (.branch false t48010 [(1,t48011),(4,t48012),(5,t48013),(7,t48014)])
theorem t24138_ok : checkTreeNode 11 72 8 [1,0,3,4,0,0,2,0,5,6] [] [] t24138 = true := by
  dsimp only [t24138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48010_ok,t48011_ok,t48012_ok,t48013_ok,t48014_ok]
  decide +kernel
def t23939 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t23939_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,4,7,5,3] [] [] t23939 = true := by
  decide +kernel
def t23938 : CertTree := (.dual 9998 [(714,p 0x54a41c520c29051e7922082),(1429,p 0x21081238a1082),(1428,p 0x1238a1082),(715,p 0x18c6)] [])
theorem t23938_ok : checkTreeNode 11 72 8 [1,0,0,0,7,2,4,0,5,3] [] [] t23938 = true := by
  decide +kernel
def t23937 : CertTree := (.advance 8 10 t47636)
theorem t23937_ok : checkTreeNode 11 72 8 [1,0,0,7,0,2,4,0,5,3] [] [] t23937 = true := by
  dsimp only [t23937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47636_ok]
  decide +kernel
def t23936 : CertTree := (.advance 8 10 t47635)
theorem t23936_ok : checkTreeNode 11 72 8 [1,0,7,0,0,2,4,0,5,3] [] [] t23936 = true := by
  dsimp only [t23936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47635_ok]
  decide +kernel
def t23935 : CertTree := (.conflictDup 0 2 8 10)
theorem t23935_ok : checkTreeNode 11 72 8 [1,7,0,0,0,2,4,0,5,3] [] [] t23935 = true := by
  decide +kernel
def t23934 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t23934_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,4,0,5,3] [7] [] t23934 = true := by
  decide +kernel
def t23933 : CertTree := (.branch false t47630 [(1,t47631),(2,t47632),(4,t47633),(7,t47634)])
theorem t23933_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,4,0,7,3] [] [] t23933 = true := by
  dsimp only [t23933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47630_ok,t47631_ok,t47632_ok,t47633_ok,t47634_ok]
  decide +kernel
def t23932 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t23932_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,4,7,0,3] [] [] t23932 = true := by
  decide +kernel
def t23931 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t23931_ok : checkTreeNode 11 72 8 [1,0,0,5,7,2,4,0,0,3] [] [] t23931 = true := by
  decide +kernel
def t23930 : CertTree := (.branch false t47625 [(1,t47626),(4,t47627),(7,t47628),(8,t47629)])
theorem t23930_ok : checkTreeNode 11 72 8 [1,0,7,5,0,2,4,0,0,3] [] [] t23930 = true := by
  dsimp only [t23930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47625_ok,t47626_ok,t47627_ok,t47628_ok,t47629_ok]
  decide +kernel
def t23929 : CertTree := (.advance 0 2 t47624)
theorem t23929_ok : checkTreeNode 11 72 8 [1,7,0,5,0,2,4,0,0,3] [] [] t23929 = true := by
  dsimp only [t23929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47624_ok]
  decide +kernel
def t23928 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t23928_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,4,0,0,3] [7] [] t23928 = true := by
  decide +kernel
def t23927 : CertTree := (.branch false t47619 [(1,t47620),(3,t47621),(4,t47622),(7,t47623)])
theorem t23927_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,4,0,7,3] [] [] t23927 = true := by
  dsimp only [t23927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47619_ok,t47620_ok,t47621_ok,t47622_ok,t47623_ok]
  decide +kernel
def t23926 : CertTree := (.branch false t47614 [(1,t47615),(3,t47616),(4,t47617),(8,t47618)])
theorem t23926_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,4,7,0,3] [] [] t23926 = true := by
  dsimp only [t23926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47614_ok,t47615_ok,t47616_ok,t47617_ok,t47618_ok]
  decide +kernel
def t23925 : CertTree := (.branch false t47609 [(1,t47610),(3,t47611),(7,t47612),(8,t47613)])
theorem t23925_ok : checkTreeNode 11 72 8 [1,0,5,0,7,2,4,0,0,3] [] [] t23925 = true := by
  dsimp only [t23925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47609_ok,t47610_ok,t47611_ok,t47612_ok,t47613_ok]
  decide +kernel
def t23924 : CertTree := (.branch false t47604 [(1,t47605),(4,t47606),(7,t47607),(8,t47608)])
theorem t23924_ok : checkTreeNode 11 72 8 [1,0,5,7,0,2,4,0,0,3] [] [] t23924 = true := by
  dsimp only [t23924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47604_ok,t47605_ok,t47606_ok,t47607_ok,t47608_ok]
  decide +kernel
def t23923 : CertTree := (.advance 0 2 t47603)
theorem t23923_ok : checkTreeNode 11 72 8 [1,7,5,0,0,2,4,0,0,3] [] [] t23923 = true := by
  dsimp only [t23923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47603_ok]
  decide +kernel
def t23922 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t23922_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,4,0,0,3] [7] [] t23922 = true := by
  decide +kernel
def t9528 : CertTree := (.advance 2 4 t24139)
theorem t9528_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,2,0,6,5] [] [] t9528 = true := by
  dsimp only [t9528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24139_ok]
  decide +kernel
def t9527 : CertTree := (.dual 10000 [(263,p 0xa94940a49caa241481ca3162882),(1316,p 0xa94940a49c89a314814a3122082)] [])
theorem t9527_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,2,6,0,5] [] [] t9527 = true := by
  decide +kernel
def t9526 : CertTree := (.dual 9999 [(278,p 0xaaa520e29061e39481ca3122082),(833,p 0xaaa520e25061e39481ca3122082),(833,p 0x1521080e1882),(278,p 0x4a52)] [])
theorem t9526_ok : checkTreeNode 11 72 7 [1,0,3,4,0,6,2,0,0,5] [] [] t9526 = true := by
  decide +kernel
def t9525 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t9525_ok : checkTreeNode 11 72 7 [1,0,3,4,6,0,2,0,0,5] [] [] t9525 = true := by
  decide +kernel
def t9524 : CertTree := (.conflictDup 0 2 2 4)
theorem t9524_ok : checkTreeNode 11 72 7 [1,6,3,4,0,0,2,0,0,5] [] [] t9524 = true := by
  decide +kernel
def t9523 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9523_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,2,0,0,5] [6] [] t9523 = true := by
  decide +kernel
def t9522 : CertTree := (.advance 2 4 t24138)
theorem t9522_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,2,0,5,6] [] [] t9522 = true := by
  dsimp only [t9522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24138_ok]
  decide +kernel
def t9521 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9521_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,2,6,5,0] [] [] t9521 = true := by
  decide +kernel
def t9520 : CertTree := (.dual 10008 [(152,p 0x1529492a520e29062641481ca31e3882),(909,p 0x1529492a520e29061e394818a3122082),(1363,p 0x294a0a1082)] [])
theorem t9520_ok : checkTreeNode 11 72 7 [1,0,3,4,0,6,2,0,5,0] [] [] t9520 = true := by
  decide +kernel
def t9519 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t9519_ok : checkTreeNode 11 72 7 [1,0,3,4,6,0,2,0,5,0] [] [] t9519 = true := by
  decide +kernel
def t9518 : CertTree := (.conflictDup 0 2 2 4)
theorem t9518_ok : checkTreeNode 11 72 7 [1,6,3,4,0,0,2,0,5,0] [] [] t9518 = true := by
  decide +kernel
def t9517 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9517_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,2,0,5,0] [6] [] t9517 = true := by
  decide +kernel
def t9423 : CertTree := (.branch false t23934 [(1,t23935),(2,t23936),(3,t23937),(4,t23938),(7,t23939)])
theorem t9423_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,4,0,5,3] [] [] t9423 = true := by
  dsimp only [t9423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23934_ok,t23935_ok,t23936_ok,t23937_ok,t23938_ok,t23939_ok]
  decide +kernel
def t9422 : CertTree := (.branch false t23928 [(1,t23929),(2,t23930),(4,t23931),(7,t23932),(8,t23933)])
theorem t9422_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,4,0,0,3] [] [] t9422 = true := by
  dsimp only [t9422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23928_ok,t23929_ok,t23930_ok,t23931_ok,t23932_ok,t23933_ok]
  decide +kernel
def t9421 : CertTree := (.branch false t23922 [(1,t23923),(3,t23924),(4,t23925),(7,t23926),(8,t23927)])
theorem t9421_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,4,0,0,3] [] [] t9421 = true := by
  dsimp only [t9421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23922_ok,t23923_ok,t23924_ok,t23925_ok,t23926_ok,t23927_ok]
  decide +kernel
def t2913 : CertTree := (.branch false t9523 [(1,t9524),(4,t9525),(5,t9526),(7,t9527),(8,t9528)])
theorem t2913_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,2,0,0,5] [] [] t2913 = true := by
  dsimp only [t2913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9523_ok,t9524_ok,t9525_ok,t9526_ok,t9527_ok,t9528_ok]
  decide +kernel
def t2912 : CertTree := (.branch false t9517 [(1,t9518),(4,t9519),(5,t9520),(7,t9521),(9,t9522)])
theorem t2912_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,2,0,5,0] [] [] t2912 = true := by
  dsimp only [t2912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9517_ok,t9518_ok,t9519_ok,t9520_ok,t9521_ok,t9522_ok]
  decide +kernel
def t2911 : CertTree := (.conflictDup 2 4 6 8)
theorem t2911_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,2,5,0,0] [] [] t2911 = true := by
  decide +kernel
def t2910 : CertTree := (.conflictDup 2 4 5 7)
theorem t2910_ok : checkTreeNode 11 72 6 [1,0,3,4,0,5,2,0,0,0] [] [] t2910 = true := by
  decide +kernel
def t2909 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2909_ok : checkTreeNode 11 72 6 [1,0,3,4,5,0,2,0,0,0] [] [] t2909 = true := by
  decide +kernel
def t2908 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t2908_ok : checkTreeNode 11 72 6 [1,5,3,4,0,0,2,0,0,0] [] [] t2908 = true := by
  decide +kernel
def t2907 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394818a3162882),(2,p 0x55554a41c89e314814a3122082),(2,p 0xaaa52103cd14a40e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t2907_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,2,0,0,0] [5] [] t2907 = true := by
  decide +kernel
def t2884 : CertTree := (.advance 5 7 t9423)
theorem t2884_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,4,0,5,3] [] [] t2884 = true := by
  dsimp only [t2884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9423_ok]
  decide +kernel
def t2883 : CertTree := (.dual 10000 [(79,p 0x15292814938a4988a26922082),(1111,p 0x15292814938a49889e4922082),(477,p 0x94a479248e1882),(476,p 0x1238a1082)] [])
theorem t2883_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,4,5,0,3] [] [] t2883 = true := by
  decide +kernel
def t2882 : CertTree := (.dual 10001 [(625,p 0x1554a41c520c29052279a3082),(313,p 0x1521081638a1082),(1562,p 0x54842038a1082)] [])
theorem t2882_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,4,0,0,3] [] [] t2882 = true := by
  decide +kernel
def t2881 : CertTree := (.advance 5 7 t9422)
theorem t2881_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,4,0,0,3] [] [] t2881 = true := by
  dsimp only [t2881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9422_ok]
  decide +kernel
def t2880 : CertTree := (.advance 5 7 t9421)
theorem t2880_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,4,0,0,3] [] [] t2880 = true := by
  dsimp only [t2880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9421_ok]
  decide +kernel
def t2879 : CertTree := (.conflictDup 0 2 5 7)
theorem t2879_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,4,0,0,3] [] [] t2879 = true := by
  decide +kernel
def t2878 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e6962882),(2,p 0x2aa94838841879a5922082),(2,p 0x54a42069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t2878_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,4,0,0,3] [5] [] t2878 = true := by
  decide +kernel
def t622 : CertTree := (.branch false t2907 [(1,t2908),(4,t2909),(5,t2910),(7,t2911),(8,t2912),(9,t2913)])
theorem t622_ok : checkTreeNode 11 72 5 [1,0,3,4,0,0,2,0,0,0] [] [] t622 = true := by
  dsimp only [t622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2907_ok,t2908_ok,t2909_ok,t2910_ok,t2911_ok,t2912_ok,t2913_ok]
  decide +kernel
def t621 : CertTree := (.dual 10000 [(714,p 0x5554c941c79e58a41842082102),(2143,p 0x1555121071e5922106),(1429,p 0x55344841c6962108),(1428,p 0x1525291a294a),(1429,p 0xa528294a)] [])
theorem t621_ok : checkTreeNode 11 72 5 [1,4,3,0,0,0,2,0,0,0] [] [] t621 = true := by
  decide +kernel
def t620 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f1883162882),(2,p 0xaaaa9483913cd1483122082),(2,p 0xaaa52103cd14840e1882),(1,p 0x2a525234b10840a1082),(9,p 0x5294)] [])
theorem t620_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,2,0,0,0] [4] [] t620 = true := by
  decide +kernel
def t616 : CertTree := (.branch false t2878 [(1,t2879),(2,t2880),(3,t2881),(4,t2882),(7,t2883),(8,t2884)])
theorem t616_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,4,0,0,3] [] [] t616 = true := by
  dsimp only [t616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2878_ok,t2879_ok,t2880_ok,t2881_ok,t2882_ok,t2883_ok,t2884_ok]
  decide +kernel
end Pure11L72
