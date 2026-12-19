import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227918 : CertTree := (.conflictDup 1 3 7 10)
theorem t227918_ok : checkTreeNode 11 72 16 [6,1,15,10,8,4,9,11,3,2] [] [] t227918 = true := by
  decide +kernel
def t227917 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227917_ok : checkTreeNode 11 72 16 [6,1,0,10,8,4,9,11,3,2] [15] [] t227917 = true := by
  decide +kernel
def t227916 : CertTree := (.conflictDup 1 4 7 10)
theorem t227916_ok : checkTreeNode 11 72 16 [6,1,11,8,9,4,10,15,3,2] [] [] t227916 = true := by
  decide +kernel
def t227915 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227915_ok : checkTreeNode 11 72 16 [6,1,11,8,9,4,10,0,3,2] [15] [] t227915 = true := by
  decide +kernel
def t224752 : CertTree := (.conflictDup 2 4 7 10)
theorem t224752_ok : checkTreeNode 11 72 15 [9,1,6,13,11,4,8,14,3,2] [] [] t224752 = true := by
  decide +kernel
def t224751 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224751_ok : checkTreeNode 11 72 15 [9,1,6,13,11,4,8,0,3,2] [14] [] t224751 = true := by
  decide +kernel
def t224750 : CertTree := (.conflictDup 2 4 7 10)
theorem t224750_ok : checkTreeNode 11 72 15 [9,1,6,13,8,4,11,14,3,2] [] [] t224750 = true := by
  decide +kernel
def t224749 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224749_ok : checkTreeNode 11 72 15 [9,1,6,13,8,4,11,0,3,2] [14] [] t224749 = true := by
  decide +kernel
def t224748 : CertTree := (.conflictDup 4 6 7 9)
theorem t224748_ok : checkTreeNode 11 72 15 [6,1,9,11,13,4,8,14,3,2] [] [] t224748 = true := by
  decide +kernel
def t224747 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224747_ok : checkTreeNode 11 72 15 [6,1,9,11,13,4,8,0,3,2] [14] [] t224747 = true := by
  decide +kernel
def t224746 : CertTree := (.branch false t227917 [(2,t227918)])
theorem t224746_ok : checkTreeNode 11 72 15 [6,1,0,10,8,4,9,11,3,2] [] [] t224746 = true := by
  dsimp only [t224746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227917_ok,t227918_ok]
  decide +kernel
def t224745 : CertTree := (.conflictDup 3 5 7 10)
theorem t224745_ok : checkTreeNode 11 72 15 [6,1,9,11,8,4,13,14,3,2] [] [] t224745 = true := by
  decide +kernel
def t224744 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t224744_ok : checkTreeNode 11 72 15 [6,1,9,11,8,4,13,0,3,2] [14] [] t224744 = true := by
  decide +kernel
def t224743 : CertTree := (.branch false t227915 [(7,t227916)])
theorem t224743_ok : checkTreeNode 11 72 15 [6,1,11,8,9,4,10,0,3,2] [] [] t224743 = true := by
  dsimp only [t224743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227915_ok,t227916_ok]
  decide +kernel
def t217577 : CertTree := (.conflictDup 0 3 7 9)
theorem t217577_ok : checkTreeNode 11 72 14 [9,1,6,0,11,4,8,13,3,2] [] [] t217577 = true := by
  decide +kernel
def t217576 : CertTree := (.branch false t224751 [(7,t224752)])
theorem t217576_ok : checkTreeNode 11 72 14 [9,1,6,13,11,4,8,0,3,2] [] [] t217576 = true := by
  dsimp only [t217576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224751_ok,t224752_ok]
  decide +kernel
def t217575 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217575_ok : checkTreeNode 11 72 14 [9,1,6,0,11,4,8,0,3,2] [13] [] t217575 = true := by
  decide +kernel
def t217574 : CertTree := (.conflictDup 0 3 7 9)
theorem t217574_ok : checkTreeNode 11 72 14 [9,1,6,0,8,4,11,13,3,2] [] [] t217574 = true := by
  decide +kernel
def t217573 : CertTree := (.branch false t224749 [(7,t224750)])
theorem t217573_ok : checkTreeNode 11 72 14 [9,1,6,13,8,4,11,0,3,2] [] [] t217573 = true := by
  dsimp only [t217573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224749_ok,t224750_ok]
  decide +kernel
def t217572 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217572_ok : checkTreeNode 11 72 14 [9,1,6,0,8,4,11,0,3,2] [13] [] t217572 = true := by
  decide +kernel
def t217571 : CertTree := (.conflictDup 0 4 6 10)
theorem t217571_ok : checkTreeNode 11 72 14 [6,1,10,9,0,4,8,13,3,2] [] [] t217571 = true := by
  decide +kernel
def t217570 : CertTree := (.conflictDup 0 3 4 6)
theorem t217570_ok : checkTreeNode 11 72 14 [6,1,10,9,13,4,8,0,3,2] [] [] t217570 = true := by
  decide +kernel
def t217569 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t217569_ok : checkTreeNode 11 72 14 [6,1,10,9,0,4,8,0,3,2] [13] [] t217569 = true := by
  decide +kernel
def t217568 : CertTree := (.conflictDup 0 3 7 9)
theorem t217568_ok : checkTreeNode 11 72 14 [6,1,9,0,11,4,8,13,3,2] [] [] t217568 = true := by
  decide +kernel
def t217567 : CertTree := (.conflictDup 1 4 4 7)
theorem t217567_ok : checkTreeNode 11 72 14 [6,1,9,13,11,4,8,0,3,2] [] [] t217567 = true := by
  decide +kernel
def t217566 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t217566_ok : checkTreeNode 11 72 14 [6,1,9,0,11,4,8,0,3,2] [13] [] t217566 = true := by
  decide +kernel
def t217565 : CertTree := (.conflictDup 0 3 7 9)
theorem t217565_ok : checkTreeNode 11 72 14 [6,1,9,11,0,4,8,13,3,2] [] [] t217565 = true := by
  decide +kernel
def t217564 : CertTree := (.branch false t224747 [(7,t224748)])
theorem t217564_ok : checkTreeNode 11 72 14 [6,1,9,11,13,4,8,0,3,2] [] [] t217564 = true := by
  dsimp only [t217564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224747_ok,t224748_ok]
  decide +kernel
def t217563 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t217563_ok : checkTreeNode 11 72 14 [6,1,9,11,0,4,8,0,3,2] [13] [] t217563 = true := by
  decide +kernel
def t217562 : CertTree := (.advance 7 9 t224746)
theorem t217562_ok : checkTreeNode 11 72 14 [6,1,0,10,8,4,9,11,3,2] [] [] t217562 = true := by
  dsimp only [t217562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224746_ok]
  decide +kernel
def t217561 : CertTree := (.conflictDup 0 3 7 9)
theorem t217561_ok : checkTreeNode 11 72 14 [6,1,9,0,8,4,11,13,3,2] [] [] t217561 = true := by
  decide +kernel
def t217560 : CertTree := (.conflictDup 1 4 4 7)
theorem t217560_ok : checkTreeNode 11 72 14 [6,1,9,13,8,4,11,0,3,2] [] [] t217560 = true := by
  decide +kernel
def t217559 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t217559_ok : checkTreeNode 11 72 14 [6,1,9,0,8,4,11,0,3,2] [13] [] t217559 = true := by
  decide +kernel
def t217558 : CertTree := (.conflictDup 0 3 7 9)
theorem t217558_ok : checkTreeNode 11 72 14 [6,1,9,11,8,4,0,13,3,2] [] [] t217558 = true := by
  decide +kernel
def t217557 : CertTree := (.branch false t224744 [(7,t224745)])
theorem t217557_ok : checkTreeNode 11 72 14 [6,1,9,11,8,4,13,0,3,2] [] [] t217557 = true := by
  dsimp only [t217557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224744_ok,t224745_ok]
  decide +kernel
def t217556 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t217556_ok : checkTreeNode 11 72 14 [6,1,9,11,8,4,0,0,3,2] [13] [] t217556 = true := by
  decide +kernel
def t217555 : CertTree := (.conflictDup 0 4 6 9)
theorem t217555_ok : checkTreeNode 11 72 14 [6,1,10,8,0,4,13,9,3,2] [] [] t217555 = true := by
  decide +kernel
def t217554 : CertTree := (.conflictDup 0 3 4 6)
theorem t217554_ok : checkTreeNode 11 72 14 [6,1,10,8,13,4,0,9,3,2] [] [] t217554 = true := by
  decide +kernel
def t217553 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t217553_ok : checkTreeNode 11 72 14 [6,1,10,8,0,4,0,9,3,2] [13] [] t217553 = true := by
  decide +kernel
def t217552 : CertTree := (.advance 5 7 t224743)
theorem t217552_ok : checkTreeNode 11 72 14 [6,1,11,8,9,4,10,0,3,2] [] [] t217552 = true := by
  dsimp only [t217552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224743_ok]
  decide +kernel
def t203015 : CertTree := (.branch false t217575 [(3,t217576),(7,t217577)])
theorem t203015_ok : checkTreeNode 11 72 13 [9,1,6,0,11,4,8,0,3,2] [] [] t203015 = true := by
  dsimp only [t203015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217575_ok,t217576_ok,t217577_ok]
  decide +kernel
def t203014 : CertTree := (.branch false t217572 [(3,t217573),(7,t217574)])
theorem t203014_ok : checkTreeNode 11 72 13 [9,1,6,0,8,4,11,0,3,2] [] [] t203014 = true := by
  dsimp only [t203014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217572_ok,t217573_ok,t217574_ok]
  decide +kernel
def t203013 : CertTree := (.conflictDup 3 5 6 9)
theorem t203013_ok : checkTreeNode 11 72 13 [6,1,0,9,12,4,10,8,3,2] [] [] t203013 = true := by
  decide +kernel
def t203012 : CertTree := (.conflictDup 1 3 7 10)
theorem t203012_ok : checkTreeNode 11 72 13 [6,1,12,9,0,4,10,8,3,2] [] [] t203012 = true := by
  decide +kernel
def t203011 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203011_ok : checkTreeNode 11 72 13 [6,1,0,9,0,4,10,8,3,2] [12] [] t203011 = true := by
  decide +kernel
def t203010 : CertTree := (.conflictDup 3 6 6 9)
theorem t203010_ok : checkTreeNode 11 72 13 [6,1,0,9,10,4,12,8,3,2] [] [] t203010 = true := by
  decide +kernel
def t203009 : CertTree := (.conflictDup 1 3 7 10)
theorem t203009_ok : checkTreeNode 11 72 13 [6,1,12,9,10,4,0,8,3,2] [] [] t203009 = true := by
  decide +kernel
def t203008 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t203008_ok : checkTreeNode 11 72 13 [6,1,0,9,10,4,0,8,3,2] [12] [] t203008 = true := by
  decide +kernel
def t203007 : CertTree := (.branch false t217569 [(4,t217570),(7,t217571)])
theorem t203007_ok : checkTreeNode 11 72 13 [6,1,10,9,0,4,8,0,3,2] [] [] t203007 = true := by
  dsimp only [t203007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217569_ok,t217570_ok,t217571_ok]
  decide +kernel
def t203006 : CertTree := (.branch false t217566 [(3,t217567),(7,t217568)])
theorem t203006_ok : checkTreeNode 11 72 13 [6,1,9,0,11,4,8,0,3,2] [] [] t203006 = true := by
  dsimp only [t203006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217566_ok,t217567_ok,t217568_ok]
  decide +kernel
def t203005 : CertTree := (.branch false t217563 [(4,t217564),(7,t217565)])
theorem t203005_ok : checkTreeNode 11 72 13 [6,1,9,11,0,4,8,0,3,2] [] [] t203005 = true := by
  dsimp only [t203005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217563_ok,t217564_ok,t217565_ok]
  decide +kernel
def t203004 : CertTree := (.advance 5 7 t217562)
theorem t203004_ok : checkTreeNode 11 72 13 [6,1,0,10,8,4,9,11,3,2] [] [] t203004 = true := by
  dsimp only [t203004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217562_ok]
  decide +kernel
def t203003 : CertTree := (.branch false t217559 [(3,t217560),(7,t217561)])
theorem t203003_ok : checkTreeNode 11 72 13 [6,1,9,0,8,4,11,0,3,2] [] [] t203003 = true := by
  dsimp only [t203003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217559_ok,t217560_ok,t217561_ok]
  decide +kernel
def t203002 : CertTree := (.branch false t217556 [(6,t217557),(7,t217558)])
theorem t203002_ok : checkTreeNode 11 72 13 [6,1,9,11,8,4,0,0,3,2] [] [] t203002 = true := by
  dsimp only [t203002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217556_ok,t217557_ok,t217558_ok]
  decide +kernel
def t203001 : CertTree := (.branch false t217553 [(4,t217554),(6,t217555)])
theorem t203001_ok : checkTreeNode 11 72 13 [6,1,10,8,0,4,0,9,3,2] [] [] t203001 = true := by
  dsimp only [t203001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217553_ok,t217554_ok,t217555_ok]
  decide +kernel
def t203000 : CertTree := (.conflictDup 0 3 7 10)
theorem t203000_ok : checkTreeNode 11 72 13 [6,1,10,8,0,4,9,12,3,2] [] [] t203000 = true := by
  decide +kernel
def t202999 : CertTree := (.conflictDup 0 4 4 7)
theorem t202999_ok : checkTreeNode 11 72 13 [6,1,10,8,12,4,9,0,3,2] [] [] t202999 = true := by
  decide +kernel
def t202998 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202998_ok : checkTreeNode 11 72 13 [6,1,10,8,0,4,9,0,3,2] [12] [] t202998 = true := by
  decide +kernel
def t202997 : CertTree := (.advance 4 6 t217552)
theorem t202997_ok : checkTreeNode 11 72 13 [6,1,11,8,9,4,10,0,3,2] [] [] t202997 = true := by
  dsimp only [t202997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217552_ok]
  decide +kernel
def t202996 : CertTree := (.conflictDup 2 4 7 10)
theorem t202996_ok : checkTreeNode 11 72 13 [6,1,9,8,0,4,11,12,3,2] [] [] t202996 = true := by
  decide +kernel
def t202995 : CertTree := (.conflictDup 0 3 4 6)
theorem t202995_ok : checkTreeNode 11 72 13 [6,1,9,8,12,4,11,0,3,2] [] [] t202995 = true := by
  decide +kernel
def t202994 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202994_ok : checkTreeNode 11 72 13 [6,1,9,8,0,4,11,0,3,2] [12] [] t202994 = true := by
  decide +kernel
def t202993 : CertTree := (.conflictDup 2 4 7 10)
theorem t202993_ok : checkTreeNode 11 72 13 [6,1,9,8,11,4,0,12,3,2] [] [] t202993 = true := by
  decide +kernel
def t202992 : CertTree := (.conflictDup 0 3 5 7)
theorem t202992_ok : checkTreeNode 11 72 13 [6,1,9,8,11,4,12,0,3,2] [] [] t202992 = true := by
  decide +kernel
def t202991 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t202991_ok : checkTreeNode 11 72 13 [6,1,9,8,11,4,0,0,3,2] [12] [] t202991 = true := by
  decide +kernel
def t202990 : CertTree := (.conflictDup 0 3 7 9)
theorem t202990_ok : checkTreeNode 11 72 13 [6,1,8,11,0,4,10,12,3,2] [] [] t202990 = true := by
  decide +kernel
def t202989 : CertTree := (.conflictDup 0 4 4 7)
theorem t202989_ok : checkTreeNode 11 72 13 [6,1,8,11,12,4,10,0,3,2] [] [] t202989 = true := by
  decide +kernel
def t202988 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202988_ok : checkTreeNode 11 72 13 [6,1,8,11,0,4,10,0,3,2] [12] [] t202988 = true := by
  decide +kernel
def t202987 : CertTree := (.conflictDup 0 3 7 9)
theorem t202987_ok : checkTreeNode 11 72 13 [6,1,8,11,10,4,0,12,3,2] [] [] t202987 = true := by
  decide +kernel
def t202986 : CertTree := (.conflictDup 0 4 4 7)
theorem t202986_ok : checkTreeNode 11 72 13 [6,1,8,11,10,4,12,0,3,2] [] [] t202986 = true := by
  decide +kernel
def t202985 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t202985_ok : checkTreeNode 11 72 13 [6,1,8,11,10,4,0,0,3,2] [12] [] t202985 = true := by
  decide +kernel
def t176858 : CertTree := (.conflictDup 0 3 7 10)
theorem t176858_ok : checkTreeNode 11 72 12 [9,1,6,0,0,4,8,11,3,2] [] [] t176858 = true := by
  decide +kernel
def t176857 : CertTree := (.advance 5 7 t203015)
theorem t176857_ok : checkTreeNode 11 72 12 [9,1,6,0,11,4,8,0,3,2] [] [] t176857 = true := by
  dsimp only [t176857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203015_ok]
  decide +kernel
def t176856 : CertTree := (.dual 10000 [(3333,p 0xa420314a),(3334,p 0x294a)] [])
theorem t176856_ok : checkTreeNode 11 72 12 [9,1,6,11,0,4,8,0,3,2] [] [] t176856 = true := by
  decide +kernel
def t176855 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t176855_ok : checkTreeNode 11 72 12 [9,1,6,0,0,4,8,0,3,2] [11] [] t176855 = true := by
  decide +kernel
def t176854 : CertTree := (.conflictDup 0 3 7 10)
theorem t176854_ok : checkTreeNode 11 72 12 [9,1,6,0,8,4,0,11,3,2] [] [] t176854 = true := by
  decide +kernel
def t176853 : CertTree := (.advance 4 6 t203014)
theorem t176853_ok : checkTreeNode 11 72 12 [9,1,6,0,8,4,11,0,3,2] [] [] t176853 = true := by
  dsimp only [t176853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203014_ok]
  decide +kernel
def t176852 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t176852_ok : checkTreeNode 11 72 12 [9,1,6,11,8,4,0,0,3,2] [] [] t176852 = true := by
  decide +kernel
def t176851 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t176851_ok : checkTreeNode 11 72 12 [9,1,6,0,8,4,0,0,3,2] [11] [] t176851 = true := by
  decide +kernel
def t176850 : CertTree := (.branch false t203011 [(2,t203012),(4,t203013)])
theorem t176850_ok : checkTreeNode 11 72 12 [6,1,0,9,0,4,10,8,3,2] [] [] t176850 = true := by
  dsimp only [t176850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203011_ok,t203012_ok,t203013_ok]
  decide +kernel
def t176849 : CertTree := (.branch false t203008 [(2,t203009),(6,t203010)])
theorem t176849_ok : checkTreeNode 11 72 12 [6,1,0,9,10,4,0,8,3,2] [] [] t176849 = true := by
  dsimp only [t176849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203008_ok,t203009_ok,t203010_ok]
  decide +kernel
def t176848 : CertTree := (.conflictDup 3 5 6 8)
theorem t176848_ok : checkTreeNode 11 72 12 [6,1,0,10,9,4,8,11,3,2] [] [] t176848 = true := by
  decide +kernel
def t176847 : CertTree := (.conflictDup 1 3 5 7)
theorem t176847_ok : checkTreeNode 11 72 12 [6,1,11,10,9,4,8,0,3,2] [] [] t176847 = true := by
  decide +kernel
def t176846 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176846_ok : checkTreeNode 11 72 12 [6,1,0,10,9,4,8,0,3,2] [11] [] t176846 = true := by
  decide +kernel
def t176845 : CertTree := (.conflictDup 4 6 7 10)
theorem t176845_ok : checkTreeNode 11 72 12 [6,1,0,9,11,4,8,10,3,2] [] [] t176845 = true := by
  decide +kernel
def t176844 : CertTree := (.conflictDup 1 4 6 9)
theorem t176844_ok : checkTreeNode 11 72 12 [6,1,11,9,0,4,8,10,3,2] [] [] t176844 = true := by
  decide +kernel
def t176843 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176843_ok : checkTreeNode 11 72 12 [6,1,0,9,0,4,8,10,3,2] [11] [] t176843 = true := by
  decide +kernel
def t176842 : CertTree := (.conflictDup 4 6 7 9)
theorem t176842_ok : checkTreeNode 11 72 12 [6,1,0,9,10,4,8,11,3,2] [] [] t176842 = true := by
  decide +kernel
def t176841 : CertTree := (.conflictDup 1 3 5 7)
theorem t176841_ok : checkTreeNode 11 72 12 [6,1,11,9,10,4,8,0,3,2] [] [] t176841 = true := by
  decide +kernel
def t176840 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176840_ok : checkTreeNode 11 72 12 [6,1,0,9,10,4,8,0,3,2] [11] [] t176840 = true := by
  decide +kernel
def t176839 : CertTree := (.advance 5 7 t203007)
theorem t176839_ok : checkTreeNode 11 72 12 [6,1,10,9,0,4,8,0,3,2] [] [] t176839 = true := by
  dsimp only [t176839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203007_ok]
  decide +kernel
def t176838 : CertTree := (.conflictDup 0 3 7 10)
theorem t176838_ok : checkTreeNode 11 72 12 [6,1,9,0,0,4,8,11,3,2] [] [] t176838 = true := by
  decide +kernel
def t176837 : CertTree := (.advance 5 7 t203006)
theorem t176837_ok : checkTreeNode 11 72 12 [6,1,9,0,11,4,8,0,3,2] [] [] t176837 = true := by
  dsimp only [t176837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203006_ok]
  decide +kernel
def t176836 : CertTree := (.advance 5 7 t203005)
theorem t176836_ok : checkTreeNode 11 72 12 [6,1,9,11,0,4,8,0,3,2] [] [] t176836 = true := by
  dsimp only [t176836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203005_ok]
  decide +kernel
def t176835 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t176835_ok : checkTreeNode 11 72 12 [6,1,9,0,0,4,8,0,3,2] [11] [] t176835 = true := by
  decide +kernel
def t176834 : CertTree := (.advance 4 6 t203004)
theorem t176834_ok : checkTreeNode 11 72 12 [6,1,0,10,8,4,9,11,3,2] [] [] t176834 = true := by
  dsimp only [t176834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203004_ok]
  decide +kernel
def t176833 : CertTree := (.conflictDup 2 4 4 7)
theorem t176833_ok : checkTreeNode 11 72 12 [6,1,11,10,8,4,9,0,3,2] [] [] t176833 = true := by
  decide +kernel
def t176832 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176832_ok : checkTreeNode 11 72 12 [6,1,0,10,8,4,9,0,3,2] [11] [] t176832 = true := by
  decide +kernel
def t176831 : CertTree := (.conflictDup 5 7 7 10)
theorem t176831_ok : checkTreeNode 11 72 12 [6,1,0,9,8,4,11,10,3,2] [] [] t176831 = true := by
  decide +kernel
def t176830 : CertTree := (.conflictDup 1 3 4 6)
theorem t176830_ok : checkTreeNode 11 72 12 [6,1,11,9,8,4,0,10,3,2] [] [] t176830 = true := by
  decide +kernel
def t176829 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t176829_ok : checkTreeNode 11 72 12 [6,1,0,9,8,4,0,10,3,2] [11] [] t176829 = true := by
  decide +kernel
def t176828 : CertTree := (.conflictDup 5 7 7 9)
theorem t176828_ok : checkTreeNode 11 72 12 [6,1,0,9,8,4,10,11,3,2] [] [] t176828 = true := by
  decide +kernel
def t176827 : CertTree := (.conflictDup 1 3 4 6)
theorem t176827_ok : checkTreeNode 11 72 12 [6,1,11,9,8,4,10,0,3,2] [] [] t176827 = true := by
  decide +kernel
def t176826 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176826_ok : checkTreeNode 11 72 12 [6,1,0,9,8,4,10,0,3,2] [11] [] t176826 = true := by
  decide +kernel
def t176825 : CertTree := (.conflictDup 0 3 7 10)
theorem t176825_ok : checkTreeNode 11 72 12 [6,1,9,0,8,4,0,11,3,2] [] [] t176825 = true := by
  decide +kernel
def t176824 : CertTree := (.advance 4 6 t203003)
theorem t176824_ok : checkTreeNode 11 72 12 [6,1,9,0,8,4,11,0,3,2] [] [] t176824 = true := by
  dsimp only [t176824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203003_ok]
  decide +kernel
def t176823 : CertTree := (.advance 4 6 t203002)
theorem t176823_ok : checkTreeNode 11 72 12 [6,1,9,11,8,4,0,0,3,2] [] [] t176823 = true := by
  dsimp only [t176823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203002_ok]
  decide +kernel
def t176822 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t176822_ok : checkTreeNode 11 72 12 [6,1,9,0,8,4,0,0,3,2] [11] [] t176822 = true := by
  decide +kernel
def t176821 : CertTree := (.advance 7 9 t203001)
theorem t176821_ok : checkTreeNode 11 72 12 [6,1,10,8,0,4,0,9,3,2] [] [] t176821 = true := by
  dsimp only [t176821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203001_ok]
  decide +kernel
def t176820 : CertTree := (.conflictDup 4 6 7 9)
theorem t176820_ok : checkTreeNode 11 72 12 [6,1,0,8,10,4,9,11,3,2] [] [] t176820 = true := by
  decide +kernel
def t176819 : CertTree := (.conflictDup 0 3 3 5)
theorem t176819_ok : checkTreeNode 11 72 12 [6,1,11,8,10,4,9,0,3,2] [] [] t176819 = true := by
  decide +kernel
def t176818 : CertTree := (.dual 9 [(1,p 0x54a41c420c24418818c2),(2,p 0x21080e18c4)] [])
theorem t176818_ok : checkTreeNode 11 72 12 [6,1,0,8,10,4,9,0,3,2] [11] [] t176818 = true := by
  decide +kernel
def t176817 : CertTree := (.branch false t202998 [(4,t202999),(7,t203000)])
theorem t176817_ok : checkTreeNode 11 72 12 [6,1,10,8,0,4,9,0,3,2] [] [] t176817 = true := by
  dsimp only [t176817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202998_ok,t202999_ok,t203000_ok]
  decide +kernel
def t176816 : CertTree := (.conflictDup 5 7 7 9)
theorem t176816_ok : checkTreeNode 11 72 12 [6,1,0,8,9,4,10,11,3,2] [] [] t176816 = true := by
  decide +kernel
def t176815 : CertTree := (.advance 1 3 t202997)
theorem t176815_ok : checkTreeNode 11 72 12 [6,1,11,8,9,4,10,0,3,2] [] [] t176815 = true := by
  dsimp only [t176815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202997_ok]
  decide +kernel
def t176814 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34618820c2)] [])
theorem t176814_ok : checkTreeNode 11 72 12 [6,1,0,8,9,4,10,0,3,2] [11] [] t176814 = true := by
  decide +kernel
def t176813 : CertTree := (.conflictDup 0 3 7 10)
theorem t176813_ok : checkTreeNode 11 72 12 [6,1,9,8,0,4,0,11,3,2] [] [] t176813 = true := by
  decide +kernel
def t176812 : CertTree := (.branch false t202994 [(4,t202995),(7,t202996)])
theorem t176812_ok : checkTreeNode 11 72 12 [6,1,9,8,0,4,11,0,3,2] [] [] t176812 = true := by
  dsimp only [t176812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202994_ok,t202995_ok,t202996_ok]
  decide +kernel
def t176811 : CertTree := (.branch false t202991 [(6,t202992),(7,t202993)])
theorem t176811_ok : checkTreeNode 11 72 12 [6,1,9,8,11,4,0,0,3,2] [] [] t176811 = true := by
  dsimp only [t176811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202991_ok,t202992_ok,t202993_ok]
  decide +kernel
def t176810 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t176810_ok : checkTreeNode 11 72 12 [6,1,9,8,0,4,0,0,3,2] [11] [] t176810 = true := by
  decide +kernel
def t176809 : CertTree := (.conflictDup 5 7 7 9)
theorem t176809_ok : checkTreeNode 11 72 12 [6,1,8,0,0,4,10,11,3,2] [] [] t176809 = true := by
  decide +kernel
def t176808 : CertTree := (.conflictDup 0 3 4 6)
theorem t176808_ok : checkTreeNode 11 72 12 [6,1,8,0,11,4,10,0,3,2] [] [] t176808 = true := by
  decide +kernel
def t176807 : CertTree := (.branch false t202988 [(4,t202989),(7,t202990)])
theorem t176807_ok : checkTreeNode 11 72 12 [6,1,8,11,0,4,10,0,3,2] [] [] t176807 = true := by
  dsimp only [t176807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202988_ok,t202989_ok,t202990_ok]
  decide +kernel
def t176806 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t176806_ok : checkTreeNode 11 72 12 [6,1,8,0,0,4,10,0,3,2] [11] [] t176806 = true := by
  decide +kernel
def t176805 : CertTree := (.conflictDup 4 6 7 9)
theorem t176805_ok : checkTreeNode 11 72 12 [6,1,8,0,10,4,0,11,3,2] [] [] t176805 = true := by
  decide +kernel
def t176804 : CertTree := (.conflictDup 0 3 5 7)
theorem t176804_ok : checkTreeNode 11 72 12 [6,1,8,0,10,4,11,0,3,2] [] [] t176804 = true := by
  decide +kernel
def t176803 : CertTree := (.branch false t202985 [(6,t202986),(7,t202987)])
theorem t176803_ok : checkTreeNode 11 72 12 [6,1,8,11,10,4,0,0,3,2] [] [] t176803 = true := by
  dsimp only [t176803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202985_ok,t202986_ok,t202987_ok]
  decide +kernel
def t176802 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t176802_ok : checkTreeNode 11 72 12 [6,1,8,0,10,4,0,0,3,2] [11] [] t176802 = true := by
  decide +kernel
def t176801 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t176801_ok : checkTreeNode 11 72 12 [6,1,8,10,0,4,0,11,3,2] [] [] t176801 = true := by
  decide +kernel
def t176800 : CertTree := (.conflictDup 0 3 5 7)
theorem t176800_ok : checkTreeNode 11 72 12 [6,1,8,10,0,4,11,0,3,2] [] [] t176800 = true := by
  decide +kernel
def t176799 : CertTree := (.conflictDup 0 3 4 6)
theorem t176799_ok : checkTreeNode 11 72 12 [6,1,8,10,11,4,0,0,3,2] [] [] t176799 = true := by
  decide +kernel
def t176798 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t176798_ok : checkTreeNode 11 72 12 [6,1,8,10,0,4,0,0,3,2] [11] [] t176798 = true := by
  decide +kernel
def t142429 : CertTree := (.branch false t176855 [(3,t176856),(4,t176857),(7,t176858)])
theorem t142429_ok : checkTreeNode 11 72 11 [9,1,6,0,0,4,8,0,3,2] [] [] t142429 = true := by
  dsimp only [t142429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176855_ok,t176856_ok,t176857_ok,t176858_ok]
  decide +kernel
def t142428 : CertTree := (.branch false t176851 [(3,t176852),(6,t176853),(7,t176854)])
theorem t142428_ok : checkTreeNode 11 72 11 [9,1,6,0,8,4,0,0,3,2] [] [] t142428 = true := by
  dsimp only [t142428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176851_ok,t176852_ok,t176853_ok,t176854_ok]
  decide +kernel
def t142427 : CertTree := (.advance 7 9 t176850)
theorem t142427_ok : checkTreeNode 11 72 11 [6,1,0,9,0,4,10,8,3,2] [] [] t142427 = true := by
  dsimp only [t142427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176850_ok]
  decide +kernel
def t142426 : CertTree := (.advance 7 9 t176849)
theorem t142426_ok : checkTreeNode 11 72 11 [6,1,0,9,10,4,0,8,3,2] [] [] t142426 = true := by
  dsimp only [t142426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176849_ok]
  decide +kernel
def t142425 : CertTree := (.conflictDup 1 3 7 9)
theorem t142425_ok : checkTreeNode 11 72 11 [6,1,10,9,0,4,0,8,3,2] [] [] t142425 = true := by
  decide +kernel
def t142424 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142424_ok : checkTreeNode 11 72 11 [6,1,0,9,0,4,0,8,3,2] [10] [] t142424 = true := by
  decide +kernel
def t142423 : CertTree := (.conflictDup 4 6 7 9)
theorem t142423_ok : checkTreeNode 11 72 11 [6,1,0,0,9,4,8,10,3,2] [] [] t142423 = true := by
  decide +kernel
def t142422 : CertTree := (.branch false t176846 [(2,t176847),(7,t176848)])
theorem t142422_ok : checkTreeNode 11 72 11 [6,1,0,10,9,4,8,0,3,2] [] [] t142422 = true := by
  dsimp only [t142422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176846_ok,t176847_ok,t176848_ok]
  decide +kernel
def t142421 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t142421_ok : checkTreeNode 11 72 11 [6,1,10,0,9,4,8,0,3,2] [] [] t142421 = true := by
  decide +kernel
def t142420 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142420_ok : checkTreeNode 11 72 11 [6,1,0,0,9,4,8,0,3,2] [10] [] t142420 = true := by
  decide +kernel
def t142419 : CertTree := (.branch false t176843 [(2,t176844),(4,t176845)])
theorem t142419_ok : checkTreeNode 11 72 11 [6,1,0,9,0,4,8,10,3,2] [] [] t142419 = true := by
  dsimp only [t142419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176843_ok,t176844_ok,t176845_ok]
  decide +kernel
def t142418 : CertTree := (.branch false t176840 [(2,t176841),(7,t176842)])
theorem t142418_ok : checkTreeNode 11 72 11 [6,1,0,9,10,4,8,0,3,2] [] [] t142418 = true := by
  dsimp only [t142418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176840_ok,t176841_ok,t176842_ok]
  decide +kernel
def t142417 : CertTree := (.advance 1 3 t176839)
theorem t142417_ok : checkTreeNode 11 72 11 [6,1,10,9,0,4,8,0,3,2] [] [] t142417 = true := by
  dsimp only [t142417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176839_ok]
  decide +kernel
def t142416 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142416_ok : checkTreeNode 11 72 11 [6,1,0,9,0,4,8,0,3,2] [10] [] t142416 = true := by
  decide +kernel
def t142415 : CertTree := (.branch false t176835 [(3,t176836),(4,t176837),(7,t176838)])
theorem t142415_ok : checkTreeNode 11 72 11 [6,1,9,0,0,4,8,0,3,2] [] [] t142415 = true := by
  dsimp only [t142415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176835_ok,t176836_ok,t176837_ok,t176838_ok]
  decide +kernel
def t142414 : CertTree := (.conflictDup 5 7 7 9)
theorem t142414_ok : checkTreeNode 11 72 11 [6,1,0,0,8,4,9,10,3,2] [] [] t142414 = true := by
  decide +kernel
def t142413 : CertTree := (.branch false t176832 [(2,t176833),(7,t176834)])
theorem t142413_ok : checkTreeNode 11 72 11 [6,1,0,10,8,4,9,0,3,2] [] [] t142413 = true := by
  dsimp only [t142413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176832_ok,t176833_ok,t176834_ok]
  decide +kernel
def t142412 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t142412_ok : checkTreeNode 11 72 11 [6,1,10,0,8,4,9,0,3,2] [] [] t142412 = true := by
  decide +kernel
def t142411 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142411_ok : checkTreeNode 11 72 11 [6,1,0,0,8,4,9,0,3,2] [10] [] t142411 = true := by
  decide +kernel
def t142410 : CertTree := (.branch false t176829 [(2,t176830),(6,t176831)])
theorem t142410_ok : checkTreeNode 11 72 11 [6,1,0,9,8,4,0,10,3,2] [] [] t142410 = true := by
  dsimp only [t142410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176829_ok,t176830_ok,t176831_ok]
  decide +kernel
def t142409 : CertTree := (.branch false t176826 [(2,t176827),(7,t176828)])
theorem t142409_ok : checkTreeNode 11 72 11 [6,1,0,9,8,4,10,0,3,2] [] [] t142409 = true := by
  dsimp only [t142409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176826_ok,t176827_ok,t176828_ok]
  decide +kernel
def t142408 : CertTree := (.conflictDup 0 3 3 5)
theorem t142408_ok : checkTreeNode 11 72 11 [6,1,10,9,8,4,0,0,3,2] [] [] t142408 = true := by
  decide +kernel
def t142407 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142407_ok : checkTreeNode 11 72 11 [6,1,0,9,8,4,0,0,3,2] [10] [] t142407 = true := by
  decide +kernel
def t142406 : CertTree := (.branch false t176822 [(3,t176823),(6,t176824),(7,t176825)])
theorem t142406_ok : checkTreeNode 11 72 11 [6,1,9,0,8,4,0,0,3,2] [] [] t142406 = true := by
  dsimp only [t142406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176822_ok,t176823_ok,t176824_ok,t176825_ok]
  decide +kernel
def t142405 : CertTree := (.conflictDup 5 7 7 10)
theorem t142405_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,10,9,3,2] [] [] t142405 = true := by
  decide +kernel
def t142404 : CertTree := (.conflictDup 4 6 7 10)
theorem t142404_ok : checkTreeNode 11 72 11 [6,1,0,8,10,4,0,9,3,2] [] [] t142404 = true := by
  decide +kernel
def t142403 : CertTree := (.advance 1 3 t176821)
theorem t142403_ok : checkTreeNode 11 72 11 [6,1,10,8,0,4,0,9,3,2] [] [] t142403 = true := by
  dsimp only [t142403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176821_ok]
  decide +kernel
def t142402 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142402_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,0,9,3,2] [10] [] t142402 = true := by
  decide +kernel
def t142401 : CertTree := (.conflictDup 5 7 7 9)
theorem t142401_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,9,10,3,2] [] [] t142401 = true := by
  decide +kernel
def t142400 : CertTree := (.branch false t176818 [(2,t176819),(7,t176820)])
theorem t142400_ok : checkTreeNode 11 72 11 [6,1,0,8,10,4,9,0,3,2] [] [] t142400 = true := by
  dsimp only [t142400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176818_ok,t176819_ok,t176820_ok]
  decide +kernel
def t142399 : CertTree := (.advance 1 3 t176817)
theorem t142399_ok : checkTreeNode 11 72 11 [6,1,10,8,0,4,9,0,3,2] [] [] t142399 = true := by
  dsimp only [t142399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176817_ok]
  decide +kernel
def t142398 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142398_ok : checkTreeNode 11 72 11 [6,1,0,8,0,4,9,0,3,2] [10] [] t142398 = true := by
  decide +kernel
def t142397 : CertTree := (.conflictDup 4 6 7 9)
theorem t142397_ok : checkTreeNode 11 72 11 [6,1,0,8,9,4,0,10,3,2] [] [] t142397 = true := by
  decide +kernel
def t142396 : CertTree := (.branch false t176814 [(2,t176815),(7,t176816)])
theorem t142396_ok : checkTreeNode 11 72 11 [6,1,0,8,9,4,10,0,3,2] [] [] t142396 = true := by
  dsimp only [t142396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176814_ok,t176815_ok,t176816_ok]
  decide +kernel
def t142395 : CertTree := (.conflictDup 0 3 3 5)
theorem t142395_ok : checkTreeNode 11 72 11 [6,1,10,8,9,4,0,0,3,2] [] [] t142395 = true := by
  decide +kernel
def t142394 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142394_ok : checkTreeNode 11 72 11 [6,1,0,8,9,4,0,0,3,2] [10] [] t142394 = true := by
  decide +kernel
def t142393 : CertTree := (.branch false t176810 [(4,t176811),(6,t176812),(7,t176813)])
theorem t142393_ok : checkTreeNode 11 72 11 [6,1,9,8,0,4,0,0,3,2] [] [] t142393 = true := by
  dsimp only [t142393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176810_ok,t176811_ok,t176812_ok,t176813_ok]
  decide +kernel
def t142392 : CertTree := (.conflictDup 0 3 7 10)
theorem t142392_ok : checkTreeNode 11 72 11 [6,1,8,0,0,4,0,10,3,2] [] [] t142392 = true := by
  decide +kernel
def t142391 : CertTree := (.branch false t176806 [(3,t176807),(4,t176808),(7,t176809)])
theorem t142391_ok : checkTreeNode 11 72 11 [6,1,8,0,0,4,10,0,3,2] [] [] t142391 = true := by
  dsimp only [t142391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176806_ok,t176807_ok,t176808_ok,t176809_ok]
  decide +kernel
def t142390 : CertTree := (.branch false t176802 [(3,t176803),(6,t176804),(7,t176805)])
theorem t142390_ok : checkTreeNode 11 72 11 [6,1,8,0,10,4,0,0,3,2] [] [] t142390 = true := by
  dsimp only [t142390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176802_ok,t176803_ok,t176804_ok,t176805_ok]
  decide +kernel
def t142389 : CertTree := (.branch false t176798 [(4,t176799),(6,t176800),(7,t176801)])
theorem t142389_ok : checkTreeNode 11 72 11 [6,1,8,10,0,4,0,0,3,2] [] [] t142389 = true := by
  dsimp only [t142389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176798_ok,t176799_ok,t176800_ok,t176801_ok]
  decide +kernel
def t142388 : CertTree := (.dual 30 [(1,p 0x55528e62278c41852082902),(2,p 0x55520e61e68a41842082102),(2,p 0x54f1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t142388_ok : checkTreeNode 11 72 11 [6,1,8,0,0,4,0,0,3,2] [10] [] t142388 = true := by
  decide +kernel
def t102968 : CertTree := (.conflictDup 5 7 7 9)
theorem t102968_ok : checkTreeNode 11 72 10 [0,1,6,0,0,4,8,9,3,2] [] [] t102968 = true := by
  decide +kernel
def t102967 : CertTree := (.dual 2501 [(139,p 0x2a520e290612828f18830c4109),(972,p 0x2108084205)] [])
theorem t102967_ok : checkTreeNode 11 72 10 [0,1,6,0,9,4,8,0,3,2] [] [] t102967 = true := by
  decide +kernel
def t102966 : CertTree := (.dual 10004 [(455,p 0x2a520e29061e394818a30c5109),(454,p 0x29080c5287),(2273,p 0x25080c5287)] [])
theorem t102966_ok : checkTreeNode 11 72 10 [0,1,6,9,0,4,8,0,3,2] [] [] t102966 = true := by
  decide +kernel
def t102965 : CertTree := (.advance 0 2 t142429)
theorem t102965_ok : checkTreeNode 11 72 10 [9,1,6,0,0,4,8,0,3,2] [] [] t102965 = true := by
  dsimp only [t102965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142429_ok]
  decide +kernel
def t102964 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f18830a410b),(2,p 0x54a41c420c3cd1483084109),(2,p 0xa42068a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t102964_ok : checkTreeNode 11 72 10 [0,1,6,0,0,4,8,0,3,2] [9] [] t102964 = true := by
  decide +kernel
def t102963 : CertTree := (.conflictDup 4 6 7 9)
theorem t102963_ok : checkTreeNode 11 72 10 [0,1,6,0,8,4,0,9,3,2] [] [] t102963 = true := by
  decide +kernel
def t102962 : CertTree := (.dual 2501 [(139,p 0x2a520e290612828f18830c4109),(972,p 0x2108084205)] [])
theorem t102962_ok : checkTreeNode 11 72 10 [0,1,6,0,8,4,9,0,3,2] [] [] t102962 = true := by
  decide +kernel
def t102961 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t102961_ok : checkTreeNode 11 72 10 [0,1,6,9,8,4,0,0,3,2] [] [] t102961 = true := by
  decide +kernel
def t102960 : CertTree := (.advance 0 2 t142428)
theorem t102960_ok : checkTreeNode 11 72 10 [9,1,6,0,8,4,0,0,3,2] [] [] t102960 = true := by
  dsimp only [t102960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142428_ok]
  decide +kernel
def t102959 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t102959_ok : checkTreeNode 11 72 10 [0,1,6,0,8,4,0,0,3,2] [9] [] t102959 = true := by
  decide +kernel
def t102958 : CertTree := (.conflictDup 5 7 7 10)
theorem t102958_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,9,8,3,2] [] [] t102958 = true := by
  decide +kernel
def t102957 : CertTree := (.conflictDup 4 6 7 10)
theorem t102957_ok : checkTreeNode 11 72 10 [6,1,0,0,9,4,0,8,3,2] [] [] t102957 = true := by
  decide +kernel
def t102956 : CertTree := (.branch false t142424 [(2,t142425),(4,t142426),(6,t142427)])
theorem t102956_ok : checkTreeNode 11 72 10 [6,1,0,9,0,4,0,8,3,2] [] [] t102956 = true := by
  dsimp only [t102956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142424_ok,t142425_ok,t142426_ok,t142427_ok]
  decide +kernel
def t102955 : CertTree := (.dual 2 [(1,p 0xf1ce61a2108),(1,p 0x2108)] [])
theorem t102955_ok : checkTreeNode 11 72 10 [6,1,9,0,0,4,0,8,3,2] [] [] t102955 = true := by
  decide +kernel
def t102954 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t102954_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,0,8,3,2] [9] [] t102954 = true := by
  decide +kernel
def t102953 : CertTree := (.conflictDup 5 7 7 9)
theorem t102953_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,8,9,3,2] [] [] t102953 = true := by
  decide +kernel
def t102952 : CertTree := (.branch false t142420 [(2,t142421),(3,t142422),(7,t142423)])
theorem t102952_ok : checkTreeNode 11 72 10 [6,1,0,0,9,4,8,0,3,2] [] [] t102952 = true := by
  dsimp only [t102952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142420_ok,t142421_ok,t142422_ok,t142423_ok]
  decide +kernel
def t102951 : CertTree := (.branch false t142416 [(2,t142417),(4,t142418),(7,t142419)])
theorem t102951_ok : checkTreeNode 11 72 10 [6,1,0,9,0,4,8,0,3,2] [] [] t102951 = true := by
  dsimp only [t102951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142416_ok,t142417_ok,t142418_ok,t142419_ok]
  decide +kernel
def t102950 : CertTree := (.advance 1 3 t142415)
theorem t102950_ok : checkTreeNode 11 72 10 [6,1,9,0,0,4,8,0,3,2] [] [] t102950 = true := by
  dsimp only [t102950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142415_ok]
  decide +kernel
def t102949 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t102949_ok : checkTreeNode 11 72 10 [6,1,0,0,0,4,8,0,3,2] [9] [] t102949 = true := by
  decide +kernel
def t102948 : CertTree := (.conflictDup 4 6 7 9)
theorem t102948_ok : checkTreeNode 11 72 10 [6,1,0,0,8,4,0,9,3,2] [] [] t102948 = true := by
  decide +kernel
def t102947 : CertTree := (.branch false t142411 [(2,t142412),(3,t142413),(7,t142414)])
theorem t102947_ok : checkTreeNode 11 72 10 [6,1,0,0,8,4,9,0,3,2] [] [] t102947 = true := by
  dsimp only [t102947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142411_ok,t142412_ok,t142413_ok,t142414_ok]
  decide +kernel
def t102946 : CertTree := (.branch false t142407 [(2,t142408),(6,t142409),(7,t142410)])
theorem t102946_ok : checkTreeNode 11 72 10 [6,1,0,9,8,4,0,0,3,2] [] [] t102946 = true := by
  dsimp only [t102946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142407_ok,t142408_ok,t142409_ok,t142410_ok]
  decide +kernel
def t102945 : CertTree := (.advance 1 3 t142406)
theorem t102945_ok : checkTreeNode 11 72 10 [6,1,9,0,8,4,0,0,3,2] [] [] t102945 = true := by
  dsimp only [t102945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142406_ok]
  decide +kernel
def t102944 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t102944_ok : checkTreeNode 11 72 10 [6,1,0,0,8,4,0,0,3,2] [9] [] t102944 = true := by
  decide +kernel
def t102943 : CertTree := (.branch false t142402 [(2,t142403),(4,t142404),(6,t142405)])
theorem t102943_ok : checkTreeNode 11 72 10 [6,1,0,8,0,4,0,9,3,2] [] [] t102943 = true := by
  dsimp only [t102943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142402_ok,t142403_ok,t142404_ok,t142405_ok]
  decide +kernel
def t102942 : CertTree := (.branch false t142398 [(2,t142399),(4,t142400),(7,t142401)])
theorem t102942_ok : checkTreeNode 11 72 10 [6,1,0,8,0,4,9,0,3,2] [] [] t102942 = true := by
  dsimp only [t102942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142398_ok,t142399_ok,t142400_ok,t142401_ok]
  decide +kernel
def t102941 : CertTree := (.branch false t142394 [(2,t142395),(6,t142396),(7,t142397)])
theorem t102941_ok : checkTreeNode 11 72 10 [6,1,0,8,9,4,0,0,3,2] [] [] t102941 = true := by
  dsimp only [t102941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142394_ok,t142395_ok,t142396_ok,t142397_ok]
  decide +kernel
def t102940 : CertTree := (.advance 1 3 t142393)
theorem t102940_ok : checkTreeNode 11 72 10 [6,1,9,8,0,4,0,0,3,2] [] [] t102940 = true := by
  dsimp only [t102940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142393_ok]
  decide +kernel
def t102939 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102939_ok : checkTreeNode 11 72 10 [6,1,0,8,0,4,0,0,3,2] [9] [] t102939 = true := by
  decide +kernel
def t102938 : CertTree := (.branch false t142388 [(3,t142389),(4,t142390),(6,t142391),(7,t142392)])
theorem t102938_ok : checkTreeNode 11 72 10 [6,1,8,0,0,4,0,0,3,2] [] [] t102938 = true := by
  dsimp only [t102938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142388_ok,t142389_ok,t142390_ok,t142391_ok,t142392_ok]
  decide +kernel
def t63711 : CertTree := (.dual 16 [(1,p 0x2a51cc3cd18830c4109),(6,p 0x739c5884205)] [])
theorem t63711_ok : checkTreeNode 11 72 9 [0,1,6,0,0,4,0,8,3,2] [] [] t63711 = true := by
  decide +kernel
def t63710 : CertTree := (.branch false t102964 [(0,t102965),(3,t102966),(4,t102967),(7,t102968)])
theorem t63710_ok : checkTreeNode 11 72 9 [0,1,6,0,0,4,8,0,3,2] [] [] t63710 = true := by
  dsimp only [t63710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102964_ok,t102965_ok,t102966_ok,t102967_ok,t102968_ok]
  decide +kernel
def t63709 : CertTree := (.branch false t102959 [(0,t102960),(3,t102961),(6,t102962),(7,t102963)])
theorem t63709_ok : checkTreeNode 11 72 9 [0,1,6,0,8,4,0,0,3,2] [] [] t63709 = true := by
  dsimp only [t63709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102959_ok,t102960_ok,t102961_ok,t102962_ok,t102963_ok]
  decide +kernel
def t63708 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t63708_ok : checkTreeNode 11 72 9 [0,1,6,8,0,4,0,0,3,2] [] [] t63708 = true := by
  decide +kernel
def t63707 : CertTree := (.dual 10000 [(3333,p 0x2a78e730d24420c2104),(3334,p 0x739c294a)] [])
theorem t63707_ok : checkTreeNode 11 72 9 [8,1,6,0,0,4,0,0,3,2] [] [] t63707 = true := by
  decide +kernel
def t63706 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f18830a410b),(2,p 0xaaa41cc3cd1483084109),(2,p 0x153c739868a4207),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t63706_ok : checkTreeNode 11 72 9 [0,1,6,0,0,4,0,0,3,2] [8] [] t63706 = true := by
  decide +kernel
def t63705 : CertTree := (.branch false t102954 [(2,t102955),(3,t102956),(4,t102957),(6,t102958)])
theorem t63705_ok : checkTreeNode 11 72 9 [6,1,0,0,0,4,0,8,3,2] [] [] t63705 = true := by
  dsimp only [t63705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102954_ok,t102955_ok,t102956_ok,t102957_ok,t102958_ok]
  decide +kernel
def t63704 : CertTree := (.branch false t102949 [(2,t102950),(3,t102951),(4,t102952),(7,t102953)])
theorem t63704_ok : checkTreeNode 11 72 9 [6,1,0,0,0,4,8,0,3,2] [] [] t63704 = true := by
  dsimp only [t63704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102949_ok,t102950_ok,t102951_ok,t102952_ok,t102953_ok]
  decide +kernel
def t63703 : CertTree := (.branch false t102944 [(2,t102945),(3,t102946),(6,t102947),(7,t102948)])
theorem t63703_ok : checkTreeNode 11 72 9 [6,1,0,0,8,4,0,0,3,2] [] [] t63703 = true := by
  dsimp only [t63703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102944_ok,t102945_ok,t102946_ok,t102947_ok,t102948_ok]
  decide +kernel
def t63702 : CertTree := (.branch false t102939 [(2,t102940),(4,t102941),(6,t102942),(7,t102943)])
theorem t63702_ok : checkTreeNode 11 72 9 [6,1,0,8,0,4,0,0,3,2] [] [] t63702 = true := by
  dsimp only [t63702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102939_ok,t102940_ok,t102941_ok,t102942_ok,t102943_ok]
  decide +kernel
def t63701 : CertTree := (.advance 1 3 t102938)
theorem t63701_ok : checkTreeNode 11 72 9 [6,1,8,0,0,4,0,0,3,2] [] [] t63701 = true := by
  dsimp only [t63701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102938_ok]
  decide +kernel
def t63700 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63700_ok : checkTreeNode 11 72 9 [6,1,0,0,0,4,0,0,3,2] [8] [] t63700 = true := by
  decide +kernel
def t32497 : CertTree := (.branch false t63706 [(0,t63707),(3,t63708),(4,t63709),(6,t63710),(7,t63711)])
theorem t32497_ok : checkTreeNode 11 72 8 [0,1,6,0,0,4,0,0,3,2] [] [] t32497 = true := by
  dsimp only [t32497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63706_ok,t63707_ok,t63708_ok,t63709_ok,t63710_ok,t63711_ok]
  decide +kernel
def t32496 : CertTree := (.branch false t63700 [(2,t63701),(3,t63702),(4,t63703),(6,t63704),(7,t63705)])
theorem t32496_ok : checkTreeNode 11 72 8 [6,1,0,0,0,4,0,0,3,2] [] [] t32496 = true := by
  dsimp only [t32496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63700_ok,t63701_ok,t63702_ok,t63703_ok,t63704_ok,t63705_ok]
  decide +kernel
def t13788 : CertTree := (.advance 1 3 t32497)
theorem t13788_ok : checkTreeNode 11 72 7 [0,1,6,0,0,4,0,0,3,2] [] [] t13788 = true := by
  dsimp only [t13788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32497_ok]
  decide +kernel
def t13787 : CertTree := (.advance 0 2 t32496)
theorem t13787_ok : checkTreeNode 11 72 7 [6,1,0,0,0,4,0,0,3,2] [] [] t13787 = true := by
  dsimp only [t13787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32496_ok]
  decide +kernel
end Pure11L72
