import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t217674 : CertTree := (.conflictDup 2 6 6 10)
theorem t217674_ok : checkTreeNode 11 72 14 [2,0,1,10,8,6,13,3,4,5] [] [] t217674 = true := by
  decide +kernel
def t217673 : CertTree := (.conflictDup 1 3 4 6)
theorem t217673_ok : checkTreeNode 11 72 14 [2,13,1,10,8,6,0,3,4,5] [] [] t217673 = true := by
  decide +kernel
def t217672 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217672_ok : checkTreeNode 11 72 14 [2,0,1,10,8,6,0,3,4,5] [13] [] t217672 = true := by
  decide +kernel
def t217671 : CertTree := (.conflictDup 2 6 6 10)
theorem t217671_ok : checkTreeNode 11 72 14 [2,0,1,10,6,8,13,3,4,5] [] [] t217671 = true := by
  decide +kernel
def t217670 : CertTree := (.conflictDup 1 3 4 6)
theorem t217670_ok : checkTreeNode 11 72 14 [2,13,1,10,6,8,0,3,4,5] [] [] t217670 = true := by
  decide +kernel
def t217669 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217669_ok : checkTreeNode 11 72 14 [2,0,1,10,6,8,0,3,4,5] [13] [] t217669 = true := by
  decide +kernel
def t203228 : CertTree := (.branch false t217672 [(1,t217673),(6,t217674)])
theorem t203228_ok : checkTreeNode 11 72 13 [2,0,1,10,8,6,0,3,4,5] [] [] t203228 = true := by
  dsimp only [t203228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217672_ok,t217673_ok,t217674_ok]
  decide +kernel
def t203227 : CertTree := (.branch false t217669 [(1,t217670),(6,t217671)])
theorem t203227_ok : checkTreeNode 11 72 13 [2,0,1,10,6,8,0,3,4,5] [] [] t203227 = true := by
  dsimp only [t203227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217669_ok,t217670_ok,t217671_ok]
  decide +kernel
def t177116 : CertTree := (.advance 7 10 t203228)
theorem t177116_ok : checkTreeNode 11 72 12 [2,0,1,10,8,6,0,3,4,5] [] [] t177116 = true := by
  dsimp only [t177116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203228_ok]
  decide +kernel
def t177115 : CertTree := (.advance 7 10 t203227)
theorem t177115_ok : checkTreeNode 11 72 12 [2,0,1,10,6,8,0,3,4,5] [] [] t177115 = true := by
  dsimp only [t177115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203227_ok]
  decide +kernel
def t177114 : CertTree := (.conflictDup 4 6 7 9)
theorem t177114_ok : checkTreeNode 11 72 12 [2,6,1,0,10,4,0,3,11,5] [] [] t177114 = true := by
  decide +kernel
def t177113 : CertTree := (.conflictDup 4 6 6 8)
theorem t177113_ok : checkTreeNode 11 72 12 [2,6,1,0,10,4,11,3,0,5] [] [] t177113 = true := by
  decide +kernel
def t177112 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t177112_ok : checkTreeNode 11 72 12 [2,6,1,11,10,4,0,3,0,5] [] [] t177112 = true := by
  decide +kernel
def t177111 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177111_ok : checkTreeNode 11 72 12 [2,6,1,0,10,4,0,3,0,5] [11] [] t177111 = true := by
  decide +kernel
def t142650 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t142650_ok : checkTreeNode 11 72 11 [2,0,1,0,8,6,10,3,4,5] [] [] t142650 = true := by
  decide +kernel
def t142649 : CertTree := (.advance 2 4 t177116)
theorem t142649_ok : checkTreeNode 11 72 11 [2,0,1,10,8,6,0,3,4,5] [] [] t142649 = true := by
  dsimp only [t142649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177116_ok]
  decide +kernel
def t142648 : CertTree := (.conflictDup 0 2 7 10)
theorem t142648_ok : checkTreeNode 11 72 11 [2,10,1,0,8,6,0,3,4,5] [] [] t142648 = true := by
  decide +kernel
def t142647 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142647_ok : checkTreeNode 11 72 11 [2,0,1,0,8,6,0,3,4,5] [10] [] t142647 = true := by
  decide +kernel
def t142646 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142646_ok : checkTreeNode 11 72 11 [2,0,1,0,6,8,10,3,4,5] [] [] t142646 = true := by
  decide +kernel
def t142645 : CertTree := (.advance 2 4 t177115)
theorem t142645_ok : checkTreeNode 11 72 11 [2,0,1,10,6,8,0,3,4,5] [] [] t142645 = true := by
  dsimp only [t142645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177115_ok]
  decide +kernel
def t142644 : CertTree := (.conflictDup 0 2 7 10)
theorem t142644_ok : checkTreeNode 11 72 11 [2,10,1,0,6,8,0,3,4,5] [] [] t142644 = true := by
  decide +kernel
def t142643 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142643_ok : checkTreeNode 11 72 11 [2,0,1,0,6,8,0,3,4,5] [10] [] t142643 = true := by
  decide +kernel
def t142642 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t142642_ok : checkTreeNode 11 72 11 [2,6,1,0,0,4,0,3,10,5] [] [] t142642 = true := by
  decide +kernel
def t142641 : CertTree := (.dual 10000 [(1667,p 0x1525281a48841842082102),(1666,p 0x5494a06922106)] [])
theorem t142641_ok : checkTreeNode 11 72 11 [2,6,1,0,0,4,10,3,0,5] [] [] t142641 = true := by
  decide +kernel
def t142640 : CertTree := (.branch false t177111 [(3,t177112),(6,t177113),(8,t177114)])
theorem t142640_ok : checkTreeNode 11 72 11 [2,6,1,0,10,4,0,3,0,5] [] [] t142640 = true := by
  dsimp only [t142640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177111_ok,t177112_ok,t177113_ok,t177114_ok]
  decide +kernel
def t142639 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t142639_ok : checkTreeNode 11 72 11 [2,6,1,10,0,4,0,3,0,5] [] [] t142639 = true := by
  decide +kernel
def t142638 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t142638_ok : checkTreeNode 11 72 11 [2,6,1,0,0,4,0,3,0,5] [10] [] t142638 = true := by
  decide +kernel
def t103206 : CertTree := (.branch false t142647 [(1,t142648),(3,t142649),(6,t142650)])
theorem t103206_ok : checkTreeNode 11 72 10 [2,0,1,0,8,6,0,3,4,5] [] [] t103206 = true := by
  dsimp only [t103206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142647_ok,t142648_ok,t142649_ok,t142650_ok]
  decide +kernel
def t103205 : CertTree := (.branch false t142643 [(1,t142644),(3,t142645),(6,t142646)])
theorem t103205_ok : checkTreeNode 11 72 10 [2,0,1,0,6,8,0,3,4,5] [] [] t103205 = true := by
  dsimp only [t103205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142643_ok,t142644_ok,t142645_ok,t142646_ok]
  decide +kernel
def t103204 : CertTree := (.branch false t142638 [(3,t142639),(4,t142640),(6,t142641),(8,t142642)])
theorem t103204_ok : checkTreeNode 11 72 10 [2,6,1,0,0,4,0,3,0,5] [] [] t103204 = true := by
  dsimp only [t103204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142638_ok,t142639_ok,t142640_ok,t142641_ok,t142642_ok]
  decide +kernel
def t103203 : CertTree := (.conflictDup 6 8 8 10)
theorem t103203_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,9,3,5,7] [] [] t103203 = true := by
  decide +kernel
def t103202 : CertTree := (.conflictDup 3 5 7 10)
theorem t103202_ok : checkTreeNode 11 72 10 [2,0,1,9,6,4,0,3,5,7] [] [] t103202 = true := by
  decide +kernel
def t103201 : CertTree := (.conflictDup 0 3 8 10)
theorem t103201_ok : checkTreeNode 11 72 10 [2,9,1,0,6,4,0,3,5,7] [] [] t103201 = true := by
  decide +kernel
def t103200 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103200_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,0,3,5,7] [9] [] t103200 = true := by
  decide +kernel
def t64011 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64011_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,8,3,4,5] [] [] t64011 = true := by
  decide +kernel
def t64010 : CertTree := (.advance 8 10 t103206)
theorem t64010_ok : checkTreeNode 11 72 9 [2,0,1,0,8,6,0,3,4,5] [] [] t64010 = true := by
  dsimp only [t64010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103206_ok]
  decide +kernel
def t64009 : CertTree := (.conflictDup 2 4 8 10)
theorem t64009_ok : checkTreeNode 11 72 9 [2,0,1,8,0,6,0,3,4,5] [] [] t64009 = true := by
  decide +kernel
def t64008 : CertTree := (.conflictDup 1 3 8 10)
theorem t64008_ok : checkTreeNode 11 72 9 [2,8,1,0,0,6,0,3,4,5] [] [] t64008 = true := by
  decide +kernel
def t64007 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64007_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,0,3,4,5] [8] [] t64007 = true := by
  decide +kernel
def t64006 : CertTree := (.dual 10002 [(417,p 0x98c628d1883122082),(625,p 0x88c628b14830e1882),(833,p 0x68c628b14830e1882),(417,p 0x68c628910830e1882),(2083,p 0x318c)] [])
theorem t64006_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,8,3,4,5] [] [] t64006 = true := by
  decide +kernel
def t64005 : CertTree := (.advance 8 10 t103205)
theorem t64005_ok : checkTreeNode 11 72 9 [2,0,1,0,6,8,0,3,4,5] [] [] t64005 = true := by
  dsimp only [t64005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103205_ok]
  decide +kernel
def t64004 : CertTree := (.conflictDup 2 4 8 10)
theorem t64004_ok : checkTreeNode 11 72 9 [2,0,1,8,6,0,0,3,4,5] [] [] t64004 = true := by
  decide +kernel
def t64003 : CertTree := (.conflictDup 1 3 8 10)
theorem t64003_ok : checkTreeNode 11 72 9 [2,8,1,0,6,0,0,3,4,5] [] [] t64003 = true := by
  decide +kernel
def t64002 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64002_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,0,3,4,5] [8] [] t64002 = true := by
  decide +kernel
def t64001 : CertTree := (.conflictDup 5 7 7 10)
theorem t64001_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,8,3,4,6] [] [] t64001 = true := by
  decide +kernel
def t64000 : CertTree := (.conflictDup 4 6 7 10)
theorem t64000_ok : checkTreeNode 11 72 9 [2,0,1,0,8,5,0,3,4,6] [] [] t64000 = true := by
  decide +kernel
def t63999 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t63999_ok : checkTreeNode 11 72 9 [2,0,1,8,0,5,0,3,4,6] [] [] t63999 = true := by
  decide +kernel
def t63998 : CertTree := (.conflictDup 0 2 8 10)
theorem t63998_ok : checkTreeNode 11 72 9 [2,8,1,0,0,5,0,3,4,6] [] [] t63998 = true := by
  decide +kernel
def t63997 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t63997_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,0,3,4,6] [8] [] t63997 = true := by
  decide +kernel
def t63996 : CertTree := (.dual 9998 [(247,p 0x990628d1483162882),(185,p 0x990628b1483162882),(617,p 0x990628b1483122082),(247,p 0x890628b1483122082),(185,p 0x88e628b1483122082),(62,p 0xe1882)] [])
theorem t63996_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,8,3,4,6] [] [] t63996 = true := by
  decide +kernel
def t63995 : CertTree := (.conflictDup 4 6 7 10)
theorem t63995_ok : checkTreeNode 11 72 9 [2,0,1,0,5,8,0,3,4,6] [] [] t63995 = true := by
  decide +kernel
def t63994 : CertTree := (.conflictDup 3 5 7 10)
theorem t63994_ok : checkTreeNode 11 72 9 [2,0,1,8,5,0,0,3,4,6] [] [] t63994 = true := by
  decide +kernel
def t63993 : CertTree := (.conflictDup 0 2 8 10)
theorem t63993_ok : checkTreeNode 11 72 9 [2,8,1,0,5,0,0,3,4,6] [] [] t63993 = true := by
  decide +kernel
def t63992 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t63992_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,0,3,4,6] [8] [] t63992 = true := by
  decide +kernel
def t63991 : CertTree := (.advance 0 3 t103204)
theorem t63991_ok : checkTreeNode 11 72 9 [2,6,1,0,0,4,0,3,0,5] [] [] t63991 = true := by
  dsimp only [t63991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103204_ok]
  decide +kernel
def t63990 : CertTree := (.branch false t103200 [(1,t103201),(3,t103202),(6,t103203)])
theorem t63990_ok : checkTreeNode 11 72 9 [2,0,1,0,6,4,0,3,5,7] [] [] t63990 = true := by
  dsimp only [t63990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103200_ok,t103201_ok,t103202_ok,t103203_ok]
  decide +kernel
def t63989 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t63989_ok : checkTreeNode 11 72 9 [2,0,1,0,5,4,8,3,7,6] [] [] t63989 = true := by
  decide +kernel
def t63988 : CertTree := (.conflictDup 3 5 8 10)
theorem t63988_ok : checkTreeNode 11 72 9 [2,0,1,8,5,4,0,3,7,6] [] [] t63988 = true := by
  decide +kernel
def t63987 : CertTree := (.conflictDup 0 2 7 9)
theorem t63987_ok : checkTreeNode 11 72 9 [2,8,1,0,5,4,0,3,7,6] [] [] t63987 = true := by
  decide +kernel
def t63986 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63986_ok : checkTreeNode 11 72 9 [2,0,1,0,5,4,0,3,7,6] [8] [] t63986 = true := by
  decide +kernel
def t32883 : CertTree := (.branch false t64007 [(1,t64008),(3,t64009),(4,t64010),(6,t64011)])
theorem t32883_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,0,3,4,5] [] [] t32883 = true := by
  dsimp only [t32883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64007_ok,t64008_ok,t64009_ok,t64010_ok,t64011_ok]
  decide +kernel
def t32882 : CertTree := (.branch false t64002 [(1,t64003),(3,t64004),(5,t64005),(6,t64006)])
theorem t32882_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,0,3,4,5] [] [] t32882 = true := by
  dsimp only [t32882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64002_ok,t64003_ok,t64004_ok,t64005_ok,t64006_ok]
  decide +kernel
def t32881 : CertTree := (.branch false t63997 [(1,t63998),(3,t63999),(4,t64000),(6,t64001)])
theorem t32881_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,0,3,4,6] [] [] t32881 = true := by
  dsimp only [t32881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63997_ok,t63998_ok,t63999_ok,t64000_ok,t64001_ok]
  decide +kernel
def t32880 : CertTree := (.branch false t63992 [(1,t63993),(3,t63994),(5,t63995),(6,t63996)])
theorem t32880_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,0,3,4,6] [] [] t32880 = true := by
  dsimp only [t32880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63992_ok,t63993_ok,t63994_ok,t63995_ok,t63996_ok]
  decide +kernel
def t32879 : CertTree := (.conflictDup 5 7 8 10)
theorem t32879_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,7,3,6,5] [] [] t32879 = true := by
  decide +kernel
def t32878 : CertTree := (.conflictDup 4 6 8 10)
theorem t32878_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,0,3,6,5] [] [] t32878 = true := by
  decide +kernel
def t32877 : CertTree := (.dual 10003 [(439,p 0x1528e61e314818a3122082),(1140,p 0x1320e61a314818a3122082),(88,p 0x2241cc14a5122082)] [])
theorem t32877_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,0,3,6,5] [] [] t32877 = true := by
  decide +kernel
def t32876 : CertTree := (.conflictDup 0 2 7 9)
theorem t32876_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,0,3,6,5] [] [] t32876 = true := by
  decide +kernel
def t32875 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32875_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,0,3,6,5] [7] [] t32875 = true := by
  decide +kernel
def t32874 : CertTree := (.conflictDup 4 6 7 9)
theorem t32874_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,3,7,5] [] [] t32874 = true := by
  decide +kernel
def t32873 : CertTree := (.conflictDup 4 6 6 8)
theorem t32873_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,7,3,0,5] [] [] t32873 = true := by
  decide +kernel
def t32872 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32872_ok : checkTreeNode 11 72 8 [2,0,1,7,6,4,0,3,0,5] [] [] t32872 = true := by
  decide +kernel
def t32871 : CertTree := (.conflictDup 0 3 4 6)
theorem t32871_ok : checkTreeNode 11 72 8 [2,7,1,0,6,4,0,3,0,5] [] [] t32871 = true := by
  decide +kernel
def t32870 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32870_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,3,0,5] [7] [] t32870 = true := by
  decide +kernel
def t32869 : CertTree := (.advance 0 2 t63991)
theorem t32869_ok : checkTreeNode 11 72 8 [2,6,1,0,0,4,0,3,0,5] [] [] t32869 = true := by
  dsimp only [t32869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63991_ok]
  decide +kernel
def t32868 : CertTree := (.conflictDup 5 7 8 10)
theorem t32868_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,7,3,5,6] [] [] t32868 = true := by
  decide +kernel
def t32867 : CertTree := (.conflictDup 4 6 8 10)
theorem t32867_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,0,3,5,6] [] [] t32867 = true := by
  decide +kernel
def t32866 : CertTree := (.conflictDup 2 4 7 9)
theorem t32866_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,0,3,5,6] [] [] t32866 = true := by
  decide +kernel
def t32865 : CertTree := (.conflictDup 1 3 7 9)
theorem t32865_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,0,3,5,6] [] [] t32865 = true := by
  decide +kernel
def t32864 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32864_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,0,3,5,6] [7] [] t32864 = true := by
  decide +kernel
def t32863 : CertTree := (.advance 7 9 t63990)
theorem t32863_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,3,5,7] [] [] t32863 = true := by
  dsimp only [t32863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63990_ok]
  decide +kernel
def t32862 : CertTree := (.conflictDup 4 6 6 8)
theorem t32862_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,7,3,5,0] [] [] t32862 = true := by
  decide +kernel
def t32861 : CertTree := (.conflictDup 2 4 7 9)
theorem t32861_ok : checkTreeNode 11 72 8 [2,0,1,7,6,4,0,3,5,0] [] [] t32861 = true := by
  decide +kernel
def t32860 : CertTree := (.conflictDup 1 3 7 9)
theorem t32860_ok : checkTreeNode 11 72 8 [2,7,1,0,6,4,0,3,5,0] [] [] t32860 = true := by
  decide +kernel
def t32859 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t32859_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,3,5,0] [7] [] t32859 = true := by
  decide +kernel
def t32858 : CertTree := (.branch false t63986 [(1,t63987),(3,t63988),(6,t63989)])
theorem t32858_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,0,3,7,6] [] [] t32858 = true := by
  dsimp only [t32858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63986_ok,t63987_ok,t63988_ok,t63989_ok]
  decide +kernel
def t32857 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t32857_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,7,3,0,6] [] [] t32857 = true := by
  decide +kernel
def t32856 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32856_ok : checkTreeNode 11 72 8 [2,0,1,7,5,4,0,3,0,6] [] [] t32856 = true := by
  decide +kernel
def t32855 : CertTree := (.conflictDup 0 2 4 6)
theorem t32855_ok : checkTreeNode 11 72 8 [2,7,1,0,5,4,0,3,0,6] [] [] t32855 = true := by
  decide +kernel
def t32854 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32854_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,0,3,0,6] [7] [] t32854 = true := by
  decide +kernel
def t14107 : CertTree := (.conflictDup 6 8 8 10)
theorem t14107_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,6,3,4,5] [] [] t14107 = true := by
  decide +kernel
def t14106 : CertTree := (.advance 7 9 t32883)
theorem t14106_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,0,3,4,5] [] [] t14106 = true := by
  dsimp only [t14106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32883_ok]
  decide +kernel
def t14105 : CertTree := (.advance 7 9 t32882)
theorem t14105_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,0,3,4,5] [] [] t14105 = true := by
  dsimp only [t14105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32882_ok]
  decide +kernel
def t14104 : CertTree := (.conflictDup 2 4 7 9)
theorem t14104_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,0,3,4,5] [] [] t14104 = true := by
  decide +kernel
def t14103 : CertTree := (.conflictDup 0 3 8 10)
theorem t14103_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,0,3,4,5] [] [] t14103 = true := by
  decide +kernel
def t14102 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14102_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,0,3,4,5] [6] [] t14102 = true := by
  decide +kernel
def t14101 : CertTree := (.advance 7 9 t32881)
theorem t14101_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,3,4,6] [] [] t14101 = true := by
  dsimp only [t14101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32881_ok]
  decide +kernel
def t14100 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14100_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,6,3,4,0] [] [] t14100 = true := by
  decide +kernel
def t14099 : CertTree := (.dual 40 [(3,p 0x15294914a41528e612728d1883162882),(1,p 0x2a5292294810738b14830e1882),(2,p 0x2a5292294810738910830e1882),(1,p 0x2a529229480e738910830e1882),(13,p 0x5294)] [])
theorem t14099_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,0,3,4,0] [] [] t14099 = true := by
  decide +kernel
def t14098 : CertTree := (.conflictDup 2 4 7 9)
theorem t14098_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,0,3,4,0] [] [] t14098 = true := by
  decide +kernel
def t14097 : CertTree := (.conflictDup 1 3 7 9)
theorem t14097_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,0,3,4,0] [] [] t14097 = true := by
  decide +kernel
def t14096 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t14096_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,3,4,0] [6] [] t14096 = true := by
  decide +kernel
def t14095 : CertTree := (.advance 7 9 t32880)
theorem t14095_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,3,4,6] [] [] t14095 = true := by
  dsimp only [t14095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32880_ok]
  decide +kernel
def t14094 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14094_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,6,3,4,0] [] [] t14094 = true := by
  decide +kernel
def t14093 : CertTree := (.dual 40 [(3,p 0x15294914a41528e612728d1883162882),(1,p 0x2a5292294810738b14830e1882),(2,p 0x2a5292294810738910830e1882),(1,p 0x2a529229480e738910830e1882),(13,p 0x5294)] [])
theorem t14093_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,0,3,4,0] [] [] t14093 = true := by
  decide +kernel
def t14092 : CertTree := (.conflictDup 2 4 7 9)
theorem t14092_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,0,3,4,0] [] [] t14092 = true := by
  decide +kernel
def t14091 : CertTree := (.conflictDup 1 3 7 9)
theorem t14091_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,0,3,4,0] [] [] t14091 = true := by
  decide +kernel
def t14090 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t14090_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,3,4,0] [6] [] t14090 = true := by
  decide +kernel
def t14089 : CertTree := (.branch false t32875 [(1,t32876),(3,t32877),(4,t32878),(6,t32879)])
theorem t14089_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,3,6,5] [] [] t14089 = true := by
  dsimp only [t14089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32875_ok,t32876_ok,t32877_ok,t32878_ok,t32879_ok]
  decide +kernel
def t14088 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14088_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,6,3,0,5] [] [] t14088 = true := by
  decide +kernel
def t14087 : CertTree := (.branch false t32870 [(1,t32871),(3,t32872),(6,t32873),(8,t32874)])
theorem t14087_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,0,3,0,5] [] [] t14087 = true := by
  dsimp only [t14087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32870_ok,t32871_ok,t32872_ok,t32873_ok,t32874_ok]
  decide +kernel
def t14086 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314814a3122082)] [])
theorem t14086_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,0,3,0,5] [] [] t14086 = true := by
  decide +kernel
def t14085 : CertTree := (.advance 1 3 t32869)
theorem t14085_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,0,3,0,5] [] [] t14085 = true := by
  dsimp only [t14085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32869_ok]
  decide +kernel
def t14084 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14084_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,3,0,5] [6] [] t14084 = true := by
  decide +kernel
def t14083 : CertTree := (.branch false t32864 [(1,t32865),(3,t32866),(4,t32867),(6,t32868)])
theorem t14083_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,3,5,6] [] [] t14083 = true := by
  dsimp only [t14083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32864_ok,t32865_ok,t32866_ok,t32867_ok,t32868_ok]
  decide +kernel
def t14082 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14082_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,6,3,5,0] [] [] t14082 = true := by
  decide +kernel
def t14081 : CertTree := (.branch false t32859 [(1,t32860),(3,t32861),(6,t32862),(9,t32863)])
theorem t14081_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,0,3,5,0] [] [] t14081 = true := by
  dsimp only [t14081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32859_ok,t32860_ok,t32861_ok,t32862_ok,t32863_ok]
  decide +kernel
def t14080 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t14080_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,0,3,5,0] [] [] t14080 = true := by
  decide +kernel
def t14079 : CertTree := (.conflictDup 0 2 7 9)
theorem t14079_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,0,3,5,0] [] [] t14079 = true := by
  decide +kernel
def t14078 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t14078_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,3,5,0] [6] [] t14078 = true := by
  decide +kernel
def t14077 : CertTree := (.branch false t32854 [(1,t32855),(3,t32856),(6,t32857),(8,t32858)])
theorem t14077_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,3,0,6] [] [] t14077 = true := by
  dsimp only [t14077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32854_ok,t32855_ok,t32856_ok,t32857_ok,t32858_ok]
  decide +kernel
def t14076 : CertTree := (.conflictDup 4 6 7 9)
theorem t14076_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,3,6,0] [] [] t14076 = true := by
  decide +kernel
def t14075 : CertTree := (.conflictDup 4 6 6 8)
theorem t14075_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,6,3,0,0] [] [] t14075 = true := by
  decide +kernel
def t14074 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t14074_ok : checkTreeNode 11 72 7 [2,0,1,6,5,4,0,3,0,0] [] [] t14074 = true := by
  decide +kernel
def t14073 : CertTree := (.conflictDup 0 3 4 6)
theorem t14073_ok : checkTreeNode 11 72 7 [2,6,1,0,5,4,0,3,0,0] [] [] t14073 = true := by
  decide +kernel
def t14072 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t14072_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,3,0,0] [6] [] t14072 = true := by
  decide +kernel
def t4631 : CertTree := (.branch false t14102 [(1,t14103),(3,t14104),(4,t14105),(5,t14106),(6,t14107)])
theorem t4631_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,3,4,5] [] [] t4631 = true := by
  dsimp only [t4631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14102_ok,t14103_ok,t14104_ok,t14105_ok,t14106_ok,t14107_ok]
  decide +kernel
def t4630 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t4630_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,5,3,4,0] [] [] t4630 = true := by
  decide +kernel
def t4629 : CertTree := (.branch false t14096 [(1,t14097),(3,t14098),(4,t14099),(6,t14100),(9,t14101)])
theorem t4629_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,0,3,4,0] [] [] t4629 = true := by
  dsimp only [t4629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14096_ok,t14097_ok,t14098_ok,t14099_ok,t14100_ok,t14101_ok]
  decide +kernel
def t4628 : CertTree := (.branch false t14090 [(1,t14091),(3,t14092),(5,t14093),(6,t14094),(9,t14095)])
theorem t4628_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,0,3,4,0] [] [] t4628 = true := by
  dsimp only [t4628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14090_ok,t14091_ok,t14092_ok,t14093_ok,t14094_ok,t14095_ok]
  decide +kernel
def t4627 : CertTree := (.dual 10002 [(556,p 0x2a529229482a99e314818a3122082),(555,p 0x2a529229482a89a314818a3122082),(556,p 0x2a529229482679a314814a3122082),(3889,p 0x5294)] [])
theorem t4627_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,0,3,4,0] [] [] t4627 = true := by
  decide +kernel
def t4626 : CertTree := (.conflictDup 0 2 7 9)
theorem t4626_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,0,3,4,0] [] [] t4626 = true := by
  decide +kernel
def t4625 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t4625_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,3,4,0] [5] [] t4625 = true := by
  decide +kernel
def t4624 : CertTree := (.branch false t14084 [(1,t14085),(3,t14086),(4,t14087),(6,t14088),(8,t14089)])
theorem t4624_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,3,0,5] [] [] t4624 = true := by
  dsimp only [t4624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14084_ok,t14085_ok,t14086_ok,t14087_ok,t14088_ok,t14089_ok]
  decide +kernel
def t4623 : CertTree := (.branch false t14078 [(1,t14079),(3,t14080),(4,t14081),(6,t14082),(9,t14083)])
theorem t4623_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,3,5,0] [] [] t4623 = true := by
  dsimp only [t4623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14078_ok,t14079_ok,t14080_ok,t14081_ok,t14082_ok,t14083_ok]
  decide +kernel
def t4622 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t4622_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,5,3,0,0] [] [] t4622 = true := by
  decide +kernel
def t4621 : CertTree := (.branch false t14072 [(1,t14073),(3,t14074),(6,t14075),(8,t14076),(9,t14077)])
theorem t4621_ok : checkTreeNode 11 72 6 [2,0,1,0,5,4,0,3,0,0] [] [] t4621 = true := by
  dsimp only [t4621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14072_ok,t14073_ok,t14074_ok,t14075_ok,t14076_ok,t14077_ok]
  decide +kernel
def t4620 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t4620_ok : checkTreeNode 11 72 6 [2,0,1,5,0,4,0,3,0,0] [] [] t4620 = true := by
  decide +kernel
def t4619 : CertTree := (.dual 10002 [(483,p 0x2aa94941524e62268c41862083102),(827,p 0x2aa9494111ce61a58841842082102),(69,p 0xaa64a5020e71a2108),(1518,p 0x2a992940839c294a),(69,p 0x154c94a0294a),(3931,p 0x5294)] [])
theorem t4619_ok : checkTreeNode 11 72 6 [2,5,1,0,0,4,0,3,0,0] [] [] t4619 = true := by
  decide +kernel
def t4618 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t4618_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,3,0,0] [5] [] t4618 = true := by
  decide +kernel
def t1166 : CertTree := (.branch false t4625 [(1,t4626),(3,t4627),(4,t4628),(5,t4629),(6,t4630),(9,t4631)])
theorem t1166_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,3,4,0] [] [] t1166 = true := by
  dsimp only [t1166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4625_ok,t4626_ok,t4627_ok,t4628_ok,t4629_ok,t4630_ok,t4631_ok]
  decide +kernel
def t1165 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t1165_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,4,3,0,0] [] [] t1165 = true := by
  decide +kernel
def t1164 : CertTree := (.branch false t4618 [(1,t4619),(3,t4620),(4,t4621),(6,t4622),(8,t4623),(9,t4624)])
theorem t1164_ok : checkTreeNode 11 72 5 [2,0,1,0,0,4,0,3,0,0] [] [] t1164 = true := by
  dsimp only [t1164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4618_ok,t4619_ok,t4620_ok,t4621_ok,t4622_ok,t4623_ok,t4624_ok]
  decide +kernel
end Pure11L72
