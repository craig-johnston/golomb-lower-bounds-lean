import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224966 : CertTree := (.conflictDup 4 6 7 9)
theorem t224966_ok : checkTreeNode 11 72 15 [5,10,1,7,14,3,9,13,4,2] [] [] t224966 = true := by
  decide +kernel
def t224965 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t224965_ok : checkTreeNode 11 72 15 [5,10,1,7,0,3,9,13,4,2] [14] [] t224965 = true := by
  decide +kernel
def t218127 : CertTree := (.conflictDup 0 3 7 9)
theorem t218127_ok : checkTreeNode 11 72 14 [5,11,1,8,0,3,7,13,4,2] [] [] t218127 = true := by
  decide +kernel
def t218126 : CertTree := (.conflictDup 0 2 4 6)
theorem t218126_ok : checkTreeNode 11 72 14 [5,11,1,8,13,3,7,0,4,2] [] [] t218126 = true := by
  decide +kernel
def t218125 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218125_ok : checkTreeNode 11 72 14 [5,11,1,8,0,3,7,0,4,2] [13] [] t218125 = true := by
  decide +kernel
def t218124 : CertTree := (.branch false t224965 [(4,t224966)])
theorem t218124_ok : checkTreeNode 11 72 14 [5,10,1,7,0,3,9,13,4,2] [] [] t218124 = true := by
  dsimp only [t218124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224965_ok,t224966_ok]
  decide +kernel
def t218123 : CertTree := (.conflictDup 0 3 4 6)
theorem t218123_ok : checkTreeNode 11 72 14 [5,10,1,7,13,3,9,0,4,2] [] [] t218123 = true := by
  decide +kernel
def t218122 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218122_ok : checkTreeNode 11 72 14 [5,10,1,7,0,3,9,0,4,2] [13] [] t218122 = true := by
  decide +kernel
def t203805 : CertTree := (.conflictDup 5 7 7 10)
theorem t203805_ok : checkTreeNode 11 72 13 [7,10,1,0,5,3,12,9,4,2] [] [] t203805 = true := by
  decide +kernel
def t203804 : CertTree := (.conflictDup 2 4 7 9)
theorem t203804_ok : checkTreeNode 11 72 13 [7,10,1,12,5,3,0,9,4,2] [] [] t203804 = true := by
  decide +kernel
def t203803 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203803_ok : checkTreeNode 11 72 13 [7,10,1,0,5,3,0,9,4,2] [12] [] t203803 = true := by
  decide +kernel
def t203802 : CertTree := (.branch false t218125 [(4,t218126),(7,t218127)])
theorem t203802_ok : checkTreeNode 11 72 13 [5,11,1,8,0,3,7,0,4,2] [] [] t203802 = true := by
  dsimp only [t203802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218125_ok,t218126_ok,t218127_ok]
  decide +kernel
def t203801 : CertTree := (.branch false t218122 [(4,t218123),(7,t218124)])
theorem t203801_ok : checkTreeNode 11 72 13 [5,10,1,7,0,3,9,0,4,2] [] [] t203801 = true := by
  dsimp only [t203801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218122_ok,t218123_ok,t218124_ok]
  decide +kernel
def t177932 : CertTree := (.branch false t203803 [(3,t203804),(6,t203805)])
theorem t177932_ok : checkTreeNode 11 72 12 [7,10,1,0,5,3,0,9,4,2] [] [] t177932 = true := by
  dsimp only [t177932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203803_ok,t203804_ok,t203805_ok]
  decide +kernel
def t177931 : CertTree := (.conflictDup 0 3 7 10)
theorem t177931_ok : checkTreeNode 11 72 12 [7,9,1,0,5,3,0,11,4,2] [] [] t177931 = true := by
  decide +kernel
def t177930 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902)] [])
theorem t177930_ok : checkTreeNode 11 72 12 [7,9,1,0,5,3,11,0,4,2] [] [] t177930 = true := by
  decide +kernel
def t177929 : CertTree := (.conflictDup 0 2 3 5)
theorem t177929_ok : checkTreeNode 11 72 12 [7,9,1,11,5,3,0,0,4,2] [] [] t177929 = true := by
  decide +kernel
def t177928 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177928_ok : checkTreeNode 11 72 12 [7,9,1,0,5,3,0,0,4,2] [11] [] t177928 = true := by
  decide +kernel
def t177927 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t177927_ok : checkTreeNode 11 72 12 [5,0,1,8,0,3,7,11,4,2] [] [] t177927 = true := by
  decide +kernel
def t177926 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t177926_ok : checkTreeNode 11 72 12 [5,0,1,8,11,3,7,0,4,2] [] [] t177926 = true := by
  decide +kernel
def t177925 : CertTree := (.advance 1 3 t203802)
theorem t177925_ok : checkTreeNode 11 72 12 [5,11,1,8,0,3,7,0,4,2] [] [] t177925 = true := by
  dsimp only [t177925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203802_ok]
  decide +kernel
def t177924 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177924_ok : checkTreeNode 11 72 12 [5,0,1,8,0,3,7,0,4,2] [11] [] t177924 = true := by
  decide +kernel
def t177923 : CertTree := (.dual 5 [(1,p 0xf24420c2104),(1,p 0x6922106)] [])
theorem t177923_ok : checkTreeNode 11 72 12 [5,8,1,0,0,3,7,11,4,2] [] [] t177923 = true := by
  decide +kernel
def t177922 : CertTree := (.conflictDup 0 3 4 6)
theorem t177922_ok : checkTreeNode 11 72 12 [5,8,1,0,11,3,7,0,4,2] [] [] t177922 = true := by
  decide +kernel
def t177921 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t177921_ok : checkTreeNode 11 72 12 [5,8,1,11,0,3,7,0,4,2] [] [] t177921 = true := by
  decide +kernel
def t177920 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177920_ok : checkTreeNode 11 72 12 [5,8,1,0,0,3,7,0,4,2] [11] [] t177920 = true := by
  decide +kernel
def t177919 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t177919_ok : checkTreeNode 11 72 12 [5,8,1,0,7,3,0,11,4,2] [] [] t177919 = true := by
  decide +kernel
def t177918 : CertTree := (.conflictDup 0 3 5 7)
theorem t177918_ok : checkTreeNode 11 72 12 [5,8,1,0,7,3,11,0,4,2] [] [] t177918 = true := by
  decide +kernel
def t177917 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t177917_ok : checkTreeNode 11 72 12 [5,8,1,11,7,3,0,0,4,2] [] [] t177917 = true := by
  decide +kernel
def t177916 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177916_ok : checkTreeNode 11 72 12 [5,8,1,0,7,3,0,0,4,2] [11] [] t177916 = true := by
  decide +kernel
def t177915 : CertTree := (.advance 5 7 t203801)
theorem t177915_ok : checkTreeNode 11 72 12 [5,10,1,7,0,3,9,0,4,2] [] [] t177915 = true := by
  dsimp only [t177915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203801_ok]
  decide +kernel
def t177914 : CertTree := (.conflictDup 1 4 7 10)
theorem t177914_ok : checkTreeNode 11 72 12 [5,9,1,7,0,3,0,11,4,2] [] [] t177914 = true := by
  decide +kernel
def t177913 : CertTree := (.conflictDup 0 2 5 7)
theorem t177913_ok : checkTreeNode 11 72 12 [5,9,1,7,0,3,11,0,4,2] [] [] t177913 = true := by
  decide +kernel
def t177912 : CertTree := (.conflictDup 0 2 4 6)
theorem t177912_ok : checkTreeNode 11 72 12 [5,9,1,7,11,3,0,0,4,2] [] [] t177912 = true := by
  decide +kernel
def t177911 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t177911_ok : checkTreeNode 11 72 12 [5,9,1,7,0,3,0,0,4,2] [11] [] t177911 = true := by
  decide +kernel
def t143895 : CertTree := (.conflictDup 5 7 7 9)
theorem t143895_ok : checkTreeNode 11 72 11 [7,0,1,0,5,3,10,9,4,2] [] [] t143895 = true := by
  decide +kernel
def t143894 : CertTree := (.conflictDup 3 5 7 10)
theorem t143894_ok : checkTreeNode 11 72 11 [7,0,1,10,5,3,0,9,4,2] [] [] t143894 = true := by
  decide +kernel
def t143893 : CertTree := (.advance 1 3 t177932)
theorem t143893_ok : checkTreeNode 11 72 11 [7,10,1,0,5,3,0,9,4,2] [] [] t143893 = true := by
  dsimp only [t143893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177932_ok]
  decide +kernel
def t143892 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143892_ok : checkTreeNode 11 72 11 [7,0,1,0,5,3,0,9,4,2] [10] [] t143892 = true := by
  decide +kernel
def t143891 : CertTree := (.branch false t177928 [(3,t177929),(6,t177930),(7,t177931)])
theorem t143891_ok : checkTreeNode 11 72 11 [7,9,1,0,5,3,0,0,4,2] [] [] t143891 = true := by
  dsimp only [t143891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177928_ok,t177929_ok,t177930_ok,t177931_ok]
  decide +kernel
def t143890 : CertTree := (.conflictDup 5 7 7 10)
theorem t143890_ok : checkTreeNode 11 72 11 [5,0,1,8,0,3,10,7,4,2] [] [] t143890 = true := by
  decide +kernel
def t143889 : CertTree := (.conflictDup 4 6 7 10)
theorem t143889_ok : checkTreeNode 11 72 11 [5,0,1,8,10,3,0,7,4,2] [] [] t143889 = true := by
  decide +kernel
def t143888 : CertTree := (.conflictDup 1 3 7 9)
theorem t143888_ok : checkTreeNode 11 72 11 [5,10,1,8,0,3,0,7,4,2] [] [] t143888 = true := by
  decide +kernel
def t143887 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143887_ok : checkTreeNode 11 72 11 [5,0,1,8,0,3,0,7,4,2] [10] [] t143887 = true := by
  decide +kernel
def t143886 : CertTree := (.branch false t177924 [(1,t177925),(4,t177926),(7,t177927)])
theorem t143886_ok : checkTreeNode 11 72 11 [5,0,1,8,0,3,7,0,4,2] [] [] t143886 = true := by
  dsimp only [t143886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177924_ok,t177925_ok,t177926_ok,t177927_ok]
  decide +kernel
def t143885 : CertTree := (.branch false t177920 [(3,t177921),(4,t177922),(7,t177923)])
theorem t143885_ok : checkTreeNode 11 72 11 [5,8,1,0,0,3,7,0,4,2] [] [] t143885 = true := by
  dsimp only [t143885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177920_ok,t177921_ok,t177922_ok,t177923_ok]
  decide +kernel
def t143884 : CertTree := (.branch false t177916 [(3,t177917),(6,t177918),(7,t177919)])
theorem t143884_ok : checkTreeNode 11 72 11 [5,8,1,0,7,3,0,0,4,2] [] [] t143884 = true := by
  dsimp only [t143884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177916_ok,t177917_ok,t177918_ok,t177919_ok]
  decide +kernel
def t143883 : CertTree := (.conflictDup 5 7 7 9)
theorem t143883_ok : checkTreeNode 11 72 11 [5,0,1,7,0,3,10,9,4,2] [] [] t143883 = true := by
  decide +kernel
def t143882 : CertTree := (.conflictDup 4 6 7 9)
theorem t143882_ok : checkTreeNode 11 72 11 [5,0,1,7,10,3,0,9,4,2] [] [] t143882 = true := by
  decide +kernel
def t143881 : CertTree := (.conflictDup 0 2 7 10)
theorem t143881_ok : checkTreeNode 11 72 11 [5,10,1,7,0,3,0,9,4,2] [] [] t143881 = true := by
  decide +kernel
def t143880 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143880_ok : checkTreeNode 11 72 11 [5,0,1,7,0,3,0,9,4,2] [10] [] t143880 = true := by
  decide +kernel
def t143879 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143879_ok : checkTreeNode 11 72 11 [5,0,1,7,0,3,9,10,4,2] [] [] t143879 = true := by
  decide +kernel
def t143878 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143878_ok : checkTreeNode 11 72 11 [5,0,1,7,10,3,9,0,4,2] [] [] t143878 = true := by
  decide +kernel
def t143877 : CertTree := (.advance 1 3 t177915)
theorem t143877_ok : checkTreeNode 11 72 11 [5,10,1,7,0,3,9,0,4,2] [] [] t143877 = true := by
  dsimp only [t143877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177915_ok]
  decide +kernel
def t143876 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143876_ok : checkTreeNode 11 72 11 [5,0,1,7,0,3,9,0,4,2] [10] [] t143876 = true := by
  decide +kernel
def t143875 : CertTree := (.branch false t177911 [(4,t177912),(6,t177913),(7,t177914)])
theorem t143875_ok : checkTreeNode 11 72 11 [5,9,1,7,0,3,0,0,4,2] [] [] t143875 = true := by
  dsimp only [t143875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177911_ok,t177912_ok,t177913_ok,t177914_ok]
  decide +kernel
def t104495 : CertTree := (.branch false t143892 [(1,t143893),(3,t143894),(6,t143895)])
theorem t104495_ok : checkTreeNode 11 72 10 [7,0,1,0,5,3,0,9,4,2] [] [] t104495 = true := by
  dsimp only [t104495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143892_ok,t143893_ok,t143894_ok,t143895_ok]
  decide +kernel
def t104494 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104494_ok : checkTreeNode 11 72 10 [7,0,1,0,5,3,9,0,4,2] [] [] t104494 = true := by
  decide +kernel
def t104493 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t104493_ok : checkTreeNode 11 72 10 [7,0,1,9,5,3,0,0,4,2] [] [] t104493 = true := by
  decide +kernel
def t104492 : CertTree := (.advance 1 3 t143891)
theorem t104492_ok : checkTreeNode 11 72 10 [7,9,1,0,5,3,0,0,4,2] [] [] t104492 = true := by
  dsimp only [t104492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143891_ok]
  decide +kernel
def t104491 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104491_ok : checkTreeNode 11 72 10 [7,0,1,0,5,3,0,0,4,2] [9] [] t104491 = true := by
  decide +kernel
def t104490 : CertTree := (.branch false t143887 [(1,t143888),(4,t143889),(6,t143890)])
theorem t104490_ok : checkTreeNode 11 72 10 [5,0,1,8,0,3,0,7,4,2] [] [] t104490 = true := by
  dsimp only [t104490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143887_ok,t143888_ok,t143889_ok,t143890_ok]
  decide +kernel
def t104489 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104489_ok : checkTreeNode 11 72 10 [5,0,1,0,8,3,7,9,4,2] [] [] t104489 = true := by
  decide +kernel
def t104488 : CertTree := (.conflictDup 2 4 5 7)
theorem t104488_ok : checkTreeNode 11 72 10 [5,0,1,9,8,3,7,0,4,2] [] [] t104488 = true := by
  decide +kernel
def t104487 : CertTree := (.conflictDup 1 3 5 7)
theorem t104487_ok : checkTreeNode 11 72 10 [5,9,1,0,8,3,7,0,4,2] [] [] t104487 = true := by
  decide +kernel
def t104486 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104486_ok : checkTreeNode 11 72 10 [5,0,1,0,8,3,7,0,4,2] [9] [] t104486 = true := by
  decide +kernel
def t104485 : CertTree := (.advance 5 7 t143886)
theorem t104485_ok : checkTreeNode 11 72 10 [5,0,1,8,0,3,7,0,4,2] [] [] t104485 = true := by
  dsimp only [t104485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143886_ok]
  decide +kernel
def t104484 : CertTree := (.advance 5 7 t143885)
theorem t104484_ok : checkTreeNode 11 72 10 [5,8,1,0,0,3,7,0,4,2] [] [] t104484 = true := by
  dsimp only [t104484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143885_ok]
  decide +kernel
def t104483 : CertTree := (.conflictDup 5 7 7 9)
theorem t104483_ok : checkTreeNode 11 72 10 [5,0,1,0,7,3,9,8,4,2] [] [] t104483 = true := by
  decide +kernel
def t104482 : CertTree := (.conflictDup 2 4 4 6)
theorem t104482_ok : checkTreeNode 11 72 10 [5,0,1,9,7,3,0,8,4,2] [] [] t104482 = true := by
  decide +kernel
def t104481 : CertTree := (.conflictDup 0 2 7 10)
theorem t104481_ok : checkTreeNode 11 72 10 [5,9,1,0,7,3,0,8,4,2] [] [] t104481 = true := by
  decide +kernel
def t104480 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104480_ok : checkTreeNode 11 72 10 [5,0,1,0,7,3,0,8,4,2] [9] [] t104480 = true := by
  decide +kernel
def t104479 : CertTree := (.dual 7 [(1,p 0xd1483122082)] [])
theorem t104479_ok : checkTreeNode 11 72 10 [5,0,1,0,7,3,8,9,4,2] [] [] t104479 = true := by
  decide +kernel
def t104478 : CertTree := (.conflictDup 2 4 4 6)
theorem t104478_ok : checkTreeNode 11 72 10 [5,0,1,9,7,3,8,0,4,2] [] [] t104478 = true := by
  decide +kernel
def t104477 : CertTree := (.conflictDup 1 3 4 6)
theorem t104477_ok : checkTreeNode 11 72 10 [5,9,1,0,7,3,8,0,4,2] [] [] t104477 = true := by
  decide +kernel
def t104476 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104476_ok : checkTreeNode 11 72 10 [5,0,1,0,7,3,8,0,4,2] [9] [] t104476 = true := by
  decide +kernel
def t104475 : CertTree := (.advance 4 6 t143884)
theorem t104475_ok : checkTreeNode 11 72 10 [5,8,1,0,7,3,0,0,4,2] [] [] t104475 = true := by
  dsimp only [t104475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143884_ok]
  decide +kernel
def t104474 : CertTree := (.branch false t143880 [(1,t143881),(4,t143882),(6,t143883)])
theorem t104474_ok : checkTreeNode 11 72 10 [5,0,1,7,0,3,0,9,4,2] [] [] t104474 = true := by
  dsimp only [t104474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143880_ok,t143881_ok,t143882_ok,t143883_ok]
  decide +kernel
def t104473 : CertTree := (.branch false t143876 [(1,t143877),(4,t143878),(7,t143879)])
theorem t104473_ok : checkTreeNode 11 72 10 [5,0,1,7,0,3,9,0,4,2] [] [] t104473 = true := by
  dsimp only [t104473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143876_ok,t143877_ok,t143878_ok,t143879_ok]
  decide +kernel
def t104472 : CertTree := (.dual 10000 [(333,p 0x2aa94730839439c81ce31a3082),(667,p 0xaaa41cc1ce5122082),(667,p 0x54f1ce60e1882)] [])
theorem t104472_ok : checkTreeNode 11 72 10 [5,0,1,7,9,3,0,0,4,2] [] [] t104472 = true := by
  decide +kernel
def t104471 : CertTree := (.advance 1 3 t143875)
theorem t104471_ok : checkTreeNode 11 72 10 [5,9,1,7,0,3,0,0,4,2] [] [] t104471 = true := by
  dsimp only [t104471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143875_ok]
  decide +kernel
def t104470 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104470_ok : checkTreeNode 11 72 10 [5,0,1,7,0,3,0,0,4,2] [9] [] t104470 = true := by
  decide +kernel
def t65593 : CertTree := (.branch false t104491 [(1,t104492),(3,t104493),(6,t104494),(7,t104495)])
theorem t65593_ok : checkTreeNode 11 72 9 [7,0,1,0,5,3,0,0,4,2] [] [] t65593 = true := by
  dsimp only [t65593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104491_ok,t104492_ok,t104493_ok,t104494_ok,t104495_ok]
  decide +kernel
def t65592 : CertTree := (.conflictDup 5 7 7 9)
theorem t65592_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,8,7,4,2] [] [] t65592 = true := by
  decide +kernel
def t65591 : CertTree := (.conflictDup 4 6 7 9)
theorem t65591_ok : checkTreeNode 11 72 9 [5,0,1,0,8,3,0,7,4,2] [] [] t65591 = true := by
  decide +kernel
def t65590 : CertTree := (.advance 2 4 t104490)
theorem t65590_ok : checkTreeNode 11 72 9 [5,0,1,8,0,3,0,7,4,2] [] [] t65590 = true := by
  dsimp only [t65590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104490_ok]
  decide +kernel
def t65589 : CertTree := (.conflictDup 0 2 7 10)
theorem t65589_ok : checkTreeNode 11 72 9 [5,8,1,0,0,3,0,7,4,2] [] [] t65589 = true := by
  decide +kernel
def t65588 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65588_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,0,7,4,2] [8] [] t65588 = true := by
  decide +kernel
def t65587 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65587_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,7,8,4,2] [] [] t65587 = true := by
  decide +kernel
def t65586 : CertTree := (.branch false t104486 [(1,t104487),(3,t104488),(7,t104489)])
theorem t65586_ok : checkTreeNode 11 72 9 [5,0,1,0,8,3,7,0,4,2] [] [] t65586 = true := by
  dsimp only [t65586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104486_ok,t104487_ok,t104488_ok,t104489_ok]
  decide +kernel
def t65585 : CertTree := (.advance 2 4 t104485)
theorem t65585_ok : checkTreeNode 11 72 9 [5,0,1,8,0,3,7,0,4,2] [] [] t65585 = true := by
  dsimp only [t65585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104485_ok]
  decide +kernel
def t65584 : CertTree := (.advance 1 3 t104484)
theorem t65584_ok : checkTreeNode 11 72 9 [5,8,1,0,0,3,7,0,4,2] [] [] t65584 = true := by
  dsimp only [t65584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104484_ok]
  decide +kernel
def t65583 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65583_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,7,0,4,2] [8] [] t65583 = true := by
  decide +kernel
def t65582 : CertTree := (.branch false t104480 [(1,t104481),(3,t104482),(6,t104483)])
theorem t65582_ok : checkTreeNode 11 72 9 [5,0,1,0,7,3,0,8,4,2] [] [] t65582 = true := by
  dsimp only [t65582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104480_ok,t104481_ok,t104482_ok,t104483_ok]
  decide +kernel
def t65581 : CertTree := (.branch false t104476 [(1,t104477),(3,t104478),(7,t104479)])
theorem t65581_ok : checkTreeNode 11 72 9 [5,0,1,0,7,3,8,0,4,2] [] [] t65581 = true := by
  dsimp only [t65581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104476_ok,t104477_ok,t104478_ok,t104479_ok]
  decide +kernel
def t65580 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t65580_ok : checkTreeNode 11 72 9 [5,0,1,8,7,3,0,0,4,2] [] [] t65580 = true := by
  decide +kernel
def t65579 : CertTree := (.advance 1 3 t104475)
theorem t65579_ok : checkTreeNode 11 72 9 [5,8,1,0,7,3,0,0,4,2] [] [] t65579 = true := by
  dsimp only [t65579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104475_ok]
  decide +kernel
def t65578 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65578_ok : checkTreeNode 11 72 9 [5,0,1,0,7,3,0,0,4,2] [8] [] t65578 = true := by
  decide +kernel
def t65577 : CertTree := (.branch false t104470 [(1,t104471),(4,t104472),(6,t104473),(7,t104474)])
theorem t65577_ok : checkTreeNode 11 72 9 [5,0,1,7,0,3,0,0,4,2] [] [] t65577 = true := by
  dsimp only [t65577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104470_ok,t104471_ok,t104472_ok,t104473_ok,t104474_ok]
  decide +kernel
def t34609 : CertTree := (.dual 11 [(1,p 0x2a51cc24e51a31062c9),(1,p 0x1221061c3),(1,p 0x1c3)] [])
theorem t34609_ok : checkTreeNode 11 72 8 [0,0,1,0,5,3,0,7,4,2] [] [] t34609 = true := by
  decide +kernel
def t34608 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34608_ok : checkTreeNode 11 72 8 [0,0,1,0,5,3,7,0,4,2] [] [] t34608 = true := by
  decide +kernel
def t34607 : CertTree := (.conflictDup 2 4 4 6)
theorem t34607_ok : checkTreeNode 11 72 8 [0,0,1,7,5,3,0,0,4,2] [] [] t34607 = true := by
  decide +kernel
def t34606 : CertTree := (.conflictDup 1 3 4 6)
theorem t34606_ok : checkTreeNode 11 72 8 [0,7,1,0,5,3,0,0,4,2] [] [] t34606 = true := by
  decide +kernel
def t34605 : CertTree := (.advance 4 6 t65593)
theorem t34605_ok : checkTreeNode 11 72 8 [7,0,1,0,5,3,0,0,4,2] [] [] t34605 = true := by
  dsimp only [t34605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65593_ok]
  decide +kernel
def t34604 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e31062cb),(2,p 0xaaa41cc1ce51a2906249),(2,p 0x153c739829081c7),(1,p 0x739c2108145),(9,p 0x3)] [])
theorem t34604_ok : checkTreeNode 11 72 8 [0,0,1,0,5,3,0,0,4,2] [7] [] t34604 = true := by
  decide +kernel
def t34603 : CertTree := (.branch false t65588 [(1,t65589),(3,t65590),(4,t65591),(6,t65592)])
theorem t34603_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,0,7,4,2] [] [] t34603 = true := by
  dsimp only [t34603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65588_ok,t65589_ok,t65590_ok,t65591_ok,t65592_ok]
  decide +kernel
def t34602 : CertTree := (.branch false t65583 [(1,t65584),(3,t65585),(4,t65586),(7,t65587)])
theorem t34602_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,7,0,4,2] [] [] t34602 = true := by
  dsimp only [t34602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65583_ok,t65584_ok,t65585_ok,t65586_ok,t65587_ok]
  decide +kernel
def t34601 : CertTree := (.branch false t65578 [(1,t65579),(3,t65580),(6,t65581),(7,t65582)])
theorem t34601_ok : checkTreeNode 11 72 8 [5,0,1,0,7,3,0,0,4,2] [] [] t34601 = true := by
  dsimp only [t34601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65578_ok,t65579_ok,t65580_ok,t65581_ok,t65582_ok]
  decide +kernel
def t34600 : CertTree := (.advance 2 4 t65577)
theorem t34600_ok : checkTreeNode 11 72 8 [5,0,1,7,0,3,0,0,4,2] [] [] t34600 = true := by
  dsimp only [t34600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65577_ok]
  decide +kernel
def t34599 : CertTree := (.dual 4 [(1,p 0x153c73986922106),(1,p 0x113c73986922106)] [])
theorem t34599_ok : checkTreeNode 11 72 8 [5,7,1,0,0,3,0,0,4,2] [] [] t34599 = true := by
  decide +kernel
def t34598 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34598_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,0,0,4,2] [7] [] t34598 = true := by
  decide +kernel
def t15386 : CertTree := (.branch false t34604 [(0,t34605),(1,t34606),(3,t34607),(6,t34608),(7,t34609)])
theorem t15386_ok : checkTreeNode 11 72 7 [0,0,1,0,5,3,0,0,4,2] [] [] t15386 = true := by
  dsimp only [t15386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34604_ok,t34605_ok,t34606_ok,t34607_ok,t34608_ok,t34609_ok]
  decide +kernel
def t15385 : CertTree := (.branch false t34598 [(1,t34599),(3,t34600),(4,t34601),(6,t34602),(7,t34603)])
theorem t15385_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,0,0,4,2] [] [] t15385 = true := by
  dsimp only [t15385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34598_ok,t34599_ok,t34600_ok,t34601_ok,t34602_ok,t34603_ok]
  decide +kernel
def t5251 : CertTree := (.dual 9999 [(769,p 0x54a39879a3106247),(769,p 0x3c739869221061c7),(1539,p 0x739c69221061c3),(3846,p 0x3)] [])
theorem t5251_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,5,4,2] [] [] t5251 = true := by
  decide +kernel
def t5250 : CertTree := (.dual 20 [(1,p 0xa94838a41899e3906349),(1,p 0xa94838a41879a3106249),(3,p 0x1c3),(9,p 0x3)] [])
theorem t5250_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,5,0,4,2] [] [] t5250 = true := by
  decide +kernel
def t5249 : CertTree := (.advance 8 10 t15386)
theorem t5249_ok : checkTreeNode 11 72 6 [0,0,1,0,5,3,0,0,4,2] [] [] t5249 = true := by
  dsimp only [t5249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15386_ok]
  decide +kernel
def t5248 : CertTree := (.conflictDup 2 4 8 10)
theorem t5248_ok : checkTreeNode 11 72 6 [0,0,1,5,0,3,0,0,4,2] [] [] t5248 = true := by
  decide +kernel
def t5247 : CertTree := (.conflictDup 1 3 8 10)
theorem t5247_ok : checkTreeNode 11 72 6 [0,5,1,0,0,3,0,0,4,2] [] [] t5247 = true := by
  decide +kernel
def t5246 : CertTree := (.advance 8 10 t15385)
theorem t5246_ok : checkTreeNode 11 72 6 [5,0,1,0,0,3,0,0,4,2] [] [] t5246 = true := by
  dsimp only [t5246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15385_ok]
  decide +kernel
def t5245 : CertTree := (.dual 30 [(1,p 0x1554a39889e31062cb),(2,p 0x1554839879a2906249),(2,p 0x54f1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t5245_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,0,4,2] [5] [] t5245 = true := by
  decide +kernel
def t1385 : CertTree := (.dual 30 [(1,p 0x55529072a89e31062cb),(2,p 0x55529072279a2906249),(2,p 0x54a42079a29081c7),(1,p 0xa4a46962108145),(9,p 0x3)] [])
theorem t1385_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,3,0,0,2] [4] [] t1385 = true := by
  decide +kernel
def t1384 : CertTree := (.branch false t5245 [(0,t5246),(1,t5247),(3,t5248),(4,t5249),(6,t5250),(7,t5251)])
theorem t1384_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,0,4,2] [] [] t1384 = true := by
  dsimp only [t1384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5245_ok,t5246_ok,t5247_ok,t5248_ok,t5249_ok,t5250_ok,t5251_ok]
  decide +kernel
end Pure11L72
