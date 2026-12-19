import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228053 : CertTree := (.conflictDup 1 4 7 10)
theorem t228053_ok : checkTreeNode 11 72 16 [4,5,1,15,8,3,13,7,12,2] [] [] t228053 = true := by
  decide +kernel
def t228052 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228052_ok : checkTreeNode 11 72 16 [4,5,1,0,8,3,13,7,12,2] [15] [] t228052 = true := by
  decide +kernel
def t224963 : CertTree := (.conflictDup 4 7 7 9)
theorem t224963_ok : checkTreeNode 11 72 15 [4,7,1,0,6,3,10,5,14,2] [] [] t224963 = true := by
  decide +kernel
def t224962 : CertTree := (.conflictDup 2 4 6 8)
theorem t224962_ok : checkTreeNode 11 72 15 [4,7,1,14,6,3,10,5,0,2] [] [] t224962 = true := by
  decide +kernel
def t224961 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t224961_ok : checkTreeNode 11 72 15 [4,7,1,0,6,3,10,5,0,2] [14] [] t224961 = true := by
  decide +kernel
def t224960 : CertTree := (.branch false t228052 [(3,t228053)])
theorem t224960_ok : checkTreeNode 11 72 15 [4,5,1,0,8,3,13,7,12,2] [] [] t224960 = true := by
  dsimp only [t224960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228052_ok,t228053_ok]
  decide +kernel
def t218118 : CertTree := (.branch false t224961 [(3,t224962),(8,t224963)])
theorem t218118_ok : checkTreeNode 11 72 14 [4,7,1,0,6,3,10,5,0,2] [] [] t218118 = true := by
  dsimp only [t218118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224961_ok,t224962_ok,t224963_ok]
  decide +kernel
def t218117 : CertTree := (.conflictDup 4 7 7 9)
theorem t218117_ok : checkTreeNode 11 72 14 [4,6,1,0,5,3,13,9,12,2] [] [] t218117 = true := by
  decide +kernel
def t218116 : CertTree := (.conflictDup 2 4 8 10)
theorem t218116_ok : checkTreeNode 11 72 14 [4,6,1,13,5,3,0,9,12,2] [] [] t218116 = true := by
  decide +kernel
def t218115 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t218115_ok : checkTreeNode 11 72 14 [4,6,1,0,5,3,0,9,12,2] [13] [] t218115 = true := by
  decide +kernel
def t218114 : CertTree := (.advance 8 10 t224960)
theorem t218114_ok : checkTreeNode 11 72 14 [4,5,1,0,8,3,13,7,12,2] [] [] t218114 = true := by
  dsimp only [t218114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224960_ok]
  decide +kernel
def t218113 : CertTree := (.conflictDup 2 4 8 10)
theorem t218113_ok : checkTreeNode 11 72 14 [4,5,1,13,8,3,0,7,12,2] [] [] t218113 = true := by
  decide +kernel
def t218112 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t218112_ok : checkTreeNode 11 72 14 [4,5,1,0,8,3,0,7,12,2] [13] [] t218112 = true := by
  decide +kernel
def t218111 : CertTree := (.conflictDup 5 7 8 10)
theorem t218111_ok : checkTreeNode 11 72 14 [4,5,1,0,8,3,12,7,13,2] [] [] t218111 = true := by
  decide +kernel
def t218110 : CertTree := (.conflictDup 1 4 6 8)
theorem t218110_ok : checkTreeNode 11 72 14 [4,5,1,13,8,3,12,7,0,2] [] [] t218110 = true := by
  decide +kernel
def t218109 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218109_ok : checkTreeNode 11 72 14 [4,5,1,0,8,3,12,7,0,2] [13] [] t218109 = true := by
  decide +kernel
def t203796 : CertTree := (.advance 5 7 t218118)
theorem t203796_ok : checkTreeNode 11 72 13 [4,7,1,0,6,3,10,5,0,2] [] [] t203796 = true := by
  dsimp only [t203796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218118_ok]
  decide +kernel
def t203795 : CertTree := (.branch false t218115 [(3,t218116),(6,t218117)])
theorem t203795_ok : checkTreeNode 11 72 13 [4,6,1,0,5,3,0,9,12,2] [] [] t203795 = true := by
  dsimp only [t203795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218115_ok,t218116_ok,t218117_ok]
  decide +kernel
def t203794 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t203794_ok : checkTreeNode 11 72 13 [4,6,1,0,5,3,12,9,0,2] [] [] t203794 = true := by
  decide +kernel
def t203793 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203793_ok : checkTreeNode 11 72 13 [4,6,1,12,5,3,0,9,0,2] [] [] t203793 = true := by
  decide +kernel
def t203792 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t203792_ok : checkTreeNode 11 72 13 [4,6,1,0,5,3,0,9,0,2] [12] [] t203792 = true := by
  decide +kernel
def t203791 : CertTree := (.branch false t218112 [(3,t218113),(6,t218114)])
theorem t203791_ok : checkTreeNode 11 72 13 [4,5,1,0,8,3,0,7,12,2] [] [] t203791 = true := by
  dsimp only [t203791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218112_ok,t218113_ok,t218114_ok]
  decide +kernel
def t203790 : CertTree := (.branch false t218109 [(3,t218110),(8,t218111)])
theorem t203790_ok : checkTreeNode 11 72 13 [4,5,1,0,8,3,12,7,0,2] [] [] t203790 = true := by
  dsimp only [t203790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218109_ok,t218110_ok,t218111_ok]
  decide +kernel
def t203789 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203789_ok : checkTreeNode 11 72 13 [4,5,1,12,8,3,0,7,0,2] [] [] t203789 = true := by
  decide +kernel
def t203788 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t203788_ok : checkTreeNode 11 72 13 [4,5,1,0,8,3,0,7,0,2] [12] [] t203788 = true := by
  decide +kernel
def t177899 : CertTree := (.advance 0 3 t203796)
theorem t177899_ok : checkTreeNode 11 72 12 [4,7,1,0,6,3,10,5,0,2] [] [] t177899 = true := by
  dsimp only [t177899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203796_ok]
  decide +kernel
def t177898 : CertTree := (.branch false t203792 [(3,t203793),(6,t203794),(8,t203795)])
theorem t177898_ok : checkTreeNode 11 72 12 [4,6,1,0,5,3,0,9,0,2] [] [] t177898 = true := by
  dsimp only [t177898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203792_ok,t203793_ok,t203794_ok,t203795_ok]
  decide +kernel
def t177897 : CertTree := (.branch false t203788 [(3,t203789),(6,t203790),(8,t203791)])
theorem t177897_ok : checkTreeNode 11 72 12 [4,5,1,0,8,3,0,7,0,2] [] [] t177897 = true := by
  dsimp only [t177897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203788_ok,t203789_ok,t203790_ok,t203791_ok]
  decide +kernel
def t143844 : CertTree := (.conflictDup 5 7 7 10)
theorem t143844_ok : checkTreeNode 11 72 11 [4,0,1,8,0,3,10,6,5,2] [] [] t143844 = true := by
  decide +kernel
def t143843 : CertTree := (.conflictDup 4 6 7 10)
theorem t143843_ok : checkTreeNode 11 72 11 [4,0,1,8,10,3,0,6,5,2] [] [] t143843 = true := by
  decide +kernel
def t143842 : CertTree := (.conflictDup 1 3 7 9)
theorem t143842_ok : checkTreeNode 11 72 11 [4,10,1,8,0,3,0,6,5,2] [] [] t143842 = true := by
  decide +kernel
def t143841 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143841_ok : checkTreeNode 11 72 11 [4,0,1,8,0,3,0,6,5,2] [10] [] t143841 = true := by
  decide +kernel
def t143840 : CertTree := (.conflictDup 4 7 7 10)
theorem t143840_ok : checkTreeNode 11 72 11 [4,0,1,0,8,3,6,10,5,2] [] [] t143840 = true := by
  decide +kernel
def t143839 : CertTree := (.conflictDup 2 4 4 6)
theorem t143839_ok : checkTreeNode 11 72 11 [4,0,1,10,8,3,6,0,5,2] [] [] t143839 = true := by
  decide +kernel
def t143838 : CertTree := (.conflictDup 1 3 4 6)
theorem t143838_ok : checkTreeNode 11 72 11 [4,10,1,0,8,3,6,0,5,2] [] [] t143838 = true := by
  decide +kernel
def t143837 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143837_ok : checkTreeNode 11 72 11 [4,0,1,0,8,3,6,0,5,2] [10] [] t143837 = true := by
  decide +kernel
def t143836 : CertTree := (.conflictDup 5 7 7 9)
theorem t143836_ok : checkTreeNode 11 72 11 [4,0,1,0,6,3,10,8,5,2] [] [] t143836 = true := by
  decide +kernel
def t143835 : CertTree := (.dual 10001 [(1667,p 0x2241cc1ce50e1882),(833,p 0xf1ce60e1882)] [])
theorem t143835_ok : checkTreeNode 11 72 11 [4,0,1,10,6,3,0,8,5,2] [] [] t143835 = true := by
  decide +kernel
def t143834 : CertTree := (.conflictDup 0 3 7 10)
theorem t143834_ok : checkTreeNode 11 72 11 [4,10,1,0,6,3,0,8,5,2] [] [] t143834 = true := by
  decide +kernel
def t143833 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143833_ok : checkTreeNode 11 72 11 [4,0,1,0,6,3,0,8,5,2] [10] [] t143833 = true := by
  decide +kernel
def t143832 : CertTree := (.conflictDup 4 7 7 10)
theorem t143832_ok : checkTreeNode 11 72 11 [4,0,1,0,6,3,8,10,5,2] [] [] t143832 = true := by
  decide +kernel
def t143831 : CertTree := (.conflictDup 2 4 5 7)
theorem t143831_ok : checkTreeNode 11 72 11 [4,0,1,10,6,3,8,0,5,2] [] [] t143831 = true := by
  decide +kernel
def t143830 : CertTree := (.conflictDup 1 3 5 7)
theorem t143830_ok : checkTreeNode 11 72 11 [4,10,1,0,6,3,8,0,5,2] [] [] t143830 = true := by
  decide +kernel
def t143829 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143829_ok : checkTreeNode 11 72 11 [4,0,1,0,6,3,8,0,5,2] [10] [] t143829 = true := by
  decide +kernel
def t143828 : CertTree := (.conflictDup 0 3 8 10)
theorem t143828_ok : checkTreeNode 11 72 11 [4,7,1,0,6,3,0,5,10,2] [] [] t143828 = true := by
  decide +kernel
def t143827 : CertTree := (.advance 0 2 t177899)
theorem t143827_ok : checkTreeNode 11 72 11 [4,7,1,0,6,3,10,5,0,2] [] [] t143827 = true := by
  dsimp only [t143827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177899_ok]
  decide +kernel
def t143826 : CertTree := (.conflictDup 0 2 2 4)
theorem t143826_ok : checkTreeNode 11 72 11 [4,7,1,10,6,3,0,5,0,2] [] [] t143826 = true := by
  decide +kernel
def t143825 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143825_ok : checkTreeNode 11 72 11 [4,7,1,0,6,3,0,5,0,2] [10] [] t143825 = true := by
  decide +kernel
def t143824 : CertTree := (.conflictDup 5 7 7 9)
theorem t143824_ok : checkTreeNode 11 72 11 [4,0,1,0,5,3,10,6,7,2] [] [] t143824 = true := by
  decide +kernel
def t143823 : CertTree := (.conflictDup 3 5 7 10)
theorem t143823_ok : checkTreeNode 11 72 11 [4,0,1,10,5,3,0,6,7,2] [] [] t143823 = true := by
  decide +kernel
def t143822 : CertTree := (.conflictDup 0 3 7 10)
theorem t143822_ok : checkTreeNode 11 72 11 [4,10,1,0,5,3,0,6,7,2] [] [] t143822 = true := by
  decide +kernel
def t143821 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143821_ok : checkTreeNode 11 72 11 [4,0,1,0,5,3,0,6,7,2] [10] [] t143821 = true := by
  decide +kernel
def t143820 : CertTree := (.advance 0 3 t177898)
theorem t143820_ok : checkTreeNode 11 72 11 [4,6,1,0,5,3,0,9,0,2] [] [] t143820 = true := by
  dsimp only [t143820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177898_ok]
  decide +kernel
def t143819 : CertTree := (.dual 9999 [(833,p 0x1e314818a3162082),(417,p 0x1a314818a3122082),(208,p 0x1a294814a3122082),(209,p 0x1884)] [])
theorem t143819_ok : checkTreeNode 11 72 11 [4,0,1,5,0,3,8,10,7,2] [] [] t143819 = true := by
  decide +kernel
def t143818 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143818_ok : checkTreeNode 11 72 11 [4,0,1,5,10,3,8,0,7,2] [] [] t143818 = true := by
  decide +kernel
def t143817 : CertTree := (.conflictDup 1 3 5 7)
theorem t143817_ok : checkTreeNode 11 72 11 [4,10,1,5,0,3,8,0,7,2] [] [] t143817 = true := by
  decide +kernel
def t143816 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143816_ok : checkTreeNode 11 72 11 [4,0,1,5,0,3,8,0,7,2] [10] [] t143816 = true := by
  decide +kernel
def t143815 : CertTree := (.advance 4 6 t177897)
theorem t143815_ok : checkTreeNode 11 72 11 [4,5,1,0,8,3,0,7,0,2] [] [] t143815 = true := by
  dsimp only [t143815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177897_ok]
  decide +kernel
def t104443 : CertTree := (.branch false t143841 [(1,t143842),(4,t143843),(6,t143844)])
theorem t104443_ok : checkTreeNode 11 72 10 [4,0,1,8,0,3,0,6,5,2] [] [] t104443 = true := by
  dsimp only [t104443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143841_ok,t143842_ok,t143843_ok,t143844_ok]
  decide +kernel
def t104442 : CertTree := (.branch false t143837 [(1,t143838),(3,t143839),(7,t143840)])
theorem t104442_ok : checkTreeNode 11 72 10 [4,0,1,0,8,3,6,0,5,2] [] [] t104442 = true := by
  dsimp only [t104442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143837_ok,t143838_ok,t143839_ok,t143840_ok]
  decide +kernel
def t104441 : CertTree := (.branch false t143833 [(1,t143834),(3,t143835),(6,t143836)])
theorem t104441_ok : checkTreeNode 11 72 10 [4,0,1,0,6,3,0,8,5,2] [] [] t104441 = true := by
  dsimp only [t104441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143833_ok,t143834_ok,t143835_ok,t143836_ok]
  decide +kernel
def t104440 : CertTree := (.branch false t143829 [(1,t143830),(3,t143831),(7,t143832)])
theorem t104440_ok : checkTreeNode 11 72 10 [4,0,1,0,6,3,8,0,5,2] [] [] t104440 = true := by
  dsimp only [t104440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143829_ok,t143830_ok,t143831_ok,t143832_ok]
  decide +kernel
def t104439 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104439_ok : checkTreeNode 11 72 10 [4,0,1,0,7,3,9,5,6,2] [] [] t104439 = true := by
  decide +kernel
def t104438 : CertTree := (.conflictDup 2 4 4 6)
theorem t104438_ok : checkTreeNode 11 72 10 [4,0,1,9,7,3,0,5,6,2] [] [] t104438 = true := by
  decide +kernel
def t104437 : CertTree := (.conflictDup 0 2 7 10)
theorem t104437_ok : checkTreeNode 11 72 10 [4,9,1,0,7,3,0,5,6,2] [] [] t104437 = true := by
  decide +kernel
def t104436 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104436_ok : checkTreeNode 11 72 10 [4,0,1,0,7,3,0,5,6,2] [9] [] t104436 = true := by
  decide +kernel
def t104435 : CertTree := (.branch false t143825 [(3,t143826),(6,t143827),(8,t143828)])
theorem t104435_ok : checkTreeNode 11 72 10 [4,7,1,0,6,3,0,5,0,2] [] [] t104435 = true := by
  dsimp only [t104435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143825_ok,t143826_ok,t143827_ok,t143828_ok]
  decide +kernel
def t104434 : CertTree := (.branch false t143821 [(1,t143822),(3,t143823),(6,t143824)])
theorem t104434_ok : checkTreeNode 11 72 10 [4,0,1,0,5,3,0,6,7,2] [] [] t104434 = true := by
  dsimp only [t104434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143821_ok,t143822_ok,t143823_ok,t143824_ok]
  decide +kernel
def t104433 : CertTree := (.conflictDup 0 3 8 10)
theorem t104433_ok : checkTreeNode 11 72 10 [4,6,1,0,5,3,0,0,9,2] [] [] t104433 = true := by
  decide +kernel
def t104432 : CertTree := (.advance 0 2 t143820)
theorem t104432_ok : checkTreeNode 11 72 10 [4,6,1,0,5,3,0,9,0,2] [] [] t104432 = true := by
  dsimp only [t104432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143820_ok]
  decide +kernel
def t104431 : CertTree := (.dual 10000 [(909,p 0x555290710830841468c41862082902),(2273,p 0x2a4210)] [])
theorem t104431_ok : checkTreeNode 11 72 10 [4,6,1,0,5,3,9,0,0,2] [] [] t104431 = true := by
  decide +kernel
def t104430 : CertTree := (.conflictDup 0 2 2 4)
theorem t104430_ok : checkTreeNode 11 72 10 [4,6,1,9,5,3,0,0,0,2] [] [] t104430 = true := by
  decide +kernel
def t104429 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t104429_ok : checkTreeNode 11 72 10 [4,6,1,0,5,3,0,0,0,2] [9] [] t104429 = true := by
  decide +kernel
def t104428 : CertTree := (.branch false t143816 [(1,t143817),(4,t143818),(7,t143819)])
theorem t104428_ok : checkTreeNode 11 72 10 [4,0,1,5,0,3,8,0,7,2] [] [] t104428 = true := by
  dsimp only [t104428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143816_ok,t143817_ok,t143818_ok,t143819_ok]
  decide +kernel
def t104427 : CertTree := (.advance 0 3 t143815)
theorem t104427_ok : checkTreeNode 11 72 10 [4,5,1,0,8,3,0,7,0,2] [] [] t104427 = true := by
  dsimp only [t104427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143815_ok]
  decide +kernel
def t65547 : CertTree := (.dual 8 [(1,p 0x88e730d24420c2104),(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108),(1,p 0x1ce71a2108)] [])
theorem t65547_ok : checkTreeNode 11 72 9 [7,4,1,0,0,3,0,6,8,2] [] [] t65547 = true := by
  decide +kernel
def t65546 : CertTree := (.conflictDup 0 2 5 7)
theorem t65546_ok : checkTreeNode 11 72 9 [7,4,1,0,0,3,8,6,0,2] [] [] t65546 = true := by
  decide +kernel
def t65545 : CertTree := (.conflictDup 0 2 4 6)
theorem t65545_ok : checkTreeNode 11 72 9 [7,4,1,0,8,3,0,6,0,2] [] [] t65545 = true := by
  decide +kernel
def t65544 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65544_ok : checkTreeNode 11 72 9 [7,4,1,8,0,3,0,6,0,2] [] [] t65544 = true := by
  decide +kernel
def t65543 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65543_ok : checkTreeNode 11 72 9 [7,4,1,0,0,3,0,6,0,2] [8] [] t65543 = true := by
  decide +kernel
def t65542 : CertTree := (.conflictDup 0 2 8 10)
theorem t65542_ok : checkTreeNode 11 72 9 [6,4,1,0,0,3,0,7,8,2] [] [] t65542 = true := by
  decide +kernel
def t65541 : CertTree := (.conflictDup 0 3 5 7)
theorem t65541_ok : checkTreeNode 11 72 9 [6,4,1,0,0,3,8,7,0,2] [] [] t65541 = true := by
  decide +kernel
def t65540 : CertTree := (.conflictDup 0 3 4 6)
theorem t65540_ok : checkTreeNode 11 72 9 [6,4,1,0,8,3,0,7,0,2] [] [] t65540 = true := by
  decide +kernel
def t65539 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65539_ok : checkTreeNode 11 72 9 [6,4,1,8,0,3,0,7,0,2] [] [] t65539 = true := by
  decide +kernel
def t65538 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65538_ok : checkTreeNode 11 72 9 [6,4,1,0,0,3,0,7,0,2] [8] [] t65538 = true := by
  decide +kernel
def t65537 : CertTree := (.conflictDup 5 7 7 9)
theorem t65537_ok : checkTreeNode 11 72 9 [4,0,1,0,0,3,8,6,5,2] [] [] t65537 = true := by
  decide +kernel
def t65536 : CertTree := (.conflictDup 4 6 7 9)
theorem t65536_ok : checkTreeNode 11 72 9 [4,0,1,0,8,3,0,6,5,2] [] [] t65536 = true := by
  decide +kernel
def t65535 : CertTree := (.advance 2 4 t104443)
theorem t65535_ok : checkTreeNode 11 72 9 [4,0,1,8,0,3,0,6,5,2] [] [] t65535 = true := by
  dsimp only [t65535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104443_ok]
  decide +kernel
def t65534 : CertTree := (.conflictDup 0 3 7 10)
theorem t65534_ok : checkTreeNode 11 72 9 [4,8,1,0,0,3,0,6,5,2] [] [] t65534 = true := by
  decide +kernel
def t65533 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65533_ok : checkTreeNode 11 72 9 [4,0,1,0,0,3,0,6,5,2] [8] [] t65533 = true := by
  decide +kernel
def t65532 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65532_ok : checkTreeNode 11 72 9 [4,0,1,0,0,3,6,8,5,2] [] [] t65532 = true := by
  decide +kernel
def t65531 : CertTree := (.advance 5 7 t104442)
theorem t65531_ok : checkTreeNode 11 72 9 [4,0,1,0,8,3,6,0,5,2] [] [] t65531 = true := by
  dsimp only [t65531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104442_ok]
  decide +kernel
def t65530 : CertTree := (.conflictDup 2 4 5 7)
theorem t65530_ok : checkTreeNode 11 72 9 [4,0,1,8,0,3,6,0,5,2] [] [] t65530 = true := by
  decide +kernel
def t65529 : CertTree := (.conflictDup 1 3 5 7)
theorem t65529_ok : checkTreeNode 11 72 9 [4,8,1,0,0,3,6,0,5,2] [] [] t65529 = true := by
  decide +kernel
def t65528 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65528_ok : checkTreeNode 11 72 9 [4,0,1,0,0,3,6,0,5,2] [8] [] t65528 = true := by
  decide +kernel
def t65527 : CertTree := (.advance 4 6 t104441)
theorem t65527_ok : checkTreeNode 11 72 9 [4,0,1,0,6,3,0,8,5,2] [] [] t65527 = true := by
  dsimp only [t65527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104441_ok]
  decide +kernel
def t65526 : CertTree := (.advance 4 6 t104440)
theorem t65526_ok : checkTreeNode 11 72 9 [4,0,1,0,6,3,8,0,5,2] [] [] t65526 = true := by
  dsimp only [t65526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104440_ok]
  decide +kernel
def t65525 : CertTree := (.conflictDup 2 4 4 6)
theorem t65525_ok : checkTreeNode 11 72 9 [4,0,1,8,6,3,0,0,5,2] [] [] t65525 = true := by
  decide +kernel
def t65524 : CertTree := (.conflictDup 1 3 4 6)
theorem t65524_ok : checkTreeNode 11 72 9 [4,8,1,0,6,3,0,0,5,2] [] [] t65524 = true := by
  decide +kernel
def t65523 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65523_ok : checkTreeNode 11 72 9 [4,0,1,0,6,3,0,0,5,2] [8] [] t65523 = true := by
  decide +kernel
def t65522 : CertTree := (.branch false t104436 [(1,t104437),(3,t104438),(6,t104439)])
theorem t65522_ok : checkTreeNode 11 72 9 [4,0,1,0,7,3,0,5,6,2] [] [] t65522 = true := by
  dsimp only [t65522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104436_ok,t104437_ok,t104438_ok,t104439_ok]
  decide +kernel
def t65521 : CertTree := (.advance 4 6 t104435)
theorem t65521_ok : checkTreeNode 11 72 9 [4,7,1,0,6,3,0,5,0,2] [] [] t65521 = true := by
  dsimp only [t65521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104435_ok]
  decide +kernel
def t65520 : CertTree := (.conflictDup 0 2 8 10)
theorem t65520_ok : checkTreeNode 11 72 9 [4,6,1,0,0,3,0,5,8,2] [] [] t65520 = true := by
  decide +kernel
def t65519 : CertTree := (.conflictDup 0 3 5 7)
theorem t65519_ok : checkTreeNode 11 72 9 [4,6,1,0,0,3,8,5,0,2] [] [] t65519 = true := by
  decide +kernel
def t65518 : CertTree := (.conflictDup 0 3 4 6)
theorem t65518_ok : checkTreeNode 11 72 9 [4,6,1,0,8,3,0,5,0,2] [] [] t65518 = true := by
  decide +kernel
def t65517 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65517_ok : checkTreeNode 11 72 9 [4,6,1,8,0,3,0,5,0,2] [] [] t65517 = true := by
  decide +kernel
def t65516 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65516_ok : checkTreeNode 11 72 9 [4,6,1,0,0,3,0,5,0,2] [8] [] t65516 = true := by
  decide +kernel
def t65515 : CertTree := (.advance 8 10 t104434)
theorem t65515_ok : checkTreeNode 11 72 9 [4,0,1,0,5,3,0,6,7,2] [] [] t65515 = true := by
  dsimp only [t65515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104434_ok]
  decide +kernel
def t65514 : CertTree := (.branch false t104429 [(3,t104430),(6,t104431),(7,t104432),(8,t104433)])
theorem t65514_ok : checkTreeNode 11 72 9 [4,6,1,0,5,3,0,0,0,2] [] [] t65514 = true := by
  dsimp only [t65514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104429_ok,t104430_ok,t104431_ok,t104432_ok,t104433_ok]
  decide +kernel
def t65513 : CertTree := (.dual 10002 [(1111,p 0x1524e61a314818a3122082),(556,p 0x1120e61a314818a3122082)] [])
theorem t65513_ok : checkTreeNode 11 72 9 [4,0,1,5,0,3,0,8,7,2] [] [] t65513 = true := by
  decide +kernel
def t65512 : CertTree := (.advance 8 10 t104428)
theorem t65512_ok : checkTreeNode 11 72 9 [4,0,1,5,0,3,8,0,7,2] [] [] t65512 = true := by
  dsimp only [t65512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104428_ok]
  decide +kernel
def t65511 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t65511_ok : checkTreeNode 11 72 9 [4,0,1,5,8,3,0,0,7,2] [] [] t65511 = true := by
  decide +kernel
def t65510 : CertTree := (.conflictDup 1 3 8 10)
theorem t65510_ok : checkTreeNode 11 72 9 [4,8,1,5,0,3,0,0,7,2] [] [] t65510 = true := by
  decide +kernel
def t65509 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65509_ok : checkTreeNode 11 72 9 [4,0,1,5,0,3,0,0,7,2] [8] [] t65509 = true := by
  decide +kernel
def t65508 : CertTree := (.conflictDup 5 7 8 10)
theorem t65508_ok : checkTreeNode 11 72 9 [4,0,1,5,0,3,7,0,8,2] [] [] t65508 = true := by
  decide +kernel
def t65507 : CertTree := (.dual 10003 [(102,p 0x54a4a0524e292622394818a3162882),(1225,p 0x54a4a0524e25261e314818a3122082),(306,p 0x525214a5122082)] [])
theorem t65507_ok : checkTreeNode 11 72 9 [4,0,1,5,0,3,7,8,0,2] [] [] t65507 = true := by
  decide +kernel
def t65506 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t65506_ok : checkTreeNode 11 72 9 [4,0,1,5,8,3,7,0,0,2] [] [] t65506 = true := by
  decide +kernel
def t65505 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t65505_ok : checkTreeNode 11 72 9 [4,8,1,5,0,3,7,0,0,2] [] [] t65505 = true := by
  decide +kernel
def t65504 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65504_ok : checkTreeNode 11 72 9 [4,0,1,5,0,3,7,0,0,2] [8] [] t65504 = true := by
  decide +kernel
def t65503 : CertTree := (.conflictDup 0 3 8 10)
theorem t65503_ok : checkTreeNode 11 72 9 [4,5,1,0,0,3,0,7,8,2] [] [] t65503 = true := by
  decide +kernel
def t65502 : CertTree := (.dual 4 [(1,p 0x14948d24420c2104),(1,p 0x29291a2108)] [])
theorem t65502_ok : checkTreeNode 11 72 9 [4,5,1,0,0,3,8,7,0,2] [] [] t65502 = true := by
  decide +kernel
def t65501 : CertTree := (.advance 0 2 t104427)
theorem t65501_ok : checkTreeNode 11 72 9 [4,5,1,0,8,3,0,7,0,2] [] [] t65501 = true := by
  dsimp only [t65501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104427_ok]
  decide +kernel
def t65500 : CertTree := (.conflictDup 0 2 2 4)
theorem t65500_ok : checkTreeNode 11 72 9 [4,5,1,8,0,3,0,7,0,2] [] [] t65500 = true := by
  decide +kernel
def t65499 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65499_ok : checkTreeNode 11 72 9 [4,5,1,0,0,3,0,7,0,2] [8] [] t65499 = true := by
  decide +kernel
def t34570 : CertTree := (.dual 9 [(1,p 0x2239cc34b1483084107),(2,p 0x111ce61a4884187)] [])
theorem t34570_ok : checkTreeNode 11 72 8 [0,4,1,0,0,3,0,6,7,2] [] [] t34570 = true := by
  decide +kernel
def t34569 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t34569_ok : checkTreeNode 11 72 8 [0,4,1,0,0,3,7,6,0,2] [] [] t34569 = true := by
  decide +kernel
def t34568 : CertTree := (.dual 10002 [(667,p 0xa94941524e610728d18830c4109),(666,p 0x54a4a088e73091083084107),(667,p 0x2a52504473984884187)] [])
theorem t34568_ok : checkTreeNode 11 72 8 [0,4,1,0,7,3,0,6,0,2] [] [] t34568 = true := by
  decide +kernel
def t34567 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t34567_ok : checkTreeNode 11 72 8 [0,4,1,7,0,3,0,6,0,2] [] [] t34567 = true := by
  decide +kernel
def t34566 : CertTree := (.branch false t65543 [(3,t65544),(4,t65545),(6,t65546),(8,t65547)])
theorem t34566_ok : checkTreeNode 11 72 8 [7,4,1,0,0,3,0,6,0,2] [] [] t34566 = true := by
  dsimp only [t34566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65543_ok,t65544_ok,t65545_ok,t65546_ok,t65547_ok]
  decide +kernel
def t34565 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t34565_ok : checkTreeNode 11 72 8 [0,4,1,0,0,3,0,6,0,2] [7] [] t34565 = true := by
  decide +kernel
def t34564 : CertTree := (.dual 4 [(1,p 0x153c73986922106),(1,p 0x113c73986922106)] [])
theorem t34564_ok : checkTreeNode 11 72 8 [6,4,1,0,0,3,0,0,7,2] [] [] t34564 = true := by
  decide +kernel
def t34563 : CertTree := (.branch false t65538 [(3,t65539),(4,t65540),(6,t65541),(8,t65542)])
theorem t34563_ok : checkTreeNode 11 72 8 [6,4,1,0,0,3,0,7,0,2] [] [] t34563 = true := by
  dsimp only [t34563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65538_ok,t65539_ok,t65540_ok,t65541_ok,t65542_ok]
  decide +kernel
def t34562 : CertTree := (.conflictDup 0 2 5 7)
theorem t34562_ok : checkTreeNode 11 72 8 [6,4,1,0,0,3,7,0,0,2] [] [] t34562 = true := by
  decide +kernel
def t34561 : CertTree := (.conflictDup 0 2 4 6)
theorem t34561_ok : checkTreeNode 11 72 8 [6,4,1,0,7,3,0,0,0,2] [] [] t34561 = true := by
  decide +kernel
def t34560 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34560_ok : checkTreeNode 11 72 8 [6,4,1,7,0,3,0,0,0,2] [] [] t34560 = true := by
  decide +kernel
def t34559 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t34559_ok : checkTreeNode 11 72 8 [6,4,1,0,0,3,0,0,0,2] [7] [] t34559 = true := by
  decide +kernel
def t34558 : CertTree := (.branch false t65533 [(1,t65534),(3,t65535),(4,t65536),(6,t65537)])
theorem t34558_ok : checkTreeNode 11 72 8 [4,0,1,0,0,3,0,6,5,2] [] [] t34558 = true := by
  dsimp only [t34558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65533_ok,t65534_ok,t65535_ok,t65536_ok,t65537_ok]
  decide +kernel
def t34557 : CertTree := (.branch false t65528 [(1,t65529),(3,t65530),(4,t65531),(7,t65532)])
theorem t34557_ok : checkTreeNode 11 72 8 [4,0,1,0,0,3,6,0,5,2] [] [] t34557 = true := by
  dsimp only [t34557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65528_ok,t65529_ok,t65530_ok,t65531_ok,t65532_ok]
  decide +kernel
def t34556 : CertTree := (.branch false t65523 [(1,t65524),(3,t65525),(6,t65526),(7,t65527)])
theorem t34556_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,0,0,5,2] [] [] t34556 = true := by
  dsimp only [t34556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65523_ok,t65524_ok,t65525_ok,t65526_ok,t65527_ok]
  decide +kernel
def t34555 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t34555_ok : checkTreeNode 11 72 8 [4,0,1,0,0,3,7,5,6,2] [] [] t34555 = true := by
  decide +kernel
def t34554 : CertTree := (.advance 8 10 t65522)
theorem t34554_ok : checkTreeNode 11 72 8 [4,0,1,0,7,3,0,5,6,2] [] [] t34554 = true := by
  dsimp only [t34554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65522_ok]
  decide +kernel
def t34553 : CertTree := (.conflictDup 2 4 8 10)
theorem t34553_ok : checkTreeNode 11 72 8 [4,0,1,7,0,3,0,5,6,2] [] [] t34553 = true := by
  decide +kernel
def t34552 : CertTree := (.conflictDup 1 3 8 10)
theorem t34552_ok : checkTreeNode 11 72 8 [4,7,1,0,0,3,0,5,6,2] [] [] t34552 = true := by
  decide +kernel
def t34551 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34551_ok : checkTreeNode 11 72 8 [4,0,1,0,0,3,0,5,6,2] [7] [] t34551 = true := by
  decide +kernel
def t34550 : CertTree := (.conflictDup 4 6 8 10)
theorem t34550_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,0,5,7,2] [] [] t34550 = true := by
  decide +kernel
def t34549 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34549_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,7,5,0,2] [] [] t34549 = true := by
  decide +kernel
def t34548 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34548_ok : checkTreeNode 11 72 8 [4,0,1,7,6,3,0,5,0,2] [] [] t34548 = true := by
  decide +kernel
def t34547 : CertTree := (.advance 1 3 t65521)
theorem t34547_ok : checkTreeNode 11 72 8 [4,7,1,0,6,3,0,5,0,2] [] [] t34547 = true := by
  dsimp only [t34547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65521_ok]
  decide +kernel
def t34546 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34546_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,0,5,0,2] [7] [] t34546 = true := by
  decide +kernel
def t34545 : CertTree := (.branch false t65516 [(3,t65517),(4,t65518),(6,t65519),(8,t65520)])
theorem t34545_ok : checkTreeNode 11 72 8 [4,6,1,0,0,3,0,5,0,2] [] [] t34545 = true := by
  dsimp only [t34545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65516_ok,t65517_ok,t65518_ok,t65519_ok,t65520_ok]
  decide +kernel
def t34544 : CertTree := (.advance 4 6 t65515)
theorem t34544_ok : checkTreeNode 11 72 8 [4,0,1,0,5,3,0,6,7,2] [] [] t34544 = true := by
  dsimp only [t34544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65515_ok]
  decide +kernel
def t34543 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34543_ok : checkTreeNode 11 72 8 [4,0,1,0,5,3,7,6,0,2] [] [] t34543 = true := by
  decide +kernel
def t34542 : CertTree := (.conflictDup 2 4 4 6)
theorem t34542_ok : checkTreeNode 11 72 8 [4,0,1,7,5,3,0,6,0,2] [] [] t34542 = true := by
  decide +kernel
def t34541 : CertTree := (.conflictDup 1 3 4 6)
theorem t34541_ok : checkTreeNode 11 72 8 [4,7,1,0,5,3,0,6,0,2] [] [] t34541 = true := by
  decide +kernel
def t34540 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34540_ok : checkTreeNode 11 72 8 [4,0,1,0,5,3,0,6,0,2] [7] [] t34540 = true := by
  decide +kernel
def t34539 : CertTree := (.advance 4 6 t65514)
theorem t34539_ok : checkTreeNode 11 72 8 [4,6,1,0,5,3,0,0,0,2] [] [] t34539 = true := by
  dsimp only [t34539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65514_ok]
  decide +kernel
def t34538 : CertTree := (.branch false t65509 [(1,t65510),(4,t65511),(6,t65512),(7,t65513)])
theorem t34538_ok : checkTreeNode 11 72 8 [4,0,1,5,0,3,0,0,7,2] [] [] t34538 = true := by
  dsimp only [t34538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65509_ok,t65510_ok,t65511_ok,t65512_ok,t65513_ok]
  decide +kernel
def t34537 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314818a3122082)] [])
theorem t34537_ok : checkTreeNode 11 72 8 [4,0,1,5,0,3,0,7,0,2] [] [] t34537 = true := by
  decide +kernel
def t34536 : CertTree := (.branch false t65504 [(1,t65505),(4,t65506),(7,t65507),(8,t65508)])
theorem t34536_ok : checkTreeNode 11 72 8 [4,0,1,5,0,3,7,0,0,2] [] [] t34536 = true := by
  dsimp only [t34536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65504_ok,t65505_ok,t65506_ok,t65507_ok,t65508_ok]
  decide +kernel
def t34535 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34535_ok : checkTreeNode 11 72 8 [4,0,1,5,7,3,0,0,0,2] [] [] t34535 = true := by
  decide +kernel
def t34534 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34534_ok : checkTreeNode 11 72 8 [4,7,1,5,0,3,0,0,0,2] [] [] t34534 = true := by
  decide +kernel
def t34533 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t34533_ok : checkTreeNode 11 72 8 [4,0,1,5,0,3,0,0,0,2] [7] [] t34533 = true := by
  decide +kernel
def t34532 : CertTree := (.conflictDup 0 2 8 10)
theorem t34532_ok : checkTreeNode 11 72 8 [4,5,1,0,0,3,0,0,7,2] [] [] t34532 = true := by
  decide +kernel
def t34531 : CertTree := (.branch false t65499 [(3,t65500),(4,t65501),(6,t65502),(8,t65503)])
theorem t34531_ok : checkTreeNode 11 72 8 [4,5,1,0,0,3,0,7,0,2] [] [] t34531 = true := by
  dsimp only [t34531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65499_ok,t65500_ok,t65501_ok,t65502_ok,t65503_ok]
  decide +kernel
def t34530 : CertTree := (.conflictDup 0 3 5 7)
theorem t34530_ok : checkTreeNode 11 72 8 [4,5,1,0,0,3,7,0,0,2] [] [] t34530 = true := by
  decide +kernel
def t34529 : CertTree := (.conflictDup 0 3 4 6)
theorem t34529_ok : checkTreeNode 11 72 8 [4,5,1,0,7,3,0,0,0,2] [] [] t34529 = true := by
  decide +kernel
def t34528 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34528_ok : checkTreeNode 11 72 8 [4,5,1,7,0,3,0,0,0,2] [] [] t34528 = true := by
  decide +kernel
def t34527 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t34527_ok : checkTreeNode 11 72 8 [4,5,1,0,0,3,0,0,0,2] [7] [] t34527 = true := by
  decide +kernel
def t15347 : CertTree := (.dual 10004 [(455,p 0xaaa51cc44d18830c4109),(2727,p 0x4cf1ce61a4884187)] [])
theorem t15347_ok : checkTreeNode 11 72 7 [0,4,1,0,0,3,0,0,6,2] [] [] t15347 = true := by
  decide +kernel
def t15346 : CertTree := (.branch false t34565 [(0,t34566),(3,t34567),(4,t34568),(6,t34569),(8,t34570)])
theorem t15346_ok : checkTreeNode 11 72 7 [0,4,1,0,0,3,0,6,0,2] [] [] t15346 = true := by
  dsimp only [t15346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34565_ok,t34566_ok,t34567_ok,t34568_ok,t34569_ok,t34570_ok]
  decide +kernel
def t15345 : CertTree := (.dual 10000 [(263,p 0x1554a41c520c44f1c830e410b),(526,p 0x1554841c420c3c91083084107),(2369,p 0x55121071a4884187)] [])
theorem t15345_ok : checkTreeNode 11 72 7 [0,4,1,0,0,3,6,0,0,2] [] [] t15345 = true := by
  decide +kernel
def t15344 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t15344_ok : checkTreeNode 11 72 7 [0,4,1,0,6,3,0,0,0,2] [] [] t15344 = true := by
  decide +kernel
def t15343 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t15343_ok : checkTreeNode 11 72 7 [0,4,1,6,0,3,0,0,0,2] [] [] t15343 = true := by
  decide +kernel
def t15342 : CertTree := (.branch false t34559 [(3,t34560),(4,t34561),(6,t34562),(7,t34563),(8,t34564)])
theorem t15342_ok : checkTreeNode 11 72 7 [6,4,1,0,0,3,0,0,0,2] [] [] t15342 = true := by
  dsimp only [t15342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34559_ok,t34560_ok,t34561_ok,t34562_ok,t34563_ok,t34564_ok]
  decide +kernel
def t15341 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f18830a410b),(2,p 0x2aaaa41cc3cd1483084109),(2,p 0x5553c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t15341_ok : checkTreeNode 11 72 7 [0,4,1,0,0,3,0,0,0,2] [6] [] t15341 = true := by
  decide +kernel
def t15340 : CertTree := (.advance 8 10 t34558)
theorem t15340_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,6,5,2] [] [] t15340 = true := by
  dsimp only [t15340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34558_ok]
  decide +kernel
def t15339 : CertTree := (.advance 8 10 t34557)
theorem t15339_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,6,0,5,2] [] [] t15339 = true := by
  dsimp only [t15339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34557_ok]
  decide +kernel
def t15338 : CertTree := (.advance 8 10 t34556)
theorem t15338_ok : checkTreeNode 11 72 7 [4,0,1,0,6,3,0,0,5,2] [] [] t15338 = true := by
  dsimp only [t15338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34556_ok]
  decide +kernel
def t15337 : CertTree := (.conflictDup 2 4 8 10)
theorem t15337_ok : checkTreeNode 11 72 7 [4,0,1,6,0,3,0,0,5,2] [] [] t15337 = true := by
  decide +kernel
def t15336 : CertTree := (.conflictDup 1 3 8 10)
theorem t15336_ok : checkTreeNode 11 72 7 [4,6,1,0,0,3,0,0,5,2] [] [] t15336 = true := by
  decide +kernel
def t15335 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t15335_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,0,5,2] [6] [] t15335 = true := by
  decide +kernel
def t15334 : CertTree := (.branch false t34551 [(1,t34552),(3,t34553),(4,t34554),(6,t34555)])
theorem t15334_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,5,6,2] [] [] t15334 = true := by
  dsimp only [t15334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34551_ok,t34552_ok,t34553_ok,t34554_ok,t34555_ok]
  decide +kernel
def t15333 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44d1883122082)] [])
theorem t15333_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,6,5,0,2] [] [] t15333 = true := by
  decide +kernel
def t15332 : CertTree := (.branch false t34546 [(1,t34547),(3,t34548),(6,t34549),(8,t34550)])
theorem t15332_ok : checkTreeNode 11 72 7 [4,0,1,0,6,3,0,5,0,2] [] [] t15332 = true := by
  dsimp only [t15332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34546_ok,t34547_ok,t34548_ok,t34549_ok,t34550_ok]
  decide +kernel
def t15331 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15331_ok : checkTreeNode 11 72 7 [4,0,1,6,0,3,0,5,0,2] [] [] t15331 = true := by
  decide +kernel
def t15330 : CertTree := (.advance 1 3 t34545)
theorem t15330_ok : checkTreeNode 11 72 7 [4,6,1,0,0,3,0,5,0,2] [] [] t15330 = true := by
  dsimp only [t15330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34545_ok]
  decide +kernel
def t15329 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t15329_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,5,0,2] [6] [] t15329 = true := by
  decide +kernel
def t15328 : CertTree := (.conflictDup 5 7 8 10)
theorem t15328_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,5,0,6,2] [] [] t15328 = true := by
  decide +kernel
def t15327 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t15327_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,5,6,0,2] [] [] t15327 = true := by
  decide +kernel
def t15326 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t15326_ok : checkTreeNode 11 72 7 [4,0,1,0,6,3,5,0,0,2] [] [] t15326 = true := by
  decide +kernel
def t15325 : CertTree := (.dual 10004 [(385,p 0xaaa520e29061e39481ca3162882),(641,p 0xaaa520e29061e39481ca3122082),(769,p 0x1521080e1882),(256,p 0x4a52)] [])
theorem t15325_ok : checkTreeNode 11 72 7 [4,0,1,6,0,3,5,0,0,2] [] [] t15325 = true := by
  decide +kernel
def t15324 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t15324_ok : checkTreeNode 11 72 7 [4,6,1,0,0,3,5,0,0,2] [] [] t15324 = true := by
  decide +kernel
def t15323 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t15323_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,5,0,0,2] [6] [] t15323 = true := by
  decide +kernel
def t15322 : CertTree := (.conflictDup 4 6 8 10)
theorem t15322_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,0,0,6,2] [] [] t15322 = true := by
  decide +kernel
def t15321 : CertTree := (.branch false t34540 [(1,t34541),(3,t34542),(6,t34543),(8,t34544)])
theorem t15321_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,0,6,0,2] [] [] t15321 = true := by
  dsimp only [t15321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34540_ok,t34541_ok,t34542_ok,t34543_ok,t34544_ok]
  decide +kernel
def t15320 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t15320_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,6,0,0,2] [] [] t15320 = true := by
  decide +kernel
def t15319 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t15319_ok : checkTreeNode 11 72 7 [4,0,1,6,5,3,0,0,0,2] [] [] t15319 = true := by
  decide +kernel
def t15318 : CertTree := (.advance 1 3 t34539)
theorem t15318_ok : checkTreeNode 11 72 7 [4,6,1,0,5,3,0,0,0,2] [] [] t15318 = true := by
  dsimp only [t15318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34539_ok]
  decide +kernel
def t15317 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t15317_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,0,0,0,2] [6] [] t15317 = true := by
  decide +kernel
def t15316 : CertTree := (.branch false t34533 [(1,t34534),(4,t34535),(6,t34536),(7,t34537),(8,t34538)])
theorem t15316_ok : checkTreeNode 11 72 7 [4,0,1,5,0,3,0,0,0,2] [] [] t15316 = true := by
  dsimp only [t15316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34533_ok,t34534_ok,t34535_ok,t34536_ok,t34537_ok,t34538_ok]
  decide +kernel
def t15315 : CertTree := (.branch false t34527 [(3,t34528),(4,t34529),(6,t34530),(7,t34531),(8,t34532)])
theorem t15315_ok : checkTreeNode 11 72 7 [4,5,1,0,0,3,0,0,0,2] [] [] t15315 = true := by
  dsimp only [t15315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34527_ok,t34528_ok,t34529_ok,t34530_ok,t34531_ok,t34532_ok]
  decide +kernel
def t5223 : CertTree := (.branch false t15341 [(0,t15342),(3,t15343),(4,t15344),(6,t15345),(7,t15346),(8,t15347)])
theorem t5223_ok : checkTreeNode 11 72 6 [0,4,1,0,0,3,0,0,0,2] [] [] t5223 = true := by
  dsimp only [t5223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15341_ok,t15342_ok,t15343_ok,t15344_ok,t15345_ok,t15346_ok,t15347_ok]
  decide +kernel
def t5222 : CertTree := (.branch false t15335 [(1,t15336),(3,t15337),(4,t15338),(6,t15339),(7,t15340)])
theorem t5222_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,0,5,2] [] [] t5222 = true := by
  dsimp only [t5222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15335_ok,t15336_ok,t15337_ok,t15338_ok,t15339_ok,t15340_ok]
  decide +kernel
def t5221 : CertTree := (.branch false t15329 [(1,t15330),(3,t15331),(4,t15332),(6,t15333),(8,t15334)])
theorem t5221_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,5,0,2] [] [] t5221 = true := by
  dsimp only [t5221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15329_ok,t15330_ok,t15331_ok,t15332_ok,t15333_ok,t15334_ok]
  decide +kernel
def t5220 : CertTree := (.branch false t15323 [(1,t15324),(3,t15325),(4,t15326),(7,t15327),(8,t15328)])
theorem t5220_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,5,0,0,2] [] [] t5220 = true := by
  dsimp only [t5220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15323_ok,t15324_ok,t15325_ok,t15326_ok,t15327_ok,t15328_ok]
  decide +kernel
def t5219 : CertTree := (.branch false t15317 [(1,t15318),(3,t15319),(6,t15320),(7,t15321),(8,t15322)])
theorem t5219_ok : checkTreeNode 11 72 6 [4,0,1,0,5,3,0,0,0,2] [] [] t5219 = true := by
  dsimp only [t5219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15317_ok,t15318_ok,t15319_ok,t15320_ok,t15321_ok,t15322_ok]
  decide +kernel
def t5218 : CertTree := (.advance 2 4 t15316)
theorem t5218_ok : checkTreeNode 11 72 6 [4,0,1,5,0,3,0,0,0,2] [] [] t5218 = true := by
  dsimp only [t5218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15316_ok]
  decide +kernel
def t5217 : CertTree := (.advance 1 3 t15315)
theorem t5217_ok : checkTreeNode 11 72 6 [4,5,1,0,0,3,0,0,0,2] [] [] t5217 = true := by
  dsimp only [t5217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15315_ok]
  decide +kernel
def t5216 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t5216_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,0,0,2] [5] [] t5216 = true := by
  decide +kernel
def t1380 : CertTree := (.dual 9999 [(833,p 0x2aaaa49cc3c629031462c9),(417,p 0x2aaa641cc3462903146249),(208,p 0x2aaa239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1380_ok : checkTreeNode 11 72 5 [0,0,1,4,0,3,0,0,0,2] [] [] t1380 = true := by
  decide +kernel
def t1379 : CertTree := (.advance 1 3 t5223)
theorem t1379_ok : checkTreeNode 11 72 5 [0,4,1,0,0,3,0,0,0,2] [] [] t1379 = true := by
  dsimp only [t1379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5223_ok]
  decide +kernel
def t1378 : CertTree := (.branch false t5216 [(1,t5217),(3,t5218),(4,t5219),(6,t5220),(7,t5221),(8,t5222)])
theorem t1378_ok : checkTreeNode 11 72 5 [4,0,1,0,0,3,0,0,0,2] [] [] t1378 = true := by
  dsimp only [t1378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5216_ok,t5217_ok,t5218_ok,t5219_ok,t5220_ok,t5221_ok,t5222_ok]
  decide +kernel
end Pure11L72
