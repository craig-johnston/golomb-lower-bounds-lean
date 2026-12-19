import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229812 : CertTree := (.conflictDup 1 4 7 10)
theorem t229812_ok : checkTreeNode 11 72 17 [4,6,3,14,1,11,8,16,5,2] [] [] t229812 = true := by
  decide +kernel
def t229811 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229811_ok : checkTreeNode 11 72 17 [4,6,3,14,1,11,8,0,5,2] [16] [] t229811 = true := by
  decide +kernel
def t228427 : CertTree := (.branch false t229811 [(7,t229812)])
theorem t228427_ok : checkTreeNode 11 72 16 [4,6,3,14,1,11,8,0,5,2] [] [] t228427 = true := by
  dsimp only [t228427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229811_ok,t229812_ok]
  decide +kernel
def t228426 : CertTree := (.conflictDup 3 5 8 10)
theorem t228426_ok : checkTreeNode 11 72 16 [4,5,3,15,1,10,7,6,14,2] [] [] t228426 = true := by
  decide +kernel
def t228425 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228425_ok : checkTreeNode 11 72 16 [4,5,3,0,1,10,7,6,14,2] [15] [] t228425 = true := by
  decide +kernel
def t225723 : CertTree := (.conflictDup 5 7 7 9)
theorem t225723_ok : checkTreeNode 11 72 15 [4,6,3,0,1,11,8,14,5,2] [] [] t225723 = true := by
  decide +kernel
def t225722 : CertTree := (.advance 3 5 t228427)
theorem t225722_ok : checkTreeNode 11 72 15 [4,6,3,14,1,11,8,0,5,2] [] [] t225722 = true := by
  dsimp only [t225722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228427_ok]
  decide +kernel
def t225721 : CertTree := (.dual 4 [(1,p 0x152107162906)] [])
theorem t225721_ok : checkTreeNode 11 72 15 [4,6,3,0,1,11,8,0,5,2] [14] [] t225721 = true := by
  decide +kernel
def t225720 : CertTree := (.branch false t228425 [(3,t228426)])
theorem t225720_ok : checkTreeNode 11 72 15 [4,5,3,0,1,10,7,6,14,2] [] [] t225720 = true := by
  dsimp only [t225720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228425_ok,t228426_ok]
  decide +kernel
def t225719 : CertTree := (.conflictDup 1 5 5 8)
theorem t225719_ok : checkTreeNode 11 72 15 [4,5,3,14,1,10,7,6,0,2] [] [] t225719 = true := by
  decide +kernel
def t225718 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t225718_ok : checkTreeNode 11 72 15 [4,5,3,0,1,10,7,6,0,2] [14] [] t225718 = true := by
  decide +kernel
def t225717 : CertTree := (.conflictDup 5 7 8 10)
theorem t225717_ok : checkTreeNode 11 72 15 [4,5,3,0,1,10,6,7,14,2] [] [] t225717 = true := by
  decide +kernel
def t225716 : CertTree := (.conflictDup 1 5 5 8)
theorem t225716_ok : checkTreeNode 11 72 15 [4,5,3,14,1,10,6,7,0,2] [] [] t225716 = true := by
  decide +kernel
def t225715 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t225715_ok : checkTreeNode 11 72 15 [4,5,3,0,1,10,6,7,0,2] [14] [] t225715 = true := by
  decide +kernel
def t220128 : CertTree := (.branch false t225721 [(3,t225722),(7,t225723)])
theorem t220128_ok : checkTreeNode 11 72 14 [4,6,3,0,1,11,8,0,5,2] [] [] t220128 = true := by
  dsimp only [t220128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225721_ok,t225722_ok,t225723_ok]
  decide +kernel
def t220127 : CertTree := (.conflictDup 4 7 7 10)
theorem t220127_ok : checkTreeNode 11 72 14 [4,8,3,0,1,5,13,10,7,2] [] [] t220127 = true := by
  decide +kernel
def t220126 : CertTree := (.conflictDup 3 6 7 10)
theorem t220126_ok : checkTreeNode 11 72 14 [4,8,3,13,1,5,0,10,7,2] [] [] t220126 = true := by
  decide +kernel
def t220125 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t220125_ok : checkTreeNode 11 72 14 [4,8,3,0,1,5,0,10,7,2] [13] [] t220125 = true := by
  decide +kernel
def t220124 : CertTree := (.branch false t225718 [(3,t225719),(8,t225720)])
theorem t220124_ok : checkTreeNode 11 72 14 [4,5,3,0,1,10,7,6,0,2] [] [] t220124 = true := by
  dsimp only [t220124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225718_ok,t225719_ok,t225720_ok]
  decide +kernel
def t220123 : CertTree := (.branch false t225715 [(3,t225716),(8,t225717)])
theorem t220123_ok : checkTreeNode 11 72 14 [4,5,3,0,1,10,6,7,0,2] [] [] t220123 = true := by
  dsimp only [t220123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225715_ok,t225716_ok,t225717_ok]
  decide +kernel
def t207319 : CertTree := (.conflictDup 0 3 4 6)
theorem t207319_ok : checkTreeNode 11 72 13 [4,6,3,0,1,12,8,11,5,2] [] [] t207319 = true := by
  decide +kernel
def t207318 : CertTree := (.conflictDup 2 5 7 9)
theorem t207318_ok : checkTreeNode 11 72 13 [4,6,3,12,1,0,8,11,5,2] [] [] t207318 = true := by
  decide +kernel
def t207317 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t207317_ok : checkTreeNode 11 72 13 [4,6,3,0,1,0,8,11,5,2] [12] [] t207317 = true := by
  decide +kernel
def t207316 : CertTree := (.advance 0 3 t220128)
theorem t207316_ok : checkTreeNode 11 72 13 [4,6,3,0,1,11,8,0,5,2] [] [] t207316 = true := by
  dsimp only [t207316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220128_ok]
  decide +kernel
def t207315 : CertTree := (.conflictDup 4 7 7 10)
theorem t207315_ok : checkTreeNode 11 72 13 [4,6,3,0,1,7,11,5,12,2] [] [] t207315 = true := by
  decide +kernel
def t207314 : CertTree := (.conflictDup 2 5 6 8)
theorem t207314_ok : checkTreeNode 11 72 13 [4,6,3,12,1,7,11,5,0,2] [] [] t207314 = true := by
  decide +kernel
def t207313 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207313_ok : checkTreeNode 11 72 13 [4,6,3,0,1,7,11,5,0,2] [12] [] t207313 = true := by
  decide +kernel
def t207312 : CertTree := (.branch false t220125 [(3,t220126),(6,t220127)])
theorem t207312_ok : checkTreeNode 11 72 13 [4,8,3,0,1,5,0,10,7,2] [] [] t207312 = true := by
  dsimp only [t207312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220125_ok,t220126_ok,t220127_ok]
  decide +kernel
def t207311 : CertTree := (.advance 6 8 t220124)
theorem t207311_ok : checkTreeNode 11 72 13 [4,5,3,0,1,10,7,6,0,2] [] [] t207311 = true := by
  dsimp only [t207311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220124_ok]
  decide +kernel
def t207310 : CertTree := (.advance 6 8 t220123)
theorem t207310_ok : checkTreeNode 11 72 13 [4,5,3,0,1,10,6,7,0,2] [] [] t207310 = true := by
  dsimp only [t207310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220123_ok]
  decide +kernel
def t182846 : CertTree := (.branch false t207317 [(3,t207318),(5,t207319)])
theorem t182846_ok : checkTreeNode 11 72 12 [4,6,3,0,1,0,8,11,5,2] [] [] t182846 = true := by
  dsimp only [t182846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207317_ok,t207318_ok,t207319_ok]
  decide +kernel
def t182845 : CertTree := (.advance 4 6 t207316)
theorem t182845_ok : checkTreeNode 11 72 12 [4,6,3,0,1,11,8,0,5,2] [] [] t182845 = true := by
  dsimp only [t182845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207316_ok]
  decide +kernel
def t182844 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t182844_ok : checkTreeNode 11 72 12 [4,6,3,11,1,0,8,0,5,2] [] [] t182844 = true := by
  decide +kernel
def t182843 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t182843_ok : checkTreeNode 11 72 12 [4,6,3,0,1,0,8,0,5,2] [11] [] t182843 = true := by
  decide +kernel
def t182842 : CertTree := (.conflictDup 0 3 8 10)
theorem t182842_ok : checkTreeNode 11 72 12 [4,6,3,0,1,7,0,5,11,2] [] [] t182842 = true := by
  decide +kernel
def t182841 : CertTree := (.branch false t207313 [(3,t207314),(8,t207315)])
theorem t182841_ok : checkTreeNode 11 72 12 [4,6,3,0,1,7,11,5,0,2] [] [] t182841 = true := by
  dsimp only [t182841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207313_ok,t207314_ok,t207315_ok]
  decide +kernel
def t182840 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182840_ok : checkTreeNode 11 72 12 [4,6,3,11,1,7,0,5,0,2] [] [] t182840 = true := by
  decide +kernel
def t182839 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182839_ok : checkTreeNode 11 72 12 [4,6,3,0,1,7,0,5,0,2] [11] [] t182839 = true := by
  decide +kernel
def t182838 : CertTree := (.advance 0 2 t207312)
theorem t182838_ok : checkTreeNode 11 72 12 [4,8,3,0,1,5,0,10,7,2] [] [] t182838 = true := by
  dsimp only [t182838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207312_ok]
  decide +kernel
def t182837 : CertTree := (.conflictDup 4 7 7 10)
theorem t182837_ok : checkTreeNode 11 72 12 [4,9,3,0,1,5,11,7,8,2] [] [] t182837 = true := by
  decide +kernel
def t182836 : CertTree := (.conflictDup 3 6 7 10)
theorem t182836_ok : checkTreeNode 11 72 12 [4,9,3,11,1,5,0,7,8,2] [] [] t182836 = true := by
  decide +kernel
def t182835 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t182835_ok : checkTreeNode 11 72 12 [4,9,3,0,1,5,0,7,8,2] [11] [] t182835 = true := by
  decide +kernel
def t182834 : CertTree := (.advance 0 3 t207311)
theorem t182834_ok : checkTreeNode 11 72 12 [4,5,3,0,1,10,7,6,0,2] [] [] t182834 = true := by
  dsimp only [t182834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207311_ok]
  decide +kernel
def t182833 : CertTree := (.advance 0 3 t207310)
theorem t182833_ok : checkTreeNode 11 72 12 [4,5,3,0,1,10,6,7,0,2] [] [] t182833 = true := by
  dsimp only [t182833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207310_ok]
  decide +kernel
def t149881 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149881_ok : checkTreeNode 11 72 11 [4,0,3,0,1,8,10,6,5,2] [] [] t149881 = true := by
  decide +kernel
def t149880 : CertTree := (.conflictDup 2 4 7 10)
theorem t149880_ok : checkTreeNode 11 72 11 [4,0,3,10,1,8,0,6,5,2] [] [] t149880 = true := by
  decide +kernel
def t149879 : CertTree := (.conflictDup 1 3 7 10)
theorem t149879_ok : checkTreeNode 11 72 11 [4,10,3,0,1,8,0,6,5,2] [] [] t149879 = true := by
  decide +kernel
def t149878 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149878_ok : checkTreeNode 11 72 11 [4,0,3,0,1,8,0,6,5,2] [10] [] t149878 = true := by
  decide +kernel
def t149877 : CertTree := (.conflictDup 4 7 7 9)
theorem t149877_ok : checkTreeNode 11 72 11 [4,0,3,0,1,8,6,10,5,2] [] [] t149877 = true := by
  decide +kernel
def t149876 : CertTree := (.conflictDup 2 5 5 7)
theorem t149876_ok : checkTreeNode 11 72 11 [4,0,3,10,1,8,6,0,5,2] [] [] t149876 = true := by
  decide +kernel
def t149875 : CertTree := (.conflictDup 0 2 5 7)
theorem t149875_ok : checkTreeNode 11 72 11 [4,10,3,0,1,8,6,0,5,2] [] [] t149875 = true := by
  decide +kernel
def t149874 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149874_ok : checkTreeNode 11 72 11 [4,0,3,0,1,8,6,0,5,2] [10] [] t149874 = true := by
  decide +kernel
def t149873 : CertTree := (.branch false t182843 [(3,t182844),(5,t182845),(7,t182846)])
theorem t149873_ok : checkTreeNode 11 72 11 [4,6,3,0,1,0,8,0,5,2] [] [] t149873 = true := by
  dsimp only [t149873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182843_ok,t182844_ok,t182845_ok,t182846_ok]
  decide +kernel
def t149872 : CertTree := (.branch false t182839 [(3,t182840),(6,t182841),(8,t182842)])
theorem t149872_ok : checkTreeNode 11 72 11 [4,6,3,0,1,7,0,5,0,2] [] [] t149872 = true := by
  dsimp only [t149872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182839_ok,t182840_ok,t182841_ok,t182842_ok]
  decide +kernel
def t149871 : CertTree := (.conflictDup 5 7 7 9)
theorem t149871_ok : checkTreeNode 11 72 11 [4,0,3,0,1,5,10,8,7,2] [] [] t149871 = true := by
  decide +kernel
def t149870 : CertTree := (.dual 10007 [(455,p 0xa94730a39449c81ce31a3082),(2727,p 0x1ce70a1082)] [])
theorem t149870_ok : checkTreeNode 11 72 11 [4,0,3,10,1,5,0,8,7,2] [] [] t149870 = true := by
  decide +kernel
def t149869 : CertTree := (.conflictDup 0 3 7 10)
theorem t149869_ok : checkTreeNode 11 72 11 [4,10,3,0,1,5,0,8,7,2] [] [] t149869 = true := by
  decide +kernel
def t149868 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149868_ok : checkTreeNode 11 72 11 [4,0,3,0,1,5,0,8,7,2] [10] [] t149868 = true := by
  decide +kernel
def t149867 : CertTree := (.dual 13 [(1,p 0xf1c831a2882)] [])
theorem t149867_ok : checkTreeNode 11 72 11 [4,0,3,0,1,5,8,10,7,2] [] [] t149867 = true := by
  decide +kernel
def t149866 : CertTree := (.conflictDup 2 4 5 7)
theorem t149866_ok : checkTreeNode 11 72 11 [4,0,3,10,1,5,8,0,7,2] [] [] t149866 = true := by
  decide +kernel
def t149865 : CertTree := (.conflictDup 1 3 5 7)
theorem t149865_ok : checkTreeNode 11 72 11 [4,10,3,0,1,5,8,0,7,2] [] [] t149865 = true := by
  decide +kernel
def t149864 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149864_ok : checkTreeNode 11 72 11 [4,0,3,0,1,5,8,0,7,2] [10] [] t149864 = true := by
  decide +kernel
def t149863 : CertTree := (.advance 1 3 t182838)
theorem t149863_ok : checkTreeNode 11 72 11 [4,8,3,0,1,5,0,10,7,2] [] [] t149863 = true := by
  dsimp only [t149863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182838_ok]
  decide +kernel
def t149862 : CertTree := (.conflictDup 0 3 5 7)
theorem t149862_ok : checkTreeNode 11 72 11 [4,8,3,0,1,5,10,0,7,2] [] [] t149862 = true := by
  decide +kernel
def t149861 : CertTree := (.conflictDup 1 3 3 5)
theorem t149861_ok : checkTreeNode 11 72 11 [4,8,3,10,1,5,0,0,7,2] [] [] t149861 = true := by
  decide +kernel
def t149860 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149860_ok : checkTreeNode 11 72 11 [4,8,3,0,1,5,0,0,7,2] [10] [] t149860 = true := by
  decide +kernel
def t149859 : CertTree := (.branch false t182835 [(3,t182836),(6,t182837)])
theorem t149859_ok : checkTreeNode 11 72 11 [4,9,3,0,1,5,0,7,8,2] [] [] t149859 = true := by
  dsimp only [t149859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182835_ok,t182836_ok,t182837_ok]
  decide +kernel
def t149858 : CertTree := (.conflictDup 0 3 8 10)
theorem t149858_ok : checkTreeNode 11 72 11 [4,5,3,0,1,0,7,6,10,2] [] [] t149858 = true := by
  decide +kernel
def t149857 : CertTree := (.advance 4 6 t182834)
theorem t149857_ok : checkTreeNode 11 72 11 [4,5,3,0,1,10,7,6,0,2] [] [] t149857 = true := by
  dsimp only [t149857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182834_ok]
  decide +kernel
def t149856 : CertTree := (.conflictDup 2 4 6 8)
theorem t149856_ok : checkTreeNode 11 72 11 [4,5,3,10,1,0,7,6,0,2] [] [] t149856 = true := by
  decide +kernel
def t149855 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149855_ok : checkTreeNode 11 72 11 [4,5,3,0,1,0,7,6,0,2] [10] [] t149855 = true := by
  decide +kernel
def t149854 : CertTree := (.conflictDup 0 3 8 10)
theorem t149854_ok : checkTreeNode 11 72 11 [4,5,3,0,1,0,6,7,10,2] [] [] t149854 = true := by
  decide +kernel
def t149853 : CertTree := (.advance 4 6 t182833)
theorem t149853_ok : checkTreeNode 11 72 11 [4,5,3,0,1,10,6,7,0,2] [] [] t149853 = true := by
  dsimp only [t149853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182833_ok]
  decide +kernel
def t149852 : CertTree := (.conflictDup 2 4 6 8)
theorem t149852_ok : checkTreeNode 11 72 11 [4,5,3,10,1,0,6,7,0,2] [] [] t149852 = true := by
  decide +kernel
def t149851 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149851_ok : checkTreeNode 11 72 11 [4,5,3,0,1,0,6,7,0,2] [10] [] t149851 = true := by
  decide +kernel
def t110656 : CertTree := (.branch false t149878 [(1,t149879),(3,t149880),(6,t149881)])
theorem t110656_ok : checkTreeNode 11 72 10 [4,0,3,0,1,8,0,6,5,2] [] [] t110656 = true := by
  dsimp only [t110656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149878_ok,t149879_ok,t149880_ok,t149881_ok]
  decide +kernel
def t110655 : CertTree := (.branch false t149874 [(1,t149875),(3,t149876),(7,t149877)])
theorem t110655_ok : checkTreeNode 11 72 10 [4,0,3,0,1,8,6,0,5,2] [] [] t110655 = true := by
  dsimp only [t110655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149874_ok,t149875_ok,t149876_ok,t149877_ok]
  decide +kernel
def t110654 : CertTree := (.conflictDup 0 3 6 8)
theorem t110654_ok : checkTreeNode 11 72 10 [4,8,3,0,1,0,6,9,5,2] [] [] t110654 = true := by
  decide +kernel
def t110653 : CertTree := (.conflictDup 0 3 5 7)
theorem t110653_ok : checkTreeNode 11 72 10 [4,8,3,0,1,9,6,0,5,2] [] [] t110653 = true := by
  decide +kernel
def t110652 : CertTree := (.conflictDup 0 2 2 4)
theorem t110652_ok : checkTreeNode 11 72 10 [4,8,3,9,1,0,6,0,5,2] [] [] t110652 = true := by
  decide +kernel
def t110651 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110651_ok : checkTreeNode 11 72 10 [4,8,3,0,1,0,6,0,5,2] [9] [] t110651 = true := by
  decide +kernel
def t110650 : CertTree := (.advance 0 2 t149873)
theorem t110650_ok : checkTreeNode 11 72 10 [4,6,3,0,1,0,8,0,5,2] [] [] t110650 = true := by
  dsimp only [t110650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149873_ok]
  decide +kernel
def t110649 : CertTree := (.conflictDup 5 7 7 10)
theorem t110649_ok : checkTreeNode 11 72 10 [4,0,3,0,1,6,9,5,8,2] [] [] t110649 = true := by
  decide +kernel
def t110648 : CertTree := (.conflictDup 3 5 8 10)
theorem t110648_ok : checkTreeNode 11 72 10 [4,0,3,9,1,6,0,5,8,2] [] [] t110648 = true := by
  decide +kernel
def t110647 : CertTree := (.conflictDup 0 2 7 9)
theorem t110647_ok : checkTreeNode 11 72 10 [4,9,3,0,1,6,0,5,8,2] [] [] t110647 = true := by
  decide +kernel
def t110646 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110646_ok : checkTreeNode 11 72 10 [4,0,3,0,1,6,0,5,8,2] [9] [] t110646 = true := by
  decide +kernel
def t110645 : CertTree := (.conflictDup 1 3 8 10)
theorem t110645_ok : checkTreeNode 11 72 10 [4,8,3,0,1,6,0,5,9,2] [] [] t110645 = true := by
  decide +kernel
def t110644 : CertTree := (.conflictDup 0 3 5 7)
theorem t110644_ok : checkTreeNode 11 72 10 [4,8,3,0,1,6,9,5,0,2] [] [] t110644 = true := by
  decide +kernel
def t110643 : CertTree := (.conflictDup 0 2 2 4)
theorem t110643_ok : checkTreeNode 11 72 10 [4,8,3,9,1,6,0,5,0,2] [] [] t110643 = true := by
  decide +kernel
def t110642 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110642_ok : checkTreeNode 11 72 10 [4,8,3,0,1,6,0,5,0,2] [9] [] t110642 = true := by
  decide +kernel
def t110641 : CertTree := (.advance 0 2 t149872)
theorem t110641_ok : checkTreeNode 11 72 10 [4,6,3,0,1,7,0,5,0,2] [] [] t110641 = true := by
  dsimp only [t110641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149872_ok]
  decide +kernel
def t110640 : CertTree := (.conflictDup 0 3 6 8)
theorem t110640_ok : checkTreeNode 11 72 10 [4,7,3,0,1,0,5,9,6,2] [] [] t110640 = true := by
  decide +kernel
def t110639 : CertTree := (.conflictDup 0 3 5 7)
theorem t110639_ok : checkTreeNode 11 72 10 [4,7,3,0,1,9,5,0,6,2] [] [] t110639 = true := by
  decide +kernel
def t110638 : CertTree := (.conflictDup 1 3 3 5)
theorem t110638_ok : checkTreeNode 11 72 10 [4,7,3,9,1,0,5,0,6,2] [] [] t110638 = true := by
  decide +kernel
def t110637 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110637_ok : checkTreeNode 11 72 10 [4,7,3,0,1,0,5,0,6,2] [9] [] t110637 = true := by
  decide +kernel
def t110636 : CertTree := (.branch false t149868 [(1,t149869),(3,t149870),(6,t149871)])
theorem t110636_ok : checkTreeNode 11 72 10 [4,0,3,0,1,5,0,8,7,2] [] [] t110636 = true := by
  dsimp only [t110636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149868_ok,t149869_ok,t149870_ok,t149871_ok]
  decide +kernel
def t110635 : CertTree := (.branch false t149864 [(1,t149865),(3,t149866),(7,t149867)])
theorem t110635_ok : checkTreeNode 11 72 10 [4,0,3,0,1,5,8,0,7,2] [] [] t110635 = true := by
  dsimp only [t110635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149864_ok,t149865_ok,t149866_ok,t149867_ok]
  decide +kernel
def t110634 : CertTree := (.branch false t149860 [(3,t149861),(6,t149862),(7,t149863)])
theorem t110634_ok : checkTreeNode 11 72 10 [4,8,3,0,1,5,0,0,7,2] [] [] t110634 = true := by
  dsimp only [t110634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149860_ok,t149861_ok,t149862_ok,t149863_ok]
  decide +kernel
def t110633 : CertTree := (.conflictDup 4 7 7 9)
theorem t110633_ok : checkTreeNode 11 72 10 [4,0,3,0,1,5,9,7,8,2] [] [] t110633 = true := by
  decide +kernel
def t110632 : CertTree := (.conflictDup 3 5 8 10)
theorem t110632_ok : checkTreeNode 11 72 10 [4,0,3,9,1,5,0,7,8,2] [] [] t110632 = true := by
  decide +kernel
def t110631 : CertTree := (.advance 8 10 t149859)
theorem t110631_ok : checkTreeNode 11 72 10 [4,9,3,0,1,5,0,7,8,2] [] [] t110631 = true := by
  dsimp only [t110631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149859_ok]
  decide +kernel
def t110630 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110630_ok : checkTreeNode 11 72 10 [4,0,3,0,1,5,0,7,8,2] [9] [] t110630 = true := by
  decide +kernel
def t110629 : CertTree := (.conflictDup 1 3 8 10)
theorem t110629_ok : checkTreeNode 11 72 10 [4,8,3,0,1,5,0,7,9,2] [] [] t110629 = true := by
  decide +kernel
def t110628 : CertTree := (.conflictDup 0 3 4 7)
theorem t110628_ok : checkTreeNode 11 72 10 [4,8,3,0,1,5,9,7,0,2] [] [] t110628 = true := by
  decide +kernel
def t110627 : CertTree := (.conflictDup 0 3 3 6)
theorem t110627_ok : checkTreeNode 11 72 10 [4,8,3,9,1,5,0,7,0,2] [] [] t110627 = true := by
  decide +kernel
def t110626 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110626_ok : checkTreeNode 11 72 10 [4,8,3,0,1,5,0,7,0,2] [9] [] t110626 = true := by
  decide +kernel
def t110625 : CertTree := (.conflictDup 0 2 8 10)
theorem t110625_ok : checkTreeNode 11 72 10 [4,7,3,0,1,5,0,8,9,2] [] [] t110625 = true := by
  decide +kernel
def t110624 : CertTree := (.conflictDup 0 3 5 7)
theorem t110624_ok : checkTreeNode 11 72 10 [4,7,3,0,1,5,9,8,0,2] [] [] t110624 = true := by
  decide +kernel
def t110623 : CertTree := (.conflictDup 1 3 3 5)
theorem t110623_ok : checkTreeNode 11 72 10 [4,7,3,9,1,5,0,8,0,2] [] [] t110623 = true := by
  decide +kernel
def t110622 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110622_ok : checkTreeNode 11 72 10 [4,7,3,0,1,5,0,8,0,2] [9] [] t110622 = true := by
  decide +kernel
def t110621 : CertTree := (.branch false t149855 [(3,t149856),(5,t149857),(8,t149858)])
theorem t110621_ok : checkTreeNode 11 72 10 [4,5,3,0,1,0,7,6,0,2] [] [] t110621 = true := by
  dsimp only [t110621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149855_ok,t149856_ok,t149857_ok,t149858_ok]
  decide +kernel
def t110620 : CertTree := (.branch false t149851 [(3,t149852),(5,t149853),(8,t149854)])
theorem t110620_ok : checkTreeNode 11 72 10 [4,5,3,0,1,0,6,7,0,2] [] [] t110620 = true := by
  dsimp only [t110620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149851_ok,t149852_ok,t149853_ok,t149854_ok]
  decide +kernel
def t70927 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70927_ok : checkTreeNode 11 72 9 [4,0,3,0,1,0,8,6,5,2] [] [] t70927 = true := by
  decide +kernel
def t70926 : CertTree := (.advance 4 6 t110656)
theorem t70926_ok : checkTreeNode 11 72 9 [4,0,3,0,1,8,0,6,5,2] [] [] t70926 = true := by
  dsimp only [t70926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110656_ok]
  decide +kernel
def t70925 : CertTree := (.conflictDup 2 4 7 9)
theorem t70925_ok : checkTreeNode 11 72 9 [4,0,3,8,1,0,0,6,5,2] [] [] t70925 = true := by
  decide +kernel
def t70924 : CertTree := (.conflictDup 1 3 7 9)
theorem t70924_ok : checkTreeNode 11 72 9 [4,8,3,0,1,0,0,6,5,2] [] [] t70924 = true := by
  decide +kernel
def t70923 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70923_ok : checkTreeNode 11 72 9 [4,0,3,0,1,0,0,6,5,2] [8] [] t70923 = true := by
  decide +kernel
def t70922 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70922_ok : checkTreeNode 11 72 9 [4,0,3,0,1,0,6,8,5,2] [] [] t70922 = true := by
  decide +kernel
def t70921 : CertTree := (.advance 4 6 t110655)
theorem t70921_ok : checkTreeNode 11 72 9 [4,0,3,0,1,8,6,0,5,2] [] [] t70921 = true := by
  dsimp only [t70921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110655_ok]
  decide +kernel
def t70920 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t70920_ok : checkTreeNode 11 72 9 [4,0,3,8,1,0,6,0,5,2] [] [] t70920 = true := by
  decide +kernel
def t70919 : CertTree := (.branch false t110651 [(3,t110652),(5,t110653),(7,t110654)])
theorem t70919_ok : checkTreeNode 11 72 9 [4,8,3,0,1,0,6,0,5,2] [] [] t70919 = true := by
  dsimp only [t70919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110651_ok,t110652_ok,t110653_ok,t110654_ok]
  decide +kernel
def t70918 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70918_ok : checkTreeNode 11 72 9 [4,0,3,0,1,0,6,0,5,2] [8] [] t70918 = true := by
  decide +kernel
def t70917 : CertTree := (.conflictDup 0 3 7 9)
theorem t70917_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,0,8,5,2] [] [] t70917 = true := by
  decide +kernel
def t70916 : CertTree := (.advance 1 3 t110650)
theorem t70916_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,8,0,5,2] [] [] t70916 = true := by
  dsimp only [t70916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110650_ok]
  decide +kernel
def t70915 : CertTree := (.conflictDup 1 3 4 6)
theorem t70915_ok : checkTreeNode 11 72 9 [4,6,3,0,1,8,0,0,5,2] [] [] t70915 = true := by
  decide +kernel
def t70914 : CertTree := (.conflictDup 1 3 3 5)
theorem t70914_ok : checkTreeNode 11 72 9 [4,6,3,8,1,0,0,0,5,2] [] [] t70914 = true := by
  decide +kernel
def t70913 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70913_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,0,0,5,2] [8] [] t70913 = true := by
  decide +kernel
def t70912 : CertTree := (.branch false t110646 [(1,t110647),(3,t110648),(6,t110649)])
theorem t70912_ok : checkTreeNode 11 72 9 [4,0,3,0,1,6,0,5,8,2] [] [] t70912 = true := by
  dsimp only [t70912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110646_ok,t110647_ok,t110648_ok,t110649_ok]
  decide +kernel
def t70911 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70911_ok : checkTreeNode 11 72 9 [4,0,3,0,1,6,8,5,0,2] [] [] t70911 = true := by
  decide +kernel
def t70910 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70910_ok : checkTreeNode 11 72 9 [4,0,3,8,1,6,0,5,0,2] [] [] t70910 = true := by
  decide +kernel
def t70909 : CertTree := (.branch false t110642 [(3,t110643),(6,t110644),(8,t110645)])
theorem t70909_ok : checkTreeNode 11 72 9 [4,8,3,0,1,6,0,5,0,2] [] [] t70909 = true := by
  dsimp only [t70909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110642_ok,t110643_ok,t110644_ok,t110645_ok]
  decide +kernel
def t70908 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70908_ok : checkTreeNode 11 72 9 [4,0,3,0,1,6,0,5,0,2] [8] [] t70908 = true := by
  decide +kernel
def t70907 : CertTree := (.conflictDup 0 2 8 10)
theorem t70907_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,7,5,8,2] [] [] t70907 = true := by
  decide +kernel
def t70906 : CertTree := (.conflictDup 1 3 4 6)
theorem t70906_ok : checkTreeNode 11 72 9 [4,6,3,0,1,8,7,5,0,2] [] [] t70906 = true := by
  decide +kernel
def t70905 : CertTree := (.conflictDup 2 5 6 8)
theorem t70905_ok : checkTreeNode 11 72 9 [4,6,3,8,1,0,7,5,0,2] [] [] t70905 = true := by
  decide +kernel
def t70904 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t70904_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,7,5,0,2] [8] [] t70904 = true := by
  decide +kernel
def t70903 : CertTree := (.advance 1 3 t110641)
theorem t70903_ok : checkTreeNode 11 72 9 [4,6,3,0,1,7,0,5,0,2] [] [] t70903 = true := by
  dsimp only [t70903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110641_ok]
  decide +kernel
def t70902 : CertTree := (.branch false t110637 [(3,t110638),(5,t110639),(7,t110640)])
theorem t70902_ok : checkTreeNode 11 72 9 [4,7,3,0,1,0,5,0,6,2] [] [] t70902 = true := by
  dsimp only [t70902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110637_ok,t110638_ok,t110639_ok,t110640_ok]
  decide +kernel
def t70901 : CertTree := (.conflictDup 0 2 8 10)
theorem t70901_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,5,7,8,2] [] [] t70901 = true := by
  decide +kernel
def t70900 : CertTree := (.conflictDup 0 3 5 7)
theorem t70900_ok : checkTreeNode 11 72 9 [4,6,3,0,1,8,5,7,0,2] [] [] t70900 = true := by
  decide +kernel
def t70899 : CertTree := (.conflictDup 2 5 6 8)
theorem t70899_ok : checkTreeNode 11 72 9 [4,6,3,8,1,0,5,7,0,2] [] [] t70899 = true := by
  decide +kernel
def t70898 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t70898_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,5,7,0,2] [8] [] t70898 = true := by
  decide +kernel
def t70897 : CertTree := (.advance 8 10 t110636)
theorem t70897_ok : checkTreeNode 11 72 9 [4,0,3,0,1,5,0,8,7,2] [] [] t70897 = true := by
  dsimp only [t70897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110636_ok]
  decide +kernel
def t70896 : CertTree := (.advance 8 10 t110635)
theorem t70896_ok : checkTreeNode 11 72 9 [4,0,3,0,1,5,8,0,7,2] [] [] t70896 = true := by
  dsimp only [t70896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110635_ok]
  decide +kernel
def t70895 : CertTree := (.conflictDup 3 5 8 10)
theorem t70895_ok : checkTreeNode 11 72 9 [4,0,3,8,1,5,0,0,7,2] [] [] t70895 = true := by
  decide +kernel
def t70894 : CertTree := (.advance 8 10 t110634)
theorem t70894_ok : checkTreeNode 11 72 9 [4,8,3,0,1,5,0,0,7,2] [] [] t70894 = true := by
  dsimp only [t70894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110634_ok]
  decide +kernel
def t70893 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t70893_ok : checkTreeNode 11 72 9 [4,0,3,0,1,5,0,0,7,2] [8] [] t70893 = true := by
  decide +kernel
def t70892 : CertTree := (.branch false t110630 [(1,t110631),(3,t110632),(6,t110633)])
theorem t70892_ok : checkTreeNode 11 72 9 [4,0,3,0,1,5,0,7,8,2] [] [] t70892 = true := by
  dsimp only [t70892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110630_ok,t110631_ok,t110632_ok,t110633_ok]
  decide +kernel
def t70891 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70891_ok : checkTreeNode 11 72 9 [4,0,3,0,1,5,8,7,0,2] [] [] t70891 = true := by
  decide +kernel
def t70890 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70890_ok : checkTreeNode 11 72 9 [4,0,3,8,1,5,0,7,0,2] [] [] t70890 = true := by
  decide +kernel
def t70889 : CertTree := (.branch false t110626 [(3,t110627),(6,t110628),(8,t110629)])
theorem t70889_ok : checkTreeNode 11 72 9 [4,8,3,0,1,5,0,7,0,2] [] [] t70889 = true := by
  dsimp only [t70889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110626_ok,t110627_ok,t110628_ok,t110629_ok]
  decide +kernel
def t70888 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70888_ok : checkTreeNode 11 72 9 [4,0,3,0,1,5,0,7,0,2] [8] [] t70888 = true := by
  decide +kernel
def t70887 : CertTree := (.conflictDup 1 3 8 10)
theorem t70887_ok : checkTreeNode 11 72 9 [4,7,3,0,1,5,0,0,8,2] [] [] t70887 = true := by
  decide +kernel
def t70886 : CertTree := (.branch false t110622 [(3,t110623),(6,t110624),(8,t110625)])
theorem t70886_ok : checkTreeNode 11 72 9 [4,7,3,0,1,5,0,8,0,2] [] [] t70886 = true := by
  dsimp only [t70886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110622_ok,t110623_ok,t110624_ok,t110625_ok]
  decide +kernel
def t70885 : CertTree := (.conflictDup 0 3 4 7)
theorem t70885_ok : checkTreeNode 11 72 9 [4,7,3,0,1,5,8,0,0,2] [] [] t70885 = true := by
  decide +kernel
def t70884 : CertTree := (.conflictDup 0 3 3 6)
theorem t70884_ok : checkTreeNode 11 72 9 [4,7,3,8,1,5,0,0,0,2] [] [] t70884 = true := by
  decide +kernel
def t70883 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t70883_ok : checkTreeNode 11 72 9 [4,7,3,0,1,5,0,0,0,2] [8] [] t70883 = true := by
  decide +kernel
def t70882 : CertTree := (.advance 0 2 t110621)
theorem t70882_ok : checkTreeNode 11 72 9 [4,5,3,0,1,0,7,6,0,2] [] [] t70882 = true := by
  dsimp only [t70882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110621_ok]
  decide +kernel
def t70881 : CertTree := (.advance 0 2 t110620)
theorem t70881_ok : checkTreeNode 11 72 9 [4,5,3,0,1,0,6,7,0,2] [] [] t70881 = true := by
  dsimp only [t70881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110620_ok]
  decide +kernel
def t38975 : CertTree := (.branch false t70923 [(1,t70924),(3,t70925),(5,t70926),(6,t70927)])
theorem t38975_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,0,6,5,2] [] [] t38975 = true := by
  dsimp only [t38975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70923_ok,t70924_ok,t70925_ok,t70926_ok,t70927_ok]
  decide +kernel
def t38974 : CertTree := (.branch false t70918 [(1,t70919),(3,t70920),(5,t70921),(7,t70922)])
theorem t38974_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,6,0,5,2] [] [] t38974 = true := by
  dsimp only [t38974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70918_ok,t70919_ok,t70920_ok,t70921_ok,t70922_ok]
  decide +kernel
def t38973 : CertTree := (.branch false t70913 [(3,t70914),(5,t70915),(6,t70916),(7,t70917)])
theorem t38973_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,0,0,5,2] [] [] t38973 = true := by
  dsimp only [t38973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70913_ok,t70914_ok,t70915_ok,t70916_ok,t70917_ok]
  decide +kernel
def t38972 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38972_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,7,5,6,2] [] [] t38972 = true := by
  decide +kernel
def t38971 : CertTree := (.conflictDup 4 6 8 10)
theorem t38971_ok : checkTreeNode 11 72 8 [4,0,3,0,1,7,0,5,6,2] [] [] t38971 = true := by
  decide +kernel
def t38970 : CertTree := (.conflictDup 3 5 8 10)
theorem t38970_ok : checkTreeNode 11 72 8 [4,0,3,7,1,0,0,5,6,2] [] [] t38970 = true := by
  decide +kernel
def t38969 : CertTree := (.conflictDup 0 2 7 9)
theorem t38969_ok : checkTreeNode 11 72 8 [4,7,3,0,1,0,0,5,6,2] [] [] t38969 = true := by
  decide +kernel
def t38968 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38968_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,0,5,6,2] [7] [] t38968 = true := by
  decide +kernel
def t38967 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38967_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,6,5,7,2] [] [] t38967 = true := by
  decide +kernel
def t38966 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t38966_ok : checkTreeNode 11 72 8 [4,0,3,0,1,7,6,5,0,2] [] [] t38966 = true := by
  decide +kernel
def t38965 : CertTree := (.conflictDup 2 5 6 8)
theorem t38965_ok : checkTreeNode 11 72 8 [4,0,3,7,1,0,6,5,0,2] [] [] t38965 = true := by
  decide +kernel
def t38964 : CertTree := (.conflictDup 0 2 6 8)
theorem t38964_ok : checkTreeNode 11 72 8 [4,7,3,0,1,0,6,5,0,2] [] [] t38964 = true := by
  decide +kernel
def t38963 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38963_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,6,5,0,2] [7] [] t38963 = true := by
  decide +kernel
def t38962 : CertTree := (.branch false t70908 [(1,t70909),(3,t70910),(6,t70911),(8,t70912)])
theorem t38962_ok : checkTreeNode 11 72 8 [4,0,3,0,1,6,0,5,0,2] [] [] t38962 = true := by
  dsimp only [t38962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70908_ok,t70909_ok,t70910_ok,t70911_ok,t70912_ok]
  decide +kernel
def t38961 : CertTree := (.conflictDup 1 3 8 10)
theorem t38961_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,0,5,7,2] [] [] t38961 = true := by
  decide +kernel
def t38960 : CertTree := (.branch false t70904 [(3,t70905),(5,t70906),(8,t70907)])
theorem t38960_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,7,5,0,2] [] [] t38960 = true := by
  dsimp only [t38960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70904_ok,t70905_ok,t70906_ok,t70907_ok]
  decide +kernel
def t38959 : CertTree := (.advance 4 6 t70903)
theorem t38959_ok : checkTreeNode 11 72 8 [4,6,3,0,1,7,0,5,0,2] [] [] t38959 = true := by
  dsimp only [t38959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70903_ok]
  decide +kernel
def t38958 : CertTree := (.conflictDup 0 2 2 4)
theorem t38958_ok : checkTreeNode 11 72 8 [4,6,3,7,1,0,0,5,0,2] [] [] t38958 = true := by
  decide +kernel
def t38957 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38957_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,0,5,0,2] [7] [] t38957 = true := by
  decide +kernel
def t38956 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t38956_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,5,7,6,2] [] [] t38956 = true := by
  decide +kernel
def t38955 : CertTree := (.conflictDup 4 6 8 10)
theorem t38955_ok : checkTreeNode 11 72 8 [4,0,3,0,1,7,5,0,6,2] [] [] t38955 = true := by
  decide +kernel
def t38954 : CertTree := (.conflictDup 3 5 8 10)
theorem t38954_ok : checkTreeNode 11 72 8 [4,0,3,7,1,0,5,0,6,2] [] [] t38954 = true := by
  decide +kernel
def t38953 : CertTree := (.advance 8 10 t70902)
theorem t38953_ok : checkTreeNode 11 72 8 [4,7,3,0,1,0,5,0,6,2] [] [] t38953 = true := by
  dsimp only [t38953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70902_ok]
  decide +kernel
def t38952 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38952_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,5,0,6,2] [7] [] t38952 = true := by
  decide +kernel
def t38951 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38951_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,5,6,7,2] [] [] t38951 = true := by
  decide +kernel
def t38950 : CertTree := (.dual 13 [(1,p 0x54a4a0524e292614928f1c831a2882),(1,p 0x29290e1882)] [])
theorem t38950_ok : checkTreeNode 11 72 8 [4,0,3,0,1,7,5,6,0,2] [] [] t38950 = true := by
  decide +kernel
def t38949 : CertTree := (.conflictDup 2 5 6 8)
theorem t38949_ok : checkTreeNode 11 72 8 [4,0,3,7,1,0,5,6,0,2] [] [] t38949 = true := by
  decide +kernel
def t38948 : CertTree := (.conflictDup 0 2 6 8)
theorem t38948_ok : checkTreeNode 11 72 8 [4,7,3,0,1,0,5,6,0,2] [] [] t38948 = true := by
  decide +kernel
def t38947 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38947_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,5,6,0,2] [7] [] t38947 = true := by
  decide +kernel
def t38946 : CertTree := (.conflictDup 1 3 8 10)
theorem t38946_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,5,0,7,2] [] [] t38946 = true := by
  decide +kernel
def t38945 : CertTree := (.branch false t70898 [(3,t70899),(5,t70900),(8,t70901)])
theorem t38945_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,5,7,0,2] [] [] t38945 = true := by
  dsimp only [t38945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70898_ok,t70899_ok,t70900_ok,t70901_ok]
  decide +kernel
def t38944 : CertTree := (.conflictDup 0 3 4 7)
theorem t38944_ok : checkTreeNode 11 72 8 [4,6,3,0,1,7,5,0,0,2] [] [] t38944 = true := by
  decide +kernel
def t38943 : CertTree := (.conflictDup 0 2 2 4)
theorem t38943_ok : checkTreeNode 11 72 8 [4,6,3,7,1,0,5,0,0,2] [] [] t38943 = true := by
  decide +kernel
def t38942 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38942_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,5,0,0,2] [7] [] t38942 = true := by
  decide +kernel
def t38941 : CertTree := (.branch false t70893 [(1,t70894),(3,t70895),(6,t70896),(7,t70897)])
theorem t38941_ok : checkTreeNode 11 72 8 [4,0,3,0,1,5,0,0,7,2] [] [] t38941 = true := by
  dsimp only [t38941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70893_ok,t70894_ok,t70895_ok,t70896_ok,t70897_ok]
  decide +kernel
def t38940 : CertTree := (.branch false t70888 [(1,t70889),(3,t70890),(6,t70891),(8,t70892)])
theorem t38940_ok : checkTreeNode 11 72 8 [4,0,3,0,1,5,0,7,0,2] [] [] t38940 = true := by
  dsimp only [t38940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70888_ok,t70889_ok,t70890_ok,t70891_ok,t70892_ok]
  decide +kernel
def t38939 : CertTree := (.dual 13 [(1,p 0xaaa520e290614828f1c831a2882),(1,p 0x1521080e1882)] [])
theorem t38939_ok : checkTreeNode 11 72 8 [4,0,3,0,1,5,7,0,0,2] [] [] t38939 = true := by
  decide +kernel
def t38938 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t38938_ok : checkTreeNode 11 72 8 [4,0,3,7,1,5,0,0,0,2] [] [] t38938 = true := by
  decide +kernel
def t38937 : CertTree := (.branch false t70883 [(3,t70884),(6,t70885),(7,t70886),(8,t70887)])
theorem t38937_ok : checkTreeNode 11 72 8 [4,7,3,0,1,5,0,0,0,2] [] [] t38937 = true := by
  dsimp only [t38937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70883_ok,t70884_ok,t70885_ok,t70886_ok,t70887_ok]
  decide +kernel
def t38936 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t38936_ok : checkTreeNode 11 72 8 [4,0,3,0,1,5,0,0,0,2] [7] [] t38936 = true := by
  decide +kernel
def t38935 : CertTree := (.conflictDup 0 2 8 10)
theorem t38935_ok : checkTreeNode 11 72 8 [4,5,3,0,1,0,0,6,7,2] [] [] t38935 = true := by
  decide +kernel
def t38934 : CertTree := (.advance 1 3 t70882)
theorem t38934_ok : checkTreeNode 11 72 8 [4,5,3,0,1,0,7,6,0,2] [] [] t38934 = true := by
  dsimp only [t38934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70882_ok]
  decide +kernel
def t38933 : CertTree := (.conflictDup 1 3 4 6)
theorem t38933_ok : checkTreeNode 11 72 8 [4,5,3,0,1,7,0,6,0,2] [] [] t38933 = true := by
  decide +kernel
def t38932 : CertTree := (.conflictDup 1 3 3 5)
theorem t38932_ok : checkTreeNode 11 72 8 [4,5,3,7,1,0,0,6,0,2] [] [] t38932 = true := by
  decide +kernel
def t38931 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38931_ok : checkTreeNode 11 72 8 [4,5,3,0,1,0,0,6,0,2] [7] [] t38931 = true := by
  decide +kernel
def t38930 : CertTree := (.conflictDup 0 2 8 10)
theorem t38930_ok : checkTreeNode 11 72 8 [4,5,3,0,1,0,6,0,7,2] [] [] t38930 = true := by
  decide +kernel
def t38929 : CertTree := (.advance 1 3 t70881)
theorem t38929_ok : checkTreeNode 11 72 8 [4,5,3,0,1,0,6,7,0,2] [] [] t38929 = true := by
  dsimp only [t38929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70881_ok]
  decide +kernel
def t38928 : CertTree := (.conflictDup 1 3 4 6)
theorem t38928_ok : checkTreeNode 11 72 8 [4,5,3,0,1,7,6,0,0,2] [] [] t38928 = true := by
  decide +kernel
def t38927 : CertTree := (.conflictDup 1 3 3 5)
theorem t38927_ok : checkTreeNode 11 72 8 [4,5,3,7,1,0,6,0,0,2] [] [] t38927 = true := by
  decide +kernel
def t38926 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38926_ok : checkTreeNode 11 72 8 [4,5,3,0,1,0,6,0,0,2] [7] [] t38926 = true := by
  decide +kernel
def t18746 : CertTree := (.advance 8 10 t38975)
theorem t18746_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,6,5,2] [] [] t18746 = true := by
  dsimp only [t18746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38975_ok]
  decide +kernel
def t18745 : CertTree := (.advance 8 10 t38974)
theorem t18745_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,6,0,5,2] [] [] t18745 = true := by
  dsimp only [t18745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38974_ok]
  decide +kernel
def t18744 : CertTree := (.conflictDup 4 6 8 10)
theorem t18744_ok : checkTreeNode 11 72 7 [4,0,3,0,1,6,0,0,5,2] [] [] t18744 = true := by
  decide +kernel
def t18743 : CertTree := (.conflictDup 3 5 8 10)
theorem t18743_ok : checkTreeNode 11 72 7 [4,0,3,6,1,0,0,0,5,2] [] [] t18743 = true := by
  decide +kernel
def t18742 : CertTree := (.advance 8 10 t38973)
theorem t18742_ok : checkTreeNode 11 72 7 [4,6,3,0,1,0,0,0,5,2] [] [] t18742 = true := by
  dsimp only [t18742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38973_ok]
  decide +kernel
def t18741 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18741_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,0,5,2] [6] [] t18741 = true := by
  decide +kernel
def t18740 : CertTree := (.branch false t38968 [(1,t38969),(3,t38970),(5,t38971),(6,t38972)])
theorem t18740_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,5,6,2] [] [] t18740 = true := by
  dsimp only [t18740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38968_ok,t38969_ok,t38970_ok,t38971_ok,t38972_ok]
  decide +kernel
def t18739 : CertTree := (.branch false t38963 [(1,t38964),(3,t38965),(5,t38966),(8,t38967)])
theorem t18739_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,6,5,0,2] [] [] t18739 = true := by
  dsimp only [t18739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38963_ok,t38964_ok,t38965_ok,t38966_ok,t38967_ok]
  decide +kernel
def t18738 : CertTree := (.advance 4 6 t38962)
theorem t18738_ok : checkTreeNode 11 72 7 [4,0,3,0,1,6,0,5,0,2] [] [] t18738 = true := by
  dsimp only [t18738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38962_ok]
  decide +kernel
def t18737 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18737_ok : checkTreeNode 11 72 7 [4,0,3,6,1,0,0,5,0,2] [] [] t18737 = true := by
  decide +kernel
def t18736 : CertTree := (.branch false t38957 [(3,t38958),(5,t38959),(6,t38960),(8,t38961)])
theorem t18736_ok : checkTreeNode 11 72 7 [4,6,3,0,1,0,0,5,0,2] [] [] t18736 = true := by
  dsimp only [t18736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38957_ok,t38958_ok,t38959_ok,t38960_ok,t38961_ok]
  decide +kernel
def t18735 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18735_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,0,5,0,2] [6] [] t18735 = true := by
  decide +kernel
def t18734 : CertTree := (.branch false t38952 [(1,t38953),(3,t38954),(5,t38955),(7,t38956)])
theorem t18734_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,5,0,6,2] [] [] t18734 = true := by
  dsimp only [t18734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38952_ok,t38953_ok,t38954_ok,t38955_ok,t38956_ok]
  decide +kernel
def t18733 : CertTree := (.branch false t38947 [(1,t38948),(3,t38949),(5,t38950),(8,t38951)])
theorem t18733_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,5,6,0,2] [] [] t18733 = true := by
  dsimp only [t18733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38947_ok,t38948_ok,t38949_ok,t38950_ok,t38951_ok]
  decide +kernel
def t18732 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18732_ok : checkTreeNode 11 72 7 [4,0,3,0,1,6,5,0,0,2] [] [] t18732 = true := by
  decide +kernel
def t18731 : CertTree := (.dual 16 [(1,p 0xaaa520e448314398818c3162882),(1,p 0xaaa520e3c7314398818c3162882),(1,p 0xaa2420e)] [])
theorem t18731_ok : checkTreeNode 11 72 7 [4,0,3,6,1,0,5,0,0,2] [] [] t18731 = true := by
  decide +kernel
def t18730 : CertTree := (.branch false t38942 [(3,t38943),(5,t38944),(7,t38945),(8,t38946)])
theorem t18730_ok : checkTreeNode 11 72 7 [4,6,3,0,1,0,5,0,0,2] [] [] t18730 = true := by
  dsimp only [t18730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38942_ok,t38943_ok,t38944_ok,t38945_ok,t38946_ok]
  decide +kernel
def t18729 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18729_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,5,0,0,2] [6] [] t18729 = true := by
  decide +kernel
def t18728 : CertTree := (.branch false t38936 [(1,t38937),(3,t38938),(6,t38939),(7,t38940),(8,t38941)])
theorem t18728_ok : checkTreeNode 11 72 7 [4,0,3,0,1,5,0,0,0,2] [] [] t18728 = true := by
  dsimp only [t18728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38936_ok,t38937_ok,t38938_ok,t38939_ok,t38940_ok,t38941_ok]
  decide +kernel
def t18727 : CertTree := (.conflictDup 1 3 8 10)
theorem t18727_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,0,0,6,2] [] [] t18727 = true := by
  decide +kernel
def t18726 : CertTree := (.branch false t38931 [(3,t38932),(5,t38933),(6,t38934),(8,t38935)])
theorem t18726_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,0,6,0,2] [] [] t18726 = true := by
  dsimp only [t18726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38931_ok,t38932_ok,t38933_ok,t38934_ok,t38935_ok]
  decide +kernel
def t18725 : CertTree := (.branch false t38926 [(3,t38927),(5,t38928),(7,t38929),(8,t38930)])
theorem t18725_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,6,0,0,2] [] [] t18725 = true := by
  dsimp only [t18725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38926_ok,t38927_ok,t38928_ok,t38929_ok,t38930_ok]
  decide +kernel
def t18724 : CertTree := (.dual 11 [(1,p 0xaaa990730839468c41862082902),(3,p 0xaa239ce),(1,p 0x2239ce)] [])
theorem t18724_ok : checkTreeNode 11 72 7 [4,5,3,0,1,6,0,0,0,2] [] [] t18724 = true := by
  decide +kernel
def t18723 : CertTree := (.conflictDup 0 2 2 4)
theorem t18723_ok : checkTreeNode 11 72 7 [4,5,3,6,1,0,0,0,0,2] [] [] t18723 = true := by
  decide +kernel
def t18722 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t18722_ok : checkTreeNode 11 72 7 [4,5,3,0,1,0,0,0,0,2] [6] [] t18722 = true := by
  decide +kernel
def t6821 : CertTree := (.branch false t18741 [(1,t18742),(3,t18743),(5,t18744),(6,t18745),(7,t18746)])
theorem t6821_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,0,5,2] [] [] t6821 = true := by
  dsimp only [t6821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18741_ok,t18742_ok,t18743_ok,t18744_ok,t18745_ok,t18746_ok]
  decide +kernel
def t6820 : CertTree := (.branch false t18735 [(1,t18736),(3,t18737),(5,t18738),(6,t18739),(8,t18740)])
theorem t6820_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,5,0,2] [] [] t6820 = true := by
  dsimp only [t6820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18735_ok,t18736_ok,t18737_ok,t18738_ok,t18739_ok,t18740_ok]
  decide +kernel
def t6819 : CertTree := (.branch false t18729 [(1,t18730),(3,t18731),(5,t18732),(7,t18733),(8,t18734)])
theorem t6819_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,5,0,0,2] [] [] t6819 = true := by
  dsimp only [t6819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18729_ok,t18730_ok,t18731_ok,t18732_ok,t18733_ok,t18734_ok]
  decide +kernel
def t6818 : CertTree := (.advance 4 6 t18728)
theorem t6818_ok : checkTreeNode 11 72 6 [4,0,3,0,1,5,0,0,0,2] [] [] t6818 = true := by
  dsimp only [t6818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18728_ok]
  decide +kernel
def t6817 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t6817_ok : checkTreeNode 11 72 6 [4,0,3,5,1,0,0,0,0,2] [] [] t6817 = true := by
  decide +kernel
def t6816 : CertTree := (.branch false t18722 [(3,t18723),(5,t18724),(6,t18725),(7,t18726),(8,t18727)])
theorem t6816_ok : checkTreeNode 11 72 6 [4,5,3,0,1,0,0,0,0,2] [] [] t6816 = true := by
  dsimp only [t6816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18722_ok,t18723_ok,t18724_ok,t18725_ok,t18726_ok,t18727_ok]
  decide +kernel
def t6815 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6815_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,0,0,0,2] [5] [] t6815 = true := by
  decide +kernel
def t1942 : CertTree := (.branch false t6815 [(1,t6816),(3,t6817),(5,t6818),(6,t6819),(7,t6820),(8,t6821)])
theorem t1942_ok : checkTreeNode 11 72 5 [4,0,3,0,1,0,0,0,0,2] [] [] t1942 = true := by
  dsimp only [t1942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6815_ok,t6816_ok,t6817_ok,t6818_ok,t6819_ok,t6820_ok,t6821_ok]
  decide +kernel
end Pure11L72
