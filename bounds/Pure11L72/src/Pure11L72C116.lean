import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230385 : CertTree := (.conflictDup 2 6 7 9)
theorem t230385_ok : checkTreeNode 11 72 19 [1,12,7,10,4,2,9,18,5,3] [] [] t230385 = true := by
  decide +kernel
def t230384 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230384_ok : checkTreeNode 11 72 19 [1,12,7,10,4,2,9,0,5,3] [18] [] t230384 = true := by
  decide +kernel
def t229924 : CertTree := (.branch false t230384 [(7,t230385)])
theorem t229924_ok : checkTreeNode 11 72 18 [1,12,7,10,4,2,9,0,5,3] [] [] t229924 = true := by
  dsimp only [t229924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230384_ok,t230385_ok]
  decide +kernel
def t228724 : CertTree := (.conflictDup 2 5 6 9)
theorem t228724_ok : checkTreeNode 11 72 17 [1,9,11,13,4,2,16,7,5,3] [14] [] t228724 = true := by
  decide +kernel
def t228723 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228723_ok : checkTreeNode 11 72 17 [1,9,11,13,4,2,0,7,5,3] [16,14] [] t228723 = true := by
  decide +kernel
def t228722 : CertTree := (.advance 2 4 t229924)
theorem t228722_ok : checkTreeNode 11 72 17 [1,12,7,10,4,2,9,0,5,3] [] [] t228722 = true := by
  dsimp only [t228722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229924_ok]
  decide +kernel
def t228721 : CertTree := (.conflictDup 2 6 7 10)
theorem t228721_ok : checkTreeNode 11 72 17 [1,7,5,16,4,2,9,10,14,3] [] [] t228721 = true := by
  decide +kernel
def t228720 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228720_ok : checkTreeNode 11 72 17 [1,7,5,0,4,2,9,10,14,3] [16] [] t228720 = true := by
  decide +kernel
def t226263 : CertTree := (.branch false t228723 [(6,t228724)])
theorem t226263_ok : checkTreeNode 11 72 16 [1,9,11,13,4,2,0,7,5,3] [14] [] t226263 = true := by
  dsimp only [t226263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228723_ok,t228724_ok]
  decide +kernel
def t226262 : CertTree := (.advance 3 6 t228722)
theorem t226262_ok : checkTreeNode 11 72 16 [1,12,7,10,4,2,9,0,5,3] [] [] t226262 = true := by
  dsimp only [t226262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228722_ok]
  decide +kernel
def t226261 : CertTree := (.branch false t228720 [(3,t228721)])
theorem t226261_ok : checkTreeNode 11 72 16 [1,7,5,0,4,2,9,10,14,3] [] [] t226261 = true := by
  dsimp only [t226261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228720_ok,t228721_ok]
  decide +kernel
def t221311 : CertTree := (.conflictDup 0 3 6 8)
theorem t221311_ok : checkTreeNode 11 72 15 [1,9,11,13,4,2,14,7,5,3] [] [] t221311 = true := by
  decide +kernel
def t221310 : CertTree := (.advance 7 10 t226263)
theorem t221310_ok : checkTreeNode 11 72 15 [1,9,11,13,4,2,0,7,5,3] [14] [] t221310 = true := by
  dsimp only [t221310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226263_ok]
  decide +kernel
def t221309 : CertTree := (.advance 4 7 t226262)
theorem t221309_ok : checkTreeNode 11 72 15 [1,12,7,10,4,2,9,0,5,3] [] [] t221309 = true := by
  dsimp only [t221309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226262_ok]
  decide +kernel
def t221308 : CertTree := (.advance 4 7 t226261)
theorem t221308_ok : checkTreeNode 11 72 15 [1,7,5,0,4,2,9,10,14,3] [] [] t221308 = true := by
  dsimp only [t221308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226261_ok]
  decide +kernel
def t221307 : CertTree := (.conflictDup 2 4 6 8)
theorem t221307_ok : checkTreeNode 11 72 15 [1,7,5,14,4,2,9,10,0,3] [] [] t221307 = true := by
  decide +kernel
def t221306 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221306_ok : checkTreeNode 11 72 15 [1,7,5,0,4,2,9,10,0,3] [14] [] t221306 = true := by
  decide +kernel
def t209926 : CertTree := (.conflictDup 5 7 7 10)
theorem t209926_ok : checkTreeNode 11 72 14 [1,10,9,0,4,2,13,7,5,3] [] [] t209926 = true := by
  decide +kernel
def t209925 : CertTree := (.conflictDup 1 3 3 6)
theorem t209925_ok : checkTreeNode 11 72 14 [1,10,9,13,4,2,0,7,5,3] [] [] t209925 = true := by
  decide +kernel
def t209924 : CertTree := (.dual 9997 [(571,p 0xa94730a39478c41862083102),(858,p 0x78e73073943108)] [])
theorem t209924_ok : checkTreeNode 11 72 14 [1,10,9,0,4,2,0,7,5,3] [13] [] t209924 = true := by
  decide +kernel
def t209923 : CertTree := (.conflictDup 5 7 7 10)
theorem t209923_ok : checkTreeNode 11 72 14 [1,9,11,0,4,2,13,7,5,3] [] [] t209923 = true := by
  decide +kernel
def t209922 : CertTree := (.branch false t221310 [(6,t221311)])
theorem t209922_ok : checkTreeNode 11 72 14 [1,9,11,13,4,2,0,7,5,3] [] [] t209922 = true := by
  dsimp only [t209922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221310_ok,t221311_ok]
  decide +kernel
def t209921 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t209921_ok : checkTreeNode 11 72 14 [1,9,11,0,4,2,0,7,5,3] [13] [] t209921 = true := by
  decide +kernel
def t209920 : CertTree := (.advance 3 5 t221309)
theorem t209920_ok : checkTreeNode 11 72 14 [1,12,7,10,4,2,9,0,5,3] [] [] t209920 = true := by
  dsimp only [t209920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221309_ok]
  decide +kernel
def t209919 : CertTree := (.conflictDup 5 7 7 10)
theorem t209919_ok : checkTreeNode 11 72 14 [1,8,11,0,4,2,13,5,7,3] [] [] t209919 = true := by
  decide +kernel
def t209918 : CertTree := (.conflictDup 1 3 3 6)
theorem t209918_ok : checkTreeNode 11 72 14 [1,8,11,13,4,2,0,5,7,3] [] [] t209918 = true := by
  decide +kernel
def t209917 : CertTree := (.dual 9997 [(571,p 0xa94730a39478c41862083102),(858,p 0x78e73073943108)] [])
theorem t209917_ok : checkTreeNode 11 72 14 [1,8,11,0,4,2,0,5,7,3] [13] [] t209917 = true := by
  decide +kernel
def t209916 : CertTree := (.branch false t221306 [(3,t221307),(8,t221308)])
theorem t209916_ok : checkTreeNode 11 72 14 [1,7,5,0,4,2,9,10,0,3] [] [] t209916 = true := by
  dsimp only [t209916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221306_ok,t221307_ok,t221308_ok]
  decide +kernel
def t187821 : CertTree := (.branch false t209924 [(3,t209925),(6,t209926)])
theorem t187821_ok : checkTreeNode 11 72 13 [1,10,9,0,4,2,0,7,5,3] [] [] t187821 = true := by
  dsimp only [t187821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209924_ok,t209925_ok,t209926_ok]
  decide +kernel
def t187820 : CertTree := (.branch false t209921 [(3,t209922),(6,t209923)])
theorem t187820_ok : checkTreeNode 11 72 13 [1,9,11,0,4,2,0,7,5,3] [] [] t187820 = true := by
  dsimp only [t187820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209921_ok,t209922_ok,t209923_ok]
  decide +kernel
def t187819 : CertTree := (.conflictDup 4 7 7 10)
theorem t187819_ok : checkTreeNode 11 72 13 [1,0,9,7,4,2,12,10,5,3] [] [] t187819 = true := by
  decide +kernel
def t187818 : CertTree := (.conflictDup 0 2 3 6)
theorem t187818_ok : checkTreeNode 11 72 13 [1,12,9,7,4,2,0,10,5,3] [] [] t187818 = true := by
  decide +kernel
def t187817 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t187817_ok : checkTreeNode 11 72 13 [1,0,9,7,4,2,0,10,5,3] [12] [] t187817 = true := by
  decide +kernel
def t187816 : CertTree := (.conflictDup 2 4 7 9)
theorem t187816_ok : checkTreeNode 11 72 13 [1,0,7,10,4,2,9,12,5,3] [] [] t187816 = true := by
  decide +kernel
def t187815 : CertTree := (.advance 0 2 t209920)
theorem t187815_ok : checkTreeNode 11 72 13 [1,12,7,10,4,2,9,0,5,3] [] [] t187815 = true := by
  dsimp only [t187815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209920_ok]
  decide +kernel
def t187814 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187814_ok : checkTreeNode 11 72 13 [1,0,7,10,4,2,9,0,5,3] [12] [] t187814 = true := by
  decide +kernel
def t187813 : CertTree := (.branch false t209917 [(3,t209918),(6,t209919)])
theorem t187813_ok : checkTreeNode 11 72 13 [1,8,11,0,4,2,0,5,7,3] [] [] t187813 = true := by
  dsimp only [t187813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209917_ok,t209918_ok,t209919_ok]
  decide +kernel
def t187812 : CertTree := (.conflictDup 4 7 7 9)
theorem t187812_ok : checkTreeNode 11 72 13 [1,8,5,0,4,2,12,11,7,3] [] [] t187812 = true := by
  decide +kernel
def t187811 : CertTree := (.conflictDup 2 5 7 10)
theorem t187811_ok : checkTreeNode 11 72 13 [1,8,5,12,4,2,0,11,7,3] [] [] t187811 = true := by
  decide +kernel
def t187810 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t187810_ok : checkTreeNode 11 72 13 [1,8,5,0,4,2,0,11,7,3] [12] [] t187810 = true := by
  decide +kernel
def t187809 : CertTree := (.advance 0 3 t209916)
theorem t187809_ok : checkTreeNode 11 72 13 [1,7,5,0,4,2,9,10,0,3] [] [] t187809 = true := by
  dsimp only [t187809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209916_ok]
  decide +kernel
def t156978 : CertTree := (.conflictDup 2 5 6 9)
theorem t156978_ok : checkTreeNode 11 72 12 [1,0,9,10,4,2,11,7,5,3] [] [] t156978 = true := by
  decide +kernel
def t156977 : CertTree := (.conflictDup 0 2 7 9)
theorem t156977_ok : checkTreeNode 11 72 12 [1,11,9,10,4,2,0,7,5,3] [] [] t156977 = true := by
  decide +kernel
def t156976 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t156976_ok : checkTreeNode 11 72 12 [1,0,9,10,4,2,0,7,5,3] [11] [] t156976 = true := by
  decide +kernel
def t156975 : CertTree := (.advance 7 9 t187821)
theorem t156975_ok : checkTreeNode 11 72 12 [1,10,9,0,4,2,0,7,5,3] [] [] t156975 = true := by
  dsimp only [t156975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187821_ok]
  decide +kernel
def t156974 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t156974_ok : checkTreeNode 11 72 12 [1,9,0,0,4,2,11,7,5,3] [] [] t156974 = true := by
  decide +kernel
def t156973 : CertTree := (.conflictDup 3 5 7 10)
theorem t156973_ok : checkTreeNode 11 72 12 [1,9,0,11,4,2,0,7,5,3] [] [] t156973 = true := by
  decide +kernel
def t156972 : CertTree := (.advance 7 9 t187820)
theorem t156972_ok : checkTreeNode 11 72 12 [1,9,11,0,4,2,0,7,5,3] [] [] t156972 = true := by
  dsimp only [t156972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187820_ok]
  decide +kernel
def t156971 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t156971_ok : checkTreeNode 11 72 12 [1,9,0,0,4,2,0,7,5,3] [11] [] t156971 = true := by
  decide +kernel
def t156970 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t156970_ok : checkTreeNode 11 72 12 [1,0,10,0,4,2,7,11,5,3] [] [] t156970 = true := by
  decide +kernel
def t156969 : CertTree := (.dual 5003 [(278,p 0xa94838a418520a25041a3082),(1111,p 0x21080a1082)] [])
theorem t156969_ok : checkTreeNode 11 72 12 [1,0,10,11,4,2,7,0,5,3] [] [] t156969 = true := by
  decide +kernel
def t156968 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t156968_ok : checkTreeNode 11 72 12 [1,11,10,0,4,2,7,0,5,3] [] [] t156968 = true := by
  decide +kernel
def t156967 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t156967_ok : checkTreeNode 11 72 12 [1,0,10,0,4,2,7,0,5,3] [11] [] t156967 = true := by
  decide +kernel
def t156966 : CertTree := (.branch false t187817 [(1,t187818),(6,t187819)])
theorem t156966_ok : checkTreeNode 11 72 12 [1,0,9,7,4,2,0,10,5,3] [] [] t156966 = true := by
  dsimp only [t156966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187817_ok,t187818_ok,t187819_ok]
  decide +kernel
def t156965 : CertTree := (.conflictDup 3 6 7 10)
theorem t156965_ok : checkTreeNode 11 72 12 [1,0,7,11,4,2,10,9,5,3] [] [] t156965 = true := by
  decide +kernel
def t156964 : CertTree := (.conflictDup 0 3 6 8)
theorem t156964_ok : checkTreeNode 11 72 12 [1,11,7,0,4,2,10,9,5,3] [] [] t156964 = true := by
  decide +kernel
def t156963 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t156963_ok : checkTreeNode 11 72 12 [1,0,7,0,4,2,10,9,5,3] [11] [] t156963 = true := by
  decide +kernel
def t156962 : CertTree := (.branch false t187814 [(1,t187815),(7,t187816)])
theorem t156962_ok : checkTreeNode 11 72 12 [1,0,7,10,4,2,9,0,5,3] [] [] t156962 = true := by
  dsimp only [t156962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187814_ok,t187815_ok,t187816_ok]
  decide +kernel
def t156961 : CertTree := (.conflictDup 1 3 7 9)
theorem t156961_ok : checkTreeNode 11 72 12 [1,9,7,0,4,2,0,11,5,3] [] [] t156961 = true := by
  decide +kernel
def t156960 : CertTree := (.conflictDup 0 3 4 7)
theorem t156960_ok : checkTreeNode 11 72 12 [1,9,7,0,4,2,11,0,5,3] [] [] t156960 = true := by
  decide +kernel
def t156959 : CertTree := (.conflictDup 0 3 3 6)
theorem t156959_ok : checkTreeNode 11 72 12 [1,9,7,11,4,2,0,0,5,3] [] [] t156959 = true := by
  decide +kernel
def t156958 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t156958_ok : checkTreeNode 11 72 12 [1,9,7,0,4,2,0,0,5,3] [11] [] t156958 = true := by
  decide +kernel
def t156957 : CertTree := (.dual 9999 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2)] [])
theorem t156957_ok : checkTreeNode 11 72 12 [1,8,0,0,4,2,11,5,7,3] [] [] t156957 = true := by
  decide +kernel
def t156956 : CertTree := (.conflictDup 3 5 7 10)
theorem t156956_ok : checkTreeNode 11 72 12 [1,8,0,11,4,2,0,5,7,3] [] [] t156956 = true := by
  decide +kernel
def t156955 : CertTree := (.advance 7 9 t187813)
theorem t156955_ok : checkTreeNode 11 72 12 [1,8,11,0,4,2,0,5,7,3] [] [] t156955 = true := by
  dsimp only [t156955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187813_ok]
  decide +kernel
def t156954 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t156954_ok : checkTreeNode 11 72 12 [1,8,0,0,4,2,0,5,7,3] [11] [] t156954 = true := by
  decide +kernel
def t156953 : CertTree := (.conflictDup 2 4 7 10)
theorem t156953_ok : checkTreeNode 11 72 12 [1,7,10,9,4,2,0,5,11,3] [] [] t156953 = true := by
  decide +kernel
def t156952 : CertTree := (.conflictDup 0 3 5 8)
theorem t156952_ok : checkTreeNode 11 72 12 [1,7,10,9,4,2,11,5,0,3] [] [] t156952 = true := by
  decide +kernel
def t156951 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t156951_ok : checkTreeNode 11 72 12 [1,7,10,9,4,2,0,5,0,3] [11] [] t156951 = true := by
  decide +kernel
def t156950 : CertTree := (.conflictDup 5 7 8 10)
theorem t156950_ok : checkTreeNode 11 72 12 [1,7,9,0,4,2,11,5,10,3] [] [] t156950 = true := by
  decide +kernel
def t156949 : CertTree := (.conflictDup 3 5 7 9)
theorem t156949_ok : checkTreeNode 11 72 12 [1,7,9,11,4,2,0,5,10,3] [] [] t156949 = true := by
  decide +kernel
def t156948 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t156948_ok : checkTreeNode 11 72 12 [1,7,9,0,4,2,0,5,10,3] [11] [] t156948 = true := by
  decide +kernel
def t156947 : CertTree := (.branch false t187810 [(3,t187811),(6,t187812)])
theorem t156947_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,0,11,7,3] [] [] t156947 = true := by
  dsimp only [t156947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187810_ok,t187811_ok,t187812_ok]
  decide +kernel
def t156946 : CertTree := (.conflictDup 1 3 5 7)
theorem t156946_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,11,0,7,3] [] [] t156946 = true := by
  decide +kernel
def t156945 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t156945_ok : checkTreeNode 11 72 12 [1,8,5,11,4,2,0,0,7,3] [] [] t156945 = true := by
  decide +kernel
def t156944 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156944_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,0,0,7,3] [11] [] t156944 = true := by
  decide +kernel
def t156943 : CertTree := (.conflictDup 0 3 8 10)
theorem t156943_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,10,7,11,3] [] [] t156943 = true := by
  decide +kernel
def t156942 : CertTree := (.conflictDup 3 6 6 8)
theorem t156942_ok : checkTreeNode 11 72 12 [1,8,5,11,4,2,10,7,0,3] [] [] t156942 = true := by
  decide +kernel
def t156941 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t156941_ok : checkTreeNode 11 72 12 [1,8,5,0,4,2,10,7,0,3] [11] [] t156941 = true := by
  decide +kernel
def t156940 : CertTree := (.advance 1 3 t187809)
theorem t156940_ok : checkTreeNode 11 72 12 [1,7,5,0,4,2,9,10,0,3] [] [] t156940 = true := by
  dsimp only [t156940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187809_ok]
  decide +kernel
def t119913 : CertTree := (.conflictDup 5 7 7 9)
theorem t119913_ok : checkTreeNode 11 72 11 [1,0,9,0,4,2,10,7,5,3] [] [] t119913 = true := by
  decide +kernel
def t119912 : CertTree := (.branch false t156976 [(1,t156977),(6,t156978)])
theorem t119912_ok : checkTreeNode 11 72 11 [1,0,9,10,4,2,0,7,5,3] [] [] t119912 = true := by
  dsimp only [t119912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156976_ok,t156977_ok,t156978_ok]
  decide +kernel
def t119911 : CertTree := (.advance 0 2 t156975)
theorem t119911_ok : checkTreeNode 11 72 11 [1,10,9,0,4,2,0,7,5,3] [] [] t119911 = true := by
  dsimp only [t119911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156975_ok]
  decide +kernel
def t119910 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t119910_ok : checkTreeNode 11 72 11 [1,0,9,0,4,2,0,7,5,3] [10] [] t119910 = true := by
  decide +kernel
def t119909 : CertTree := (.branch false t156971 [(2,t156972),(3,t156973),(6,t156974)])
theorem t119909_ok : checkTreeNode 11 72 11 [1,9,0,0,4,2,0,7,5,3] [] [] t119909 = true := by
  dsimp only [t119909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156971_ok,t156972_ok,t156973_ok,t156974_ok]
  decide +kernel
def t119908 : CertTree := (.dual 8 [(1,p 0x1a5922082),(1,p 0x1238a1082)] [])
theorem t119908_ok : checkTreeNode 11 72 11 [1,0,0,0,4,2,7,10,5,3] [] [] t119908 = true := by
  decide +kernel
def t119907 : CertTree := (.dual 16 [(1,p 0x2a520e290614828841079a3082),(3,p 0x842038a1082)] [])
theorem t119907_ok : checkTreeNode 11 72 11 [1,0,0,10,4,2,7,0,5,3] [] [] t119907 = true := by
  decide +kernel
def t119906 : CertTree := (.branch false t156967 [(1,t156968),(3,t156969),(7,t156970)])
theorem t119906_ok : checkTreeNode 11 72 11 [1,0,10,0,4,2,7,0,5,3] [] [] t119906 = true := by
  dsimp only [t119906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156967_ok,t156968_ok,t156969_ok,t156970_ok]
  decide +kernel
def t119905 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t119905_ok : checkTreeNode 11 72 11 [1,10,0,0,4,2,7,0,5,3] [] [] t119905 = true := by
  decide +kernel
def t119904 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t119904_ok : checkTreeNode 11 72 11 [1,0,0,0,4,2,7,0,5,3] [10] [] t119904 = true := by
  decide +kernel
def t119903 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t119903_ok : checkTreeNode 11 72 11 [1,0,0,7,4,2,10,9,5,3] [] [] t119903 = true := by
  decide +kernel
def t119902 : CertTree := (.conflictDup 2 4 7 10)
theorem t119902_ok : checkTreeNode 11 72 11 [1,0,10,7,4,2,0,9,5,3] [] [] t119902 = true := by
  decide +kernel
def t119901 : CertTree := (.conflictDup 0 2 3 5)
theorem t119901_ok : checkTreeNode 11 72 11 [1,10,0,7,4,2,0,9,5,3] [] [] t119901 = true := by
  decide +kernel
def t119900 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t119900_ok : checkTreeNode 11 72 11 [1,0,0,7,4,2,0,9,5,3] [10] [] t119900 = true := by
  decide +kernel
def t119899 : CertTree := (.advance 3 5 t156966)
theorem t119899_ok : checkTreeNode 11 72 11 [1,0,9,7,4,2,0,10,5,3] [] [] t119899 = true := by
  dsimp only [t119899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156966_ok]
  decide +kernel
def t119898 : CertTree := (.conflictDup 2 4 4 7)
theorem t119898_ok : checkTreeNode 11 72 11 [1,0,9,7,4,2,10,0,5,3] [] [] t119898 = true := by
  decide +kernel
def t119897 : CertTree := (.conflictDup 0 2 3 5)
theorem t119897_ok : checkTreeNode 11 72 11 [1,10,9,7,4,2,0,0,5,3] [] [] t119897 = true := by
  decide +kernel
def t119896 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t119896_ok : checkTreeNode 11 72 11 [1,0,9,7,4,2,0,0,5,3] [10] [] t119896 = true := by
  decide +kernel
def t119895 : CertTree := (.branch false t156963 [(1,t156964),(3,t156965)])
theorem t119895_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,10,9,5,3] [] [] t119895 = true := by
  dsimp only [t119895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156963_ok,t156964_ok,t156965_ok]
  decide +kernel
def t119894 : CertTree := (.conflictDup 2 4 7 10)
theorem t119894_ok : checkTreeNode 11 72 11 [1,0,7,10,4,2,0,9,5,3] [] [] t119894 = true := by
  decide +kernel
def t119893 : CertTree := (.conflictDup 1 3 7 10)
theorem t119893_ok : checkTreeNode 11 72 11 [1,10,7,0,4,2,0,9,5,3] [] [] t119893 = true := by
  decide +kernel
def t119892 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t119892_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,0,9,5,3] [10] [] t119892 = true := by
  decide +kernel
def t119891 : CertTree := (.conflictDup 4 7 7 9)
theorem t119891_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,9,10,5,3] [] [] t119891 = true := by
  decide +kernel
def t119890 : CertTree := (.advance 5 7 t156962)
theorem t119890_ok : checkTreeNode 11 72 11 [1,0,7,10,4,2,9,0,5,3] [] [] t119890 = true := by
  dsimp only [t119890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156962_ok]
  decide +kernel
def t119889 : CertTree := (.conflictDup 0 2 5 7)
theorem t119889_ok : checkTreeNode 11 72 11 [1,10,7,0,4,2,9,0,5,3] [] [] t119889 = true := by
  decide +kernel
def t119888 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t119888_ok : checkTreeNode 11 72 11 [1,0,7,0,4,2,9,0,5,3] [10] [] t119888 = true := by
  decide +kernel
def t119887 : CertTree := (.conflictDup 3 6 7 9)
theorem t119887_ok : checkTreeNode 11 72 11 [1,0,7,9,4,2,0,10,5,3] [] [] t119887 = true := by
  decide +kernel
def t119886 : CertTree := (.conflictDup 2 4 4 7)
theorem t119886_ok : checkTreeNode 11 72 11 [1,0,7,9,4,2,10,0,5,3] [] [] t119886 = true := by
  decide +kernel
def t119885 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t119885_ok : checkTreeNode 11 72 11 [1,10,7,9,4,2,0,0,5,3] [] [] t119885 = true := by
  decide +kernel
def t119884 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t119884_ok : checkTreeNode 11 72 11 [1,0,7,9,4,2,0,0,5,3] [10] [] t119884 = true := by
  decide +kernel
def t119883 : CertTree := (.branch false t156958 [(3,t156959),(6,t156960),(7,t156961)])
theorem t119883_ok : checkTreeNode 11 72 11 [1,9,7,0,4,2,0,0,5,3] [] [] t119883 = true := by
  dsimp only [t119883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156958_ok,t156959_ok,t156960_ok,t156961_ok]
  decide +kernel
def t119882 : CertTree := (.branch false t156954 [(2,t156955),(3,t156956),(6,t156957)])
theorem t119882_ok : checkTreeNode 11 72 11 [1,8,0,0,4,2,0,5,7,3] [] [] t119882 = true := by
  dsimp only [t119882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156954_ok,t156955_ok,t156956_ok,t156957_ok]
  decide +kernel
def t119881 : CertTree := (.conflictDup 5 7 8 10)
theorem t119881_ok : checkTreeNode 11 72 11 [1,0,8,7,4,2,10,5,9,3] [] [] t119881 = true := by
  decide +kernel
def t119880 : CertTree := (.conflictDup 0 2 3 5)
theorem t119880_ok : checkTreeNode 11 72 11 [1,10,8,7,4,2,0,5,9,3] [] [] t119880 = true := by
  decide +kernel
def t119879 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t119879_ok : checkTreeNode 11 72 11 [1,0,8,7,4,2,0,5,9,3] [10] [] t119879 = true := by
  decide +kernel
def t119878 : CertTree := (.conflictDup 3 6 8 10)
theorem t119878_ok : checkTreeNode 11 72 11 [1,8,0,7,4,2,0,5,10,3] [] [] t119878 = true := by
  decide +kernel
def t119877 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t119877_ok : checkTreeNode 11 72 11 [1,8,0,7,4,2,10,5,0,3] [] [] t119877 = true := by
  decide +kernel
def t119876 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t119876_ok : checkTreeNode 11 72 11 [1,8,10,7,4,2,0,5,0,3] [] [] t119876 = true := by
  decide +kernel
def t119875 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t119875_ok : checkTreeNode 11 72 11 [1,8,0,7,4,2,0,5,0,3] [10] [] t119875 = true := by
  decide +kernel
def t119874 : CertTree := (.conflictDup 1 3 7 9)
theorem t119874_ok : checkTreeNode 11 72 11 [1,8,7,0,4,2,0,5,10,3] [] [] t119874 = true := by
  decide +kernel
def t119873 : CertTree := (.conflictDup 1 3 6 8)
theorem t119873_ok : checkTreeNode 11 72 11 [1,8,7,0,4,2,10,5,0,3] [] [] t119873 = true := by
  decide +kernel
def t119872 : CertTree := (.conflictDup 0 3 3 6)
theorem t119872_ok : checkTreeNode 11 72 11 [1,8,7,10,4,2,0,5,0,3] [] [] t119872 = true := by
  decide +kernel
def t119871 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t119871_ok : checkTreeNode 11 72 11 [1,8,7,0,4,2,0,5,0,3] [10] [] t119871 = true := by
  decide +kernel
def t119870 : CertTree := (.conflictDup 5 7 8 10)
theorem t119870_ok : checkTreeNode 11 72 11 [1,7,0,0,4,2,10,5,9,3] [] [] t119870 = true := by
  decide +kernel
def t119869 : CertTree := (.conflictDup 3 5 7 9)
theorem t119869_ok : checkTreeNode 11 72 11 [1,7,0,10,4,2,0,5,9,3] [] [] t119869 = true := by
  decide +kernel
def t119868 : CertTree := (.conflictDup 1 3 7 10)
theorem t119868_ok : checkTreeNode 11 72 11 [1,7,10,0,4,2,0,5,9,3] [] [] t119868 = true := by
  decide +kernel
def t119867 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t119867_ok : checkTreeNode 11 72 11 [1,7,0,0,4,2,0,5,9,3] [10] [] t119867 = true := by
  decide +kernel
def t119866 : CertTree := (.conflictDup 3 5 8 10)
theorem t119866_ok : checkTreeNode 11 72 11 [1,7,0,9,4,2,0,5,10,3] [] [] t119866 = true := by
  decide +kernel
def t119865 : CertTree := (.conflictDup 3 6 6 8)
theorem t119865_ok : checkTreeNode 11 72 11 [1,7,0,9,4,2,10,5,0,3] [] [] t119865 = true := by
  decide +kernel
def t119864 : CertTree := (.branch false t156951 [(6,t156952),(8,t156953)])
theorem t119864_ok : checkTreeNode 11 72 11 [1,7,10,9,4,2,0,5,0,3] [] [] t119864 = true := by
  dsimp only [t119864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156951_ok,t156952_ok,t156953_ok]
  decide +kernel
def t119863 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t119863_ok : checkTreeNode 11 72 11 [1,7,0,9,4,2,0,5,0,3] [10] [] t119863 = true := by
  decide +kernel
def t119862 : CertTree := (.branch false t156948 [(3,t156949),(6,t156950)])
theorem t119862_ok : checkTreeNode 11 72 11 [1,7,9,0,4,2,0,5,10,3] [] [] t119862 = true := by
  dsimp only [t119862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156948_ok,t156949_ok,t156950_ok]
  decide +kernel
def t119861 : CertTree := (.conflictDup 0 3 5 8)
theorem t119861_ok : checkTreeNode 11 72 11 [1,7,9,0,4,2,10,5,0,3] [] [] t119861 = true := by
  decide +kernel
def t119860 : CertTree := (.conflictDup 1 3 3 6)
theorem t119860_ok : checkTreeNode 11 72 11 [1,7,9,10,4,2,0,5,0,3] [] [] t119860 = true := by
  decide +kernel
def t119859 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t119859_ok : checkTreeNode 11 72 11 [1,7,9,0,4,2,0,5,0,3] [10] [] t119859 = true := by
  decide +kernel
def t119858 : CertTree := (.branch false t156944 [(3,t156945),(6,t156946),(7,t156947)])
theorem t119858_ok : checkTreeNode 11 72 11 [1,8,5,0,4,2,0,0,7,3] [] [] t119858 = true := by
  dsimp only [t119858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156944_ok,t156945_ok,t156946_ok,t156947_ok]
  decide +kernel
def t119857 : CertTree := (.conflictDup 1 3 8 10)
theorem t119857_ok : checkTreeNode 11 72 11 [1,8,5,0,4,2,0,7,10,3] [] [] t119857 = true := by
  decide +kernel
def t119856 : CertTree := (.branch false t156941 [(3,t156942),(8,t156943)])
theorem t119856_ok : checkTreeNode 11 72 11 [1,8,5,0,4,2,10,7,0,3] [] [] t119856 = true := by
  dsimp only [t119856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156941_ok,t156942_ok,t156943_ok]
  decide +kernel
def t119855 : CertTree := (.conflictDup 0 3 3 5)
theorem t119855_ok : checkTreeNode 11 72 11 [1,8,5,10,4,2,0,7,0,3] [] [] t119855 = true := by
  decide +kernel
def t119854 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t119854_ok : checkTreeNode 11 72 11 [1,8,5,0,4,2,0,7,0,3] [10] [] t119854 = true := by
  decide +kernel
def t119853 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(2142,p 0xa1082)] [])
theorem t119853_ok : checkTreeNode 11 72 11 [1,0,5,0,4,2,7,10,8,3] [] [] t119853 = true := by
  decide +kernel
def t119852 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t119852_ok : checkTreeNode 11 72 11 [1,0,5,10,4,2,7,0,8,3] [] [] t119852 = true := by
  decide +kernel
def t119851 : CertTree := (.conflictDup 0 2 8 10)
theorem t119851_ok : checkTreeNode 11 72 11 [1,10,5,0,4,2,7,0,8,3] [] [] t119851 = true := by
  decide +kernel
def t119850 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t119850_ok : checkTreeNode 11 72 11 [1,0,5,0,4,2,7,0,8,3] [10] [] t119850 = true := by
  decide +kernel
def t119849 : CertTree := (.conflictDup 0 3 8 10)
theorem t119849_ok : checkTreeNode 11 72 11 [1,7,5,0,4,2,0,9,10,3] [] [] t119849 = true := by
  decide +kernel
def t119848 : CertTree := (.conflictDup 1 3 5 7)
theorem t119848_ok : checkTreeNode 11 72 11 [1,7,5,0,4,2,10,9,0,3] [] [] t119848 = true := by
  decide +kernel
def t119847 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t119847_ok : checkTreeNode 11 72 11 [1,7,5,10,4,2,0,9,0,3] [] [] t119847 = true := by
  decide +kernel
def t119846 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t119846_ok : checkTreeNode 11 72 11 [1,7,5,0,4,2,0,9,0,3] [10] [] t119846 = true := by
  decide +kernel
def t119845 : CertTree := (.conflictDup 0 3 8 10)
theorem t119845_ok : checkTreeNode 11 72 11 [1,7,5,0,4,2,9,0,10,3] [] [] t119845 = true := by
  decide +kernel
def t119844 : CertTree := (.advance 5 7 t156940)
theorem t119844_ok : checkTreeNode 11 72 11 [1,7,5,0,4,2,9,10,0,3] [] [] t119844 = true := by
  dsimp only [t119844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156940_ok]
  decide +kernel
def t119843 : CertTree := (.conflictDup 2 4 4 7)
theorem t119843_ok : checkTreeNode 11 72 11 [1,7,5,10,4,2,9,0,0,3] [] [] t119843 = true := by
  decide +kernel
def t119842 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t119842_ok : checkTreeNode 11 72 11 [1,7,5,0,4,2,9,0,0,3] [10] [] t119842 = true := by
  decide +kernel
def t81408 : CertTree := (.conflictDup 4 7 7 10)
theorem t81408_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,9,7,5,3] [] [] t81408 = true := by
  decide +kernel
def t81407 : CertTree := (.conflictDup 3 6 7 10)
theorem t81407_ok : checkTreeNode 11 72 10 [1,0,0,9,4,2,0,7,5,3] [] [] t81407 = true := by
  decide +kernel
def t81406 : CertTree := (.branch false t119910 [(1,t119911),(3,t119912),(6,t119913)])
theorem t81406_ok : checkTreeNode 11 72 10 [1,0,9,0,4,2,0,7,5,3] [] [] t81406 = true := by
  dsimp only [t81406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119910_ok,t119911_ok,t119912_ok,t119913_ok]
  decide +kernel
def t81405 : CertTree := (.advance 0 2 t119909)
theorem t81405_ok : checkTreeNode 11 72 10 [1,9,0,0,4,2,0,7,5,3] [] [] t81405 = true := by
  dsimp only [t81405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119909_ok]
  decide +kernel
def t81404 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t81404_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,0,7,5,3] [9] [] t81404 = true := by
  decide +kernel
def t81403 : CertTree := (.branch false t119904 [(1,t119905),(2,t119906),(3,t119907),(7,t119908)])
theorem t81403_ok : checkTreeNode 11 72 10 [1,0,0,0,4,2,7,0,5,3] [] [] t81403 = true := by
  dsimp only [t81403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119904_ok,t119905_ok,t119906_ok,t119907_ok,t119908_ok]
  decide +kernel
def t81402 : CertTree := (.branch false t119900 [(1,t119901),(2,t119902),(6,t119903)])
theorem t81402_ok : checkTreeNode 11 72 10 [1,0,0,7,4,2,0,9,5,3] [] [] t81402 = true := by
  dsimp only [t81402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119900_ok,t119901_ok,t119902_ok,t119903_ok]
  decide +kernel
def t81401 : CertTree := (.conflictDup 3 5 5 7)
theorem t81401_ok : checkTreeNode 11 72 10 [1,0,0,7,4,2,9,0,5,3] [] [] t81401 = true := by
  decide +kernel
def t81400 : CertTree := (.branch false t119896 [(1,t119897),(6,t119898),(7,t119899)])
theorem t81400_ok : checkTreeNode 11 72 10 [1,0,9,7,4,2,0,0,5,3] [] [] t81400 = true := by
  dsimp only [t81400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119896_ok,t119897_ok,t119898_ok,t119899_ok]
  decide +kernel
def t81399 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t81399_ok : checkTreeNode 11 72 10 [1,9,0,7,4,2,0,0,5,3] [] [] t81399 = true := by
  decide +kernel
def t81398 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t81398_ok : checkTreeNode 11 72 10 [1,0,0,7,4,2,0,0,5,3] [9] [] t81398 = true := by
  decide +kernel
def t81397 : CertTree := (.branch false t119892 [(1,t119893),(3,t119894),(6,t119895)])
theorem t81397_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,0,9,5,3] [] [] t81397 = true := by
  dsimp only [t81397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119892_ok,t119893_ok,t119894_ok,t119895_ok]
  decide +kernel
def t81396 : CertTree := (.branch false t119888 [(1,t119889),(3,t119890),(7,t119891)])
theorem t81396_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,9,0,5,3] [] [] t81396 = true := by
  dsimp only [t81396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119888_ok,t119889_ok,t119890_ok,t119891_ok]
  decide +kernel
def t81395 : CertTree := (.branch false t119884 [(1,t119885),(6,t119886),(7,t119887)])
theorem t81395_ok : checkTreeNode 11 72 10 [1,0,7,9,4,2,0,0,5,3] [] [] t81395 = true := by
  dsimp only [t81395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119884_ok,t119885_ok,t119886_ok,t119887_ok]
  decide +kernel
def t81394 : CertTree := (.advance 0 2 t119883)
theorem t81394_ok : checkTreeNode 11 72 10 [1,9,7,0,4,2,0,0,5,3] [] [] t81394 = true := by
  dsimp only [t81394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119883_ok]
  decide +kernel
def t81393 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t81393_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,0,0,5,3] [9] [] t81393 = true := by
  decide +kernel
def t81392 : CertTree := (.conflictDup 4 7 7 10)
theorem t81392_ok : checkTreeNode 11 72 10 [1,0,8,0,4,2,9,5,7,3] [] [] t81392 = true := by
  decide +kernel
def t81391 : CertTree := (.conflictDup 3 6 7 10)
theorem t81391_ok : checkTreeNode 11 72 10 [1,0,8,9,4,2,0,5,7,3] [] [] t81391 = true := by
  decide +kernel
def t81390 : CertTree := (.conflictDup 0 2 8 10)
theorem t81390_ok : checkTreeNode 11 72 10 [1,9,8,0,4,2,0,5,7,3] [] [] t81390 = true := by
  decide +kernel
def t81389 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81389_ok : checkTreeNode 11 72 10 [1,0,8,0,4,2,0,5,7,3] [9] [] t81389 = true := by
  decide +kernel
def t81388 : CertTree := (.advance 8 10 t119882)
theorem t81388_ok : checkTreeNode 11 72 10 [1,8,0,0,4,2,0,5,7,3] [] [] t81388 = true := by
  dsimp only [t81388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119882_ok]
  decide +kernel
def t81387 : CertTree := (.branch false t119879 [(1,t119880),(6,t119881)])
theorem t81387_ok : checkTreeNode 11 72 10 [1,0,8,7,4,2,0,5,9,3] [] [] t81387 = true := by
  dsimp only [t81387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119879_ok,t119880_ok,t119881_ok]
  decide +kernel
def t81386 : CertTree := (.conflictDup 3 5 5 7)
theorem t81386_ok : checkTreeNode 11 72 10 [1,0,8,7,4,2,9,5,0,3] [] [] t81386 = true := by
  decide +kernel
def t81385 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81385_ok : checkTreeNode 11 72 10 [1,9,8,7,4,2,0,5,0,3] [] [] t81385 = true := by
  decide +kernel
def t81384 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t81384_ok : checkTreeNode 11 72 10 [1,0,8,7,4,2,0,5,0,3] [9] [] t81384 = true := by
  decide +kernel
def t81383 : CertTree := (.branch false t119875 [(2,t119876),(6,t119877),(8,t119878)])
theorem t81383_ok : checkTreeNode 11 72 10 [1,8,0,7,4,2,0,5,0,3] [] [] t81383 = true := by
  dsimp only [t81383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119875_ok,t119876_ok,t119877_ok,t119878_ok]
  decide +kernel
def t81382 : CertTree := (.conflictDup 5 7 8 10)
theorem t81382_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,9,5,8,3] [] [] t81382 = true := by
  decide +kernel
def t81381 : CertTree := (.conflictDup 2 4 7 10)
theorem t81381_ok : checkTreeNode 11 72 10 [1,0,7,9,4,2,0,5,8,3] [] [] t81381 = true := by
  decide +kernel
def t81380 : CertTree := (.conflictDup 1 3 7 10)
theorem t81380_ok : checkTreeNode 11 72 10 [1,9,7,0,4,2,0,5,8,3] [] [] t81380 = true := by
  decide +kernel
def t81379 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81379_ok : checkTreeNode 11 72 10 [1,0,7,0,4,2,0,5,8,3] [9] [] t81379 = true := by
  decide +kernel
def t81378 : CertTree := (.conflictDup 3 5 8 10)
theorem t81378_ok : checkTreeNode 11 72 10 [1,0,7,8,4,2,0,5,9,3] [] [] t81378 = true := by
  decide +kernel
def t81377 : CertTree := (.conflictDup 3 6 6 8)
theorem t81377_ok : checkTreeNode 11 72 10 [1,0,7,8,4,2,9,5,0,3] [] [] t81377 = true := by
  decide +kernel
def t81376 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81376_ok : checkTreeNode 11 72 10 [1,9,7,8,4,2,0,5,0,3] [] [] t81376 = true := by
  decide +kernel
def t81375 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t81375_ok : checkTreeNode 11 72 10 [1,0,7,8,4,2,0,5,0,3] [9] [] t81375 = true := by
  decide +kernel
def t81374 : CertTree := (.branch false t119871 [(3,t119872),(6,t119873),(8,t119874)])
theorem t81374_ok : checkTreeNode 11 72 10 [1,8,7,0,4,2,0,5,0,3] [] [] t81374 = true := by
  dsimp only [t81374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119871_ok,t119872_ok,t119873_ok,t119874_ok]
  decide +kernel
def t81373 : CertTree := (.branch false t119867 [(2,t119868),(3,t119869),(6,t119870)])
theorem t81373_ok : checkTreeNode 11 72 10 [1,7,0,0,4,2,0,5,9,3] [] [] t81373 = true := by
  dsimp only [t81373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119867_ok,t119868_ok,t119869_ok,t119870_ok]
  decide +kernel
def t81372 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t81372_ok : checkTreeNode 11 72 10 [1,7,0,0,4,2,9,5,0,3] [] [] t81372 = true := by
  decide +kernel
def t81371 : CertTree := (.branch false t119863 [(2,t119864),(6,t119865),(8,t119866)])
theorem t81371_ok : checkTreeNode 11 72 10 [1,7,0,9,4,2,0,5,0,3] [] [] t81371 = true := by
  dsimp only [t81371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119863_ok,t119864_ok,t119865_ok,t119866_ok]
  decide +kernel
def t81370 : CertTree := (.branch false t119859 [(3,t119860),(6,t119861),(8,t119862)])
theorem t81370_ok : checkTreeNode 11 72 10 [1,7,9,0,4,2,0,5,0,3] [] [] t81370 = true := by
  dsimp only [t81370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119859_ok,t119860_ok,t119861_ok,t119862_ok]
  decide +kernel
def t81369 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t81369_ok : checkTreeNode 11 72 10 [1,7,0,0,4,2,0,5,0,3] [9] [] t81369 = true := by
  decide +kernel
def t81368 : CertTree := (.conflictDup 4 7 7 9)
theorem t81368_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,9,8,7,3] [] [] t81368 = true := by
  decide +kernel
def t81367 : CertTree := (.conflictDup 2 5 7 10)
theorem t81367_ok : checkTreeNode 11 72 10 [1,0,5,9,4,2,0,8,7,3] [] [] t81367 = true := by
  decide +kernel
def t81366 : CertTree := (.conflictDup 0 2 8 10)
theorem t81366_ok : checkTreeNode 11 72 10 [1,9,5,0,4,2,0,8,7,3] [] [] t81366 = true := by
  decide +kernel
def t81365 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81365_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,0,8,7,3] [9] [] t81365 = true := by
  decide +kernel
def t81364 : CertTree := (.advance 8 10 t119858)
theorem t81364_ok : checkTreeNode 11 72 10 [1,8,5,0,4,2,0,0,7,3] [] [] t81364 = true := by
  dsimp only [t81364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119858_ok]
  decide +kernel
def t81363 : CertTree := (.conflictDup 5 7 8 10)
theorem t81363_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,9,7,8,3] [] [] t81363 = true := by
  decide +kernel
def t81362 : CertTree := (.conflictDup 2 5 7 10)
theorem t81362_ok : checkTreeNode 11 72 10 [1,0,5,9,4,2,0,7,8,3] [] [] t81362 = true := by
  decide +kernel
def t81361 : CertTree := (.conflictDup 0 3 7 9)
theorem t81361_ok : checkTreeNode 11 72 10 [1,9,5,0,4,2,0,7,8,3] [] [] t81361 = true := by
  decide +kernel
def t81360 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81360_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,0,7,8,3] [9] [] t81360 = true := by
  decide +kernel
def t81359 : CertTree := (.branch false t119854 [(3,t119855),(6,t119856),(8,t119857)])
theorem t81359_ok : checkTreeNode 11 72 10 [1,8,5,0,4,2,0,7,0,3] [] [] t81359 = true := by
  dsimp only [t81359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119854_ok,t119855_ok,t119856_ok,t119857_ok]
  decide +kernel
def t81358 : CertTree := (.branch false t119850 [(1,t119851),(3,t119852),(7,t119853)])
theorem t81358_ok : checkTreeNode 11 72 10 [1,0,5,0,4,2,7,0,8,3] [] [] t81358 = true := by
  dsimp only [t81358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119850_ok,t119851_ok,t119852_ok,t119853_ok]
  decide +kernel
def t81357 : CertTree := (.conflictDup 1 3 8 10)
theorem t81357_ok : checkTreeNode 11 72 10 [1,7,5,0,4,2,0,0,9,3] [] [] t81357 = true := by
  decide +kernel
def t81356 : CertTree := (.branch false t119846 [(3,t119847),(6,t119848),(8,t119849)])
theorem t81356_ok : checkTreeNode 11 72 10 [1,7,5,0,4,2,0,9,0,3] [] [] t81356 = true := by
  dsimp only [t81356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119846_ok,t119847_ok,t119848_ok,t119849_ok]
  decide +kernel
def t81355 : CertTree := (.branch false t119842 [(3,t119843),(7,t119844),(8,t119845)])
theorem t81355_ok : checkTreeNode 11 72 10 [1,7,5,0,4,2,9,0,0,3] [] [] t81355 = true := by
  dsimp only [t81355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119842_ok,t119843_ok,t119844_ok,t119845_ok]
  decide +kernel
def t81354 : CertTree := (.conflictDup 0 3 3 5)
theorem t81354_ok : checkTreeNode 11 72 10 [1,7,5,9,4,2,0,0,0,3] [] [] t81354 = true := by
  decide +kernel
def t81353 : CertTree := (.dual 9998 [(714,p 0xaaaa94730a39478e41862083102),(715,p 0x2a4a10)] [])
theorem t81353_ok : checkTreeNode 11 72 10 [1,7,5,0,4,2,0,0,0,3] [9] [] t81353 = true := by
  decide +kernel
def t47602 : CertTree := (.branch false t81404 [(1,t81405),(2,t81406),(3,t81407),(6,t81408)])
theorem t47602_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,0,7,5,3] [] [] t47602 = true := by
  dsimp only [t47602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81404_ok,t81405_ok,t81406_ok,t81407_ok,t81408_ok]
  decide +kernel
def t47601 : CertTree := (.advance 5 7 t81403)
theorem t47601_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,7,0,5,3] [] [] t47601 = true := by
  dsimp only [t47601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81403_ok]
  decide +kernel
def t47600 : CertTree := (.branch false t81398 [(1,t81399),(2,t81400),(6,t81401),(7,t81402)])
theorem t47600_ok : checkTreeNode 11 72 9 [1,0,0,7,4,2,0,0,5,3] [] [] t47600 = true := by
  dsimp only [t47600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81398_ok,t81399_ok,t81400_ok,t81401_ok,t81402_ok]
  decide +kernel
def t47599 : CertTree := (.branch false t81393 [(1,t81394),(3,t81395),(6,t81396),(7,t81397)])
theorem t47599_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,0,0,5,3] [] [] t47599 = true := by
  dsimp only [t47599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81393_ok,t81394_ok,t81395_ok,t81396_ok,t81397_ok]
  decide +kernel
def t47598 : CertTree := (.conflictDup 5 7 8 10)
theorem t47598_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,8,5,7,3] [] [] t47598 = true := by
  decide +kernel
def t47597 : CertTree := (.conflictDup 3 5 7 9)
theorem t47597_ok : checkTreeNode 11 72 9 [1,0,0,8,4,2,0,5,7,3] [] [] t47597 = true := by
  decide +kernel
def t47596 : CertTree := (.branch false t81389 [(1,t81390),(3,t81391),(6,t81392)])
theorem t47596_ok : checkTreeNode 11 72 9 [1,0,8,0,4,2,0,5,7,3] [] [] t47596 = true := by
  dsimp only [t47596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81389_ok,t81390_ok,t81391_ok,t81392_ok]
  decide +kernel
def t47595 : CertTree := (.advance 0 2 t81388)
theorem t47595_ok : checkTreeNode 11 72 9 [1,8,0,0,4,2,0,5,7,3] [] [] t47595 = true := by
  dsimp only [t47595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81388_ok]
  decide +kernel
def t47594 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t47594_ok : checkTreeNode 11 72 9 [1,0,0,0,4,2,0,5,7,3] [8] [] t47594 = true := by
  decide +kernel
def t47593 : CertTree := (.conflictDup 3 5 8 10)
theorem t47593_ok : checkTreeNode 11 72 9 [1,0,0,7,4,2,0,5,8,3] [] [] t47593 = true := by
  decide +kernel
def t47592 : CertTree := (.conflictDup 3 6 6 8)
theorem t47592_ok : checkTreeNode 11 72 9 [1,0,0,7,4,2,8,5,0,3] [] [] t47592 = true := by
  decide +kernel
def t47591 : CertTree := (.branch false t81384 [(1,t81385),(6,t81386),(8,t81387)])
theorem t47591_ok : checkTreeNode 11 72 9 [1,0,8,7,4,2,0,5,0,3] [] [] t47591 = true := by
  dsimp only [t47591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81384_ok,t81385_ok,t81386_ok,t81387_ok]
  decide +kernel
def t47590 : CertTree := (.advance 0 2 t81383)
theorem t47590_ok : checkTreeNode 11 72 9 [1,8,0,7,4,2,0,5,0,3] [] [] t47590 = true := by
  dsimp only [t47590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81383_ok]
  decide +kernel
def t47589 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t47589_ok : checkTreeNode 11 72 9 [1,0,0,7,4,2,0,5,0,3] [8] [] t47589 = true := by
  decide +kernel
def t47588 : CertTree := (.branch false t81379 [(1,t81380),(3,t81381),(6,t81382)])
theorem t47588_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,0,5,8,3] [] [] t47588 = true := by
  dsimp only [t47588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81379_ok,t81380_ok,t81381_ok,t81382_ok]
  decide +kernel
def t47587 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47587_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,8,5,0,3] [] [] t47587 = true := by
  decide +kernel
def t47586 : CertTree := (.branch false t81375 [(1,t81376),(6,t81377),(8,t81378)])
theorem t47586_ok : checkTreeNode 11 72 9 [1,0,7,8,4,2,0,5,0,3] [] [] t47586 = true := by
  dsimp only [t47586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81375_ok,t81376_ok,t81377_ok,t81378_ok]
  decide +kernel
def t47585 : CertTree := (.advance 0 2 t81374)
theorem t47585_ok : checkTreeNode 11 72 9 [1,8,7,0,4,2,0,5,0,3] [] [] t47585 = true := by
  dsimp only [t47585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81374_ok]
  decide +kernel
def t47584 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t47584_ok : checkTreeNode 11 72 9 [1,0,7,0,4,2,0,5,0,3] [8] [] t47584 = true := by
  decide +kernel
def t47583 : CertTree := (.branch false t81369 [(2,t81370),(3,t81371),(6,t81372),(8,t81373)])
theorem t47583_ok : checkTreeNode 11 72 9 [1,7,0,0,4,2,0,5,0,3] [] [] t47583 = true := by
  dsimp only [t47583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81369_ok,t81370_ok,t81371_ok,t81372_ok,t81373_ok]
  decide +kernel
def t47582 : CertTree := (.branch false t81365 [(1,t81366),(3,t81367),(6,t81368)])
theorem t47582_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,8,7,3] [] [] t47582 = true := by
  dsimp only [t47582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81365_ok,t81366_ok,t81367_ok,t81368_ok]
  decide +kernel
def t47581 : CertTree := (.conflictDup 5 7 8 10)
theorem t47581_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,8,0,7,3] [] [] t47581 = true := by
  decide +kernel
def t47580 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t47580_ok : checkTreeNode 11 72 9 [1,0,5,8,4,2,0,0,7,3] [] [] t47580 = true := by
  decide +kernel
def t47579 : CertTree := (.advance 0 2 t81364)
theorem t47579_ok : checkTreeNode 11 72 9 [1,8,5,0,4,2,0,0,7,3] [] [] t47579 = true := by
  dsimp only [t47579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81364_ok]
  decide +kernel
def t47578 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t47578_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,0,7,3] [8] [] t47578 = true := by
  decide +kernel
def t47577 : CertTree := (.branch false t81360 [(1,t81361),(3,t81362),(6,t81363)])
theorem t47577_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,7,8,3] [] [] t47577 = true := by
  dsimp only [t47577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81360_ok,t81361_ok,t81362_ok,t81363_ok]
  decide +kernel
def t47576 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47576_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,8,7,0,3] [] [] t47576 = true := by
  decide +kernel
def t47575 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t47575_ok : checkTreeNode 11 72 9 [1,0,5,8,4,2,0,7,0,3] [] [] t47575 = true := by
  decide +kernel
def t47574 : CertTree := (.advance 0 2 t81359)
theorem t47574_ok : checkTreeNode 11 72 9 [1,8,5,0,4,2,0,7,0,3] [] [] t47574 = true := by
  dsimp only [t47574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81359_ok]
  decide +kernel
def t47573 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t47573_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,0,7,0,3] [8] [] t47573 = true := by
  decide +kernel
def t47572 : CertTree := (.advance 5 7 t81358)
theorem t47572_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,7,0,8,3] [] [] t47572 = true := by
  dsimp only [t47572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81358_ok]
  decide +kernel
def t47571 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47571_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,7,8,0,3] [] [] t47571 = true := by
  decide +kernel
def t47570 : CertTree := (.conflictDup 2 4 4 7)
theorem t47570_ok : checkTreeNode 11 72 9 [1,0,5,8,4,2,7,0,0,3] [] [] t47570 = true := by
  decide +kernel
def t47569 : CertTree := (.conflictDup 0 2 5 7)
theorem t47569_ok : checkTreeNode 11 72 9 [1,8,5,0,4,2,7,0,0,3] [] [] t47569 = true := by
  decide +kernel
def t47568 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t47568_ok : checkTreeNode 11 72 9 [1,0,5,0,4,2,7,0,0,3] [8] [] t47568 = true := by
  decide +kernel
def t47567 : CertTree := (.branch false t81353 [(3,t81354),(6,t81355),(7,t81356),(8,t81357)])
theorem t47567_ok : checkTreeNode 11 72 9 [1,7,5,0,4,2,0,0,0,3] [] [] t47567 = true := by
  dsimp only [t47567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81353_ok,t81354_ok,t81355_ok,t81356_ok,t81357_ok]
  decide +kernel
def t23921 : CertTree := (.advance 8 10 t47602)
theorem t23921_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,7,5,3] [] [] t23921 = true := by
  dsimp only [t23921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47602_ok]
  decide +kernel
def t23920 : CertTree := (.advance 8 10 t47601)
theorem t23920_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,7,0,5,3] [] [] t23920 = true := by
  dsimp only [t23920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47601_ok]
  decide +kernel
def t23919 : CertTree := (.advance 8 10 t47600)
theorem t23919_ok : checkTreeNode 11 72 8 [1,0,0,7,4,2,0,0,5,3] [] [] t23919 = true := by
  dsimp only [t23919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47600_ok]
  decide +kernel
def t23918 : CertTree := (.advance 8 10 t47599)
theorem t23918_ok : checkTreeNode 11 72 8 [1,0,7,0,4,2,0,0,5,3] [] [] t23918 = true := by
  dsimp only [t23918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47599_ok]
  decide +kernel
def t23917 : CertTree := (.conflictDup 0 2 8 10)
theorem t23917_ok : checkTreeNode 11 72 8 [1,7,0,0,4,2,0,0,5,3] [] [] t23917 = true := by
  decide +kernel
def t23916 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t23916_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,0,5,3] [7] [] t23916 = true := by
  decide +kernel
def t23915 : CertTree := (.branch false t47594 [(1,t47595),(2,t47596),(3,t47597),(6,t47598)])
theorem t23915_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,5,7,3] [] [] t23915 = true := by
  dsimp only [t23915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47594_ok,t47595_ok,t47596_ok,t47597_ok,t47598_ok]
  decide +kernel
def t23914 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t23914_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,7,5,0,3] [] [] t23914 = true := by
  decide +kernel
def t23913 : CertTree := (.branch false t47589 [(1,t47590),(2,t47591),(6,t47592),(8,t47593)])
theorem t23913_ok : checkTreeNode 11 72 8 [1,0,0,7,4,2,0,5,0,3] [] [] t23913 = true := by
  dsimp only [t23913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47589_ok,t47590_ok,t47591_ok,t47592_ok,t47593_ok]
  decide +kernel
def t23912 : CertTree := (.branch false t47584 [(1,t47585),(3,t47586),(6,t47587),(8,t47588)])
theorem t23912_ok : checkTreeNode 11 72 8 [1,0,7,0,4,2,0,5,0,3] [] [] t23912 = true := by
  dsimp only [t23912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47584_ok,t47585_ok,t47586_ok,t47587_ok,t47588_ok]
  decide +kernel
def t23911 : CertTree := (.advance 0 2 t47583)
theorem t23911_ok : checkTreeNode 11 72 8 [1,7,0,0,4,2,0,5,0,3] [] [] t23911 = true := by
  dsimp only [t23911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47583_ok]
  decide +kernel
def t23910 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t23910_ok : checkTreeNode 11 72 8 [1,0,0,0,4,2,0,5,0,3] [7] [] t23910 = true := by
  decide +kernel
def t23909 : CertTree := (.branch false t47578 [(1,t47579),(3,t47580),(6,t47581),(7,t47582)])
theorem t23909_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,0,7,3] [] [] t23909 = true := by
  dsimp only [t23909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47578_ok,t47579_ok,t47580_ok,t47581_ok,t47582_ok]
  decide +kernel
def t23908 : CertTree := (.branch false t47573 [(1,t47574),(3,t47575),(6,t47576),(8,t47577)])
theorem t23908_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,7,0,3] [] [] t23908 = true := by
  dsimp only [t23908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47573_ok,t47574_ok,t47575_ok,t47576_ok,t47577_ok]
  decide +kernel
def t23907 : CertTree := (.branch false t47568 [(1,t47569),(3,t47570),(7,t47571),(8,t47572)])
theorem t23907_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,7,0,0,3] [] [] t23907 = true := by
  dsimp only [t23907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47568_ok,t47569_ok,t47570_ok,t47571_ok,t47572_ok]
  decide +kernel
def t23906 : CertTree := (.dual 10005 [(556,p 0x55554a39851ca1ce41a3082),(555,p 0x2aa9e39cc1ce50e1882),(556,p 0x1554f1ce60e1882)] [])
theorem t23906_ok : checkTreeNode 11 72 8 [1,0,5,7,4,2,0,0,0,3] [] [] t23906 = true := by
  decide +kernel
def t23905 : CertTree := (.advance 0 2 t47567)
theorem t23905_ok : checkTreeNode 11 72 8 [1,7,5,0,4,2,0,0,0,3] [] [] t23905 = true := by
  dsimp only [t23905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47567_ok]
  decide +kernel
def t23904 : CertTree := (.dual 10000 [(714,p 0x1555528e614728f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t23904_ok : checkTreeNode 11 72 8 [1,0,5,0,4,2,0,0,0,3] [7] [] t23904 = true := by
  decide +kernel
def t9420 : CertTree := (.branch false t23916 [(1,t23917),(2,t23918),(3,t23919),(6,t23920),(7,t23921)])
theorem t9420_ok : checkTreeNode 11 72 7 [1,0,0,0,4,2,0,0,5,3] [] [] t9420 = true := by
  dsimp only [t9420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23916_ok,t23917_ok,t23918_ok,t23919_ok,t23920_ok,t23921_ok]
  decide +kernel
def t9419 : CertTree := (.branch false t23910 [(1,t23911),(2,t23912),(3,t23913),(6,t23914),(8,t23915)])
theorem t9419_ok : checkTreeNode 11 72 7 [1,0,0,0,4,2,0,5,0,3] [] [] t9419 = true := by
  dsimp only [t9419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23910_ok,t23911_ok,t23912_ok,t23913_ok,t23914_ok,t23915_ok]
  decide +kernel
def t9418 : CertTree := (.branch false t23904 [(1,t23905),(3,t23906),(6,t23907),(7,t23908),(8,t23909)])
theorem t9418_ok : checkTreeNode 11 72 7 [1,0,5,0,4,2,0,0,0,3] [] [] t9418 = true := by
  dsimp only [t9418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23904_ok,t23905_ok,t23906_ok,t23907_ok,t23908_ok,t23909_ok]
  decide +kernel
def t2877 : CertTree := (.advance 4 6 t9420)
theorem t2877_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,0,5,3] [] [] t2877 = true := by
  dsimp only [t2877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9420_ok]
  decide +kernel
def t2876 : CertTree := (.advance 4 6 t9419)
theorem t2876_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,5,0,3] [] [] t2876 = true := by
  dsimp only [t2876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9419_ok]
  decide +kernel
def t2875 : CertTree := (.dual 10001 [(625,p 0x1554a41c520c29052279a3082),(313,p 0x1521081638a1082),(1562,p 0x54842038a1082)] [])
theorem t2875_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,5,0,0,3] [] [] t2875 = true := by
  decide +kernel
def t2874 : CertTree := (.dual 16 [(1,p 0x1555528e614728839079a3082),(1,p 0x1544739c38a1082),(2,p 0x54842038a1082)] [])
theorem t2874_ok : checkTreeNode 11 72 6 [1,0,0,5,4,2,0,0,0,3] [] [] t2874 = true := by
  decide +kernel
def t2873 : CertTree := (.advance 4 6 t9418)
theorem t2873_ok : checkTreeNode 11 72 6 [1,0,5,0,4,2,0,0,0,3] [] [] t2873 = true := by
  dsimp only [t2873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9418_ok]
  decide +kernel
def t2872 : CertTree := (.conflictDup 0 2 4 6)
theorem t2872_ok : checkTreeNode 11 72 6 [1,5,0,0,4,2,0,0,0,3] [] [] t2872 = true := by
  decide +kernel
def t2871 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t2871_ok : checkTreeNode 11 72 6 [1,0,0,0,4,2,0,0,0,3] [5] [] t2871 = true := by
  decide +kernel
def t615 : CertTree := (.branch false t2871 [(1,t2872),(2,t2873),(3,t2874),(6,t2875),(7,t2876),(8,t2877)])
theorem t615_ok : checkTreeNode 11 72 5 [1,0,0,0,4,2,0,0,0,3] [] [] t615 = true := by
  dsimp only [t615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2871_ok,t2872_ok,t2873_ok,t2874_ok,t2875_ok,t2876_ok,t2877_ok]
  decide +kernel
end Pure11L72
