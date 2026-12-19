import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229952 : CertTree := (.conflictDup 3 7 7 10)
theorem t229952_ok : checkTreeNode 11 72 18 [1,3,12,7,6,5,9,17,2,8] [] [] t229952 = true := by
  decide +kernel
def t229951 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229951_ok : checkTreeNode 11 72 18 [1,3,12,7,6,5,9,0,2,8] [17] [] t229951 = true := by
  decide +kernel
def t228867 : CertTree := (.branch false t229951 [(7,t229952)])
theorem t228867_ok : checkTreeNode 11 72 17 [1,3,12,7,6,5,9,0,2,8] [] [] t228867 = true := by
  dsimp only [t228867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229951_ok,t229952_ok]
  decide +kernel
def t226494 : CertTree := (.conflictDup 4 6 7 9)
theorem t226494_ok : checkTreeNode 11 72 16 [1,3,10,8,12,5,6,15,2,7] [] [] t226494 = true := by
  decide +kernel
def t226493 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t226493_ok : checkTreeNode 11 72 16 [1,3,10,8,12,5,6,0,2,7] [15] [] t226493 = true := by
  decide +kernel
def t226492 : CertTree := (.advance 0 3 t228867)
theorem t226492_ok : checkTreeNode 11 72 16 [1,3,12,7,6,5,9,0,2,8] [] [] t226492 = true := by
  dsimp only [t226492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228867_ok]
  decide +kernel
def t221861 : CertTree := (.conflictDup 3 6 7 10)
theorem t221861_ok : checkTreeNode 11 72 15 [1,3,12,10,8,5,6,14,2,7] [] [] t221861 = true := by
  decide +kernel
def t221860 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t221860_ok : checkTreeNode 11 72 15 [1,3,12,10,8,5,6,0,2,7] [14] [] t221860 = true := by
  decide +kernel
def t221859 : CertTree := (.branch false t226493 [(7,t226494)])
theorem t221859_ok : checkTreeNode 11 72 15 [1,3,10,8,12,5,6,0,2,7] [] [] t221859 = true := by
  dsimp only [t221859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226493_ok,t226494_ok]
  decide +kernel
def t221858 : CertTree := (.conflictDup 2 4 7 9)
theorem t221858_ok : checkTreeNode 11 72 15 [1,3,9,7,0,5,6,14,2,8] [] [] t221858 = true := by
  decide +kernel
def t221857 : CertTree := (.conflictDup 1 4 4 6)
theorem t221857_ok : checkTreeNode 11 72 15 [1,3,9,7,14,5,6,0,2,8] [] [] t221857 = true := by
  decide +kernel
def t221856 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t221856_ok : checkTreeNode 11 72 15 [1,3,9,7,0,5,6,0,2,8] [14] [] t221856 = true := by
  decide +kernel
def t221855 : CertTree := (.conflictDup 0 4 6 10)
theorem t221855_ok : checkTreeNode 11 72 15 [1,3,12,14,6,5,13,8,2,7] [] [] t221855 = true := by
  decide +kernel
def t221854 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221854_ok : checkTreeNode 11 72 15 [1,3,12,0,6,5,13,8,2,7] [14] [] t221854 = true := by
  decide +kernel
def t221853 : CertTree := (.conflictDup 2 5 6 10)
theorem t221853_ok : checkTreeNode 11 72 15 [1,3,12,13,6,5,14,8,2,7] [] [] t221853 = true := by
  decide +kernel
def t221852 : CertTree := (.dual 1 [] [])
theorem t221852_ok : checkTreeNode 11 72 15 [1,3,12,13,6,5,0,8,2,7] [14] [] t221852 = true := by
  decide +kernel
def t221851 : CertTree := (.conflictDup 0 4 6 10)
theorem t221851_ok : checkTreeNode 11 72 15 [1,3,12,14,6,5,13,7,2,8] [] [] t221851 = true := by
  decide +kernel
def t221850 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221850_ok : checkTreeNode 11 72 15 [1,3,12,0,6,5,13,7,2,8] [14] [] t221850 = true := by
  decide +kernel
def t221849 : CertTree := (.conflictDup 2 5 6 10)
theorem t221849_ok : checkTreeNode 11 72 15 [1,3,12,13,6,5,14,7,2,8] [] [] t221849 = true := by
  decide +kernel
def t221848 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221848_ok : checkTreeNode 11 72 15 [1,3,12,13,6,5,0,7,2,8] [14] [] t221848 = true := by
  decide +kernel
def t221847 : CertTree := (.conflictDup 1 3 7 9)
theorem t221847_ok : checkTreeNode 11 72 15 [1,3,13,9,6,5,7,14,2,8] [] [] t221847 = true := by
  decide +kernel
def t221846 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221846_ok : checkTreeNode 11 72 15 [1,3,13,9,6,5,7,0,2,8] [14] [] t221846 = true := by
  decide +kernel
def t221845 : CertTree := (.advance 1 3 t226492)
theorem t221845_ok : checkTreeNode 11 72 15 [1,3,12,7,6,5,9,0,2,8] [] [] t221845 = true := by
  dsimp only [t221845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226492_ok]
  decide +kernel
def t210994 : CertTree := (.conflictDup 0 4 6 10)
theorem t210994_ok : checkTreeNode 11 72 14 [1,3,13,10,11,5,12,6,2,7] [] [] t210994 = true := by
  decide +kernel
def t210993 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210993_ok : checkTreeNode 11 72 14 [1,3,0,10,11,5,12,6,2,7] [13] [] t210993 = true := by
  decide +kernel
def t210992 : CertTree := (.branch false t221860 [(7,t221861)])
theorem t210992_ok : checkTreeNode 11 72 14 [1,3,12,10,8,5,6,0,2,7] [] [] t210992 = true := by
  dsimp only [t210992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221860_ok,t221861_ok]
  decide +kernel
def t210991 : CertTree := (.conflictDup 4 6 6 9)
theorem t210991_ok : checkTreeNode 11 72 14 [1,3,0,8,13,5,6,10,2,7] [] [] t210991 = true := by
  decide +kernel
def t210990 : CertTree := (.conflictDup 0 4 6 10)
theorem t210990_ok : checkTreeNode 11 72 14 [1,3,13,8,0,5,6,10,2,7] [] [] t210990 = true := by
  decide +kernel
def t210989 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210989_ok : checkTreeNode 11 72 14 [1,3,0,8,0,5,6,10,2,7] [13] [] t210989 = true := by
  decide +kernel
def t210988 : CertTree := (.advance 0 3 t221859)
theorem t210988_ok : checkTreeNode 11 72 14 [1,3,10,8,12,5,6,0,2,7] [] [] t210988 = true := by
  dsimp only [t210988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221859_ok]
  decide +kernel
def t210987 : CertTree := (.conflictDup 3 6 6 9)
theorem t210987_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,6,13,2,8] [] [] t210987 = true := by
  decide +kernel
def t210986 : CertTree := (.conflictDup 1 3 3 5)
theorem t210986_ok : checkTreeNode 11 72 14 [1,3,13,9,7,5,6,0,2,8] [] [] t210986 = true := by
  decide +kernel
def t210985 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210985_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,6,0,2,8] [13] [] t210985 = true := by
  decide +kernel
def t210984 : CertTree := (.branch false t221856 [(4,t221857),(7,t221858)])
theorem t210984_ok : checkTreeNode 11 72 14 [1,3,9,7,0,5,6,0,2,8] [] [] t210984 = true := by
  dsimp only [t210984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221856_ok,t221857_ok,t221858_ok]
  decide +kernel
def t210983 : CertTree := (.conflictDup 3 6 6 9)
theorem t210983_ok : checkTreeNode 11 72 14 [1,3,0,12,6,5,13,8,2,7] [] [] t210983 = true := by
  decide +kernel
def t210982 : CertTree := (.conflictDup 0 3 7 10)
theorem t210982_ok : checkTreeNode 11 72 14 [1,3,13,12,6,5,0,8,2,7] [] [] t210982 = true := by
  decide +kernel
def t210981 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t210981_ok : checkTreeNode 11 72 14 [1,3,0,12,6,5,0,8,2,7] [13] [] t210981 = true := by
  decide +kernel
def t210980 : CertTree := (.branch false t221854 [(3,t221855)])
theorem t210980_ok : checkTreeNode 11 72 14 [1,3,12,0,6,5,13,8,2,7] [] [] t210980 = true := by
  dsimp only [t210980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221854_ok,t221855_ok]
  decide +kernel
def t210979 : CertTree := (.branch false t221852 [(6,t221853)])
theorem t210979_ok : checkTreeNode 11 72 14 [1,3,12,13,6,5,0,8,2,7] [] [] t210979 = true := by
  dsimp only [t210979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221852_ok,t221853_ok]
  decide +kernel
def t210978 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t210978_ok : checkTreeNode 11 72 14 [1,3,12,0,6,5,0,8,2,7] [13] [] t210978 = true := by
  decide +kernel
def t210977 : CertTree := (.conflictDup 3 5 5 7)
theorem t210977_ok : checkTreeNode 11 72 14 [1,3,0,12,6,5,13,7,2,8] [] [] t210977 = true := by
  decide +kernel
def t210976 : CertTree := (.conflictDup 0 3 7 10)
theorem t210976_ok : checkTreeNode 11 72 14 [1,3,13,12,6,5,0,7,2,8] [] [] t210976 = true := by
  decide +kernel
def t210975 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t210975_ok : checkTreeNode 11 72 14 [1,3,0,12,6,5,0,7,2,8] [13] [] t210975 = true := by
  decide +kernel
def t210974 : CertTree := (.branch false t221850 [(3,t221851)])
theorem t210974_ok : checkTreeNode 11 72 14 [1,3,12,0,6,5,13,7,2,8] [] [] t210974 = true := by
  dsimp only [t210974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221850_ok,t221851_ok]
  decide +kernel
def t210973 : CertTree := (.branch false t221848 [(6,t221849)])
theorem t210973_ok : checkTreeNode 11 72 14 [1,3,12,13,6,5,0,7,2,8] [] [] t210973 = true := by
  dsimp only [t210973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221848_ok,t221849_ok]
  decide +kernel
def t210972 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t210972_ok : checkTreeNode 11 72 14 [1,3,12,0,6,5,0,7,2,8] [13] [] t210972 = true := by
  decide +kernel
def t210971 : CertTree := (.conflictDup 3 5 7 9)
theorem t210971_ok : checkTreeNode 11 72 14 [1,3,0,9,6,5,7,13,2,8] [] [] t210971 = true := by
  decide +kernel
def t210970 : CertTree := (.branch false t221846 [(7,t221847)])
theorem t210970_ok : checkTreeNode 11 72 14 [1,3,13,9,6,5,7,0,2,8] [] [] t210970 = true := by
  dsimp only [t210970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221846_ok,t221847_ok]
  decide +kernel
def t210969 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210969_ok : checkTreeNode 11 72 14 [1,3,0,9,6,5,7,0,2,8] [13] [] t210969 = true := by
  decide +kernel
def t210968 : CertTree := (.advance 5 7 t221845)
theorem t210968_ok : checkTreeNode 11 72 14 [1,3,12,7,6,5,9,0,2,8] [] [] t210968 = true := by
  dsimp only [t210968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221845_ok]
  decide +kernel
def t189810 : CertTree := (.conflictDup 4 6 6 8)
theorem t189810_ok : checkTreeNode 11 72 13 [1,3,0,10,12,5,11,6,2,7] [] [] t189810 = true := by
  decide +kernel
def t189809 : CertTree := (.conflictDup 1 3 7 10)
theorem t189809_ok : checkTreeNode 11 72 13 [1,3,12,10,0,5,11,6,2,7] [] [] t189809 = true := by
  decide +kernel
def t189808 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189808_ok : checkTreeNode 11 72 13 [1,3,0,10,0,5,11,6,2,7] [12] [] t189808 = true := by
  decide +kernel
def t189807 : CertTree := (.branch false t210993 [(2,t210994)])
theorem t189807_ok : checkTreeNode 11 72 13 [1,3,0,10,11,5,12,6,2,7] [] [] t189807 = true := by
  dsimp only [t189807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210993_ok,t210994_ok]
  decide +kernel
def t189806 : CertTree := (.conflictDup 1 3 7 10)
theorem t189806_ok : checkTreeNode 11 72 13 [1,3,12,10,11,5,0,6,2,7] [] [] t189806 = true := by
  decide +kernel
def t189805 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189805_ok : checkTreeNode 11 72 13 [1,3,0,10,11,5,0,6,2,7] [12] [] t189805 = true := by
  decide +kernel
def t189804 : CertTree := (.conflictDup 3 5 6 8)
theorem t189804_ok : checkTreeNode 11 72 13 [1,3,0,10,8,5,6,12,2,7] [] [] t189804 = true := by
  decide +kernel
def t189803 : CertTree := (.advance 4 6 t210992)
theorem t189803_ok : checkTreeNode 11 72 13 [1,3,12,10,8,5,6,0,2,7] [] [] t189803 = true := by
  dsimp only [t189803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210992_ok]
  decide +kernel
def t189802 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t189802_ok : checkTreeNode 11 72 13 [1,3,0,10,8,5,6,0,2,7] [12] [] t189802 = true := by
  decide +kernel
def t189801 : CertTree := (.branch false t210989 [(2,t210990),(4,t210991)])
theorem t189801_ok : checkTreeNode 11 72 13 [1,3,0,8,0,5,6,10,2,7] [] [] t189801 = true := by
  dsimp only [t189801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210989_ok,t210990_ok,t210991_ok]
  decide +kernel
def t189800 : CertTree := (.conflictDup 4 7 7 10)
theorem t189800_ok : checkTreeNode 11 72 13 [1,3,0,8,10,5,6,12,2,7] [] [] t189800 = true := by
  decide +kernel
def t189799 : CertTree := (.conflictDup 1 3 4 6)
theorem t189799_ok : checkTreeNode 11 72 13 [1,3,12,8,10,5,6,0,2,7] [] [] t189799 = true := by
  decide +kernel
def t189798 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t189798_ok : checkTreeNode 11 72 13 [1,3,0,8,10,5,6,0,2,7] [12] [] t189798 = true := by
  decide +kernel
def t189797 : CertTree := (.conflictDup 1 4 7 10)
theorem t189797_ok : checkTreeNode 11 72 13 [1,3,10,8,0,5,6,12,2,7] [] [] t189797 = true := by
  decide +kernel
def t189796 : CertTree := (.advance 1 3 t210988)
theorem t189796_ok : checkTreeNode 11 72 13 [1,3,10,8,12,5,6,0,2,7] [] [] t189796 = true := by
  dsimp only [t189796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210988_ok]
  decide +kernel
def t189795 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t189795_ok : checkTreeNode 11 72 13 [1,3,10,8,0,5,6,0,2,7] [12] [] t189795 = true := by
  decide +kernel
def t189794 : CertTree := (.branch false t210985 [(2,t210986),(7,t210987)])
theorem t189794_ok : checkTreeNode 11 72 13 [1,3,0,9,7,5,6,0,2,8] [] [] t189794 = true := by
  dsimp only [t189794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210985_ok,t210986_ok,t210987_ok]
  decide +kernel
def t189793 : CertTree := (.conflictDup 4 6 7 9)
theorem t189793_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,6,12,2,8] [] [] t189793 = true := by
  decide +kernel
def t189792 : CertTree := (.conflictDup 0 3 3 5)
theorem t189792_ok : checkTreeNode 11 72 13 [1,3,12,7,9,5,6,0,2,8] [] [] t189792 = true := by
  decide +kernel
def t189791 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189791_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,6,0,2,8] [12] [] t189791 = true := by
  decide +kernel
def t189790 : CertTree := (.advance 0 3 t210984)
theorem t189790_ok : checkTreeNode 11 72 13 [1,3,9,7,0,5,6,0,2,8] [] [] t189790 = true := by
  dsimp only [t189790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210984_ok]
  decide +kernel
def t189789 : CertTree := (.conflictDup 5 7 7 10)
theorem t189789_ok : checkTreeNode 11 72 13 [1,3,0,0,6,5,12,8,2,7] [] [] t189789 = true := by
  decide +kernel
def t189788 : CertTree := (.branch false t210981 [(2,t210982),(6,t210983)])
theorem t189788_ok : checkTreeNode 11 72 13 [1,3,0,12,6,5,0,8,2,7] [] [] t189788 = true := by
  dsimp only [t189788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210981_ok,t210982_ok,t210983_ok]
  decide +kernel
def t189787 : CertTree := (.branch false t210978 [(3,t210979),(6,t210980)])
theorem t189787_ok : checkTreeNode 11 72 13 [1,3,12,0,6,5,0,8,2,7] [] [] t189787 = true := by
  dsimp only [t189787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210978_ok,t210979_ok,t210980_ok]
  decide +kernel
def t189786 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t189786_ok : checkTreeNode 11 72 13 [1,3,0,0,6,5,0,8,2,7] [12] [] t189786 = true := by
  decide +kernel
def t189785 : CertTree := (.conflictDup 3 6 7 10)
theorem t189785_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,8,12,2,7] [] [] t189785 = true := by
  decide +kernel
def t189784 : CertTree := (.conflictDup 0 3 3 5)
theorem t189784_ok : checkTreeNode 11 72 13 [1,3,12,10,6,5,8,0,2,7] [] [] t189784 = true := by
  decide +kernel
def t189783 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t189783_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,8,0,2,7] [12] [] t189783 = true := by
  decide +kernel
def t189782 : CertTree := (.conflictDup 4 7 7 10)
theorem t189782_ok : checkTreeNode 11 72 13 [1,3,0,8,6,5,10,12,2,7] [] [] t189782 = true := by
  decide +kernel
def t189781 : CertTree := (.conflictDup 1 3 5 7)
theorem t189781_ok : checkTreeNode 11 72 13 [1,3,12,8,6,5,10,0,2,7] [] [] t189781 = true := by
  decide +kernel
def t189780 : CertTree := (.dual 9999 [(3333,p 0x52101c318818c2)] [])
theorem t189780_ok : checkTreeNode 11 72 13 [1,3,0,8,6,5,10,0,2,7] [12] [] t189780 = true := by
  decide +kernel
def t189779 : CertTree := (.conflictDup 5 7 7 10)
theorem t189779_ok : checkTreeNode 11 72 13 [1,3,0,0,6,5,12,7,2,8] [] [] t189779 = true := by
  decide +kernel
def t189778 : CertTree := (.branch false t210975 [(2,t210976),(6,t210977)])
theorem t189778_ok : checkTreeNode 11 72 13 [1,3,0,12,6,5,0,7,2,8] [] [] t189778 = true := by
  dsimp only [t189778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210975_ok,t210976_ok,t210977_ok]
  decide +kernel
def t189777 : CertTree := (.branch false t210972 [(3,t210973),(6,t210974)])
theorem t189777_ok : checkTreeNode 11 72 13 [1,3,12,0,6,5,0,7,2,8] [] [] t189777 = true := by
  dsimp only [t189777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210972_ok,t210973_ok,t210974_ok]
  decide +kernel
def t189776 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t189776_ok : checkTreeNode 11 72 13 [1,3,0,0,6,5,0,7,2,8] [12] [] t189776 = true := by
  decide +kernel
def t189775 : CertTree := (.branch false t210969 [(2,t210970),(7,t210971)])
theorem t189775_ok : checkTreeNode 11 72 13 [1,3,0,9,6,5,7,0,2,8] [] [] t189775 = true := by
  dsimp only [t189775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210969_ok,t210970_ok,t210971_ok]
  decide +kernel
def t189774 : CertTree := (.conflictDup 5 7 7 9)
theorem t189774_ok : checkTreeNode 11 72 13 [1,3,0,7,6,5,9,12,2,8] [] [] t189774 = true := by
  decide +kernel
def t189773 : CertTree := (.advance 3 5 t210968)
theorem t189773_ok : checkTreeNode 11 72 13 [1,3,12,7,6,5,9,0,2,8] [] [] t189773 = true := by
  dsimp only [t189773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210968_ok]
  decide +kernel
def t189772 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189772_ok : checkTreeNode 11 72 13 [1,3,0,7,6,5,9,0,2,8] [12] [] t189772 = true := by
  decide +kernel
def t159815 : CertTree := (.branch false t189808 [(2,t189809),(4,t189810)])
theorem t159815_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,11,6,2,7] [] [] t159815 = true := by
  dsimp only [t159815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189808_ok,t189809_ok,t189810_ok]
  decide +kernel
def t159814 : CertTree := (.branch false t189805 [(2,t189806),(6,t189807)])
theorem t159814_ok : checkTreeNode 11 72 12 [1,3,0,10,11,5,0,6,2,7] [] [] t159814 = true := by
  dsimp only [t159814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189805_ok,t189806_ok,t189807_ok]
  decide +kernel
def t159813 : CertTree := (.conflictDup 0 3 7 10)
theorem t159813_ok : checkTreeNode 11 72 12 [1,3,11,10,0,5,0,6,2,7] [] [] t159813 = true := by
  decide +kernel
def t159812 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159812_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,0,6,2,7] [11] [] t159812 = true := by
  decide +kernel
def t159811 : CertTree := (.conflictDup 3 5 5 7)
theorem t159811_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,11,6,2,10] [] [] t159811 = true := by
  decide +kernel
def t159810 : CertTree := (.conflictDup 2 4 7 10)
theorem t159810_ok : checkTreeNode 11 72 12 [1,3,11,7,9,5,0,6,2,10] [] [] t159810 = true := by
  decide +kernel
def t159809 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159809_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,0,6,2,10] [11] [] t159809 = true := by
  decide +kernel
def t159808 : CertTree := (.branch false t189802 [(2,t189803),(7,t189804)])
theorem t159808_ok : checkTreeNode 11 72 12 [1,3,0,10,8,5,6,0,2,7] [] [] t159808 = true := by
  dsimp only [t159808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189802_ok,t189803_ok,t189804_ok]
  decide +kernel
def t159807 : CertTree := (.advance 7 9 t189801)
theorem t159807_ok : checkTreeNode 11 72 12 [1,3,0,8,0,5,6,10,2,7] [] [] t159807 = true := by
  dsimp only [t159807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189801_ok]
  decide +kernel
def t159806 : CertTree := (.branch false t189798 [(2,t189799),(7,t189800)])
theorem t159806_ok : checkTreeNode 11 72 12 [1,3,0,8,10,5,6,0,2,7] [] [] t159806 = true := by
  dsimp only [t159806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189798_ok,t189799_ok,t189800_ok]
  decide +kernel
def t159805 : CertTree := (.branch false t189795 [(4,t189796),(7,t189797)])
theorem t159805_ok : checkTreeNode 11 72 12 [1,3,10,8,0,5,6,0,2,7] [] [] t159805 = true := by
  dsimp only [t159805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189795_ok,t189796_ok,t189797_ok]
  decide +kernel
def t159804 : CertTree := (.advance 4 6 t189794)
theorem t159804_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,6,0,2,8] [] [] t159804 = true := by
  dsimp only [t159804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189794_ok]
  decide +kernel
def t159803 : CertTree := (.branch false t189791 [(2,t189792),(7,t189793)])
theorem t159803_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,6,0,2,8] [] [] t159803 = true := by
  dsimp only [t159803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189791_ok,t189792_ok,t189793_ok]
  decide +kernel
def t159802 : CertTree := (.advance 1 3 t189790)
theorem t159802_ok : checkTreeNode 11 72 12 [1,3,9,7,0,5,6,0,2,8] [] [] t159802 = true := by
  dsimp only [t159802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189790_ok]
  decide +kernel
def t159801 : CertTree := (.branch false t189786 [(2,t189787),(3,t189788),(6,t189789)])
theorem t159801_ok : checkTreeNode 11 72 12 [1,3,0,0,6,5,0,8,2,7] [] [] t159801 = true := by
  dsimp only [t159801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189786_ok,t189787_ok,t189788_ok,t189789_ok]
  decide +kernel
def t159800 : CertTree := (.branch false t189783 [(2,t189784),(7,t189785)])
theorem t159800_ok : checkTreeNode 11 72 12 [1,3,0,10,6,5,8,0,2,7] [] [] t159800 = true := by
  dsimp only [t159800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189783_ok,t189784_ok,t189785_ok]
  decide +kernel
def t159799 : CertTree := (.branch false t189780 [(2,t189781),(7,t189782)])
theorem t159799_ok : checkTreeNode 11 72 12 [1,3,0,8,6,5,10,0,2,7] [] [] t159799 = true := by
  dsimp only [t159799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189780_ok,t189781_ok,t189782_ok]
  decide +kernel
def t159798 : CertTree := (.branch false t189776 [(2,t189777),(3,t189778),(6,t189779)])
theorem t159798_ok : checkTreeNode 11 72 12 [1,3,0,0,6,5,0,7,2,8] [] [] t159798 = true := by
  dsimp only [t159798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189776_ok,t189777_ok,t189778_ok,t189779_ok]
  decide +kernel
def t159797 : CertTree := (.advance 5 7 t189775)
theorem t159797_ok : checkTreeNode 11 72 12 [1,3,0,9,6,5,7,0,2,8] [] [] t159797 = true := by
  dsimp only [t159797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189775_ok]
  decide +kernel
def t159796 : CertTree := (.branch false t189772 [(2,t189773),(7,t189774)])
theorem t159796_ok : checkTreeNode 11 72 12 [1,3,0,7,6,5,9,0,2,8] [] [] t159796 = true := by
  dsimp only [t159796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189772_ok,t189773_ok,t189774_ok]
  decide +kernel
def t123468 : CertTree := (.conflictDup 5 7 7 10)
theorem t123468_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,10,6,2,7] [] [] t123468 = true := by
  decide +kernel
def t123467 : CertTree := (.conflictDup 4 6 7 10)
theorem t123467_ok : checkTreeNode 11 72 11 [1,3,0,0,10,5,0,6,2,7] [] [] t123467 = true := by
  decide +kernel
def t123466 : CertTree := (.branch false t159812 [(2,t159813),(4,t159814),(6,t159815)])
theorem t123466_ok : checkTreeNode 11 72 11 [1,3,0,10,0,5,0,6,2,7] [] [] t123466 = true := by
  dsimp only [t123466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159812_ok,t159813_ok,t159814_ok,t159815_ok]
  decide +kernel
def t123465 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t123465_ok : checkTreeNode 11 72 11 [1,3,10,0,0,5,0,6,2,7] [] [] t123465 = true := by
  decide +kernel
def t123464 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t123464_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,0,6,2,7] [10] [] t123464 = true := by
  decide +kernel
def t123463 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t123463_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,10,6,2,9] [] [] t123463 = true := by
  decide +kernel
def t123462 : CertTree := (.conflictDup 3 5 7 10)
theorem t123462_ok : checkTreeNode 11 72 11 [1,3,0,10,7,5,0,6,2,9] [] [] t123462 = true := by
  decide +kernel
def t123461 : CertTree := (.dual 10000 [(3333,p 0x4473982108),(6667,p 0x2108)] [])
theorem t123461_ok : checkTreeNode 11 72 11 [1,3,10,0,7,5,0,6,2,9] [] [] t123461 = true := by
  decide +kernel
def t123460 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123460_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,0,6,2,9] [10] [] t123460 = true := by
  decide +kernel
def t123459 : CertTree := (.conflictDup 4 6 8 10)
theorem t123459_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,6,2,10] [] [] t123459 = true := by
  decide +kernel
def t123458 : CertTree := (.conflictDup 3 5 6 8)
theorem t123458_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,10,6,2,0] [] [] t123458 = true := by
  decide +kernel
def t123457 : CertTree := (.dual 5000 [(294,p 0xa94a48a520a94730839439c8),(1765,p 0x54a52439ce)] [])
theorem t123457_ok : checkTreeNode 11 72 11 [1,3,10,9,7,5,0,6,2,0] [] [] t123457 = true := by
  decide +kernel
def t123456 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123456_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,6,2,0] [10] [] t123456 = true := by
  decide +kernel
def t123455 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t123455_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,10,6,2,9] [] [] t123455 = true := by
  decide +kernel
def t123454 : CertTree := (.conflictDup 3 5 7 10)
theorem t123454_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,0,6,2,9] [] [] t123454 = true := by
  decide +kernel
def t123453 : CertTree := (.conflictDup 2 4 7 10)
theorem t123453_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,0,6,2,9] [] [] t123453 = true := by
  decide +kernel
def t123452 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123452_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,6,2,9] [10] [] t123452 = true := by
  decide +kernel
def t123451 : CertTree := (.branch false t159809 [(2,t159810),(6,t159811)])
theorem t123451_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,6,2,10] [] [] t123451 = true := by
  dsimp only [t123451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159809_ok,t159810_ok,t159811_ok]
  decide +kernel
def t123450 : CertTree := (.conflictDup 3 5 6 8)
theorem t123450_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,10,6,2,0] [] [] t123450 = true := by
  decide +kernel
def t123449 : CertTree := (.conflictDup 0 3 4 6)
theorem t123449_ok : checkTreeNode 11 72 11 [1,3,10,7,9,5,0,6,2,0] [] [] t123449 = true := by
  decide +kernel
def t123448 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123448_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,6,2,0] [10] [] t123448 = true := by
  decide +kernel
def t123447 : CertTree := (.conflictDup 4 7 7 10)
theorem t123447_ok : checkTreeNode 11 72 11 [1,3,0,0,8,5,6,10,2,7] [] [] t123447 = true := by
  decide +kernel
def t123446 : CertTree := (.advance 5 7 t159808)
theorem t123446_ok : checkTreeNode 11 72 11 [1,3,0,10,8,5,6,0,2,7] [] [] t123446 = true := by
  dsimp only [t123446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159808_ok]
  decide +kernel
def t123445 : CertTree := (.conflictDup 1 3 4 6)
theorem t123445_ok : checkTreeNode 11 72 11 [1,3,10,0,8,5,6,0,2,7] [] [] t123445 = true := by
  decide +kernel
def t123444 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t123444_ok : checkTreeNode 11 72 11 [1,3,0,0,8,5,6,0,2,7] [10] [] t123444 = true := by
  decide +kernel
def t123443 : CertTree := (.advance 5 7 t159807)
theorem t123443_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,6,10,2,7] [] [] t123443 = true := by
  dsimp only [t123443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159807_ok]
  decide +kernel
def t123442 : CertTree := (.advance 5 7 t159806)
theorem t123442_ok : checkTreeNode 11 72 11 [1,3,0,8,10,5,6,0,2,7] [] [] t123442 = true := by
  dsimp only [t123442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159806_ok]
  decide +kernel
def t123441 : CertTree := (.advance 5 7 t159805)
theorem t123441_ok : checkTreeNode 11 72 11 [1,3,10,8,0,5,6,0,2,7] [] [] t123441 = true := by
  dsimp only [t123441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159805_ok]
  decide +kernel
def t123440 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t123440_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,6,0,2,7] [10] [] t123440 = true := by
  decide +kernel
def t123439 : CertTree := (.advance 5 7 t159804)
theorem t123439_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,6,0,2,8] [] [] t123439 = true := by
  dsimp only [t123439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159804_ok]
  decide +kernel
def t123438 : CertTree := (.advance 5 7 t159803)
theorem t123438_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,6,0,2,8] [] [] t123438 = true := by
  dsimp only [t123438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159803_ok]
  decide +kernel
def t123437 : CertTree := (.advance 5 7 t159802)
theorem t123437_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,6,0,2,8] [] [] t123437 = true := by
  dsimp only [t123437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159802_ok]
  decide +kernel
def t123436 : CertTree := (.advance 4 6 t159801)
theorem t123436_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,0,8,2,7] [] [] t123436 = true := by
  dsimp only [t123436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159801_ok]
  decide +kernel
def t123435 : CertTree := (.conflictDup 4 7 7 10)
theorem t123435_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,8,10,2,7] [] [] t123435 = true := by
  decide +kernel
def t123434 : CertTree := (.advance 4 6 t159800)
theorem t123434_ok : checkTreeNode 11 72 11 [1,3,0,10,6,5,8,0,2,7] [] [] t123434 = true := by
  dsimp only [t123434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159800_ok]
  decide +kernel
def t123433 : CertTree := (.conflictDup 1 3 5 7)
theorem t123433_ok : checkTreeNode 11 72 11 [1,3,10,0,6,5,8,0,2,7] [] [] t123433 = true := by
  decide +kernel
def t123432 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t123432_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,8,0,2,7] [10] [] t123432 = true := by
  decide +kernel
def t123431 : CertTree := (.conflictDup 3 6 7 10)
theorem t123431_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,10,2,7] [] [] t123431 = true := by
  decide +kernel
def t123430 : CertTree := (.advance 4 6 t159799)
theorem t123430_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,10,0,2,7] [] [] t123430 = true := by
  dsimp only [t123430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159799_ok]
  decide +kernel
def t123429 : CertTree := (.conflictDup 0 3 3 5)
theorem t123429_ok : checkTreeNode 11 72 11 [1,3,10,8,6,5,0,0,2,7] [] [] t123429 = true := by
  decide +kernel
def t123428 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t123428_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,0,2,7] [10] [] t123428 = true := by
  decide +kernel
def t123427 : CertTree := (.advance 4 6 t159798)
theorem t123427_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,0,7,2,8] [] [] t123427 = true := by
  dsimp only [t123427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159798_ok]
  decide +kernel
def t123426 : CertTree := (.conflictDup 3 6 7 10)
theorem t123426_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,7,2,10] [] [] t123426 = true := by
  decide +kernel
def t123425 : CertTree := (.conflictDup 3 6 6 9)
theorem t123425_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,10,7,2,0] [] [] t123425 = true := by
  decide +kernel
def t123424 : CertTree := (.conflictDup 0 3 3 5)
theorem t123424_ok : checkTreeNode 11 72 11 [1,3,10,8,6,5,0,7,2,0] [] [] t123424 = true := by
  decide +kernel
def t123423 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123423_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,7,2,0] [10] [] t123423 = true := by
  decide +kernel
def t123422 : CertTree := (.advance 4 6 t159797)
theorem t123422_ok : checkTreeNode 11 72 11 [1,3,0,9,6,5,7,0,2,8] [] [] t123422 = true := by
  dsimp only [t123422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159797_ok]
  decide +kernel
def t123421 : CertTree := (.advance 4 6 t159796)
theorem t123421_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,9,0,2,8] [] [] t123421 = true := by
  dsimp only [t123421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159796_ok]
  decide +kernel
def t84762 : CertTree := (.branch false t123464 [(2,t123465),(3,t123466),(4,t123467),(6,t123468)])
theorem t84762_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,0,6,2,7] [] [] t84762 = true := by
  dsimp only [t84762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123464_ok,t123465_ok,t123466_ok,t123467_ok,t123468_ok]
  decide +kernel
def t84761 : CertTree := (.branch false t123460 [(2,t123461),(3,t123462),(6,t123463)])
theorem t84761_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,6,2,9] [] [] t84761 = true := by
  dsimp only [t84761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123460_ok,t123461_ok,t123462_ok,t123463_ok]
  decide +kernel
def t84760 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t84760_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,9,6,2,0] [] [] t84760 = true := by
  decide +kernel
def t84759 : CertTree := (.branch false t123456 [(2,t123457),(6,t123458),(9,t123459)])
theorem t84759_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,0,6,2,0] [] [] t84759 = true := by
  dsimp only [t84759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123456_ok,t123457_ok,t123458_ok,t123459_ok]
  decide +kernel
def t84758 : CertTree := (.conflictDup 1 3 4 6)
theorem t84758_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,0,6,2,0] [] [] t84758 = true := by
  decide +kernel
def t84757 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t84757_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,6,2,0] [9] [] t84757 = true := by
  decide +kernel
def t84756 : CertTree := (.branch false t123452 [(2,t123453),(4,t123454),(6,t123455)])
theorem t84756_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,6,2,9] [] [] t84756 = true := by
  dsimp only [t84756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123452_ok,t123453_ok,t123454_ok,t123455_ok]
  decide +kernel
def t84755 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t84755_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,9,6,2,0] [] [] t84755 = true := by
  decide +kernel
def t84754 : CertTree := (.branch false t123448 [(2,t123449),(6,t123450),(9,t123451)])
theorem t84754_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,0,6,2,0] [] [] t84754 = true := by
  dsimp only [t84754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123448_ok,t123449_ok,t123450_ok,t123451_ok]
  decide +kernel
def t84753 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a3148),(681,p 0x15294914a41320e61a3148),(1591,p 0x54a524529020e71a2948),(228,p 0x15294914a40739c314a),(227,p 0xa94a48a520294a)] [])
theorem t84753_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,0,6,2,0] [] [] t84753 = true := by
  decide +kernel
def t84752 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t84752_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,6,2,0] [9] [] t84752 = true := by
  decide +kernel
def t84751 : CertTree := (.branch false t123444 [(2,t123445),(3,t123446),(7,t123447)])
theorem t84751_ok : checkTreeNode 11 72 10 [1,3,0,0,8,5,6,0,2,7] [] [] t84751 = true := by
  dsimp only [t84751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123444_ok,t123445_ok,t123446_ok,t123447_ok]
  decide +kernel
def t84750 : CertTree := (.branch false t123440 [(2,t123441),(4,t123442),(7,t123443)])
theorem t84750_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,6,0,2,7] [] [] t84750 = true := by
  dsimp only [t84750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123440_ok,t123441_ok,t123442_ok,t123443_ok]
  decide +kernel
def t84749 : CertTree := (.conflictDup 5 7 7 9)
theorem t84749_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,6,9,2,8] [] [] t84749 = true := by
  decide +kernel
def t84748 : CertTree := (.advance 8 10 t123439)
theorem t84748_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,6,0,2,8] [] [] t84748 = true := by
  dsimp only [t84748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123439_ok]
  decide +kernel
def t84747 : CertTree := (.conflictDup 1 3 4 6)
theorem t84747_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,6,0,2,8] [] [] t84747 = true := by
  decide +kernel
def t84746 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t84746_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,6,0,2,8] [9] [] t84746 = true := by
  decide +kernel
def t84745 : CertTree := (.conflictDup 5 7 8 10)
theorem t84745_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,6,0,2,9] [] [] t84745 = true := by
  decide +kernel
def t84744 : CertTree := (.conflictDup 5 7 7 9)
theorem t84744_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,6,9,2,0] [] [] t84744 = true := by
  decide +kernel
def t84743 : CertTree := (.conflictDup 1 3 4 6)
theorem t84743_ok : checkTreeNode 11 72 10 [1,3,9,8,7,5,6,0,2,0] [] [] t84743 = true := by
  decide +kernel
def t84742 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84742_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,6,0,2,0] [9] [] t84742 = true := by
  decide +kernel
def t84741 : CertTree := (.conflictDup 5 7 7 9)
theorem t84741_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,9,2,8] [] [] t84741 = true := by
  decide +kernel
def t84740 : CertTree := (.advance 8 10 t123438)
theorem t84740_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,6,0,2,8] [] [] t84740 = true := by
  dsimp only [t84740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123438_ok]
  decide +kernel
def t84739 : CertTree := (.advance 8 10 t123437)
theorem t84739_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,6,0,2,8] [] [] t84739 = true := by
  dsimp only [t84739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123437_ok]
  decide +kernel
def t84738 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t84738_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,0,2,8] [9] [] t84738 = true := by
  decide +kernel
def t84737 : CertTree := (.conflictDup 5 7 8 10)
theorem t84737_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,6,0,2,9] [] [] t84737 = true := by
  decide +kernel
def t84736 : CertTree := (.conflictDup 5 7 7 9)
theorem t84736_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,6,9,2,0] [] [] t84736 = true := by
  decide +kernel
def t84735 : CertTree := (.conflictDup 1 4 4 7)
theorem t84735_ok : checkTreeNode 11 72 10 [1,3,9,7,8,5,6,0,2,0] [] [] t84735 = true := by
  decide +kernel
def t84734 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84734_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,6,0,2,0] [9] [] t84734 = true := by
  decide +kernel
def t84733 : CertTree := (.advance 7 9 t123436)
theorem t84733_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,8,2,7] [] [] t84733 = true := by
  dsimp only [t84733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123436_ok]
  decide +kernel
def t84732 : CertTree := (.branch false t123432 [(2,t123433),(3,t123434),(7,t123435)])
theorem t84732_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,8,0,2,7] [] [] t84732 = true := by
  dsimp only [t84732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123432_ok,t123433_ok,t123434_ok,t123435_ok]
  decide +kernel
def t84731 : CertTree := (.branch false t123428 [(2,t123429),(6,t123430),(7,t123431)])
theorem t84731_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,0,0,2,7] [] [] t84731 = true := by
  dsimp only [t84731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123428_ok,t123429_ok,t123430_ok,t123431_ok]
  decide +kernel
def t84730 : CertTree := (.advance 8 10 t123427)
theorem t84730_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,7,2,8] [] [] t84730 = true := by
  dsimp only [t84730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123427_ok]
  decide +kernel
def t84729 : CertTree := (.branch false t123423 [(2,t123424),(6,t123425),(9,t123426)])
theorem t84729_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,0,7,2,0] [] [] t84729 = true := by
  dsimp only [t84729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123423_ok,t123424_ok,t123425_ok,t123426_ok]
  decide +kernel
def t84728 : CertTree := (.conflictDup 4 6 7 9)
theorem t84728_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,7,9,2,8] [] [] t84728 = true := by
  decide +kernel
def t84727 : CertTree := (.advance 8 10 t123422)
theorem t84727_ok : checkTreeNode 11 72 10 [1,3,0,9,6,5,7,0,2,8] [] [] t84727 = true := by
  dsimp only [t84727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123422_ok]
  decide +kernel
def t84726 : CertTree := (.conflictDup 1 3 5 7)
theorem t84726_ok : checkTreeNode 11 72 10 [1,3,9,0,6,5,7,0,2,8] [] [] t84726 = true := by
  decide +kernel
def t84725 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t84725_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,7,0,2,8] [9] [] t84725 = true := by
  decide +kernel
def t84724 : CertTree := (.conflictDup 4 6 8 10)
theorem t84724_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,7,0,2,9] [] [] t84724 = true := by
  decide +kernel
def t84723 : CertTree := (.conflictDup 4 6 7 9)
theorem t84723_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,7,9,2,0] [] [] t84723 = true := by
  decide +kernel
def t84722 : CertTree := (.conflictDup 1 3 5 7)
theorem t84722_ok : checkTreeNode 11 72 10 [1,3,9,8,6,5,7,0,2,0] [] [] t84722 = true := by
  decide +kernel
def t84721 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84721_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,7,0,2,0] [9] [] t84721 = true := by
  decide +kernel
def t84720 : CertTree := (.conflictDup 4 6 7 9)
theorem t84720_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,9,2,8] [] [] t84720 = true := by
  decide +kernel
def t84719 : CertTree := (.advance 8 10 t123421)
theorem t84719_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,9,0,2,8] [] [] t84719 = true := by
  dsimp only [t84719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123421_ok]
  decide +kernel
def t84718 : CertTree := (.conflictDup 0 3 3 5)
theorem t84718_ok : checkTreeNode 11 72 10 [1,3,9,7,6,5,0,0,2,8] [] [] t84718 = true := by
  decide +kernel
def t84717 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t84717_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,0,2,8] [9] [] t84717 = true := by
  decide +kernel
def t84716 : CertTree := (.conflictDup 4 6 8 10)
theorem t84716_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,8,2,9] [] [] t84716 = true := by
  decide +kernel
def t84715 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84715_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,9,8,2,0] [] [] t84715 = true := by
  decide +kernel
def t84714 : CertTree := (.conflictDup 0 3 3 5)
theorem t84714_ok : checkTreeNode 11 72 10 [1,3,9,7,6,5,0,8,2,0] [] [] t84714 = true := by
  decide +kernel
def t84713 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t84713_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,8,2,0] [9] [] t84713 = true := by
  decide +kernel
def t50674 : CertTree := (.advance 8 10 t84762)
theorem t50674_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,0,6,2,7] [] [] t50674 = true := by
  dsimp only [t50674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84762_ok]
  decide +kernel
def t50673 : CertTree := (.branch false t84757 [(2,t84758),(3,t84759),(6,t84760),(9,t84761)])
theorem t50673_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,6,2,0] [] [] t50673 = true := by
  dsimp only [t50673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84757_ok,t84758_ok,t84759_ok,t84760_ok,t84761_ok]
  decide +kernel
def t50672 : CertTree := (.branch false t84752 [(2,t84753),(4,t84754),(6,t84755),(9,t84756)])
theorem t50672_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,6,2,0] [] [] t50672 = true := by
  dsimp only [t50672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84752_ok,t84753_ok,t84754_ok,t84755_ok,t84756_ok]
  decide +kernel
def t50671 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t50671_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,6,8,2,7] [] [] t50671 = true := by
  decide +kernel
def t50670 : CertTree := (.advance 8 10 t84751)
theorem t50670_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,6,0,2,7] [] [] t50670 = true := by
  dsimp only [t50670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84751_ok]
  decide +kernel
def t50669 : CertTree := (.advance 8 10 t84750)
theorem t50669_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,6,0,2,7] [] [] t50669 = true := by
  dsimp only [t50669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84750_ok]
  decide +kernel
def t50668 : CertTree := (.conflictDup 1 3 5 7)
theorem t50668_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,6,0,2,7] [] [] t50668 = true := by
  decide +kernel
def t50667 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t50667_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,6,0,2,7] [8] [] t50667 = true := by
  decide +kernel
def t50666 : CertTree := (.branch false t84746 [(2,t84747),(3,t84748),(7,t84749)])
theorem t50666_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,6,0,2,8] [] [] t50666 = true := by
  dsimp only [t50666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84746_ok,t84747_ok,t84748_ok,t84749_ok]
  decide +kernel
def t50665 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50665_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,6,8,2,0] [] [] t50665 = true := by
  decide +kernel
def t50664 : CertTree := (.branch false t84742 [(2,t84743),(7,t84744),(9,t84745)])
theorem t50664_ok : checkTreeNode 11 72 9 [1,3,0,8,7,5,6,0,2,0] [] [] t50664 = true := by
  dsimp only [t50664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84742_ok,t84743_ok,t84744_ok,t84745_ok]
  decide +kernel
def t50663 : CertTree := (.conflictDup 1 3 5 7)
theorem t50663_ok : checkTreeNode 11 72 9 [1,3,8,0,7,5,6,0,2,0] [] [] t50663 = true := by
  decide +kernel
def t50662 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50662_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,6,0,2,0] [8] [] t50662 = true := by
  decide +kernel
def t50661 : CertTree := (.branch false t84738 [(2,t84739),(4,t84740),(7,t84741)])
theorem t50661_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,6,0,2,8] [] [] t50661 = true := by
  dsimp only [t50661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84738_ok,t84739_ok,t84740_ok,t84741_ok]
  decide +kernel
def t50660 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50660_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,6,8,2,0] [] [] t50660 = true := by
  decide +kernel
def t50659 : CertTree := (.branch false t84734 [(2,t84735),(7,t84736),(9,t84737)])
theorem t50659_ok : checkTreeNode 11 72 9 [1,3,0,7,8,5,6,0,2,0] [] [] t50659 = true := by
  dsimp only [t50659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84734_ok,t84735_ok,t84736_ok,t84737_ok]
  decide +kernel
def t50658 : CertTree := (.conflictDup 1 3 5 7)
theorem t50658_ok : checkTreeNode 11 72 9 [1,3,8,7,0,5,6,0,2,0] [] [] t50658 = true := by
  decide +kernel
def t50657 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50657_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,6,0,2,0] [8] [] t50657 = true := by
  decide +kernel
def t50656 : CertTree := (.advance 8 10 t84733)
theorem t50656_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,8,2,7] [] [] t50656 = true := by
  dsimp only [t50656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84733_ok]
  decide +kernel
def t50655 : CertTree := (.advance 8 10 t84732)
theorem t50655_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,8,0,2,7] [] [] t50655 = true := by
  dsimp only [t50655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84732_ok]
  decide +kernel
def t50654 : CertTree := (.advance 8 10 t84731)
theorem t50654_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,0,0,2,7] [] [] t50654 = true := by
  dsimp only [t50654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84731_ok]
  decide +kernel
def t50653 : CertTree := (.conflictDup 1 3 4 6)
theorem t50653_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,0,0,2,7] [] [] t50653 = true := by
  decide +kernel
def t50652 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t50652_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,0,2,7] [8] [] t50652 = true := by
  decide +kernel
def t50651 : CertTree := (.advance 7 9 t84730)
theorem t50651_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,7,2,8] [] [] t50651 = true := by
  dsimp only [t50651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84730_ok]
  decide +kernel
def t50650 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50650_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,8,7,2,0] [] [] t50650 = true := by
  decide +kernel
def t50649 : CertTree := (.advance 7 9 t84729)
theorem t50649_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,0,7,2,0] [] [] t50649 = true := by
  dsimp only [t50649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84729_ok]
  decide +kernel
def t50648 : CertTree := (.conflictDup 1 3 4 6)
theorem t50648_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,0,7,2,0] [] [] t50648 = true := by
  decide +kernel
def t50647 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t50647_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,7,2,0] [8] [] t50647 = true := by
  decide +kernel
def t50646 : CertTree := (.branch false t84725 [(2,t84726),(3,t84727),(7,t84728)])
theorem t50646_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,7,0,2,8] [] [] t50646 = true := by
  dsimp only [t50646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84725_ok,t84726_ok,t84727_ok,t84728_ok]
  decide +kernel
def t50645 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50645_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,7,8,2,0] [] [] t50645 = true := by
  decide +kernel
def t50644 : CertTree := (.branch false t84721 [(2,t84722),(7,t84723),(9,t84724)])
theorem t50644_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,7,0,2,0] [] [] t50644 = true := by
  dsimp only [t50644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84721_ok,t84722_ok,t84723_ok,t84724_ok]
  decide +kernel
def t50643 : CertTree := (.conflictDup 0 3 5 7)
theorem t50643_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,7,0,2,0] [] [] t50643 = true := by
  decide +kernel
def t50642 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50642_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,7,0,2,0] [8] [] t50642 = true := by
  decide +kernel
def t50641 : CertTree := (.branch false t84717 [(2,t84718),(6,t84719),(7,t84720)])
theorem t50641_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,0,2,8] [] [] t50641 = true := by
  dsimp only [t50641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84717_ok,t84718_ok,t84719_ok,t84720_ok]
  decide +kernel
def t50640 : CertTree := (.branch false t84713 [(2,t84714),(6,t84715),(9,t84716)])
theorem t50640_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,8,2,0] [] [] t50640 = true := by
  dsimp only [t50640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84713_ok,t84714_ok,t84715_ok,t84716_ok]
  decide +kernel
def t50639 : CertTree := (.conflictDup 3 5 5 7)
theorem t50639_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,8,0,2,0] [] [] t50639 = true := by
  decide +kernel
def t50638 : CertTree := (.conflictDup 1 3 4 6)
theorem t50638_ok : checkTreeNode 11 72 9 [1,3,8,7,6,5,0,0,2,0] [] [] t50638 = true := by
  decide +kernel
def t50637 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50637_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,0,2,0] [8] [] t50637 = true := by
  decide +kernel
def t25958 : CertTree := (.advance 7 9 t50674)
theorem t25958_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,6,2,7] [] [] t25958 = true := by
  dsimp only [t25958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50674_ok]
  decide +kernel
def t25957 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t25957_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,7,6,2,0] [] [] t25957 = true := by
  decide +kernel
def t25956 : CertTree := (.advance 7 9 t50673)
theorem t25956_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,0,6,2,0] [] [] t25956 = true := by
  dsimp only [t25956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50673_ok]
  decide +kernel
def t25955 : CertTree := (.advance 7 9 t50672)
theorem t25955_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,0,6,2,0] [] [] t25955 = true := by
  dsimp only [t25955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50672_ok]
  decide +kernel
def t25954 : CertTree := (.dual 8 [(1,p 0x15294914a41324e61a68841842082102),(2,p 0x2a52921ce71a2108),(1,p 0x5294)] [])
theorem t25954_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,0,6,2,0] [] [] t25954 = true := by
  decide +kernel
def t25953 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t25953_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,6,2,0] [7] [] t25953 = true := by
  decide +kernel
def t25952 : CertTree := (.branch false t50667 [(2,t50668),(3,t50669),(4,t50670),(7,t50671)])
theorem t25952_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,6,0,2,7] [] [] t25952 = true := by
  dsimp only [t25952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50667_ok,t50668_ok,t50669_ok,t50670_ok,t50671_ok]
  decide +kernel
def t25951 : CertTree := (.dual 10001 [(455,p 0xa94a48a520528e34d24418820c2),(227,p 0x54a524529034d24418820c2),(454,p 0x54a524529034d24418818c2),(1591,p 0x2a529229481a58e18c4),(228,p 0x2a529229481a48e18c4),(227,p 0x2a52922948162108)] [])
theorem t25951_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,6,7,2,0] [] [] t25951 = true := by
  decide +kernel
def t25950 : CertTree := (.branch false t50662 [(2,t50663),(3,t50664),(7,t50665),(9,t50666)])
theorem t25950_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,6,0,2,0] [] [] t25950 = true := by
  dsimp only [t25950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50662_ok,t50663_ok,t50664_ok,t50665_ok,t50666_ok]
  decide +kernel
def t25949 : CertTree := (.branch false t50657 [(2,t50658),(4,t50659),(7,t50660),(9,t50661)])
theorem t25949_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,6,0,2,0] [] [] t25949 = true := by
  dsimp only [t25949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50657_ok,t50658_ok,t50659_ok,t50660_ok,t50661_ok]
  decide +kernel
def t25948 : CertTree := (.conflictDup 0 3 5 7)
theorem t25948_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,6,0,2,0] [] [] t25948 = true := by
  decide +kernel
def t25947 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t25947_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,6,0,2,0] [7] [] t25947 = true := by
  decide +kernel
def t25946 : CertTree := (.branch false t50652 [(2,t50653),(3,t50654),(6,t50655),(7,t50656)])
theorem t25946_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,0,2,7] [] [] t25946 = true := by
  dsimp only [t25946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50652_ok,t50653_ok,t50654_ok,t50655_ok,t50656_ok]
  decide +kernel
def t25945 : CertTree := (.branch false t50647 [(2,t50648),(3,t50649),(6,t50650),(9,t50651)])
theorem t25945_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,7,2,0] [] [] t25945 = true := by
  dsimp only [t25945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50647_ok,t50648_ok,t50649_ok,t50650_ok,t50651_ok]
  decide +kernel
def t25944 : CertTree := (.branch false t50642 [(2,t50643),(3,t50644),(7,t50645),(9,t50646)])
theorem t25944_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,7,0,2,0] [] [] t25944 = true := by
  dsimp only [t25944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50642_ok,t50643_ok,t50644_ok,t50645_ok,t50646_ok]
  decide +kernel
def t25943 : CertTree := (.branch false t50637 [(2,t50638),(6,t50639),(7,t50640),(9,t50641)])
theorem t25943_ok : checkTreeNode 11 72 8 [1,3,0,7,6,5,0,0,2,0] [] [] t25943 = true := by
  dsimp only [t25943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50637_ok,t50638_ok,t50639_ok,t50640_ok,t50641_ok]
  decide +kernel
def t25942 : CertTree := (.conflictDup 0 3 4 6)
theorem t25942_ok : checkTreeNode 11 72 8 [1,3,7,0,6,5,0,0,2,0] [] [] t25942 = true := by
  decide +kernel
def t25941 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t25941_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,0,2,0] [7] [] t25941 = true := by
  decide +kernel
def t10524 : CertTree := (.branch false t25953 [(2,t25954),(3,t25955),(4,t25956),(6,t25957),(9,t25958)])
theorem t10524_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,6,2,0] [] [] t10524 = true := by
  dsimp only [t10524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25953_ok,t25954_ok,t25955_ok,t25956_ok,t25957_ok,t25958_ok]
  decide +kernel
def t10523 : CertTree := (.branch false t25947 [(2,t25948),(3,t25949),(4,t25950),(7,t25951),(9,t25952)])
theorem t10523_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,6,0,2,0] [] [] t10523 = true := by
  dsimp only [t10523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25947_ok,t25948_ok,t25949_ok,t25950_ok,t25951_ok,t25952_ok]
  decide +kernel
def t10522 : CertTree := (.branch false t25941 [(2,t25942),(3,t25943),(6,t25944),(7,t25945),(9,t25946)])
theorem t10522_ok : checkTreeNode 11 72 7 [1,3,0,0,6,5,0,0,2,0] [] [] t10522 = true := by
  dsimp only [t10522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25941_ok,t25942_ok,t25943_ok,t25944_ok,t25945_ok,t25946_ok]
  decide +kernel
end Pure11L72
