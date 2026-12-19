import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230302 : CertTree := (.conflictDup 1 4 4 9)
theorem t230302_ok : checkTreeNode 11 72 18 [4,7,17,8,1,13,6,10,2,3] [] [] t230302 = true := by
  decide +kernel
def t230301 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230301_ok : checkTreeNode 11 72 18 [4,7,0,8,1,13,6,10,2,3] [17] [] t230301 = true := by
  decide +kernel
def t229789 : CertTree := (.branch false t230301 [(2,t230302)])
theorem t229789_ok : checkTreeNode 11 72 17 [4,7,0,8,1,13,6,10,2,3] [] [] t229789 = true := by
  dsimp only [t229789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230301_ok,t230302_ok]
  decide +kernel
def t229788 : CertTree := (.conflictDup 2 4 7 10)
theorem t229788_ok : checkTreeNode 11 72 17 [4,9,10,11,1,6,8,16,2,3] [] [] t229788 = true := by
  decide +kernel
def t229787 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229787_ok : checkTreeNode 11 72 17 [4,9,10,11,1,6,8,0,2,3] [16] [] t229787 = true := by
  decide +kernel
def t228387 : CertTree := (.advance 6 8 t229789)
theorem t228387_ok : checkTreeNode 11 72 16 [4,7,0,8,1,13,6,10,2,3] [] [] t228387 = true := by
  dsimp only [t228387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229789_ok]
  decide +kernel
def t228386 : CertTree := (.branch false t229787 [(7,t229788)])
theorem t228386_ok : checkTreeNode 11 72 16 [4,9,10,11,1,6,8,0,2,3] [] [] t228386 = true := by
  dsimp only [t228386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229787_ok,t229788_ok]
  decide +kernel
def t225592 : CertTree := (.conflictDup 2 4 7 10)
theorem t225592_ok : checkTreeNode 11 72 15 [4,9,12,7,1,10,6,14,2,3] [] [] t225592 = true := by
  decide +kernel
def t225591 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225591_ok : checkTreeNode 11 72 15 [4,9,12,7,1,10,6,0,2,3] [14] [] t225591 = true := by
  decide +kernel
def t225590 : CertTree := (.advance 7 10 t228387)
theorem t225590_ok : checkTreeNode 11 72 15 [4,7,0,8,1,13,6,10,2,3] [] [] t225590 = true := by
  dsimp only [t225590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228387_ok]
  decide +kernel
def t225589 : CertTree := (.advance 4 7 t228386)
theorem t225589_ok : checkTreeNode 11 72 15 [4,9,10,11,1,6,8,0,2,3] [] [] t225589 = true := by
  dsimp only [t225589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228386_ok]
  decide +kernel
def t225588 : CertTree := (.conflictDup 4 7 7 9)
theorem t225588_ok : checkTreeNode 11 72 15 [4,8,13,10,1,6,9,14,2,3] [] [] t225588 = true := by
  decide +kernel
def t225587 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225587_ok : checkTreeNode 11 72 15 [4,8,13,10,1,6,9,0,2,3] [14] [] t225587 = true := by
  decide +kernel
def t225586 : CertTree := (.conflictDup 3 6 7 9)
theorem t225586_ok : checkTreeNode 11 72 15 [4,8,13,9,1,6,11,14,2,3] [] [] t225586 = true := by
  decide +kernel
def t225585 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225585_ok : checkTreeNode 11 72 15 [4,8,13,9,1,6,11,0,2,3] [14] [] t225585 = true := by
  decide +kernel
def t225584 : CertTree := (.conflictDup 0 4 6 10)
theorem t225584_ok : checkTreeNode 11 72 15 [4,8,11,9,1,6,14,13,2,3] [] [] t225584 = true := by
  decide +kernel
def t225583 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t225583_ok : checkTreeNode 11 72 15 [4,8,11,9,1,6,0,13,2,3] [14] [] t225583 = true := by
  decide +kernel
def t219872 : CertTree := (.conflictDup 3 6 6 10)
theorem t219872_ok : checkTreeNode 11 72 14 [4,0,7,13,1,9,12,6,2,3] [] [] t219872 = true := by
  decide +kernel
def t219871 : CertTree := (.conflictDup 1 3 6 9)
theorem t219871_ok : checkTreeNode 11 72 14 [4,13,7,0,1,9,12,6,2,3] [] [] t219871 = true := by
  decide +kernel
def t219870 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t219870_ok : checkTreeNode 11 72 14 [4,0,7,0,1,9,12,6,2,3] [13] [] t219870 = true := by
  decide +kernel
def t219869 : CertTree := (.conflictDup 1 3 6 8)
theorem t219869_ok : checkTreeNode 11 72 14 [4,12,7,0,1,9,13,6,2,3] [] [] t219869 = true := by
  decide +kernel
def t219868 : CertTree := (.conflictDup 0 3 3 6)
theorem t219868_ok : checkTreeNode 11 72 14 [4,12,7,13,1,9,0,6,2,3] [] [] t219868 = true := by
  decide +kernel
def t219867 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t219867_ok : checkTreeNode 11 72 14 [4,12,7,0,1,9,0,6,2,3] [13] [] t219867 = true := by
  decide +kernel
def t219866 : CertTree := (.branch false t225591 [(7,t225592)])
theorem t219866_ok : checkTreeNode 11 72 14 [4,9,12,7,1,10,6,0,2,3] [] [] t219866 = true := by
  dsimp only [t219866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225591_ok,t225592_ok]
  decide +kernel
def t219865 : CertTree := (.advance 4 6 t225590)
theorem t219865_ok : checkTreeNode 11 72 14 [4,7,0,8,1,13,6,10,2,3] [] [] t219865 = true := by
  dsimp only [t219865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225590_ok]
  decide +kernel
def t219864 : CertTree := (.conflictDup 2 4 6 10)
theorem t219864_ok : checkTreeNode 11 72 14 [4,7,13,8,1,0,6,10,2,3] [] [] t219864 = true := by
  decide +kernel
def t219863 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219863_ok : checkTreeNode 11 72 14 [4,7,0,8,1,0,6,10,2,3] [13] [] t219863 = true := by
  decide +kernel
def t219862 : CertTree := (.advance 5 7 t225589)
theorem t219862_ok : checkTreeNode 11 72 14 [4,9,10,11,1,6,8,0,2,3] [] [] t219862 = true := by
  dsimp only [t219862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225589_ok]
  decide +kernel
def t219861 : CertTree := (.conflictDup 0 3 6 8)
theorem t219861_ok : checkTreeNode 11 72 14 [4,8,10,0,1,6,13,9,2,3] [] [] t219861 = true := by
  decide +kernel
def t219860 : CertTree := (.conflictDup 3 5 7 10)
theorem t219860_ok : checkTreeNode 11 72 14 [4,8,10,13,1,6,0,9,2,3] [] [] t219860 = true := by
  decide +kernel
def t219859 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t219859_ok : checkTreeNode 11 72 14 [4,8,10,0,1,6,0,9,2,3] [13] [] t219859 = true := by
  decide +kernel
def t219858 : CertTree := (.conflictDup 5 7 7 9)
theorem t219858_ok : checkTreeNode 11 72 14 [4,8,0,10,1,6,9,13,2,3] [] [] t219858 = true := by
  decide +kernel
def t219857 : CertTree := (.branch false t225587 [(7,t225588)])
theorem t219857_ok : checkTreeNode 11 72 14 [4,8,13,10,1,6,9,0,2,3] [] [] t219857 = true := by
  dsimp only [t219857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225587_ok,t225588_ok]
  decide +kernel
def t219856 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219856_ok : checkTreeNode 11 72 14 [4,8,0,10,1,6,9,0,2,3] [13] [] t219856 = true := by
  decide +kernel
def t219855 : CertTree := (.conflictDup 4 7 7 10)
theorem t219855_ok : checkTreeNode 11 72 14 [4,8,0,9,1,6,11,13,2,3] [] [] t219855 = true := by
  decide +kernel
def t219854 : CertTree := (.branch false t225585 [(7,t225586)])
theorem t219854_ok : checkTreeNode 11 72 14 [4,8,13,9,1,6,11,0,2,3] [] [] t219854 = true := by
  dsimp only [t219854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225585_ok,t225586_ok]
  decide +kernel
def t219853 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219853_ok : checkTreeNode 11 72 14 [4,8,0,9,1,6,11,0,2,3] [13] [] t219853 = true := by
  decide +kernel
def t219852 : CertTree := (.branch false t225583 [(6,t225584)])
theorem t219852_ok : checkTreeNode 11 72 14 [4,8,11,9,1,6,0,13,2,3] [] [] t219852 = true := by
  dsimp only [t219852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225583_ok,t225584_ok]
  decide +kernel
def t219851 : CertTree := (.conflictDup 1 3 5 7)
theorem t219851_ok : checkTreeNode 11 72 14 [4,8,11,9,1,6,13,0,2,3] [] [] t219851 = true := by
  decide +kernel
def t219850 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t219850_ok : checkTreeNode 11 72 14 [4,8,11,9,1,6,0,0,2,3] [13] [] t219850 = true := by
  decide +kernel
def t206898 : CertTree := (.branch false t219870 [(1,t219871),(3,t219872)])
theorem t206898_ok : checkTreeNode 11 72 13 [4,0,7,0,1,9,12,6,2,3] [] [] t206898 = true := by
  dsimp only [t206898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219870_ok,t219871_ok,t219872_ok]
  decide +kernel
def t206897 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t206897_ok : checkTreeNode 11 72 13 [4,0,7,12,1,9,0,6,2,3] [] [] t206897 = true := by
  decide +kernel
def t206896 : CertTree := (.branch false t219867 [(3,t219868),(6,t219869)])
theorem t206896_ok : checkTreeNode 11 72 13 [4,12,7,0,1,9,0,6,2,3] [] [] t206896 = true := by
  dsimp only [t206896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219867_ok,t219868_ok,t219869_ok]
  decide +kernel
def t206895 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t206895_ok : checkTreeNode 11 72 13 [4,0,7,0,1,9,0,6,2,3] [12] [] t206895 = true := by
  decide +kernel
def t206894 : CertTree := (.conflictDup 4 7 7 10)
theorem t206894_ok : checkTreeNode 11 72 13 [4,9,0,7,1,10,6,12,2,3] [] [] t206894 = true := by
  decide +kernel
def t206893 : CertTree := (.advance 0 2 t219866)
theorem t206893_ok : checkTreeNode 11 72 13 [4,9,12,7,1,10,6,0,2,3] [] [] t206893 = true := by
  dsimp only [t206893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219866_ok]
  decide +kernel
def t206892 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206892_ok : checkTreeNode 11 72 13 [4,9,0,7,1,10,6,0,2,3] [12] [] t206892 = true := by
  decide +kernel
def t206891 : CertTree := (.conflictDup 1 3 7 10)
theorem t206891_ok : checkTreeNode 11 72 13 [4,7,10,0,1,8,6,12,2,3] [] [] t206891 = true := by
  decide +kernel
def t206890 : CertTree := (.conflictDup 0 3 3 6)
theorem t206890_ok : checkTreeNode 11 72 13 [4,7,10,12,1,8,6,0,2,3] [] [] t206890 = true := by
  decide +kernel
def t206889 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t206889_ok : checkTreeNode 11 72 13 [4,7,10,0,1,8,6,0,2,3] [12] [] t206889 = true := by
  decide +kernel
def t206888 : CertTree := (.branch false t219863 [(2,t219864),(5,t219865)])
theorem t206888_ok : checkTreeNode 11 72 13 [4,7,0,8,1,0,6,10,2,3] [] [] t206888 = true := by
  dsimp only [t206888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219863_ok,t219864_ok,t219865_ok]
  decide +kernel
def t206887 : CertTree := (.conflictDup 1 3 7 10)
theorem t206887_ok : checkTreeNode 11 72 13 [4,7,10,8,1,0,6,12,2,3] [] [] t206887 = true := by
  decide +kernel
def t206886 : CertTree := (.conflictDup 2 4 5 7)
theorem t206886_ok : checkTreeNode 11 72 13 [4,7,10,8,1,12,6,0,2,3] [] [] t206886 = true := by
  decide +kernel
def t206885 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206885_ok : checkTreeNode 11 72 13 [4,7,10,8,1,0,6,0,2,3] [12] [] t206885 = true := by
  decide +kernel
def t206884 : CertTree := (.conflictDup 2 4 7 10)
theorem t206884_ok : checkTreeNode 11 72 13 [4,7,8,9,1,0,6,12,2,3] [] [] t206884 = true := by
  decide +kernel
def t206883 : CertTree := (.conflictDup 2 5 5 7)
theorem t206883_ok : checkTreeNode 11 72 13 [4,7,8,9,1,12,6,0,2,3] [] [] t206883 = true := by
  decide +kernel
def t206882 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206882_ok : checkTreeNode 11 72 13 [4,7,8,9,1,0,6,0,2,3] [12] [] t206882 = true := by
  decide +kernel
def t206881 : CertTree := (.conflictDup 1 3 6 8)
theorem t206881_ok : checkTreeNode 11 72 13 [4,11,9,0,1,6,12,8,2,3] [] [] t206881 = true := by
  decide +kernel
def t206880 : CertTree := (.conflictDup 3 5 7 10)
theorem t206880_ok : checkTreeNode 11 72 13 [4,11,9,12,1,6,0,8,2,3] [] [] t206880 = true := by
  decide +kernel
def t206879 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206879_ok : checkTreeNode 11 72 13 [4,11,9,0,1,6,0,8,2,3] [12] [] t206879 = true := by
  decide +kernel
def t206878 : CertTree := (.conflictDup 3 6 7 10)
theorem t206878_ok : checkTreeNode 11 72 13 [4,9,0,10,1,6,8,12,2,3] [] [] t206878 = true := by
  decide +kernel
def t206877 : CertTree := (.conflictDup 0 3 3 7)
theorem t206877_ok : checkTreeNode 11 72 13 [4,9,12,10,1,6,8,0,2,3] [] [] t206877 = true := by
  decide +kernel
def t206876 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206876_ok : checkTreeNode 11 72 13 [4,9,0,10,1,6,8,0,2,3] [12] [] t206876 = true := by
  decide +kernel
def t206875 : CertTree := (.advance 0 2 t219862)
theorem t206875_ok : checkTreeNode 11 72 13 [4,9,10,11,1,6,8,0,2,3] [] [] t206875 = true := by
  dsimp only [t206875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219862_ok]
  decide +kernel
def t206874 : CertTree := (.conflictDup 5 7 7 10)
theorem t206874_ok : checkTreeNode 11 72 13 [4,10,0,8,1,6,11,12,2,3] [] [] t206874 = true := by
  decide +kernel
def t206873 : CertTree := (.conflictDup 0 3 3 7)
theorem t206873_ok : checkTreeNode 11 72 13 [4,10,12,8,1,6,11,0,2,3] [] [] t206873 = true := by
  decide +kernel
def t206872 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206872_ok : checkTreeNode 11 72 13 [4,10,0,8,1,6,11,0,2,3] [12] [] t206872 = true := by
  decide +kernel
def t206871 : CertTree := (.conflictDup 0 2 7 9)
theorem t206871_ok : checkTreeNode 11 72 13 [4,10,11,8,1,6,0,12,2,3] [] [] t206871 = true := by
  decide +kernel
def t206870 : CertTree := (.conflictDup 2 4 4 7)
theorem t206870_ok : checkTreeNode 11 72 13 [4,10,11,8,1,6,12,0,2,3] [] [] t206870 = true := by
  decide +kernel
def t206869 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t206869_ok : checkTreeNode 11 72 13 [4,10,11,8,1,6,0,0,2,3] [12] [] t206869 = true := by
  decide +kernel
def t206868 : CertTree := (.branch false t219859 [(3,t219860),(6,t219861)])
theorem t206868_ok : checkTreeNode 11 72 13 [4,8,10,0,1,6,0,9,2,3] [] [] t206868 = true := by
  dsimp only [t206868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219859_ok,t219860_ok,t219861_ok]
  decide +kernel
def t206867 : CertTree := (.branch false t219856 [(2,t219857),(7,t219858)])
theorem t206867_ok : checkTreeNode 11 72 13 [4,8,0,10,1,6,9,0,2,3] [] [] t206867 = true := by
  dsimp only [t206867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219856_ok,t219857_ok,t219858_ok]
  decide +kernel
def t206866 : CertTree := (.branch false t219853 [(2,t219854),(7,t219855)])
theorem t206866_ok : checkTreeNode 11 72 13 [4,8,0,9,1,6,11,0,2,3] [] [] t206866 = true := by
  dsimp only [t206866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219853_ok,t219854_ok,t219855_ok]
  decide +kernel
def t206865 : CertTree := (.branch false t219850 [(6,t219851),(7,t219852)])
theorem t206865_ok : checkTreeNode 11 72 13 [4,8,11,9,1,6,0,0,2,3] [] [] t206865 = true := by
  dsimp only [t206865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219850_ok,t219851_ok,t219852_ok]
  decide +kernel
def t182320 : CertTree := (.branch false t206895 [(1,t206896),(3,t206897),(6,t206898)])
theorem t182320_ok : checkTreeNode 11 72 12 [4,0,7,0,1,9,0,6,2,3] [] [] t182320 = true := by
  dsimp only [t182320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206895_ok,t206896_ok,t206897_ok,t206898_ok]
  decide +kernel
def t182319 : CertTree := (.conflictDup 2 4 7 10)
theorem t182319_ok : checkTreeNode 11 72 12 [4,10,9,7,1,0,6,11,2,3] [] [] t182319 = true := by
  decide +kernel
def t182318 : CertTree := (.conflictDup 2 5 5 7)
theorem t182318_ok : checkTreeNode 11 72 12 [4,10,9,7,1,11,6,0,2,3] [] [] t182318 = true := by
  decide +kernel
def t182317 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182317_ok : checkTreeNode 11 72 12 [4,10,9,7,1,0,6,0,2,3] [11] [] t182317 = true := by
  decide +kernel
def t182316 : CertTree := (.conflictDup 4 6 7 9)
theorem t182316_ok : checkTreeNode 11 72 12 [4,9,0,7,1,11,6,10,2,3] [] [] t182316 = true := by
  decide +kernel
def t182315 : CertTree := (.conflictDup 2 4 6 9)
theorem t182315_ok : checkTreeNode 11 72 12 [4,9,11,7,1,0,6,10,2,3] [] [] t182315 = true := by
  decide +kernel
def t182314 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182314_ok : checkTreeNode 11 72 12 [4,9,0,7,1,0,6,10,2,3] [11] [] t182314 = true := by
  decide +kernel
def t182313 : CertTree := (.branch false t206892 [(2,t206893),(7,t206894)])
theorem t182313_ok : checkTreeNode 11 72 12 [4,9,0,7,1,10,6,0,2,3] [] [] t182313 = true := by
  dsimp only [t182313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206892_ok,t206893_ok,t206894_ok]
  decide +kernel
def t182312 : CertTree := (.conflictDup 0 2 7 9)
theorem t182312_ok : checkTreeNode 11 72 12 [4,9,10,7,1,0,6,11,2,3] [] [] t182312 = true := by
  decide +kernel
def t182311 : CertTree := (.conflictDup 2 4 5 7)
theorem t182311_ok : checkTreeNode 11 72 12 [4,9,10,7,1,11,6,0,2,3] [] [] t182311 = true := by
  decide +kernel
def t182310 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182310_ok : checkTreeNode 11 72 12 [4,9,10,7,1,0,6,0,2,3] [11] [] t182310 = true := by
  decide +kernel
def t182309 : CertTree := (.conflictDup 2 5 7 10)
theorem t182309_ok : checkTreeNode 11 72 12 [4,10,7,8,1,0,6,11,2,3] [] [] t182309 = true := by
  decide +kernel
def t182308 : CertTree := (.conflictDup 1 3 5 7)
theorem t182308_ok : checkTreeNode 11 72 12 [4,10,7,8,1,11,6,0,2,3] [] [] t182308 = true := by
  decide +kernel
def t182307 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182307_ok : checkTreeNode 11 72 12 [4,10,7,8,1,0,6,0,2,3] [11] [] t182307 = true := by
  decide +kernel
def t182306 : CertTree := (.conflictDup 2 4 7 10)
theorem t182306_ok : checkTreeNode 11 72 12 [4,8,7,9,1,0,6,11,2,3] [] [] t182306 = true := by
  decide +kernel
def t182305 : CertTree := (.conflictDup 2 5 5 7)
theorem t182305_ok : checkTreeNode 11 72 12 [4,8,7,9,1,11,6,0,2,3] [] [] t182305 = true := by
  decide +kernel
def t182304 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182304_ok : checkTreeNode 11 72 12 [4,8,7,9,1,0,6,0,2,3] [11] [] t182304 = true := by
  decide +kernel
def t182303 : CertTree := (.branch false t206889 [(3,t206890),(7,t206891)])
theorem t182303_ok : checkTreeNode 11 72 12 [4,7,10,0,1,8,6,0,2,3] [] [] t182303 = true := by
  dsimp only [t182303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206889_ok,t206890_ok,t206891_ok]
  decide +kernel
def t182302 : CertTree := (.advance 7 9 t206888)
theorem t182302_ok : checkTreeNode 11 72 12 [4,7,0,8,1,0,6,10,2,3] [] [] t182302 = true := by
  dsimp only [t182302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206888_ok]
  decide +kernel
def t182301 : CertTree := (.branch false t206885 [(5,t206886),(7,t206887)])
theorem t182301_ok : checkTreeNode 11 72 12 [4,7,10,8,1,0,6,0,2,3] [] [] t182301 = true := by
  dsimp only [t182301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206885_ok,t206886_ok,t206887_ok]
  decide +kernel
def t182300 : CertTree := (.branch false t206882 [(5,t206883),(7,t206884)])
theorem t182300_ok : checkTreeNode 11 72 12 [4,7,8,9,1,0,6,0,2,3] [] [] t182300 = true := by
  dsimp only [t182300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206882_ok,t206883_ok,t206884_ok]
  decide +kernel
def t182299 : CertTree := (.dual 5 [(1,p 0xd14830e1882)] [])
theorem t182299_ok : checkTreeNode 11 72 12 [4,0,9,0,1,6,11,8,2,3] [] [] t182299 = true := by
  decide +kernel
def t182298 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t182298_ok : checkTreeNode 11 72 12 [4,0,9,11,1,6,0,8,2,3] [] [] t182298 = true := by
  decide +kernel
def t182297 : CertTree := (.branch false t206879 [(3,t206880),(6,t206881)])
theorem t182297_ok : checkTreeNode 11 72 12 [4,11,9,0,1,6,0,8,2,3] [] [] t182297 = true := by
  dsimp only [t182297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206879_ok,t206880_ok,t206881_ok]
  decide +kernel
def t182296 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182296_ok : checkTreeNode 11 72 12 [4,0,9,0,1,6,0,8,2,3] [11] [] t182296 = true := by
  decide +kernel
def t182295 : CertTree := (.branch false t206876 [(2,t206877),(7,t206878)])
theorem t182295_ok : checkTreeNode 11 72 12 [4,9,0,10,1,6,8,0,2,3] [] [] t182295 = true := by
  dsimp only [t182295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206876_ok,t206877_ok,t206878_ok]
  decide +kernel
def t182294 : CertTree := (.conflictDup 0 2 7 9)
theorem t182294_ok : checkTreeNode 11 72 12 [4,9,10,0,1,6,8,11,2,3] [] [] t182294 = true := by
  decide +kernel
def t182293 : CertTree := (.advance 3 5 t206875)
theorem t182293_ok : checkTreeNode 11 72 12 [4,9,10,11,1,6,8,0,2,3] [] [] t182293 = true := by
  dsimp only [t182293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206875_ok]
  decide +kernel
def t182292 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182292_ok : checkTreeNode 11 72 12 [4,9,10,0,1,6,8,0,2,3] [11] [] t182292 = true := by
  decide +kernel
def t182291 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t182291_ok : checkTreeNode 11 72 12 [4,10,0,8,1,6,0,11,2,3] [] [] t182291 = true := by
  decide +kernel
def t182290 : CertTree := (.branch false t206872 [(2,t206873),(7,t206874)])
theorem t182290_ok : checkTreeNode 11 72 12 [4,10,0,8,1,6,11,0,2,3] [] [] t182290 = true := by
  dsimp only [t182290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206872_ok,t206873_ok,t206874_ok]
  decide +kernel
def t182289 : CertTree := (.branch false t206869 [(6,t206870),(7,t206871)])
theorem t182289_ok : checkTreeNode 11 72 12 [4,10,11,8,1,6,0,0,2,3] [] [] t182289 = true := by
  dsimp only [t182289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206869_ok,t206870_ok,t206871_ok]
  decide +kernel
def t182288 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t182288_ok : checkTreeNode 11 72 12 [4,10,0,8,1,6,0,0,2,3] [11] [] t182288 = true := by
  decide +kernel
def t182287 : CertTree := (.conflictDup 4 7 7 10)
theorem t182287_ok : checkTreeNode 11 72 12 [4,10,8,0,1,6,9,11,2,3] [] [] t182287 = true := by
  decide +kernel
def t182286 : CertTree := (.conflictDup 1 3 3 6)
theorem t182286_ok : checkTreeNode 11 72 12 [4,10,8,11,1,6,9,0,2,3] [] [] t182286 = true := by
  decide +kernel
def t182285 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182285_ok : checkTreeNode 11 72 12 [4,10,8,0,1,6,9,0,2,3] [11] [] t182285 = true := by
  decide +kernel
def t182284 : CertTree := (.conflictDup 0 3 6 8)
theorem t182284_ok : checkTreeNode 11 72 12 [4,9,8,0,1,6,11,10,2,3] [] [] t182284 = true := by
  decide +kernel
def t182283 : CertTree := (.conflictDup 3 5 7 9)
theorem t182283_ok : checkTreeNode 11 72 12 [4,9,8,11,1,6,0,10,2,3] [] [] t182283 = true := by
  decide +kernel
def t182282 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t182282_ok : checkTreeNode 11 72 12 [4,9,8,0,1,6,0,10,2,3] [11] [] t182282 = true := by
  decide +kernel
def t182281 : CertTree := (.advance 0 2 t206868)
theorem t182281_ok : checkTreeNode 11 72 12 [4,8,10,0,1,6,0,9,2,3] [] [] t182281 = true := by
  dsimp only [t182281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206868_ok]
  decide +kernel
def t182280 : CertTree := (.advance 0 2 t206867)
theorem t182280_ok : checkTreeNode 11 72 12 [4,8,0,10,1,6,9,0,2,3] [] [] t182280 = true := by
  dsimp only [t182280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206867_ok]
  decide +kernel
def t182279 : CertTree := (.conflictDup 4 7 7 10)
theorem t182279_ok : checkTreeNode 11 72 12 [4,8,10,0,1,6,9,11,2,3] [] [] t182279 = true := by
  decide +kernel
def t182278 : CertTree := (.conflictDup 1 3 3 6)
theorem t182278_ok : checkTreeNode 11 72 12 [4,8,10,11,1,6,9,0,2,3] [] [] t182278 = true := by
  decide +kernel
def t182277 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182277_ok : checkTreeNode 11 72 12 [4,8,10,0,1,6,9,0,2,3] [11] [] t182277 = true := by
  decide +kernel
def t182276 : CertTree := (.conflictDup 3 6 7 10)
theorem t182276_ok : checkTreeNode 11 72 12 [4,8,0,9,1,6,0,11,2,3] [] [] t182276 = true := by
  decide +kernel
def t182275 : CertTree := (.advance 0 2 t206866)
theorem t182275_ok : checkTreeNode 11 72 12 [4,8,0,9,1,6,11,0,2,3] [] [] t182275 = true := by
  dsimp only [t182275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206866_ok]
  decide +kernel
def t182274 : CertTree := (.advance 0 2 t206865)
theorem t182274_ok : checkTreeNode 11 72 12 [4,8,11,9,1,6,0,0,2,3] [] [] t182274 = true := by
  dsimp only [t182274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206865_ok]
  decide +kernel
def t182273 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t182273_ok : checkTreeNode 11 72 12 [4,8,0,9,1,6,0,0,2,3] [11] [] t182273 = true := by
  decide +kernel
def t149213 : CertTree := (.advance 7 10 t182320)
theorem t149213_ok : checkTreeNode 11 72 11 [4,0,7,0,1,9,0,6,2,3] [] [] t149213 = true := by
  dsimp only [t149213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182320_ok]
  decide +kernel
def t149212 : CertTree := (.conflictDup 1 3 6 8)
theorem t149212_ok : checkTreeNode 11 72 11 [4,9,7,0,1,0,10,6,2,3] [] [] t149212 = true := by
  decide +kernel
def t149211 : CertTree := (.conflictDup 4 6 7 10)
theorem t149211_ok : checkTreeNode 11 72 11 [4,9,7,0,1,10,0,6,2,3] [] [] t149211 = true := by
  decide +kernel
def t149210 : CertTree := (.conflictDup 3 5 7 10)
theorem t149210_ok : checkTreeNode 11 72 11 [4,9,7,10,1,0,0,6,2,3] [] [] t149210 = true := by
  decide +kernel
def t149209 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t149209_ok : checkTreeNode 11 72 11 [4,9,7,0,1,0,0,6,2,3] [10] [] t149209 = true := by
  decide +kernel
def t149208 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t149208_ok : checkTreeNode 11 72 11 [4,0,9,0,1,7,6,10,2,3] [] [] t149208 = true := by
  decide +kernel
def t149207 : CertTree := (.dual 9996 [(714,p 0xa94838a418520a25041a3082),(715,p 0x1084)] [])
theorem t149207_ok : checkTreeNode 11 72 11 [4,0,9,10,1,7,6,0,2,3] [] [] t149207 = true := by
  decide +kernel
def t149206 : CertTree := (.conflictDup 0 2 4 7)
theorem t149206_ok : checkTreeNode 11 72 11 [4,10,9,0,1,7,6,0,2,3] [] [] t149206 = true := by
  decide +kernel
def t149205 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149205_ok : checkTreeNode 11 72 11 [4,0,9,0,1,7,6,0,2,3] [10] [] t149205 = true := by
  decide +kernel
def t149204 : CertTree := (.conflictDup 4 6 7 9)
theorem t149204_ok : checkTreeNode 11 72 11 [4,0,0,7,1,10,6,9,2,3] [] [] t149204 = true := by
  decide +kernel
def t149203 : CertTree := (.conflictDup 2 4 6 9)
theorem t149203_ok : checkTreeNode 11 72 11 [4,0,10,7,1,0,6,9,2,3] [] [] t149203 = true := by
  decide +kernel
def t149202 : CertTree := (.conflictDup 0 2 7 10)
theorem t149202_ok : checkTreeNode 11 72 11 [4,10,0,7,1,0,6,9,2,3] [] [] t149202 = true := by
  decide +kernel
def t149201 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149201_ok : checkTreeNode 11 72 11 [4,0,0,7,1,0,6,9,2,3] [10] [] t149201 = true := by
  decide +kernel
def t149200 : CertTree := (.conflictDup 2 4 6 8)
theorem t149200_ok : checkTreeNode 11 72 11 [4,0,9,7,1,0,6,10,2,3] [] [] t149200 = true := by
  decide +kernel
def t149199 : CertTree := (.conflictDup 2 4 5 7)
theorem t149199_ok : checkTreeNode 11 72 11 [4,0,9,7,1,10,6,0,2,3] [] [] t149199 = true := by
  decide +kernel
def t149198 : CertTree := (.branch false t182317 [(5,t182318),(7,t182319)])
theorem t149198_ok : checkTreeNode 11 72 11 [4,10,9,7,1,0,6,0,2,3] [] [] t149198 = true := by
  dsimp only [t149198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182317_ok,t182318_ok,t182319_ok]
  decide +kernel
def t149197 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149197_ok : checkTreeNode 11 72 11 [4,0,9,7,1,0,6,0,2,3] [10] [] t149197 = true := by
  decide +kernel
def t149196 : CertTree := (.branch false t182314 [(2,t182315),(5,t182316)])
theorem t149196_ok : checkTreeNode 11 72 11 [4,9,0,7,1,0,6,10,2,3] [] [] t149196 = true := by
  dsimp only [t149196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182314_ok,t182315_ok,t182316_ok]
  decide +kernel
def t149195 : CertTree := (.advance 4 6 t182313)
theorem t149195_ok : checkTreeNode 11 72 11 [4,9,0,7,1,10,6,0,2,3] [] [] t149195 = true := by
  dsimp only [t149195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182313_ok]
  decide +kernel
def t149194 : CertTree := (.branch false t182310 [(5,t182311),(7,t182312)])
theorem t149194_ok : checkTreeNode 11 72 11 [4,9,10,7,1,0,6,0,2,3] [] [] t149194 = true := by
  dsimp only [t149194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182310_ok,t182311_ok,t182312_ok]
  decide +kernel
def t149193 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t149193_ok : checkTreeNode 11 72 11 [4,9,0,7,1,0,6,0,2,3] [10] [] t149193 = true := by
  decide +kernel
def t149192 : CertTree := (.conflictDup 4 7 7 10)
theorem t149192_ok : checkTreeNode 11 72 11 [4,0,7,0,1,8,6,10,2,3] [] [] t149192 = true := by
  decide +kernel
def t149191 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a3082),(1667,p 0x1084)] [])
theorem t149191_ok : checkTreeNode 11 72 11 [4,0,7,10,1,8,6,0,2,3] [] [] t149191 = true := by
  decide +kernel
def t149190 : CertTree := (.conflictDup 0 2 5 7)
theorem t149190_ok : checkTreeNode 11 72 11 [4,10,7,0,1,8,6,0,2,3] [] [] t149190 = true := by
  decide +kernel
def t149189 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149189_ok : checkTreeNode 11 72 11 [4,0,7,0,1,8,6,0,2,3] [10] [] t149189 = true := by
  decide +kernel
def t149188 : CertTree := (.conflictDup 2 4 7 10)
theorem t149188_ok : checkTreeNode 11 72 11 [4,0,7,8,1,0,6,10,2,3] [] [] t149188 = true := by
  decide +kernel
def t149187 : CertTree := (.conflictDup 2 5 5 7)
theorem t149187_ok : checkTreeNode 11 72 11 [4,0,7,8,1,10,6,0,2,3] [] [] t149187 = true := by
  decide +kernel
def t149186 : CertTree := (.branch false t182307 [(5,t182308),(7,t182309)])
theorem t149186_ok : checkTreeNode 11 72 11 [4,10,7,8,1,0,6,0,2,3] [] [] t149186 = true := by
  dsimp only [t149186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182307_ok,t182308_ok,t182309_ok]
  decide +kernel
def t149185 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149185_ok : checkTreeNode 11 72 11 [4,0,7,8,1,0,6,0,2,3] [10] [] t149185 = true := by
  decide +kernel
def t149184 : CertTree := (.branch false t182304 [(5,t182305),(7,t182306)])
theorem t149184_ok : checkTreeNode 11 72 11 [4,8,7,9,1,0,6,0,2,3] [] [] t149184 = true := by
  dsimp only [t149184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182304_ok,t182305_ok,t182306_ok]
  decide +kernel
def t149183 : CertTree := (.conflictDup 4 7 7 10)
theorem t149183_ok : checkTreeNode 11 72 11 [4,7,0,0,1,8,6,10,2,3] [] [] t149183 = true := by
  decide +kernel
def t149182 : CertTree := (.conflictDup 0 2 3 5)
theorem t149182_ok : checkTreeNode 11 72 11 [4,7,0,10,1,8,6,0,2,3] [] [] t149182 = true := by
  decide +kernel
def t149181 : CertTree := (.advance 0 2 t182303)
theorem t149181_ok : checkTreeNode 11 72 11 [4,7,10,0,1,8,6,0,2,3] [] [] t149181 = true := by
  dsimp only [t149181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182303_ok]
  decide +kernel
def t149180 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t149180_ok : checkTreeNode 11 72 11 [4,7,0,0,1,8,6,0,2,3] [10] [] t149180 = true := by
  decide +kernel
def t149179 : CertTree := (.advance 0 2 t182302)
theorem t149179_ok : checkTreeNode 11 72 11 [4,7,0,8,1,0,6,10,2,3] [] [] t149179 = true := by
  dsimp only [t149179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182302_ok]
  decide +kernel
def t149178 : CertTree := (.conflictDup 0 2 4 6)
theorem t149178_ok : checkTreeNode 11 72 11 [4,7,0,8,1,10,6,0,2,3] [] [] t149178 = true := by
  decide +kernel
def t149177 : CertTree := (.advance 0 2 t182301)
theorem t149177_ok : checkTreeNode 11 72 11 [4,7,10,8,1,0,6,0,2,3] [] [] t149177 = true := by
  dsimp only [t149177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182301_ok]
  decide +kernel
def t149176 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t149176_ok : checkTreeNode 11 72 11 [4,7,0,8,1,0,6,0,2,3] [10] [] t149176 = true := by
  decide +kernel
def t149175 : CertTree := (.advance 0 2 t182300)
theorem t149175_ok : checkTreeNode 11 72 11 [4,7,8,9,1,0,6,0,2,3] [] [] t149175 = true := by
  dsimp only [t149175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182300_ok]
  decide +kernel
def t149174 : CertTree := (.branch false t182296 [(1,t182297),(3,t182298),(6,t182299)])
theorem t149174_ok : checkTreeNode 11 72 11 [4,0,9,0,1,6,0,8,2,3] [] [] t149174 = true := by
  dsimp only [t149174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182296_ok,t182297_ok,t182298_ok,t182299_ok]
  decide +kernel
def t149173 : CertTree := (.conflictDup 4 7 7 10)
theorem t149173_ok : checkTreeNode 11 72 11 [4,0,9,0,1,6,8,10,2,3] [] [] t149173 = true := by
  decide +kernel
def t149172 : CertTree := (.dual 9996 [(714,p 0xa94838a418520a25041a3082),(715,p 0x1084)] [])
theorem t149172_ok : checkTreeNode 11 72 11 [4,0,9,10,1,6,8,0,2,3] [] [] t149172 = true := by
  decide +kernel
def t149171 : CertTree := (.conflictDup 0 2 5 7)
theorem t149171_ok : checkTreeNode 11 72 11 [4,10,9,0,1,6,8,0,2,3] [] [] t149171 = true := by
  decide +kernel
def t149170 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149170_ok : checkTreeNode 11 72 11 [4,0,9,0,1,6,8,0,2,3] [10] [] t149170 = true := by
  decide +kernel
def t149169 : CertTree := (.conflictDup 4 7 7 10)
theorem t149169_ok : checkTreeNode 11 72 11 [4,9,0,0,1,6,8,10,2,3] [] [] t149169 = true := by
  decide +kernel
def t149168 : CertTree := (.advance 3 5 t182295)
theorem t149168_ok : checkTreeNode 11 72 11 [4,9,0,10,1,6,8,0,2,3] [] [] t149168 = true := by
  dsimp only [t149168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182295_ok]
  decide +kernel
def t149167 : CertTree := (.branch false t182292 [(3,t182293),(7,t182294)])
theorem t149167_ok : checkTreeNode 11 72 11 [4,9,10,0,1,6,8,0,2,3] [] [] t149167 = true := by
  dsimp only [t149167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182292_ok,t182293_ok,t182294_ok]
  decide +kernel
def t149166 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t149166_ok : checkTreeNode 11 72 11 [4,9,0,0,1,6,8,0,2,3] [10] [] t149166 = true := by
  decide +kernel
def t149165 : CertTree := (.conflictDup 3 6 7 10)
theorem t149165_ok : checkTreeNode 11 72 11 [4,0,0,8,1,6,0,10,2,3] [] [] t149165 = true := by
  decide +kernel
def t149164 : CertTree := (.dual 9997 [(714,p 0x2a520e290614828941079a3082),(715,p 0xe1084)] [])
theorem t149164_ok : checkTreeNode 11 72 11 [4,0,0,8,1,6,10,0,2,3] [] [] t149164 = true := by
  decide +kernel
def t149163 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t149163_ok : checkTreeNode 11 72 11 [4,0,10,8,1,6,0,0,2,3] [] [] t149163 = true := by
  decide +kernel
def t149162 : CertTree := (.branch false t182288 [(2,t182289),(6,t182290),(7,t182291)])
theorem t149162_ok : checkTreeNode 11 72 11 [4,10,0,8,1,6,0,0,2,3] [] [] t149162 = true := by
  dsimp only [t149162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182288_ok,t182289_ok,t182290_ok,t182291_ok]
  decide +kernel
def t149161 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t149161_ok : checkTreeNode 11 72 11 [4,0,0,8,1,6,0,0,2,3] [10] [] t149161 = true := by
  decide +kernel
def t149160 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149160_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,10,9,2,3] [] [] t149160 = true := by
  decide +kernel
def t149159 : CertTree := (.conflictDup 3 5 7 9)
theorem t149159_ok : checkTreeNode 11 72 11 [4,0,8,10,1,6,0,9,2,3] [] [] t149159 = true := by
  decide +kernel
def t149158 : CertTree := (.conflictDup 0 2 7 10)
theorem t149158_ok : checkTreeNode 11 72 11 [4,10,8,0,1,6,0,9,2,3] [] [] t149158 = true := by
  decide +kernel
def t149157 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149157_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,0,9,2,3] [10] [] t149157 = true := by
  decide +kernel
def t149156 : CertTree := (.conflictDup 5 7 7 10)
theorem t149156_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,9,10,2,3] [] [] t149156 = true := by
  decide +kernel
def t149155 : CertTree := (.dual 9996 [(714,p 0xa94838a418520a25041a3082),(715,p 0x1084)] [])
theorem t149155_ok : checkTreeNode 11 72 11 [4,0,8,10,1,6,9,0,2,3] [] [] t149155 = true := by
  decide +kernel
def t149154 : CertTree := (.branch false t182285 [(3,t182286),(7,t182287)])
theorem t149154_ok : checkTreeNode 11 72 11 [4,10,8,0,1,6,9,0,2,3] [] [] t149154 = true := by
  dsimp only [t149154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182285_ok,t182286_ok,t182287_ok]
  decide +kernel
def t149153 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149153_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,9,0,2,3] [10] [] t149153 = true := by
  decide +kernel
def t149152 : CertTree := (.branch false t182282 [(3,t182283),(6,t182284)])
theorem t149152_ok : checkTreeNode 11 72 11 [4,9,8,0,1,6,0,10,2,3] [] [] t149152 = true := by
  dsimp only [t149152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182282_ok,t182283_ok,t182284_ok]
  decide +kernel
def t149151 : CertTree := (.conflictDup 1 3 4 7)
theorem t149151_ok : checkTreeNode 11 72 11 [4,9,8,0,1,6,10,0,2,3] [] [] t149151 = true := by
  decide +kernel
def t149150 : CertTree := (.conflictDup 1 3 3 6)
theorem t149150_ok : checkTreeNode 11 72 11 [4,9,8,10,1,6,0,0,2,3] [] [] t149150 = true := by
  decide +kernel
def t149149 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149149_ok : checkTreeNode 11 72 11 [4,9,8,0,1,6,0,0,2,3] [10] [] t149149 = true := by
  decide +kernel
def t149148 : CertTree := (.dual 2 [(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t149148_ok : checkTreeNode 11 72 11 [4,8,0,0,1,6,10,9,2,3] [] [] t149148 = true := by
  decide +kernel
def t149147 : CertTree := (.conflictDup 3 5 7 9)
theorem t149147_ok : checkTreeNode 11 72 11 [4,8,0,10,1,6,0,9,2,3] [] [] t149147 = true := by
  decide +kernel
def t149146 : CertTree := (.advance 7 9 t182281)
theorem t149146_ok : checkTreeNode 11 72 11 [4,8,10,0,1,6,0,9,2,3] [] [] t149146 = true := by
  dsimp only [t149146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182281_ok]
  decide +kernel
def t149145 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149145_ok : checkTreeNode 11 72 11 [4,8,0,0,1,6,0,9,2,3] [10] [] t149145 = true := by
  decide +kernel
def t149144 : CertTree := (.conflictDup 5 7 7 10)
theorem t149144_ok : checkTreeNode 11 72 11 [4,8,0,0,1,6,9,10,2,3] [] [] t149144 = true := by
  decide +kernel
def t149143 : CertTree := (.advance 3 5 t182280)
theorem t149143_ok : checkTreeNode 11 72 11 [4,8,0,10,1,6,9,0,2,3] [] [] t149143 = true := by
  dsimp only [t149143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182280_ok]
  decide +kernel
def t149142 : CertTree := (.branch false t182277 [(3,t182278),(7,t182279)])
theorem t149142_ok : checkTreeNode 11 72 11 [4,8,10,0,1,6,9,0,2,3] [] [] t149142 = true := by
  dsimp only [t149142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182277_ok,t182278_ok,t182279_ok]
  decide +kernel
def t149141 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t149141_ok : checkTreeNode 11 72 11 [4,8,0,0,1,6,9,0,2,3] [10] [] t149141 = true := by
  decide +kernel
def t149140 : CertTree := (.branch false t182273 [(2,t182274),(6,t182275),(7,t182276)])
theorem t149140_ok : checkTreeNode 11 72 11 [4,8,0,9,1,6,0,0,2,3] [] [] t149140 = true := by
  dsimp only [t149140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182273_ok,t182274_ok,t182275_ok,t182276_ok]
  decide +kernel
def t149139 : CertTree := (.conflictDup 0 2 7 9)
theorem t149139_ok : checkTreeNode 11 72 11 [4,8,9,0,1,6,0,10,2,3] [] [] t149139 = true := by
  decide +kernel
def t149138 : CertTree := (.conflictDup 1 3 4 7)
theorem t149138_ok : checkTreeNode 11 72 11 [4,8,9,0,1,6,10,0,2,3] [] [] t149138 = true := by
  decide +kernel
def t149137 : CertTree := (.conflictDup 1 3 3 6)
theorem t149137_ok : checkTreeNode 11 72 11 [4,8,9,10,1,6,0,0,2,3] [] [] t149137 = true := by
  decide +kernel
def t149136 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149136_ok : checkTreeNode 11 72 11 [4,8,9,0,1,6,0,0,2,3] [10] [] t149136 = true := by
  decide +kernel
def t110005 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t110005_ok : checkTreeNode 11 72 10 [4,0,7,0,1,0,9,6,2,3] [] [] t110005 = true := by
  decide +kernel
def t110004 : CertTree := (.advance 4 6 t149213)
theorem t110004_ok : checkTreeNode 11 72 10 [4,0,7,0,1,9,0,6,2,3] [] [] t110004 = true := by
  dsimp only [t110004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149213_ok]
  decide +kernel
def t110003 : CertTree := (.dual 9999 [(769,p 0xa9e398a18c40e1882),(769,p 0x54d18c50e1082),(2308,p 0x3cd18c50a1082)] [])
theorem t110003_ok : checkTreeNode 11 72 10 [4,0,7,9,1,0,0,6,2,3] [] [] t110003 = true := by
  decide +kernel
def t110002 : CertTree := (.branch false t149209 [(3,t149210),(5,t149211),(6,t149212)])
theorem t110002_ok : checkTreeNode 11 72 10 [4,9,7,0,1,0,0,6,2,3] [] [] t110002 = true := by
  dsimp only [t110002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149209_ok,t149210_ok,t149211_ok,t149212_ok]
  decide +kernel
def t110001 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t110001_ok : checkTreeNode 11 72 10 [4,0,7,0,1,0,0,6,2,3] [9] [] t110001 = true := by
  decide +kernel
def t110000 : CertTree := (.conflictDup 4 7 7 10)
theorem t110000_ok : checkTreeNode 11 72 10 [4,0,0,0,1,7,6,9,2,3] [] [] t110000 = true := by
  decide +kernel
def t109999 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t109999_ok : checkTreeNode 11 72 10 [4,0,0,9,1,7,6,0,2,3] [] [] t109999 = true := by
  decide +kernel
def t109998 : CertTree := (.branch false t149205 [(1,t149206),(3,t149207),(7,t149208)])
theorem t109998_ok : checkTreeNode 11 72 10 [4,0,9,0,1,7,6,0,2,3] [] [] t109998 = true := by
  dsimp only [t109998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149205_ok,t149206_ok,t149207_ok,t149208_ok]
  decide +kernel
def t109997 : CertTree := (.conflictDup 0 2 5 7)
theorem t109997_ok : checkTreeNode 11 72 10 [4,9,0,0,1,7,6,0,2,3] [] [] t109997 = true := by
  decide +kernel
def t109996 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t109996_ok : checkTreeNode 11 72 10 [4,0,0,0,1,7,6,0,2,3] [9] [] t109996 = true := by
  decide +kernel
def t109995 : CertTree := (.branch false t149201 [(1,t149202),(2,t149203),(5,t149204)])
theorem t109995_ok : checkTreeNode 11 72 10 [4,0,0,7,1,0,6,9,2,3] [] [] t109995 = true := by
  dsimp only [t109995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149201_ok,t149202_ok,t149203_ok,t149204_ok]
  decide +kernel
def t109994 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t109994_ok : checkTreeNode 11 72 10 [4,0,0,7,1,9,6,0,2,3] [] [] t109994 = true := by
  decide +kernel
def t109993 : CertTree := (.branch false t149197 [(1,t149198),(5,t149199),(7,t149200)])
theorem t109993_ok : checkTreeNode 11 72 10 [4,0,9,7,1,0,6,0,2,3] [] [] t109993 = true := by
  dsimp only [t109993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149197_ok,t149198_ok,t149199_ok,t149200_ok]
  decide +kernel
def t109992 : CertTree := (.branch false t149193 [(2,t149194),(5,t149195),(7,t149196)])
theorem t109992_ok : checkTreeNode 11 72 10 [4,9,0,7,1,0,6,0,2,3] [] [] t109992 = true := by
  dsimp only [t109992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149193_ok,t149194_ok,t149195_ok,t149196_ok]
  decide +kernel
def t109991 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t109991_ok : checkTreeNode 11 72 10 [4,0,0,7,1,0,6,0,2,3] [9] [] t109991 = true := by
  decide +kernel
def t109990 : CertTree := (.branch false t149189 [(1,t149190),(3,t149191),(7,t149192)])
theorem t109990_ok : checkTreeNode 11 72 10 [4,0,7,0,1,8,6,0,2,3] [] [] t109990 = true := by
  dsimp only [t109990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149189_ok,t149190_ok,t149191_ok,t149192_ok]
  decide +kernel
def t109989 : CertTree := (.branch false t149185 [(1,t149186),(5,t149187),(7,t149188)])
theorem t109989_ok : checkTreeNode 11 72 10 [4,0,7,8,1,0,6,0,2,3] [] [] t109989 = true := by
  dsimp only [t109989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149185_ok,t149186_ok,t149187_ok,t149188_ok]
  decide +kernel
def t109988 : CertTree := (.conflictDup 1 3 6 8)
theorem t109988_ok : checkTreeNode 11 72 10 [4,8,7,0,1,0,6,9,2,3] [] [] t109988 = true := by
  decide +kernel
def t109987 : CertTree := (.conflictDup 1 3 5 7)
theorem t109987_ok : checkTreeNode 11 72 10 [4,8,7,0,1,9,6,0,2,3] [] [] t109987 = true := by
  decide +kernel
def t109986 : CertTree := (.advance 3 5 t149184)
theorem t109986_ok : checkTreeNode 11 72 10 [4,8,7,9,1,0,6,0,2,3] [] [] t109986 = true := by
  dsimp only [t109986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149184_ok]
  decide +kernel
def t109985 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109985_ok : checkTreeNode 11 72 10 [4,8,7,0,1,0,6,0,2,3] [9] [] t109985 = true := by
  decide +kernel
def t109984 : CertTree := (.branch false t149180 [(2,t149181),(3,t149182),(7,t149183)])
theorem t109984_ok : checkTreeNode 11 72 10 [4,7,0,0,1,8,6,0,2,3] [] [] t109984 = true := by
  dsimp only [t109984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149180_ok,t149181_ok,t149182_ok,t149183_ok]
  decide +kernel
def t109983 : CertTree := (.branch false t149176 [(2,t149177),(5,t149178),(7,t149179)])
theorem t109983_ok : checkTreeNode 11 72 10 [4,7,0,8,1,0,6,0,2,3] [] [] t109983 = true := by
  dsimp only [t109983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149176_ok,t149177_ok,t149178_ok,t149179_ok]
  decide +kernel
def t109982 : CertTree := (.conflictDup 0 2 7 9)
theorem t109982_ok : checkTreeNode 11 72 10 [4,7,8,0,1,0,6,9,2,3] [] [] t109982 = true := by
  decide +kernel
def t109981 : CertTree := (.conflictDup 1 3 5 7)
theorem t109981_ok : checkTreeNode 11 72 10 [4,7,8,0,1,9,6,0,2,3] [] [] t109981 = true := by
  decide +kernel
def t109980 : CertTree := (.advance 3 5 t149175)
theorem t109980_ok : checkTreeNode 11 72 10 [4,7,8,9,1,0,6,0,2,3] [] [] t109980 = true := by
  dsimp only [t109980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149175_ok]
  decide +kernel
def t109979 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109979_ok : checkTreeNode 11 72 10 [4,7,8,0,1,0,6,0,2,3] [9] [] t109979 = true := by
  decide +kernel
def t109978 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t109978_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,9,8,2,3] [] [] t109978 = true := by
  decide +kernel
def t109977 : CertTree := (.conflictDup 3 5 7 9)
theorem t109977_ok : checkTreeNode 11 72 10 [4,0,0,9,1,6,0,8,2,3] [] [] t109977 = true := by
  decide +kernel
def t109976 : CertTree := (.advance 7 9 t149174)
theorem t109976_ok : checkTreeNode 11 72 10 [4,0,9,0,1,6,0,8,2,3] [] [] t109976 = true := by
  dsimp only [t109976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149174_ok]
  decide +kernel
def t109975 : CertTree := (.conflictDup 0 2 7 10)
theorem t109975_ok : checkTreeNode 11 72 10 [4,9,0,0,1,6,0,8,2,3] [] [] t109975 = true := by
  decide +kernel
def t109974 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t109974_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,0,8,2,3] [9] [] t109974 = true := by
  decide +kernel
def t109973 : CertTree := (.conflictDup 5 7 7 10)
theorem t109973_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,8,9,2,3] [] [] t109973 = true := by
  decide +kernel
def t109972 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t109972_ok : checkTreeNode 11 72 10 [4,0,0,9,1,6,8,0,2,3] [] [] t109972 = true := by
  decide +kernel
def t109971 : CertTree := (.branch false t149170 [(1,t149171),(3,t149172),(7,t149173)])
theorem t109971_ok : checkTreeNode 11 72 10 [4,0,9,0,1,6,8,0,2,3] [] [] t109971 = true := by
  dsimp only [t109971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149170_ok,t149171_ok,t149172_ok,t149173_ok]
  decide +kernel
def t109970 : CertTree := (.branch false t149166 [(2,t149167),(3,t149168),(7,t149169)])
theorem t109970_ok : checkTreeNode 11 72 10 [4,9,0,0,1,6,8,0,2,3] [] [] t109970 = true := by
  dsimp only [t109970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149166_ok,t149167_ok,t149168_ok,t149169_ok]
  decide +kernel
def t109969 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t109969_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,8,0,2,3] [9] [] t109969 = true := by
  decide +kernel
def t109968 : CertTree := (.branch false t149161 [(1,t149162),(2,t149163),(6,t149164),(7,t149165)])
theorem t109968_ok : checkTreeNode 11 72 10 [4,0,0,8,1,6,0,0,2,3] [] [] t109968 = true := by
  dsimp only [t109968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149161_ok,t149162_ok,t149163_ok,t149164_ok,t149165_ok]
  decide +kernel
def t109967 : CertTree := (.branch false t149157 [(1,t149158),(3,t149159),(6,t149160)])
theorem t109967_ok : checkTreeNode 11 72 10 [4,0,8,0,1,6,0,9,2,3] [] [] t109967 = true := by
  dsimp only [t109967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149157_ok,t149158_ok,t149159_ok,t149160_ok]
  decide +kernel
def t109966 : CertTree := (.branch false t149153 [(1,t149154),(3,t149155),(7,t149156)])
theorem t109966_ok : checkTreeNode 11 72 10 [4,0,8,0,1,6,9,0,2,3] [] [] t109966 = true := by
  dsimp only [t109966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149153_ok,t149154_ok,t149155_ok,t149156_ok]
  decide +kernel
def t109965 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t109965_ok : checkTreeNode 11 72 10 [4,0,8,9,1,6,0,0,2,3] [] [] t109965 = true := by
  decide +kernel
def t109964 : CertTree := (.branch false t149149 [(3,t149150),(6,t149151),(7,t149152)])
theorem t109964_ok : checkTreeNode 11 72 10 [4,9,8,0,1,6,0,0,2,3] [] [] t109964 = true := by
  dsimp only [t109964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149149_ok,t149150_ok,t149151_ok,t149152_ok]
  decide +kernel
def t109963 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109963_ok : checkTreeNode 11 72 10 [4,0,8,0,1,6,0,0,2,3] [9] [] t109963 = true := by
  decide +kernel
def t109962 : CertTree := (.branch false t149145 [(2,t149146),(3,t149147),(6,t149148)])
theorem t109962_ok : checkTreeNode 11 72 10 [4,8,0,0,1,6,0,9,2,3] [] [] t109962 = true := by
  dsimp only [t109962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149145_ok,t149146_ok,t149147_ok,t149148_ok]
  decide +kernel
def t109961 : CertTree := (.branch false t149141 [(2,t149142),(3,t149143),(7,t149144)])
theorem t109961_ok : checkTreeNode 11 72 10 [4,8,0,0,1,6,9,0,2,3] [] [] t109961 = true := by
  dsimp only [t109961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149141_ok,t149142_ok,t149143_ok,t149144_ok]
  decide +kernel
def t109960 : CertTree := (.advance 3 5 t149140)
theorem t109960_ok : checkTreeNode 11 72 10 [4,8,0,9,1,6,0,0,2,3] [] [] t109960 = true := by
  dsimp only [t109960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149140_ok]
  decide +kernel
def t109959 : CertTree := (.branch false t149136 [(3,t149137),(6,t149138),(7,t149139)])
theorem t109959_ok : checkTreeNode 11 72 10 [4,8,9,0,1,6,0,0,2,3] [] [] t109959 = true := by
  dsimp only [t109959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149136_ok,t149137_ok,t149138_ok,t149139_ok]
  decide +kernel
def t109958 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109958_ok : checkTreeNode 11 72 10 [4,8,0,0,1,6,0,0,2,3] [9] [] t109958 = true := by
  decide +kernel
def t70351 : CertTree := (.branch false t110001 [(1,t110002),(3,t110003),(5,t110004),(6,t110005)])
theorem t70351_ok : checkTreeNode 11 72 9 [4,0,7,0,1,0,0,6,2,3] [] [] t70351 = true := by
  dsimp only [t70351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110001_ok,t110002_ok,t110003_ok,t110004_ok,t110005_ok]
  decide +kernel
def t70350 : CertTree := (.branch false t109996 [(1,t109997),(2,t109998),(3,t109999),(7,t110000)])
theorem t70350_ok : checkTreeNode 11 72 9 [4,0,0,0,1,7,6,0,2,3] [] [] t70350 = true := by
  dsimp only [t70350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109996_ok,t109997_ok,t109998_ok,t109999_ok,t110000_ok]
  decide +kernel
def t70349 : CertTree := (.branch false t109991 [(1,t109992),(2,t109993),(5,t109994),(7,t109995)])
theorem t70349_ok : checkTreeNode 11 72 9 [4,0,0,7,1,0,6,0,2,3] [] [] t70349 = true := by
  dsimp only [t70349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109991_ok,t109992_ok,t109993_ok,t109994_ok,t109995_ok]
  decide +kernel
def t70348 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70348_ok : checkTreeNode 11 72 9 [4,0,7,0,1,0,6,8,2,3] [] [] t70348 = true := by
  decide +kernel
def t70347 : CertTree := (.advance 4 6 t109990)
theorem t70347_ok : checkTreeNode 11 72 9 [4,0,7,0,1,8,6,0,2,3] [] [] t70347 = true := by
  dsimp only [t70347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109990_ok]
  decide +kernel
def t70346 : CertTree := (.advance 3 5 t109989)
theorem t70346_ok : checkTreeNode 11 72 9 [4,0,7,8,1,0,6,0,2,3] [] [] t70346 = true := by
  dsimp only [t70346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109989_ok]
  decide +kernel
def t70345 : CertTree := (.branch false t109985 [(3,t109986),(5,t109987),(7,t109988)])
theorem t70345_ok : checkTreeNode 11 72 9 [4,8,7,0,1,0,6,0,2,3] [] [] t70345 = true := by
  dsimp only [t70345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109985_ok,t109986_ok,t109987_ok,t109988_ok]
  decide +kernel
def t70344 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70344_ok : checkTreeNode 11 72 9 [4,0,7,0,1,0,6,0,2,3] [8] [] t70344 = true := by
  decide +kernel
def t70343 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t70343_ok : checkTreeNode 11 72 9 [4,7,0,0,1,0,6,8,2,3] [] [] t70343 = true := by
  decide +kernel
def t70342 : CertTree := (.advance 4 6 t109984)
theorem t70342_ok : checkTreeNode 11 72 9 [4,7,0,0,1,8,6,0,2,3] [] [] t70342 = true := by
  dsimp only [t70342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109984_ok]
  decide +kernel
def t70341 : CertTree := (.advance 3 5 t109983)
theorem t70341_ok : checkTreeNode 11 72 9 [4,7,0,8,1,0,6,0,2,3] [] [] t70341 = true := by
  dsimp only [t70341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109983_ok]
  decide +kernel
def t70340 : CertTree := (.branch false t109979 [(3,t109980),(5,t109981),(7,t109982)])
theorem t70340_ok : checkTreeNode 11 72 9 [4,7,8,0,1,0,6,0,2,3] [] [] t70340 = true := by
  dsimp only [t70340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109979_ok,t109980_ok,t109981_ok,t109982_ok]
  decide +kernel
def t70339 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70339_ok : checkTreeNode 11 72 9 [4,7,0,0,1,0,6,0,2,3] [8] [] t70339 = true := by
  decide +kernel
def t70338 : CertTree := (.branch false t109974 [(1,t109975),(2,t109976),(3,t109977),(6,t109978)])
theorem t70338_ok : checkTreeNode 11 72 9 [4,0,0,0,1,6,0,8,2,3] [] [] t70338 = true := by
  dsimp only [t70338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109974_ok,t109975_ok,t109976_ok,t109977_ok,t109978_ok]
  decide +kernel
def t70337 : CertTree := (.branch false t109969 [(1,t109970),(2,t109971),(3,t109972),(7,t109973)])
theorem t70337_ok : checkTreeNode 11 72 9 [4,0,0,0,1,6,8,0,2,3] [] [] t70337 = true := by
  dsimp only [t70337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109969_ok,t109970_ok,t109971_ok,t109972_ok,t109973_ok]
  decide +kernel
def t70336 : CertTree := (.advance 3 5 t109968)
theorem t70336_ok : checkTreeNode 11 72 9 [4,0,0,8,1,6,0,0,2,3] [] [] t70336 = true := by
  dsimp only [t70336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109968_ok]
  decide +kernel
def t70335 : CertTree := (.branch false t109963 [(1,t109964),(3,t109965),(6,t109966),(7,t109967)])
theorem t70335_ok : checkTreeNode 11 72 9 [4,0,8,0,1,6,0,0,2,3] [] [] t70335 = true := by
  dsimp only [t70335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109963_ok,t109964_ok,t109965_ok,t109966_ok,t109967_ok]
  decide +kernel
def t70334 : CertTree := (.branch false t109958 [(2,t109959),(3,t109960),(6,t109961),(7,t109962)])
theorem t70334_ok : checkTreeNode 11 72 9 [4,8,0,0,1,6,0,0,2,3] [] [] t70334 = true := by
  dsimp only [t70334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109958_ok,t109959_ok,t109960_ok,t109961_ok,t109962_ok]
  decide +kernel
def t70333 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t70333_ok : checkTreeNode 11 72 9 [4,0,0,0,1,6,0,0,2,3] [8] [] t70333 = true := by
  decide +kernel
def t38545 : CertTree := (.dual 10001 [(741,p 0xf1cc51658e1882),(1111,p 0xf1cc51658e1082),(741,p 0xf18c51638e1082),(370,p 0x18c61638a1082),(370,p 0x10840a1082)] [])
theorem t38545_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,7,6,2,3] [] [] t38545 = true := by
  decide +kernel
def t38544 : CertTree := (.conflictDup 4 6 7 9)
theorem t38544_ok : checkTreeNode 11 72 8 [4,0,0,0,1,7,0,6,2,3] [] [] t38544 = true := by
  decide +kernel
def t38543 : CertTree := (.conflictDup 3 5 7 9)
theorem t38543_ok : checkTreeNode 11 72 8 [4,0,0,7,1,0,0,6,2,3] [] [] t38543 = true := by
  decide +kernel
def t38542 : CertTree := (.advance 7 9 t70351)
theorem t38542_ok : checkTreeNode 11 72 8 [4,0,7,0,1,0,0,6,2,3] [] [] t38542 = true := by
  dsimp only [t38542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70351_ok]
  decide +kernel
def t38541 : CertTree := (.conflictDup 0 2 7 10)
theorem t38541_ok : checkTreeNode 11 72 8 [4,7,0,0,1,0,0,6,2,3] [] [] t38541 = true := by
  decide +kernel
def t38540 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38540_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,0,6,2,3] [7] [] t38540 = true := by
  decide +kernel
def t38539 : CertTree := (.dual 10001 [(741,p 0xf1cc51658e1882),(1111,p 0xf1cc51658e1082),(741,p 0xf18c51638e1082),(370,p 0x18c61638a1082),(370,p 0x10840a1082)] [])
theorem t38539_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,6,7,2,3] [] [] t38539 = true := by
  decide +kernel
def t38538 : CertTree := (.advance 4 6 t70350)
theorem t38538_ok : checkTreeNode 11 72 8 [4,0,0,0,1,7,6,0,2,3] [] [] t38538 = true := by
  dsimp only [t38538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70350_ok]
  decide +kernel
def t38537 : CertTree := (.advance 3 5 t70349)
theorem t38537_ok : checkTreeNode 11 72 8 [4,0,0,7,1,0,6,0,2,3] [] [] t38537 = true := by
  dsimp only [t38537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70349_ok]
  decide +kernel
def t38536 : CertTree := (.branch false t70344 [(1,t70345),(3,t70346),(5,t70347),(7,t70348)])
theorem t38536_ok : checkTreeNode 11 72 8 [4,0,7,0,1,0,6,0,2,3] [] [] t38536 = true := by
  dsimp only [t38536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70344_ok,t70345_ok,t70346_ok,t70347_ok,t70348_ok]
  decide +kernel
def t38535 : CertTree := (.branch false t70339 [(2,t70340),(3,t70341),(5,t70342),(7,t70343)])
theorem t38535_ok : checkTreeNode 11 72 8 [4,7,0,0,1,0,6,0,2,3] [] [] t38535 = true := by
  dsimp only [t38535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70339_ok,t70340_ok,t70341_ok,t70342_ok,t70343_ok]
  decide +kernel
def t38534 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t38534_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,6,0,2,3] [7] [] t38534 = true := by
  decide +kernel
def t38533 : CertTree := (.branch false t70333 [(1,t70334),(2,t70335),(3,t70336),(6,t70337),(7,t70338)])
theorem t38533_ok : checkTreeNode 11 72 8 [4,0,0,0,1,6,0,0,2,3] [] [] t38533 = true := by
  dsimp only [t38533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70333_ok,t70334_ok,t70335_ok,t70336_ok,t70337_ok,t70338_ok]
  decide +kernel
def t18962 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18962_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,0,0,3,2] [6] [] t18962 = true := by
  decide +kernel
def t18487 : CertTree := (.branch false t38540 [(1,t38541),(2,t38542),(3,t38543),(5,t38544),(6,t38545)])
theorem t18487_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,0,6,2,3] [] [] t18487 = true := by
  dsimp only [t18487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38540_ok,t38541_ok,t38542_ok,t38543_ok,t38544_ok,t38545_ok]
  decide +kernel
def t18486 : CertTree := (.branch false t38534 [(1,t38535),(2,t38536),(3,t38537),(5,t38538),(7,t38539)])
theorem t18486_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,6,0,2,3] [] [] t18486 = true := by
  dsimp only [t18486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38534_ok,t38535_ok,t38536_ok,t38537_ok,t38538_ok,t38539_ok]
  decide +kernel
def t18485 : CertTree := (.advance 4 6 t38533)
theorem t18485_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,0,0,2,3] [] [] t18485 = true := by
  dsimp only [t18485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38533_ok]
  decide +kernel
end Pure11L72
