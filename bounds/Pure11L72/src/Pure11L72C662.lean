import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228618 : CertTree := (.conflictDup 2 6 6 10)
theorem t228618_ok : checkTreeNode 11 72 17 [1,8,16,3,2,10,14,6,7,4] [] [] t228618 = true := by
  decide +kernel
def t228617 : CertTree := (.dual 1 [] [])
theorem t228617_ok : checkTreeNode 11 72 17 [1,8,0,3,2,10,14,6,7,4] [16] [] t228617 = true := by
  decide +kernel
def t226087 : CertTree := (.branch false t228617 [(2,t228618)])
theorem t226087_ok : checkTreeNode 11 72 16 [1,8,0,3,2,10,14,6,7,4] [] [] t226087 = true := by
  dsimp only [t226087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228617_ok,t228618_ok]
  decide +kernel
def t220878 : CertTree := (.conflictDup 2 5 7 10)
theorem t220878_ok : checkTreeNode 11 72 15 [1,7,14,3,2,11,12,9,6,4] [] [] t220878 = true := by
  decide +kernel
def t220877 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220877_ok : checkTreeNode 11 72 15 [1,7,0,3,2,11,12,9,6,4] [14] [] t220877 = true := by
  decide +kernel
def t220876 : CertTree := (.advance 3 6 t226087)
theorem t220876_ok : checkTreeNode 11 72 15 [1,8,0,3,2,10,14,6,7,4] [] [] t220876 = true := by
  dsimp only [t220876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226087_ok]
  decide +kernel
def t220875 : CertTree := (.conflictDup 2 4 7 10)
theorem t220875_ok : checkTreeNode 11 72 15 [1,8,14,3,2,10,0,6,7,4] [] [] t220875 = true := by
  decide +kernel
def t220874 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220874_ok : checkTreeNode 11 72 15 [1,8,0,3,2,10,0,6,7,4] [14] [] t220874 = true := by
  decide +kernel
def t220873 : CertTree := (.conflictDup 0 4 6 9)
theorem t220873_ok : checkTreeNode 11 72 15 [1,8,14,3,2,10,6,13,7,4] [] [] t220873 = true := by
  decide +kernel
def t220872 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220872_ok : checkTreeNode 11 72 15 [1,8,0,3,2,10,6,13,7,4] [14] [] t220872 = true := by
  decide +kernel
def t220871 : CertTree := (.conflictDup 1 4 7 10)
theorem t220871_ok : checkTreeNode 11 72 15 [1,7,14,3,2,10,6,11,9,4] [] [] t220871 = true := by
  decide +kernel
def t220870 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220870_ok : checkTreeNode 11 72 15 [1,7,0,3,2,10,6,11,9,4] [14] [] t220870 = true := by
  decide +kernel
def t208956 : CertTree := (.conflictDup 2 6 6 10)
theorem t208956_ok : checkTreeNode 11 72 14 [1,7,13,3,2,12,11,9,6,4] [] [] t208956 = true := by
  decide +kernel
def t208955 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208955_ok : checkTreeNode 11 72 14 [1,7,0,3,2,12,11,9,6,4] [13] [] t208955 = true := by
  decide +kernel
def t208954 : CertTree := (.branch false t220877 [(2,t220878)])
theorem t208954_ok : checkTreeNode 11 72 14 [1,7,0,3,2,11,12,9,6,4] [] [] t208954 = true := by
  dsimp only [t208954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220877_ok,t220878_ok]
  decide +kernel
def t208953 : CertTree := (.branch false t220874 [(2,t220875),(6,t220876)])
theorem t208953_ok : checkTreeNode 11 72 14 [1,8,0,3,2,10,0,6,7,4] [] [] t208953 = true := by
  dsimp only [t208953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220874_ok,t220875_ok,t220876_ok]
  decide +kernel
def t208952 : CertTree := (.branch false t220872 [(2,t220873)])
theorem t208952_ok : checkTreeNode 11 72 14 [1,8,0,3,2,10,6,13,7,4] [] [] t208952 = true := by
  dsimp only [t208952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220872_ok,t220873_ok]
  decide +kernel
def t208951 : CertTree := (.conflictDup 2 4 5 7)
theorem t208951_ok : checkTreeNode 11 72 14 [1,8,13,3,2,10,6,0,7,4] [] [] t208951 = true := by
  decide +kernel
def t208950 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208950_ok : checkTreeNode 11 72 14 [1,8,0,3,2,10,6,0,7,4] [13] [] t208950 = true := by
  decide +kernel
def t208949 : CertTree := (.branch false t220870 [(2,t220871)])
theorem t208949_ok : checkTreeNode 11 72 14 [1,7,0,3,2,10,6,11,9,4] [] [] t208949 = true := by
  dsimp only [t208949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220870_ok,t220871_ok]
  decide +kernel
def t186234 : CertTree := (.conflictDup 3 6 7 10)
theorem t186234_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,11,7,6,4] [] [] t186234 = true := by
  decide +kernel
def t186233 : CertTree := (.conflictDup 2 5 7 10)
theorem t186233_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,11,7,6,4] [] [] t186233 = true := by
  decide +kernel
def t186232 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186232_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,11,7,6,4] [12] [] t186232 = true := by
  decide +kernel
def t186231 : CertTree := (.conflictDup 4 7 7 10)
theorem t186231_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,7,11,6,4] [] [] t186231 = true := by
  decide +kernel
def t186230 : CertTree := (.conflictDup 0 3 7 10)
theorem t186230_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,7,11,6,4] [] [] t186230 = true := by
  decide +kernel
def t186229 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186229_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,7,11,6,4] [12] [] t186229 = true := by
  decide +kernel
def t186228 : CertTree := (.conflictDup 5 7 7 9)
theorem t186228_ok : checkTreeNode 11 72 13 [1,8,0,3,2,11,7,12,6,4] [] [] t186228 = true := by
  decide +kernel
def t186227 : CertTree := (.conflictDup 1 3 4 7)
theorem t186227_ok : checkTreeNode 11 72 13 [1,8,12,3,2,11,7,0,6,4] [] [] t186227 = true := by
  decide +kernel
def t186226 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186226_ok : checkTreeNode 11 72 13 [1,8,0,3,2,11,7,0,6,4] [12] [] t186226 = true := by
  decide +kernel
def t186225 : CertTree := (.branch false t208955 [(2,t208956)])
theorem t186225_ok : checkTreeNode 11 72 13 [1,7,0,3,2,12,11,9,6,4] [] [] t186225 = true := by
  dsimp only [t186225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208955_ok,t208956_ok]
  decide +kernel
def t186224 : CertTree := (.conflictDup 1 3 7 10)
theorem t186224_ok : checkTreeNode 11 72 13 [1,7,12,3,2,0,11,9,6,4] [] [] t186224 = true := by
  decide +kernel
def t186223 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t186223_ok : checkTreeNode 11 72 13 [1,7,0,3,2,0,11,9,6,4] [12] [] t186223 = true := by
  decide +kernel
def t186222 : CertTree := (.advance 4 6 t208954)
theorem t186222_ok : checkTreeNode 11 72 13 [1,7,0,3,2,11,12,9,6,4] [] [] t186222 = true := by
  dsimp only [t186222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208954_ok]
  decide +kernel
def t186221 : CertTree := (.conflictDup 1 3 7 10)
theorem t186221_ok : checkTreeNode 11 72 13 [1,7,12,3,2,11,0,9,6,4] [] [] t186221 = true := by
  decide +kernel
def t186220 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186220_ok : checkTreeNode 11 72 13 [1,7,0,3,2,11,0,9,6,4] [12] [] t186220 = true := by
  decide +kernel
def t186219 : CertTree := (.conflictDup 5 7 7 10)
theorem t186219_ok : checkTreeNode 11 72 13 [1,7,0,3,2,12,9,11,6,4] [] [] t186219 = true := by
  decide +kernel
def t186218 : CertTree := (.conflictDup 2 5 7 9)
theorem t186218_ok : checkTreeNode 11 72 13 [1,7,12,3,2,0,9,11,6,4] [] [] t186218 = true := by
  decide +kernel
def t186217 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186217_ok : checkTreeNode 11 72 13 [1,7,0,3,2,0,9,11,6,4] [12] [] t186217 = true := by
  decide +kernel
def t186216 : CertTree := (.conflictDup 4 7 7 10)
theorem t186216_ok : checkTreeNode 11 72 13 [1,7,0,3,2,11,9,12,6,4] [] [] t186216 = true := by
  decide +kernel
def t186215 : CertTree := (.conflictDup 0 3 5 7)
theorem t186215_ok : checkTreeNode 11 72 13 [1,7,12,3,2,11,9,0,6,4] [] [] t186215 = true := by
  decide +kernel
def t186214 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186214_ok : checkTreeNode 11 72 13 [1,7,0,3,2,11,9,0,6,4] [12] [] t186214 = true := by
  decide +kernel
def t186213 : CertTree := (.conflictDup 3 6 7 10)
theorem t186213_ok : checkTreeNode 11 72 13 [1,9,0,3,2,12,8,6,7,4] [] [] t186213 = true := by
  decide +kernel
def t186212 : CertTree := (.conflictDup 2 5 7 10)
theorem t186212_ok : checkTreeNode 11 72 13 [1,9,12,3,2,0,8,6,7,4] [] [] t186212 = true := by
  decide +kernel
def t186211 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186211_ok : checkTreeNode 11 72 13 [1,9,0,3,2,0,8,6,7,4] [12] [] t186211 = true := by
  decide +kernel
def t186210 : CertTree := (.conflictDup 3 6 7 10)
theorem t186210_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,10,6,7,4] [] [] t186210 = true := by
  decide +kernel
def t186209 : CertTree := (.conflictDup 2 5 7 10)
theorem t186209_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,10,6,7,4] [] [] t186209 = true := by
  decide +kernel
def t186208 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186208_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,10,6,7,4] [12] [] t186208 = true := by
  decide +kernel
def t186207 : CertTree := (.advance 7 9 t208953)
theorem t186207_ok : checkTreeNode 11 72 13 [1,8,0,3,2,10,0,6,7,4] [] [] t186207 = true := by
  dsimp only [t186207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208953_ok]
  decide +kernel
def t186206 : CertTree := (.conflictDup 4 6 6 8)
theorem t186206_ok : checkTreeNode 11 72 13 [1,9,0,3,2,12,6,8,7,4] [] [] t186206 = true := by
  decide +kernel
def t186205 : CertTree := (.conflictDup 2 4 7 9)
theorem t186205_ok : checkTreeNode 11 72 13 [1,9,12,3,2,0,6,8,7,4] [] [] t186205 = true := by
  decide +kernel
def t186204 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186204_ok : checkTreeNode 11 72 13 [1,9,0,3,2,0,6,8,7,4] [12] [] t186204 = true := by
  decide +kernel
def t186203 : CertTree := (.conflictDup 3 6 7 9)
theorem t186203_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,6,10,7,4] [] [] t186203 = true := by
  decide +kernel
def t186202 : CertTree := (.conflictDup 0 3 7 10)
theorem t186202_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,6,10,7,4] [] [] t186202 = true := by
  decide +kernel
def t186201 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186201_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,6,10,7,4] [12] [] t186201 = true := by
  decide +kernel
def t186200 : CertTree := (.branch false t208950 [(2,t208951),(7,t208952)])
theorem t186200_ok : checkTreeNode 11 72 13 [1,8,0,3,2,10,6,0,7,4] [] [] t186200 = true := by
  dsimp only [t186200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208950_ok,t208951_ok,t208952_ok]
  decide +kernel
def t186199 : CertTree := (.advance 8 10 t208949)
theorem t186199_ok : checkTreeNode 11 72 13 [1,7,0,3,2,10,6,11,9,4] [] [] t186199 = true := by
  dsimp only [t186199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208949_ok]
  decide +kernel
def t154865 : CertTree := (.conflictDup 4 6 7 9)
theorem t154865_ok : checkTreeNode 11 72 12 [1,0,9,3,2,11,8,7,6,4] [] [] t154865 = true := by
  decide +kernel
def t154864 : CertTree := (.conflictDup 1 5 6 10)
theorem t154864_ok : checkTreeNode 11 72 12 [1,11,9,3,2,0,8,7,6,4] [] [] t154864 = true := by
  decide +kernel
def t154863 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t154863_ok : checkTreeNode 11 72 12 [1,0,9,3,2,0,8,7,6,4] [11] [] t154863 = true := by
  decide +kernel
def t154862 : CertTree := (.branch false t186232 [(2,t186233),(5,t186234)])
theorem t154862_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,11,7,6,4] [] [] t154862 = true := by
  dsimp only [t154862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186232_ok,t186233_ok,t186234_ok]
  decide +kernel
def t154861 : CertTree := (.conflictDup 4 6 7 9)
theorem t154861_ok : checkTreeNode 11 72 12 [1,8,0,3,2,11,0,7,6,4] [] [] t154861 = true := by
  decide +kernel
def t154860 : CertTree := (.dual 3 [(1,p 0x113463143188)] [])
theorem t154860_ok : checkTreeNode 11 72 12 [1,8,11,3,2,0,0,7,6,4] [] [] t154860 = true := by
  decide +kernel
def t154859 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t154859_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,0,7,6,4] [11] [] t154859 = true := by
  decide +kernel
def t154858 : CertTree := (.branch false t186229 [(2,t186230),(5,t186231)])
theorem t154858_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,7,11,6,4] [] [] t154858 = true := by
  dsimp only [t154858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186229_ok,t186230_ok,t186231_ok]
  decide +kernel
def t154857 : CertTree := (.branch false t186226 [(2,t186227),(7,t186228)])
theorem t154857_ok : checkTreeNode 11 72 12 [1,8,0,3,2,11,7,0,6,4] [] [] t154857 = true := by
  dsimp only [t154857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186226_ok,t186227_ok,t186228_ok]
  decide +kernel
def t154856 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154856_ok : checkTreeNode 11 72 12 [1,8,11,3,2,0,7,0,6,4] [] [] t154856 = true := by
  decide +kernel
def t154855 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154855_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,7,0,6,4] [11] [] t154855 = true := by
  decide +kernel
def t154854 : CertTree := (.branch false t186223 [(2,t186224),(5,t186225)])
theorem t154854_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,11,9,6,4] [] [] t154854 = true := by
  dsimp only [t154854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186223_ok,t186224_ok,t186225_ok]
  decide +kernel
def t154853 : CertTree := (.branch false t186220 [(2,t186221),(6,t186222)])
theorem t154853_ok : checkTreeNode 11 72 12 [1,7,0,3,2,11,0,9,6,4] [] [] t154853 = true := by
  dsimp only [t154853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186220_ok,t186221_ok,t186222_ok]
  decide +kernel
def t154852 : CertTree := (.conflictDup 0 3 7 10)
theorem t154852_ok : checkTreeNode 11 72 12 [1,7,11,3,2,0,0,9,6,4] [] [] t154852 = true := by
  decide +kernel
def t154851 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t154851_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,0,9,6,4] [11] [] t154851 = true := by
  decide +kernel
def t154850 : CertTree := (.branch false t186217 [(2,t186218),(5,t186219)])
theorem t154850_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,9,11,6,4] [] [] t154850 = true := by
  dsimp only [t154850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186217_ok,t186218_ok,t186219_ok]
  decide +kernel
def t154849 : CertTree := (.branch false t186214 [(2,t186215),(7,t186216)])
theorem t154849_ok : checkTreeNode 11 72 12 [1,7,0,3,2,11,9,0,6,4] [] [] t154849 = true := by
  dsimp only [t154849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186214_ok,t186215_ok,t186216_ok]
  decide +kernel
def t154848 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154848_ok : checkTreeNode 11 72 12 [1,7,11,3,2,0,9,0,6,4] [] [] t154848 = true := by
  decide +kernel
def t154847 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154847_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,9,0,6,4] [11] [] t154847 = true := by
  decide +kernel
def t154846 : CertTree := (.branch false t186211 [(2,t186212),(5,t186213)])
theorem t154846_ok : checkTreeNode 11 72 12 [1,9,0,3,2,0,8,6,7,4] [] [] t154846 = true := by
  dsimp only [t154846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186211_ok,t186212_ok,t186213_ok]
  decide +kernel
def t154845 : CertTree := (.branch false t186208 [(2,t186209),(5,t186210)])
theorem t154845_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,10,6,7,4] [] [] t154845 = true := by
  dsimp only [t154845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186208_ok,t186209_ok,t186210_ok]
  decide +kernel
def t154844 : CertTree := (.advance 4 6 t186207)
theorem t154844_ok : checkTreeNode 11 72 12 [1,8,0,3,2,10,0,6,7,4] [] [] t154844 = true := by
  dsimp only [t154844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186207_ok]
  decide +kernel
def t154843 : CertTree := (.conflictDup 5 7 7 10)
theorem t154843_ok : checkTreeNode 11 72 12 [1,9,0,3,2,11,7,6,8,4] [] [] t154843 = true := by
  decide +kernel
def t154842 : CertTree := (.conflictDup 2 4 7 9)
theorem t154842_ok : checkTreeNode 11 72 12 [1,9,11,3,2,0,7,6,8,4] [] [] t154842 = true := by
  decide +kernel
def t154841 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154841_ok : checkTreeNode 11 72 12 [1,9,0,3,2,0,7,6,8,4] [11] [] t154841 = true := by
  decide +kernel
def t154840 : CertTree := (.conflictDup 4 6 8 10)
theorem t154840_ok : checkTreeNode 11 72 12 [1,7,0,3,2,11,10,6,9,4] [] [] t154840 = true := by
  decide +kernel
def t154839 : CertTree := (.conflictDup 0 3 7 10)
theorem t154839_ok : checkTreeNode 11 72 12 [1,7,11,3,2,0,10,6,9,4] [] [] t154839 = true := by
  decide +kernel
def t154838 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154838_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,10,6,9,4] [11] [] t154838 = true := by
  decide +kernel
def t154837 : CertTree := (.conflictDup 5 7 7 10)
theorem t154837_ok : checkTreeNode 11 72 12 [1,7,0,3,2,11,9,6,10,4] [] [] t154837 = true := by
  decide +kernel
def t154836 : CertTree := (.conflictDup 2 4 8 10)
theorem t154836_ok : checkTreeNode 11 72 12 [1,7,11,3,2,0,9,6,10,4] [] [] t154836 = true := by
  decide +kernel
def t154835 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154835_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,9,6,10,4] [11] [] t154835 = true := by
  decide +kernel
def t154834 : CertTree := (.branch false t186204 [(2,t186205),(5,t186206)])
theorem t154834_ok : checkTreeNode 11 72 12 [1,9,0,3,2,0,6,8,7,4] [] [] t154834 = true := by
  dsimp only [t154834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186204_ok,t186205_ok,t186206_ok]
  decide +kernel
def t154833 : CertTree := (.branch false t186201 [(2,t186202),(5,t186203)])
theorem t154833_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,6,10,7,4] [] [] t154833 = true := by
  dsimp only [t154833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186201_ok,t186202_ok,t186203_ok]
  decide +kernel
def t154832 : CertTree := (.advance 4 6 t186200)
theorem t154832_ok : checkTreeNode 11 72 12 [1,8,0,3,2,10,6,0,7,4] [] [] t154832 = true := by
  dsimp only [t154832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186200_ok]
  decide +kernel
def t154831 : CertTree := (.conflictDup 4 7 7 10)
theorem t154831_ok : checkTreeNode 11 72 12 [1,9,0,3,2,11,6,7,8,4] [] [] t154831 = true := by
  decide +kernel
def t154830 : CertTree := (.conflictDup 1 5 6 10)
theorem t154830_ok : checkTreeNode 11 72 12 [1,9,11,3,2,0,6,7,8,4] [] [] t154830 = true := by
  decide +kernel
def t154829 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154829_ok : checkTreeNode 11 72 12 [1,9,0,3,2,0,6,7,8,4] [11] [] t154829 = true := by
  decide +kernel
def t154828 : CertTree := (.conflictDup 4 6 8 10)
theorem t154828_ok : checkTreeNode 11 72 12 [1,7,0,3,2,11,6,10,9,4] [] [] t154828 = true := by
  decide +kernel
def t154827 : CertTree := (.conflictDup 1 5 7 10)
theorem t154827_ok : checkTreeNode 11 72 12 [1,7,11,3,2,0,6,10,9,4] [] [] t154827 = true := by
  decide +kernel
def t154826 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154826_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,6,10,9,4] [11] [] t154826 = true := by
  decide +kernel
def t154825 : CertTree := (.advance 4 6 t186199)
theorem t154825_ok : checkTreeNode 11 72 12 [1,7,0,3,2,10,6,11,9,4] [] [] t154825 = true := by
  dsimp only [t154825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186199_ok]
  decide +kernel
def t154824 : CertTree := (.conflictDup 2 5 5 7)
theorem t154824_ok : checkTreeNode 11 72 12 [1,7,11,3,2,10,6,0,9,4] [] [] t154824 = true := by
  decide +kernel
def t154823 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154823_ok : checkTreeNode 11 72 12 [1,7,0,3,2,10,6,0,9,4] [11] [] t154823 = true := by
  decide +kernel
def t117236 : CertTree := (.branch false t154863 [(1,t154864),(5,t154865)])
theorem t117236_ok : checkTreeNode 11 72 11 [1,0,9,3,2,0,8,7,6,4] [] [] t117236 = true := by
  dsimp only [t117236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154863_ok,t154864_ok,t154865_ok]
  decide +kernel
def t117235 : CertTree := (.branch false t154859 [(2,t154860),(5,t154861),(6,t154862)])
theorem t117235_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,0,7,6,4] [] [] t117235 = true := by
  dsimp only [t117235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154859_ok,t154860_ok,t154861_ok,t154862_ok]
  decide +kernel
def t117234 : CertTree := (.branch false t154855 [(2,t154856),(5,t154857),(7,t154858)])
theorem t117234_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,7,0,6,4] [] [] t117234 = true := by
  dsimp only [t117234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154855_ok,t154856_ok,t154857_ok,t154858_ok]
  decide +kernel
def t117233 : CertTree := (.branch false t154851 [(2,t154852),(5,t154853),(6,t154854)])
theorem t117233_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,0,9,6,4] [] [] t117233 = true := by
  dsimp only [t117233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154851_ok,t154852_ok,t154853_ok,t154854_ok]
  decide +kernel
def t117232 : CertTree := (.branch false t154847 [(2,t154848),(5,t154849),(7,t154850)])
theorem t117232_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,9,0,6,4] [] [] t117232 = true := by
  dsimp only [t117232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154847_ok,t154848_ok,t154849_ok,t154850_ok]
  decide +kernel
def t117231 : CertTree := (.advance 8 10 t154846)
theorem t117231_ok : checkTreeNode 11 72 11 [1,9,0,3,2,0,8,6,7,4] [] [] t117231 = true := by
  dsimp only [t117231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154846_ok]
  decide +kernel
def t117230 : CertTree := (.advance 8 10 t154845)
theorem t117230_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,10,6,7,4] [] [] t117230 = true := by
  dsimp only [t117230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154845_ok]
  decide +kernel
def t117229 : CertTree := (.advance 8 10 t154844)
theorem t117229_ok : checkTreeNode 11 72 11 [1,8,0,3,2,10,0,6,7,4] [] [] t117229 = true := by
  dsimp only [t117229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154844_ok]
  decide +kernel
def t117228 : CertTree := (.conflictDup 2 4 7 9)
theorem t117228_ok : checkTreeNode 11 72 11 [1,8,10,3,2,0,0,6,7,4] [] [] t117228 = true := by
  decide +kernel
def t117227 : CertTree := (.dual 4 [(1,p 0x1134631420c6),(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t117227_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,0,6,7,4] [10] [] t117227 = true := by
  decide +kernel
def t117226 : CertTree := (.branch false t154841 [(2,t154842),(5,t154843)])
theorem t117226_ok : checkTreeNode 11 72 11 [1,9,0,3,2,0,7,6,8,4] [] [] t117226 = true := by
  dsimp only [t117226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154841_ok,t154842_ok,t154843_ok]
  decide +kernel
def t117225 : CertTree := (.branch false t154838 [(2,t154839),(5,t154840)])
theorem t117225_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,10,6,9,4] [] [] t117225 = true := by
  dsimp only [t117225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154838_ok,t154839_ok,t154840_ok]
  decide +kernel
def t117224 : CertTree := (.conflictDup 3 6 7 9)
theorem t117224_ok : checkTreeNode 11 72 11 [1,7,0,3,2,10,0,6,9,4] [] [] t117224 = true := by
  decide +kernel
def t117223 : CertTree := (.conflictDup 2 4 8 10)
theorem t117223_ok : checkTreeNode 11 72 11 [1,7,10,3,2,0,0,6,9,4] [] [] t117223 = true := by
  decide +kernel
def t117222 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t117222_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,0,6,9,4] [10] [] t117222 = true := by
  decide +kernel
def t117221 : CertTree := (.branch false t154835 [(2,t154836),(5,t154837)])
theorem t117221_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,9,6,10,4] [] [] t117221 = true := by
  dsimp only [t117221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154835_ok,t154836_ok,t154837_ok]
  decide +kernel
def t117220 : CertTree := (.conflictDup 3 6 6 8)
theorem t117220_ok : checkTreeNode 11 72 11 [1,7,0,3,2,10,9,6,0,4] [] [] t117220 = true := by
  decide +kernel
def t117219 : CertTree := (.conflictDup 2 5 6 8)
theorem t117219_ok : checkTreeNode 11 72 11 [1,7,10,3,2,0,9,6,0,4] [] [] t117219 = true := by
  decide +kernel
def t117218 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t117218_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,9,6,0,4] [10] [] t117218 = true := by
  decide +kernel
def t117217 : CertTree := (.conflictDup 3 6 8 10)
theorem t117217_ok : checkTreeNode 11 72 11 [1,7,0,3,2,9,0,6,10,4] [] [] t117217 = true := by
  decide +kernel
def t117216 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t117216_ok : checkTreeNode 11 72 11 [1,7,0,3,2,9,10,6,0,4] [] [] t117216 = true := by
  decide +kernel
def t117215 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t117215_ok : checkTreeNode 11 72 11 [1,7,10,3,2,9,0,6,0,4] [] [] t117215 = true := by
  decide +kernel
def t117214 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t117214_ok : checkTreeNode 11 72 11 [1,7,0,3,2,9,0,6,0,4] [10] [] t117214 = true := by
  decide +kernel
def t117213 : CertTree := (.advance 8 10 t154834)
theorem t117213_ok : checkTreeNode 11 72 11 [1,9,0,3,2,0,6,8,7,4] [] [] t117213 = true := by
  dsimp only [t117213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154834_ok]
  decide +kernel
def t117212 : CertTree := (.advance 8 10 t154833)
theorem t117212_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,6,10,7,4] [] [] t117212 = true := by
  dsimp only [t117212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154833_ok]
  decide +kernel
def t117211 : CertTree := (.advance 8 10 t154832)
theorem t117211_ok : checkTreeNode 11 72 11 [1,8,0,3,2,10,6,0,7,4] [] [] t117211 = true := by
  dsimp only [t117211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154832_ok]
  decide +kernel
def t117210 : CertTree := (.dual 8 [(1,p 0x54a41c78e62873103186),(1,p 0x8420318c)] [])
theorem t117210_ok : checkTreeNode 11 72 11 [1,8,10,3,2,0,6,0,7,4] [] [] t117210 = true := by
  decide +kernel
def t117209 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117209_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,6,0,7,4] [10] [] t117209 = true := by
  decide +kernel
def t117208 : CertTree := (.branch false t154829 [(2,t154830),(5,t154831)])
theorem t117208_ok : checkTreeNode 11 72 11 [1,9,0,3,2,0,6,7,8,4] [] [] t117208 = true := by
  dsimp only [t117208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154829_ok,t154830_ok,t154831_ok]
  decide +kernel
def t117207 : CertTree := (.branch false t154826 [(2,t154827),(5,t154828)])
theorem t117207_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,6,10,9,4] [] [] t117207 = true := by
  dsimp only [t117207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154826_ok,t154827_ok,t154828_ok]
  decide +kernel
def t117206 : CertTree := (.branch false t154823 [(2,t154824),(7,t154825)])
theorem t117206_ok : checkTreeNode 11 72 11 [1,7,0,3,2,10,6,0,9,4] [] [] t117206 = true := by
  dsimp only [t117206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154823_ok,t154824_ok,t154825_ok]
  decide +kernel
def t117205 : CertTree := (.conflictDup 2 4 8 10)
theorem t117205_ok : checkTreeNode 11 72 11 [1,7,10,3,2,0,6,0,9,4] [] [] t117205 = true := by
  decide +kernel
def t117204 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117204_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,6,0,9,4] [10] [] t117204 = true := by
  decide +kernel
def t78725 : CertTree := (.conflictDup 5 7 7 10)
theorem t78725_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,8,7,6,4] [] [] t78725 = true := by
  decide +kernel
def t78724 : CertTree := (.advance 8 10 t117236)
theorem t78724_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,8,7,6,4] [] [] t78724 = true := by
  dsimp only [t78724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117236_ok]
  decide +kernel
def t78723 : CertTree := (.conflictDup 0 2 8 10)
theorem t78723_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,8,7,6,4] [] [] t78723 = true := by
  decide +kernel
def t78722 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78722_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,8,7,6,4] [9] [] t78722 = true := by
  decide +kernel
def t78721 : CertTree := (.advance 8 10 t117235)
theorem t78721_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,0,7,6,4] [] [] t78721 = true := by
  dsimp only [t78721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117235_ok]
  decide +kernel
def t78720 : CertTree := (.conflictDup 4 7 7 10)
theorem t78720_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,7,8,6,4] [] [] t78720 = true := by
  decide +kernel
def t78719 : CertTree := (.conflictDup 2 5 7 9)
theorem t78719_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,7,8,6,4] [] [] t78719 = true := by
  decide +kernel
def t78718 : CertTree := (.conflictDup 0 2 8 10)
theorem t78718_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,7,8,6,4] [] [] t78718 = true := by
  decide +kernel
def t78717 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78717_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,7,8,6,4] [9] [] t78717 = true := by
  decide +kernel
def t78716 : CertTree := (.advance 8 10 t117234)
theorem t78716_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,7,0,6,4] [] [] t78716 = true := by
  dsimp only [t78716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117234_ok]
  decide +kernel
def t78715 : CertTree := (.advance 8 10 t117233)
theorem t78715_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,0,9,6,4] [] [] t78715 = true := by
  dsimp only [t78715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117233_ok]
  decide +kernel
def t78714 : CertTree := (.advance 8 10 t117232)
theorem t78714_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,9,0,6,4] [] [] t78714 = true := by
  dsimp only [t78714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117232_ok]
  decide +kernel
def t78713 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t78713_ok : checkTreeNode 11 72 10 [1,7,0,3,2,9,0,0,6,4] [] [] t78713 = true := by
  decide +kernel
def t78712 : CertTree := (.dual 10000 [(1111,p 0x5533c63143188),(2222,p 0x99e318c),(3334,p 0x1e318c)] [])
theorem t78712_ok : checkTreeNode 11 72 10 [1,7,9,3,2,0,0,0,6,4] [] [] t78712 = true := by
  decide +kernel
def t78711 : CertTree := (.dual 10000 [(1111,p 0x5533c631431882c418820c2),(2222,p 0x133c631818c6),(3334,p 0x1e318c)] [])
theorem t78711_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,0,0,6,4] [9] [] t78711 = true := by
  decide +kernel
def t78710 : CertTree := (.conflictDup 4 6 8 10)
theorem t78710_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,8,6,7,4] [] [] t78710 = true := by
  decide +kernel
def t78709 : CertTree := (.conflictDup 2 5 6 8)
theorem t78709_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,8,6,7,4] [] [] t78709 = true := by
  decide +kernel
def t78708 : CertTree := (.advance 0 2 t117231)
theorem t78708_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,8,6,7,4] [] [] t78708 = true := by
  dsimp only [t78708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117231_ok]
  decide +kernel
def t78707 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78707_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,8,6,7,4] [9] [] t78707 = true := by
  decide +kernel
def t78706 : CertTree := (.branch false t117227 [(2,t117228),(5,t117229),(6,t117230)])
theorem t78706_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,0,6,7,4] [] [] t78706 = true := by
  dsimp only [t78706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117227_ok,t117228_ok,t117229_ok,t117230_ok]
  decide +kernel
def t78705 : CertTree := (.conflictDup 4 7 7 10)
theorem t78705_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,7,6,8,4] [] [] t78705 = true := by
  decide +kernel
def t78704 : CertTree := (.conflictDup 2 4 8 10)
theorem t78704_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,7,6,8,4] [] [] t78704 = true := by
  decide +kernel
def t78703 : CertTree := (.advance 0 2 t117226)
theorem t78703_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,7,6,8,4] [] [] t78703 = true := by
  dsimp only [t78703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117226_ok]
  decide +kernel
def t78702 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78702_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,7,6,8,4] [9] [] t78702 = true := by
  decide +kernel
def t78701 : CertTree := (.branch false t117222 [(2,t117223),(5,t117224),(6,t117225)])
theorem t78701_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,0,6,9,4] [] [] t78701 = true := by
  dsimp only [t78701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117222_ok,t117223_ok,t117224_ok,t117225_ok]
  decide +kernel
def t78700 : CertTree := (.branch false t117218 [(2,t117219),(5,t117220),(8,t117221)])
theorem t78700_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,9,6,0,4] [] [] t78700 = true := by
  dsimp only [t78700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117218_ok,t117219_ok,t117220_ok,t117221_ok]
  decide +kernel
def t78699 : CertTree := (.branch false t117214 [(2,t117215),(6,t117216),(8,t117217)])
theorem t78699_ok : checkTreeNode 11 72 10 [1,7,0,3,2,9,0,6,0,4] [] [] t78699 = true := by
  dsimp only [t78699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117214_ok,t117215_ok,t117216_ok,t117217_ok]
  decide +kernel
def t78698 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t78698_ok : checkTreeNode 11 72 10 [1,7,9,3,2,0,0,6,0,4] [] [] t78698 = true := by
  decide +kernel
def t78697 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t78697_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,0,6,0,4] [9] [] t78697 = true := by
  decide +kernel
def t78696 : CertTree := (.conflictDup 4 6 8 10)
theorem t78696_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,6,8,7,4] [] [] t78696 = true := by
  decide +kernel
def t78695 : CertTree := (.conflictDup 2 5 6 8)
theorem t78695_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,6,8,7,4] [] [] t78695 = true := by
  decide +kernel
def t78694 : CertTree := (.advance 0 2 t117213)
theorem t78694_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,6,8,7,4] [] [] t78694 = true := by
  dsimp only [t78694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117213_ok]
  decide +kernel
def t78693 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78693_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,6,8,7,4] [9] [] t78693 = true := by
  decide +kernel
def t78692 : CertTree := (.branch false t117209 [(2,t117210),(5,t117211),(7,t117212)])
theorem t78692_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,6,0,7,4] [] [] t78692 = true := by
  dsimp only [t78692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117209_ok,t117210_ok,t117211_ok,t117212_ok]
  decide +kernel
def t78691 : CertTree := (.conflictDup 5 7 7 9)
theorem t78691_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,6,7,8,4] [] [] t78691 = true := by
  decide +kernel
def t78690 : CertTree := (.conflictDup 2 4 8 10)
theorem t78690_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,6,7,8,4] [] [] t78690 = true := by
  decide +kernel
def t78689 : CertTree := (.advance 0 2 t117208)
theorem t78689_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,6,7,8,4] [] [] t78689 = true := by
  dsimp only [t78689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117208_ok]
  decide +kernel
def t78688 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78688_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,6,7,8,4] [9] [] t78688 = true := by
  decide +kernel
def t78687 : CertTree := (.branch false t117204 [(2,t117205),(5,t117206),(7,t117207)])
theorem t78687_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,6,0,9,4] [] [] t78687 = true := by
  dsimp only [t78687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117204_ok,t117205_ok,t117206_ok,t117207_ok]
  decide +kernel
def t78686 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t78686_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,6,9,0,4] [] [] t78686 = true := by
  decide +kernel
def t78685 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t78685_ok : checkTreeNode 11 72 10 [1,7,0,3,2,9,6,0,0,4] [] [] t78685 = true := by
  decide +kernel
def t78684 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t78684_ok : checkTreeNode 11 72 10 [1,7,9,3,2,0,6,0,0,4] [] [] t78684 = true := by
  decide +kernel
def t78683 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t78683_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,6,0,0,4] [9] [] t78683 = true := by
  decide +kernel
def t45731 : CertTree := (.conflictDup 0 3 8 10)
theorem t45731_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,7,0,3,8] [] [] t45731 = true := by
  decide +kernel
def t45730 : CertTree := (.conflictDup 0 3 7 9)
theorem t45730_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,7,8,3,0] [] [] t45730 = true := by
  decide +kernel
def t45729 : CertTree := (.conflictDup 1 3 4 6)
theorem t45729_ok : checkTreeNode 11 72 9 [1,4,6,0,2,8,7,0,3,0] [] [] t45729 = true := by
  decide +kernel
def t45728 : CertTree := (.conflictDup 1 3 3 5)
theorem t45728_ok : checkTreeNode 11 72 9 [1,4,6,8,2,0,7,0,3,0] [] [] t45728 = true := by
  decide +kernel
def t45727 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45727_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,7,0,3,0] [8] [] t45727 = true := by
  decide +kernel
def t45298 : CertTree := (.branch false t78722 [(1,t78723),(2,t78724),(5,t78725)])
theorem t45298_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,8,7,6,4] [] [] t45298 = true := by
  dsimp only [t45298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78722_ok,t78723_ok,t78724_ok,t78725_ok]
  decide +kernel
def t45297 : CertTree := (.conflictDup 4 6 8 10)
theorem t45297_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,0,7,6,4] [] [] t45297 = true := by
  decide +kernel
def t45296 : CertTree := (.conflictDup 2 5 7 9)
theorem t45296_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,0,7,6,4] [] [] t45296 = true := by
  decide +kernel
def t45295 : CertTree := (.advance 0 2 t78721)
theorem t45295_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,0,7,6,4] [] [] t45295 = true := by
  dsimp only [t45295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78721_ok]
  decide +kernel
def t45294 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t45294_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,0,7,6,4] [8] [] t45294 = true := by
  decide +kernel
def t45293 : CertTree := (.branch false t78717 [(1,t78718),(2,t78719),(5,t78720)])
theorem t45293_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,7,8,6,4] [] [] t45293 = true := by
  dsimp only [t45293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78717_ok,t78718_ok,t78719_ok,t78720_ok]
  decide +kernel
def t45292 : CertTree := (.conflictDup 4 6 8 10)
theorem t45292_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,7,0,6,4] [] [] t45292 = true := by
  decide +kernel
def t45291 : CertTree := (.dual 10002 [(313,p 0x2a520e548314398818c3162882),(937,p 0x2a520e3c7314398818c3162882)] [])
theorem t45291_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,7,0,6,4] [] [] t45291 = true := by
  decide +kernel
def t45290 : CertTree := (.advance 0 2 t78716)
theorem t45290_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,7,0,6,4] [] [] t45290 = true := by
  dsimp only [t45290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78716_ok]
  decide +kernel
def t45289 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t45289_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,7,0,6,4] [8] [] t45289 = true := by
  decide +kernel
def t45288 : CertTree := (.branch false t78711 [(2,t78712),(5,t78713),(6,t78714),(7,t78715)])
theorem t45288_ok : checkTreeNode 11 72 9 [1,7,0,3,2,0,0,0,6,4] [] [] t45288 = true := by
  dsimp only [t45288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78711_ok,t78712_ok,t78713_ok,t78714_ok,t78715_ok]
  decide +kernel
def t45287 : CertTree := (.branch false t78707 [(1,t78708),(2,t78709),(5,t78710)])
theorem t45287_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,8,6,7,4] [] [] t45287 = true := by
  dsimp only [t45287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78707_ok,t78708_ok,t78709_ok,t78710_ok]
  decide +kernel
def t45286 : CertTree := (.conflictDup 3 6 7 9)
theorem t45286_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,0,6,7,4] [] [] t45286 = true := by
  decide +kernel
def t45285 : CertTree := (.conflictDup 2 4 8 10)
theorem t45285_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,0,6,7,4] [] [] t45285 = true := by
  decide +kernel
def t45284 : CertTree := (.advance 0 2 t78706)
theorem t45284_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,0,6,7,4] [] [] t45284 = true := by
  dsimp only [t45284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78706_ok]
  decide +kernel
def t45283 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t45283_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,0,6,7,4] [8] [] t45283 = true := by
  decide +kernel
def t45282 : CertTree := (.branch false t78702 [(1,t78703),(2,t78704),(5,t78705)])
theorem t45282_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,7,6,8,4] [] [] t45282 = true := by
  dsimp only [t45282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78702_ok,t78703_ok,t78704_ok,t78705_ok]
  decide +kernel
def t45281 : CertTree := (.conflictDup 3 6 6 8)
theorem t45281_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,7,6,0,4] [] [] t45281 = true := by
  decide +kernel
def t45280 : CertTree := (.conflictDup 2 5 6 8)
theorem t45280_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,7,6,0,4] [] [] t45280 = true := by
  decide +kernel
def t45279 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t45279_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,7,6,0,4] [] [] t45279 = true := by
  decide +kernel
def t45278 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t45278_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,7,6,0,4] [8] [] t45278 = true := by
  decide +kernel
def t45277 : CertTree := (.branch false t78697 [(2,t78698),(5,t78699),(6,t78700),(8,t78701)])
theorem t45277_ok : checkTreeNode 11 72 9 [1,7,0,3,2,0,0,6,0,4] [] [] t45277 = true := by
  dsimp only [t45277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78697_ok,t78698_ok,t78699_ok,t78700_ok,t78701_ok]
  decide +kernel
def t45276 : CertTree := (.branch false t78693 [(1,t78694),(2,t78695),(5,t78696)])
theorem t45276_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,6,8,7,4] [] [] t45276 = true := by
  dsimp only [t45276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78693_ok,t78694_ok,t78695_ok,t78696_ok]
  decide +kernel
def t45275 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t45275_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,6,0,7,4] [] [] t45275 = true := by
  decide +kernel
def t45274 : CertTree := (.conflictDup 2 4 8 10)
theorem t45274_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,6,0,7,4] [] [] t45274 = true := by
  decide +kernel
def t45273 : CertTree := (.advance 0 2 t78692)
theorem t45273_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,6,0,7,4] [] [] t45273 = true := by
  dsimp only [t45273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78692_ok]
  decide +kernel
def t45272 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t45272_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,6,0,7,4] [8] [] t45272 = true := by
  decide +kernel
def t45271 : CertTree := (.branch false t78688 [(1,t78689),(2,t78690),(5,t78691)])
theorem t45271_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,6,7,8,4] [] [] t45271 = true := by
  dsimp only [t45271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78688_ok,t78689_ok,t78690_ok,t78691_ok]
  decide +kernel
def t45270 : CertTree := (.conflictDup 3 6 6 8)
theorem t45270_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,6,7,0,4] [] [] t45270 = true := by
  decide +kernel
def t45269 : CertTree := (.conflictDup 2 5 6 8)
theorem t45269_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,6,7,0,4] [] [] t45269 = true := by
  decide +kernel
def t45268 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t45268_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,6,7,0,4] [] [] t45268 = true := by
  decide +kernel
def t45267 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t45267_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,6,7,0,4] [8] [] t45267 = true := by
  decide +kernel
def t45266 : CertTree := (.branch false t78683 [(2,t78684),(5,t78685),(7,t78686),(8,t78687)])
theorem t45266_ok : checkTreeNode 11 72 9 [1,7,0,3,2,0,6,0,0,4] [] [] t45266 = true := by
  dsimp only [t45266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78683_ok,t78684_ok,t78685_ok,t78686_ok,t78687_ok]
  decide +kernel
def t22633 : CertTree := (.conflictDup 1 3 8 10)
theorem t22633_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,0,3,7] [] [] t22633 = true := by
  decide +kernel
def t22632 : CertTree := (.conflictDup 1 3 7 9)
theorem t22632_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,7,3,0] [] [] t22632 = true := by
  decide +kernel
def t22631 : CertTree := (.branch false t45727 [(3,t45728),(5,t45729),(7,t45730),(9,t45731)])
theorem t22631_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,7,0,3,0] [] [] t22631 = true := by
  dsimp only [t22631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45727_ok,t45728_ok,t45729_ok,t45730_ok,t45731_ok]
  decide +kernel
def t22630 : CertTree := (.dual 10005 [(455,p 0x1529492aa92730939478c41862083102),(2727,p 0x2a52924c739c2108),(1363,p 0xa94a48739c2108)] [])
theorem t22630_ok : checkTreeNode 11 72 8 [1,4,6,0,2,7,0,0,3,0] [] [] t22630 = true := by
  decide +kernel
def t22629 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t22629_ok : checkTreeNode 11 72 8 [1,4,6,7,2,0,0,0,3,0] [] [] t22629 = true := by
  decide +kernel
def t22628 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t22628_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,0,3,0] [7] [] t22628 = true := by
  decide +kernel
def t22325 : CertTree := (.branch false t45294 [(1,t45295),(2,t45296),(5,t45297),(6,t45298)])
theorem t22325_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,7,6,4] [] [] t22325 = true := by
  dsimp only [t22325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45294_ok,t45295_ok,t45296_ok,t45297_ok,t45298_ok]
  decide +kernel
def t22324 : CertTree := (.branch false t45289 [(1,t45290),(2,t45291),(5,t45292),(7,t45293)])
theorem t22324_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,7,0,6,4] [] [] t22324 = true := by
  dsimp only [t22324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45289_ok,t45290_ok,t45291_ok,t45292_ok,t45293_ok]
  decide +kernel
def t22323 : CertTree := (.dual 10005 [(417,p 0x55528e614728a39079a3082),(833,p 0x4c739c48a1082),(833,p 0x44739c48a1082),(1250,p 0x44739c38a1082)] [])
theorem t22323_ok : checkTreeNode 11 72 8 [1,0,0,3,2,7,0,0,6,4] [] [] t22323 = true := by
  decide +kernel
def t22322 : CertTree := (.conflictDup 2 4 8 10)
theorem t22322_ok : checkTreeNode 11 72 8 [1,0,7,3,2,0,0,0,6,4] [] [] t22322 = true := by
  decide +kernel
def t22321 : CertTree := (.advance 0 2 t45288)
theorem t22321_ok : checkTreeNode 11 72 8 [1,7,0,3,2,0,0,0,6,4] [] [] t22321 = true := by
  dsimp only [t22321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45288_ok]
  decide +kernel
def t22320 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t22320_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,0,6,4] [7] [] t22320 = true := by
  decide +kernel
def t22319 : CertTree := (.branch false t45283 [(1,t45284),(2,t45285),(5,t45286),(6,t45287)])
theorem t22319_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,6,7,4] [] [] t22319 = true := by
  dsimp only [t22319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45283_ok,t45284_ok,t45285_ok,t45286_ok,t45287_ok]
  decide +kernel
def t22318 : CertTree := (.branch false t45278 [(1,t45279),(2,t45280),(5,t45281),(8,t45282)])
theorem t22318_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,7,6,0,4] [] [] t22318 = true := by
  dsimp only [t22318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45278_ok,t45279_ok,t45280_ok,t45281_ok,t45282_ok]
  decide +kernel
def t22317 : CertTree := (.dual 9998 [(219,p 0xa94941528e614728a39079a3082),(474,p 0xa94941520e610728839069a3082),(1460,p 0xa92940739c38a1082),(73,p 0x52521ce70a1082)] [])
theorem t22317_ok : checkTreeNode 11 72 8 [1,0,0,3,2,7,0,6,0,4] [] [] t22317 = true := by
  decide +kernel
def t22316 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882)] [])
theorem t22316_ok : checkTreeNode 11 72 8 [1,0,7,3,2,0,0,6,0,4] [] [] t22316 = true := by
  decide +kernel
def t22315 : CertTree := (.advance 0 2 t45277)
theorem t22315_ok : checkTreeNode 11 72 8 [1,7,0,3,2,0,0,6,0,4] [] [] t22315 = true := by
  dsimp only [t22315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45277_ok]
  decide +kernel
def t22314 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t22314_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,6,0,4] [7] [] t22314 = true := by
  decide +kernel
def t22313 : CertTree := (.branch false t45272 [(1,t45273),(2,t45274),(5,t45275),(7,t45276)])
theorem t22313_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,6,0,7,4] [] [] t22313 = true := by
  dsimp only [t22313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45272_ok,t45273_ok,t45274_ok,t45275_ok,t45276_ok]
  decide +kernel
def t22312 : CertTree := (.branch false t45267 [(1,t45268),(2,t45269),(5,t45270),(8,t45271)])
theorem t22312_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,6,7,0,4] [] [] t22312 = true := by
  dsimp only [t22312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45267_ok,t45268_ok,t45269_ok,t45270_ok,t45271_ok]
  decide +kernel
def t22311 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t22311_ok : checkTreeNode 11 72 8 [1,0,0,3,2,7,6,0,0,4] [] [] t22311 = true := by
  decide +kernel
def t22310 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t22310_ok : checkTreeNode 11 72 8 [1,0,7,3,2,0,6,0,0,4] [] [] t22310 = true := by
  decide +kernel
def t22309 : CertTree := (.advance 0 2 t45266)
theorem t22309_ok : checkTreeNode 11 72 8 [1,7,0,3,2,0,6,0,0,4] [] [] t22309 = true := by
  dsimp only [t22309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45266_ok]
  decide +kernel
def t22308 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t22308_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,6,0,0,4] [7] [] t22308 = true := by
  decide +kernel
def t8684 : CertTree := (.branch false t22628 [(3,t22629),(5,t22630),(6,t22631),(7,t22632),(9,t22633)])
theorem t8684_ok : checkTreeNode 11 72 7 [1,4,6,0,2,0,0,0,3,0] [] [] t8684 = true := by
  dsimp only [t8684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22628_ok,t22629_ok,t22630_ok,t22631_ok,t22632_ok,t22633_ok]
  decide +kernel
def t8683 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t8683_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,0,3,0] [6] [] t8683 = true := by
  decide +kernel
def t8502 : CertTree := (.branch false t22320 [(1,t22321),(2,t22322),(5,t22323),(6,t22324),(7,t22325)])
theorem t8502_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,0,6,4] [] [] t8502 = true := by
  dsimp only [t8502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22320_ok,t22321_ok,t22322_ok,t22323_ok,t22324_ok,t22325_ok]
  decide +kernel
def t8501 : CertTree := (.branch false t22314 [(1,t22315),(2,t22316),(5,t22317),(6,t22318),(8,t22319)])
theorem t8501_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,6,0,4] [] [] t8501 = true := by
  dsimp only [t8501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22314_ok,t22315_ok,t22316_ok,t22317_ok,t22318_ok,t22319_ok]
  decide +kernel
def t8500 : CertTree := (.branch false t22308 [(1,t22309),(2,t22310),(5,t22311),(7,t22312),(8,t22313)])
theorem t8500_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,6,0,0,4] [] [] t8500 = true := by
  dsimp only [t8500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22308_ok,t22309_ok,t22310_ok,t22311_ok,t22312_ok,t22313_ok]
  decide +kernel
end Pure11L72
