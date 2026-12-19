import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228609 : CertTree := (.conflictDup 2 4 7 10)
theorem t228609_ok : checkTreeNode 11 72 17 [1,3,9,16,2,8,7,14,6,5] [] [] t228609 = true := by
  decide +kernel
def t228608 : CertTree := (.dual 1 [] [])
theorem t228608_ok : checkTreeNode 11 72 17 [1,3,9,0,2,8,7,14,6,5] [16] [] t228608 = true := by
  decide +kernel
def t228607 : CertTree := (.conflictDup 3 5 7 9)
theorem t228607_ok : checkTreeNode 11 72 17 [1,3,10,16,2,7,8,12,6,5] [] [] t228607 = true := by
  decide +kernel
def t228606 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228606_ok : checkTreeNode 11 72 17 [1,3,10,0,2,7,8,12,6,5] [16] [] t228606 = true := by
  decide +kernel
def t226065 : CertTree := (.branch false t228608 [(3,t228609)])
theorem t226065_ok : checkTreeNode 11 72 16 [1,3,9,0,2,8,7,14,6,5] [] [] t226065 = true := by
  dsimp only [t226065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228608_ok,t228609_ok]
  decide +kernel
def t226064 : CertTree := (.branch false t228606 [(3,t228607)])
theorem t226064_ok : checkTreeNode 11 72 16 [1,3,10,0,2,7,8,12,6,5] [] [] t226064 = true := by
  dsimp only [t226064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228606_ok,t228607_ok]
  decide +kernel
def t220818 : CertTree := (.advance 5 7 t226065)
theorem t220818_ok : checkTreeNode 11 72 15 [1,3,9,0,2,8,7,14,6,5] [] [] t220818 = true := by
  dsimp only [t220818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226065_ok]
  decide +kernel
def t220817 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t220817_ok : checkTreeNode 11 72 15 [1,3,9,14,2,8,7,0,6,5] [] [] t220817 = true := by
  decide +kernel
def t220816 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220816_ok : checkTreeNode 11 72 15 [1,3,9,0,2,8,7,0,6,5] [14] [] t220816 = true := by
  decide +kernel
def t220815 : CertTree := (.advance 5 7 t226064)
theorem t220815_ok : checkTreeNode 11 72 15 [1,3,10,0,2,7,8,12,6,5] [] [] t220815 = true := by
  dsimp only [t220815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226064_ok]
  decide +kernel
def t220814 : CertTree := (.conflictDup 0 3 7 9)
theorem t220814_ok : checkTreeNode 11 72 15 [1,3,14,8,2,7,13,12,6,5] [] [] t220814 = true := by
  decide +kernel
def t220813 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220813_ok : checkTreeNode 11 72 15 [1,3,0,8,2,7,13,12,6,5] [14] [] t220813 = true := by
  decide +kernel
def t220812 : CertTree := (.conflictDup 1 4 7 10)
theorem t220812_ok : checkTreeNode 11 72 15 [1,3,14,7,2,8,12,13,6,5] [] [] t220812 = true := by
  decide +kernel
def t220811 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220811_ok : checkTreeNode 11 72 15 [1,3,0,7,2,8,12,13,6,5] [14] [] t220811 = true := by
  decide +kernel
def t208948 : CertTree := (.conflictDup 5 7 7 10)
theorem t208948_ok : checkTreeNode 11 72 14 [1,6,0,3,2,9,13,10,8,4] [] [] t208948 = true := by
  decide +kernel
def t208947 : CertTree := (.conflictDup 1 4 7 10)
theorem t208947_ok : checkTreeNode 11 72 14 [1,6,13,3,2,9,0,10,8,4] [] [] t208947 = true := by
  decide +kernel
def t208946 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t208946_ok : checkTreeNode 11 72 14 [1,6,0,3,2,9,0,10,8,4] [13] [] t208946 = true := by
  decide +kernel
def t208945 : CertTree := (.conflictDup 4 7 7 9)
theorem t208945_ok : checkTreeNode 11 72 14 [1,6,0,3,2,9,10,13,8,4] [] [] t208945 = true := by
  decide +kernel
def t208944 : CertTree := (.conflictDup 1 3 5 7)
theorem t208944_ok : checkTreeNode 11 72 14 [1,6,13,3,2,9,10,0,8,4] [] [] t208944 = true := by
  decide +kernel
def t208943 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208943_ok : checkTreeNode 11 72 14 [1,6,0,3,2,9,10,0,8,4] [13] [] t208943 = true := by
  decide +kernel
def t208864 : CertTree := (.branch false t220816 [(3,t220817),(7,t220818)])
theorem t208864_ok : checkTreeNode 11 72 14 [1,3,9,0,2,8,7,0,6,5] [] [] t208864 = true := by
  dsimp only [t208864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220816_ok,t220817_ok,t220818_ok]
  decide +kernel
def t208863 : CertTree := (.conflictDup 3 6 7 9)
theorem t208863_ok : checkTreeNode 11 72 14 [1,3,0,10,2,7,8,13,6,5] [] [] t208863 = true := by
  decide +kernel
def t208862 : CertTree := (.conflictDup 0 3 4 7)
theorem t208862_ok : checkTreeNode 11 72 14 [1,3,13,10,2,7,8,0,6,5] [] [] t208862 = true := by
  decide +kernel
def t208861 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208861_ok : checkTreeNode 11 72 14 [1,3,0,10,2,7,8,0,6,5] [13] [] t208861 = true := by
  decide +kernel
def t208860 : CertTree := (.advance 0 3 t220815)
theorem t208860_ok : checkTreeNode 11 72 14 [1,3,10,0,2,7,8,12,6,5] [] [] t208860 = true := by
  dsimp only [t208860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220815_ok]
  decide +kernel
def t208859 : CertTree := (.branch false t220813 [(2,t220814)])
theorem t208859_ok : checkTreeNode 11 72 14 [1,3,0,8,2,7,13,12,6,5] [] [] t208859 = true := by
  dsimp only [t208859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220813_ok,t220814_ok]
  decide +kernel
def t208858 : CertTree := (.conflictDup 2 5 7 10)
theorem t208858_ok : checkTreeNode 11 72 14 [1,3,13,8,2,7,0,12,6,5] [] [] t208858 = true := by
  decide +kernel
def t208857 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t208857_ok : checkTreeNode 11 72 14 [1,3,0,8,2,7,0,12,6,5] [13] [] t208857 = true := by
  decide +kernel
def t208856 : CertTree := (.conflictDup 5 7 7 9)
theorem t208856_ok : checkTreeNode 11 72 14 [1,3,0,8,2,7,12,13,6,5] [] [] t208856 = true := by
  decide +kernel
def t208855 : CertTree := (.conflictDup 2 4 4 7)
theorem t208855_ok : checkTreeNode 11 72 14 [1,3,13,8,2,7,12,0,6,5] [] [] t208855 = true := by
  decide +kernel
def t208854 : CertTree := (.dual 1 [] [])
theorem t208854_ok : checkTreeNode 11 72 14 [1,3,0,8,2,7,12,0,6,5] [13] [] t208854 = true := by
  decide +kernel
def t208853 : CertTree := (.conflictDup 0 4 7 10)
theorem t208853_ok : checkTreeNode 11 72 14 [1,3,12,8,2,7,0,13,6,5] [] [] t208853 = true := by
  decide +kernel
def t208852 : CertTree := (.conflictDup 2 4 5 7)
theorem t208852_ok : checkTreeNode 11 72 14 [1,3,12,8,2,7,13,0,6,5] [] [] t208852 = true := by
  decide +kernel
def t208851 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t208851_ok : checkTreeNode 11 72 14 [1,3,12,8,2,7,0,0,6,5] [13] [] t208851 = true := by
  decide +kernel
def t208850 : CertTree := (.conflictDup 3 6 7 9)
theorem t208850_ok : checkTreeNode 11 72 14 [1,3,0,7,2,10,8,13,6,5] [] [] t208850 = true := by
  decide +kernel
def t208849 : CertTree := (.conflictDup 2 4 4 7)
theorem t208849_ok : checkTreeNode 11 72 14 [1,3,13,7,2,10,8,0,6,5] [] [] t208849 = true := by
  decide +kernel
def t208848 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208848_ok : checkTreeNode 11 72 14 [1,3,0,7,2,10,8,0,6,5] [13] [] t208848 = true := by
  decide +kernel
def t208847 : CertTree := (.conflictDup 4 7 7 10)
theorem t208847_ok : checkTreeNode 11 72 14 [1,3,0,7,2,8,13,12,6,5] [] [] t208847 = true := by
  decide +kernel
def t208846 : CertTree := (.conflictDup 1 4 7 10)
theorem t208846_ok : checkTreeNode 11 72 14 [1,3,13,7,2,8,0,12,6,5] [] [] t208846 = true := by
  decide +kernel
def t208845 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t208845_ok : checkTreeNode 11 72 14 [1,3,0,7,2,8,0,12,6,5] [13] [] t208845 = true := by
  decide +kernel
def t208844 : CertTree := (.branch false t220811 [(2,t220812)])
theorem t208844_ok : checkTreeNode 11 72 14 [1,3,0,7,2,8,12,13,6,5] [] [] t208844 = true := by
  dsimp only [t208844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220811_ok,t220812_ok]
  decide +kernel
def t208843 : CertTree := (.conflictDup 2 4 5 7)
theorem t208843_ok : checkTreeNode 11 72 14 [1,3,13,7,2,8,12,0,6,5] [] [] t208843 = true := by
  decide +kernel
def t208842 : CertTree := (.dual 1 [] [])
theorem t208842_ok : checkTreeNode 11 72 14 [1,3,0,7,2,8,12,0,6,5] [13] [] t208842 = true := by
  decide +kernel
def t186198 : CertTree := (.branch false t208946 [(2,t208947),(6,t208948)])
theorem t186198_ok : checkTreeNode 11 72 13 [1,6,0,3,2,9,0,10,8,4] [] [] t186198 = true := by
  dsimp only [t186198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208946_ok,t208947_ok,t208948_ok]
  decide +kernel
def t186197 : CertTree := (.branch false t208943 [(2,t208944),(7,t208945)])
theorem t186197_ok : checkTreeNode 11 72 13 [1,6,0,3,2,9,10,0,8,4] [] [] t186197 = true := by
  dsimp only [t186197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208943_ok,t208944_ok,t208945_ok]
  decide +kernel
def t186100 : CertTree := (.conflictDup 3 6 6 9)
theorem t186100_ok : checkTreeNode 11 72 13 [1,3,0,12,2,8,9,7,6,5] [] [] t186100 = true := by
  decide +kernel
def t186099 : CertTree := (.conflictDup 0 3 6 8)
theorem t186099_ok : checkTreeNode 11 72 13 [1,3,12,0,2,8,9,7,6,5] [] [] t186099 = true := by
  decide +kernel
def t186098 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186098_ok : checkTreeNode 11 72 13 [1,3,0,0,2,8,9,7,6,5] [12] [] t186098 = true := by
  decide +kernel
def t186097 : CertTree := (.conflictDup 3 6 6 9)
theorem t186097_ok : checkTreeNode 11 72 13 [1,3,0,8,2,12,9,7,6,5] [] [] t186097 = true := by
  decide +kernel
def t186096 : CertTree := (.conflictDup 2 5 6 9)
theorem t186096_ok : checkTreeNode 11 72 13 [1,3,12,8,2,0,9,7,6,5] [] [] t186096 = true := by
  decide +kernel
def t186095 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186095_ok : checkTreeNode 11 72 13 [1,3,0,8,2,0,9,7,6,5] [12] [] t186095 = true := by
  decide +kernel
def t186094 : CertTree := (.advance 0 3 t208864)
theorem t186094_ok : checkTreeNode 11 72 13 [1,3,9,0,2,8,7,0,6,5] [] [] t186094 = true := by
  dsimp only [t186094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208864_ok]
  decide +kernel
def t186093 : CertTree := (.conflictDup 3 6 6 9)
theorem t186093_ok : checkTreeNode 11 72 13 [1,3,0,8,2,12,7,9,6,5] [] [] t186093 = true := by
  decide +kernel
def t186092 : CertTree := (.conflictDup 2 4 7 10)
theorem t186092_ok : checkTreeNode 11 72 13 [1,3,12,8,2,0,7,9,6,5] [] [] t186092 = true := by
  decide +kernel
def t186091 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186091_ok : checkTreeNode 11 72 13 [1,3,0,8,2,0,7,9,6,5] [12] [] t186091 = true := by
  decide +kernel
def t186090 : CertTree := (.conflictDup 3 6 7 10)
theorem t186090_ok : checkTreeNode 11 72 13 [1,3,0,12,2,7,8,10,6,5] [] [] t186090 = true := by
  decide +kernel
def t186089 : CertTree := (.conflictDup 0 3 7 9)
theorem t186089_ok : checkTreeNode 11 72 13 [1,3,12,0,2,7,8,10,6,5] [] [] t186089 = true := by
  decide +kernel
def t186088 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186088_ok : checkTreeNode 11 72 13 [1,3,0,0,2,7,8,10,6,5] [12] [] t186088 = true := by
  decide +kernel
def t186087 : CertTree := (.branch false t208861 [(2,t208862),(7,t208863)])
theorem t186087_ok : checkTreeNode 11 72 13 [1,3,0,10,2,7,8,0,6,5] [] [] t186087 = true := by
  dsimp only [t186087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208861_ok,t208862_ok,t208863_ok]
  decide +kernel
def t186086 : CertTree := (.advance 1 3 t208860)
theorem t186086_ok : checkTreeNode 11 72 13 [1,3,10,0,2,7,8,12,6,5] [] [] t186086 = true := by
  dsimp only [t186086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208860_ok]
  decide +kernel
def t186085 : CertTree := (.conflictDup 0 3 3 5)
theorem t186085_ok : checkTreeNode 11 72 13 [1,3,10,12,2,7,8,0,6,5] [] [] t186085 = true := by
  decide +kernel
def t186084 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t186084_ok : checkTreeNode 11 72 13 [1,3,10,0,2,7,8,0,6,5] [12] [] t186084 = true := by
  decide +kernel
def t186083 : CertTree := (.branch false t208857 [(2,t208858),(6,t208859)])
theorem t186083_ok : checkTreeNode 11 72 13 [1,3,0,8,2,7,0,12,6,5] [] [] t186083 = true := by
  dsimp only [t186083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208857_ok,t208858_ok,t208859_ok]
  decide +kernel
def t186082 : CertTree := (.branch false t208854 [(2,t208855),(7,t208856)])
theorem t186082_ok : checkTreeNode 11 72 13 [1,3,0,8,2,7,12,0,6,5] [] [] t186082 = true := by
  dsimp only [t186082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208854_ok,t208855_ok,t208856_ok]
  decide +kernel
def t186081 : CertTree := (.branch false t208851 [(6,t208852),(7,t208853)])
theorem t186081_ok : checkTreeNode 11 72 13 [1,3,12,8,2,7,0,0,6,5] [] [] t186081 = true := by
  dsimp only [t186081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208851_ok,t208852_ok,t208853_ok]
  decide +kernel
def t186080 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t186080_ok : checkTreeNode 11 72 13 [1,3,0,8,2,7,0,0,6,5] [12] [] t186080 = true := by
  decide +kernel
def t186079 : CertTree := (.conflictDup 4 6 7 9)
theorem t186079_ok : checkTreeNode 11 72 13 [1,3,0,7,2,12,10,8,6,5] [] [] t186079 = true := by
  decide +kernel
def t186078 : CertTree := (.conflictDup 2 4 7 10)
theorem t186078_ok : checkTreeNode 11 72 13 [1,3,12,7,2,0,10,8,6,5] [] [] t186078 = true := by
  decide +kernel
def t186077 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186077_ok : checkTreeNode 11 72 13 [1,3,0,7,2,0,10,8,6,5] [12] [] t186077 = true := by
  decide +kernel
def t186076 : CertTree := (.conflictDup 3 6 7 10)
theorem t186076_ok : checkTreeNode 11 72 13 [1,3,0,7,2,12,8,10,6,5] [] [] t186076 = true := by
  decide +kernel
def t186075 : CertTree := (.conflictDup 2 5 7 10)
theorem t186075_ok : checkTreeNode 11 72 13 [1,3,12,7,2,0,8,10,6,5] [] [] t186075 = true := by
  decide +kernel
def t186074 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186074_ok : checkTreeNode 11 72 13 [1,3,0,7,2,0,8,10,6,5] [12] [] t186074 = true := by
  decide +kernel
def t186073 : CertTree := (.branch false t208848 [(2,t208849),(7,t208850)])
theorem t186073_ok : checkTreeNode 11 72 13 [1,3,0,7,2,10,8,0,6,5] [] [] t186073 = true := by
  dsimp only [t186073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208848_ok,t208849_ok,t208850_ok]
  decide +kernel
def t186072 : CertTree := (.branch false t208845 [(2,t208846),(6,t208847)])
theorem t186072_ok : checkTreeNode 11 72 13 [1,3,0,7,2,8,0,12,6,5] [] [] t186072 = true := by
  dsimp only [t186072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208845_ok,t208846_ok,t208847_ok]
  decide +kernel
def t186071 : CertTree := (.branch false t208842 [(2,t208843),(7,t208844)])
theorem t186071_ok : checkTreeNode 11 72 13 [1,3,0,7,2,8,12,0,6,5] [] [] t186071 = true := by
  dsimp only [t186071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208842_ok,t208843_ok,t208844_ok]
  decide +kernel
def t186070 : CertTree := (.dual 10000 [(294,p 0x1554739839ca),(1471,p 0x1544739839ca),(588,p 0xa9e39cc),(294,p 0x2639ce),(882,p 0x39ce)] [])
theorem t186070_ok : checkTreeNode 11 72 13 [1,3,12,7,2,8,0,0,6,5] [] [] t186070 = true := by
  decide +kernel
def t186069 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t186069_ok : checkTreeNode 11 72 13 [1,3,0,7,2,8,0,0,6,5] [12] [] t186069 = true := by
  decide +kernel
def t154822 : CertTree := (.conflictDup 5 7 7 10)
theorem t154822_ok : checkTreeNode 11 72 12 [1,6,0,3,2,11,10,9,8,4] [] [] t154822 = true := by
  decide +kernel
def t154821 : CertTree := (.conflictDup 0 4 7 10)
theorem t154821_ok : checkTreeNode 11 72 12 [1,6,11,3,2,0,10,9,8,4] [] [] t154821 = true := by
  decide +kernel
def t154820 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154820_ok : checkTreeNode 11 72 12 [1,6,0,3,2,0,10,9,8,4] [11] [] t154820 = true := by
  decide +kernel
def t154819 : CertTree := (.conflictDup 4 7 7 10)
theorem t154819_ok : checkTreeNode 11 72 12 [1,6,0,3,2,11,9,10,8,4] [] [] t154819 = true := by
  decide +kernel
def t154818 : CertTree := (.conflictDup 1 5 7 10)
theorem t154818_ok : checkTreeNode 11 72 12 [1,6,11,3,2,0,9,10,8,4] [] [] t154818 = true := by
  decide +kernel
def t154817 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154817_ok : checkTreeNode 11 72 12 [1,6,0,3,2,0,9,10,8,4] [11] [] t154817 = true := by
  decide +kernel
def t154816 : CertTree := (.advance 8 10 t186198)
theorem t154816_ok : checkTreeNode 11 72 12 [1,6,0,3,2,9,0,10,8,4] [] [] t154816 = true := by
  dsimp only [t154816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186198_ok]
  decide +kernel
def t154815 : CertTree := (.advance 8 10 t186197)
theorem t154815_ok : checkTreeNode 11 72 12 [1,6,0,3,2,9,10,0,8,4] [] [] t154815 = true := by
  dsimp only [t154815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186197_ok]
  decide +kernel
def t154814 : CertTree := (.conflictDup 4 6 8 10)
theorem t154814_ok : checkTreeNode 11 72 12 [1,6,0,3,2,11,10,8,9,4] [] [] t154814 = true := by
  decide +kernel
def t154813 : CertTree := (.conflictDup 0 4 7 10)
theorem t154813_ok : checkTreeNode 11 72 12 [1,6,11,3,2,0,10,8,9,4] [] [] t154813 = true := by
  decide +kernel
def t154812 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154812_ok : checkTreeNode 11 72 12 [1,6,0,3,2,0,10,8,9,4] [11] [] t154812 = true := by
  decide +kernel
def t154811 : CertTree := (.conflictDup 5 7 7 10)
theorem t154811_ok : checkTreeNode 11 72 12 [1,6,0,3,2,10,11,8,9,4] [] [] t154811 = true := by
  decide +kernel
def t154810 : CertTree := (.conflictDup 0 4 7 10)
theorem t154810_ok : checkTreeNode 11 72 12 [1,6,11,3,2,10,0,8,9,4] [] [] t154810 = true := by
  decide +kernel
def t154809 : CertTree := (.dual 10003 [(1429,p 0x2239cc2c418820c2),(4285,p 0x39ce)] [])
theorem t154809_ok : checkTreeNode 11 72 12 [1,6,0,3,2,10,0,8,9,4] [11] [] t154809 = true := by
  decide +kernel
def t154808 : CertTree := (.conflictDup 4 7 7 10)
theorem t154808_ok : checkTreeNode 11 72 12 [1,6,0,3,2,11,9,8,10,4] [] [] t154808 = true := by
  decide +kernel
def t154807 : CertTree := (.conflictDup 2 4 8 10)
theorem t154807_ok : checkTreeNode 11 72 12 [1,6,11,3,2,0,9,8,10,4] [] [] t154807 = true := by
  decide +kernel
def t154806 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154806_ok : checkTreeNode 11 72 12 [1,6,0,3,2,0,9,8,10,4] [11] [] t154806 = true := by
  decide +kernel
def t154805 : CertTree := (.conflictDup 4 6 8 10)
theorem t154805_ok : checkTreeNode 11 72 12 [1,6,0,3,2,11,8,10,9,4] [] [] t154805 = true := by
  decide +kernel
def t154804 : CertTree := (.conflictDup 0 5 7 10)
theorem t154804_ok : checkTreeNode 11 72 12 [1,6,11,3,2,0,8,10,9,4] [] [] t154804 = true := by
  decide +kernel
def t154803 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154803_ok : checkTreeNode 11 72 12 [1,6,0,3,2,0,8,10,9,4] [11] [] t154803 = true := by
  decide +kernel
def t154802 : CertTree := (.conflictDup 4 7 7 9)
theorem t154802_ok : checkTreeNode 11 72 12 [1,6,0,3,2,10,8,11,9,4] [] [] t154802 = true := by
  decide +kernel
def t154801 : CertTree := (.conflictDup 0 3 5 7)
theorem t154801_ok : checkTreeNode 11 72 12 [1,6,11,3,2,10,8,0,9,4] [] [] t154801 = true := by
  decide +kernel
def t154800 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154800_ok : checkTreeNode 11 72 12 [1,6,0,3,2,10,8,0,9,4] [11] [] t154800 = true := by
  decide +kernel
def t154799 : CertTree := (.conflictDup 5 7 7 9)
theorem t154799_ok : checkTreeNode 11 72 12 [1,6,0,3,2,11,8,9,10,4] [] [] t154799 = true := by
  decide +kernel
def t154798 : CertTree := (.conflictDup 2 4 8 10)
theorem t154798_ok : checkTreeNode 11 72 12 [1,6,11,3,2,0,8,9,10,4] [] [] t154798 = true := by
  decide +kernel
def t154797 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154797_ok : checkTreeNode 11 72 12 [1,6,0,3,2,0,8,9,10,4] [11] [] t154797 = true := by
  decide +kernel
def t154709 : CertTree := (.branch false t186098 [(2,t186099),(3,t186100)])
theorem t154709_ok : checkTreeNode 11 72 12 [1,3,0,0,2,8,9,7,6,5] [] [] t154709 = true := by
  dsimp only [t154709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186098_ok,t186099_ok,t186100_ok]
  decide +kernel
def t154708 : CertTree := (.branch false t186095 [(2,t186096),(5,t186097)])
theorem t154708_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,9,7,6,5] [] [] t154708 = true := by
  dsimp only [t154708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186095_ok,t186096_ok,t186097_ok]
  decide +kernel
def t154707 : CertTree := (.advance 1 3 t186094)
theorem t154707_ok : checkTreeNode 11 72 12 [1,3,9,0,2,8,7,0,6,5] [] [] t154707 = true := by
  dsimp only [t154707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186094_ok]
  decide +kernel
def t154706 : CertTree := (.branch false t186091 [(2,t186092),(5,t186093)])
theorem t154706_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,7,9,6,5] [] [] t154706 = true := by
  dsimp only [t154706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186091_ok,t186092_ok,t186093_ok]
  decide +kernel
def t154705 : CertTree := (.branch false t186088 [(2,t186089),(3,t186090)])
theorem t154705_ok : checkTreeNode 11 72 12 [1,3,0,0,2,7,8,10,6,5] [] [] t154705 = true := by
  dsimp only [t154705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186088_ok,t186089_ok,t186090_ok]
  decide +kernel
def t154704 : CertTree := (.advance 3 5 t186087)
theorem t154704_ok : checkTreeNode 11 72 12 [1,3,0,10,2,7,8,0,6,5] [] [] t154704 = true := by
  dsimp only [t154704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186087_ok]
  decide +kernel
def t154703 : CertTree := (.branch false t186084 [(3,t186085),(7,t186086)])
theorem t154703_ok : checkTreeNode 11 72 12 [1,3,10,0,2,7,8,0,6,5] [] [] t154703 = true := by
  dsimp only [t154703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186084_ok,t186085_ok,t186086_ok]
  decide +kernel
def t154702 : CertTree := (.branch false t186080 [(2,t186081),(6,t186082),(7,t186083)])
theorem t154702_ok : checkTreeNode 11 72 12 [1,3,0,8,2,7,0,0,6,5] [] [] t154702 = true := by
  dsimp only [t154702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186080_ok,t186081_ok,t186082_ok,t186083_ok]
  decide +kernel
def t154701 : CertTree := (.branch false t186077 [(2,t186078),(5,t186079)])
theorem t154701_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,10,8,6,5] [] [] t154701 = true := by
  dsimp only [t154701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186077_ok,t186078_ok,t186079_ok]
  decide +kernel
def t154700 : CertTree := (.branch false t186074 [(2,t186075),(5,t186076)])
theorem t154700_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,8,10,6,5] [] [] t154700 = true := by
  dsimp only [t154700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186074_ok,t186075_ok,t186076_ok]
  decide +kernel
def t154699 : CertTree := (.advance 4 6 t186073)
theorem t154699_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,8,0,6,5] [] [] t154699 = true := by
  dsimp only [t154699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186073_ok]
  decide +kernel
def t154698 : CertTree := (.branch false t186069 [(2,t186070),(6,t186071),(7,t186072)])
theorem t154698_ok : checkTreeNode 11 72 12 [1,3,0,7,2,8,0,0,6,5] [] [] t154698 = true := by
  dsimp only [t154698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186069_ok,t186070_ok,t186071_ok,t186072_ok]
  decide +kernel
def t117203 : CertTree := (.branch false t154820 [(2,t154821),(5,t154822)])
theorem t117203_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,10,9,8,4] [] [] t117203 = true := by
  dsimp only [t117203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154820_ok,t154821_ok,t154822_ok]
  decide +kernel
def t117202 : CertTree := (.conflictDup 4 6 8 10)
theorem t117202_ok : checkTreeNode 11 72 11 [1,6,0,3,2,10,0,9,8,4] [] [] t117202 = true := by
  decide +kernel
def t117201 : CertTree := (.conflictDup 1 5 7 10)
theorem t117201_ok : checkTreeNode 11 72 11 [1,6,10,3,2,0,0,9,8,4] [] [] t117201 = true := by
  decide +kernel
def t117200 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t117200_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,0,9,8,4] [10] [] t117200 = true := by
  decide +kernel
def t117199 : CertTree := (.branch false t154817 [(2,t154818),(5,t154819)])
theorem t117199_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,9,10,8,4] [] [] t117199 = true := by
  dsimp only [t117199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154817_ok,t154818_ok,t154819_ok]
  decide +kernel
def t117198 : CertTree := (.conflictDup 4 6 8 10)
theorem t117198_ok : checkTreeNode 11 72 11 [1,6,0,3,2,10,9,0,8,4] [] [] t117198 = true := by
  decide +kernel
def t117197 : CertTree := (.dual 9 [(1,p 0x2a520e3c73143988),(3,p 0x8420318c)] [])
theorem t117197_ok : checkTreeNode 11 72 11 [1,6,10,3,2,0,9,0,8,4] [] [] t117197 = true := by
  decide +kernel
def t117196 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117196_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,9,0,8,4] [10] [] t117196 = true := by
  decide +kernel
def t117195 : CertTree := (.advance 4 6 t154816)
theorem t117195_ok : checkTreeNode 11 72 11 [1,6,0,3,2,9,0,10,8,4] [] [] t117195 = true := by
  dsimp only [t117195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154816_ok]
  decide +kernel
def t117194 : CertTree := (.advance 4 6 t154815)
theorem t117194_ok : checkTreeNode 11 72 11 [1,6,0,3,2,9,10,0,8,4] [] [] t117194 = true := by
  dsimp only [t117194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154815_ok]
  decide +kernel
def t117193 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t117193_ok : checkTreeNode 11 72 11 [1,6,10,3,2,9,0,0,8,4] [] [] t117193 = true := by
  decide +kernel
def t117192 : CertTree := (.dual 9 [(1,p 0x2a990730739439c82c418820c2),(1,p 0x153c739820c6)] [])
theorem t117192_ok : checkTreeNode 11 72 11 [1,6,0,3,2,9,0,0,8,4] [10] [] t117192 = true := by
  decide +kernel
def t117191 : CertTree := (.branch false t154812 [(2,t154813),(5,t154814)])
theorem t117191_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,10,8,9,4] [] [] t117191 = true := by
  dsimp only [t117191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154812_ok,t154813_ok,t154814_ok]
  decide +kernel
def t117190 : CertTree := (.branch false t154809 [(2,t154810),(6,t154811)])
theorem t117190_ok : checkTreeNode 11 72 11 [1,6,0,3,2,10,0,8,9,4] [] [] t117190 = true := by
  dsimp only [t117190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154809_ok,t154810_ok,t154811_ok]
  decide +kernel
def t117189 : CertTree := (.conflictDup 2 4 8 10)
theorem t117189_ok : checkTreeNode 11 72 11 [1,6,10,3,2,0,0,8,9,4] [] [] t117189 = true := by
  decide +kernel
def t117188 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t117188_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,0,8,9,4] [10] [] t117188 = true := by
  decide +kernel
def t117187 : CertTree := (.branch false t154806 [(2,t154807),(5,t154808)])
theorem t117187_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,9,8,10,4] [] [] t117187 = true := by
  dsimp only [t117187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154806_ok,t154807_ok,t154808_ok]
  decide +kernel
def t117186 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t117186_ok : checkTreeNode 11 72 11 [1,6,0,3,2,10,9,8,0,4] [] [] t117186 = true := by
  decide +kernel
def t117185 : CertTree := (.conflictDup 0 3 6 8)
theorem t117185_ok : checkTreeNode 11 72 11 [1,6,10,3,2,0,9,8,0,4] [] [] t117185 = true := by
  decide +kernel
def t117184 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t117184_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,9,8,0,4] [10] [] t117184 = true := by
  decide +kernel
def t117183 : CertTree := (.conflictDup 3 6 8 10)
theorem t117183_ok : checkTreeNode 11 72 11 [1,6,0,3,2,9,0,8,10,4] [] [] t117183 = true := by
  decide +kernel
def t117182 : CertTree := (.dual 12 [(1,p 0xa94940a49c4a4c34618830c2)] [])
theorem t117182_ok : checkTreeNode 11 72 11 [1,6,0,3,2,9,10,8,0,4] [] [] t117182 = true := by
  decide +kernel
def t117181 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t117181_ok : checkTreeNode 11 72 11 [1,6,10,3,2,9,0,8,0,4] [] [] t117181 = true := by
  decide +kernel
def t117180 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t117180_ok : checkTreeNode 11 72 11 [1,6,0,3,2,9,0,8,0,4] [10] [] t117180 = true := by
  decide +kernel
def t117179 : CertTree := (.branch false t154803 [(2,t154804),(5,t154805)])
theorem t117179_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,8,10,9,4] [] [] t117179 = true := by
  dsimp only [t117179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154803_ok,t154804_ok,t154805_ok]
  decide +kernel
def t117178 : CertTree := (.branch false t154800 [(2,t154801),(7,t154802)])
theorem t117178_ok : checkTreeNode 11 72 11 [1,6,0,3,2,10,8,0,9,4] [] [] t117178 = true := by
  dsimp only [t117178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154800_ok,t154801_ok,t154802_ok]
  decide +kernel
def t117177 : CertTree := (.conflictDup 2 4 8 10)
theorem t117177_ok : checkTreeNode 11 72 11 [1,6,10,3,2,0,8,0,9,4] [] [] t117177 = true := by
  decide +kernel
def t117176 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117176_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,8,0,9,4] [10] [] t117176 = true := by
  decide +kernel
def t117175 : CertTree := (.branch false t154797 [(2,t154798),(5,t154799)])
theorem t117175_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,8,9,10,4] [] [] t117175 = true := by
  dsimp only [t117175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154797_ok,t154798_ok,t154799_ok]
  decide +kernel
def t117174 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t117174_ok : checkTreeNode 11 72 11 [1,6,0,3,2,10,8,9,0,4] [] [] t117174 = true := by
  decide +kernel
def t117173 : CertTree := (.conflictDup 0 3 6 8)
theorem t117173_ok : checkTreeNode 11 72 11 [1,6,10,3,2,0,8,9,0,4] [] [] t117173 = true := by
  decide +kernel
def t117172 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t117172_ok : checkTreeNode 11 72 11 [1,6,0,3,2,0,8,9,0,4] [10] [] t117172 = true := by
  decide +kernel
def t117098 : CertTree := (.advance 8 10 t154709)
theorem t117098_ok : checkTreeNode 11 72 11 [1,3,0,0,2,8,9,7,6,5] [] [] t117098 = true := by
  dsimp only [t117098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154709_ok]
  decide +kernel
def t117097 : CertTree := (.advance 8 10 t154708)
theorem t117097_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,9,7,6,5] [] [] t117097 = true := by
  dsimp only [t117097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154708_ok]
  decide +kernel
def t117096 : CertTree := (.conflictDup 4 7 7 10)
theorem t117096_ok : checkTreeNode 11 72 11 [1,3,9,0,2,10,7,8,6,5] [] [] t117096 = true := by
  decide +kernel
def t117095 : CertTree := (.conflictDup 2 4 7 10)
theorem t117095_ok : checkTreeNode 11 72 11 [1,3,9,10,2,0,7,8,6,5] [] [] t117095 = true := by
  decide +kernel
def t117094 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t117094_ok : checkTreeNode 11 72 11 [1,3,9,0,2,0,7,8,6,5] [10] [] t117094 = true := by
  decide +kernel
def t117093 : CertTree := (.advance 8 10 t154707)
theorem t117093_ok : checkTreeNode 11 72 11 [1,3,9,0,2,8,7,0,6,5] [] [] t117093 = true := by
  dsimp only [t117093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154707_ok]
  decide +kernel
def t117092 : CertTree := (.advance 8 10 t154706)
theorem t117092_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,7,9,6,5] [] [] t117092 = true := by
  dsimp only [t117092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154706_ok]
  decide +kernel
def t117091 : CertTree := (.conflictDup 4 7 7 10)
theorem t117091_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,10,8,6,5] [] [] t117091 = true := by
  decide +kernel
def t117090 : CertTree := (.conflictDup 3 6 7 10)
theorem t117090_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,0,8,6,5] [] [] t117090 = true := by
  decide +kernel
def t117089 : CertTree := (.conflictDup 0 3 7 9)
theorem t117089_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,0,8,6,5] [] [] t117089 = true := by
  decide +kernel
def t117088 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t117088_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,0,8,6,5] [10] [] t117088 = true := by
  decide +kernel
def t117087 : CertTree := (.advance 8 10 t154705)
theorem t117087_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,10,6,5] [] [] t117087 = true := by
  dsimp only [t117087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154705_ok]
  decide +kernel
def t117086 : CertTree := (.advance 8 10 t154704)
theorem t117086_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,8,0,6,5] [] [] t117086 = true := by
  dsimp only [t117086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154704_ok]
  decide +kernel
def t117085 : CertTree := (.advance 8 10 t154703)
theorem t117085_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,8,0,6,5] [] [] t117085 = true := by
  dsimp only [t117085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154703_ok]
  decide +kernel
def t117084 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t117084_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,0,6,5] [10] [] t117084 = true := by
  decide +kernel
def t117083 : CertTree := (.advance 8 10 t154702)
theorem t117083_ok : checkTreeNode 11 72 11 [1,3,0,8,2,7,0,0,6,5] [] [] t117083 = true := by
  dsimp only [t117083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154702_ok]
  decide +kernel
def t117082 : CertTree := (.advance 8 10 t154701)
theorem t117082_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,10,8,6,5] [] [] t117082 = true := by
  dsimp only [t117082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154701_ok]
  decide +kernel
def t117081 : CertTree := (.conflictDup 3 6 7 10)
theorem t117081_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,0,8,6,5] [] [] t117081 = true := by
  decide +kernel
def t117080 : CertTree := (.conflictDup 2 5 7 10)
theorem t117080_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,0,8,6,5] [] [] t117080 = true := by
  decide +kernel
def t117079 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t117079_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,0,8,6,5] [10] [] t117079 = true := by
  decide +kernel
def t117078 : CertTree := (.advance 8 10 t154700)
theorem t117078_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,10,6,5] [] [] t117078 = true := by
  dsimp only [t117078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154700_ok]
  decide +kernel
def t117077 : CertTree := (.advance 8 10 t154699)
theorem t117077_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,8,0,6,5] [] [] t117077 = true := by
  dsimp only [t117077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154699_ok]
  decide +kernel
def t117076 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117076_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,8,0,6,5] [] [] t117076 = true := by
  decide +kernel
def t117075 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117075_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,0,6,5] [10] [] t117075 = true := by
  decide +kernel
def t117074 : CertTree := (.advance 8 10 t154698)
theorem t117074_ok : checkTreeNode 11 72 11 [1,3,0,7,2,8,0,0,6,5] [] [] t117074 = true := by
  dsimp only [t117074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154698_ok]
  decide +kernel
def t78682 : CertTree := (.branch false t117200 [(2,t117201),(5,t117202),(6,t117203)])
theorem t78682_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,0,9,8,4] [] [] t78682 = true := by
  dsimp only [t78682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117200_ok,t117201_ok,t117202_ok,t117203_ok]
  decide +kernel
def t78681 : CertTree := (.branch false t117196 [(2,t117197),(5,t117198),(7,t117199)])
theorem t78681_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,9,0,8,4] [] [] t78681 = true := by
  dsimp only [t78681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117196_ok,t117197_ok,t117198_ok,t117199_ok]
  decide +kernel
def t78680 : CertTree := (.branch false t117192 [(2,t117193),(6,t117194),(7,t117195)])
theorem t78680_ok : checkTreeNode 11 72 10 [1,6,0,3,2,9,0,0,8,4] [] [] t78680 = true := by
  dsimp only [t78680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117192_ok,t117193_ok,t117194_ok,t117195_ok]
  decide +kernel
def t78679 : CertTree := (.conflictDup 2 4 8 10)
theorem t78679_ok : checkTreeNode 11 72 10 [1,6,9,3,2,0,0,0,8,4] [] [] t78679 = true := by
  decide +kernel
def t78678 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t78678_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,0,0,8,4] [9] [] t78678 = true := by
  decide +kernel
def t78677 : CertTree := (.branch false t117188 [(2,t117189),(5,t117190),(6,t117191)])
theorem t78677_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,0,8,9,4] [] [] t78677 = true := by
  dsimp only [t78677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117188_ok,t117189_ok,t117190_ok,t117191_ok]
  decide +kernel
def t78676 : CertTree := (.branch false t117184 [(2,t117185),(5,t117186),(8,t117187)])
theorem t78676_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,9,8,0,4] [] [] t78676 = true := by
  dsimp only [t78676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117184_ok,t117185_ok,t117186_ok,t117187_ok]
  decide +kernel
def t78675 : CertTree := (.branch false t117180 [(2,t117181),(6,t117182),(8,t117183)])
theorem t78675_ok : checkTreeNode 11 72 10 [1,6,0,3,2,9,0,8,0,4] [] [] t78675 = true := by
  dsimp only [t78675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117180_ok,t117181_ok,t117182_ok,t117183_ok]
  decide +kernel
def t78674 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t78674_ok : checkTreeNode 11 72 10 [1,6,9,3,2,0,0,8,0,4] [] [] t78674 = true := by
  decide +kernel
def t78673 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t78673_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,0,8,0,4] [9] [] t78673 = true := by
  decide +kernel
def t78672 : CertTree := (.branch false t117176 [(2,t117177),(5,t117178),(7,t117179)])
theorem t78672_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,8,0,9,4] [] [] t78672 = true := by
  dsimp only [t78672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117176_ok,t117177_ok,t117178_ok,t117179_ok]
  decide +kernel
def t78671 : CertTree := (.branch false t117172 [(2,t117173),(5,t117174),(8,t117175)])
theorem t78671_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,8,9,0,4] [] [] t78671 = true := by
  dsimp only [t78671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117172_ok,t117173_ok,t117174_ok,t117175_ok]
  decide +kernel
def t78670 : CertTree := (.dual 10 [(1,p 0x5552907108308414420834518828c2),(1,p 0x264210)] [])
theorem t78670_ok : checkTreeNode 11 72 10 [1,6,0,3,2,9,8,0,0,4] [] [] t78670 = true := by
  decide +kernel
def t78669 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t78669_ok : checkTreeNode 11 72 10 [1,6,9,3,2,0,8,0,0,4] [] [] t78669 = true := by
  decide +kernel
def t78668 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t78668_ok : checkTreeNode 11 72 10 [1,6,0,3,2,0,8,0,0,4] [9] [] t78668 = true := by
  decide +kernel
def t78569 : CertTree := (.conflictDup 4 6 8 10)
theorem t78569_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,8,7,6,5] [] [] t78569 = true := by
  decide +kernel
def t78568 : CertTree := (.conflictDup 3 5 8 10)
theorem t78568_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,8,7,6,5] [] [] t78568 = true := by
  decide +kernel
def t78567 : CertTree := (.conflictDup 0 3 7 9)
theorem t78567_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,8,7,6,5] [] [] t78567 = true := by
  decide +kernel
def t78566 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78566_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,8,7,6,5] [9] [] t78566 = true := by
  decide +kernel
def t78565 : CertTree := (.advance 4 6 t117098)
theorem t78565_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,9,7,6,5] [] [] t78565 = true := by
  dsimp only [t78565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117098_ok]
  decide +kernel
def t78564 : CertTree := (.conflictDup 3 5 8 10)
theorem t78564_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,0,7,6,5] [] [] t78564 = true := by
  decide +kernel
def t78563 : CertTree := (.conflictDup 0 3 7 9)
theorem t78563_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,0,7,6,5] [] [] t78563 = true := by
  decide +kernel
def t78562 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t78562_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,0,7,6,5] [9] [] t78562 = true := by
  decide +kernel
def t78561 : CertTree := (.advance 3 5 t117097)
theorem t78561_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,9,7,6,5] [] [] t78561 = true := by
  dsimp only [t78561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117097_ok]
  decide +kernel
def t78560 : CertTree := (.conflictDup 4 6 8 10)
theorem t78560_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,0,7,6,5] [] [] t78560 = true := by
  decide +kernel
def t78559 : CertTree := (.conflictDup 0 3 7 9)
theorem t78559_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,0,7,6,5] [] [] t78559 = true := by
  decide +kernel
def t78558 : CertTree := (.dual 10003 [(714,p 0x1544731431882c418820c2),(715,p 0x133c631431882c418820c2),(2142,p 0x1e318c)] [])
theorem t78558_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,0,7,6,5] [9] [] t78558 = true := by
  decide +kernel
def t78557 : CertTree := (.conflictDup 4 6 8 10)
theorem t78557_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,7,8,6,5] [] [] t78557 = true := by
  decide +kernel
def t78556 : CertTree := (.conflictDup 3 5 8 10)
theorem t78556_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,7,8,6,5] [] [] t78556 = true := by
  decide +kernel
def t78555 : CertTree := (.branch false t117094 [(3,t117095),(5,t117096)])
theorem t78555_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,7,8,6,5] [] [] t78555 = true := by
  dsimp only [t78555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117094_ok,t117095_ok,t117096_ok]
  decide +kernel
def t78554 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78554_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,7,8,6,5] [9] [] t78554 = true := by
  decide +kernel
def t78553 : CertTree := (.conflictDup 5 7 7 9)
theorem t78553_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,9,6,5] [] [] t78553 = true := by
  decide +kernel
def t78552 : CertTree := (.conflictDup 3 5 8 10)
theorem t78552_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,7,0,6,5] [] [] t78552 = true := by
  decide +kernel
def t78551 : CertTree := (.advance 4 6 t117093)
theorem t78551_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,7,0,6,5] [] [] t78551 = true := by
  dsimp only [t78551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117093_ok]
  decide +kernel
def t78550 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t78550_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,0,6,5] [9] [] t78550 = true := by
  decide +kernel
def t78549 : CertTree := (.advance 3 5 t117092)
theorem t78549_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,9,6,5] [] [] t78549 = true := by
  dsimp only [t78549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117092_ok]
  decide +kernel
def t78548 : CertTree := (.conflictDup 4 6 8 10)
theorem t78548_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,7,0,6,5] [] [] t78548 = true := by
  decide +kernel
def t78547 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t78547_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,7,0,6,5] [] [] t78547 = true := by
  decide +kernel
def t78546 : CertTree := (.dual 9 [(1,p 0x2a4a0e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t78546_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,0,6,5] [9] [] t78546 = true := by
  decide +kernel
def t78545 : CertTree := (.branch false t117088 [(2,t117089),(3,t117090),(6,t117091)])
theorem t78545_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,0,8,6,5] [] [] t78545 = true := by
  dsimp only [t78545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117088_ok,t117089_ok,t117090_ok,t117091_ok]
  decide +kernel
def t78544 : CertTree := (.branch false t117084 [(2,t117085),(3,t117086),(7,t117087)])
theorem t78544_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,8,0,6,5] [] [] t78544 = true := by
  dsimp only [t78544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117084_ok,t117085_ok,t117086_ok,t117087_ok]
  decide +kernel
def t78543 : CertTree := (.advance 3 5 t117083)
theorem t78543_ok : checkTreeNode 11 72 10 [1,3,0,8,2,7,0,0,6,5] [] [] t78543 = true := by
  dsimp only [t78543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117083_ok]
  decide +kernel
def t78542 : CertTree := (.branch false t117079 [(2,t117080),(5,t117081),(6,t117082)])
theorem t78542_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,0,8,6,5] [] [] t78542 = true := by
  dsimp only [t78542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117079_ok,t117080_ok,t117081_ok,t117082_ok]
  decide +kernel
def t78541 : CertTree := (.branch false t117075 [(2,t117076),(5,t117077),(7,t117078)])
theorem t78541_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,8,0,6,5] [] [] t78541 = true := by
  dsimp only [t78541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117075_ok,t117076_ok,t117077_ok,t117078_ok]
  decide +kernel
def t78540 : CertTree := (.advance 4 6 t117074)
theorem t78540_ok : checkTreeNode 11 72 10 [1,3,0,7,2,8,0,0,6,5] [] [] t78540 = true := by
  dsimp only [t78540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117074_ok]
  decide +kernel
def t45265 : CertTree := (.branch false t78678 [(2,t78679),(5,t78680),(6,t78681),(7,t78682)])
theorem t45265_ok : checkTreeNode 11 72 9 [1,6,0,3,2,0,0,0,8,4] [] [] t45265 = true := by
  dsimp only [t45265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78678_ok,t78679_ok,t78680_ok,t78681_ok,t78682_ok]
  decide +kernel
def t45264 : CertTree := (.branch false t78673 [(2,t78674),(5,t78675),(6,t78676),(8,t78677)])
theorem t45264_ok : checkTreeNode 11 72 9 [1,6,0,3,2,0,0,8,0,4] [] [] t45264 = true := by
  dsimp only [t45264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78673_ok,t78674_ok,t78675_ok,t78676_ok,t78677_ok]
  decide +kernel
def t45263 : CertTree := (.branch false t78668 [(2,t78669),(5,t78670),(7,t78671),(8,t78672)])
theorem t45263_ok : checkTreeNode 11 72 9 [1,6,0,3,2,0,8,0,0,4] [] [] t45263 = true := by
  dsimp only [t45263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78668_ok,t78669_ok,t78670_ok,t78671_ok,t78672_ok]
  decide +kernel
def t45262 : CertTree := (.dual 9997 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x264210)] [])
theorem t45262_ok : checkTreeNode 11 72 9 [1,6,0,3,2,8,0,0,0,4] [] [] t45262 = true := by
  decide +kernel
def t45261 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t45261_ok : checkTreeNode 11 72 9 [1,6,8,3,2,0,0,0,0,4] [] [] t45261 = true := by
  decide +kernel
def t45260 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t45260_ok : checkTreeNode 11 72 9 [1,6,0,3,2,0,0,0,0,4] [8] [] t45260 = true := by
  decide +kernel
def t45129 : CertTree := (.branch false t78566 [(2,t78567),(3,t78568),(5,t78569)])
theorem t45129_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,8,7,6,5] [] [] t45129 = true := by
  dsimp only [t45129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78566_ok,t78567_ok,t78568_ok,t78569_ok]
  decide +kernel
def t45128 : CertTree := (.branch false t78562 [(2,t78563),(3,t78564),(6,t78565)])
theorem t45128_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,0,7,6,5] [] [] t45128 = true := by
  dsimp only [t45128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78562_ok,t78563_ok,t78564_ok,t78565_ok]
  decide +kernel
def t45127 : CertTree := (.branch false t78558 [(2,t78559),(5,t78560),(6,t78561)])
theorem t45127_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,0,7,6,5] [] [] t45127 = true := by
  dsimp only [t45127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78558_ok,t78559_ok,t78560_ok,t78561_ok]
  decide +kernel
def t45126 : CertTree := (.conflictDup 1 3 8 10)
theorem t45126_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,0,7,6,5] [] [] t45126 = true := by
  decide +kernel
def t45125 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t45125_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,0,7,6,5] [8] [] t45125 = true := by
  decide +kernel
def t45124 : CertTree := (.branch false t78554 [(2,t78555),(3,t78556),(5,t78557)])
theorem t45124_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,8,6,5] [] [] t45124 = true := by
  dsimp only [t45124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78554_ok,t78555_ok,t78556_ok,t78557_ok]
  decide +kernel
def t45123 : CertTree := (.branch false t78550 [(2,t78551),(3,t78552),(7,t78553)])
theorem t45123_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,7,0,6,5] [] [] t45123 = true := by
  dsimp only [t45123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78550_ok,t78551_ok,t78552_ok,t78553_ok]
  decide +kernel
def t45122 : CertTree := (.branch false t78546 [(2,t78547),(5,t78548),(7,t78549)])
theorem t45122_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,7,0,6,5] [] [] t45122 = true := by
  dsimp only [t45122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78546_ok,t78547_ok,t78548_ok,t78549_ok]
  decide +kernel
def t45121 : CertTree := (.conflictDup 1 3 8 10)
theorem t45121_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,7,0,6,5] [] [] t45121 = true := by
  decide +kernel
def t45120 : CertTree := (.dual 10003 [(556,p 0x54a41c88e628f2c518828c2),(1666,p 0x4c841c78c628b1c318818c2),(1111,p 0x1084063182108)] [])
theorem t45120_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,0,6,5] [8] [] t45120 = true := by
  decide +kernel
def t45119 : CertTree := (.advance 4 6 t78545)
theorem t45119_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,8,6,5] [] [] t45119 = true := by
  dsimp only [t45119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78545_ok]
  decide +kernel
def t45118 : CertTree := (.advance 4 6 t78544)
theorem t45118_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,8,0,6,5] [] [] t45118 = true := by
  dsimp only [t45118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78544_ok]
  decide +kernel
def t45117 : CertTree := (.advance 4 6 t78543)
theorem t45117_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,0,0,6,5] [] [] t45117 = true := by
  dsimp only [t45117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78543_ok]
  decide +kernel
def t45116 : CertTree := (.conflictDup 1 3 8 10)
theorem t45116_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,0,0,6,5] [] [] t45116 = true := by
  decide +kernel
def t45115 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t45115_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,0,6,5] [8] [] t45115 = true := by
  decide +kernel
def t45114 : CertTree := (.advance 3 5 t78542)
theorem t45114_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,8,6,5] [] [] t45114 = true := by
  dsimp only [t45114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78542_ok]
  decide +kernel
def t45113 : CertTree := (.advance 3 5 t78541)
theorem t45113_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,8,0,6,5] [] [] t45113 = true := by
  dsimp only [t45113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78541_ok]
  decide +kernel
def t45112 : CertTree := (.advance 3 5 t78540)
theorem t45112_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,0,0,6,5] [] [] t45112 = true := by
  dsimp only [t45112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78540_ok]
  decide +kernel
def t45111 : CertTree := (.conflictDup 1 3 8 10)
theorem t45111_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,0,0,6,5] [] [] t45111 = true := by
  decide +kernel
def t45110 : CertTree := (.dual 10001 [(667,p 0x55544731439882c518828c2),(666,p 0x5513c6314318824418820c2),(2667,p 0x89e318c)] [])
theorem t45110_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,0,6,5] [8] [] t45110 = true := by
  decide +kernel
def t22307 : CertTree := (.branch false t45260 [(2,t45261),(5,t45262),(6,t45263),(7,t45264),(8,t45265)])
theorem t22307_ok : checkTreeNode 11 72 8 [1,6,0,3,2,0,0,0,0,4] [] [] t22307 = true := by
  dsimp only [t22307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45260_ok,t45261_ok,t45262_ok,t45263_ok,t45264_ok,t45265_ok]
  decide +kernel
def t22137 : CertTree := (.branch false t45125 [(2,t45126),(3,t45127),(5,t45128),(6,t45129)])
theorem t22137_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,7,6,5] [] [] t22137 = true := by
  dsimp only [t22137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45125_ok,t45126_ok,t45127_ok,t45128_ok,t45129_ok]
  decide +kernel
def t22136 : CertTree := (.branch false t45120 [(2,t45121),(3,t45122),(5,t45123),(7,t45124)])
theorem t22136_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,7,0,6,5] [] [] t22136 = true := by
  dsimp only [t22136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45120_ok,t45121_ok,t45122_ok,t45123_ok,t45124_ok]
  decide +kernel
def t22135 : CertTree := (.branch false t45115 [(2,t45116),(3,t45117),(6,t45118),(7,t45119)])
theorem t22135_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,0,0,6,5] [] [] t22135 = true := by
  dsimp only [t22135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45115_ok,t45116_ok,t45117_ok,t45118_ok,t45119_ok]
  decide +kernel
def t22134 : CertTree := (.branch false t45110 [(2,t45111),(5,t45112),(6,t45113),(7,t45114)])
theorem t22134_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,0,0,6,5] [] [] t22134 = true := by
  dsimp only [t22134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45110_ok,t45111_ok,t45112_ok,t45113_ok,t45114_ok]
  decide +kernel
def t22133 : CertTree := (.conflictDup 0 3 8 10)
theorem t22133_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,0,0,6,5] [] [] t22133 = true := by
  decide +kernel
def t22132 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22132_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,0,6,5] [7] [] t22132 = true := by
  decide +kernel
def t8499 : CertTree := (.dual 10001 [(171,p 0x1555528e614728a39079a3082),(641,p 0x1555524e610728839069a3082),(43,p 0x1554739c48a1082),(897,p 0x1521080a1082)] [])
theorem t8499_ok : checkTreeNode 11 72 7 [1,0,0,3,2,6,0,0,0,4] [] [] t8499 = true := by
  decide +kernel
def t8498 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t8498_ok : checkTreeNode 11 72 7 [1,0,6,3,2,0,0,0,0,4] [] [] t8498 = true := by
  decide +kernel
def t8497 : CertTree := (.advance 0 2 t22307)
theorem t8497_ok : checkTreeNode 11 72 7 [1,6,0,3,2,0,0,0,0,4] [] [] t8497 = true := by
  dsimp only [t8497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22307_ok]
  decide +kernel
def t8496 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t8496_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,0,0,4] [6] [] t8496 = true := by
  decide +kernel
def t8399 : CertTree := (.branch false t22132 [(2,t22133),(3,t22134),(5,t22135),(6,t22136),(7,t22137)])
theorem t8399_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,0,6,5] [] [] t8399 = true := by
  dsimp only [t8399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22132_ok,t22133_ok,t22134_ok,t22135_ok,t22136_ok,t22137_ok]
  decide +kernel
end Pure11L72
