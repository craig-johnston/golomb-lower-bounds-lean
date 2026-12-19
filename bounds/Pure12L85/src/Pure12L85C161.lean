import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202034 : CertTree := (.conflictDup 6 8 8 11)
theorem t202034_ok : checkTreeNode 12 85 15 [1,5,0,2,10,9,4,14,7,8,3] [] [] t202034 = true := by
  decide +kernel
def t202033 : CertTree := (.conflictDup 1 3 4 6)
theorem t202033_ok : checkTreeNode 12 85 15 [1,5,14,2,10,9,4,0,7,8,3] [] [] t202033 = true := by
  decide +kernel
def t202032 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202032_ok : checkTreeNode 12 85 15 [1,5,0,2,10,9,4,0,7,8,3] [14] [] t202032 = true := by
  decide +kernel
def t187668 : CertTree := (.conflictDup 4 6 7 9)
theorem t187668_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,4,13,8,7,3] [] [] t187668 = true := by
  decide +kernel
def t187667 : CertTree := (.conflictDup 1 3 8 11)
theorem t187667_ok : checkTreeNode 12 85 14 [1,5,13,2,9,12,4,0,8,7,3] [] [] t187667 = true := by
  decide +kernel
def t187666 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187666_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,4,0,8,7,3] [13] [] t187666 = true := by
  decide +kernel
def t187665 : CertTree := (.branch false t202032 [(2,t202033),(7,t202034)])
theorem t187665_ok : checkTreeNode 12 85 14 [1,5,0,2,10,9,4,0,7,8,3] [] [] t187665 = true := by
  dsimp only [t187665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202032_ok,t202033_ok,t202034_ok]
  decide +kernel
def t160261 : CertTree := (.conflictDup 5 8 8 11)
theorem t160261_ok : checkTreeNode 12 85 13 [1,6,0,2,0,5,4,12,10,8,3] [] [] t160261 = true := by
  decide +kernel
def t160260 : CertTree := (.conflictDup 4 7 8 11)
theorem t160260_ok : checkTreeNode 12 85 13 [1,6,0,2,12,5,4,0,10,8,3] [] [] t160260 = true := by
  decide +kernel
def t160259 : CertTree := (.conflictDup 0 4 8 11)
theorem t160259_ok : checkTreeNode 12 85 13 [1,6,12,2,0,5,4,0,10,8,3] [] [] t160259 = true := by
  decide +kernel
def t160258 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160258_ok : checkTreeNode 12 85 13 [1,6,0,2,0,5,4,0,10,8,3] [12] [] t160258 = true := by
  decide +kernel
def t160257 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t160257_ok : checkTreeNode 12 85 13 [1,6,0,2,0,5,4,10,12,8,3] [] [] t160257 = true := by
  decide +kernel
def t160256 : CertTree := (.conflictDup 3 5 6 8)
theorem t160256_ok : checkTreeNode 12 85 13 [1,6,0,2,12,5,4,10,0,8,3] [] [] t160256 = true := by
  decide +kernel
def t160255 : CertTree := (.conflictDup 2 4 6 8)
theorem t160255_ok : checkTreeNode 12 85 13 [1,6,12,2,0,5,4,10,0,8,3] [] [] t160255 = true := by
  decide +kernel
def t160254 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160254_ok : checkTreeNode 12 85 13 [1,6,0,2,0,5,4,10,0,8,3] [12] [] t160254 = true := by
  decide +kernel
def t160253 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t160253_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,4,12,8,7,3] [] [] t160253 = true := by
  decide +kernel
def t160252 : CertTree := (.branch false t187666 [(2,t187667),(7,t187668)])
theorem t160252_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,4,0,8,7,3] [] [] t160252 = true := by
  dsimp only [t160252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187666_ok,t187667_ok,t187668_ok]
  decide +kernel
def t160251 : CertTree := (.conflictDup 0 3 8 11)
theorem t160251_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,4,0,8,7,3] [] [] t160251 = true := by
  decide +kernel
def t160250 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160250_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,4,0,8,7,3] [12] [] t160250 = true := by
  decide +kernel
def t160249 : CertTree := (.advance 5 7 t187665)
theorem t160249_ok : checkTreeNode 12 85 13 [1,5,0,2,10,9,4,0,7,8,3] [] [] t160249 = true := by
  dsimp only [t160249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187665_ok]
  decide +kernel
def t121847 : CertTree := (.branch false t160258 [(2,t160259),(4,t160260),(7,t160261)])
theorem t121847_ok : checkTreeNode 12 85 12 [1,6,0,2,0,5,4,0,10,8,3] [] [] t121847 = true := by
  dsimp only [t121847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160258_ok,t160259_ok,t160260_ok,t160261_ok]
  decide +kernel
def t121846 : CertTree := (.branch false t160254 [(2,t160255),(4,t160256),(8,t160257)])
theorem t121846_ok : checkTreeNode 12 85 12 [1,6,0,2,0,5,4,10,0,8,3] [] [] t121846 = true := by
  dsimp only [t121846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160254_ok,t160255_ok,t160256_ok,t160257_ok]
  decide +kernel
def t121845 : CertTree := (.conflictDup 6 8 8 10)
theorem t121845_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,4,11,8,7,3] [] [] t121845 = true := by
  decide +kernel
def t121844 : CertTree := (.conflictDup 3 5 5 7)
theorem t121844_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,4,0,8,7,3] [] [] t121844 = true := by
  decide +kernel
def t121843 : CertTree := (.conflictDup 1 4 8 11)
theorem t121843_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,4,0,8,7,3] [] [] t121843 = true := by
  decide +kernel
def t121842 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121842_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,4,0,8,7,3] [11] [] t121842 = true := by
  decide +kernel
def t121841 : CertTree := (.branch false t160250 [(2,t160251),(5,t160252),(7,t160253)])
theorem t121841_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,4,0,8,7,3] [] [] t121841 = true := by
  dsimp only [t121841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160250_ok,t160251_ok,t160252_ok,t160253_ok]
  decide +kernel
def t121840 : CertTree := (.conflictDup 5 8 8 11)
theorem t121840_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,4,8,11,7,3] [] [] t121840 = true := by
  decide +kernel
def t121839 : CertTree := (.conflictDup 3 5 5 7)
theorem t121839_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,4,8,0,7,3] [] [] t121839 = true := by
  decide +kernel
def t121838 : CertTree := (.conflictDup 2 4 5 7)
theorem t121838_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,4,8,0,7,3] [] [] t121838 = true := by
  decide +kernel
def t121837 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121837_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,4,8,0,7,3] [11] [] t121837 = true := by
  decide +kernel
def t121836 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121836_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,4,11,9,7,3] [] [] t121836 = true := by
  decide +kernel
def t121835 : CertTree := (.conflictDup 4 6 8 11)
theorem t121835_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,4,0,9,7,3] [] [] t121835 = true := by
  decide +kernel
def t121834 : CertTree := (.conflictDup 0 4 8 11)
theorem t121834_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,4,0,9,7,3] [] [] t121834 = true := by
  decide +kernel
def t121833 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121833_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,4,0,9,7,3] [11] [] t121833 = true := by
  decide +kernel
def t121832 : CertTree := (.conflictDup 5 8 8 11)
theorem t121832_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,4,9,11,7,3] [] [] t121832 = true := by
  decide +kernel
def t121831 : CertTree := (.conflictDup 3 5 6 8)
theorem t121831_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,4,9,0,7,3] [] [] t121831 = true := by
  decide +kernel
def t121830 : CertTree := (.conflictDup 2 4 6 8)
theorem t121830_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,4,9,0,7,3] [] [] t121830 = true := by
  decide +kernel
def t121829 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121829_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,4,9,0,7,3] [11] [] t121829 = true := by
  decide +kernel
def t121828 : CertTree := (.advance 3 5 t160249)
theorem t121828_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,4,0,7,8,3] [] [] t121828 = true := by
  dsimp only [t121828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160249_ok]
  decide +kernel
def t121827 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t121827_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,4,11,7,9,3] [] [] t121827 = true := by
  decide +kernel
def t121826 : CertTree := (.conflictDup 4 6 8 11)
theorem t121826_ok : checkTreeNode 12 85 12 [1,5,0,2,8,11,4,0,7,9,3] [] [] t121826 = true := by
  decide +kernel
def t121825 : CertTree := (.conflictDup 0 4 8 11)
theorem t121825_ok : checkTreeNode 12 85 12 [1,5,11,2,8,0,4,0,7,9,3] [] [] t121825 = true := by
  decide +kernel
def t121824 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121824_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,4,0,7,9,3] [11] [] t121824 = true := by
  decide +kernel
def t84867 : CertTree := (.advance 9 11 t121847)
theorem t84867_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,4,0,10,8,3] [] [] t84867 = true := by
  dsimp only [t84867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121847_ok]
  decide +kernel
def t84866 : CertTree := (.advance 9 11 t121846)
theorem t84866_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,4,10,0,8,3] [] [] t84866 = true := by
  dsimp only [t84866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121846_ok]
  decide +kernel
def t84865 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c2c418820c2),(4285,p 0x264210)] [])
theorem t84865_ok : checkTreeNode 12 85 11 [1,6,0,2,10,5,4,0,0,8,3] [] [] t84865 = true := by
  decide +kernel
def t84864 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t84864_ok : checkTreeNode 12 85 11 [1,6,10,2,0,5,4,0,0,8,3] [] [] t84864 = true := by
  decide +kernel
def t84863 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84863_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,4,0,0,8,3] [10] [] t84863 = true := by
  decide +kernel
def t84862 : CertTree := (.branch false t121842 [(2,t121843),(4,t121844),(7,t121845)])
theorem t84862_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,4,0,8,7,3] [] [] t84862 = true := by
  dsimp only [t84862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121842_ok,t121843_ok,t121844_ok,t121845_ok]
  decide +kernel
def t84861 : CertTree := (.advance 3 5 t121841)
theorem t84861_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,4,0,8,7,3] [] [] t84861 = true := by
  dsimp only [t84861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121841_ok]
  decide +kernel
def t84860 : CertTree := (.branch false t121837 [(2,t121838),(4,t121839),(8,t121840)])
theorem t84860_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,4,8,0,7,3] [] [] t84860 = true := by
  dsimp only [t84860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121837_ok,t121838_ok,t121839_ok,t121840_ok]
  decide +kernel
def t84859 : CertTree := (.branch false t121833 [(2,t121834),(4,t121835),(7,t121836)])
theorem t84859_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,4,0,9,7,3] [] [] t84859 = true := by
  dsimp only [t84859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121833_ok,t121834_ok,t121835_ok,t121836_ok]
  decide +kernel
def t84858 : CertTree := (.branch false t121829 [(2,t121830),(4,t121831),(8,t121832)])
theorem t84858_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,4,9,0,7,3] [] [] t84858 = true := by
  dsimp only [t84858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121829_ok,t121830_ok,t121831_ok,t121832_ok]
  decide +kernel
def t84857 : CertTree := (.dual 10002 [(233,p 0x2241483c618830c2),(697,p 0x1e394824418820c2),(465,p 0x1e314824418820c2)] [])
theorem t84857_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,4,10,7,8,3] [] [] t84857 = true := by
  decide +kernel
def t84856 : CertTree := (.advance 9 11 t121828)
theorem t84856_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,4,0,7,8,3] [] [] t84856 = true := by
  dsimp only [t84856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121828_ok]
  decide +kernel
def t84855 : CertTree := (.conflictDup 0 4 8 11)
theorem t84855_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,4,0,7,8,3] [] [] t84855 = true := by
  decide +kernel
def t84854 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84854_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,4,0,7,8,3] [10] [] t84854 = true := by
  decide +kernel
def t84853 : CertTree := (.branch false t121824 [(2,t121825),(5,t121826),(7,t121827)])
theorem t84853_ok : checkTreeNode 12 85 11 [1,5,0,2,8,0,4,0,7,9,3] [] [] t84853 = true := by
  dsimp only [t84853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121824_ok,t121825_ok,t121826_ok,t121827_ok]
  decide +kernel
def t84852 : CertTree := (.dual 10002 [(233,p 0x2241483c618830c2),(697,p 0x1e394824418820c2),(465,p 0x1e314824418820c2)] [])
theorem t84852_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,4,10,8,9,3] [] [] t84852 = true := by
  decide +kernel
def t84851 : CertTree := (.conflictDup 3 5 9 11)
theorem t84851_ok : checkTreeNode 12 85 11 [1,5,0,2,10,7,4,0,8,9,3] [] [] t84851 = true := by
  decide +kernel
def t84850 : CertTree := (.conflictDup 2 4 9 11)
theorem t84850_ok : checkTreeNode 12 85 11 [1,5,10,2,0,7,4,0,8,9,3] [] [] t84850 = true := by
  decide +kernel
def t84849 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84849_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,4,0,8,9,3] [10] [] t84849 = true := by
  decide +kernel
def t48876 : CertTree := (.branch false t84863 [(2,t84864),(4,t84865),(7,t84866),(8,t84867)])
theorem t48876_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,4,0,0,8,3] [] [] t48876 = true := by
  dsimp only [t48876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84863_ok,t84864_ok,t84865_ok,t84866_ok,t84867_ok]
  decide +kernel
def t48875 : CertTree := (.dual 9999 [(435,p 0x9a239482c518828c2),(435,p 0x99e39482c418820c2),(434,p 0x89e31482c418820c2)] [])
theorem t48875_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,4,9,8,7,3] [] [] t48875 = true := by
  decide +kernel
def t48874 : CertTree := (.advance 9 11 t84862)
theorem t48874_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,4,0,8,7,3] [] [] t48874 = true := by
  dsimp only [t48874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84862_ok]
  decide +kernel
def t48873 : CertTree := (.advance 9 11 t84861)
theorem t48873_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,4,0,8,7,3] [] [] t48873 = true := by
  dsimp only [t48873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84861_ok]
  decide +kernel
def t48872 : CertTree := (.conflictDup 0 3 8 10)
theorem t48872_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,4,0,8,7,3] [] [] t48872 = true := by
  decide +kernel
def t48871 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48871_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,4,0,8,7,3] [9] [] t48871 = true := by
  decide +kernel
def t48870 : CertTree := (.dual 9999 [(435,p 0x9a239482c518828c2),(435,p 0x99e39482c418820c2),(434,p 0x89e31482c418820c2)] [])
theorem t48870_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,4,8,9,7,3] [] [] t48870 = true := by
  decide +kernel
def t48869 : CertTree := (.advance 9 11 t84860)
theorem t48869_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,4,8,0,7,3] [] [] t48869 = true := by
  dsimp only [t48869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84860_ok]
  decide +kernel
def t48868 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t48868_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,4,8,0,7,3] [] [] t48868 = true := by
  decide +kernel
def t48867 : CertTree := (.dual 10000 [(3333,p 0x5494a06962948),(3334,p 0x1a294a)] [])
theorem t48867_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,4,8,0,7,3] [] [] t48867 = true := by
  decide +kernel
def t48866 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48866_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,4,8,0,7,3] [9] [] t48866 = true := by
  decide +kernel
def t48865 : CertTree := (.advance 9 11 t84859)
theorem t48865_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,0,9,7,3] [] [] t48865 = true := by
  dsimp only [t48865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84859_ok]
  decide +kernel
def t48864 : CertTree := (.advance 9 11 t84858)
theorem t48864_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,9,0,7,3] [] [] t48864 = true := by
  dsimp only [t48864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84858_ok]
  decide +kernel
def t48863 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t48863_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,4,0,0,7,3] [] [] t48863 = true := by
  decide +kernel
def t48862 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t48862_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,4,0,0,7,3] [] [] t48862 = true := by
  decide +kernel
def t48861 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48861_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,0,0,7,3] [9] [] t48861 = true := by
  decide +kernel
def t48860 : CertTree := (.dual 9999 [(435,p 0x9a239482c518828c2),(435,p 0x99e39482c418820c2),(434,p 0x89e31482c418820c2)] [])
theorem t48860_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,4,9,7,8,3] [] [] t48860 = true := by
  decide +kernel
def t48859 : CertTree := (.branch false t84854 [(2,t84855),(4,t84856),(7,t84857)])
theorem t48859_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,4,0,7,8,3] [] [] t48859 = true := by
  dsimp only [t48859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84854_ok,t84855_ok,t84856_ok,t84857_ok]
  decide +kernel
def t48858 : CertTree := (.conflictDup 3 5 9 11)
theorem t48858_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,4,0,7,8,3] [] [] t48858 = true := by
  decide +kernel
def t48857 : CertTree := (.conflictDup 2 4 9 11)
theorem t48857_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,4,0,7,8,3] [] [] t48857 = true := by
  decide +kernel
def t48856 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48856_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,4,0,7,8,3] [9] [] t48856 = true := by
  decide +kernel
def t48855 : CertTree := (.conflictDup 5 7 9 11)
theorem t48855_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,0,7,9,3] [] [] t48855 = true := by
  decide +kernel
def t48854 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48854_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,9,7,0,3] [] [] t48854 = true := by
  decide +kernel
def t48853 : CertTree := (.dual 10005 [(667,p 0xb96a4972d071483094144a083c718838c2),(4000,p 0x5294)] [])
theorem t48853_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,4,0,7,0,3] [] [] t48853 = true := by
  decide +kernel
def t48852 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t48852_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,4,0,7,0,3] [] [] t48852 = true := by
  decide +kernel
def t48851 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48851_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,0,7,0,3] [9] [] t48851 = true := by
  decide +kernel
def t48850 : CertTree := (.advance 3 5 t84853)
theorem t48850_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,4,0,7,9,3] [] [] t48850 = true := by
  dsimp only [t48850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84853_ok]
  decide +kernel
def t48849 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t48849_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,4,9,7,0,3] [] [] t48849 = true := by
  decide +kernel
def t48848 : CertTree := (.dual 4999 [(238,p 0xb96a4972d07128309414420834618830c2),(238,p 0x2e5a925c941c4a0c2c518828c2),(1667,p 0x5294)] [])
theorem t48848_ok : checkTreeNode 12 85 10 [1,5,0,2,8,9,4,0,7,0,3] [] [] t48848 = true := by
  decide +kernel
def t48847 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t48847_ok : checkTreeNode 12 85 10 [1,5,9,2,8,0,4,0,7,0,3] [] [] t48847 = true := by
  decide +kernel
def t48846 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t48846_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,4,0,7,0,3] [9] [] t48846 = true := by
  decide +kernel
def t48845 : CertTree := (.conflictDup 5 7 9 11)
theorem t48845_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,7,0,9,3] [] [] t48845 = true := by
  decide +kernel
def t48844 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48844_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,7,9,0,3] [] [] t48844 = true := by
  decide +kernel
def t48843 : CertTree := (.conflictDup 3 5 6 8)
theorem t48843_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,4,7,0,0,3] [] [] t48843 = true := by
  decide +kernel
def t48842 : CertTree := (.conflictDup 2 4 6 8)
theorem t48842_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,4,7,0,0,3] [] [] t48842 = true := by
  decide +kernel
def t48841 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48841_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,4,7,0,0,3] [9] [] t48841 = true := by
  decide +kernel
def t48840 : CertTree := (.branch false t84849 [(2,t84850),(4,t84851),(7,t84852)])
theorem t48840_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,4,0,8,9,3] [] [] t48840 = true := by
  dsimp only [t48840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84849_ok,t84850_ok,t84851_ok,t84852_ok]
  decide +kernel
def t48839 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48839_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,4,9,8,0,3] [] [] t48839 = true := by
  decide +kernel
def t48838 : CertTree := (.conflictDup 3 5 5 7)
theorem t48838_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,4,0,8,0,3] [] [] t48838 = true := by
  decide +kernel
def t48837 : CertTree := (.conflictDup 2 4 5 7)
theorem t48837_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,4,0,8,0,3] [] [] t48837 = true := by
  decide +kernel
def t48836 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48836_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,4,0,8,0,3] [9] [] t48836 = true := by
  decide +kernel
def t48835 : CertTree := (.conflictDup 6 8 9 11)
theorem t48835_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,4,8,0,9,3] [] [] t48835 = true := by
  decide +kernel
def t48834 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48834_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,4,8,9,0,3] [] [] t48834 = true := by
  decide +kernel
def t48833 : CertTree := (.conflictDup 3 5 5 7)
theorem t48833_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,4,8,0,0,3] [] [] t48833 = true := by
  decide +kernel
def t48832 : CertTree := (.conflictDup 2 4 5 7)
theorem t48832_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,4,8,0,0,3] [] [] t48832 = true := by
  decide +kernel
def t48831 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48831_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,4,8,0,0,3] [9] [] t48831 = true := by
  decide +kernel
def t25129 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t25129_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,4,8,6,7,3] [] [] t25129 = true := by
  decide +kernel
def t25128 : CertTree := (.conflictDup 3 5 9 11)
theorem t25128_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,4,0,6,7,3] [] [] t25128 = true := by
  decide +kernel
def t25127 : CertTree := (.conflictDup 2 4 9 11)
theorem t25127_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,4,0,6,7,3] [] [] t25127 = true := by
  decide +kernel
def t25126 : CertTree := (.conflictDup 0 2 5 7)
theorem t25126_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,4,0,6,7,3] [] [] t25126 = true := by
  decide +kernel
def t25125 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t25125_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,4,0,6,7,3] [8] [] t25125 = true := by
  decide +kernel
def t25124 : CertTree := (.advance 5 7 t48876)
theorem t25124_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,4,0,0,8,3] [] [] t25124 = true := by
  dsimp only [t25124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48876_ok]
  decide +kernel
def t25123 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t25123_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,4,0,8,0,3] [] [] t25123 = true := by
  decide +kernel
def t25122 : CertTree := (.dual 10000 [(286,p 0x175cb4a05a4e2d262241483c618830c2),(285,p 0x175cb4a05a4e292622414834518828c2),(572,p 0xbae525025271a314824418820c2)] [])
theorem t25122_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,4,8,0,0,3] [] [] t25122 = true := by
  decide +kernel
def t25121 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t25121_ok : checkTreeNode 12 85 9 [1,6,0,2,8,5,4,0,0,0,3] [] [] t25121 = true := by
  decide +kernel
def t25120 : CertTree := (.dual 4998 [(144,p 0x175d72d0716831120a41051872883942),(529,p 0x2eba2420e21061a2948),(96,p 0x175d121071a2948),(529,p 0x5d344841c294a)] [])
theorem t25120_ok : checkTreeNode 12 85 9 [1,6,8,2,0,5,4,0,0,0,3] [] [] t25120 = true := by
  decide +kernel
def t25119 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t25119_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,4,0,0,0,3] [8] [] t25119 = true := by
  decide +kernel
def t25118 : CertTree := (.branch false t48871 [(2,t48872),(4,t48873),(5,t48874),(7,t48875)])
theorem t25118_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,0,8,7,3] [] [] t25118 = true := by
  dsimp only [t25118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48871_ok,t48872_ok,t48873_ok,t48874_ok,t48875_ok]
  decide +kernel
def t25117 : CertTree := (.branch false t48866 [(2,t48867),(4,t48868),(5,t48869),(8,t48870)])
theorem t25117_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,8,0,7,3] [] [] t25117 = true := by
  dsimp only [t25117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48866_ok,t48867_ok,t48868_ok,t48869_ok,t48870_ok]
  decide +kernel
def t25116 : CertTree := (.branch false t48861 [(2,t48862),(4,t48863),(7,t48864),(8,t48865)])
theorem t25116_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,4,0,0,7,3] [] [] t25116 = true := by
  dsimp only [t25116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48861_ok,t48862_ok,t48863_ok,t48864_ok,t48865_ok]
  decide +kernel
def t25115 : CertTree := (.conflictDup 3 5 9 11)
theorem t25115_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,4,0,0,7,3] [] [] t25115 = true := by
  decide +kernel
def t25114 : CertTree := (.conflictDup 2 4 9 11)
theorem t25114_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,4,0,0,7,3] [] [] t25114 = true := by
  decide +kernel
def t25113 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t25113_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,0,0,7,3] [8] [] t25113 = true := by
  decide +kernel
def t25112 : CertTree := (.branch false t48856 [(2,t48857),(4,t48858),(5,t48859),(7,t48860)])
theorem t25112_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,0,7,8,3] [] [] t25112 = true := by
  dsimp only [t25112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48856_ok,t48857_ok,t48858_ok,t48859_ok,t48860_ok]
  decide +kernel
def t25111 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25111_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,8,7,0,3] [] [] t25111 = true := by
  decide +kernel
def t25110 : CertTree := (.branch false t48851 [(2,t48852),(4,t48853),(7,t48854),(9,t48855)])
theorem t25110_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,4,0,7,0,3] [] [] t25110 = true := by
  dsimp only [t25110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48851_ok,t48852_ok,t48853_ok,t48854_ok,t48855_ok]
  decide +kernel
def t25109 : CertTree := (.branch false t48846 [(2,t48847),(5,t48848),(7,t48849),(9,t48850)])
theorem t25109_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,4,0,7,0,3] [] [] t25109 = true := by
  dsimp only [t25109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48846_ok,t48847_ok,t48848_ok,t48849_ok,t48850_ok]
  decide +kernel
def t25108 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t25108_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,4,0,7,0,3] [] [] t25108 = true := by
  decide +kernel
def t25107 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t25107_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,0,7,0,3] [8] [] t25107 = true := by
  decide +kernel
def t25106 : CertTree := (.conflictDup 6 8 9 11)
theorem t25106_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,7,0,8,3] [] [] t25106 = true := by
  decide +kernel
def t25105 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25105_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,7,8,0,3] [] [] t25105 = true := by
  decide +kernel
def t25104 : CertTree := (.branch false t48841 [(2,t48842),(4,t48843),(8,t48844),(9,t48845)])
theorem t25104_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,4,7,0,0,3] [] [] t25104 = true := by
  dsimp only [t25104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48841_ok,t48842_ok,t48843_ok,t48844_ok,t48845_ok]
  decide +kernel
def t25103 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25103_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,4,7,0,0,3] [] [] t25103 = true := by
  decide +kernel
def t25102 : CertTree := (.dual 10002 [(55,p 0x175cb4a05a4e4d11ca40c51862883142),(164,p 0x175cb4a05a4e4d11ca40c51852882942),(54,p 0x175cb4a04a4e45118a40c51852882942),(765,p 0x5d72d281293913c62902946),(55,p 0x2eb9494113c62902946),(492,p 0x5cb4a479a2948),(328,p 0x1725291e294a),(218,p 0x2d4a1a294a)] [])
theorem t25102_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,4,7,0,0,3] [] [] t25102 = true := by
  decide +kernel
def t25101 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t25101_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,4,7,0,0,3] [8] [] t25101 = true := by
  decide +kernel
def t25100 : CertTree := (.conflictDup 5 7 9 11)
theorem t25100_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,4,0,0,8,3] [] [] t25100 = true := by
  decide +kernel
def t25099 : CertTree := (.branch false t48836 [(2,t48837),(4,t48838),(7,t48839),(9,t48840)])
theorem t25099_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,4,0,8,0,3] [] [] t25099 = true := by
  dsimp only [t25099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48836_ok,t48837_ok,t48838_ok,t48839_ok,t48840_ok]
  decide +kernel
def t25098 : CertTree := (.branch false t48831 [(2,t48832),(4,t48833),(8,t48834),(9,t48835)])
theorem t25098_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,4,8,0,0,3] [] [] t25098 = true := by
  dsimp only [t25098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48831_ok,t48832_ok,t48833_ok,t48834_ok,t48835_ok]
  decide +kernel
def t25097 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t25097_ok : checkTreeNode 12 85 9 [1,5,0,2,8,7,4,0,0,0,3] [] [] t25097 = true := by
  decide +kernel
def t25096 : CertTree := (.dual 4998 [(144,p 0x175d72d0716831120a41051872883942),(529,p 0x2eba2420e21061a2948),(96,p 0x175d121071a2948),(529,p 0x5d344841c294a)] [])
theorem t25096_ok : checkTreeNode 12 85 9 [1,5,8,2,0,7,4,0,0,0,3] [] [] t25096 = true := by
  decide +kernel
def t25095 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t25095_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,4,0,0,0,3] [8] [] t25095 = true := by
  decide +kernel
def t12227 : CertTree := (.branch false t25125 [(1,t25126),(2,t25127),(4,t25128),(7,t25129)])
theorem t12227_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,4,0,6,7,3] [] [] t12227 = true := by
  dsimp only [t12227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25125_ok,t25126_ok,t25127_ok,t25128_ok,t25129_ok]
  decide +kernel
def t12226 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t12226_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,4,7,6,0,3] [] [] t12226 = true := by
  decide +kernel
def t12225 : CertTree := (.conflictDup 3 5 5 7)
theorem t12225_ok : checkTreeNode 12 85 8 [1,0,0,2,7,5,4,0,6,0,3] [] [] t12225 = true := by
  decide +kernel
def t12224 : CertTree := (.conflictDup 2 4 5 7)
theorem t12224_ok : checkTreeNode 12 85 8 [1,0,7,2,0,5,4,0,6,0,3] [] [] t12224 = true := by
  decide +kernel
def t12223 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e39482c418820c2),(2857,p 0x5294)] [])
theorem t12223_ok : checkTreeNode 12 85 8 [1,7,0,2,0,5,4,0,6,0,3] [] [] t12223 = true := by
  decide +kernel
def t12222 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t12222_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,4,0,6,0,3] [7] [] t12222 = true := by
  decide +kernel
def t12221 : CertTree := (.branch false t25119 [(2,t25120),(4,t25121),(7,t25122),(8,t25123),(9,t25124)])
theorem t12221_ok : checkTreeNode 12 85 8 [1,6,0,2,0,5,4,0,0,0,3] [] [] t12221 = true := by
  dsimp only [t12221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25119_ok,t25120_ok,t25121_ok,t25122_ok,t25123_ok,t25124_ok]
  decide +kernel
def t12220 : CertTree := (.branch false t25113 [(2,t25114),(4,t25115),(5,t25116),(7,t25117),(8,t25118)])
theorem t12220_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,4,0,0,7,3] [] [] t12220 = true := by
  dsimp only [t12220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25113_ok,t25114_ok,t25115_ok,t25116_ok,t25117_ok,t25118_ok]
  decide +kernel
def t12219 : CertTree := (.branch false t25107 [(2,t25108),(4,t25109),(5,t25110),(7,t25111),(9,t25112)])
theorem t12219_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,4,0,7,0,3] [] [] t12219 = true := by
  dsimp only [t12219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25107_ok,t25108_ok,t25109_ok,t25110_ok,t25111_ok,t25112_ok]
  decide +kernel
def t12218 : CertTree := (.branch false t25101 [(2,t25102),(4,t25103),(5,t25104),(8,t25105),(9,t25106)])
theorem t12218_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,4,7,0,0,3] [] [] t12218 = true := by
  dsimp only [t12218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25101_ok,t25102_ok,t25103_ok,t25104_ok,t25105_ok,t25106_ok]
  decide +kernel
def t12217 : CertTree := (.branch false t25095 [(2,t25096),(4,t25097),(7,t25098),(8,t25099),(9,t25100)])
theorem t12217_ok : checkTreeNode 12 85 8 [1,5,0,2,0,7,4,0,0,0,3] [] [] t12217 = true := by
  dsimp only [t12217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25095_ok,t25096_ok,t25097_ok,t25098_ok,t25099_ok,t25100_ok]
  decide +kernel
def t12216 : CertTree := (.dual 10003 [(625,p 0x2ebae5a0e4c8314418834518828c2),(417,p 0x2ebaa4a0e44731439882c518828c2),(208,p 0x5c94a4318c),(1042,p 0x2a4a52)] [])
theorem t12216_ok : checkTreeNode 12 85 8 [1,5,0,2,7,0,4,0,0,0,3] [] [] t12216 = true := by
  decide +kernel
def t12215 : CertTree := (.dual 10002 [(55,p 0x2ebae5a0e4d11ca40c51862883142),(164,p 0x2ebae5a0e4d11ca40c51852882942),(54,p 0x2ebae4a0e45118a40c51852882942),(765,p 0xbaeb9283913c62902946),(55,p 0xbaea9083913c62902946),(492,p 0x5d744841c79a2948),(328,p 0x5d321081e294a),(218,p 0x5a9421081a294a)] [])
theorem t12215_ok : checkTreeNode 12 85 8 [1,5,7,2,0,0,4,0,0,0,3] [] [] t12215 = true := by
  decide +kernel
def t12214 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t12214_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,4,0,0,0,3] [7] [] t12214 = true := by
  decide +kernel
def t5145 : CertTree := (.conflictDup 5 7 9 11)
theorem t5145_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,4,0,0,6,3] [] [] t5145 = true := by
  decide +kernel
def t5144 : CertTree := (.branch false t12222 [(1,t12223),(2,t12224),(4,t12225),(7,t12226),(9,t12227)])
theorem t5144_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,4,0,6,0,3] [] [] t5144 = true := by
  dsimp only [t5144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12222_ok,t12223_ok,t12224_ok,t12225_ok,t12226_ok,t12227_ok]
  decide +kernel
def t5143 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t5143_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,4,6,0,0,3] [] [] t5143 = true := by
  decide +kernel
def t5142 : CertTree := (.dual 48 [(2,p 0x175d72d071283084146962882),(1,p 0xbaeb9283884185922082),(2,p 0xbaeb9083884184922082),(3,p 0x5d744841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t5142_ok : checkTreeNode 12 85 7 [1,0,0,2,6,5,4,0,0,0,3] [] [] t5142 = true := by
  decide +kernel
def t5141 : CertTree := (.dual 10003 [(417,p 0x2ebae520e25061e39481ca3122082),(625,p 0x2ebaa4a0e21061e314818a3122082),(625,p 0x175d3210710830d14a4122082)] [])
theorem t5141_ok : checkTreeNode 12 85 7 [1,0,6,2,0,5,4,0,0,0,3] [] [] t5141 = true := by
  decide +kernel
def t5140 : CertTree := (.advance 0 2 t12221)
theorem t5140_ok : checkTreeNode 12 85 7 [1,6,0,2,0,5,4,0,0,0,3] [] [] t5140 = true := by
  dsimp only [t5140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12221_ok]
  decide +kernel
def t5139 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t5139_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,4,0,0,0,3] [6] [] t5139 = true := by
  decide +kernel
def t5138 : CertTree := (.branch false t12214 [(2,t12215),(4,t12216),(5,t12217),(7,t12218),(8,t12219),(9,t12220)])
theorem t5138_ok : checkTreeNode 12 85 7 [1,5,0,2,0,0,4,0,0,0,3] [] [] t5138 = true := by
  dsimp only [t5138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12214_ok,t12215_ok,t12216_ok,t12217_ok,t12218_ok,t12219_ok,t12220_ok]
  decide +kernel
def t1822 : CertTree := (.dual 10002 [(800,p 0x5d72d281693934482905962882),(133,p 0x5d72d281693933c72905922082),(134,p 0x5d725281293912c52904922082),(533,p 0x16a50631848a1082),(467,p 0x2d4a0a1082)] [])
theorem t1822_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,5,0,0,3] [] [] t1822 = true := by
  decide +kernel
def t1821 : CertTree := (.branch false t5139 [(1,t5140),(2,t5141),(4,t5142),(7,t5143),(8,t5144),(9,t5145)])
theorem t1821_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,4,0,0,0,3] [] [] t1821 = true := by
  dsimp only [t1821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5139_ok,t5140_ok,t5141_ok,t5142_ok,t5143_ok,t5144_ok,t5145_ok]
  decide +kernel
def t1820 : CertTree := (.dual 10000 [(75,p 0x5d75cb41c990628831079a3082),(634,p 0x5d75cb41c89062883106962882),(261,p 0x5d75ca41c88e62873106962882),(37,p 0x175c842078e628631048a1082),(336,p 0x2e525218c60a1082),(672,p 0x1725290a1082)] [])
theorem t1820_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,4,0,0,0,3] [] [] t1820 = true := by
  decide +kernel
def t1819 : CertTree := (.dual 10002 [(833,p 0x5d75c941c89e314814a3122082),(834,p 0x5d74c941c89e314814a3122082)] [])
theorem t1819_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,4,0,0,0,3] [] [] t1819 = true := by
  decide +kernel
def t1818 : CertTree := (.advance 0 2 t5138)
theorem t1818_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,4,0,0,0,3] [] [] t1818 = true := by
  dsimp only [t1818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5138_ok]
  decide +kernel
end Pure12L85
