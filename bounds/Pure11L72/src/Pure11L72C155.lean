import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228879 : CertTree := (.conflictDup 3 5 7 10)
theorem t228879_ok : checkTreeNode 11 72 17 [1,10,3,6,16,4,8,15,2,5] [] [] t228879 = true := by
  decide +kernel
def t228878 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t228878_ok : checkTreeNode 11 72 17 [1,10,3,6,0,4,8,15,2,5] [16] [] t228878 = true := by
  decide +kernel
def t226527 : CertTree := (.conflictDup 0 4 6 10)
theorem t226527_ok : checkTreeNode 11 72 16 [1,8,3,15,13,4,6,14,2,5] [] [] t226527 = true := by
  decide +kernel
def t226526 : CertTree := (.dual 1 [] [])
theorem t226526_ok : checkTreeNode 11 72 16 [1,8,3,0,13,4,6,14,2,5] [15] [] t226526 = true := by
  decide +kernel
def t226525 : CertTree := (.conflictDup 3 5 7 10)
theorem t226525_ok : checkTreeNode 11 72 16 [1,8,3,15,6,4,13,14,2,5] [] [] t226525 = true := by
  decide +kernel
def t226524 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226524_ok : checkTreeNode 11 72 16 [1,8,3,0,6,4,13,14,2,5] [15] [] t226524 = true := by
  decide +kernel
def t226523 : CertTree := (.branch false t228878 [(4,t228879)])
theorem t226523_ok : checkTreeNode 11 72 16 [1,10,3,6,0,4,8,15,2,5] [] [] t226523 = true := by
  dsimp only [t226523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228878_ok,t228879_ok]
  decide +kernel
def t226522 : CertTree := (.conflictDup 1 4 4 6)
theorem t226522_ok : checkTreeNode 11 72 16 [1,10,3,6,15,4,8,0,2,5] [] [] t226522 = true := by
  decide +kernel
def t226521 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t226521_ok : checkTreeNode 11 72 16 [1,10,3,6,0,4,8,0,2,5] [15] [] t226521 = true := by
  decide +kernel
def t221907 : CertTree := (.branch false t226526 [(3,t226527)])
theorem t221907_ok : checkTreeNode 11 72 15 [1,8,3,0,13,4,6,14,2,5] [] [] t221907 = true := by
  dsimp only [t221907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226526_ok,t226527_ok]
  decide +kernel
def t221906 : CertTree := (.conflictDup 2 4 4 6)
theorem t221906_ok : checkTreeNode 11 72 15 [1,8,3,14,13,4,6,0,2,5] [] [] t221906 = true := by
  decide +kernel
def t221905 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221905_ok : checkTreeNode 11 72 15 [1,8,3,0,13,4,6,0,2,5] [14] [] t221905 = true := by
  decide +kernel
def t221904 : CertTree := (.conflictDup 2 4 7 9)
theorem t221904_ok : checkTreeNode 11 72 15 [1,8,3,13,0,4,6,14,2,5] [] [] t221904 = true := by
  decide +kernel
def t221903 : CertTree := (.conflictDup 1 4 4 7)
theorem t221903_ok : checkTreeNode 11 72 15 [1,8,3,13,14,4,6,0,2,5] [] [] t221903 = true := by
  decide +kernel
def t221902 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221902_ok : checkTreeNode 11 72 15 [1,8,3,13,0,4,6,0,2,5] [14] [] t221902 = true := by
  decide +kernel
def t221901 : CertTree := (.branch false t226524 [(3,t226525)])
theorem t221901_ok : checkTreeNode 11 72 15 [1,8,3,0,6,4,13,14,2,5] [] [] t221901 = true := by
  dsimp only [t221901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226524_ok,t226525_ok]
  decide +kernel
def t221900 : CertTree := (.conflictDup 2 4 5 7)
theorem t221900_ok : checkTreeNode 11 72 15 [1,8,3,14,6,4,13,0,2,5] [] [] t221900 = true := by
  decide +kernel
def t221899 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221899_ok : checkTreeNode 11 72 15 [1,8,3,0,6,4,13,0,2,5] [14] [] t221899 = true := by
  decide +kernel
def t221898 : CertTree := (.conflictDup 2 4 7 9)
theorem t221898_ok : checkTreeNode 11 72 15 [1,8,3,13,6,4,0,14,2,5] [] [] t221898 = true := by
  decide +kernel
def t221897 : CertTree := (.conflictDup 1 4 4 7)
theorem t221897_ok : checkTreeNode 11 72 15 [1,8,3,13,6,4,14,0,2,5] [] [] t221897 = true := by
  decide +kernel
def t221896 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t221896_ok : checkTreeNode 11 72 15 [1,8,3,13,6,4,0,0,2,5] [14] [] t221896 = true := by
  decide +kernel
def t221895 : CertTree := (.branch false t226521 [(4,t226522),(7,t226523)])
theorem t221895_ok : checkTreeNode 11 72 15 [1,10,3,6,0,4,8,0,2,5] [] [] t221895 = true := by
  dsimp only [t221895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226521_ok,t226522_ok,t226523_ok]
  decide +kernel
def t211121 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t211121_ok : checkTreeNode 11 72 14 [1,8,3,0,0,4,6,13,2,5] [] [] t211121 = true := by
  decide +kernel
def t211120 : CertTree := (.branch false t221905 [(3,t221906),(7,t221907)])
theorem t211120_ok : checkTreeNode 11 72 14 [1,8,3,0,13,4,6,0,2,5] [] [] t211120 = true := by
  dsimp only [t211120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221905_ok,t221906_ok,t221907_ok]
  decide +kernel
def t211119 : CertTree := (.branch false t221902 [(4,t221903),(7,t221904)])
theorem t211119_ok : checkTreeNode 11 72 14 [1,8,3,13,0,4,6,0,2,5] [] [] t211119 = true := by
  dsimp only [t211119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221902_ok,t221903_ok,t221904_ok]
  decide +kernel
def t211118 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211118_ok : checkTreeNode 11 72 14 [1,8,3,0,0,4,6,0,2,5] [13] [] t211118 = true := by
  decide +kernel
def t211117 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t211117_ok : checkTreeNode 11 72 14 [1,8,3,0,6,4,0,13,2,5] [] [] t211117 = true := by
  decide +kernel
def t211116 : CertTree := (.branch false t221899 [(3,t221900),(7,t221901)])
theorem t211116_ok : checkTreeNode 11 72 14 [1,8,3,0,6,4,13,0,2,5] [] [] t211116 = true := by
  dsimp only [t211116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221899_ok,t221900_ok,t221901_ok]
  decide +kernel
def t211115 : CertTree := (.branch false t221896 [(6,t221897),(7,t221898)])
theorem t211115_ok : checkTreeNode 11 72 14 [1,8,3,13,6,4,0,0,2,5] [] [] t211115 = true := by
  dsimp only [t211115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221896_ok,t221897_ok,t221898_ok]
  decide +kernel
def t211114 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211114_ok : checkTreeNode 11 72 14 [1,8,3,0,6,4,0,0,2,5] [13] [] t211114 = true := by
  decide +kernel
def t211113 : CertTree := (.advance 0 3 t221895)
theorem t211113_ok : checkTreeNode 11 72 14 [1,10,3,6,0,4,8,0,2,5] [] [] t211113 = true := by
  dsimp only [t211113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221895_ok]
  decide +kernel
def t211112 : CertTree := (.conflictDup 1 4 7 10)
theorem t211112_ok : checkTreeNode 11 72 14 [1,11,3,7,0,4,5,13,2,6] [] [] t211112 = true := by
  decide +kernel
def t211111 : CertTree := (.conflictDup 0 4 4 7)
theorem t211111_ok : checkTreeNode 11 72 14 [1,11,3,7,13,4,5,0,2,6] [] [] t211111 = true := by
  decide +kernel
def t211110 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211110_ok : checkTreeNode 11 72 14 [1,11,3,7,0,4,5,0,2,6] [13] [] t211110 = true := by
  decide +kernel
def t190070 : CertTree := (.conflictDup 4 7 7 10)
theorem t190070_ok : checkTreeNode 11 72 13 [1,0,3,8,9,4,6,12,2,5] [] [] t190070 = true := by
  decide +kernel
def t190069 : CertTree := (.conflictDup 0 2 4 6)
theorem t190069_ok : checkTreeNode 11 72 13 [1,12,3,8,9,4,6,0,2,5] [] [] t190069 = true := by
  decide +kernel
def t190068 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190068_ok : checkTreeNode 11 72 13 [1,0,3,8,9,4,6,0,2,5] [12] [] t190068 = true := by
  decide +kernel
def t190067 : CertTree := (.branch false t211118 [(3,t211119),(4,t211120),(7,t211121)])
theorem t190067_ok : checkTreeNode 11 72 13 [1,8,3,0,0,4,6,0,2,5] [] [] t190067 = true := by
  dsimp only [t190067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211118_ok,t211119_ok,t211120_ok,t211121_ok]
  decide +kernel
def t190066 : CertTree := (.branch false t211114 [(3,t211115),(6,t211116),(7,t211117)])
theorem t190066_ok : checkTreeNode 11 72 13 [1,8,3,0,6,4,0,0,2,5] [] [] t190066 = true := by
  dsimp only [t190066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211114_ok,t211115_ok,t211116_ok,t211117_ok]
  decide +kernel
def t190065 : CertTree := (.advance 1 3 t211113)
theorem t190065_ok : checkTreeNode 11 72 13 [1,10,3,6,0,4,8,0,2,5] [] [] t190065 = true := by
  dsimp only [t190065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211113_ok]
  decide +kernel
def t190064 : CertTree := (.branch false t211110 [(4,t211111),(7,t211112)])
theorem t190064_ok : checkTreeNode 11 72 13 [1,11,3,7,0,4,5,0,2,6] [] [] t190064 = true := by
  dsimp only [t190064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211110_ok,t211111_ok,t211112_ok]
  decide +kernel
def t160268 : CertTree := (.conflictDup 3 5 6 9)
theorem t160268_ok : checkTreeNode 11 72 12 [1,0,3,9,10,4,11,6,2,5] [] [] t160268 = true := by
  decide +kernel
def t160267 : CertTree := (.conflictDup 1 3 4 6)
theorem t160267_ok : checkTreeNode 11 72 12 [1,11,3,9,10,4,0,6,2,5] [] [] t160267 = true := by
  decide +kernel
def t160266 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t160266_ok : checkTreeNode 11 72 12 [1,0,3,9,10,4,0,6,2,5] [11] [] t160266 = true := by
  decide +kernel
def t160265 : CertTree := (.branch false t190068 [(1,t190069),(7,t190070)])
theorem t160265_ok : checkTreeNode 11 72 12 [1,0,3,8,9,4,6,0,2,5] [] [] t160265 = true := by
  dsimp only [t160265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190068_ok,t190069_ok,t190070_ok]
  decide +kernel
def t160264 : CertTree := (.advance 0 3 t190067)
theorem t160264_ok : checkTreeNode 11 72 12 [1,8,3,0,0,4,6,0,2,5] [] [] t160264 = true := by
  dsimp only [t160264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190067_ok]
  decide +kernel
def t160263 : CertTree := (.advance 0 3 t190066)
theorem t160263_ok : checkTreeNode 11 72 12 [1,8,3,0,6,4,0,0,2,5] [] [] t160263 = true := by
  dsimp only [t160263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190066_ok]
  decide +kernel
def t160262 : CertTree := (.conflictDup 5 7 7 10)
theorem t160262_ok : checkTreeNode 11 72 12 [1,0,3,6,0,4,11,8,2,5] [] [] t160262 = true := by
  decide +kernel
def t160261 : CertTree := (.conflictDup 4 6 7 10)
theorem t160261_ok : checkTreeNode 11 72 12 [1,0,3,6,11,4,0,8,2,5] [] [] t160261 = true := by
  decide +kernel
def t160260 : CertTree := (.conflictDup 0 3 7 10)
theorem t160260_ok : checkTreeNode 11 72 12 [1,11,3,6,0,4,0,8,2,5] [] [] t160260 = true := by
  decide +kernel
def t160259 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t160259_ok : checkTreeNode 11 72 12 [1,0,3,6,0,4,0,8,2,5] [11] [] t160259 = true := by
  decide +kernel
def t160258 : CertTree := (.conflictDup 2 5 6 8)
theorem t160258_ok : checkTreeNode 11 72 12 [1,0,3,6,10,4,8,11,2,5] [] [] t160258 = true := by
  decide +kernel
def t160257 : CertTree := (.conflictDup 0 2 5 7)
theorem t160257_ok : checkTreeNode 11 72 12 [1,11,3,6,10,4,8,0,2,5] [] [] t160257 = true := by
  decide +kernel
def t160256 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160256_ok : checkTreeNode 11 72 12 [1,0,3,6,10,4,8,0,2,5] [11] [] t160256 = true := by
  decide +kernel
def t160255 : CertTree := (.advance 5 7 t190065)
theorem t160255_ok : checkTreeNode 11 72 12 [1,10,3,6,0,4,8,0,2,5] [] [] t160255 = true := by
  dsimp only [t160255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190065_ok]
  decide +kernel
def t160254 : CertTree := (.conflictDup 2 5 5 9)
theorem t160254_ok : checkTreeNode 11 72 12 [1,0,3,9,10,4,11,5,2,6] [] [] t160254 = true := by
  decide +kernel
def t160253 : CertTree := (.conflictDup 1 3 4 6)
theorem t160253_ok : checkTreeNode 11 72 12 [1,11,3,9,10,4,0,5,2,6] [] [] t160253 = true := by
  decide +kernel
def t160252 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t160252_ok : checkTreeNode 11 72 12 [1,0,3,9,10,4,0,5,2,6] [11] [] t160252 = true := by
  decide +kernel
def t160251 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t160251_ok : checkTreeNode 11 72 12 [1,0,3,7,0,4,5,11,2,6] [] [] t160251 = true := by
  decide +kernel
def t160250 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t160250_ok : checkTreeNode 11 72 12 [1,0,3,7,11,4,5,0,2,6] [] [] t160250 = true := by
  decide +kernel
def t160249 : CertTree := (.advance 0 2 t190064)
theorem t160249_ok : checkTreeNode 11 72 12 [1,11,3,7,0,4,5,0,2,6] [] [] t160249 = true := by
  dsimp only [t160249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190064_ok]
  decide +kernel
def t160248 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t160248_ok : checkTreeNode 11 72 12 [1,0,3,7,0,4,5,0,2,6] [11] [] t160248 = true := by
  decide +kernel
def t123931 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t123931_ok : checkTreeNode 11 72 11 [1,0,3,9,0,4,10,6,2,5] [] [] t123931 = true := by
  decide +kernel
def t123930 : CertTree := (.branch false t160266 [(1,t160267),(6,t160268)])
theorem t123930_ok : checkTreeNode 11 72 11 [1,0,3,9,10,4,0,6,2,5] [] [] t123930 = true := by
  dsimp only [t123930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160266_ok,t160267_ok,t160268_ok]
  decide +kernel
def t123929 : CertTree := (.conflictDup 1 3 7 10)
theorem t123929_ok : checkTreeNode 11 72 11 [1,10,3,9,0,4,0,6,2,5] [] [] t123929 = true := by
  decide +kernel
def t123928 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t123928_ok : checkTreeNode 11 72 11 [1,0,3,9,0,4,0,6,2,5] [10] [] t123928 = true := by
  decide +kernel
def t123927 : CertTree := (.advance 2 4 t160265)
theorem t123927_ok : checkTreeNode 11 72 11 [1,0,3,8,9,4,6,0,2,5] [] [] t123927 = true := by
  dsimp only [t123927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160265_ok]
  decide +kernel
def t123926 : CertTree := (.advance 1 3 t160264)
theorem t123926_ok : checkTreeNode 11 72 11 [1,8,3,0,0,4,6,0,2,5] [] [] t123926 = true := by
  dsimp only [t123926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160264_ok]
  decide +kernel
def t123925 : CertTree := (.advance 1 3 t160263)
theorem t123925_ok : checkTreeNode 11 72 11 [1,8,3,0,6,4,0,0,2,5] [] [] t123925 = true := by
  dsimp only [t123925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160263_ok]
  decide +kernel
def t123924 : CertTree := (.branch false t160259 [(1,t160260),(4,t160261),(6,t160262)])
theorem t123924_ok : checkTreeNode 11 72 11 [1,0,3,6,0,4,0,8,2,5] [] [] t123924 = true := by
  dsimp only [t123924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160259_ok,t160260_ok,t160261_ok,t160262_ok]
  decide +kernel
def t123923 : CertTree := (.conflictDup 5 7 7 9)
theorem t123923_ok : checkTreeNode 11 72 11 [1,0,3,6,0,4,8,10,2,5] [] [] t123923 = true := by
  decide +kernel
def t123922 : CertTree := (.branch false t160256 [(1,t160257),(7,t160258)])
theorem t123922_ok : checkTreeNode 11 72 11 [1,0,3,6,10,4,8,0,2,5] [] [] t123922 = true := by
  dsimp only [t123922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160256_ok,t160257_ok,t160258_ok]
  decide +kernel
def t123921 : CertTree := (.advance 0 2 t160255)
theorem t123921_ok : checkTreeNode 11 72 11 [1,10,3,6,0,4,8,0,2,5] [] [] t123921 = true := by
  dsimp only [t123921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160255_ok]
  decide +kernel
def t123920 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123920_ok : checkTreeNode 11 72 11 [1,0,3,6,0,4,8,0,2,5] [10] [] t123920 = true := by
  decide +kernel
def t123919 : CertTree := (.conflictDup 2 5 7 10)
theorem t123919_ok : checkTreeNode 11 72 11 [1,0,3,6,8,4,0,10,2,5] [] [] t123919 = true := by
  decide +kernel
def t123918 : CertTree := (.conflictDup 3 5 5 7)
theorem t123918_ok : checkTreeNode 11 72 11 [1,0,3,6,8,4,10,0,2,5] [] [] t123918 = true := by
  decide +kernel
def t123917 : CertTree := (.conflictDup 0 3 3 5)
theorem t123917_ok : checkTreeNode 11 72 11 [1,10,3,6,8,4,0,0,2,5] [] [] t123917 = true := by
  decide +kernel
def t123916 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t123916_ok : checkTreeNode 11 72 11 [1,0,3,6,8,4,0,0,2,5] [10] [] t123916 = true := by
  decide +kernel
def t123915 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123915_ok : checkTreeNode 11 72 11 [1,0,3,9,0,4,10,5,2,6] [] [] t123915 = true := by
  decide +kernel
def t123914 : CertTree := (.branch false t160252 [(1,t160253),(6,t160254)])
theorem t123914_ok : checkTreeNode 11 72 11 [1,0,3,9,10,4,0,5,2,6] [] [] t123914 = true := by
  dsimp only [t123914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160252_ok,t160253_ok,t160254_ok]
  decide +kernel
def t123913 : CertTree := (.conflictDup 1 3 7 10)
theorem t123913_ok : checkTreeNode 11 72 11 [1,10,3,9,0,4,0,5,2,6] [] [] t123913 = true := by
  decide +kernel
def t123912 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t123912_ok : checkTreeNode 11 72 11 [1,0,3,9,0,4,0,5,2,6] [10] [] t123912 = true := by
  decide +kernel
def t123911 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t123911_ok : checkTreeNode 11 72 11 [1,0,3,0,7,4,5,10,2,6] [] [] t123911 = true := by
  decide +kernel
def t123910 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t123910_ok : checkTreeNode 11 72 11 [1,0,3,10,7,4,5,0,2,6] [] [] t123910 = true := by
  decide +kernel
def t123909 : CertTree := (.conflictDup 0 2 4 6)
theorem t123909_ok : checkTreeNode 11 72 11 [1,10,3,0,7,4,5,0,2,6] [] [] t123909 = true := by
  decide +kernel
def t123908 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t123908_ok : checkTreeNode 11 72 11 [1,0,3,0,7,4,5,0,2,6] [10] [] t123908 = true := by
  decide +kernel
def t123907 : CertTree := (.branch false t160248 [(1,t160249),(4,t160250),(7,t160251)])
theorem t123907_ok : checkTreeNode 11 72 11 [1,0,3,7,0,4,5,0,2,6] [] [] t123907 = true := by
  dsimp only [t123907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160248_ok,t160249_ok,t160250_ok,t160251_ok]
  decide +kernel
def t123906 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t123906_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,7,10,2,6] [] [] t123906 = true := by
  decide +kernel
def t123905 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t123905_ok : checkTreeNode 11 72 11 [1,0,3,10,5,4,7,0,2,6] [] [] t123905 = true := by
  decide +kernel
def t123904 : CertTree := (.conflictDup 0 2 5 7)
theorem t123904_ok : checkTreeNode 11 72 11 [1,10,3,0,5,4,7,0,2,6] [] [] t123904 = true := by
  decide +kernel
def t123903 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t123903_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,7,0,2,6] [10] [] t123903 = true := by
  decide +kernel
def t85068 : CertTree := (.conflictDup 5 7 7 10)
theorem t85068_ok : checkTreeNode 11 72 10 [1,0,3,0,0,4,9,6,2,5] [] [] t85068 = true := by
  decide +kernel
def t85067 : CertTree := (.conflictDup 4 6 7 10)
theorem t85067_ok : checkTreeNode 11 72 10 [1,0,3,0,9,4,0,6,2,5] [] [] t85067 = true := by
  decide +kernel
def t85066 : CertTree := (.branch false t123928 [(1,t123929),(4,t123930),(6,t123931)])
theorem t85066_ok : checkTreeNode 11 72 10 [1,0,3,9,0,4,0,6,2,5] [] [] t85066 = true := by
  dsimp only [t85066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123928_ok,t123929_ok,t123930_ok,t123931_ok]
  decide +kernel
def t85065 : CertTree := (.conflictDup 0 3 7 10)
theorem t85065_ok : checkTreeNode 11 72 10 [1,9,3,0,0,4,0,6,2,5] [] [] t85065 = true := by
  decide +kernel
def t85064 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t85064_ok : checkTreeNode 11 72 10 [1,0,3,0,0,4,0,6,2,5] [9] [] t85064 = true := by
  decide +kernel
def t85063 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t85063_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,6,9,2,5] [] [] t85063 = true := by
  decide +kernel
def t85062 : CertTree := (.conflictDup 2 4 4 6)
theorem t85062_ok : checkTreeNode 11 72 10 [1,0,3,9,8,4,6,0,2,5] [] [] t85062 = true := by
  decide +kernel
def t85061 : CertTree := (.conflictDup 0 2 5 7)
theorem t85061_ok : checkTreeNode 11 72 10 [1,9,3,0,8,4,6,0,2,5] [] [] t85061 = true := by
  decide +kernel
def t85060 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85060_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,6,0,2,5] [9] [] t85060 = true := by
  decide +kernel
def t85059 : CertTree := (.conflictDup 2 4 7 9)
theorem t85059_ok : checkTreeNode 11 72 10 [1,0,3,8,0,4,6,9,2,5] [] [] t85059 = true := by
  decide +kernel
def t85058 : CertTree := (.advance 5 7 t123927)
theorem t85058_ok : checkTreeNode 11 72 10 [1,0,3,8,9,4,6,0,2,5] [] [] t85058 = true := by
  dsimp only [t85058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123927_ok]
  decide +kernel
def t85057 : CertTree := (.conflictDup 0 2 5 7)
theorem t85057_ok : checkTreeNode 11 72 10 [1,9,3,8,0,4,6,0,2,5] [] [] t85057 = true := by
  decide +kernel
def t85056 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85056_ok : checkTreeNode 11 72 10 [1,0,3,8,0,4,6,0,2,5] [9] [] t85056 = true := by
  decide +kernel
def t85055 : CertTree := (.advance 5 7 t123926)
theorem t85055_ok : checkTreeNode 11 72 10 [1,8,3,0,0,4,6,0,2,5] [] [] t85055 = true := by
  dsimp only [t85055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123926_ok]
  decide +kernel
def t85054 : CertTree := (.dual 10000 [(2500,p 0xb14830e1882)] [])
theorem t85054_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,8,9,2,5] [] [] t85054 = true := by
  decide +kernel
def t85053 : CertTree := (.conflictDup 2 4 5 7)
theorem t85053_ok : checkTreeNode 11 72 10 [1,0,3,9,6,4,8,0,2,5] [] [] t85053 = true := by
  decide +kernel
def t85052 : CertTree := (.conflictDup 1 3 5 7)
theorem t85052_ok : checkTreeNode 11 72 10 [1,9,3,0,6,4,8,0,2,5] [] [] t85052 = true := by
  decide +kernel
def t85051 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85051_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,8,0,2,5] [9] [] t85051 = true := by
  decide +kernel
def t85050 : CertTree := (.conflictDup 2 4 7 9)
theorem t85050_ok : checkTreeNode 11 72 10 [1,0,3,8,6,4,0,9,2,5] [] [] t85050 = true := by
  decide +kernel
def t85049 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t85049_ok : checkTreeNode 11 72 10 [1,0,3,8,6,4,9,0,2,5] [] [] t85049 = true := by
  decide +kernel
def t85048 : CertTree := (.conflictDup 0 2 4 6)
theorem t85048_ok : checkTreeNode 11 72 10 [1,9,3,8,6,4,0,0,2,5] [] [] t85048 = true := by
  decide +kernel
def t85047 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85047_ok : checkTreeNode 11 72 10 [1,0,3,8,6,4,0,0,2,5] [9] [] t85047 = true := by
  decide +kernel
def t85046 : CertTree := (.advance 4 6 t123925)
theorem t85046_ok : checkTreeNode 11 72 10 [1,8,3,0,6,4,0,0,2,5] [] [] t85046 = true := by
  dsimp only [t85046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123925_ok]
  decide +kernel
def t85045 : CertTree := (.advance 7 9 t123924)
theorem t85045_ok : checkTreeNode 11 72 10 [1,0,3,6,0,4,0,8,2,5] [] [] t85045 = true := by
  dsimp only [t85045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123924_ok]
  decide +kernel
def t85044 : CertTree := (.branch false t123920 [(1,t123921),(4,t123922),(7,t123923)])
theorem t85044_ok : checkTreeNode 11 72 10 [1,0,3,6,0,4,8,0,2,5] [] [] t85044 = true := by
  dsimp only [t85044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123920_ok,t123921_ok,t123922_ok,t123923_ok]
  decide +kernel
def t85043 : CertTree := (.branch false t123916 [(1,t123917),(6,t123918),(7,t123919)])
theorem t85043_ok : checkTreeNode 11 72 10 [1,0,3,6,8,4,0,0,2,5] [] [] t85043 = true := by
  dsimp only [t85043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123916_ok,t123917_ok,t123918_ok,t123919_ok]
  decide +kernel
def t85042 : CertTree := (.conflictDup 5 7 7 10)
theorem t85042_ok : checkTreeNode 11 72 10 [1,0,3,0,0,4,9,5,2,6] [] [] t85042 = true := by
  decide +kernel
def t85041 : CertTree := (.conflictDup 4 6 7 10)
theorem t85041_ok : checkTreeNode 11 72 10 [1,0,3,0,9,4,0,5,2,6] [] [] t85041 = true := by
  decide +kernel
def t85040 : CertTree := (.branch false t123912 [(1,t123913),(4,t123914),(6,t123915)])
theorem t85040_ok : checkTreeNode 11 72 10 [1,0,3,9,0,4,0,5,2,6] [] [] t85040 = true := by
  dsimp only [t85040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123912_ok,t123913_ok,t123914_ok,t123915_ok]
  decide +kernel
def t85039 : CertTree := (.conflictDup 0 3 7 10)
theorem t85039_ok : checkTreeNode 11 72 10 [1,9,3,0,0,4,0,5,2,6] [] [] t85039 = true := by
  decide +kernel
def t85038 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t85038_ok : checkTreeNode 11 72 10 [1,0,3,0,0,4,0,5,2,6] [9] [] t85038 = true := by
  decide +kernel
def t85037 : CertTree := (.branch false t123908 [(1,t123909),(3,t123910),(7,t123911)])
theorem t85037_ok : checkTreeNode 11 72 10 [1,0,3,0,7,4,5,0,2,6] [] [] t85037 = true := by
  dsimp only [t85037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123908_ok,t123909_ok,t123910_ok,t123911_ok]
  decide +kernel
def t85036 : CertTree := (.advance 2 4 t123907)
theorem t85036_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,5,0,2,6] [] [] t85036 = true := by
  dsimp only [t85036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123907_ok]
  decide +kernel
def t85035 : CertTree := (.branch false t123903 [(1,t123904),(3,t123905),(7,t123906)])
theorem t85035_ok : checkTreeNode 11 72 10 [1,0,3,0,5,4,7,0,2,6] [] [] t85035 = true := by
  dsimp only [t85035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123903_ok,t123904_ok,t123905_ok,t123906_ok]
  decide +kernel
def t50849 : CertTree := (.branch false t85064 [(1,t85065),(3,t85066),(4,t85067),(6,t85068)])
theorem t50849_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,0,6,2,5] [] [] t50849 = true := by
  dsimp only [t50849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85064_ok,t85065_ok,t85066_ok,t85067_ok,t85068_ok]
  decide +kernel
def t50848 : CertTree := (.conflictDup 5 7 7 9)
theorem t50848_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,6,8,2,5] [] [] t50848 = true := by
  decide +kernel
def t50847 : CertTree := (.branch false t85060 [(1,t85061),(3,t85062),(7,t85063)])
theorem t50847_ok : checkTreeNode 11 72 9 [1,0,3,0,8,4,6,0,2,5] [] [] t50847 = true := by
  dsimp only [t50847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85060_ok,t85061_ok,t85062_ok,t85063_ok]
  decide +kernel
def t50846 : CertTree := (.branch false t85056 [(1,t85057),(4,t85058),(7,t85059)])
theorem t50846_ok : checkTreeNode 11 72 9 [1,0,3,8,0,4,6,0,2,5] [] [] t50846 = true := by
  dsimp only [t50846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85056_ok,t85057_ok,t85058_ok,t85059_ok]
  decide +kernel
def t50845 : CertTree := (.advance 0 2 t85055)
theorem t50845_ok : checkTreeNode 11 72 9 [1,8,3,0,0,4,6,0,2,5] [] [] t50845 = true := by
  dsimp only [t50845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85055_ok]
  decide +kernel
def t50844 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t50844_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,6,0,2,5] [8] [] t50844 = true := by
  decide +kernel
def t50843 : CertTree := (.conflictDup 4 6 7 9)
theorem t50843_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,8,2,5] [] [] t50843 = true := by
  decide +kernel
def t50842 : CertTree := (.branch false t85051 [(1,t85052),(3,t85053),(7,t85054)])
theorem t50842_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,8,0,2,5] [] [] t50842 = true := by
  dsimp only [t50842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85051_ok,t85052_ok,t85053_ok,t85054_ok]
  decide +kernel
def t50841 : CertTree := (.branch false t85047 [(1,t85048),(6,t85049),(7,t85050)])
theorem t50841_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,0,0,2,5] [] [] t50841 = true := by
  dsimp only [t50841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85047_ok,t85048_ok,t85049_ok,t85050_ok]
  decide +kernel
def t50840 : CertTree := (.advance 0 2 t85046)
theorem t50840_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,0,0,2,5] [] [] t50840 = true := by
  dsimp only [t50840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85046_ok]
  decide +kernel
def t50839 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50839_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,0,2,5] [8] [] t50839 = true := by
  decide +kernel
def t50838 : CertTree := (.advance 2 4 t85045)
theorem t50838_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,0,8,2,5] [] [] t50838 = true := by
  dsimp only [t50838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85045_ok]
  decide +kernel
def t50837 : CertTree := (.advance 2 4 t85044)
theorem t50837_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,8,0,2,5] [] [] t50837 = true := by
  dsimp only [t50837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85044_ok]
  decide +kernel
def t50836 : CertTree := (.advance 2 4 t85043)
theorem t50836_ok : checkTreeNode 11 72 9 [1,0,3,6,8,4,0,0,2,5] [] [] t50836 = true := by
  dsimp only [t50836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85043_ok]
  decide +kernel
def t50835 : CertTree := (.conflictDup 0 2 2 4)
theorem t50835_ok : checkTreeNode 11 72 9 [1,8,3,6,0,4,0,0,2,5] [] [] t50835 = true := by
  decide +kernel
def t50834 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50834_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,0,0,2,5] [8] [] t50834 = true := by
  decide +kernel
def t50833 : CertTree := (.branch false t85038 [(1,t85039),(3,t85040),(4,t85041),(6,t85042)])
theorem t50833_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,0,5,2,6] [] [] t50833 = true := by
  dsimp only [t50833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85038_ok,t85039_ok,t85040_ok,t85041_ok,t85042_ok]
  decide +kernel
def t50832 : CertTree := (.conflictDup 4 6 8 10)
theorem t50832_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,5,2,8] [] [] t50832 = true := by
  decide +kernel
def t50831 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t50831_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,8,5,2,0] [] [] t50831 = true := by
  decide +kernel
def t50830 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t50830_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,0,5,2,0] [] [] t50830 = true := by
  decide +kernel
def t50829 : CertTree := (.dual 11 [(1,p 0x54a52452904c939868a41842082102),(4,p 0xa94a48739c2108)] [])
theorem t50829_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,0,5,2,0] [] [] t50829 = true := by
  decide +kernel
def t50828 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t50828_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,5,2,0] [8] [] t50828 = true := by
  decide +kernel
def t50827 : CertTree := (.advance 5 7 t85037)
theorem t50827_ok : checkTreeNode 11 72 9 [1,0,3,0,7,4,5,0,2,6] [] [] t50827 = true := by
  dsimp only [t50827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85037_ok]
  decide +kernel
def t50826 : CertTree := (.advance 5 7 t85036)
theorem t50826_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,5,0,2,6] [] [] t50826 = true := by
  dsimp only [t50826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85036_ok]
  decide +kernel
def t50825 : CertTree := (.advance 4 6 t85035)
theorem t50825_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,7,0,2,6] [] [] t50825 = true := by
  dsimp only [t50825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85035_ok]
  decide +kernel
def t26066 : CertTree := (.advance 7 9 t50849)
theorem t26066_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,0,6,2,5] [] [] t26066 = true := by
  dsimp only [t26066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50849_ok]
  decide +kernel
def t26065 : CertTree := (.branch false t50844 [(1,t50845),(3,t50846),(4,t50847),(7,t50848)])
theorem t26065_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,6,0,2,5] [] [] t26065 = true := by
  dsimp only [t26065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50844_ok,t50845_ok,t50846_ok,t50847_ok,t50848_ok]
  decide +kernel
def t26064 : CertTree := (.branch false t50839 [(1,t50840),(3,t50841),(6,t50842),(7,t50843)])
theorem t26064_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,0,2,5] [] [] t26064 = true := by
  dsimp only [t26064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50839_ok,t50840_ok,t50841_ok,t50842_ok,t50843_ok]
  decide +kernel
def t26063 : CertTree := (.branch false t50834 [(1,t50835),(4,t50836),(6,t50837),(7,t50838)])
theorem t26063_ok : checkTreeNode 11 72 8 [1,0,3,6,0,4,0,0,2,5] [] [] t26063 = true := by
  dsimp only [t26063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50834_ok,t50835_ok,t50836_ok,t50837_ok,t50838_ok]
  decide +kernel
def t26062 : CertTree := (.advance 8 10 t50833)
theorem t26062_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,0,5,2,6] [] [] t26062 = true := by
  dsimp only [t26062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50833_ok]
  decide +kernel
def t26061 : CertTree := (.branch false t50828 [(1,t50829),(3,t50830),(6,t50831),(9,t50832)])
theorem t26061_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,5,2,0] [] [] t26061 = true := by
  dsimp only [t26061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50828_ok,t50829_ok,t50830_ok,t50831_ok,t50832_ok]
  decide +kernel
def t26060 : CertTree := (.conflictDup 5 7 7 9)
theorem t26060_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,5,7,2,6] [] [] t26060 = true := by
  decide +kernel
def t26059 : CertTree := (.advance 8 10 t50827)
theorem t26059_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,5,0,2,6] [] [] t26059 = true := by
  dsimp only [t26059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50827_ok]
  decide +kernel
def t26058 : CertTree := (.advance 8 10 t50826)
theorem t26058_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,5,0,2,6] [] [] t26058 = true := by
  dsimp only [t26058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50826_ok]
  decide +kernel
def t26057 : CertTree := (.conflictDup 0 2 8 10)
theorem t26057_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,5,0,2,6] [] [] t26057 = true := by
  decide +kernel
def t26056 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t26056_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,5,0,2,6] [7] [] t26056 = true := by
  decide +kernel
def t26055 : CertTree := (.conflictDup 5 7 8 10)
theorem t26055_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,5,0,2,7] [] [] t26055 = true := by
  decide +kernel
def t26054 : CertTree := (.conflictDup 5 7 7 9)
theorem t26054_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,5,7,2,0] [] [] t26054 = true := by
  decide +kernel
def t26053 : CertTree := (.conflictDup 2 4 4 6)
theorem t26053_ok : checkTreeNode 11 72 8 [1,0,3,7,6,4,5,0,2,0] [] [] t26053 = true := by
  decide +kernel
def t26052 : CertTree := (.conflictDup 1 3 4 6)
theorem t26052_ok : checkTreeNode 11 72 8 [1,7,3,0,6,4,5,0,2,0] [] [] t26052 = true := by
  decide +kernel
def t26051 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26051_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,5,0,2,0] [7] [] t26051 = true := by
  decide +kernel
def t26050 : CertTree := (.conflictDup 4 6 7 9)
theorem t26050_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,7,2,6] [] [] t26050 = true := by
  decide +kernel
def t26049 : CertTree := (.advance 8 10 t50825)
theorem t26049_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,7,0,2,6] [] [] t26049 = true := by
  dsimp only [t26049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50825_ok]
  decide +kernel
def t26048 : CertTree := (.dual 10004 [(385,p 0x2aa94730939441c81ce31a3082),(1538,p 0xa9e39cc1ce50e1882),(769,p 0x4210)] [])
theorem t26048_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,0,0,2,6] [] [] t26048 = true := by
  decide +kernel
def t26047 : CertTree := (.conflictDup 0 2 8 10)
theorem t26047_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,0,0,2,6] [] [] t26047 = true := by
  decide +kernel
def t26046 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t26046_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,0,2,6] [7] [] t26046 = true := by
  decide +kernel
def t26045 : CertTree := (.conflictDup 4 6 8 10)
theorem t26045_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,6,2,7] [] [] t26045 = true := by
  decide +kernel
def t26044 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26044_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,7,6,2,0] [] [] t26044 = true := by
  decide +kernel
def t26043 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t26043_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,0,6,2,0] [] [] t26043 = true := by
  decide +kernel
def t26042 : CertTree := (.conflictDup 0 2 7 9)
theorem t26042_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,0,6,2,0] [] [] t26042 = true := by
  decide +kernel
def t26041 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t26041_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,6,2,0] [7] [] t26041 = true := by
  decide +kernel
def t26040 : CertTree := (.conflictDup 4 6 8 10)
theorem t26040_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,6,0,2,7] [] [] t26040 = true := by
  decide +kernel
def t26039 : CertTree := (.conflictDup 4 6 7 9)
theorem t26039_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,6,7,2,0] [] [] t26039 = true := by
  decide +kernel
def t26038 : CertTree := (.conflictDup 2 4 5 7)
theorem t26038_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,6,0,2,0] [] [] t26038 = true := by
  decide +kernel
def t26037 : CertTree := (.conflictDup 1 3 5 7)
theorem t26037_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,6,0,2,0] [] [] t26037 = true := by
  decide +kernel
def t26036 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26036_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,6,0,2,0] [7] [] t26036 = true := by
  decide +kernel
def t10612 : CertTree := (.advance 8 10 t26066)
theorem t10612_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,6,2,5] [] [] t10612 = true := by
  dsimp only [t10612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26066_ok]
  decide +kernel
def t10611 : CertTree := (.advance 8 10 t26065)
theorem t10611_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,6,0,2,5] [] [] t10611 = true := by
  dsimp only [t10611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26065_ok]
  decide +kernel
def t10610 : CertTree := (.advance 8 10 t26064)
theorem t10610_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,0,0,2,5] [] [] t10610 = true := by
  dsimp only [t10610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26064_ok]
  decide +kernel
def t10609 : CertTree := (.advance 8 10 t26063)
theorem t10609_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,0,0,2,5] [] [] t10609 = true := by
  dsimp only [t10609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26063_ok]
  decide +kernel
def t10608 : CertTree := (.conflictDup 0 2 8 10)
theorem t10608_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,0,0,2,5] [] [] t10608 = true := by
  decide +kernel
def t10607 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t10607_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,0,2,5] [6] [] t10607 = true := by
  decide +kernel
def t10606 : CertTree := (.advance 7 9 t26062)
theorem t10606_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,5,2,6] [] [] t10606 = true := by
  dsimp only [t10606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26062_ok]
  decide +kernel
def t10605 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10605_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,6,5,2,0] [] [] t10605 = true := by
  decide +kernel
def t10604 : CertTree := (.advance 7 9 t26061)
theorem t10604_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,0,5,2,0] [] [] t10604 = true := by
  dsimp only [t10604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26061_ok]
  decide +kernel
def t10603 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10603_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,0,5,2,0] [] [] t10603 = true := by
  decide +kernel
def t10602 : CertTree := (.conflictDup 0 2 7 9)
theorem t10602_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,0,5,2,0] [] [] t10602 = true := by
  decide +kernel
def t10601 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t10601_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,5,2,0] [6] [] t10601 = true := by
  decide +kernel
def t10600 : CertTree := (.branch false t26056 [(1,t26057),(3,t26058),(4,t26059),(7,t26060)])
theorem t10600_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,5,0,2,6] [] [] t10600 = true := by
  dsimp only [t10600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26056_ok,t26057_ok,t26058_ok,t26059_ok,t26060_ok]
  decide +kernel
def t10599 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10599_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,5,6,2,0] [] [] t10599 = true := by
  decide +kernel
def t10598 : CertTree := (.branch false t26051 [(1,t26052),(3,t26053),(7,t26054),(9,t26055)])
theorem t10598_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,5,0,2,0] [] [] t10598 = true := by
  dsimp only [t10598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26051_ok,t26052_ok,t26053_ok,t26054_ok,t26055_ok]
  decide +kernel
def t10597 : CertTree := (.conflictDup 2 4 5 7)
theorem t10597_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,5,0,2,0] [] [] t10597 = true := by
  decide +kernel
def t10596 : CertTree := (.conflictDup 1 3 5 7)
theorem t10596_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,5,0,2,0] [] [] t10596 = true := by
  decide +kernel
def t10595 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10595_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,5,0,2,0] [6] [] t10595 = true := by
  decide +kernel
def t10594 : CertTree := (.branch false t26046 [(1,t26047),(3,t26048),(6,t26049),(7,t26050)])
theorem t10594_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,0,2,6] [] [] t10594 = true := by
  dsimp only [t10594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26046_ok,t26047_ok,t26048_ok,t26049_ok,t26050_ok]
  decide +kernel
def t10593 : CertTree := (.branch false t26041 [(1,t26042),(3,t26043),(6,t26044),(9,t26045)])
theorem t10593_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,6,2,0] [] [] t10593 = true := by
  dsimp only [t10593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26041_ok,t26042_ok,t26043_ok,t26044_ok,t26045_ok]
  decide +kernel
def t10592 : CertTree := (.branch false t26036 [(1,t26037),(3,t26038),(7,t26039),(9,t26040)])
theorem t10592_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,6,0,2,0] [] [] t10592 = true := by
  dsimp only [t10592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26036_ok,t26037_ok,t26038_ok,t26039_ok,t26040_ok]
  decide +kernel
def t10591 : CertTree := (.conflictDup 2 4 4 6)
theorem t10591_ok : checkTreeNode 11 72 7 [1,0,3,6,5,4,0,0,2,0] [] [] t10591 = true := by
  decide +kernel
def t10590 : CertTree := (.conflictDup 1 3 4 6)
theorem t10590_ok : checkTreeNode 11 72 7 [1,6,3,0,5,4,0,0,2,0] [] [] t10590 = true := by
  decide +kernel
def t10589 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t10589_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,0,2,0] [6] [] t10589 = true := by
  decide +kernel
def t10588 : CertTree := (.conflictDup 2 4 8 10)
theorem t10588_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,0,0,2,6] [] [] t10588 = true := by
  decide +kernel
def t10587 : CertTree := (.conflictDup 2 4 7 9)
theorem t10587_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,0,6,2,0] [] [] t10587 = true := by
  decide +kernel
def t10586 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10586_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,6,0,2,0] [] [] t10586 = true := by
  decide +kernel
def t10585 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10585_ok : checkTreeNode 11 72 7 [1,0,3,5,6,4,0,0,2,0] [] [] t10585 = true := by
  decide +kernel
def t10584 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t10584_ok : checkTreeNode 11 72 7 [1,6,3,5,0,4,0,0,2,0] [] [] t10584 = true := by
  decide +kernel
def t10583 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10583_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,0,0,2,0] [6] [] t10583 = true := by
  decide +kernel
def t3332 : CertTree := (.branch false t10607 [(1,t10608),(3,t10609),(4,t10610),(6,t10611),(7,t10612)])
theorem t3332_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,0,2,5] [] [] t3332 = true := by
  dsimp only [t3332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10607_ok,t10608_ok,t10609_ok,t10610_ok,t10611_ok,t10612_ok]
  decide +kernel
def t3331 : CertTree := (.branch false t10601 [(1,t10602),(3,t10603),(4,t10604),(6,t10605),(9,t10606)])
theorem t3331_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,5,2,0] [] [] t3331 = true := by
  dsimp only [t3331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10601_ok,t10602_ok,t10603_ok,t10604_ok,t10605_ok,t10606_ok]
  decide +kernel
def t3330 : CertTree := (.branch false t10595 [(1,t10596),(3,t10597),(4,t10598),(7,t10599),(9,t10600)])
theorem t3330_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,5,0,2,0] [] [] t3330 = true := by
  dsimp only [t3330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10595_ok,t10596_ok,t10597_ok,t10598_ok,t10599_ok,t10600_ok]
  decide +kernel
def t3329 : CertTree := (.branch false t10589 [(1,t10590),(3,t10591),(6,t10592),(7,t10593),(9,t10594)])
theorem t3329_ok : checkTreeNode 11 72 6 [1,0,3,0,5,4,0,0,2,0] [] [] t3329 = true := by
  dsimp only [t3329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10589_ok,t10590_ok,t10591_ok,t10592_ok,t10593_ok,t10594_ok]
  decide +kernel
def t3328 : CertTree := (.branch false t10583 [(1,t10584),(4,t10585),(6,t10586),(7,t10587),(9,t10588)])
theorem t3328_ok : checkTreeNode 11 72 6 [1,0,3,5,0,4,0,0,2,0] [] [] t3328 = true := by
  dsimp only [t3328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10583_ok,t10584_ok,t10585_ok,t10586_ok,t10587_ok,t10588_ok]
  decide +kernel
def t3327 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t3327_ok : checkTreeNode 11 72 6 [1,5,3,0,0,4,0,0,2,0] [] [] t3327 = true := by
  decide +kernel
def t3326 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t3326_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,0,2,0] [5] [] t3326 = true := by
  decide +kernel
def t738 : CertTree := (.branch false t3326 [(1,t3327),(3,t3328),(4,t3329),(6,t3330),(7,t3331),(9,t3332)])
theorem t738_ok : checkTreeNode 11 72 5 [1,0,3,0,0,4,0,0,2,0] [] [] t738 = true := by
  dsimp only [t738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3326_ok,t3327_ok,t3328_ok,t3329_ok,t3330_ok,t3331_ok,t3332_ok]
  decide +kernel
end Pure11L72
