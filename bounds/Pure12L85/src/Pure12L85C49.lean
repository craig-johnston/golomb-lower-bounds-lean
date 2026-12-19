import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201970 : CertTree := (.dual 10000 [(455,p 0x34618830c2),(454,p 0x34518828c2)] [])
theorem t201970_ok : checkTreeNode 12 85 15 [1,6,0,2,10,3,14,8,11,5,4] [] [] t201970 = true := by
  decide +kernel
def t201969 : CertTree := (.conflictDup 1 3 8 11)
theorem t201969_ok : checkTreeNode 12 85 15 [1,6,14,2,10,3,0,8,11,5,4] [] [] t201969 = true := by
  decide +kernel
def t201968 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201968_ok : checkTreeNode 12 85 15 [1,6,0,2,10,3,0,8,11,5,4] [14] [] t201968 = true := by
  decide +kernel
def t187498 : CertTree := (.branch false t201968 [(2,t201969),(6,t201970)])
theorem t187498_ok : checkTreeNode 12 85 14 [1,6,0,2,10,3,0,8,11,5,4] [] [] t187498 = true := by
  dsimp only [t187498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201968_ok,t201969_ok,t201970_ok]
  decide +kernel
def t187497 : CertTree := (.conflictDup 3 5 8 10)
theorem t187497_ok : checkTreeNode 12 85 14 [1,6,0,2,13,3,8,12,10,5,4] [] [] t187497 = true := by
  decide +kernel
def t187496 : CertTree := (.conflictDup 1 3 8 11)
theorem t187496_ok : checkTreeNode 12 85 14 [1,6,13,2,0,3,8,12,10,5,4] [] [] t187496 = true := by
  decide +kernel
def t187495 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187495_ok : checkTreeNode 12 85 14 [1,6,0,2,0,3,8,12,10,5,4] [13] [] t187495 = true := by
  decide +kernel
def t187494 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t187494_ok : checkTreeNode 12 85 14 [1,7,0,2,0,3,9,13,5,6,4] [] [] t187494 = true := by
  decide +kernel
def t187493 : CertTree := (.conflictDup 3 5 8 11)
theorem t187493_ok : checkTreeNode 12 85 14 [1,7,0,2,13,3,9,0,5,6,4] [] [] t187493 = true := by
  decide +kernel
def t187492 : CertTree := (.conflictDup 2 4 8 11)
theorem t187492_ok : checkTreeNode 12 85 14 [1,7,13,2,0,3,9,0,5,6,4] [] [] t187492 = true := by
  decide +kernel
def t187491 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t187491_ok : checkTreeNode 12 85 14 [1,7,0,2,0,3,9,0,5,6,4] [13] [] t187491 = true := by
  decide +kernel
def t159920 : CertTree := (.conflictDup 5 7 8 11)
theorem t159920_ok : checkTreeNode 12 85 13 [1,7,0,2,0,3,12,10,6,5,4] [] [] t159920 = true := by
  decide +kernel
def t159919 : CertTree := (.conflictDup 4 6 8 11)
theorem t159919_ok : checkTreeNode 12 85 13 [1,7,0,2,12,3,0,10,6,5,4] [] [] t159919 = true := by
  decide +kernel
def t159918 : CertTree := (.conflictDup 1 4 7 10)
theorem t159918_ok : checkTreeNode 12 85 13 [1,7,12,2,0,3,0,10,6,5,4] [] [] t159918 = true := by
  decide +kernel
def t159917 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159917_ok : checkTreeNode 12 85 13 [1,7,0,2,0,3,0,10,6,5,4] [12] [] t159917 = true := by
  decide +kernel
def t159916 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t159916_ok : checkTreeNode 12 85 13 [1,7,0,2,0,3,10,12,6,5,4] [] [] t159916 = true := by
  decide +kernel
def t159915 : CertTree := (.conflictDup 4 6 8 11)
theorem t159915_ok : checkTreeNode 12 85 13 [1,7,0,2,12,3,10,0,6,5,4] [] [] t159915 = true := by
  decide +kernel
def t159914 : CertTree := (.dual 10002 [(1429,p 0x2e420e21061e3148),(714,p 0x25081a3148)] [])
theorem t159914_ok : checkTreeNode 12 85 13 [1,7,12,2,0,3,10,0,6,5,4] [] [] t159914 = true := by
  decide +kernel
def t159913 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159913_ok : checkTreeNode 12 85 13 [1,7,0,2,0,3,10,0,6,5,4] [12] [] t159913 = true := by
  decide +kernel
def t159912 : CertTree := (.conflictDup 5 7 8 10)
theorem t159912_ok : checkTreeNode 12 85 13 [1,6,0,2,11,3,12,8,10,5,4] [] [] t159912 = true := by
  decide +kernel
def t159911 : CertTree := (.conflictDup 0 3 8 11)
theorem t159911_ok : checkTreeNode 12 85 13 [1,6,12,2,11,3,0,8,10,5,4] [] [] t159911 = true := by
  decide +kernel
def t159910 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159910_ok : checkTreeNode 12 85 13 [1,6,0,2,11,3,0,8,10,5,4] [12] [] t159910 = true := by
  decide +kernel
def t159909 : CertTree := (.advance 4 6 t187498)
theorem t159909_ok : checkTreeNode 12 85 13 [1,6,0,2,10,3,0,8,11,5,4] [] [] t159909 = true := by
  dsimp only [t159909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187498_ok]
  decide +kernel
def t159908 : CertTree := (.branch false t187495 [(2,t187496),(4,t187497)])
theorem t159908_ok : checkTreeNode 12 85 13 [1,6,0,2,0,3,8,12,10,5,4] [] [] t159908 = true := by
  dsimp only [t159908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187495_ok,t187496_ok,t187497_ok]
  decide +kernel
def t159907 : CertTree := (.conflictDup 4 6 8 10)
theorem t159907_ok : checkTreeNode 12 85 13 [1,6,0,2,12,3,8,0,10,5,4] [] [] t159907 = true := by
  decide +kernel
def t159906 : CertTree := (.conflictDup 0 3 8 11)
theorem t159906_ok : checkTreeNode 12 85 13 [1,6,12,2,0,3,8,0,10,5,4] [] [] t159906 = true := by
  decide +kernel
def t159905 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159905_ok : checkTreeNode 12 85 13 [1,6,0,2,0,3,8,0,10,5,4] [12] [] t159905 = true := by
  decide +kernel
def t159904 : CertTree := (.conflictDup 5 8 8 11)
theorem t159904_ok : checkTreeNode 12 85 13 [1,6,0,2,0,3,8,10,12,5,4] [] [] t159904 = true := by
  decide +kernel
def t159903 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t159903_ok : checkTreeNode 12 85 13 [1,6,0,2,12,3,8,10,0,5,4] [] [] t159903 = true := by
  decide +kernel
def t159902 : CertTree := (.conflictDup 1 3 6 8)
theorem t159902_ok : checkTreeNode 12 85 13 [1,6,12,2,0,3,8,10,0,5,4] [] [] t159902 = true := by
  decide +kernel
def t159901 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t159901_ok : checkTreeNode 12 85 13 [1,6,0,2,0,3,8,10,0,5,4] [12] [] t159901 = true := by
  decide +kernel
def t159900 : CertTree := (.branch false t187491 [(2,t187492),(4,t187493),(7,t187494)])
theorem t159900_ok : checkTreeNode 12 85 13 [1,7,0,2,0,3,9,0,5,6,4] [] [] t159900 = true := by
  dsimp only [t159900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187491_ok,t187492_ok,t187493_ok,t187494_ok]
  decide +kernel
def t121261 : CertTree := (.branch false t159917 [(2,t159918),(4,t159919),(6,t159920)])
theorem t121261_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,0,10,6,5,4] [] [] t121261 = true := by
  dsimp only [t121261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159917_ok,t159918_ok,t159919_ok,t159920_ok]
  decide +kernel
def t121260 : CertTree := (.branch false t159913 [(2,t159914),(4,t159915),(7,t159916)])
theorem t121260_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,10,0,6,5,4] [] [] t121260 = true := by
  dsimp only [t121260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159913_ok,t159914_ok,t159915_ok,t159916_ok]
  decide +kernel
def t121259 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t121259_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,11,6,10,5,4] [] [] t121259 = true := by
  decide +kernel
def t121258 : CertTree := (.conflictDup 3 6 7 9)
theorem t121258_ok : checkTreeNode 12 85 12 [1,7,0,2,11,3,0,6,10,5,4] [] [] t121258 = true := by
  decide +kernel
def t121257 : CertTree := (.conflictDup 0 3 8 11)
theorem t121257_ok : checkTreeNode 12 85 12 [1,7,11,2,0,3,0,6,10,5,4] [] [] t121257 = true := by
  decide +kernel
def t121256 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121256_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,0,6,10,5,4] [11] [] t121256 = true := by
  decide +kernel
def t121255 : CertTree := (.conflictDup 6 8 8 10)
theorem t121255_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,10,6,11,5,4] [] [] t121255 = true := by
  decide +kernel
def t121254 : CertTree := (.conflictDup 3 6 6 8)
theorem t121254_ok : checkTreeNode 12 85 12 [1,7,0,2,11,3,10,6,0,5,4] [] [] t121254 = true := by
  decide +kernel
def t121253 : CertTree := (.conflictDup 0 3 5 8)
theorem t121253_ok : checkTreeNode 12 85 12 [1,7,11,2,0,3,10,6,0,5,4] [] [] t121253 = true := by
  decide +kernel
def t121252 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121252_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,10,6,0,5,4] [11] [] t121252 = true := by
  decide +kernel
def t121251 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t121251_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,11,10,8,5,4] [] [] t121251 = true := by
  decide +kernel
def t121250 : CertTree := (.conflictDup 3 5 8 10)
theorem t121250_ok : checkTreeNode 12 85 12 [1,6,0,2,11,3,0,10,8,5,4] [] [] t121250 = true := by
  decide +kernel
def t121249 : CertTree := (.conflictDup 1 3 8 11)
theorem t121249_ok : checkTreeNode 12 85 12 [1,6,11,2,0,3,0,10,8,5,4] [] [] t121249 = true := by
  decide +kernel
def t121248 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121248_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,0,10,8,5,4] [11] [] t121248 = true := by
  decide +kernel
def t121247 : CertTree := (.conflictDup 6 8 8 11)
theorem t121247_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,11,8,10,5,4] [] [] t121247 = true := by
  decide +kernel
def t121246 : CertTree := (.branch false t159910 [(2,t159911),(6,t159912)])
theorem t121246_ok : checkTreeNode 12 85 12 [1,6,0,2,11,3,0,8,10,5,4] [] [] t121246 = true := by
  dsimp only [t121246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159910_ok,t159911_ok,t159912_ok]
  decide +kernel
def t121245 : CertTree := (.conflictDup 1 4 8 11)
theorem t121245_ok : checkTreeNode 12 85 12 [1,6,11,2,0,3,0,8,10,5,4] [] [] t121245 = true := by
  decide +kernel
def t121244 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121244_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,0,8,10,5,4] [11] [] t121244 = true := by
  decide +kernel
def t121243 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t121243_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,10,8,11,5,4] [] [] t121243 = true := by
  decide +kernel
def t121242 : CertTree := (.conflictDup 3 5 5 7)
theorem t121242_ok : checkTreeNode 12 85 12 [1,6,0,2,11,3,10,8,0,5,4] [] [] t121242 = true := by
  decide +kernel
def t121241 : CertTree := (.conflictDup 0 3 6 8)
theorem t121241_ok : checkTreeNode 12 85 12 [1,6,11,2,0,3,10,8,0,5,4] [] [] t121241 = true := by
  decide +kernel
def t121240 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121240_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,10,8,0,5,4] [11] [] t121240 = true := by
  decide +kernel
def t121239 : CertTree := (.advance 3 5 t159909)
theorem t121239_ok : checkTreeNode 12 85 12 [1,6,0,2,10,3,0,8,11,5,4] [] [] t121239 = true := by
  dsimp only [t121239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159909_ok]
  decide +kernel
def t121238 : CertTree := (.dual 10002 [(521,p 0xb96940b49c5a4c34618830c2),(208,p 0x2e5a5034418820c2),(417,p 0x2e5a5024418818c2)] [])
theorem t121238_ok : checkTreeNode 12 85 12 [1,6,0,2,10,3,11,8,0,5,4] [] [] t121238 = true := by
  decide +kernel
def t121237 : CertTree := (.conflictDup 2 4 4 6)
theorem t121237_ok : checkTreeNode 12 85 12 [1,6,11,2,10,3,0,8,0,5,4] [] [] t121237 = true := by
  decide +kernel
def t121236 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121236_ok : checkTreeNode 12 85 12 [1,6,0,2,10,3,0,8,0,5,4] [11] [] t121236 = true := by
  decide +kernel
def t121235 : CertTree := (.branch false t159905 [(2,t159906),(4,t159907),(7,t159908)])
theorem t121235_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,8,0,10,5,4] [] [] t121235 = true := by
  dsimp only [t121235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159905_ok,t159906_ok,t159907_ok,t159908_ok]
  decide +kernel
def t121234 : CertTree := (.branch false t159901 [(2,t159902),(4,t159903),(8,t159904)])
theorem t121234_ok : checkTreeNode 12 85 12 [1,6,0,2,0,3,8,10,0,5,4] [] [] t121234 = true := by
  dsimp only [t121234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159901_ok,t159902_ok,t159903_ok,t159904_ok]
  decide +kernel
def t121233 : CertTree := (.advance 5 7 t159900)
theorem t121233_ok : checkTreeNode 12 85 12 [1,7,0,2,0,3,9,0,5,6,4] [] [] t121233 = true := by
  dsimp only [t121233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159900_ok]
  decide +kernel
def t84264 : CertTree := (.advance 8 10 t121261)
theorem t84264_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,0,10,6,5,4] [] [] t84264 = true := by
  dsimp only [t84264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121261_ok]
  decide +kernel
def t84263 : CertTree := (.advance 8 10 t121260)
theorem t84263_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,10,0,6,5,4] [] [] t84263 = true := by
  dsimp only [t84263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121260_ok]
  decide +kernel
def t84262 : CertTree := (.conflictDup 3 6 8 11)
theorem t84262_ok : checkTreeNode 12 85 11 [1,7,0,2,10,3,0,0,6,5,4] [] [] t84262 = true := by
  decide +kernel
def t84261 : CertTree := (.dual 5 [(1,p 0x55120e61e3148)] [])
theorem t84261_ok : checkTreeNode 12 85 11 [1,7,10,2,0,3,0,0,6,5,4] [] [] t84261 = true := by
  decide +kernel
def t84260 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84260_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,0,0,6,5,4] [10] [] t84260 = true := by
  decide +kernel
def t84259 : CertTree := (.branch false t121256 [(2,t121257),(4,t121258),(6,t121259)])
theorem t84259_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,0,6,10,5,4] [] [] t84259 = true := by
  dsimp only [t84259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121256_ok,t121257_ok,t121258_ok,t121259_ok]
  decide +kernel
def t84258 : CertTree := (.branch false t121252 [(2,t121253),(4,t121254),(8,t121255)])
theorem t84258_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,10,6,0,5,4] [] [] t84258 = true := by
  dsimp only [t84258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121252_ok,t121253_ok,t121254_ok,t121255_ok]
  decide +kernel
def t84257 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2)] [])
theorem t84257_ok : checkTreeNode 12 85 11 [1,7,0,2,10,3,0,6,0,5,4] [] [] t84257 = true := by
  decide +kernel
def t84256 : CertTree := (.dual 9995 [(370,p 0x5cb4a0b96731120a40e51862883142),(1111,p 0xb94941120e61a3148)] [])
theorem t84256_ok : checkTreeNode 12 85 11 [1,7,10,2,0,3,0,6,0,5,4] [] [] t84256 = true := by
  decide +kernel
def t84255 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84255_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,0,6,0,5,4] [10] [] t84255 = true := by
  decide +kernel
def t84254 : CertTree := (.branch false t121248 [(2,t121249),(4,t121250),(6,t121251)])
theorem t84254_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,10,8,5,4] [] [] t84254 = true := by
  dsimp only [t84254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121248_ok,t121249_ok,t121250_ok,t121251_ok]
  decide +kernel
def t84253 : CertTree := (.conflictDup 5 7 8 10)
theorem t84253_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,10,0,8,5,4] [] [] t84253 = true := by
  decide +kernel
def t84252 : CertTree := (.conflictDup 4 6 8 10)
theorem t84252_ok : checkTreeNode 12 85 11 [1,6,0,2,10,3,0,0,8,5,4] [] [] t84252 = true := by
  decide +kernel
def t84251 : CertTree := (.conflictDup 0 3 8 11)
theorem t84251_ok : checkTreeNode 12 85 11 [1,6,10,2,0,3,0,0,8,5,4] [] [] t84251 = true := by
  decide +kernel
def t84250 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84250_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,0,8,5,4] [10] [] t84250 = true := by
  decide +kernel
def t84249 : CertTree := (.branch false t121244 [(2,t121245),(4,t121246),(6,t121247)])
theorem t84249_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,8,10,5,4] [] [] t84249 = true := by
  dsimp only [t84249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121244_ok,t121245_ok,t121246_ok,t121247_ok]
  decide +kernel
def t84248 : CertTree := (.branch false t121240 [(2,t121241),(4,t121242),(8,t121243)])
theorem t84248_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,10,8,0,5,4] [] [] t84248 = true := by
  dsimp only [t84248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121240_ok,t121241_ok,t121242_ok,t121243_ok]
  decide +kernel
def t84247 : CertTree := (.branch false t121236 [(2,t121237),(6,t121238),(8,t121239)])
theorem t84247_ok : checkTreeNode 12 85 11 [1,6,0,2,10,3,0,8,0,5,4] [] [] t84247 = true := by
  dsimp only [t84247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121236_ok,t121237_ok,t121238_ok,t121239_ok]
  decide +kernel
def t84246 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t84246_ok : checkTreeNode 12 85 11 [1,6,10,2,0,3,0,8,0,5,4] [] [] t84246 = true := by
  decide +kernel
def t84245 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84245_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,0,8,0,5,4] [10] [] t84245 = true := by
  decide +kernel
def t84244 : CertTree := (.advance 5 7 t121235)
theorem t84244_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,8,0,10,5,4] [] [] t84244 = true := by
  dsimp only [t84244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121235_ok]
  decide +kernel
def t84243 : CertTree := (.advance 5 7 t121234)
theorem t84243_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,8,10,0,5,4] [] [] t84243 = true := by
  dsimp only [t84243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121234_ok]
  decide +kernel
def t84242 : CertTree := (.dual 9999 [(714,p 0x2eb928389418420a34618830c2),(715,p 0x1521080e18c4),(2857,p 0x264210)] [])
theorem t84242_ok : checkTreeNode 12 85 11 [1,6,0,2,10,3,8,0,0,5,4] [] [] t84242 = true := by
  decide +kernel
def t84241 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t84241_ok : checkTreeNode 12 85 11 [1,6,10,2,0,3,8,0,0,5,4] [] [] t84241 = true := by
  decide +kernel
def t84240 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84240_ok : checkTreeNode 12 85 11 [1,6,0,2,0,3,8,0,0,5,4] [10] [] t84240 = true := by
  decide +kernel
def t84239 : CertTree := (.advance 8 10 t121233)
theorem t84239_ok : checkTreeNode 12 85 11 [1,7,0,2,0,3,9,0,5,6,4] [] [] t84239 = true := by
  dsimp only [t84239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121233_ok]
  decide +kernel
def t84238 : CertTree := (.conflictDup 6 8 8 11)
theorem t84238_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,10,9,8,7,4] [] [] t84238 = true := by
  decide +kernel
def t84237 : CertTree := (.conflictDup 3 6 8 10)
theorem t84237_ok : checkTreeNode 12 85 11 [1,5,0,2,10,3,0,9,8,7,4] [] [] t84237 = true := by
  decide +kernel
def t84236 : CertTree := (.conflictDup 1 3 8 10)
theorem t84236_ok : checkTreeNode 12 85 11 [1,5,10,2,0,3,0,9,8,7,4] [] [] t84236 = true := by
  decide +kernel
def t84235 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84235_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,0,9,8,7,4] [10] [] t84235 = true := by
  decide +kernel
def t84234 : CertTree := (.conflictDup 6 8 8 11)
theorem t84234_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,9,10,8,7,4] [] [] t84234 = true := by
  decide +kernel
def t84233 : CertTree := (.conflictDup 3 6 8 10)
theorem t84233_ok : checkTreeNode 12 85 11 [1,5,0,2,10,3,9,0,8,7,4] [] [] t84233 = true := by
  decide +kernel
def t84232 : CertTree := (.conflictDup 1 3 8 10)
theorem t84232_ok : checkTreeNode 12 85 11 [1,5,10,2,0,3,9,0,8,7,4] [] [] t84232 = true := by
  decide +kernel
def t84231 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84231_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,9,0,8,7,4] [10] [] t84231 = true := by
  decide +kernel
def t84230 : CertTree := (.dual 10002 [(417,p 0x22414834618830c2),(416,p 0x1e394824418820c2),(417,p 0x1a314824418820c2)] [])
theorem t84230_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,10,8,9,7,4] [] [] t84230 = true := by
  decide +kernel
def t84229 : CertTree := (.dual 9997 [(625,p 0xb94730839441c834618830c2),(208,p 0x992730839439c834618830c2)] [])
theorem t84229_ok : checkTreeNode 12 85 11 [1,5,0,2,10,3,0,8,9,7,4] [] [] t84229 = true := by
  decide +kernel
def t84228 : CertTree := (.conflictDup 0 3 8 10)
theorem t84228_ok : checkTreeNode 12 85 11 [1,5,10,2,0,3,0,8,9,7,4] [] [] t84228 = true := by
  decide +kernel
def t84227 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84227_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,0,8,9,7,4] [10] [] t84227 = true := by
  decide +kernel
def t84226 : CertTree := (.conflictDup 6 8 8 10)
theorem t84226_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,9,8,10,7,4] [] [] t84226 = true := by
  decide +kernel
def t84225 : CertTree := (.conflictDup 3 5 5 7)
theorem t84225_ok : checkTreeNode 12 85 11 [1,5,0,2,10,3,9,8,0,7,4] [] [] t84225 = true := by
  decide +kernel
def t84224 : CertTree := (.conflictDup 1 4 6 8)
theorem t84224_ok : checkTreeNode 12 85 11 [1,5,10,2,0,3,9,8,0,7,4] [] [] t84224 = true := by
  decide +kernel
def t84223 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84223_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,9,8,0,7,4] [10] [] t84223 = true := by
  decide +kernel
def t84222 : CertTree := (.conflictDup 6 8 8 11)
theorem t84222_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,10,9,7,8,4] [] [] t84222 = true := by
  decide +kernel
def t84221 : CertTree := (.conflictDup 3 5 9 11)
theorem t84221_ok : checkTreeNode 12 85 11 [1,5,0,2,10,3,0,9,7,8,4] [] [] t84221 = true := by
  decide +kernel
def t84220 : CertTree := (.conflictDup 2 4 9 11)
theorem t84220_ok : checkTreeNode 12 85 11 [1,5,10,2,0,3,0,9,7,8,4] [] [] t84220 = true := by
  decide +kernel
def t84219 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84219_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,0,9,7,8,4] [10] [] t84219 = true := by
  decide +kernel
def t84218 : CertTree := (.conflictDup 6 8 8 10)
theorem t84218_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,10,7,9,8,4] [] [] t84218 = true := by
  decide +kernel
def t84217 : CertTree := (.conflictDup 3 5 9 11)
theorem t84217_ok : checkTreeNode 12 85 11 [1,5,0,2,10,3,0,7,9,8,4] [] [] t84217 = true := by
  decide +kernel
def t84216 : CertTree := (.conflictDup 2 4 9 11)
theorem t84216_ok : checkTreeNode 12 85 11 [1,5,10,2,0,3,0,7,9,8,4] [] [] t84216 = true := by
  decide +kernel
def t84215 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84215_ok : checkTreeNode 12 85 11 [1,5,0,2,0,3,0,7,9,8,4] [10] [] t84215 = true := by
  decide +kernel
def t48349 : CertTree := (.branch false t84260 [(2,t84261),(4,t84262),(6,t84263),(7,t84264)])
theorem t48349_ok : checkTreeNode 12 85 10 [1,7,0,2,0,3,0,0,6,5,4] [] [] t48349 = true := by
  dsimp only [t48349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84260_ok,t84261_ok,t84262_ok,t84263_ok,t84264_ok]
  decide +kernel
def t48348 : CertTree := (.branch false t84255 [(2,t84256),(4,t84257),(6,t84258),(8,t84259)])
theorem t48348_ok : checkTreeNode 12 85 10 [1,7,0,2,0,3,0,6,0,5,4] [] [] t48348 = true := by
  dsimp only [t48348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84255_ok,t84256_ok,t84257_ok,t84258_ok,t84259_ok]
  decide +kernel
def t48347 : CertTree := (.branch false t84250 [(2,t84251),(4,t84252),(6,t84253),(7,t84254)])
theorem t48347_ok : checkTreeNode 12 85 10 [1,6,0,2,0,3,0,0,8,5,4] [] [] t48347 = true := by
  dsimp only [t48347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84250_ok,t84251_ok,t84252_ok,t84253_ok,t84254_ok]
  decide +kernel
def t48346 : CertTree := (.branch false t84245 [(2,t84246),(4,t84247),(6,t84248),(8,t84249)])
theorem t48346_ok : checkTreeNode 12 85 10 [1,6,0,2,0,3,0,8,0,5,4] [] [] t48346 = true := by
  dsimp only [t48346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84245_ok,t84246_ok,t84247_ok,t84248_ok,t84249_ok]
  decide +kernel
def t48345 : CertTree := (.branch false t84240 [(2,t84241),(4,t84242),(7,t84243),(8,t84244)])
theorem t48345_ok : checkTreeNode 12 85 10 [1,6,0,2,0,3,8,0,0,5,4] [] [] t48345 = true := by
  dsimp only [t48345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84240_ok,t84241_ok,t84242_ok,t84243_ok,t84244_ok]
  decide +kernel
def t48344 : CertTree := (.dual 10001 [(909,p 0x1324e61e39482c418820c2),(455,p 0x1120e61a314824418820c2),(454,p 0x1e39cc34629020c6)] [])
theorem t48344_ok : checkTreeNode 12 85 10 [1,7,0,2,0,3,0,9,5,6,4] [] [] t48344 = true := by
  decide +kernel
def t48343 : CertTree := (.advance 9 11 t84239)
theorem t48343_ok : checkTreeNode 12 85 10 [1,7,0,2,0,3,9,0,5,6,4] [] [] t48343 = true := by
  dsimp only [t48343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84239_ok]
  decide +kernel
def t48342 : CertTree := (.conflictDup 3 5 8 10)
theorem t48342_ok : checkTreeNode 12 85 10 [1,7,0,2,9,3,0,0,5,6,4] [] [] t48342 = true := by
  decide +kernel
def t48341 : CertTree := (.conflictDup 2 4 8 10)
theorem t48341_ok : checkTreeNode 12 85 10 [1,7,9,2,0,3,0,0,5,6,4] [] [] t48341 = true := by
  decide +kernel
def t48340 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48340_ok : checkTreeNode 12 85 10 [1,7,0,2,0,3,0,0,5,6,4] [9] [] t48340 = true := by
  decide +kernel
def t48339 : CertTree := (.branch false t84235 [(2,t84236),(4,t84237),(6,t84238)])
theorem t48339_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,9,8,7,4] [] [] t48339 = true := by
  dsimp only [t48339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84235_ok,t84236_ok,t84237_ok,t84238_ok]
  decide +kernel
def t48338 : CertTree := (.branch false t84231 [(2,t84232),(4,t84233),(7,t84234)])
theorem t48338_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,9,0,8,7,4] [] [] t48338 = true := by
  dsimp only [t48338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84231_ok,t84232_ok,t84233_ok,t84234_ok]
  decide +kernel
def t48337 : CertTree := (.conflictDup 3 5 9 11)
theorem t48337_ok : checkTreeNode 12 85 10 [1,5,0,2,9,3,0,0,8,7,4] [] [] t48337 = true := by
  decide +kernel
def t48336 : CertTree := (.conflictDup 2 4 9 11)
theorem t48336_ok : checkTreeNode 12 85 10 [1,5,9,2,0,3,0,0,8,7,4] [] [] t48336 = true := by
  decide +kernel
def t48335 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48335_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,0,8,7,4] [9] [] t48335 = true := by
  decide +kernel
def t48334 : CertTree := (.branch false t84227 [(2,t84228),(4,t84229),(6,t84230)])
theorem t48334_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,8,9,7,4] [] [] t48334 = true := by
  dsimp only [t48334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84227_ok,t84228_ok,t84229_ok,t84230_ok]
  decide +kernel
def t48333 : CertTree := (.branch false t84223 [(2,t84224),(4,t84225),(8,t84226)])
theorem t48333_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,9,8,0,7,4] [] [] t48333 = true := by
  dsimp only [t48333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84223_ok,t84224_ok,t84225_ok,t84226_ok]
  decide +kernel
def t48332 : CertTree := (.conflictDup 3 5 9 11)
theorem t48332_ok : checkTreeNode 12 85 10 [1,5,0,2,9,3,0,8,0,7,4] [] [] t48332 = true := by
  decide +kernel
def t48331 : CertTree := (.conflictDup 2 4 9 11)
theorem t48331_ok : checkTreeNode 12 85 10 [1,5,9,2,0,3,0,8,0,7,4] [] [] t48331 = true := by
  decide +kernel
def t48330 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48330_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,8,0,7,4] [9] [] t48330 = true := by
  decide +kernel
def t48329 : CertTree := (.branch false t84219 [(2,t84220),(4,t84221),(6,t84222)])
theorem t48329_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,9,7,8,4] [] [] t48329 = true := by
  dsimp only [t48329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84219_ok,t84220_ok,t84221_ok,t84222_ok]
  decide +kernel
def t48328 : CertTree := (.conflictDup 5 7 9 11)
theorem t48328_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,9,0,7,8,4] [] [] t48328 = true := by
  decide +kernel
def t48327 : CertTree := (.conflictDup 4 6 9 11)
theorem t48327_ok : checkTreeNode 12 85 10 [1,5,0,2,9,3,0,0,7,8,4] [] [] t48327 = true := by
  decide +kernel
def t48326 : CertTree := (.conflictDup 0 3 8 10)
theorem t48326_ok : checkTreeNode 12 85 10 [1,5,9,2,0,3,0,0,7,8,4] [] [] t48326 = true := by
  decide +kernel
def t48325 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48325_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,0,7,8,4] [9] [] t48325 = true := by
  decide +kernel
def t48324 : CertTree := (.branch false t84215 [(2,t84216),(4,t84217),(6,t84218)])
theorem t48324_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,7,9,8,4] [] [] t48324 = true := by
  dsimp only [t48324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84215_ok,t84216_ok,t84217_ok,t84218_ok]
  decide +kernel
def t48323 : CertTree := (.conflictDup 5 7 9 11)
theorem t48323_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,9,7,0,8,4] [] [] t48323 = true := by
  decide +kernel
def t48322 : CertTree := (.conflictDup 4 6 9 11)
theorem t48322_ok : checkTreeNode 12 85 10 [1,5,0,2,9,3,0,7,0,8,4] [] [] t48322 = true := by
  decide +kernel
def t48321 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t48321_ok : checkTreeNode 12 85 10 [1,5,9,2,0,3,0,7,0,8,4] [] [] t48321 = true := by
  decide +kernel
def t48320 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48320_ok : checkTreeNode 12 85 10 [1,5,0,2,0,3,0,7,0,8,4] [9] [] t48320 = true := by
  decide +kernel
def t24784 : CertTree := (.advance 9 11 t48349)
theorem t24784_ok : checkTreeNode 12 85 9 [1,7,0,2,0,3,0,0,6,5,4] [] [] t24784 = true := by
  dsimp only [t24784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48349_ok]
  decide +kernel
def t24783 : CertTree := (.advance 9 11 t48348)
theorem t24783_ok : checkTreeNode 12 85 9 [1,7,0,2,0,3,0,6,0,5,4] [] [] t24783 = true := by
  dsimp only [t24783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48348_ok]
  decide +kernel
def t24782 : CertTree := (.advance 9 11 t48347)
theorem t24782_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,0,0,8,5,4] [] [] t24782 = true := by
  dsimp only [t24782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48347_ok]
  decide +kernel
def t24781 : CertTree := (.advance 9 11 t48346)
theorem t24781_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,0,8,0,5,4] [] [] t24781 = true := by
  dsimp only [t24781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48346_ok]
  decide +kernel
def t24780 : CertTree := (.advance 9 11 t48345)
theorem t24780_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,8,0,0,5,4] [] [] t24780 = true := by
  dsimp only [t24780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48345_ok]
  decide +kernel
def t24779 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t24779_ok : checkTreeNode 12 85 9 [1,6,0,2,8,3,0,0,0,5,4] [] [] t24779 = true := by
  decide +kernel
def t24778 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t24778_ok : checkTreeNode 12 85 9 [1,6,8,2,0,3,0,0,0,5,4] [] [] t24778 = true := by
  decide +kernel
def t24777 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24777_ok : checkTreeNode 12 85 9 [1,6,0,2,0,3,0,0,0,5,4] [8] [] t24777 = true := by
  decide +kernel
def t24776 : CertTree := (.branch false t48340 [(2,t48341),(4,t48342),(6,t48343),(7,t48344)])
theorem t24776_ok : checkTreeNode 12 85 9 [1,7,0,2,0,3,0,0,5,6,4] [] [] t24776 = true := by
  dsimp only [t24776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48340_ok,t48341_ok,t48342_ok,t48343_ok,t48344_ok]
  decide +kernel
def t24775 : CertTree := (.branch false t48335 [(2,t48336),(4,t48337),(6,t48338),(7,t48339)])
theorem t24775_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,0,8,7,4] [] [] t24775 = true := by
  dsimp only [t24775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48335_ok,t48336_ok,t48337_ok,t48338_ok,t48339_ok]
  decide +kernel
def t24774 : CertTree := (.branch false t48330 [(2,t48331),(4,t48332),(6,t48333),(8,t48334)])
theorem t24774_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,8,0,7,4] [] [] t24774 = true := by
  dsimp only [t24774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48330_ok,t48331_ok,t48332_ok,t48333_ok,t48334_ok]
  decide +kernel
def t24773 : CertTree := (.conflictDup 5 7 9 11)
theorem t24773_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,8,0,0,7,4] [] [] t24773 = true := by
  decide +kernel
def t24772 : CertTree := (.conflictDup 4 6 9 11)
theorem t24772_ok : checkTreeNode 12 85 9 [1,5,0,2,8,3,0,0,0,7,4] [] [] t24772 = true := by
  decide +kernel
def t24771 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t24771_ok : checkTreeNode 12 85 9 [1,5,8,2,0,3,0,0,0,7,4] [] [] t24771 = true := by
  decide +kernel
def t24770 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24770_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,0,0,7,4] [8] [] t24770 = true := by
  decide +kernel
def t24769 : CertTree := (.branch false t48325 [(2,t48326),(4,t48327),(6,t48328),(7,t48329)])
theorem t24769_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,0,7,8,4] [] [] t24769 = true := by
  dsimp only [t24769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48325_ok,t48326_ok,t48327_ok,t48328_ok,t48329_ok]
  decide +kernel
def t24768 : CertTree := (.dual 10004 [(213,p 0x172d4916a41524e622414834618830c2),(638,p 0x172d4916a41324e61e39482c418820c2),(426,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t24768_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,8,7,0,4] [] [] t24768 = true := by
  decide +kernel
def t24767 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t24767_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,8,0,7,0,4] [] [] t24767 = true := by
  decide +kernel
def t24766 : CertTree := (.dual 9997 [(278,p 0x172d492eb94730939441c834618830c2),(555,p 0x172d492ea92730939439c834618830c2)] [])
theorem t24766_ok : checkTreeNode 12 85 9 [1,5,0,2,8,3,0,0,7,0,4] [] [] t24766 = true := by
  decide +kernel
def t24765 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t24765_ok : checkTreeNode 12 85 9 [1,5,8,2,0,3,0,0,7,0,4] [] [] t24765 = true := by
  decide +kernel
def t24764 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24764_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,0,7,0,4] [8] [] t24764 = true := by
  decide +kernel
def t24763 : CertTree := (.branch false t48320 [(2,t48321),(4,t48322),(6,t48323),(8,t48324)])
theorem t24763_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,7,0,8,4] [] [] t24763 = true := by
  dsimp only [t24763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48320_ok,t48321_ok,t48322_ok,t48323_ok,t48324_ok]
  decide +kernel
def t24762 : CertTree := (.dual 10002 [(286,p 0x172d4916a41728e626414834618830c2),(95,p 0x172d4916a41524e61e39482c418820c2),(762,p 0x172d4916a41320e61e31482c418820c2),(95,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t24762_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,7,8,0,4] [] [] t24762 = true := by
  decide +kernel
def t24761 : CertTree := (.dual 9997 [(270,p 0x175cb4a05a4e2d262241483c618830c2),(811,p 0x175ca4a04a4e25261e394824418820c2),(270,p 0x5d725281a314824418820c2)] [])
theorem t24761_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,8,7,0,0,4] [] [] t24761 = true := by
  decide +kernel
def t24760 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t24760_ok : checkTreeNode 12 85 9 [1,5,0,2,8,3,0,7,0,0,4] [] [] t24760 = true := by
  decide +kernel
def t24759 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t24759_ok : checkTreeNode 12 85 9 [1,5,8,2,0,3,0,7,0,0,4] [] [] t24759 = true := by
  decide +kernel
def t24758 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t24758_ok : checkTreeNode 12 85 9 [1,5,0,2,0,3,0,7,0,0,4] [8] [] t24758 = true := by
  decide +kernel
def t12053 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12053_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,7,6,5,4] [] [] t12053 = true := by
  decide +kernel
def t12052 : CertTree := (.dual 10000 [(1071,p 0x5ca41c4a0c3c72906922082),(358,p 0x421034629048a1082),(714,p 0x38a1082),(714,p 0xa1082)] [])
theorem t12052_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,7,0,6,5,4] [] [] t12052 = true := by
  decide +kernel
def t12051 : CertTree := (.conflictDup 3 5 9 11)
theorem t12051_ok : checkTreeNode 12 85 8 [1,0,0,2,7,3,0,0,6,5,4] [] [] t12051 = true := by
  decide +kernel
def t12050 : CertTree := (.conflictDup 2 4 9 11)
theorem t12050_ok : checkTreeNode 12 85 8 [1,0,7,2,0,3,0,0,6,5,4] [] [] t12050 = true := by
  decide +kernel
def t12049 : CertTree := (.advance 0 2 t24784)
theorem t12049_ok : checkTreeNode 12 85 8 [1,7,0,2,0,3,0,0,6,5,4] [] [] t12049 = true := by
  dsimp only [t12049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24784_ok]
  decide +kernel
def t12048 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12048_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,0,6,5,4] [7] [] t12048 = true := by
  decide +kernel
def t12047 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12047_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,6,7,5,4] [] [] t12047 = true := by
  decide +kernel
def t12046 : CertTree := (.dual 10004 [(330,p 0xb96940b49c5a4c44829079a3082),(55,p 0xb96940b49c5a4c4482905922082),(714,p 0x5cb4a04a4e3c62905922082),(55,p 0x5cb4a04a4e3c62904922082),(879,p 0xa1082)] [])
theorem t12046_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,7,6,0,5,4] [] [] t12046 = true := by
  decide +kernel
def t12045 : CertTree := (.conflictDup 3 5 9 11)
theorem t12045_ok : checkTreeNode 12 85 8 [1,0,0,2,7,3,0,6,0,5,4] [] [] t12045 = true := by
  decide +kernel
def t12044 : CertTree := (.conflictDup 2 4 9 11)
theorem t12044_ok : checkTreeNode 12 85 8 [1,0,7,2,0,3,0,6,0,5,4] [] [] t12044 = true := by
  decide +kernel
def t12043 : CertTree := (.advance 0 2 t24783)
theorem t12043_ok : checkTreeNode 12 85 8 [1,7,0,2,0,3,0,6,0,5,4] [] [] t12043 = true := by
  dsimp only [t12043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24783_ok]
  decide +kernel
def t12042 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t12042_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,6,0,5,4] [7] [] t12042 = true := by
  decide +kernel
def t12041 : CertTree := (.branch false t24777 [(2,t24778),(4,t24779),(6,t24780),(7,t24781),(8,t24782)])
theorem t12041_ok : checkTreeNode 12 85 8 [1,6,0,2,0,3,0,0,0,5,4] [] [] t12041 = true := by
  dsimp only [t12041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24777_ok,t24778_ok,t24779_ok,t24780_ok,t24781_ok,t24782_ok]
  decide +kernel
def t12040 : CertTree := (.dual 73 [(3,p 0x2a49cc4472906922082),(7,p 0x2641cc3c62905922082),(1,p 0xe738d18a40a1082)] [])
theorem t12040_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,7,5,6,4] [] [] t12040 = true := by
  decide +kernel
def t12039 : CertTree := (.conflictDup 5 7 9 11)
theorem t12039_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,7,0,5,6,4] [] [] t12039 = true := by
  decide +kernel
def t12038 : CertTree := (.conflictDup 4 6 9 11)
theorem t12038_ok : checkTreeNode 12 85 8 [1,0,0,2,7,3,0,0,5,6,4] [] [] t12038 = true := by
  decide +kernel
def t12037 : CertTree := (.dual 10003 [(455,p 0x5d324e61e394818a3122082),(909,p 0x5d120e61e314818a3122082),(909,p 0x44f1ce60a1082)] [])
theorem t12037_ok : checkTreeNode 12 85 8 [1,0,7,2,0,3,0,0,5,6,4] [] [] t12037 = true := by
  decide +kernel
def t12036 : CertTree := (.advance 0 2 t24776)
theorem t12036_ok : checkTreeNode 12 85 8 [1,7,0,2,0,3,0,0,5,6,4] [] [] t12036 = true := by
  dsimp only [t12036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24776_ok]
  decide +kernel
def t12035 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12035_ok : checkTreeNode 12 85 8 [1,0,0,2,0,3,0,0,5,6,4] [7] [] t12035 = true := by
  decide +kernel
def t12034 : CertTree := (.branch false t24770 [(2,t24771),(4,t24772),(6,t24773),(7,t24774),(8,t24775)])
theorem t12034_ok : checkTreeNode 12 85 8 [1,5,0,2,0,3,0,0,0,7,4] [] [] t12034 = true := by
  dsimp only [t12034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24770_ok,t24771_ok,t24772_ok,t24773_ok,t24774_ok,t24775_ok]
  decide +kernel
def t12033 : CertTree := (.branch false t24764 [(2,t24765),(4,t24766),(6,t24767),(7,t24768),(9,t24769)])
theorem t12033_ok : checkTreeNode 12 85 8 [1,5,0,2,0,3,0,0,7,0,4] [] [] t12033 = true := by
  dsimp only [t12033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24764_ok,t24765_ok,t24766_ok,t24767_ok,t24768_ok,t24769_ok]
  decide +kernel
def t12032 : CertTree := (.branch false t24758 [(2,t24759),(4,t24760),(6,t24761),(8,t24762),(9,t24763)])
theorem t12032_ok : checkTreeNode 12 85 8 [1,5,0,2,0,3,0,7,0,0,4] [] [] t12032 = true := by
  dsimp only [t12032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24758_ok,t24759_ok,t24760_ok,t24761_ok,t24762_ok,t24763_ok]
  decide +kernel
def t12031 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t12031_ok : checkTreeNode 12 85 8 [1,5,0,2,0,3,7,0,0,0,4] [] [] t12031 = true := by
  decide +kernel
def t12030 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12030_ok : checkTreeNode 12 85 8 [1,5,0,2,7,3,0,0,0,0,4] [] [] t12030 = true := by
  decide +kernel
def t12029 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t12029_ok : checkTreeNode 12 85 8 [1,5,7,2,0,3,0,0,0,0,4] [] [] t12029 = true := by
  decide +kernel
def t12028 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t12028_ok : checkTreeNode 12 85 8 [1,5,0,2,0,3,0,0,0,0,4] [7] [] t12028 = true := by
  decide +kernel
def t5005 : CertTree := (.branch false t12048 [(1,t12049),(2,t12050),(4,t12051),(6,t12052),(7,t12053)])
theorem t5005_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,0,6,5,4] [] [] t5005 = true := by
  dsimp only [t5005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12048_ok,t12049_ok,t12050_ok,t12051_ok,t12052_ok,t12053_ok]
  decide +kernel
def t5004 : CertTree := (.branch false t12042 [(1,t12043),(2,t12044),(4,t12045),(6,t12046),(8,t12047)])
theorem t5004_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,6,0,5,4] [] [] t5004 = true := by
  dsimp only [t5004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12042_ok,t12043_ok,t12044_ok,t12045_ok,t12046_ok,t12047_ok]
  decide +kernel
def t5003 : CertTree := (.conflictDup 5 7 9 11)
theorem t5003_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,6,0,0,5,4] [] [] t5003 = true := by
  decide +kernel
def t5002 : CertTree := (.conflictDup 4 6 9 11)
theorem t5002_ok : checkTreeNode 12 85 7 [1,0,0,2,6,3,0,0,0,5,4] [] [] t5002 = true := by
  decide +kernel
def t5001 : CertTree := (.dual 10002 [(1111,p 0x175d320e61e314818a3122082),(556,p 0x174d120e61a294814a3122082)] [])
theorem t5001_ok : checkTreeNode 12 85 7 [1,0,6,2,0,3,0,0,0,5,4] [] [] t5001 = true := by
  decide +kernel
def t5000 : CertTree := (.advance 0 2 t12041)
theorem t5000_ok : checkTreeNode 12 85 7 [1,6,0,2,0,3,0,0,0,5,4] [] [] t5000 = true := by
  dsimp only [t5000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12041_ok]
  decide +kernel
def t4999 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t4999_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,0,0,5,4] [6] [] t4999 = true := by
  decide +kernel
def t4998 : CertTree := (.branch false t12035 [(1,t12036),(2,t12037),(4,t12038),(6,t12039),(7,t12040)])
theorem t4998_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,0,5,6,4] [] [] t4998 = true := by
  dsimp only [t4998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12035_ok,t12036_ok,t12037_ok,t12038_ok,t12039_ok,t12040_ok]
  decide +kernel
def t4997 : CertTree := (.dual 8 [(1,p 0x2e5a922d482649cc3c72906922082),(2,p 0xa5281084)] [])
theorem t4997_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,6,5,0,4] [] [] t4997 = true := by
  decide +kernel
def t4996 : CertTree := (.dual 8 [(1,p 0x2e5a925c941c4a0c3c72906922082),(2,p 0xa5281084)] [])
theorem t4996_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,6,0,5,0,4] [] [] t4996 = true := by
  decide +kernel
def t4995 : CertTree := (.dual 8 [(1,p 0x2e5a925d324e60e72873906922082),(2,p 0xa5281084)] [])
theorem t4995_ok : checkTreeNode 12 85 7 [1,0,0,2,6,3,0,0,5,0,4] [] [] t4995 = true := by
  decide +kernel
def t4994 : CertTree := (.dual 8 [(1,p 0x2e5a925d324e61e394818a3122082),(2,p 0xa5281084)] [])
theorem t4994_ok : checkTreeNode 12 85 7 [1,0,6,2,0,3,0,0,5,0,4] [] [] t4994 = true := by
  decide +kernel
def t4993 : CertTree := (.dual 8 [(1,p 0x2e5a925d324e61e394834418820c2),(2,p 0x5294)] [])
theorem t4993_ok : checkTreeNode 12 85 7 [1,6,0,2,0,3,0,0,5,0,4] [] [] t4993 = true := by
  decide +kernel
def t4992 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t4992_ok : checkTreeNode 12 85 7 [1,0,0,2,0,3,0,0,5,0,4] [6] [] t4992 = true := by
  decide +kernel
def t4991 : CertTree := (.branch false t12028 [(2,t12029),(4,t12030),(6,t12031),(7,t12032),(8,t12033),(9,t12034)])
theorem t4991_ok : checkTreeNode 12 85 7 [1,5,0,2,0,3,0,0,0,0,4] [] [] t4991 = true := by
  dsimp only [t4991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12028_ok,t12029_ok,t12030_ok,t12031_ok,t12032_ok,t12033_ok,t12034_ok]
  decide +kernel
def t1758 : CertTree := (.branch false t4999 [(1,t5000),(2,t5001),(4,t5002),(6,t5003),(7,t5004),(8,t5005)])
theorem t1758_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,0,0,5,4] [] [] t1758 = true := by
  dsimp only [t1758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4999_ok,t5000_ok,t5001_ok,t5002_ok,t5003_ok,t5004_ok,t5005_ok]
  decide +kernel
def t1757 : CertTree := (.branch false t4992 [(1,t4993),(2,t4994),(4,t4995),(6,t4996),(7,t4997),(9,t4998)])
theorem t1757_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,0,5,0,4] [] [] t1757 = true := by
  dsimp only [t1757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4992_ok,t4993_ok,t4994_ok,t4995_ok,t4996_ok,t4997_ok,t4998_ok]
  decide +kernel
def t1756 : CertTree := (.dual 10003 [(417,p 0x5d72d282e59cc44829069a3082),(833,p 0x5d72d282241cc3c62904922082),(417,p 0x294a0a1082)] [])
theorem t1756_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,5,0,0,4] [] [] t1756 = true := by
  decide +kernel
def t1755 : CertTree := (.dual 10002 [(1111,p 0x5d754941c4a0c3c72904922082),(556,p 0x5d74c841c420c3c72904922082)] [])
theorem t1755_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,5,0,0,0,4] [] [] t1755 = true := by
  decide +kernel
def t1754 : CertTree := (.dual 10004 [(365,p 0x5d75d72ce614728839079a3082),(208,p 0x5d75d324e610728739069a3082),(104,p 0x2eba6890730739448e1882),(469,p 0x2eba678e730739438e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t1754_ok : checkTreeNode 12 85 6 [1,0,0,2,5,3,0,0,0,0,4] [] [] t1754 = true := by
  decide +kernel
def t1753 : CertTree := (.dual 10001 [(60,p 0x5d75d320e61e39481ca3162882),(181,p 0x5d75d320e61e39481ca3122082),(964,p 0x5d75d320e61e314814a3122082),(60,p 0x5d755320e61e314814a3122082),(181,p 0x5d74d120e61e314814a3122082),(120,p 0x2eba288e730d14a4122082),(121,p 0xba68a239cc14a50e1882)] [])
theorem t1753_ok : checkTreeNode 12 85 6 [1,0,5,2,0,3,0,0,0,0,4] [] [] t1753 = true := by
  decide +kernel
def t1752 : CertTree := (.advance 0 2 t4991)
theorem t1752_ok : checkTreeNode 12 85 6 [1,5,0,2,0,3,0,0,0,0,4] [] [] t1752 = true := by
  dsimp only [t1752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4991_ok]
  decide +kernel
def t1751 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t1751_ok : checkTreeNode 12 85 6 [1,0,0,2,0,3,0,0,0,0,4] [5] [] t1751 = true := by
  decide +kernel
def t481 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d34472906962882),(1,p 0x2e5ad45d74d13c62905922082),(2,p 0x2e5ad45d74513c62904922082),(3,p 0x2e5ad45d144f34529038e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t481_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,0,3,0] [4] [] t481 = true := by
  decide +kernel
def t453 : CertTree := (.branch false t1751 [(1,t1752),(2,t1753),(4,t1754),(6,t1755),(7,t1756),(8,t1757),(9,t1758)])
theorem t453_ok : checkTreeNode 12 85 5 [1,0,0,2,0,3,0,0,0,0,4] [] [] t453 = true := by
  dsimp only [t453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1751_ok,t1752_ok,t1753_ok,t1754_ok,t1755_ok,t1756_ok,t1757_ok,t1758_ok]
  decide +kernel
end Pure12L85
