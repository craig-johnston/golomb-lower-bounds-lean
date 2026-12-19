import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210937 : CertTree := (.conflictDup 4 7 8 10)
theorem t210937_ok : checkTreeNode 12 85 18 [1,11,2,0,7,9,6,4,17,5,3] [] [] t210937 = true := by
  decide +kernel
def t210936 : CertTree := (.conflictDup 2 4 5 8)
theorem t210936_ok : checkTreeNode 12 85 18 [1,11,2,17,7,9,6,4,0,5,3] [] [] t210936 = true := by
  decide +kernel
def t210935 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210935_ok : checkTreeNode 12 85 18 [1,11,2,0,7,9,6,4,0,5,3] [17] [] t210935 = true := by
  decide +kernel
def t210243 : CertTree := (.branch false t210935 [(3,t210936),(8,t210937)])
theorem t210243_ok : checkTreeNode 12 85 17 [1,11,2,0,7,9,6,4,0,5,3] [] [] t210243 = true := by
  dsimp only [t210243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210935_ok,t210936_ok,t210937_ok]
  decide +kernel
def t208282 : CertTree := (.advance 4 6 t210243)
theorem t208282_ok : checkTreeNode 12 85 16 [1,11,2,0,7,9,6,4,0,5,3] [] [] t208282 = true := by
  dsimp only [t208282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210243_ok]
  decide +kernel
def t208281 : CertTree := (.conflictDup 6 8 8 10)
theorem t208281_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,15,4,14,5,3] [] [] t208281 = true := by
  decide +kernel
def t208280 : CertTree := (.conflictDup 3 5 8 11)
theorem t208280_ok : checkTreeNode 12 85 16 [1,9,2,15,7,6,0,4,14,5,3] [] [] t208280 = true := by
  decide +kernel
def t208279 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208279_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,0,4,14,5,3] [15] [] t208279 = true := by
  decide +kernel
def t208278 : CertTree := (.conflictDup 5 7 8 10)
theorem t208278_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,14,4,15,5,3] [] [] t208278 = true := by
  decide +kernel
def t208277 : CertTree := (.conflictDup 2 5 5 8)
theorem t208277_ok : checkTreeNode 12 85 16 [1,9,2,15,7,6,14,4,0,5,3] [] [] t208277 = true := by
  decide +kernel
def t208276 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208276_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,14,4,0,5,3] [15] [] t208276 = true := by
  decide +kernel
def t208275 : CertTree := (.conflictDup 5 7 8 11)
theorem t208275_ok : checkTreeNode 12 85 16 [1,9,2,0,6,7,15,4,14,5,3] [] [] t208275 = true := by
  decide +kernel
def t208274 : CertTree := (.conflictDup 1 4 7 11)
theorem t208274_ok : checkTreeNode 12 85 16 [1,9,2,15,6,7,0,4,14,5,3] [] [] t208274 = true := by
  decide +kernel
def t208273 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208273_ok : checkTreeNode 12 85 16 [1,9,2,0,6,7,0,4,14,5,3] [15] [] t208273 = true := by
  decide +kernel
def t208272 : CertTree := (.conflictDup 4 7 7 11)
theorem t208272_ok : checkTreeNode 12 85 16 [1,9,2,0,6,7,14,4,15,5,3] [] [] t208272 = true := by
  decide +kernel
def t208271 : CertTree := (.conflictDup 3 5 5 7)
theorem t208271_ok : checkTreeNode 12 85 16 [1,9,2,15,6,7,14,4,0,5,3] [] [] t208271 = true := by
  decide +kernel
def t208270 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208270_ok : checkTreeNode 12 85 16 [1,9,2,0,6,7,14,4,0,5,3] [15] [] t208270 = true := by
  decide +kernel
def t201916 : CertTree := (.advance 5 7 t208282)
theorem t201916_ok : checkTreeNode 12 85 15 [1,11,2,0,7,9,6,4,0,5,3] [] [] t201916 = true := by
  dsimp only [t201916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208282_ok]
  decide +kernel
def t201915 : CertTree := (.branch false t208279 [(3,t208280),(6,t208281)])
theorem t201915_ok : checkTreeNode 12 85 15 [1,9,2,0,7,6,0,4,14,5,3] [] [] t201915 = true := by
  dsimp only [t201915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208279_ok,t208280_ok,t208281_ok]
  decide +kernel
def t201914 : CertTree := (.branch false t208276 [(3,t208277),(8,t208278)])
theorem t201914_ok : checkTreeNode 12 85 15 [1,9,2,0,7,6,14,4,0,5,3] [] [] t201914 = true := by
  dsimp only [t201914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208276_ok,t208277_ok,t208278_ok]
  decide +kernel
def t201913 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t201913_ok : checkTreeNode 12 85 15 [1,9,2,14,7,6,0,4,0,5,3] [] [] t201913 = true := by
  decide +kernel
def t201912 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201912_ok : checkTreeNode 12 85 15 [1,9,2,0,7,6,0,4,0,5,3] [14] [] t201912 = true := by
  decide +kernel
def t201911 : CertTree := (.branch false t208273 [(3,t208274),(6,t208275)])
theorem t201911_ok : checkTreeNode 12 85 15 [1,9,2,0,6,7,0,4,14,5,3] [] [] t201911 = true := by
  dsimp only [t201911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208273_ok,t208274_ok,t208275_ok]
  decide +kernel
def t201910 : CertTree := (.branch false t208270 [(3,t208271),(8,t208272)])
theorem t201910_ok : checkTreeNode 12 85 15 [1,9,2,0,6,7,14,4,0,5,3] [] [] t201910 = true := by
  dsimp only [t201910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208270_ok,t208271_ok,t208272_ok]
  decide +kernel
def t201909 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t201909_ok : checkTreeNode 12 85 15 [1,9,2,14,6,7,0,4,0,5,3] [] [] t201909 = true := by
  decide +kernel
def t201908 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201908_ok : checkTreeNode 12 85 15 [1,9,2,0,6,7,0,4,0,5,3] [14] [] t201908 = true := by
  decide +kernel
def t187416 : CertTree := (.advance 0 3 t201916)
theorem t187416_ok : checkTreeNode 12 85 14 [1,11,2,0,7,9,6,4,0,5,3] [] [] t187416 = true := by
  dsimp only [t187416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201916_ok]
  decide +kernel
def t187415 : CertTree := (.branch false t201912 [(3,t201913),(6,t201914),(8,t201915)])
theorem t187415_ok : checkTreeNode 12 85 14 [1,9,2,0,7,6,0,4,0,5,3] [] [] t187415 = true := by
  dsimp only [t187415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201912_ok,t201913_ok,t201914_ok,t201915_ok]
  decide +kernel
def t187414 : CertTree := (.branch false t201908 [(3,t201909),(6,t201910),(8,t201911)])
theorem t187414_ok : checkTreeNode 12 85 14 [1,9,2,0,6,7,0,4,0,5,3] [] [] t187414 = true := by
  dsimp only [t187414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201908_ok,t201909_ok,t201910_ok,t201911_ok]
  decide +kernel
def t159825 : CertTree := (.advance 1 3 t187416)
theorem t159825_ok : checkTreeNode 12 85 13 [1,11,2,0,7,9,6,4,0,5,3] [] [] t159825 = true := by
  dsimp only [t159825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187416_ok]
  decide +kernel
def t159824 : CertTree := (.advance 4 6 t187415)
theorem t159824_ok : checkTreeNode 12 85 13 [1,9,2,0,7,6,0,4,0,5,3] [] [] t159824 = true := by
  dsimp only [t159824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187415_ok]
  decide +kernel
def t159823 : CertTree := (.advance 4 6 t187414)
theorem t159823_ok : checkTreeNode 12 85 13 [1,9,2,0,6,7,0,4,0,5,3] [] [] t159823 = true := by
  dsimp only [t159823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187414_ok]
  decide +kernel
def t121156 : CertTree := (.conflictDup 5 8 8 11)
theorem t121156_ok : checkTreeNode 12 85 12 [1,0,2,0,7,9,6,4,11,5,3] [] [] t121156 = true := by
  decide +kernel
def t121155 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t121155_ok : checkTreeNode 12 85 12 [1,0,2,11,7,9,6,4,0,5,3] [] [] t121155 = true := by
  decide +kernel
def t121154 : CertTree := (.advance 0 2 t159825)
theorem t121154_ok : checkTreeNode 12 85 12 [1,11,2,0,7,9,6,4,0,5,3] [] [] t121154 = true := by
  dsimp only [t121154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159825_ok]
  decide +kernel
def t121153 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t121153_ok : checkTreeNode 12 85 12 [1,0,2,0,7,9,6,4,0,5,3] [11] [] t121153 = true := by
  decide +kernel
def t121152 : CertTree := (.advance 0 3 t159824)
theorem t121152_ok : checkTreeNode 12 85 12 [1,9,2,0,7,6,0,4,0,5,3] [] [] t121152 = true := by
  dsimp only [t121152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159824_ok]
  decide +kernel
def t121151 : CertTree := (.advance 0 3 t159823)
theorem t121151_ok : checkTreeNode 12 85 12 [1,9,2,0,6,7,0,4,0,5,3] [] [] t121151 = true := by
  dsimp only [t121151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159823_ok]
  decide +kernel
def t83901 : CertTree := (.branch false t121153 [(1,t121154),(3,t121155),(8,t121156)])
theorem t83901_ok : checkTreeNode 12 85 11 [1,0,2,0,7,9,6,4,0,5,3] [] [] t83901 = true := by
  dsimp only [t83901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121153_ok,t121154_ok,t121155_ok,t121156_ok]
  decide +kernel
def t83900 : CertTree := (.advance 1 3 t121152)
theorem t83900_ok : checkTreeNode 12 85 11 [1,9,2,0,7,6,0,4,0,5,3] [] [] t83900 = true := by
  dsimp only [t83900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121152_ok]
  decide +kernel
def t83899 : CertTree := (.conflictDup 4 6 8 10)
theorem t83899_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,7,4,10,5,3] [] [] t83899 = true := by
  decide +kernel
def t83898 : CertTree := (.conflictDup 3 5 5 7)
theorem t83898_ok : checkTreeNode 12 85 11 [1,0,2,10,6,9,7,4,0,5,3] [] [] t83898 = true := by
  decide +kernel
def t83897 : CertTree := (.conflictDup 0 2 6 8)
theorem t83897_ok : checkTreeNode 12 85 11 [1,10,2,0,6,9,7,4,0,5,3] [] [] t83897 = true := by
  decide +kernel
def t83896 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83896_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,7,4,0,5,3] [10] [] t83896 = true := by
  decide +kernel
def t83895 : CertTree := (.advance 1 3 t121151)
theorem t83895_ok : checkTreeNode 12 85 11 [1,9,2,0,6,7,0,4,0,5,3] [] [] t83895 = true := by
  dsimp only [t83895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121151_ok]
  decide +kernel
def t47972 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47972_ok : checkTreeNode 12 85 10 [1,0,2,0,7,0,6,4,9,5,3] [] [] t47972 = true := by
  decide +kernel
def t47971 : CertTree := (.advance 6 8 t83901)
theorem t47971_ok : checkTreeNode 12 85 10 [1,0,2,0,7,9,6,4,0,5,3] [] [] t47971 = true := by
  dsimp only [t47971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83901_ok]
  decide +kernel
def t47970 : CertTree := (.dual 10000 [(588,p 0x5cb4a05a4e4c8314398818c3162882),(294,p 0x5cb4a0524e448314318818c3162882),(147,p 0x16948f1cc50e1882),(368,p 0x16948d18c50e1882),(221,p 0x12948d18c50e1882)] [])
theorem t47970_ok : checkTreeNode 12 85 10 [1,0,2,9,7,0,6,4,0,5,3] [] [] t47970 = true := by
  decide +kernel
def t47969 : CertTree := (.conflictDup 0 2 6 8)
theorem t47969_ok : checkTreeNode 12 85 10 [1,9,2,0,7,0,6,4,0,5,3] [] [] t47969 = true := by
  decide +kernel
def t47968 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47968_ok : checkTreeNode 12 85 10 [1,0,2,0,7,0,6,4,0,5,3] [9] [] t47968 = true := by
  decide +kernel
def t47967 : CertTree := (.conflictDup 4 6 7 9)
theorem t47967_ok : checkTreeNode 12 85 10 [1,0,2,0,7,6,0,4,9,5,3] [] [] t47967 = true := by
  decide +kernel
def t47966 : CertTree := (.conflictDup 4 6 6 8)
theorem t47966_ok : checkTreeNode 12 85 10 [1,0,2,0,7,6,9,4,0,5,3] [] [] t47966 = true := by
  decide +kernel
def t47965 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47965_ok : checkTreeNode 12 85 10 [1,0,2,9,7,6,0,4,0,5,3] [] [] t47965 = true := by
  decide +kernel
def t47964 : CertTree := (.advance 0 2 t83900)
theorem t47964_ok : checkTreeNode 12 85 10 [1,9,2,0,7,6,0,4,0,5,3] [] [] t47964 = true := by
  dsimp only [t47964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83900_ok]
  decide +kernel
def t47963 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47963_ok : checkTreeNode 12 85 10 [1,0,2,0,7,6,0,4,0,5,3] [9] [] t47963 = true := by
  decide +kernel
def t47962 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47962_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,7,4,9,5,3] [] [] t47962 = true := by
  decide +kernel
def t47961 : CertTree := (.branch false t83896 [(1,t83897),(3,t83898),(8,t83899)])
theorem t47961_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,7,4,0,5,3] [] [] t47961 = true := by
  dsimp only [t47961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83896_ok,t83897_ok,t83898_ok,t83899_ok]
  decide +kernel
def t47960 : CertTree := (.conflictDup 2 4 6 8)
theorem t47960_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,7,4,0,5,3] [] [] t47960 = true := by
  decide +kernel
def t47959 : CertTree := (.conflictDup 1 3 6 8)
theorem t47959_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,7,4,0,5,3] [] [] t47959 = true := by
  decide +kernel
def t47958 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47958_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,7,4,0,5,3] [9] [] t47958 = true := by
  decide +kernel
def t47957 : CertTree := (.conflictDup 4 6 7 9)
theorem t47957_ok : checkTreeNode 12 85 10 [1,0,2,0,6,7,0,4,9,5,3] [] [] t47957 = true := by
  decide +kernel
def t47956 : CertTree := (.conflictDup 4 6 6 8)
theorem t47956_ok : checkTreeNode 12 85 10 [1,0,2,0,6,7,9,4,0,5,3] [] [] t47956 = true := by
  decide +kernel
def t47955 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47955_ok : checkTreeNode 12 85 10 [1,0,2,9,6,7,0,4,0,5,3] [] [] t47955 = true := by
  decide +kernel
def t47954 : CertTree := (.advance 0 2 t83895)
theorem t47954_ok : checkTreeNode 12 85 10 [1,9,2,0,6,7,0,4,0,5,3] [] [] t47954 = true := by
  dsimp only [t47954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83895_ok]
  decide +kernel
def t47953 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47953_ok : checkTreeNode 12 85 10 [1,0,2,0,6,7,0,4,0,5,3] [9] [] t47953 = true := by
  decide +kernel
def t24557 : CertTree := (.branch false t47968 [(1,t47969),(3,t47970),(5,t47971),(8,t47972)])
theorem t24557_ok : checkTreeNode 12 85 9 [1,0,2,0,7,0,6,4,0,5,3] [] [] t24557 = true := by
  dsimp only [t24557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47968_ok,t47969_ok,t47970_ok,t47971_ok,t47972_ok]
  decide +kernel
def t24556 : CertTree := (.branch false t47963 [(1,t47964),(3,t47965),(6,t47966),(8,t47967)])
theorem t24556_ok : checkTreeNode 12 85 9 [1,0,2,0,7,6,0,4,0,5,3] [] [] t24556 = true := by
  dsimp only [t24556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47963_ok,t47964_ok,t47965_ok,t47966_ok,t47967_ok]
  decide +kernel
def t24555 : CertTree := (.branch false t47958 [(1,t47959),(3,t47960),(5,t47961),(8,t47962)])
theorem t24555_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,7,4,0,5,3] [] [] t24555 = true := by
  dsimp only [t24555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47958_ok,t47959_ok,t47960_ok,t47961_ok,t47962_ok]
  decide +kernel
def t24554 : CertTree := (.branch false t47953 [(1,t47954),(3,t47955),(6,t47956),(8,t47957)])
theorem t24554_ok : checkTreeNode 12 85 9 [1,0,2,0,6,7,0,4,0,5,3] [] [] t24554 = true := by
  dsimp only [t24554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47953_ok,t47954_ok,t47955_ok,t47956_ok,t47957_ok]
  decide +kernel
def t24553 : CertTree := (.conflictDup 4 6 7 9)
theorem t24553_ok : checkTreeNode 12 85 9 [1,0,2,0,7,5,0,4,8,6,3] [] [] t24553 = true := by
  decide +kernel
def t24552 : CertTree := (.conflictDup 4 6 6 8)
theorem t24552_ok : checkTreeNode 12 85 9 [1,0,2,0,7,5,8,4,0,6,3] [] [] t24552 = true := by
  decide +kernel
def t24551 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t24551_ok : checkTreeNode 12 85 9 [1,0,2,8,7,5,0,4,0,6,3] [] [] t24551 = true := by
  decide +kernel
def t24550 : CertTree := (.conflictDup 0 2 9 11)
theorem t24550_ok : checkTreeNode 12 85 9 [1,8,2,0,7,5,0,4,0,6,3] [] [] t24550 = true := by
  decide +kernel
def t24549 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24549_ok : checkTreeNode 12 85 9 [1,0,2,0,7,5,0,4,0,6,3] [8] [] t24549 = true := by
  decide +kernel
def t24548 : CertTree := (.dual 20 [(4,p 0x1120e60e728d14830e1882),(1,p 0xe1882)] [])
theorem t24548_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,4,8,7,3] [] [] t24548 = true := by
  decide +kernel
def t24547 : CertTree := (.dual 9998 [(581,p 0x5cb4a05a4e2d2614929120831a3082),(233,p 0x172d2814938b10830e1882),(814,p 0xe1882)] [])
theorem t24547_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,8,4,0,7,3] [] [] t24547 = true := by
  decide +kernel
def t24546 : CertTree := (.conflictDup 2 4 9 11)
theorem t24546_ok : checkTreeNode 12 85 9 [1,0,2,8,6,5,0,4,0,7,3] [] [] t24546 = true := by
  decide +kernel
def t24545 : CertTree := (.conflictDup 1 3 9 11)
theorem t24545_ok : checkTreeNode 12 85 9 [1,8,2,0,6,5,0,4,0,7,3] [] [] t24545 = true := by
  decide +kernel
def t24544 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24544_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,4,0,7,3] [8] [] t24544 = true := by
  decide +kernel
def t24543 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24543_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,7,4,8,6,3] [] [] t24543 = true := by
  decide +kernel
def t24542 : CertTree := (.dual 9998 [(581,p 0x5cb4a05a4e2d2614929120831a3082),(233,p 0x172d2814938b10830e1882),(814,p 0xe1882)] [])
theorem t24542_ok : checkTreeNode 12 85 9 [1,0,2,0,5,8,7,4,0,6,3] [] [] t24542 = true := by
  decide +kernel
def t24541 : CertTree := (.dual 10002 [(556,p 0x5cb4a05a4e4c8314398818c3162882),(555,p 0x2e5a50292722398a18c4122082),(556,p 0x1cc60e1882)] [])
theorem t24541_ok : checkTreeNode 12 85 9 [1,0,2,8,5,0,7,4,0,6,3] [] [] t24541 = true := by
  decide +kernel
def t24540 : CertTree := (.conflictDup 0 2 9 11)
theorem t24540_ok : checkTreeNode 12 85 9 [1,8,2,0,5,0,7,4,0,6,3] [] [] t24540 = true := by
  decide +kernel
def t24539 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24539_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,7,4,0,6,3] [8] [] t24539 = true := by
  decide +kernel
def t24538 : CertTree := (.conflictDup 4 6 7 9)
theorem t24538_ok : checkTreeNode 12 85 9 [1,0,2,0,5,7,0,4,8,6,3] [] [] t24538 = true := by
  decide +kernel
def t24537 : CertTree := (.conflictDup 4 6 6 8)
theorem t24537_ok : checkTreeNode 12 85 9 [1,0,2,0,5,7,8,4,0,6,3] [] [] t24537 = true := by
  decide +kernel
def t24536 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t24536_ok : checkTreeNode 12 85 9 [1,0,2,8,5,7,0,4,0,6,3] [] [] t24536 = true := by
  decide +kernel
def t24535 : CertTree := (.conflictDup 0 2 9 11)
theorem t24535_ok : checkTreeNode 12 85 9 [1,8,2,0,5,7,0,4,0,6,3] [] [] t24535 = true := by
  decide +kernel
def t24534 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24534_ok : checkTreeNode 12 85 9 [1,0,2,0,5,7,0,4,0,6,3] [8] [] t24534 = true := by
  decide +kernel
def t24533 : CertTree := (.dual 20 [(4,p 0x1120e60e728d14830e1882),(1,p 0xe1882)] [])
theorem t24533_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,4,8,7,3] [] [] t24533 = true := by
  decide +kernel
def t24532 : CertTree := (.dual 4 [(1,p 0xb92940b14830e1882)] [])
theorem t24532_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,8,4,0,7,3] [] [] t24532 = true := by
  decide +kernel
def t24531 : CertTree := (.conflictDup 2 4 9 11)
theorem t24531_ok : checkTreeNode 12 85 9 [1,0,2,8,5,6,0,4,0,7,3] [] [] t24531 = true := by
  decide +kernel
def t24530 : CertTree := (.conflictDup 1 3 9 11)
theorem t24530_ok : checkTreeNode 12 85 9 [1,8,2,0,5,6,0,4,0,7,3] [] [] t24530 = true := by
  decide +kernel
def t24529 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24529_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,4,0,7,3] [8] [] t24529 = true := by
  decide +kernel
def t11913 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t11913_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,6,4,7,5,3] [] [] t11913 = true := by
  decide +kernel
def t11912 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t11912_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,6,4,0,5,3] [] [] t11912 = true := by
  decide +kernel
def t11911 : CertTree := (.advance 9 11 t24557)
theorem t11911_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,6,4,0,5,3] [] [] t11911 = true := by
  dsimp only [t11911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24557_ok]
  decide +kernel
def t11910 : CertTree := (.dual 10000 [(769,p 0xb96940b49c9a2394818a3162882),(385,p 0xb94940949c89a294814a3122082),(384,p 0x1cc60e1882)] [])
theorem t11910_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,6,4,0,5,3] [] [] t11910 = true := by
  decide +kernel
def t11909 : CertTree := (.conflictDup 0 2 9 11)
theorem t11909_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,6,4,0,5,3] [] [] t11909 = true := by
  decide +kernel
def t11908 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t11908_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,6,4,0,5,3] [7] [] t11908 = true := by
  decide +kernel
def t11907 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11907_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,4,7,5,3] [] [] t11907 = true := by
  decide +kernel
def t11906 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t11906_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,7,4,0,5,3] [] [] t11906 = true := by
  decide +kernel
def t11905 : CertTree := (.advance 9 11 t24556)
theorem t11905_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,0,4,0,5,3] [] [] t11905 = true := by
  dsimp only [t11905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24556_ok]
  decide +kernel
def t11904 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(556,p 0xb92941120e61a294814a3122082),(1111,p 0x39ce)] [])
theorem t11904_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,0,4,0,5,3] [] [] t11904 = true := by
  decide +kernel
def t11903 : CertTree := (.conflictDup 0 2 9 11)
theorem t11903_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,0,4,0,5,3] [] [] t11903 = true := by
  decide +kernel
def t11902 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11902_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,4,0,5,3] [7] [] t11902 = true := by
  decide +kernel
def t11901 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t11901_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,4,7,5,3] [] [] t11901 = true := by
  decide +kernel
def t11900 : CertTree := (.advance 9 11 t24555)
theorem t11900_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,7,4,0,5,3] [] [] t11900 = true := by
  dsimp only [t11900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24555_ok]
  decide +kernel
def t11899 : CertTree := (.advance 9 11 t24554)
theorem t11899_ok : checkTreeNode 12 85 8 [1,0,2,0,6,7,0,4,0,5,3] [] [] t11899 = true := by
  dsimp only [t11899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24554_ok]
  decide +kernel
def t11898 : CertTree := (.dual 9998 [(333,p 0xb9694174c8314398818c3162882),(667,p 0x5cb4a09a2398a18c4122082),(333,p 0x5cb4a08a2398a18c4122082),(667,p 0xf18c60a1082)] [])
theorem t11898_ok : checkTreeNode 12 85 8 [1,0,2,7,6,0,0,4,0,5,3] [] [] t11898 = true := by
  decide +kernel
def t11897 : CertTree := (.conflictDup 0 2 9 11)
theorem t11897_ok : checkTreeNode 12 85 8 [1,7,2,0,6,0,0,4,0,5,3] [] [] t11897 = true := by
  decide +kernel
def t11896 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11896_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,4,0,5,3] [7] [] t11896 = true := by
  decide +kernel
def t11895 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11895_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,4,7,6,3] [] [] t11895 = true := by
  decide +kernel
def t11894 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11894_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,7,4,0,6,3] [] [] t11894 = true := by
  decide +kernel
def t11893 : CertTree := (.branch false t24549 [(1,t24550),(3,t24551),(6,t24552),(8,t24553)])
theorem t11893_ok : checkTreeNode 12 85 8 [1,0,2,0,7,5,0,4,0,6,3] [] [] t11893 = true := by
  dsimp only [t11893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24549_ok,t24550_ok,t24551_ok,t24552_ok,t24553_ok]
  decide +kernel
def t11892 : CertTree := (.conflictDup 2 4 9 11)
theorem t11892_ok : checkTreeNode 12 85 8 [1,0,2,7,0,5,0,4,0,6,3] [] [] t11892 = true := by
  decide +kernel
def t11891 : CertTree := (.conflictDup 1 3 9 11)
theorem t11891_ok : checkTreeNode 12 85 8 [1,7,2,0,0,5,0,4,0,6,3] [] [] t11891 = true := by
  decide +kernel
def t11890 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11890_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,4,0,6,3] [7] [] t11890 = true := by
  decide +kernel
def t11889 : CertTree := (.branch false t24544 [(1,t24545),(3,t24546),(6,t24547),(8,t24548)])
theorem t11889_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,4,0,7,3] [] [] t11889 = true := by
  dsimp only [t11889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24544_ok,t24545_ok,t24546_ok,t24547_ok,t24548_ok]
  decide +kernel
def t11888 : CertTree := (.conflictDup 4 6 7 9)
theorem t11888_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,4,7,0,3] [] [] t11888 = true := by
  decide +kernel
def t11887 : CertTree := (.conflictDup 4 6 6 8)
theorem t11887_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,7,4,0,0,3] [] [] t11887 = true := by
  decide +kernel
def t11886 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t11886_ok : checkTreeNode 12 85 8 [1,0,2,7,6,5,0,4,0,0,3] [] [] t11886 = true := by
  decide +kernel
def t11885 : CertTree := (.dual 10 [(1,p 0x175cb4a0a92730839468c41852082902),(1,p 0x5c94a439ce)] [])
theorem t11885_ok : checkTreeNode 12 85 8 [1,7,2,0,6,5,0,4,0,0,3] [] [] t11885 = true := by
  decide +kernel
def t11884 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t11884_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,4,0,0,3] [7] [] t11884 = true := by
  decide +kernel
def t11883 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t11883_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,0,4,7,6,3] [] [] t11883 = true := by
  decide +kernel
def t11882 : CertTree := (.branch false t24539 [(1,t24540),(3,t24541),(5,t24542),(8,t24543)])
theorem t11882_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,7,4,0,6,3] [] [] t11882 = true := by
  dsimp only [t11882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24539_ok,t24540_ok,t24541_ok,t24542_ok,t24543_ok]
  decide +kernel
def t11881 : CertTree := (.branch false t24534 [(1,t24535),(3,t24536),(6,t24537),(8,t24538)])
theorem t11881_ok : checkTreeNode 12 85 8 [1,0,2,0,5,7,0,4,0,6,3] [] [] t11881 = true := by
  dsimp only [t11881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24534_ok,t24535_ok,t24536_ok,t24537_ok,t24538_ok]
  decide +kernel
def t11880 : CertTree := (.conflictDup 2 4 9 11)
theorem t11880_ok : checkTreeNode 12 85 8 [1,0,2,7,5,0,0,4,0,6,3] [] [] t11880 = true := by
  decide +kernel
def t11879 : CertTree := (.conflictDup 1 3 9 11)
theorem t11879_ok : checkTreeNode 12 85 8 [1,7,2,0,5,0,0,4,0,6,3] [] [] t11879 = true := by
  decide +kernel
def t11878 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11878_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,0,4,0,6,3] [7] [] t11878 = true := by
  decide +kernel
def t11877 : CertTree := (.branch false t24529 [(1,t24530),(3,t24531),(6,t24532),(8,t24533)])
theorem t11877_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,4,0,7,3] [] [] t11877 = true := by
  dsimp only [t11877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24529_ok,t24530_ok,t24531_ok,t24532_ok,t24533_ok]
  decide +kernel
def t11876 : CertTree := (.conflictDup 4 6 7 9)
theorem t11876_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,4,7,0,3] [] [] t11876 = true := by
  decide +kernel
def t11875 : CertTree := (.conflictDup 4 6 6 8)
theorem t11875_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,7,4,0,0,3] [] [] t11875 = true := by
  decide +kernel
def t11874 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t11874_ok : checkTreeNode 12 85 8 [1,0,2,7,5,6,0,4,0,0,3] [] [] t11874 = true := by
  decide +kernel
def t11873 : CertTree := (.dual 9 [(1,p 0x175cb4a0990730839468a41852082902),(2,p 0x5494a439ce)] [])
theorem t11873_ok : checkTreeNode 12 85 8 [1,7,2,0,5,6,0,4,0,0,3] [] [] t11873 = true := by
  decide +kernel
def t11872 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t11872_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,4,0,0,3] [7] [] t11872 = true := by
  decide +kernel
def t4904 : CertTree := (.dual 10002 [(909,p 0x55144d1883122082),(455,p 0x4513cb1483122082),(454,p 0x3cd14a50e1882)] [])
theorem t4904_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,4,6,5,3] [] [] t4904 = true := by
  decide +kernel
def t4903 : CertTree := (.branch false t11908 [(1,t11909),(3,t11910),(4,t11911),(5,t11912),(8,t11913)])
theorem t4903_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,4,0,5,3] [] [] t4903 = true := by
  dsimp only [t4903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11908_ok,t11909_ok,t11910_ok,t11911_ok,t11912_ok,t11913_ok]
  decide +kernel
def t4902 : CertTree := (.branch false t11902 [(1,t11903),(3,t11904),(4,t11905),(6,t11906),(8,t11907)])
theorem t4902_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,4,0,5,3] [] [] t4902 = true := by
  dsimp only [t4902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11902_ok,t11903_ok,t11904_ok,t11905_ok,t11906_ok,t11907_ok]
  decide +kernel
def t4901 : CertTree := (.branch false t11896 [(1,t11897),(3,t11898),(5,t11899),(6,t11900),(8,t11901)])
theorem t4901_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,4,0,5,3] [] [] t4901 = true := by
  dsimp only [t4901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11896_ok,t11897_ok,t11898_ok,t11899_ok,t11900_ok,t11901_ok]
  decide +kernel
def t4900 : CertTree := (.conflictDup 2 4 9 11)
theorem t4900_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,4,0,5,3] [] [] t4900 = true := by
  decide +kernel
def t4899 : CertTree := (.conflictDup 1 3 9 11)
theorem t4899_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,4,0,5,3] [] [] t4899 = true := by
  decide +kernel
def t4898 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4898_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,4,0,5,3] [6] [] t4898 = true := by
  decide +kernel
def t4897 : CertTree := (.conflictDup 6 8 9 11)
theorem t4897_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,4,0,6,3] [] [] t4897 = true := by
  decide +kernel
def t4896 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t4896_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,4,6,0,3] [] [] t4896 = true := by
  decide +kernel
def t4895 : CertTree := (.dual 10000 [(588,p 0x2eb96940b49c5a4c44f1c831a2882),(588,p 0x2e5a5234910830e1882),(589,p 0x2e525234910830e1882)] [])
theorem t4895_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,5,4,0,0,3] [] [] t4895 = true := by
  decide +kernel
def t4894 : CertTree := (.dual 10000 [(217,p 0x2eb96940b49c990628f1883162882),(761,p 0x2eb96940b49c990628d1883162882),(218,p 0xb92948f18c50e1882),(326,p 0x5a9418c60e1882)] [])
theorem t4894_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,5,4,0,0,3] [] [] t4894 = true := by
  decide +kernel
def t4893 : CertTree := (.dual 10000 [(638,p 0x2eb96940b49c9a2394818a3162882),(107,p 0x2eb96940b49c9a2294814a3162882),(106,p 0x2eb96940b49c8a2294814a3162882),(106,p 0x2eb96940b49c8a2294814a3122082),(320,p 0xb92949114a50e1882),(319,p 0xb92948f14a50e1882)] [])
theorem t4893_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,5,4,0,0,3] [] [] t4893 = true := by
  decide +kernel
def t4892 : CertTree := (.conflictDup 0 3 6 8)
theorem t4892_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,5,4,0,0,3] [] [] t4892 = true := by
  decide +kernel
def t4891 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t4891_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,4,0,0,3] [6] [] t4891 = true := by
  decide +kernel
def t4890 : CertTree := (.branch false t11890 [(1,t11891),(3,t11892),(4,t11893),(6,t11894),(8,t11895)])
theorem t4890_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,4,0,6,3] [] [] t4890 = true := by
  dsimp only [t4890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11890_ok,t11891_ok,t11892_ok,t11893_ok,t11894_ok,t11895_ok]
  decide +kernel
def t4889 : CertTree := (.dual 10002 [(280,p 0x2e5a922d482649cc44d1883122082),(1055,p 0x2e5a922d482641cc3cd1483122082),(187,p 0x2e5a922d482641cc3c910830e1882),(310,p 0xb52839ce18a50e1882),(249,p 0xa528294a)] [])
theorem t4889_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,4,6,0,3] [] [] t4889 = true := by
  decide +kernel
def t4888 : CertTree := (.dual 10000 [(588,p 0x2eb96940b49c5a4c44f1c831a2882),(588,p 0x2e5a5234910830e1882),(589,p 0x2e525234910830e1882)] [])
theorem t4888_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,6,4,0,0,3] [] [] t4888 = true := by
  decide +kernel
def t4887 : CertTree := (.branch false t11884 [(1,t11885),(3,t11886),(6,t11887),(8,t11888),(9,t11889)])
theorem t4887_ok : checkTreeNode 12 85 7 [1,0,2,0,6,5,0,4,0,0,3] [] [] t4887 = true := by
  dsimp only [t4887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11884_ok,t11885_ok,t11886_ok,t11887_ok,t11888_ok,t11889_ok]
  decide +kernel
def t4886 : CertTree := (.dual 10000 [(84,p 0x2eb9694172ce622414820a31e3882),(64,p 0x2eb96941320e62239481ca31a3082),(1139,p 0x2eb96941320e61e314814a3122082),(63,p 0x2eb96941120e61e314814a3122082),(190,p 0x1725292241cc18a5122082)] [])
theorem t4886_ok : checkTreeNode 12 85 7 [1,0,2,6,0,5,0,4,0,0,3] [] [] t4886 = true := by
  decide +kernel
def t4885 : CertTree := (.dual 4 [(1,p 0xba64a504473986922106),(1,p 0x2e992940739c6922106)] [])
theorem t4885_ok : checkTreeNode 12 85 7 [1,6,2,0,0,5,0,4,0,0,3] [] [] t4885 = true := by
  decide +kernel
def t4884 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t4884_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,4,0,0,3] [6] [] t4884 = true := by
  decide +kernel
def t4883 : CertTree := (.branch false t11878 [(1,t11879),(3,t11880),(5,t11881),(6,t11882),(8,t11883)])
theorem t4883_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,4,0,6,3] [] [] t4883 = true := by
  dsimp only [t4883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11878_ok,t11879_ok,t11880_ok,t11881_ok,t11882_ok,t11883_ok]
  decide +kernel
def t4882 : CertTree := (.dual 10002 [(106,p 0x2e5a922d482a992628d1883162882),(1064,p 0x2e5a922d482688e628d1483122082),(373,p 0x2e5a922d482688e628b14830e1882),(319,p 0x5a943cd18c50e1882)] [])
theorem t4882_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,4,6,0,3] [] [] t4882 = true := by
  decide +kernel
def t4881 : CertTree := (.dual 10000 [(217,p 0x2eb96940b49c990628f1883162882),(761,p 0x2eb96940b49c990628d1883162882),(218,p 0xb92948f18c50e1882),(326,p 0x5a9418c60e1882)] [])
theorem t4881_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,6,4,0,0,3] [] [] t4881 = true := by
  decide +kernel
def t4880 : CertTree := (.branch false t11872 [(1,t11873),(3,t11874),(6,t11875),(8,t11876),(9,t11877)])
theorem t4880_ok : checkTreeNode 12 85 7 [1,0,2,0,5,6,0,4,0,0,3] [] [] t4880 = true := by
  dsimp only [t4880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11872_ok,t11873_ok,t11874_ok,t11875_ok,t11876_ok,t11877_ok]
  decide +kernel
def t4879 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t4879_ok : checkTreeNode 12 85 7 [1,0,2,6,5,0,0,4,0,0,3] [] [] t4879 = true := by
  decide +kernel
def t4878 : CertTree := (.dual 8 [(1,p 0x2eb96941344831458a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t4878_ok : checkTreeNode 12 85 7 [1,6,2,0,5,0,0,4,0,0,3] [] [] t4878 = true := by
  decide +kernel
def t4877 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t4877_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,4,0,0,3] [6] [] t4877 = true := by
  decide +kernel
def t1717 : CertTree := (.branch false t4898 [(1,t4899),(3,t4900),(4,t4901),(5,t4902),(6,t4903),(8,t4904)])
theorem t1717_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,4,0,5,3] [] [] t1717 = true := by
  dsimp only [t1717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4898_ok,t4899_ok,t4900_ok,t4901_ok,t4902_ok,t4903_ok,t4904_ok]
  decide +kernel
def t1716 : CertTree := (.dual 10002 [(121,p 0x5cb5245a905d54cd1883162882),(1243,p 0x5cb5245a904d13cd1483122082),(91,p 0x172d4916a4113cd10840e1882),(212,p 0x2e529244f18a50e1882),(91,p 0x2e529244d18a50e1882)] [])
theorem t1716_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,4,5,0,3] [] [] t1716 = true := by
  decide +kernel
def t1715 : CertTree := (.branch false t4891 [(1,t4892),(3,t4893),(4,t4894),(5,t4895),(8,t4896),(9,t4897)])
theorem t1715_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,4,0,0,3] [] [] t1715 = true := by
  dsimp only [t1715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4891_ok,t4892_ok,t4893_ok,t4894_ok,t4895_ok,t4896_ok,t4897_ok]
  decide +kernel
def t1714 : CertTree := (.branch false t4884 [(1,t4885),(3,t4886),(4,t4887),(6,t4888),(8,t4889),(9,t4890)])
theorem t1714_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,4,0,0,3] [] [] t1714 = true := by
  dsimp only [t1714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4884_ok,t4885_ok,t4886_ok,t4887_ok,t4888_ok,t4889_ok,t4890_ok]
  decide +kernel
def t1713 : CertTree := (.branch false t4877 [(1,t4878),(3,t4879),(5,t4880),(6,t4881),(8,t4882),(9,t4883)])
theorem t1713_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,4,0,0,3] [] [] t1713 = true := by
  dsimp only [t1713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4877_ok,t4878_ok,t4879_ok,t4880_ok,t4881_ok,t4882_ok,t4883_ok]
  decide +kernel
def t1712 : CertTree := (.dual 10001 [(60,p 0x5d72d282689e39481ca3162882),(181,p 0x5d72d282689e39481ca3122082),(964,p 0x5d72d282689e314814a3122082),(60,p 0x5d729282689e314814a3122082),(181,p 0x5d725282289e314814a3122082),(120,p 0xb9694913cd14a4122082),(121,p 0x2e4a5244f14a50e1882)] [])
theorem t1712_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,4,0,0,3] [] [] t1712 = true := by
  decide +kernel
def t1711 : CertTree := (.dual 2 [(1,p 0x174c94a089a6922106)] [])
theorem t1711_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,4,0,0,3] [] [] t1711 = true := by
  decide +kernel
def t1710 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t1710_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,4,0,0,3] [5] [] t1710 = true := by
  decide +kernel
def t441 : CertTree := (.branch false t1710 [(1,t1711),(3,t1712),(4,t1713),(5,t1714),(6,t1715),(8,t1716),(9,t1717)])
theorem t441_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,4,0,0,3] [] [] t441 = true := by
  dsimp only [t441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1710_ok,t1711_ok,t1712_ok,t1713_ok,t1714_ok,t1715_ok,t1716_ok,t1717_ok]
  decide +kernel
end Pure12L85
