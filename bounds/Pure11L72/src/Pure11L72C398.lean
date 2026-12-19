import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230339 : CertTree := (.conflictDup 3 5 7 9)
theorem t230339_ok : checkTreeNode 11 72 19 [1,9,2,15,6,8,5,18,3,4] [16] [] t230339 = true := by
  decide +kernel
def t230338 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230338_ok : checkTreeNode 11 72 19 [1,9,2,15,6,8,5,0,3,4] [18,16] [] t230338 = true := by
  decide +kernel
def t230337 : CertTree := (.conflictDup 1 5 6 10)
theorem t230337_ok : checkTreeNode 11 72 19 [1,9,2,15,5,8,6,18,3,4] [16] [] t230337 = true := by
  decide +kernel
def t230336 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230336_ok : checkTreeNode 11 72 19 [1,9,2,15,5,8,6,0,3,4] [18,16] [] t230336 = true := by
  decide +kernel
def t229864 : CertTree := (.conflictDup 3 5 6 9)
theorem t229864_ok : checkTreeNode 11 72 18 [1,9,2,17,6,8,5,15,3,4] [16] [] t229864 = true := by
  decide +kernel
def t229863 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229863_ok : checkTreeNode 11 72 18 [1,9,2,0,6,8,5,15,3,4] [17,16] [] t229863 = true := by
  decide +kernel
def t229862 : CertTree := (.branch false t230338 [(7,t230339)])
theorem t229862_ok : checkTreeNode 11 72 18 [1,9,2,15,6,8,5,0,3,4] [16] [] t229862 = true := by
  dsimp only [t229862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230338_ok,t230339_ok]
  decide +kernel
def t229861 : CertTree := (.conflictDup 2 5 7 10)
theorem t229861_ok : checkTreeNode 11 72 18 [1,9,2,16,6,8,5,17,3,4] [15] [] t229861 = true := by
  decide +kernel
def t229860 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229860_ok : checkTreeNode 11 72 18 [1,9,2,16,6,8,5,0,3,4] [17,15] [] t229860 = true := by
  decide +kernel
def t229859 : CertTree := (.conflictDup 3 5 7 10)
theorem t229859_ok : checkTreeNode 11 72 18 [1,9,2,17,5,8,6,15,3,4] [16] [] t229859 = true := by
  decide +kernel
def t229858 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229858_ok : checkTreeNode 11 72 18 [1,9,2,0,5,8,6,15,3,4] [17,16] [] t229858 = true := by
  decide +kernel
def t229857 : CertTree := (.branch false t230336 [(7,t230337)])
theorem t229857_ok : checkTreeNode 11 72 18 [1,9,2,15,5,8,6,0,3,4] [16] [] t229857 = true := by
  dsimp only [t229857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230336_ok,t230337_ok]
  decide +kernel
def t229856 : CertTree := (.conflictDup 2 5 6 8)
theorem t229856_ok : checkTreeNode 11 72 18 [1,9,2,16,5,8,6,17,3,4] [15] [] t229856 = true := by
  decide +kernel
def t229855 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229855_ok : checkTreeNode 11 72 18 [1,9,2,16,5,8,6,0,3,4] [17,15] [] t229855 = true := by
  decide +kernel
def t229854 : CertTree := (.conflictDup 1 5 5 9)
theorem t229854_ok : checkTreeNode 11 72 18 [1,17,2,8,5,6,14,9,3,4] [] [] t229854 = true := by
  decide +kernel
def t229853 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t229853_ok : checkTreeNode 11 72 18 [1,0,2,8,5,6,14,9,3,4] [17] [] t229853 = true := by
  decide +kernel
def t228544 : CertTree := (.conflictDup 3 5 7 10)
theorem t228544_ok : checkTreeNode 11 72 17 [1,9,2,16,6,8,5,15,3,4] [] [] t228544 = true := by
  decide +kernel
def t228543 : CertTree := (.branch false t229863 [(3,t229864)])
theorem t228543_ok : checkTreeNode 11 72 17 [1,9,2,0,6,8,5,15,3,4] [16] [] t228543 = true := by
  dsimp only [t228543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229863_ok,t229864_ok]
  decide +kernel
def t228542 : CertTree := (.conflictDup 2 5 7 10)
theorem t228542_ok : checkTreeNode 11 72 17 [1,9,2,15,6,8,5,16,3,4] [] [] t228542 = true := by
  decide +kernel
def t228541 : CertTree := (.advance 2 4 t229862)
theorem t228541_ok : checkTreeNode 11 72 17 [1,9,2,15,6,8,5,0,3,4] [16] [] t228541 = true := by
  dsimp only [t228541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229862_ok]
  decide +kernel
def t228540 : CertTree := (.conflictDup 4 7 7 9)
theorem t228540_ok : checkTreeNode 11 72 17 [1,9,2,0,6,8,5,16,3,4] [15] [] t228540 = true := by
  decide +kernel
def t228539 : CertTree := (.branch false t229860 [(7,t229861)])
theorem t228539_ok : checkTreeNode 11 72 17 [1,9,2,16,6,8,5,0,3,4] [15] [] t228539 = true := by
  dsimp only [t228539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229860_ok,t229861_ok]
  decide +kernel
def t228538 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t228538_ok : checkTreeNode 11 72 17 [1,9,2,0,6,8,5,0,3,4] [16,15] [] t228538 = true := by
  decide +kernel
def t228537 : CertTree := (.conflictDup 2 5 7 10)
theorem t228537_ok : checkTreeNode 11 72 17 [1,10,2,6,15,9,5,16,3,4] [] [] t228537 = true := by
  decide +kernel
def t228536 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228536_ok : checkTreeNode 11 72 17 [1,10,2,6,15,9,5,0,3,4] [16] [] t228536 = true := by
  decide +kernel
def t228535 : CertTree := (.conflictDup 2 5 7 10)
theorem t228535_ok : checkTreeNode 11 72 17 [1,10,2,6,15,5,9,16,3,4] [] [] t228535 = true := by
  decide +kernel
def t228534 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228534_ok : checkTreeNode 11 72 17 [1,10,2,6,15,5,9,0,3,4] [16] [] t228534 = true := by
  decide +kernel
def t228533 : CertTree := (.conflictDup 2 4 7 9)
theorem t228533_ok : checkTreeNode 11 72 17 [1,9,2,16,5,8,6,15,3,4] [] [] t228533 = true := by
  decide +kernel
def t228532 : CertTree := (.branch false t229858 [(3,t229859)])
theorem t228532_ok : checkTreeNode 11 72 17 [1,9,2,0,5,8,6,15,3,4] [16] [] t228532 = true := by
  dsimp only [t228532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229858_ok,t229859_ok]
  decide +kernel
def t228531 : CertTree := (.conflictDup 4 7 7 9)
theorem t228531_ok : checkTreeNode 11 72 17 [1,9,2,15,5,8,6,16,3,4] [] [] t228531 = true := by
  decide +kernel
def t228530 : CertTree := (.advance 2 4 t229857)
theorem t228530_ok : checkTreeNode 11 72 17 [1,9,2,15,5,8,6,0,3,4] [16] [] t228530 = true := by
  dsimp only [t228530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229857_ok]
  decide +kernel
def t228529 : CertTree := (.conflictDup 4 7 7 9)
theorem t228529_ok : checkTreeNode 11 72 17 [1,9,2,0,5,8,6,16,3,4] [15] [] t228529 = true := by
  decide +kernel
def t228528 : CertTree := (.branch false t229855 [(7,t229856)])
theorem t228528_ok : checkTreeNode 11 72 17 [1,9,2,16,5,8,6,0,3,4] [15] [] t228528 = true := by
  dsimp only [t228528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229855_ok,t229856_ok]
  decide +kernel
def t228527 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t228527_ok : checkTreeNode 11 72 17 [1,9,2,0,5,8,6,0,3,4] [16,15] [] t228527 = true := by
  decide +kernel
def t228526 : CertTree := (.branch false t229853 [(1,t229854)])
theorem t228526_ok : checkTreeNode 11 72 17 [1,0,2,8,5,6,14,9,3,4] [] [] t228526 = true := by
  dsimp only [t228526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229853_ok,t229854_ok]
  decide +kernel
def t225948 : CertTree := (.branch false t228543 [(3,t228544)])
theorem t225948_ok : checkTreeNode 11 72 16 [1,9,2,0,6,8,5,15,3,4] [] [] t225948 = true := by
  dsimp only [t225948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228543_ok,t228544_ok]
  decide +kernel
def t225947 : CertTree := (.branch false t228541 [(7,t228542)])
theorem t225947_ok : checkTreeNode 11 72 16 [1,9,2,15,6,8,5,0,3,4] [] [] t225947 = true := by
  dsimp only [t225947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228541_ok,t228542_ok]
  decide +kernel
def t225946 : CertTree := (.branch false t228538 [(3,t228539),(7,t228540)])
theorem t225946_ok : checkTreeNode 11 72 16 [1,9,2,0,6,8,5,0,3,4] [15] [] t225946 = true := by
  dsimp only [t225946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228538_ok,t228539_ok,t228540_ok]
  decide +kernel
def t225945 : CertTree := (.conflictDup 1 4 7 9)
theorem t225945_ok : checkTreeNode 11 72 16 [1,10,2,6,0,9,5,15,3,4] [] [] t225945 = true := by
  decide +kernel
def t225944 : CertTree := (.branch false t228536 [(7,t228537)])
theorem t225944_ok : checkTreeNode 11 72 16 [1,10,2,6,15,9,5,0,3,4] [] [] t225944 = true := by
  dsimp only [t225944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228536_ok,t228537_ok]
  decide +kernel
def t225943 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225943_ok : checkTreeNode 11 72 16 [1,10,2,6,0,9,5,0,3,4] [15] [] t225943 = true := by
  decide +kernel
def t225942 : CertTree := (.conflictDup 1 4 7 9)
theorem t225942_ok : checkTreeNode 11 72 16 [1,10,2,6,0,5,9,15,3,4] [] [] t225942 = true := by
  decide +kernel
def t225941 : CertTree := (.branch false t228534 [(7,t228535)])
theorem t225941_ok : checkTreeNode 11 72 16 [1,10,2,6,15,5,9,0,3,4] [] [] t225941 = true := by
  dsimp only [t225941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228534_ok,t228535_ok]
  decide +kernel
def t225940 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225940_ok : checkTreeNode 11 72 16 [1,10,2,6,0,5,9,0,3,4] [15] [] t225940 = true := by
  decide +kernel
def t225939 : CertTree := (.branch false t228532 [(3,t228533)])
theorem t225939_ok : checkTreeNode 11 72 16 [1,9,2,0,5,8,6,15,3,4] [] [] t225939 = true := by
  dsimp only [t225939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228532_ok,t228533_ok]
  decide +kernel
def t225938 : CertTree := (.branch false t228530 [(7,t228531)])
theorem t225938_ok : checkTreeNode 11 72 16 [1,9,2,15,5,8,6,0,3,4] [] [] t225938 = true := by
  dsimp only [t225938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228530_ok,t228531_ok]
  decide +kernel
def t225937 : CertTree := (.branch false t228527 [(3,t228528),(7,t228529)])
theorem t225937_ok : checkTreeNode 11 72 16 [1,9,2,0,5,8,6,0,3,4] [15] [] t225937 = true := by
  dsimp only [t225937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228527_ok,t228528_ok,t228529_ok]
  decide +kernel
def t225936 : CertTree := (.advance 7 10 t228526)
theorem t225936_ok : checkTreeNode 11 72 16 [1,0,2,8,5,6,14,9,3,4] [] [] t225936 = true := by
  dsimp only [t225936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228526_ok]
  decide +kernel
def t220538 : CertTree := (.branch false t225946 [(3,t225947),(7,t225948)])
theorem t220538_ok : checkTreeNode 11 72 15 [1,9,2,0,6,8,5,0,3,4] [] [] t220538 = true := by
  dsimp only [t220538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225946_ok,t225947_ok,t225948_ok]
  decide +kernel
def t220537 : CertTree := (.branch false t225943 [(4,t225944),(7,t225945)])
theorem t220537_ok : checkTreeNode 11 72 15 [1,10,2,6,0,9,5,0,3,4] [] [] t220537 = true := by
  dsimp only [t220537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225943_ok,t225944_ok,t225945_ok]
  decide +kernel
def t220536 : CertTree := (.branch false t225940 [(4,t225941),(7,t225942)])
theorem t220536_ok : checkTreeNode 11 72 15 [1,10,2,6,0,5,9,0,3,4] [] [] t220536 = true := by
  dsimp only [t220536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225940_ok,t225941_ok,t225942_ok]
  decide +kernel
def t220535 : CertTree := (.branch false t225937 [(3,t225938),(7,t225939)])
theorem t220535_ok : checkTreeNode 11 72 15 [1,9,2,0,5,8,6,0,3,4] [] [] t220535 = true := by
  dsimp only [t220535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225937_ok,t225938_ok,t225939_ok]
  decide +kernel
def t220534 : CertTree := (.conflictDup 2 4 7 9)
theorem t220534_ok : checkTreeNode 11 72 15 [1,8,2,14,5,12,6,13,3,4] [] [] t220534 = true := by
  decide +kernel
def t220533 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t220533_ok : checkTreeNode 11 72 15 [1,8,2,0,5,12,6,13,3,4] [14] [] t220533 = true := by
  decide +kernel
def t220532 : CertTree := (.advance 2 5 t225936)
theorem t220532_ok : checkTreeNode 11 72 15 [1,0,2,8,5,6,14,9,3,4] [] [] t220532 = true := by
  dsimp only [t220532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225936_ok]
  decide +kernel
def t220531 : CertTree := (.conflictDup 1 3 7 10)
theorem t220531_ok : checkTreeNode 11 72 15 [1,14,2,8,5,6,0,9,3,4] [] [] t220531 = true := by
  decide +kernel
def t220530 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220530_ok : checkTreeNode 11 72 15 [1,0,2,8,5,6,0,9,3,4] [14] [] t220530 = true := by
  decide +kernel
def t220529 : CertTree := (.conflictDup 4 6 6 8)
theorem t220529_ok : checkTreeNode 11 72 15 [1,0,2,6,5,14,10,9,3,4] [] [] t220529 = true := by
  decide +kernel
def t220528 : CertTree := (.conflictDup 1 3 7 10)
theorem t220528_ok : checkTreeNode 11 72 15 [1,14,2,6,5,0,10,9,3,4] [] [] t220528 = true := by
  decide +kernel
def t220527 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t220527_ok : checkTreeNode 11 72 15 [1,0,2,6,5,0,10,9,3,4] [14] [] t220527 = true := by
  decide +kernel
def t220526 : CertTree := (.conflictDup 2 6 6 8)
theorem t220526_ok : checkTreeNode 11 72 15 [1,0,2,6,5,10,14,9,3,4] [] [] t220526 = true := by
  decide +kernel
def t220525 : CertTree := (.conflictDup 1 3 7 10)
theorem t220525_ok : checkTreeNode 11 72 15 [1,14,2,6,5,10,0,9,3,4] [] [] t220525 = true := by
  decide +kernel
def t220524 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220524_ok : checkTreeNode 11 72 15 [1,0,2,6,5,10,0,9,3,4] [14] [] t220524 = true := by
  decide +kernel
def t208167 : CertTree := (.advance 4 6 t220538)
theorem t208167_ok : checkTreeNode 11 72 14 [1,9,2,0,6,8,5,0,3,4] [] [] t208167 = true := by
  dsimp only [t208167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220538_ok]
  decide +kernel
def t208166 : CertTree := (.conflictDup 4 6 7 10)
theorem t208166_ok : checkTreeNode 11 72 14 [1,8,2,0,6,13,5,12,3,4] [] [] t208166 = true := by
  decide +kernel
def t208165 : CertTree := (.conflictDup 3 5 7 10)
theorem t208165_ok : checkTreeNode 11 72 14 [1,8,2,13,6,0,5,12,3,4] [] [] t208165 = true := by
  decide +kernel
def t208164 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208164_ok : checkTreeNode 11 72 14 [1,8,2,0,6,0,5,12,3,4] [13] [] t208164 = true := by
  decide +kernel
def t208163 : CertTree := (.conflictDup 4 6 6 8)
theorem t208163_ok : checkTreeNode 11 72 14 [1,8,2,0,6,12,5,13,3,4] [] [] t208163 = true := by
  decide +kernel
def t208162 : CertTree := (.conflictDup 1 4 4 7)
theorem t208162_ok : checkTreeNode 11 72 14 [1,8,2,13,6,12,5,0,3,4] [] [] t208162 = true := by
  decide +kernel
def t208161 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t208161_ok : checkTreeNode 11 72 14 [1,8,2,0,6,12,5,0,3,4] [13] [] t208161 = true := by
  decide +kernel
def t208160 : CertTree := (.conflictDup 2 5 7 10)
theorem t208160_ok : checkTreeNode 11 72 14 [1,8,2,12,6,0,5,13,3,4] [] [] t208160 = true := by
  decide +kernel
def t208159 : CertTree := (.conflictDup 3 5 5 7)
theorem t208159_ok : checkTreeNode 11 72 14 [1,8,2,12,6,13,5,0,3,4] [] [] t208159 = true := by
  decide +kernel
def t208158 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208158_ok : checkTreeNode 11 72 14 [1,8,2,12,6,0,5,0,3,4] [13] [] t208158 = true := by
  decide +kernel
def t208157 : CertTree := (.advance 5 7 t220537)
theorem t208157_ok : checkTreeNode 11 72 14 [1,10,2,6,0,9,5,0,3,4] [] [] t208157 = true := by
  dsimp only [t208157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220537_ok]
  decide +kernel
def t208156 : CertTree := (.advance 5 7 t220536)
theorem t208156_ok : checkTreeNode 11 72 14 [1,10,2,6,0,5,9,0,3,4] [] [] t208156 = true := by
  dsimp only [t208156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220536_ok]
  decide +kernel
def t208155 : CertTree := (.advance 5 7 t220535)
theorem t208155_ok : checkTreeNode 11 72 14 [1,9,2,0,5,8,6,0,3,4] [] [] t208155 = true := by
  dsimp only [t208155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220535_ok]
  decide +kernel
def t208154 : CertTree := (.conflictDup 5 7 7 10)
theorem t208154_ok : checkTreeNode 11 72 14 [1,8,2,0,5,13,6,12,3,4] [] [] t208154 = true := by
  decide +kernel
def t208153 : CertTree := (.conflictDup 2 4 7 9)
theorem t208153_ok : checkTreeNode 11 72 14 [1,8,2,13,5,0,6,12,3,4] [] [] t208153 = true := by
  decide +kernel
def t208152 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208152_ok : checkTreeNode 11 72 14 [1,8,2,0,5,0,6,12,3,4] [13] [] t208152 = true := by
  decide +kernel
def t208151 : CertTree := (.branch false t220533 [(3,t220534)])
theorem t208151_ok : checkTreeNode 11 72 14 [1,8,2,0,5,12,6,13,3,4] [] [] t208151 = true := by
  dsimp only [t208151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220533_ok,t220534_ok]
  decide +kernel
def t208150 : CertTree := (.conflictDup 3 5 5 7)
theorem t208150_ok : checkTreeNode 11 72 14 [1,8,2,13,5,12,6,0,3,4] [] [] t208150 = true := by
  decide +kernel
def t208149 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t208149_ok : checkTreeNode 11 72 14 [1,8,2,0,5,12,6,0,3,4] [13] [] t208149 = true := by
  decide +kernel
def t208148 : CertTree := (.conflictDup 1 4 6 9)
theorem t208148_ok : checkTreeNode 11 72 14 [1,8,2,12,5,0,6,13,3,4] [] [] t208148 = true := by
  decide +kernel
def t208147 : CertTree := (.conflictDup 2 5 5 7)
theorem t208147_ok : checkTreeNode 11 72 14 [1,8,2,12,5,13,6,0,3,4] [] [] t208147 = true := by
  decide +kernel
def t208146 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208146_ok : checkTreeNode 11 72 14 [1,8,2,12,5,0,6,0,3,4] [13] [] t208146 = true := by
  decide +kernel
def t208145 : CertTree := (.branch false t220530 [(1,t220531),(6,t220532)])
theorem t208145_ok : checkTreeNode 11 72 14 [1,0,2,8,5,6,0,9,3,4] [] [] t208145 = true := by
  dsimp only [t208145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220530_ok,t220531_ok,t220532_ok]
  decide +kernel
def t208144 : CertTree := (.branch false t220527 [(1,t220528),(5,t220529)])
theorem t208144_ok : checkTreeNode 11 72 14 [1,0,2,6,5,0,10,9,3,4] [] [] t208144 = true := by
  dsimp only [t208144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220527_ok,t220528_ok,t220529_ok]
  decide +kernel
def t208143 : CertTree := (.branch false t220524 [(1,t220525),(6,t220526)])
theorem t208143_ok : checkTreeNode 11 72 14 [1,0,2,6,5,10,0,9,3,4] [] [] t208143 = true := by
  dsimp only [t208143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220524_ok,t220525_ok,t220526_ok]
  decide +kernel
def t184783 : CertTree := (.conflictDup 2 5 7 10)
theorem t184783_ok : checkTreeNode 11 72 13 [1,0,2,8,9,6,5,12,3,4] [] [] t184783 = true := by
  decide +kernel
def t184782 : CertTree := (.conflictDup 0 3 4 6)
theorem t184782_ok : checkTreeNode 11 72 13 [1,12,2,8,9,6,5,0,3,4] [] [] t184782 = true := by
  decide +kernel
def t184781 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184781_ok : checkTreeNode 11 72 13 [1,0,2,8,9,6,5,0,3,4] [12] [] t184781 = true := by
  decide +kernel
def t184780 : CertTree := (.advance 5 7 t208167)
theorem t184780_ok : checkTreeNode 11 72 13 [1,9,2,0,6,8,5,0,3,4] [] [] t184780 = true := by
  dsimp only [t184780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208167_ok]
  decide +kernel
def t184779 : CertTree := (.branch false t208164 [(3,t208165),(5,t208166)])
theorem t184779_ok : checkTreeNode 11 72 13 [1,8,2,0,6,0,5,12,3,4] [] [] t184779 = true := by
  dsimp only [t184779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208164_ok,t208165_ok,t208166_ok]
  decide +kernel
def t184778 : CertTree := (.branch false t208161 [(3,t208162),(7,t208163)])
theorem t184778_ok : checkTreeNode 11 72 13 [1,8,2,0,6,12,5,0,3,4] [] [] t184778 = true := by
  dsimp only [t184778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208161_ok,t208162_ok,t208163_ok]
  decide +kernel
def t184777 : CertTree := (.branch false t208158 [(5,t208159),(7,t208160)])
theorem t184777_ok : checkTreeNode 11 72 13 [1,8,2,12,6,0,5,0,3,4] [] [] t184777 = true := by
  dsimp only [t184777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208158_ok,t208159_ok,t208160_ok]
  decide +kernel
def t184776 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t184776_ok : checkTreeNode 11 72 13 [1,8,2,0,6,0,5,0,3,4] [12] [] t184776 = true := by
  decide +kernel
def t184775 : CertTree := (.advance 0 3 t208157)
theorem t184775_ok : checkTreeNode 11 72 13 [1,10,2,6,0,9,5,0,3,4] [] [] t184775 = true := by
  dsimp only [t184775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208157_ok]
  decide +kernel
def t184774 : CertTree := (.conflictDup 3 5 6 9)
theorem t184774_ok : checkTreeNode 11 72 13 [1,0,2,8,12,5,11,6,3,4] [] [] t184774 = true := by
  decide +kernel
def t184773 : CertTree := (.conflictDup 0 2 7 10)
theorem t184773_ok : checkTreeNode 11 72 13 [1,12,2,8,0,5,11,6,3,4] [] [] t184773 = true := by
  decide +kernel
def t184772 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184772_ok : checkTreeNode 11 72 13 [1,0,2,8,0,5,11,6,3,4] [12] [] t184772 = true := by
  decide +kernel
def t184771 : CertTree := (.conflictDup 2 5 6 9)
theorem t184771_ok : checkTreeNode 11 72 13 [1,0,2,8,11,5,12,6,3,4] [] [] t184771 = true := by
  decide +kernel
def t184770 : CertTree := (.conflictDup 0 2 7 10)
theorem t184770_ok : checkTreeNode 11 72 13 [1,12,2,8,11,5,0,6,3,4] [] [] t184770 = true := by
  decide +kernel
def t184769 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t184769_ok : checkTreeNode 11 72 13 [1,0,2,8,11,5,0,6,3,4] [12] [] t184769 = true := by
  decide +kernel
def t184768 : CertTree := (.conflictDup 2 5 7 10)
theorem t184768_ok : checkTreeNode 11 72 13 [1,0,2,8,9,5,6,12,3,4] [] [] t184768 = true := by
  decide +kernel
def t184767 : CertTree := (.conflictDup 1 3 4 6)
theorem t184767_ok : checkTreeNode 11 72 13 [1,12,2,8,9,5,6,0,3,4] [] [] t184767 = true := by
  decide +kernel
def t184766 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184766_ok : checkTreeNode 11 72 13 [1,0,2,8,9,5,6,0,3,4] [12] [] t184766 = true := by
  decide +kernel
def t184765 : CertTree := (.advance 0 3 t208156)
theorem t184765_ok : checkTreeNode 11 72 13 [1,10,2,6,0,5,9,0,3,4] [] [] t184765 = true := by
  dsimp only [t184765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208156_ok]
  decide +kernel
def t184764 : CertTree := (.advance 4 6 t208155)
theorem t184764_ok : checkTreeNode 11 72 13 [1,9,2,0,5,8,6,0,3,4] [] [] t184764 = true := by
  dsimp only [t184764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208155_ok]
  decide +kernel
def t184763 : CertTree := (.branch false t208152 [(3,t208153),(5,t208154)])
theorem t184763_ok : checkTreeNode 11 72 13 [1,8,2,0,5,0,6,12,3,4] [] [] t184763 = true := by
  dsimp only [t184763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208152_ok,t208153_ok,t208154_ok]
  decide +kernel
def t184762 : CertTree := (.branch false t208149 [(3,t208150),(7,t208151)])
theorem t184762_ok : checkTreeNode 11 72 13 [1,8,2,0,5,12,6,0,3,4] [] [] t184762 = true := by
  dsimp only [t184762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208149_ok,t208150_ok,t208151_ok]
  decide +kernel
def t184761 : CertTree := (.branch false t208146 [(5,t208147),(7,t208148)])
theorem t184761_ok : checkTreeNode 11 72 13 [1,8,2,12,5,0,6,0,3,4] [] [] t184761 = true := by
  dsimp only [t184761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208146_ok,t208147_ok,t208148_ok]
  decide +kernel
def t184760 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t184760_ok : checkTreeNode 11 72 13 [1,8,2,0,5,0,6,0,3,4] [12] [] t184760 = true := by
  decide +kernel
def t184759 : CertTree := (.advance 3 5 t208145)
theorem t184759_ok : checkTreeNode 11 72 13 [1,0,2,8,5,6,0,9,3,4] [] [] t184759 = true := by
  dsimp only [t184759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208145_ok]
  decide +kernel
def t184758 : CertTree := (.advance 2 5 t208144)
theorem t184758_ok : checkTreeNode 11 72 13 [1,0,2,6,5,0,10,9,3,4] [] [] t184758 = true := by
  dsimp only [t184758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208144_ok]
  decide +kernel
def t184757 : CertTree := (.advance 2 5 t208143)
theorem t184757_ok : checkTreeNode 11 72 13 [1,0,2,6,5,10,0,9,3,4] [] [] t184757 = true := by
  dsimp only [t184757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208143_ok]
  decide +kernel
def t152788 : CertTree := (.branch false t184781 [(1,t184782),(7,t184783)])
theorem t152788_ok : checkTreeNode 11 72 12 [1,0,2,8,9,6,5,0,3,4] [] [] t152788 = true := by
  dsimp only [t152788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184781_ok,t184782_ok,t184783_ok]
  decide +kernel
def t152787 : CertTree := (.advance 0 3 t184780)
theorem t152787_ok : checkTreeNode 11 72 12 [1,9,2,0,6,8,5,0,3,4] [] [] t152787 = true := by
  dsimp only [t152787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184780_ok]
  decide +kernel
def t152786 : CertTree := (.branch false t184776 [(3,t184777),(5,t184778),(7,t184779)])
theorem t152786_ok : checkTreeNode 11 72 12 [1,8,2,0,6,0,5,0,3,4] [] [] t152786 = true := by
  dsimp only [t152786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184776_ok,t184777_ok,t184778_ok,t184779_ok]
  decide +kernel
def t152785 : CertTree := (.conflictDup 4 6 6 10)
theorem t152785_ok : checkTreeNode 11 72 12 [1,0,2,6,11,10,5,9,3,4] [] [] t152785 = true := by
  decide +kernel
def t152784 : CertTree := (.conflictDup 0 2 7 9)
theorem t152784_ok : checkTreeNode 11 72 12 [1,11,2,6,0,10,5,9,3,4] [] [] t152784 = true := by
  decide +kernel
def t152783 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152783_ok : checkTreeNode 11 72 12 [1,0,2,6,0,10,5,9,3,4] [11] [] t152783 = true := by
  decide +kernel
def t152782 : CertTree := (.conflictDup 3 5 7 10)
theorem t152782_ok : checkTreeNode 11 72 12 [1,0,2,6,11,9,5,10,3,4] [] [] t152782 = true := by
  decide +kernel
def t152781 : CertTree := (.conflictDup 1 3 7 9)
theorem t152781_ok : checkTreeNode 11 72 12 [1,11,2,6,0,9,5,10,3,4] [] [] t152781 = true := by
  decide +kernel
def t152780 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152780_ok : checkTreeNode 11 72 12 [1,0,2,6,0,9,5,10,3,4] [11] [] t152780 = true := by
  decide +kernel
def t152779 : CertTree := (.conflictDup 2 5 7 10)
theorem t152779_ok : checkTreeNode 11 72 12 [1,0,2,6,10,9,5,11,3,4] [] [] t152779 = true := by
  decide +kernel
def t152778 : CertTree := (.conflictDup 0 3 5 7)
theorem t152778_ok : checkTreeNode 11 72 12 [1,11,2,6,10,9,5,0,3,4] [] [] t152778 = true := by
  decide +kernel
def t152777 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t152777_ok : checkTreeNode 11 72 12 [1,0,2,6,10,9,5,0,3,4] [11] [] t152777 = true := by
  decide +kernel
def t152776 : CertTree := (.advance 1 3 t184775)
theorem t152776_ok : checkTreeNode 11 72 12 [1,10,2,6,0,9,5,0,3,4] [] [] t152776 = true := by
  dsimp only [t152776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184775_ok]
  decide +kernel
def t152775 : CertTree := (.branch false t184772 [(1,t184773),(4,t184774)])
theorem t152775_ok : checkTreeNode 11 72 12 [1,0,2,8,0,5,11,6,3,4] [] [] t152775 = true := by
  dsimp only [t152775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184772_ok,t184773_ok,t184774_ok]
  decide +kernel
def t152774 : CertTree := (.branch false t184769 [(1,t184770),(6,t184771)])
theorem t152774_ok : checkTreeNode 11 72 12 [1,0,2,8,11,5,0,6,3,4] [] [] t152774 = true := by
  dsimp only [t152774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184769_ok,t184770_ok,t184771_ok]
  decide +kernel
def t152773 : CertTree := (.conflictDup 1 3 7 10)
theorem t152773_ok : checkTreeNode 11 72 12 [1,11,2,8,0,5,0,6,3,4] [] [] t152773 = true := by
  decide +kernel
def t152772 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t152772_ok : checkTreeNode 11 72 12 [1,0,2,8,0,5,0,6,3,4] [11] [] t152772 = true := by
  decide +kernel
def t152771 : CertTree := (.branch false t184766 [(1,t184767),(7,t184768)])
theorem t152771_ok : checkTreeNode 11 72 12 [1,0,2,8,9,5,6,0,3,4] [] [] t152771 = true := by
  dsimp only [t152771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184766_ok,t184767_ok,t184768_ok]
  decide +kernel
def t152770 : CertTree := (.conflictDup 4 6 7 10)
theorem t152770_ok : checkTreeNode 11 72 12 [1,0,2,6,11,5,10,9,3,4] [] [] t152770 = true := by
  decide +kernel
def t152769 : CertTree := (.conflictDup 0 2 7 9)
theorem t152769_ok : checkTreeNode 11 72 12 [1,11,2,6,0,5,10,9,3,4] [] [] t152769 = true := by
  decide +kernel
def t152768 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152768_ok : checkTreeNode 11 72 12 [1,0,2,6,0,5,10,9,3,4] [11] [] t152768 = true := by
  decide +kernel
def t152767 : CertTree := (.conflictDup 3 5 7 10)
theorem t152767_ok : checkTreeNode 11 72 12 [1,0,2,6,11,5,9,10,3,4] [] [] t152767 = true := by
  decide +kernel
def t152766 : CertTree := (.conflictDup 1 3 7 9)
theorem t152766_ok : checkTreeNode 11 72 12 [1,11,2,6,0,5,9,10,3,4] [] [] t152766 = true := by
  decide +kernel
def t152765 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152765_ok : checkTreeNode 11 72 12 [1,0,2,6,0,5,9,10,3,4] [11] [] t152765 = true := by
  decide +kernel
def t152764 : CertTree := (.conflictDup 2 5 7 10)
theorem t152764_ok : checkTreeNode 11 72 12 [1,0,2,6,10,5,9,11,3,4] [] [] t152764 = true := by
  decide +kernel
def t152763 : CertTree := (.conflictDup 0 3 5 7)
theorem t152763_ok : checkTreeNode 11 72 12 [1,11,2,6,10,5,9,0,3,4] [] [] t152763 = true := by
  decide +kernel
def t152762 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t152762_ok : checkTreeNode 11 72 12 [1,0,2,6,10,5,9,0,3,4] [11] [] t152762 = true := by
  decide +kernel
def t152761 : CertTree := (.advance 1 3 t184765)
theorem t152761_ok : checkTreeNode 11 72 12 [1,10,2,6,0,5,9,0,3,4] [] [] t152761 = true := by
  dsimp only [t152761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184765_ok]
  decide +kernel
def t152760 : CertTree := (.advance 0 3 t184764)
theorem t152760_ok : checkTreeNode 11 72 12 [1,9,2,0,5,8,6,0,3,4] [] [] t152760 = true := by
  dsimp only [t152760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184764_ok]
  decide +kernel
def t152759 : CertTree := (.branch false t184760 [(3,t184761),(5,t184762),(7,t184763)])
theorem t152759_ok : checkTreeNode 11 72 12 [1,8,2,0,5,0,6,0,3,4] [] [] t152759 = true := by
  dsimp only [t152759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184760_ok,t184761_ok,t184762_ok,t184763_ok]
  decide +kernel
def t152758 : CertTree := (.advance 7 9 t184759)
theorem t152758_ok : checkTreeNode 11 72 12 [1,0,2,8,5,6,0,9,3,4] [] [] t152758 = true := by
  dsimp only [t152758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184759_ok]
  decide +kernel
def t152757 : CertTree := (.advance 7 9 t184758)
theorem t152757_ok : checkTreeNode 11 72 12 [1,0,2,6,5,0,10,9,3,4] [] [] t152757 = true := by
  dsimp only [t152757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184758_ok]
  decide +kernel
def t152756 : CertTree := (.advance 7 9 t184757)
theorem t152756_ok : checkTreeNode 11 72 12 [1,0,2,6,5,10,0,9,3,4] [] [] t152756 = true := by
  dsimp only [t152756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184757_ok]
  decide +kernel
def t114716 : CertTree := (.advance 5 7 t152788)
theorem t114716_ok : checkTreeNode 11 72 11 [1,0,2,8,9,6,5,0,3,4] [] [] t114716 = true := by
  dsimp only [t114716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152788_ok]
  decide +kernel
def t114715 : CertTree := (.conflictDup 2 5 7 10)
theorem t114715_ok : checkTreeNode 11 72 11 [1,0,2,9,6,8,5,10,3,4] [] [] t114715 = true := by
  decide +kernel
def t114714 : CertTree := (.conflictDup 0 3 5 7)
theorem t114714_ok : checkTreeNode 11 72 11 [1,10,2,9,6,8,5,0,3,4] [] [] t114714 = true := by
  decide +kernel
def t114713 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t114713_ok : checkTreeNode 11 72 11 [1,0,2,9,6,8,5,0,3,4] [10] [] t114713 = true := by
  decide +kernel
def t114712 : CertTree := (.advance 1 3 t152787)
theorem t114712_ok : checkTreeNode 11 72 11 [1,9,2,0,6,8,5,0,3,4] [] [] t114712 = true := by
  dsimp only [t114712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152787_ok]
  decide +kernel
def t114711 : CertTree := (.advance 0 3 t152786)
theorem t114711_ok : checkTreeNode 11 72 11 [1,8,2,0,6,0,5,0,3,4] [] [] t114711 = true := by
  dsimp only [t114711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152786_ok]
  decide +kernel
def t114710 : CertTree := (.branch false t152783 [(1,t152784),(4,t152785)])
theorem t114710_ok : checkTreeNode 11 72 11 [1,0,2,6,0,10,5,9,3,4] [] [] t114710 = true := by
  dsimp only [t114710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152783_ok,t152784_ok,t152785_ok]
  decide +kernel
def t114709 : CertTree := (.conflictDup 3 5 7 10)
theorem t114709_ok : checkTreeNode 11 72 11 [1,0,2,6,10,0,5,9,3,4] [] [] t114709 = true := by
  decide +kernel
def t114708 : CertTree := (.conflictDup 1 3 7 9)
theorem t114708_ok : checkTreeNode 11 72 11 [1,10,2,6,0,0,5,9,3,4] [] [] t114708 = true := by
  decide +kernel
def t114707 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t114707_ok : checkTreeNode 11 72 11 [1,0,2,6,0,0,5,9,3,4] [10] [] t114707 = true := by
  decide +kernel
def t114706 : CertTree := (.branch false t152780 [(1,t152781),(4,t152782)])
theorem t114706_ok : checkTreeNode 11 72 11 [1,0,2,6,0,9,5,10,3,4] [] [] t114706 = true := by
  dsimp only [t114706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152780_ok,t152781_ok,t152782_ok]
  decide +kernel
def t114705 : CertTree := (.branch false t152777 [(1,t152778),(7,t152779)])
theorem t114705_ok : checkTreeNode 11 72 11 [1,0,2,6,10,9,5,0,3,4] [] [] t114705 = true := by
  dsimp only [t114705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152777_ok,t152778_ok,t152779_ok]
  decide +kernel
def t114704 : CertTree := (.advance 0 2 t152776)
theorem t114704_ok : checkTreeNode 11 72 11 [1,10,2,6,0,9,5,0,3,4] [] [] t114704 = true := by
  dsimp only [t114704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152776_ok]
  decide +kernel
def t114703 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114703_ok : checkTreeNode 11 72 11 [1,0,2,6,0,9,5,0,3,4] [10] [] t114703 = true := by
  decide +kernel
def t114702 : CertTree := (.conflictDup 2 5 7 10)
theorem t114702_ok : checkTreeNode 11 72 11 [1,0,2,6,9,0,5,10,3,4] [] [] t114702 = true := by
  decide +kernel
def t114701 : CertTree := (.conflictDup 3 5 5 7)
theorem t114701_ok : checkTreeNode 11 72 11 [1,0,2,6,9,10,5,0,3,4] [] [] t114701 = true := by
  decide +kernel
def t114700 : CertTree := (.dual 10000 [(3333,p 0x4c841c398c),(3334,p 0x318c)] [])
theorem t114700_ok : checkTreeNode 11 72 11 [1,10,2,6,9,0,5,0,3,4] [] [] t114700 = true := by
  decide +kernel
def t114699 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114699_ok : checkTreeNode 11 72 11 [1,0,2,6,9,0,5,0,3,4] [10] [] t114699 = true := by
  decide +kernel
def t114698 : CertTree := (.branch false t152772 [(1,t152773),(4,t152774),(6,t152775)])
theorem t114698_ok : checkTreeNode 11 72 11 [1,0,2,8,0,5,0,6,3,4] [] [] t114698 = true := by
  dsimp only [t114698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152772_ok,t152773_ok,t152774_ok,t152775_ok]
  decide +kernel
def t114697 : CertTree := (.advance 5 7 t152771)
theorem t114697_ok : checkTreeNode 11 72 11 [1,0,2,8,9,5,6,0,3,4] [] [] t114697 = true := by
  dsimp only [t114697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152771_ok]
  decide +kernel
def t114696 : CertTree := (.conflictDup 3 5 7 10)
theorem t114696_ok : checkTreeNode 11 72 11 [1,0,2,10,6,5,8,9,3,4] [] [] t114696 = true := by
  decide +kernel
def t114695 : CertTree := (.conflictDup 1 3 7 9)
theorem t114695_ok : checkTreeNode 11 72 11 [1,10,2,0,6,5,8,9,3,4] [] [] t114695 = true := by
  decide +kernel
def t114694 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t114694_ok : checkTreeNode 11 72 11 [1,0,2,0,6,5,8,9,3,4] [10] [] t114694 = true := by
  decide +kernel
def t114693 : CertTree := (.branch false t152768 [(1,t152769),(4,t152770)])
theorem t114693_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,10,9,3,4] [] [] t114693 = true := by
  dsimp only [t114693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152768_ok,t152769_ok,t152770_ok]
  decide +kernel
def t114692 : CertTree := (.conflictDup 3 5 7 10)
theorem t114692_ok : checkTreeNode 11 72 11 [1,0,2,6,10,5,0,9,3,4] [] [] t114692 = true := by
  decide +kernel
def t114691 : CertTree := (.conflictDup 1 3 7 9)
theorem t114691_ok : checkTreeNode 11 72 11 [1,10,2,6,0,5,0,9,3,4] [] [] t114691 = true := by
  decide +kernel
def t114690 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114690_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,0,9,3,4] [10] [] t114690 = true := by
  decide +kernel
def t114689 : CertTree := (.branch false t152765 [(1,t152766),(4,t152767)])
theorem t114689_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,9,10,3,4] [] [] t114689 = true := by
  dsimp only [t114689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152765_ok,t152766_ok,t152767_ok]
  decide +kernel
def t114688 : CertTree := (.branch false t152762 [(1,t152763),(7,t152764)])
theorem t114688_ok : checkTreeNode 11 72 11 [1,0,2,6,10,5,9,0,3,4] [] [] t114688 = true := by
  dsimp only [t114688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152762_ok,t152763_ok,t152764_ok]
  decide +kernel
def t114687 : CertTree := (.advance 0 2 t152761)
theorem t114687_ok : checkTreeNode 11 72 11 [1,10,2,6,0,5,9,0,3,4] [] [] t114687 = true := by
  dsimp only [t114687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152761_ok]
  decide +kernel
def t114686 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114686_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,9,0,3,4] [10] [] t114686 = true := by
  decide +kernel
def t114685 : CertTree := (.conflictDup 2 5 7 10)
theorem t114685_ok : checkTreeNode 11 72 11 [1,0,2,6,9,5,0,10,3,4] [] [] t114685 = true := by
  decide +kernel
def t114684 : CertTree := (.conflictDup 3 5 5 7)
theorem t114684_ok : checkTreeNode 11 72 11 [1,0,2,6,9,5,10,0,3,4] [] [] t114684 = true := by
  decide +kernel
def t114683 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t114683_ok : checkTreeNode 11 72 11 [1,10,2,6,9,5,0,0,3,4] [] [] t114683 = true := by
  decide +kernel
def t114682 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t114682_ok : checkTreeNode 11 72 11 [1,0,2,6,9,5,0,0,3,4] [10] [] t114682 = true := by
  decide +kernel
def t114681 : CertTree := (.advance 1 3 t152760)
theorem t114681_ok : checkTreeNode 11 72 11 [1,9,2,0,5,8,6,0,3,4] [] [] t114681 = true := by
  dsimp only [t114681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152760_ok]
  decide +kernel
def t114680 : CertTree := (.advance 0 3 t152759)
theorem t114680_ok : checkTreeNode 11 72 11 [1,8,2,0,5,0,6,0,3,4] [] [] t114680 = true := by
  dsimp only [t114680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152759_ok]
  decide +kernel
def t114679 : CertTree := (.conflictDup 2 4 7 9)
theorem t114679_ok : checkTreeNode 11 72 11 [1,0,2,10,5,6,8,9,3,4] [] [] t114679 = true := by
  decide +kernel
def t114678 : CertTree := (.conflictDup 1 3 7 9)
theorem t114678_ok : checkTreeNode 11 72 11 [1,10,2,0,5,6,8,9,3,4] [] [] t114678 = true := by
  decide +kernel
def t114677 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t114677_ok : checkTreeNode 11 72 11 [1,0,2,0,5,6,8,9,3,4] [10] [] t114677 = true := by
  decide +kernel
def t114676 : CertTree := (.advance 4 6 t152758)
theorem t114676_ok : checkTreeNode 11 72 11 [1,0,2,8,5,6,0,9,3,4] [] [] t114676 = true := by
  dsimp only [t114676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152758_ok]
  decide +kernel
def t114675 : CertTree := (.advance 3 5 t152757)
theorem t114675_ok : checkTreeNode 11 72 11 [1,0,2,6,5,0,10,9,3,4] [] [] t114675 = true := by
  dsimp only [t114675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152757_ok]
  decide +kernel
def t114674 : CertTree := (.advance 3 5 t152756)
theorem t114674_ok : checkTreeNode 11 72 11 [1,0,2,6,5,10,0,9,3,4] [] [] t114674 = true := by
  dsimp only [t114674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152756_ok]
  decide +kernel
def t114673 : CertTree := (.conflictDup 1 3 7 9)
theorem t114673_ok : checkTreeNode 11 72 11 [1,10,2,6,5,0,0,9,3,4] [] [] t114673 = true := by
  decide +kernel
def t114672 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t114672_ok : checkTreeNode 11 72 11 [1,0,2,6,5,0,0,9,3,4] [10] [] t114672 = true := by
  decide +kernel
def t114671 : CertTree := (.conflictDup 2 5 7 9)
theorem t114671_ok : checkTreeNode 11 72 11 [1,0,2,6,5,0,9,10,3,4] [] [] t114671 = true := by
  decide +kernel
def t114670 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t114670_ok : checkTreeNode 11 72 11 [1,0,2,6,5,10,9,0,3,4] [] [] t114670 = true := by
  decide +kernel
def t114669 : CertTree := (.conflictDup 0 2 3 5)
theorem t114669_ok : checkTreeNode 11 72 11 [1,10,2,6,5,0,9,0,3,4] [] [] t114669 = true := by
  decide +kernel
def t114668 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114668_ok : checkTreeNode 11 72 11 [1,0,2,6,5,0,9,0,3,4] [10] [] t114668 = true := by
  decide +kernel
def t114667 : CertTree := (.conflictDup 2 5 7 9)
theorem t114667_ok : checkTreeNode 11 72 11 [1,0,2,6,5,9,0,10,3,4] [] [] t114667 = true := by
  decide +kernel
def t114666 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t114666_ok : checkTreeNode 11 72 11 [1,0,2,6,5,9,10,0,3,4] [] [] t114666 = true := by
  decide +kernel
def t114665 : CertTree := (.conflictDup 0 2 3 5)
theorem t114665_ok : checkTreeNode 11 72 11 [1,10,2,6,5,9,0,0,3,4] [] [] t114665 = true := by
  decide +kernel
def t114664 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t114664_ok : checkTreeNode 11 72 11 [1,0,2,6,5,9,0,0,3,4] [10] [] t114664 = true := by
  decide +kernel
def t75946 : CertTree := (.conflictDup 4 6 6 8)
theorem t75946_ok : checkTreeNode 11 72 10 [1,0,2,0,8,6,5,9,3,4] [] [] t75946 = true := by
  decide +kernel
def t75945 : CertTree := (.conflictDup 2 4 5 7)
theorem t75945_ok : checkTreeNode 11 72 10 [1,0,2,9,8,6,5,0,3,4] [] [] t75945 = true := by
  decide +kernel
def t75944 : CertTree := (.conflictDup 1 3 5 7)
theorem t75944_ok : checkTreeNode 11 72 10 [1,9,2,0,8,6,5,0,3,4] [] [] t75944 = true := by
  decide +kernel
def t75943 : CertTree := (.dual 10000 [(769,p 0x2a520e290610828f1883162882),(385,p 0xa94838b14830e1882)] [])
theorem t75943_ok : checkTreeNode 11 72 10 [1,0,2,0,8,6,5,0,3,4] [9] [] t75943 = true := by
  decide +kernel
def t75942 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75942_ok : checkTreeNode 11 72 10 [1,0,2,8,0,6,5,9,3,4] [] [] t75942 = true := by
  decide +kernel
def t75941 : CertTree := (.advance 2 4 t114716)
theorem t75941_ok : checkTreeNode 11 72 10 [1,0,2,8,9,6,5,0,3,4] [] [] t75941 = true := by
  dsimp only [t75941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114716_ok]
  decide +kernel
def t75940 : CertTree := (.conflictDup 1 3 5 7)
theorem t75940_ok : checkTreeNode 11 72 10 [1,9,2,8,0,6,5,0,3,4] [] [] t75940 = true := by
  decide +kernel
def t75939 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75939_ok : checkTreeNode 11 72 10 [1,0,2,8,0,6,5,0,3,4] [9] [] t75939 = true := by
  decide +kernel
def t75938 : CertTree := (.conflictDup 4 6 6 8)
theorem t75938_ok : checkTreeNode 11 72 10 [1,0,2,0,6,8,5,9,3,4] [] [] t75938 = true := by
  decide +kernel
def t75937 : CertTree := (.branch false t114713 [(1,t114714),(7,t114715)])
theorem t75937_ok : checkTreeNode 11 72 10 [1,0,2,9,6,8,5,0,3,4] [] [] t75937 = true := by
  dsimp only [t75937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114713_ok,t114714_ok,t114715_ok]
  decide +kernel
def t75936 : CertTree := (.advance 0 2 t114712)
theorem t75936_ok : checkTreeNode 11 72 10 [1,9,2,0,6,8,5,0,3,4] [] [] t75936 = true := by
  dsimp only [t75936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114712_ok]
  decide +kernel
def t75935 : CertTree := (.dual 10000 [(769,p 0x2a520e290610828f1883162882),(385,p 0xa94838b14830e1882)] [])
theorem t75935_ok : checkTreeNode 11 72 10 [1,0,2,0,6,8,5,0,3,4] [9] [] t75935 = true := by
  decide +kernel
def t75934 : CertTree := (.conflictDup 2 5 7 10)
theorem t75934_ok : checkTreeNode 11 72 10 [1,0,2,8,6,0,5,9,3,4] [] [] t75934 = true := by
  decide +kernel
def t75933 : CertTree := (.conflictDup 3 5 5 7)
theorem t75933_ok : checkTreeNode 11 72 10 [1,0,2,8,6,9,5,0,3,4] [] [] t75933 = true := by
  decide +kernel
def t75932 : CertTree := (.conflictDup 0 2 2 4)
theorem t75932_ok : checkTreeNode 11 72 10 [1,9,2,8,6,0,5,0,3,4] [] [] t75932 = true := by
  decide +kernel
def t75931 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t75931_ok : checkTreeNode 11 72 10 [1,0,2,8,6,0,5,0,3,4] [9] [] t75931 = true := by
  decide +kernel
def t75930 : CertTree := (.advance 1 3 t114711)
theorem t75930_ok : checkTreeNode 11 72 10 [1,8,2,0,6,0,5,0,3,4] [] [] t75930 = true := by
  dsimp only [t75930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114711_ok]
  decide +kernel
def t75929 : CertTree := (.branch false t114707 [(1,t114708),(4,t114709),(5,t114710)])
theorem t75929_ok : checkTreeNode 11 72 10 [1,0,2,6,0,0,5,9,3,4] [] [] t75929 = true := by
  dsimp only [t75929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114707_ok,t114708_ok,t114709_ok,t114710_ok]
  decide +kernel
def t75928 : CertTree := (.branch false t114703 [(1,t114704),(4,t114705),(7,t114706)])
theorem t75928_ok : checkTreeNode 11 72 10 [1,0,2,6,0,9,5,0,3,4] [] [] t75928 = true := by
  dsimp only [t75928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114703_ok,t114704_ok,t114705_ok,t114706_ok]
  decide +kernel
def t75927 : CertTree := (.branch false t114699 [(1,t114700),(5,t114701),(7,t114702)])
theorem t75927_ok : checkTreeNode 11 72 10 [1,0,2,6,9,0,5,0,3,4] [] [] t75927 = true := by
  dsimp only [t75927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114699_ok,t114700_ok,t114701_ok,t114702_ok]
  decide +kernel
def t75926 : CertTree := (.dual 5 [(1,p 0x990838f2c52902946),(1,p 0x44841c7962948),(1,p 0x318c)] [])
theorem t75926_ok : checkTreeNode 11 72 10 [1,9,2,6,0,0,5,0,3,4] [] [] t75926 = true := by
  decide +kernel
def t75925 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t75925_ok : checkTreeNode 11 72 10 [1,0,2,6,0,0,5,0,3,4] [9] [] t75925 = true := by
  decide +kernel
def t75924 : CertTree := (.advance 2 4 t114698)
theorem t75924_ok : checkTreeNode 11 72 10 [1,0,2,8,0,5,0,6,3,4] [] [] t75924 = true := by
  dsimp only [t75924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114698_ok]
  decide +kernel
def t75923 : CertTree := (.dual 8 [(2,p 0xb14830e1882)] [])
theorem t75923_ok : checkTreeNode 11 72 10 [1,0,2,0,8,5,6,9,3,4] [] [] t75923 = true := by
  decide +kernel
def t75922 : CertTree := (.conflictDup 2 4 5 7)
theorem t75922_ok : checkTreeNode 11 72 10 [1,0,2,9,8,5,6,0,3,4] [] [] t75922 = true := by
  decide +kernel
def t75921 : CertTree := (.conflictDup 1 3 5 7)
theorem t75921_ok : checkTreeNode 11 72 10 [1,9,2,0,8,5,6,0,3,4] [] [] t75921 = true := by
  decide +kernel
def t75920 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t75920_ok : checkTreeNode 11 72 10 [1,0,2,0,8,5,6,0,3,4] [9] [] t75920 = true := by
  decide +kernel
def t75919 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75919_ok : checkTreeNode 11 72 10 [1,0,2,8,0,5,6,9,3,4] [] [] t75919 = true := by
  decide +kernel
def t75918 : CertTree := (.advance 2 4 t114697)
theorem t75918_ok : checkTreeNode 11 72 10 [1,0,2,8,9,5,6,0,3,4] [] [] t75918 = true := by
  dsimp only [t75918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114697_ok]
  decide +kernel
def t75917 : CertTree := (.conflictDup 1 3 5 7)
theorem t75917_ok : checkTreeNode 11 72 10 [1,9,2,8,0,5,6,0,3,4] [] [] t75917 = true := by
  decide +kernel
def t75916 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75916_ok : checkTreeNode 11 72 10 [1,0,2,8,0,5,6,0,3,4] [9] [] t75916 = true := by
  decide +kernel
def t75915 : CertTree := (.branch false t114694 [(1,t114695),(3,t114696)])
theorem t75915_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,8,9,3,4] [] [] t75915 = true := by
  dsimp only [t75915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114694_ok,t114695_ok,t114696_ok]
  decide +kernel
def t75914 : CertTree := (.conflictDup 2 4 4 6)
theorem t75914_ok : checkTreeNode 11 72 10 [1,0,2,9,6,5,8,0,3,4] [] [] t75914 = true := by
  decide +kernel
def t75913 : CertTree := (.conflictDup 1 3 4 6)
theorem t75913_ok : checkTreeNode 11 72 10 [1,9,2,0,6,5,8,0,3,4] [] [] t75913 = true := by
  decide +kernel
def t75912 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t75912_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,8,0,3,4] [9] [] t75912 = true := by
  decide +kernel
def t75911 : CertTree := (.conflictDup 2 5 7 10)
theorem t75911_ok : checkTreeNode 11 72 10 [1,0,2,8,6,5,0,9,3,4] [] [] t75911 = true := by
  decide +kernel
def t75910 : CertTree := (.conflictDup 3 5 5 7)
theorem t75910_ok : checkTreeNode 11 72 10 [1,0,2,8,6,5,9,0,3,4] [] [] t75910 = true := by
  decide +kernel
def t75909 : CertTree := (.conflictDup 1 3 4 6)
theorem t75909_ok : checkTreeNode 11 72 10 [1,9,2,8,6,5,0,0,3,4] [] [] t75909 = true := by
  decide +kernel
def t75908 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t75908_ok : checkTreeNode 11 72 10 [1,0,2,8,6,5,0,0,3,4] [9] [] t75908 = true := by
  decide +kernel
def t75907 : CertTree := (.branch false t114690 [(1,t114691),(4,t114692),(6,t114693)])
theorem t75907_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,0,9,3,4] [] [] t75907 = true := by
  dsimp only [t75907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114690_ok,t114691_ok,t114692_ok,t114693_ok]
  decide +kernel
def t75906 : CertTree := (.branch false t114686 [(1,t114687),(4,t114688),(7,t114689)])
theorem t75906_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,9,0,3,4] [] [] t75906 = true := by
  dsimp only [t75906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114686_ok,t114687_ok,t114688_ok,t114689_ok]
  decide +kernel
def t75905 : CertTree := (.branch false t114682 [(1,t114683),(6,t114684),(7,t114685)])
theorem t75905_ok : checkTreeNode 11 72 10 [1,0,2,6,9,5,0,0,3,4] [] [] t75905 = true := by
  dsimp only [t75905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114682_ok,t114683_ok,t114684_ok,t114685_ok]
  decide +kernel
def t75904 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t75904_ok : checkTreeNode 11 72 10 [1,9,2,6,0,5,0,0,3,4] [] [] t75904 = true := by
  decide +kernel
def t75903 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75903_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,0,0,3,4] [9] [] t75903 = true := by
  decide +kernel
def t75902 : CertTree := (.dual 8 [(2,p 0xb14830e1882)] [])
theorem t75902_ok : checkTreeNode 11 72 10 [1,0,2,0,5,8,6,9,3,4] [] [] t75902 = true := by
  decide +kernel
def t75901 : CertTree := (.conflictDup 3 5 5 7)
theorem t75901_ok : checkTreeNode 11 72 10 [1,0,2,9,5,8,6,0,3,4] [] [] t75901 = true := by
  decide +kernel
def t75900 : CertTree := (.advance 0 2 t114681)
theorem t75900_ok : checkTreeNode 11 72 10 [1,9,2,0,5,8,6,0,3,4] [] [] t75900 = true := by
  dsimp only [t75900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114681_ok]
  decide +kernel
def t75899 : CertTree := (.dual 10000 [(769,p 0x2a520e290610828f1883162882),(385,p 0xa94838b14830e1882)] [])
theorem t75899_ok : checkTreeNode 11 72 10 [1,0,2,0,5,8,6,0,3,4] [9] [] t75899 = true := by
  decide +kernel
def t75898 : CertTree := (.conflictDup 2 5 6 8)
theorem t75898_ok : checkTreeNode 11 72 10 [1,0,2,8,5,0,6,9,3,4] [] [] t75898 = true := by
  decide +kernel
def t75897 : CertTree := (.conflictDup 2 5 5 7)
theorem t75897_ok : checkTreeNode 11 72 10 [1,0,2,8,5,9,6,0,3,4] [] [] t75897 = true := by
  decide +kernel
def t75896 : CertTree := (.conflictDup 0 2 2 4)
theorem t75896_ok : checkTreeNode 11 72 10 [1,9,2,8,5,0,6,0,3,4] [] [] t75896 = true := by
  decide +kernel
def t75895 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t75895_ok : checkTreeNode 11 72 10 [1,0,2,8,5,0,6,0,3,4] [9] [] t75895 = true := by
  decide +kernel
def t75894 : CertTree := (.advance 1 3 t114680)
theorem t75894_ok : checkTreeNode 11 72 10 [1,8,2,0,5,0,6,0,3,4] [] [] t75894 = true := by
  dsimp only [t75894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114680_ok]
  decide +kernel
def t75893 : CertTree := (.branch false t114677 [(1,t114678),(3,t114679)])
theorem t75893_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,8,9,3,4] [] [] t75893 = true := by
  dsimp only [t75893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114677_ok,t114678_ok,t114679_ok]
  decide +kernel
def t75892 : CertTree := (.conflictDup 3 5 5 7)
theorem t75892_ok : checkTreeNode 11 72 10 [1,0,2,9,5,6,8,0,3,4] [] [] t75892 = true := by
  decide +kernel
def t75891 : CertTree := (.conflictDup 1 3 4 6)
theorem t75891_ok : checkTreeNode 11 72 10 [1,9,2,0,5,6,8,0,3,4] [] [] t75891 = true := by
  decide +kernel
def t75890 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t75890_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,8,0,3,4] [9] [] t75890 = true := by
  decide +kernel
def t75889 : CertTree := (.advance 2 4 t114676)
theorem t75889_ok : checkTreeNode 11 72 10 [1,0,2,8,5,6,0,9,3,4] [] [] t75889 = true := by
  dsimp only [t75889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114676_ok]
  decide +kernel
def t75888 : CertTree := (.conflictDup 2 5 5 7)
theorem t75888_ok : checkTreeNode 11 72 10 [1,0,2,8,5,6,9,0,3,4] [] [] t75888 = true := by
  decide +kernel
def t75887 : CertTree := (.conflictDup 1 3 4 6)
theorem t75887_ok : checkTreeNode 11 72 10 [1,9,2,8,5,6,0,0,3,4] [] [] t75887 = true := by
  decide +kernel
def t75886 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t75886_ok : checkTreeNode 11 72 10 [1,0,2,8,5,6,0,0,3,4] [9] [] t75886 = true := by
  decide +kernel
def t75885 : CertTree := (.branch false t114672 [(1,t114673),(5,t114674),(6,t114675)])
theorem t75885_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,0,9,3,4] [] [] t75885 = true := by
  dsimp only [t75885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114672_ok,t114673_ok,t114674_ok,t114675_ok]
  decide +kernel
def t75884 : CertTree := (.branch false t114668 [(1,t114669),(5,t114670),(7,t114671)])
theorem t75884_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,9,0,3,4] [] [] t75884 = true := by
  dsimp only [t75884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114668_ok,t114669_ok,t114670_ok,t114671_ok]
  decide +kernel
def t75883 : CertTree := (.branch false t114664 [(1,t114665),(6,t114666),(7,t114667)])
theorem t75883_ok : checkTreeNode 11 72 10 [1,0,2,6,5,9,0,0,3,4] [] [] t75883 = true := by
  dsimp only [t75883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114664_ok,t114665_ok,t114666_ok,t114667_ok]
  decide +kernel
def t75882 : CertTree := (.conflictDup 1 3 3 5)
theorem t75882_ok : checkTreeNode 11 72 10 [1,9,2,6,5,0,0,0,3,4] [] [] t75882 = true := by
  decide +kernel
def t75881 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t75881_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,0,0,3,4] [9] [] t75881 = true := by
  decide +kernel
def t43022 : CertTree := (.conflictDup 5 7 7 9)
theorem t43022_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,5,8,3,4] [] [] t43022 = true := by
  decide +kernel
def t43021 : CertTree := (.branch false t75943 [(1,t75944),(3,t75945),(7,t75946)])
theorem t43021_ok : checkTreeNode 11 72 9 [1,0,2,0,8,6,5,0,3,4] [] [] t43021 = true := by
  dsimp only [t43021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75943_ok,t75944_ok,t75945_ok,t75946_ok]
  decide +kernel
def t43020 : CertTree := (.branch false t75939 [(1,t75940),(4,t75941),(7,t75942)])
theorem t43020_ok : checkTreeNode 11 72 9 [1,0,2,8,0,6,5,0,3,4] [] [] t43020 = true := by
  dsimp only [t43020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75939_ok,t75940_ok,t75941_ok,t75942_ok]
  decide +kernel
def t43019 : CertTree := (.conflictDup 0 3 5 7)
theorem t43019_ok : checkTreeNode 11 72 9 [1,8,2,0,0,6,5,0,3,4] [] [] t43019 = true := by
  decide +kernel
def t43018 : CertTree := (.dual 7 [(1,p 0x54a41c420c3cd1483122082)] [])
theorem t43018_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,5,0,3,4] [8] [] t43018 = true := by
  decide +kernel
def t43017 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t43017_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,5,8,3,4] [] [] t43017 = true := by
  decide +kernel
def t43016 : CertTree := (.branch false t75935 [(1,t75936),(3,t75937),(7,t75938)])
theorem t43016_ok : checkTreeNode 11 72 9 [1,0,2,0,6,8,5,0,3,4] [] [] t43016 = true := by
  dsimp only [t43016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75935_ok,t75936_ok,t75937_ok,t75938_ok]
  decide +kernel
def t43015 : CertTree := (.branch false t75931 [(1,t75932),(5,t75933),(7,t75934)])
theorem t43015_ok : checkTreeNode 11 72 9 [1,0,2,8,6,0,5,0,3,4] [] [] t43015 = true := by
  dsimp only [t43015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75931_ok,t75932_ok,t75933_ok,t75934_ok]
  decide +kernel
def t43014 : CertTree := (.advance 0 2 t75930)
theorem t43014_ok : checkTreeNode 11 72 9 [1,8,2,0,6,0,5,0,3,4] [] [] t43014 = true := by
  dsimp only [t43014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75930_ok]
  decide +kernel
def t43013 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t43013_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,5,0,3,4] [8] [] t43013 = true := by
  decide +kernel
def t43012 : CertTree := (.branch false t75925 [(1,t75926),(4,t75927),(5,t75928),(7,t75929)])
theorem t43012_ok : checkTreeNode 11 72 9 [1,0,2,6,0,0,5,0,3,4] [] [] t43012 = true := by
  dsimp only [t43012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75925_ok,t75926_ok,t75927_ok,t75928_ok,t75929_ok]
  decide +kernel
def t43011 : CertTree := (.conflictDup 5 7 7 10)
theorem t43011_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,8,6,3,4] [] [] t43011 = true := by
  decide +kernel
def t43010 : CertTree := (.conflictDup 4 6 7 10)
theorem t43010_ok : checkTreeNode 11 72 9 [1,0,2,0,8,5,0,6,3,4] [] [] t43010 = true := by
  decide +kernel
def t43009 : CertTree := (.advance 7 9 t75924)
theorem t43009_ok : checkTreeNode 11 72 9 [1,0,2,8,0,5,0,6,3,4] [] [] t43009 = true := by
  dsimp only [t43009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75924_ok]
  decide +kernel
def t43008 : CertTree := (.conflictDup 0 2 7 9)
theorem t43008_ok : checkTreeNode 11 72 9 [1,8,2,0,0,5,0,6,3,4] [] [] t43008 = true := by
  decide +kernel
def t43007 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t43007_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,0,6,3,4] [8] [] t43007 = true := by
  decide +kernel
def t43006 : CertTree := (.conflictDup 5 7 7 9)
theorem t43006_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,6,8,3,4] [] [] t43006 = true := by
  decide +kernel
def t43005 : CertTree := (.branch false t75920 [(1,t75921),(3,t75922),(7,t75923)])
theorem t43005_ok : checkTreeNode 11 72 9 [1,0,2,0,8,5,6,0,3,4] [] [] t43005 = true := by
  dsimp only [t43005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75920_ok,t75921_ok,t75922_ok,t75923_ok]
  decide +kernel
def t43004 : CertTree := (.branch false t75916 [(1,t75917),(4,t75918),(7,t75919)])
theorem t43004_ok : checkTreeNode 11 72 9 [1,0,2,8,0,5,6,0,3,4] [] [] t43004 = true := by
  dsimp only [t43004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75916_ok,t75917_ok,t75918_ok,t75919_ok]
  decide +kernel
def t43003 : CertTree := (.conflictDup 0 3 5 7)
theorem t43003_ok : checkTreeNode 11 72 9 [1,8,2,0,0,5,6,0,3,4] [] [] t43003 = true := by
  decide +kernel
def t43002 : CertTree := (.dual 7 [(1,p 0x54a41c420c3cd1483122082)] [])
theorem t43002_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,6,0,3,4] [8] [] t43002 = true := by
  decide +kernel
def t43001 : CertTree := (.conflictDup 4 6 7 9)
theorem t43001_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,8,3,4] [] [] t43001 = true := by
  decide +kernel
def t43000 : CertTree := (.branch false t75912 [(1,t75913),(3,t75914),(7,t75915)])
theorem t43000_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,8,0,3,4] [] [] t43000 = true := by
  dsimp only [t43000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75912_ok,t75913_ok,t75914_ok,t75915_ok]
  decide +kernel
def t42999 : CertTree := (.branch false t75908 [(1,t75909),(6,t75910),(7,t75911)])
theorem t42999_ok : checkTreeNode 11 72 9 [1,0,2,8,6,5,0,0,3,4] [] [] t42999 = true := by
  dsimp only [t42999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75908_ok,t75909_ok,t75910_ok,t75911_ok]
  decide +kernel
def t42998 : CertTree := (.conflictDup 0 3 4 6)
theorem t42998_ok : checkTreeNode 11 72 9 [1,8,2,0,6,5,0,0,3,4] [] [] t42998 = true := by
  decide +kernel
def t42997 : CertTree := (.dual 10000 [(714,p 0x55528e610728f1883162882),(953,p 0xa9e39cc14840e1882),(238,p 0x39ce10840a1082)] [])
theorem t42997_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,0,3,4] [8] [] t42997 = true := by
  decide +kernel
def t42996 : CertTree := (.branch false t75903 [(1,t75904),(4,t75905),(6,t75906),(7,t75907)])
theorem t42996_ok : checkTreeNode 11 72 9 [1,0,2,6,0,5,0,0,3,4] [] [] t42996 = true := by
  dsimp only [t42996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75903_ok,t75904_ok,t75905_ok,t75906_ok,t75907_ok]
  decide +kernel
def t42995 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t42995_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,8,6,3,4] [] [] t42995 = true := by
  decide +kernel
def t42994 : CertTree := (.conflictDup 4 6 7 10)
theorem t42994_ok : checkTreeNode 11 72 9 [1,0,2,0,5,8,0,6,3,4] [] [] t42994 = true := by
  decide +kernel
def t42993 : CertTree := (.conflictDup 3 5 7 10)
theorem t42993_ok : checkTreeNode 11 72 9 [1,0,2,8,5,0,0,6,3,4] [] [] t42993 = true := by
  decide +kernel
def t42992 : CertTree := (.conflictDup 0 2 7 9)
theorem t42992_ok : checkTreeNode 11 72 9 [1,8,2,0,5,0,0,6,3,4] [] [] t42992 = true := by
  decide +kernel
def t42991 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42991_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,0,6,3,4] [8] [] t42991 = true := by
  decide +kernel
def t42990 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t42990_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,6,8,3,4] [] [] t42990 = true := by
  decide +kernel
def t42989 : CertTree := (.branch false t75899 [(1,t75900),(3,t75901),(7,t75902)])
theorem t42989_ok : checkTreeNode 11 72 9 [1,0,2,0,5,8,6,0,3,4] [] [] t42989 = true := by
  dsimp only [t42989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75899_ok,t75900_ok,t75901_ok,t75902_ok]
  decide +kernel
def t42988 : CertTree := (.branch false t75895 [(1,t75896),(5,t75897),(7,t75898)])
theorem t42988_ok : checkTreeNode 11 72 9 [1,0,2,8,5,0,6,0,3,4] [] [] t42988 = true := by
  dsimp only [t42988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75895_ok,t75896_ok,t75897_ok,t75898_ok]
  decide +kernel
def t42987 : CertTree := (.advance 0 2 t75894)
theorem t42987_ok : checkTreeNode 11 72 9 [1,8,2,0,5,0,6,0,3,4] [] [] t42987 = true := by
  dsimp only [t42987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75894_ok]
  decide +kernel
def t42986 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t42986_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,6,0,3,4] [8] [] t42986 = true := by
  decide +kernel
def t42985 : CertTree := (.conflictDup 4 6 7 9)
theorem t42985_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,8,3,4] [] [] t42985 = true := by
  decide +kernel
def t42984 : CertTree := (.branch false t75890 [(1,t75891),(3,t75892),(7,t75893)])
theorem t42984_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,8,0,3,4] [] [] t42984 = true := by
  dsimp only [t42984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75890_ok,t75891_ok,t75892_ok,t75893_ok]
  decide +kernel
def t42983 : CertTree := (.branch false t75886 [(1,t75887),(6,t75888),(7,t75889)])
theorem t42983_ok : checkTreeNode 11 72 9 [1,0,2,8,5,6,0,0,3,4] [] [] t42983 = true := by
  dsimp only [t42983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75886_ok,t75887_ok,t75888_ok,t75889_ok]
  decide +kernel
def t42982 : CertTree := (.conflictDup 0 3 4 6)
theorem t42982_ok : checkTreeNode 11 72 9 [1,8,2,0,5,6,0,0,3,4] [] [] t42982 = true := by
  decide +kernel
def t42981 : CertTree := (.dual 10000 [(714,p 0x55528e610728f1883162882),(953,p 0xa9e39cc14840e1882),(238,p 0x39ce10840a1082)] [])
theorem t42981_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,0,3,4] [8] [] t42981 = true := by
  decide +kernel
def t42980 : CertTree := (.branch false t75881 [(1,t75882),(5,t75883),(6,t75884),(7,t75885)])
theorem t42980_ok : checkTreeNode 11 72 9 [1,0,2,6,5,0,0,0,3,4] [] [] t42980 = true := by
  dsimp only [t42980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75881_ok,t75882_ok,t75883_ok,t75884_ok,t75885_ok]
  decide +kernel
def t20849 : CertTree := (.branch false t43018 [(1,t43019),(3,t43020),(4,t43021),(7,t43022)])
theorem t20849_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,5,0,3,4] [] [] t20849 = true := by
  dsimp only [t20849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43018_ok,t43019_ok,t43020_ok,t43021_ok,t43022_ok]
  decide +kernel
def t20848 : CertTree := (.branch false t43013 [(1,t43014),(3,t43015),(5,t43016),(7,t43017)])
theorem t20848_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,5,0,3,4] [] [] t20848 = true := by
  dsimp only [t20848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43013_ok,t43014_ok,t43015_ok,t43016_ok,t43017_ok]
  decide +kernel
def t20847 : CertTree := (.advance 2 4 t43012)
theorem t20847_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,5,0,3,4] [] [] t20847 = true := by
  dsimp only [t20847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43012_ok]
  decide +kernel
def t20846 : CertTree := (.branch false t43007 [(1,t43008),(3,t43009),(4,t43010),(6,t43011)])
theorem t20846_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,0,6,3,4] [] [] t20846 = true := by
  dsimp only [t20846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43007_ok,t43008_ok,t43009_ok,t43010_ok,t43011_ok]
  decide +kernel
def t20845 : CertTree := (.branch false t43002 [(1,t43003),(3,t43004),(4,t43005),(7,t43006)])
theorem t20845_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,6,0,3,4] [] [] t20845 = true := by
  dsimp only [t20845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43002_ok,t43003_ok,t43004_ok,t43005_ok,t43006_ok]
  decide +kernel
def t20844 : CertTree := (.branch false t42997 [(1,t42998),(3,t42999),(6,t43000),(7,t43001)])
theorem t20844_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,0,3,4] [] [] t20844 = true := by
  dsimp only [t20844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42997_ok,t42998_ok,t42999_ok,t43000_ok,t43001_ok]
  decide +kernel
def t20843 : CertTree := (.advance 2 4 t42996)
theorem t20843_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,0,0,3,4] [] [] t20843 = true := by
  dsimp only [t20843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42996_ok]
  decide +kernel
def t20842 : CertTree := (.branch false t42991 [(1,t42992),(3,t42993),(5,t42994),(6,t42995)])
theorem t20842_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,0,6,3,4] [] [] t20842 = true := by
  dsimp only [t20842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42991_ok,t42992_ok,t42993_ok,t42994_ok,t42995_ok]
  decide +kernel
def t20841 : CertTree := (.branch false t42986 [(1,t42987),(3,t42988),(5,t42989),(7,t42990)])
theorem t20841_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,6,0,3,4] [] [] t20841 = true := by
  dsimp only [t20841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42986_ok,t42987_ok,t42988_ok,t42989_ok,t42990_ok]
  decide +kernel
def t20840 : CertTree := (.branch false t42981 [(1,t42982),(3,t42983),(6,t42984),(7,t42985)])
theorem t20840_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,0,3,4] [] [] t20840 = true := by
  dsimp only [t20840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42981_ok,t42982_ok,t42983_ok,t42984_ok,t42985_ok]
  decide +kernel
def t20839 : CertTree := (.advance 2 4 t42980)
theorem t20839_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,0,0,3,4] [] [] t20839 = true := by
  dsimp only [t20839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42980_ok]
  decide +kernel
def t7685 : CertTree := (.dual 10002 [(192,p 0x1544b1483122082),(289,p 0x1544b14830e1882),(192,p 0x1534b14830e1882),(1539,p 0xf34b14830e1882),(192,p 0xf2c910830e1882)] [])
theorem t7685_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,5,6,3,4] [] [] t7685 = true := by
  decide +kernel
def t7684 : CertTree := (.advance 8 10 t20849)
theorem t7684_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,5,0,3,4] [] [] t7684 = true := by
  dsimp only [t7684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20849_ok]
  decide +kernel
def t7683 : CertTree := (.advance 8 10 t20848)
theorem t7683_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,5,0,3,4] [] [] t7683 = true := by
  dsimp only [t7683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20848_ok]
  decide +kernel
def t7682 : CertTree := (.advance 8 10 t20847)
theorem t7682_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,5,0,3,4] [] [] t7682 = true := by
  dsimp only [t7682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20847_ok]
  decide +kernel
def t7681 : CertTree := (.conflictDup 0 2 8 10)
theorem t7681_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,5,0,3,4] [] [] t7681 = true := by
  decide +kernel
def t7680 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t7680_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,5,0,3,4] [6] [] t7680 = true := by
  decide +kernel
def t7679 : CertTree := (.advance 8 10 t20846)
theorem t7679_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,6,3,4] [] [] t7679 = true := by
  dsimp only [t7679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20846_ok]
  decide +kernel
def t7678 : CertTree := (.advance 8 10 t20845)
theorem t7678_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,6,0,3,4] [] [] t7678 = true := by
  dsimp only [t7678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20845_ok]
  decide +kernel
def t7677 : CertTree := (.advance 8 10 t20844)
theorem t7677_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,0,0,3,4] [] [] t7677 = true := by
  dsimp only [t7677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20844_ok]
  decide +kernel
def t7676 : CertTree := (.advance 8 10 t20843)
theorem t7676_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,0,0,3,4] [] [] t7676 = true := by
  dsimp only [t7676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20843_ok]
  decide +kernel
def t7675 : CertTree := (.conflictDup 0 2 8 10)
theorem t7675_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,0,0,3,4] [] [] t7675 = true := by
  decide +kernel
def t7674 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t7674_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,0,3,4] [6] [] t7674 = true := by
  decide +kernel
def t7673 : CertTree := (.advance 8 10 t20842)
theorem t7673_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,6,3,4] [] [] t7673 = true := by
  dsimp only [t7673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20842_ok]
  decide +kernel
def t7672 : CertTree := (.advance 8 10 t20841)
theorem t7672_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,6,0,3,4] [] [] t7672 = true := by
  dsimp only [t7672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20841_ok]
  decide +kernel
def t7671 : CertTree := (.advance 8 10 t20840)
theorem t7671_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,0,0,3,4] [] [] t7671 = true := by
  dsimp only [t7671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20840_ok]
  decide +kernel
def t7670 : CertTree := (.advance 8 10 t20839)
theorem t7670_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,0,0,3,4] [] [] t7670 = true := by
  dsimp only [t7670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20839_ok]
  decide +kernel
def t7669 : CertTree := (.conflictDup 0 2 8 10)
theorem t7669_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,0,0,3,4] [] [] t7669 = true := by
  decide +kernel
def t7668 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7668_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,0,3,4] [6] [] t7668 = true := by
  decide +kernel
def t2212 : CertTree := (.branch false t7680 [(1,t7681),(3,t7682),(4,t7683),(5,t7684),(7,t7685)])
theorem t2212_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,5,0,3,4] [] [] t2212 = true := by
  dsimp only [t2212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7680_ok,t7681_ok,t7682_ok,t7683_ok,t7684_ok,t7685_ok]
  decide +kernel
def t2211 : CertTree := (.branch false t7674 [(1,t7675),(3,t7676),(4,t7677),(6,t7678),(7,t7679)])
theorem t2211_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,0,0,3,4] [] [] t2211 = true := by
  dsimp only [t2211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7674_ok,t7675_ok,t7676_ok,t7677_ok,t7678_ok,t7679_ok]
  decide +kernel
def t2210 : CertTree := (.branch false t7668 [(1,t7669),(3,t7670),(5,t7671),(6,t7672),(7,t7673)])
theorem t2210_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,0,0,3,4] [] [] t2210 = true := by
  dsimp only [t2210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7668_ok,t7669_ok,t7670_ok,t7671_ok,t7672_ok,t7673_ok]
  decide +kernel
end Pure11L72
