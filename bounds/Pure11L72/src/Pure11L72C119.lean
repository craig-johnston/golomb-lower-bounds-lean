import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228756 : CertTree := (.conflictDup 3 5 7 10)
theorem t228756_ok : checkTreeNode 11 72 17 [1,7,3,16,6,12,2,13,4,5] [] [] t228756 = true := by
  decide +kernel
def t228755 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228755_ok : checkTreeNode 11 72 17 [1,7,3,0,6,12,2,13,4,5] [16] [] t228755 = true := by
  decide +kernel
def t226308 : CertTree := (.branch false t228755 [(3,t228756)])
theorem t226308_ok : checkTreeNode 11 72 16 [1,7,3,0,6,12,2,13,4,5] [] [] t226308 = true := by
  dsimp only [t226308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228755_ok,t228756_ok]
  decide +kernel
def t226307 : CertTree := (.conflictDup 0 4 7 10)
theorem t226307_ok : checkTreeNode 11 72 16 [1,7,3,13,6,12,2,15,4,5] [] [] t226307 = true := by
  decide +kernel
def t226306 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t226306_ok : checkTreeNode 11 72 16 [1,7,3,13,6,12,2,0,4,5] [15] [] t226306 = true := by
  decide +kernel
def t226305 : CertTree := (.conflictDup 1 4 7 10)
theorem t226305_ok : checkTreeNode 11 72 16 [1,8,3,14,13,5,2,15,4,6] [] [] t226305 = true := by
  decide +kernel
def t226304 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226304_ok : checkTreeNode 11 72 16 [1,8,3,14,13,5,2,0,4,6] [15] [] t226304 = true := by
  decide +kernel
def t226303 : CertTree := (.conflictDup 0 4 7 10)
theorem t226303_ok : checkTreeNode 11 72 16 [1,8,3,13,14,5,2,15,4,6] [] [] t226303 = true := by
  decide +kernel
def t226302 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226302_ok : checkTreeNode 11 72 16 [1,8,3,13,14,5,2,0,4,6] [15] [] t226302 = true := by
  decide +kernel
def t221403 : CertTree := (.advance 6 8 t226308)
theorem t221403_ok : checkTreeNode 11 72 15 [1,7,3,0,6,12,2,13,4,5] [] [] t221403 = true := by
  dsimp only [t221403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226308_ok]
  decide +kernel
def t221402 : CertTree := (.branch false t226306 [(7,t226307)])
theorem t221402_ok : checkTreeNode 11 72 15 [1,7,3,13,6,12,2,0,4,5] [] [] t221402 = true := by
  dsimp only [t221402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226306_ok,t226307_ok]
  decide +kernel
def t221401 : CertTree := (.conflictDup 4 6 7 9)
theorem t221401_ok : checkTreeNode 11 72 15 [1,8,3,0,13,5,2,14,4,6] [] [] t221401 = true := by
  decide +kernel
def t221400 : CertTree := (.branch false t226304 [(7,t226305)])
theorem t221400_ok : checkTreeNode 11 72 15 [1,8,3,14,13,5,2,0,4,6] [] [] t221400 = true := by
  dsimp only [t221400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226304_ok,t226305_ok]
  decide +kernel
def t221399 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221399_ok : checkTreeNode 11 72 15 [1,8,3,0,13,5,2,0,4,6] [14] [] t221399 = true := by
  decide +kernel
def t221398 : CertTree := (.conflictDup 1 4 7 10)
theorem t221398_ok : checkTreeNode 11 72 15 [1,8,3,13,0,5,2,14,4,6] [] [] t221398 = true := by
  decide +kernel
def t221397 : CertTree := (.branch false t226302 [(7,t226303)])
theorem t221397_ok : checkTreeNode 11 72 15 [1,8,3,13,14,5,2,0,4,6] [] [] t221397 = true := by
  dsimp only [t221397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226302_ok,t226303_ok]
  decide +kernel
def t221396 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t221396_ok : checkTreeNode 11 72 15 [1,8,3,13,0,5,2,0,4,6] [14] [] t221396 = true := by
  decide +kernel
def t221395 : CertTree := (.conflictDup 4 7 7 9)
theorem t221395_ok : checkTreeNode 11 72 15 [1,6,3,0,5,11,2,14,4,8] [] [] t221395 = true := by
  decide +kernel
def t221394 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t221394_ok : checkTreeNode 11 72 15 [1,6,3,14,5,11,2,0,4,8] [] [] t221394 = true := by
  decide +kernel
def t221393 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t221393_ok : checkTreeNode 11 72 15 [1,6,3,0,5,11,2,0,4,8] [14] [] t221393 = true := by
  decide +kernel
def t210096 : CertTree := (.conflictDup 0 4 7 10)
theorem t210096_ok : checkTreeNode 11 72 14 [1,11,3,7,0,6,2,13,4,5] [] [] t210096 = true := by
  decide +kernel
def t210095 : CertTree := (.conflictDup 1 4 4 7)
theorem t210095_ok : checkTreeNode 11 72 14 [1,11,3,7,13,6,2,0,4,5] [] [] t210095 = true := by
  decide +kernel
def t210094 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210094_ok : checkTreeNode 11 72 14 [1,11,3,7,0,6,2,0,4,5] [13] [] t210094 = true := by
  decide +kernel
def t210093 : CertTree := (.conflictDup 4 7 7 10)
theorem t210093_ok : checkTreeNode 11 72 14 [1,7,3,0,6,13,2,12,4,5] [] [] t210093 = true := by
  decide +kernel
def t210092 : CertTree := (.conflictDup 2 4 7 9)
theorem t210092_ok : checkTreeNode 11 72 14 [1,7,3,13,6,0,2,12,4,5] [] [] t210092 = true := by
  decide +kernel
def t210091 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t210091_ok : checkTreeNode 11 72 14 [1,7,3,0,6,0,2,12,4,5] [13] [] t210091 = true := by
  decide +kernel
def t210090 : CertTree := (.advance 5 7 t221403)
theorem t210090_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,2,13,4,5] [] [] t210090 = true := by
  dsimp only [t210090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221403_ok]
  decide +kernel
def t210089 : CertTree := (.advance 5 7 t221402)
theorem t210089_ok : checkTreeNode 11 72 14 [1,7,3,13,6,12,2,0,4,5] [] [] t210089 = true := by
  dsimp only [t210089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221402_ok]
  decide +kernel
def t210088 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t210088_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,2,0,4,5] [13] [] t210088 = true := by
  decide +kernel
def t210087 : CertTree := (.conflictDup 1 4 7 10)
theorem t210087_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,2,13,4,5] [] [] t210087 = true := by
  decide +kernel
def t210086 : CertTree := (.conflictDup 2 4 5 7)
theorem t210086_ok : checkTreeNode 11 72 14 [1,7,3,12,6,13,2,0,4,5] [] [] t210086 = true := by
  decide +kernel
def t210085 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210085_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,2,0,4,5] [13] [] t210085 = true := by
  decide +kernel
def t210084 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t210084_ok : checkTreeNode 11 72 14 [1,8,3,0,0,5,2,13,4,6] [] [] t210084 = true := by
  decide +kernel
def t210083 : CertTree := (.branch false t221399 [(3,t221400),(7,t221401)])
theorem t210083_ok : checkTreeNode 11 72 14 [1,8,3,0,13,5,2,0,4,6] [] [] t210083 = true := by
  dsimp only [t210083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221399_ok,t221400_ok,t221401_ok]
  decide +kernel
def t210082 : CertTree := (.branch false t221396 [(4,t221397),(7,t221398)])
theorem t210082_ok : checkTreeNode 11 72 14 [1,8,3,13,0,5,2,0,4,6] [] [] t210082 = true := by
  dsimp only [t210082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221396_ok,t221397_ok,t221398_ok]
  decide +kernel
def t210081 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t210081_ok : checkTreeNode 11 72 14 [1,8,3,0,0,5,2,0,4,6] [13] [] t210081 = true := by
  decide +kernel
def t210080 : CertTree := (.branch false t221393 [(3,t221394),(7,t221395)])
theorem t210080_ok : checkTreeNode 11 72 14 [1,6,3,0,5,11,2,0,4,8] [] [] t210080 = true := by
  dsimp only [t210080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221393_ok,t221394_ok,t221395_ok]
  decide +kernel
def t210079 : CertTree := (.conflictDup 1 4 6 9)
theorem t210079_ok : checkTreeNode 11 72 14 [1,11,3,5,0,7,2,13,4,6] [] [] t210079 = true := by
  decide +kernel
def t210078 : CertTree := (.conflictDup 0 4 4 6)
theorem t210078_ok : checkTreeNode 11 72 14 [1,11,3,5,13,7,2,0,4,6] [] [] t210078 = true := by
  decide +kernel
def t210077 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210077_ok : checkTreeNode 11 72 14 [1,11,3,5,0,7,2,0,4,6] [13] [] t210077 = true := by
  decide +kernel
def t188131 : CertTree := (.branch false t210094 [(4,t210095),(7,t210096)])
theorem t188131_ok : checkTreeNode 11 72 13 [1,11,3,7,0,6,2,0,4,5] [] [] t188131 = true := by
  dsimp only [t188131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210094_ok,t210095_ok,t210096_ok]
  decide +kernel
def t188130 : CertTree := (.branch false t210091 [(3,t210092),(5,t210093)])
theorem t188130_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,2,12,4,5] [] [] t188130 = true := by
  dsimp only [t188130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210091_ok,t210092_ok,t210093_ok]
  decide +kernel
def t188129 : CertTree := (.branch false t210088 [(3,t210089),(7,t210090)])
theorem t188129_ok : checkTreeNode 11 72 13 [1,7,3,0,6,12,2,0,4,5] [] [] t188129 = true := by
  dsimp only [t188129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210088_ok,t210089_ok,t210090_ok]
  decide +kernel
def t188128 : CertTree := (.branch false t210085 [(5,t210086),(7,t210087)])
theorem t188128_ok : checkTreeNode 11 72 13 [1,7,3,12,6,0,2,0,4,5] [] [] t188128 = true := by
  dsimp only [t188128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210085_ok,t210086_ok,t210087_ok]
  decide +kernel
def t188127 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t188127_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,2,0,4,5] [12] [] t188127 = true := by
  decide +kernel
def t188126 : CertTree := (.branch false t210081 [(3,t210082),(4,t210083),(7,t210084)])
theorem t188126_ok : checkTreeNode 11 72 13 [1,8,3,0,0,5,2,0,4,6] [] [] t188126 = true := by
  dsimp only [t188126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210081_ok,t210082_ok,t210083_ok,t210084_ok]
  decide +kernel
def t188125 : CertTree := (.advance 5 7 t210080)
theorem t188125_ok : checkTreeNode 11 72 13 [1,6,3,0,5,11,2,0,4,8] [] [] t188125 = true := by
  dsimp only [t188125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210080_ok]
  decide +kernel
def t188124 : CertTree := (.branch false t210077 [(4,t210078),(7,t210079)])
theorem t188124_ok : checkTreeNode 11 72 13 [1,11,3,5,0,7,2,0,4,6] [] [] t188124 = true := by
  dsimp only [t188124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210077_ok,t210078_ok,t210079_ok]
  decide +kernel
def t157524 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t157524_ok : checkTreeNode 11 72 12 [1,0,3,7,0,6,2,11,4,5] [] [] t157524 = true := by
  decide +kernel
def t157523 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t157523_ok : checkTreeNode 11 72 12 [1,0,3,7,11,6,2,0,4,5] [] [] t157523 = true := by
  decide +kernel
def t157522 : CertTree := (.advance 0 2 t188131)
theorem t157522_ok : checkTreeNode 11 72 12 [1,11,3,7,0,6,2,0,4,5] [] [] t157522 = true := by
  dsimp only [t157522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188131_ok]
  decide +kernel
def t157521 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157521_ok : checkTreeNode 11 72 12 [1,0,3,7,0,6,2,0,4,5] [11] [] t157521 = true := by
  decide +kernel
def t157520 : CertTree := (.branch false t188127 [(3,t188128),(5,t188129),(7,t188130)])
theorem t157520_ok : checkTreeNode 11 72 12 [1,7,3,0,6,0,2,0,4,5] [] [] t157520 = true := by
  dsimp only [t157520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188127_ok,t188128_ok,t188129_ok,t188130_ok]
  decide +kernel
def t157519 : CertTree := (.advance 0 3 t188126)
theorem t157519_ok : checkTreeNode 11 72 12 [1,8,3,0,0,5,2,0,4,6] [] [] t157519 = true := by
  dsimp only [t157519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188126_ok]
  decide +kernel
def t157518 : CertTree := (.dual 5000 [(769,p 0x44731458a41842082102),(385,p 0x3c63142108)] [])
theorem t157518_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,2,11,4,8] [] [] t157518 = true := by
  decide +kernel
def t157517 : CertTree := (.advance 8 10 t188125)
theorem t157517_ok : checkTreeNode 11 72 12 [1,6,3,0,5,11,2,0,4,8] [] [] t157517 = true := by
  dsimp only [t157517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188125_ok]
  decide +kernel
def t157516 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157516_ok : checkTreeNode 11 72 12 [1,6,3,11,5,0,2,0,4,8] [] [] t157516 = true := by
  decide +kernel
def t157515 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157515_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,2,0,4,8] [11] [] t157515 = true := by
  decide +kernel
def t157514 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t157514_ok : checkTreeNode 11 72 12 [1,0,3,5,0,7,2,11,4,6] [] [] t157514 = true := by
  decide +kernel
def t157513 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t157513_ok : checkTreeNode 11 72 12 [1,0,3,5,11,7,2,0,4,6] [] [] t157513 = true := by
  decide +kernel
def t157512 : CertTree := (.advance 0 2 t188124)
theorem t157512_ok : checkTreeNode 11 72 12 [1,11,3,5,0,7,2,0,4,6] [] [] t157512 = true := by
  dsimp only [t157512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188124_ok]
  decide +kernel
def t157511 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157511_ok : checkTreeNode 11 72 12 [1,0,3,5,0,7,2,0,4,6] [11] [] t157511 = true := by
  decide +kernel
def t120521 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t120521_ok : checkTreeNode 11 72 11 [1,0,3,0,7,6,2,10,4,5] [] [] t120521 = true := by
  decide +kernel
def t120520 : CertTree := (.conflictDup 2 4 4 6)
theorem t120520_ok : checkTreeNode 11 72 11 [1,0,3,10,7,6,2,0,4,5] [] [] t120520 = true := by
  decide +kernel
def t120519 : CertTree := (.conflictDup 1 3 4 6)
theorem t120519_ok : checkTreeNode 11 72 11 [1,10,3,0,7,6,2,0,4,5] [] [] t120519 = true := by
  decide +kernel
def t120518 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t120518_ok : checkTreeNode 11 72 11 [1,0,3,0,7,6,2,0,4,5] [10] [] t120518 = true := by
  decide +kernel
def t120517 : CertTree := (.branch false t157521 [(1,t157522),(4,t157523),(7,t157524)])
theorem t120517_ok : checkTreeNode 11 72 11 [1,0,3,7,0,6,2,0,4,5] [] [] t120517 = true := by
  dsimp only [t120517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157521_ok,t157522_ok,t157523_ok,t157524_ok]
  decide +kernel
def t120516 : CertTree := (.advance 0 3 t157520)
theorem t120516_ok : checkTreeNode 11 72 11 [1,7,3,0,6,0,2,0,4,5] [] [] t120516 = true := by
  dsimp only [t120516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157520_ok]
  decide +kernel
def t120515 : CertTree := (.advance 1 3 t157519)
theorem t120515_ok : checkTreeNode 11 72 11 [1,8,3,0,0,5,2,0,4,6] [] [] t120515 = true := by
  dsimp only [t120515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157519_ok]
  decide +kernel
def t120514 : CertTree := (.branch false t157515 [(3,t157516),(5,t157517),(7,t157518)])
theorem t120514_ok : checkTreeNode 11 72 11 [1,6,3,0,5,0,2,0,4,8] [] [] t120514 = true := by
  dsimp only [t120514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157515_ok,t157516_ok,t157517_ok,t157518_ok]
  decide +kernel
def t120513 : CertTree := (.branch false t157511 [(1,t157512),(4,t157513),(7,t157514)])
theorem t120513_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,2,0,4,6] [] [] t120513 = true := by
  dsimp only [t120513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157511_ok,t157512_ok,t157513_ok,t157514_ok]
  decide +kernel
def t81960 : CertTree := (.branch false t120518 [(1,t120519),(3,t120520),(7,t120521)])
theorem t81960_ok : checkTreeNode 11 72 10 [1,0,3,0,7,6,2,0,4,5] [] [] t81960 = true := by
  dsimp only [t81960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120518_ok,t120519_ok,t120520_ok,t120521_ok]
  decide +kernel
def t81959 : CertTree := (.advance 2 4 t120517)
theorem t81959_ok : checkTreeNode 11 72 10 [1,0,3,7,0,6,2,0,4,5] [] [] t81959 = true := by
  dsimp only [t81959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120517_ok]
  decide +kernel
def t81958 : CertTree := (.advance 1 3 t120516)
theorem t81958_ok : checkTreeNode 11 72 10 [1,7,3,0,6,0,2,0,4,5] [] [] t81958 = true := by
  dsimp only [t81958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120516_ok]
  decide +kernel
def t81957 : CertTree := (.conflictDup 4 6 7 9)
theorem t81957_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,2,9,4,6] [] [] t81957 = true := by
  decide +kernel
def t81956 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t81956_ok : checkTreeNode 11 72 10 [1,0,3,9,8,5,2,0,4,6] [] [] t81956 = true := by
  decide +kernel
def t81955 : CertTree := (.conflictDup 0 2 8 10)
theorem t81955_ok : checkTreeNode 11 72 10 [1,9,3,0,8,5,2,0,4,6] [] [] t81955 = true := by
  decide +kernel
def t81954 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t81954_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,2,0,4,6] [9] [] t81954 = true := by
  decide +kernel
def t81953 : CertTree := (.conflictDup 2 4 6 8)
theorem t81953_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,2,9,4,6] [] [] t81953 = true := by
  decide +kernel
def t81952 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t81952_ok : checkTreeNode 11 72 10 [1,0,3,8,9,5,2,0,4,6] [] [] t81952 = true := by
  decide +kernel
def t81951 : CertTree := (.conflictDup 0 2 8 10)
theorem t81951_ok : checkTreeNode 11 72 10 [1,9,3,8,0,5,2,0,4,6] [] [] t81951 = true := by
  decide +kernel
def t81950 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81950_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,2,0,4,6] [9] [] t81950 = true := by
  decide +kernel
def t81949 : CertTree := (.advance 8 10 t120515)
theorem t81949_ok : checkTreeNode 11 72 10 [1,8,3,0,0,5,2,0,4,6] [] [] t81949 = true := by
  dsimp only [t81949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120515_ok]
  decide +kernel
def t81948 : CertTree := (.advance 0 3 t120514)
theorem t81948_ok : checkTreeNode 11 72 10 [1,6,3,0,5,0,2,0,4,8] [] [] t81948 = true := by
  dsimp only [t81948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120514_ok]
  decide +kernel
def t81947 : CertTree := (.advance 8 10 t120513)
theorem t81947_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,2,0,4,6] [] [] t81947 = true := by
  dsimp only [t81947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120513_ok]
  decide +kernel
def t48067 : CertTree := (.advance 8 10 t81960)
theorem t48067_ok : checkTreeNode 11 72 9 [1,0,3,0,7,6,2,0,4,5] [] [] t48067 = true := by
  dsimp only [t48067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81960_ok]
  decide +kernel
def t48066 : CertTree := (.advance 8 10 t81959)
theorem t48066_ok : checkTreeNode 11 72 9 [1,0,3,7,0,6,2,0,4,5] [] [] t48066 = true := by
  dsimp only [t48066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81959_ok]
  decide +kernel
def t48065 : CertTree := (.conflictDup 2 4 6 8)
theorem t48065_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,2,8,4,5] [] [] t48065 = true := by
  decide +kernel
def t48064 : CertTree := (.conflictDup 2 4 5 7)
theorem t48064_ok : checkTreeNode 11 72 9 [1,0,3,7,6,8,2,0,4,5] [] [] t48064 = true := by
  decide +kernel
def t48063 : CertTree := (.conflictDup 0 2 8 10)
theorem t48063_ok : checkTreeNode 11 72 9 [1,8,3,7,6,0,2,0,4,5] [] [] t48063 = true := by
  decide +kernel
def t48062 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48062_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,2,0,4,5] [8] [] t48062 = true := by
  decide +kernel
def t48061 : CertTree := (.advance 8 10 t81958)
theorem t48061_ok : checkTreeNode 11 72 9 [1,7,3,0,6,0,2,0,4,5] [] [] t48061 = true := by
  dsimp only [t48061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81958_ok]
  decide +kernel
def t48060 : CertTree := (.conflictDup 6 8 8 10)
theorem t48060_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,2,8,4,6] [] [] t48060 = true := by
  decide +kernel
def t48059 : CertTree := (.branch false t81954 [(1,t81955),(3,t81956),(7,t81957)])
theorem t48059_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,2,0,4,6] [] [] t48059 = true := by
  dsimp only [t48059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81954_ok,t81955_ok,t81956_ok,t81957_ok]
  decide +kernel
def t48058 : CertTree := (.branch false t81950 [(1,t81951),(4,t81952),(7,t81953)])
theorem t48058_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,2,0,4,6] [] [] t48058 = true := by
  dsimp only [t48058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81950_ok,t81951_ok,t81952_ok,t81953_ok]
  decide +kernel
def t48057 : CertTree := (.advance 0 2 t81949)
theorem t48057_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,2,0,4,6] [] [] t48057 = true := by
  dsimp only [t48057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81949_ok]
  decide +kernel
def t48056 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48056_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,2,0,4,6] [8] [] t48056 = true := by
  decide +kernel
def t48055 : CertTree := (.conflictDup 6 8 8 10)
theorem t48055_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,2,8,4,6] [] [] t48055 = true := by
  decide +kernel
def t48054 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t48054_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,2,0,4,6] [] [] t48054 = true := by
  decide +kernel
def t48053 : CertTree := (.conflictDup 0 2 5 7)
theorem t48053_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,2,0,4,6] [] [] t48053 = true := by
  decide +kernel
def t48052 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t48052_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,2,0,4,6] [8] [] t48052 = true := by
  decide +kernel
def t48051 : CertTree := (.advance 1 3 t81948)
theorem t48051_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,2,0,4,8] [] [] t48051 = true := by
  dsimp only [t48051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81948_ok]
  decide +kernel
def t48050 : CertTree := (.conflictDup 0 3 6 8)
theorem t48050_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,2,8,4,0] [] [] t48050 = true := by
  decide +kernel
def t48049 : CertTree := (.conflictDup 0 3 5 7)
theorem t48049_ok : checkTreeNode 11 72 9 [1,6,3,0,5,8,2,0,4,0] [] [] t48049 = true := by
  decide +kernel
def t48048 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48048_ok : checkTreeNode 11 72 9 [1,6,3,8,5,0,2,0,4,0] [] [] t48048 = true := by
  decide +kernel
def t48047 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48047_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,2,0,4,0] [8] [] t48047 = true := by
  decide +kernel
def t48046 : CertTree := (.advance 5 7 t81947)
theorem t48046_ok : checkTreeNode 11 72 9 [1,0,3,5,0,7,2,0,4,6] [] [] t48046 = true := by
  dsimp only [t48046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81947_ok]
  decide +kernel
def t24191 : CertTree := (.conflictDup 6 8 8 10)
theorem t24191_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,2,7,4,5] [] [] t24191 = true := by
  decide +kernel
def t24190 : CertTree := (.advance 5 7 t48067)
theorem t24190_ok : checkTreeNode 11 72 8 [1,0,3,0,7,6,2,0,4,5] [] [] t24190 = true := by
  dsimp only [t24190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48067_ok]
  decide +kernel
def t24189 : CertTree := (.advance 5 7 t48066)
theorem t24189_ok : checkTreeNode 11 72 8 [1,0,3,7,0,6,2,0,4,5] [] [] t24189 = true := by
  dsimp only [t24189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48066_ok]
  decide +kernel
def t24188 : CertTree := (.conflictDup 0 2 5 7)
theorem t24188_ok : checkTreeNode 11 72 8 [1,7,3,0,0,6,2,0,4,5] [] [] t24188 = true := by
  decide +kernel
def t24187 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t24187_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,2,0,4,5] [7] [] t24187 = true := by
  decide +kernel
def t24186 : CertTree := (.conflictDup 6 8 8 10)
theorem t24186_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,2,7,4,5] [] [] t24186 = true := by
  decide +kernel
def t24185 : CertTree := (.conflictDup 5 7 8 10)
theorem t24185_ok : checkTreeNode 11 72 8 [1,0,3,0,6,7,2,0,4,5] [] [] t24185 = true := by
  decide +kernel
def t24184 : CertTree := (.branch false t48062 [(1,t48063),(5,t48064),(7,t48065)])
theorem t24184_ok : checkTreeNode 11 72 8 [1,0,3,7,6,0,2,0,4,5] [] [] t24184 = true := by
  dsimp only [t24184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48062_ok,t48063_ok,t48064_ok,t48065_ok]
  decide +kernel
def t24183 : CertTree := (.advance 0 2 t48061)
theorem t24183_ok : checkTreeNode 11 72 8 [1,7,3,0,6,0,2,0,4,5] [] [] t24183 = true := by
  dsimp only [t24183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48061_ok]
  decide +kernel
def t24182 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24182_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,2,0,4,5] [7] [] t24182 = true := by
  decide +kernel
def t24181 : CertTree := (.branch false t48056 [(1,t48057),(3,t48058),(4,t48059),(7,t48060)])
theorem t24181_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,2,0,4,6] [] [] t24181 = true := by
  dsimp only [t24181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48056_ok,t48057_ok,t48058_ok,t48059_ok,t48060_ok]
  decide +kernel
def t24180 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24180_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,2,7,4,6] [] [] t24180 = true := by
  decide +kernel
def t24179 : CertTree := (.branch false t48052 [(1,t48053),(3,t48054),(7,t48055)])
theorem t24179_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,2,0,4,6] [] [] t24179 = true := by
  dsimp only [t24179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48052_ok,t48053_ok,t48054_ok,t48055_ok]
  decide +kernel
def t24178 : CertTree := (.conflictDup 2 4 8 10)
theorem t24178_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,2,0,4,6] [] [] t24178 = true := by
  decide +kernel
def t24177 : CertTree := (.conflictDup 1 3 8 10)
theorem t24177_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,2,0,4,6] [] [] t24177 = true := by
  decide +kernel
def t24176 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24176_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,2,0,4,6] [7] [] t24176 = true := by
  decide +kernel
def t24175 : CertTree := (.branch false t48047 [(3,t48048),(5,t48049),(7,t48050),(9,t48051)])
theorem t24175_ok : checkTreeNode 11 72 8 [1,6,3,0,5,0,2,0,4,0] [] [] t24175 = true := by
  dsimp only [t24175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48047_ok,t48048_ok,t48049_ok,t48050_ok,t48051_ok]
  decide +kernel
def t24174 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24174_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,2,7,4,6] [] [] t24174 = true := by
  decide +kernel
def t24173 : CertTree := (.advance 2 4 t48046)
theorem t24173_ok : checkTreeNode 11 72 8 [1,0,3,5,0,7,2,0,4,6] [] [] t24173 = true := by
  dsimp only [t24173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48046_ok]
  decide +kernel
def t24172 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t24172_ok : checkTreeNode 11 72 8 [1,0,3,5,7,0,2,0,4,6] [] [] t24172 = true := by
  decide +kernel
def t24171 : CertTree := (.conflictDup 1 3 8 10)
theorem t24171_ok : checkTreeNode 11 72 8 [1,7,3,5,0,0,2,0,4,6] [] [] t24171 = true := by
  decide +kernel
def t24170 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24170_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,2,0,4,6] [7] [] t24170 = true := by
  decide +kernel
def t9567 : CertTree := (.dual 10001 [(1667,p 0x113cb14830e1882),(833,p 0xf2cb10830e1882)] [])
theorem t9567_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,2,6,4,5] [] [] t9567 = true := by
  decide +kernel
def t9566 : CertTree := (.branch false t24187 [(1,t24188),(3,t24189),(4,t24190),(7,t24191)])
theorem t9566_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,2,0,4,5] [] [] t9566 = true := by
  dsimp only [t9566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24187_ok,t24188_ok,t24189_ok,t24190_ok,t24191_ok]
  decide +kernel
def t9565 : CertTree := (.branch false t24182 [(1,t24183),(3,t24184),(5,t24185),(7,t24186)])
theorem t9565_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,2,0,4,5] [] [] t9565 = true := by
  dsimp only [t9565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24182_ok,t24183_ok,t24184_ok,t24185_ok,t24186_ok]
  decide +kernel
def t9564 : CertTree := (.conflictDup 2 4 8 10)
theorem t9564_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,2,0,4,5] [] [] t9564 = true := by
  decide +kernel
def t9563 : CertTree := (.conflictDup 1 3 8 10)
theorem t9563_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,2,0,4,5] [] [] t9563 = true := by
  decide +kernel
def t9562 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t9562_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,2,0,4,5] [6] [] t9562 = true := by
  decide +kernel
def t9561 : CertTree := (.advance 5 7 t24181)
theorem t9561_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,2,0,4,6] [] [] t9561 = true := by
  dsimp only [t9561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24181_ok]
  decide +kernel
def t9560 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9560_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,2,6,4,0] [] [] t9560 = true := by
  decide +kernel
def t9559 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t9559_ok : checkTreeNode 11 72 7 [1,0,3,0,6,5,2,0,4,0] [] [] t9559 = true := by
  decide +kernel
def t9558 : CertTree := (.dual 10008 [(152,p 0x1529492a520e29062641481ca31e3882),(909,p 0x1529492a520e29061e394818a3122082),(1363,p 0x294a0a1082)] [])
theorem t9558_ok : checkTreeNode 11 72 7 [1,0,3,6,0,5,2,0,4,0] [] [] t9558 = true := by
  decide +kernel
def t9557 : CertTree := (.conflictDup 0 2 5 7)
theorem t9557_ok : checkTreeNode 11 72 7 [1,6,3,0,0,5,2,0,4,0] [] [] t9557 = true := by
  decide +kernel
def t9556 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9556_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,2,0,4,0] [6] [] t9556 = true := by
  decide +kernel
def t9555 : CertTree := (.branch false t24176 [(1,t24177),(3,t24178),(5,t24179),(7,t24180)])
theorem t9555_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,2,0,4,6] [] [] t9555 = true := by
  dsimp only [t9555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24176_ok,t24177_ok,t24178_ok,t24179_ok,t24180_ok]
  decide +kernel
def t9554 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t9554_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,2,6,4,0] [] [] t9554 = true := by
  decide +kernel
def t9553 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t9553_ok : checkTreeNode 11 72 7 [1,0,3,0,5,6,2,0,4,0] [] [] t9553 = true := by
  decide +kernel
def t9552 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9552_ok : checkTreeNode 11 72 7 [1,0,3,6,5,0,2,0,4,0] [] [] t9552 = true := by
  decide +kernel
def t9551 : CertTree := (.advance 0 2 t24175)
theorem t9551_ok : checkTreeNode 11 72 7 [1,6,3,0,5,0,2,0,4,0] [] [] t9551 = true := by
  dsimp only [t9551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24175_ok]
  decide +kernel
def t9550 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t9550_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,2,0,4,0] [6] [] t9550 = true := by
  decide +kernel
def t9549 : CertTree := (.branch false t24170 [(1,t24171),(4,t24172),(5,t24173),(7,t24174)])
theorem t9549_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,2,0,4,6] [] [] t9549 = true := by
  dsimp only [t9549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24170_ok,t24171_ok,t24172_ok,t24173_ok,t24174_ok]
  decide +kernel
def t9548 : CertTree := (.conflictDup 2 4 6 8)
theorem t9548_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,2,6,4,0] [] [] t9548 = true := by
  decide +kernel
def t9547 : CertTree := (.conflictDup 2 4 5 7)
theorem t9547_ok : checkTreeNode 11 72 7 [1,0,3,5,0,6,2,0,4,0] [] [] t9547 = true := by
  decide +kernel
def t9546 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9546_ok : checkTreeNode 11 72 7 [1,0,3,5,6,0,2,0,4,0] [] [] t9546 = true := by
  decide +kernel
def t9545 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t9545_ok : checkTreeNode 11 72 7 [1,6,3,5,0,0,2,0,4,0] [] [] t9545 = true := by
  decide +kernel
def t9544 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9544_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,2,0,4,0] [6] [] t9544 = true := by
  decide +kernel
def t2934 : CertTree := (.branch false t9562 [(1,t9563),(3,t9564),(4,t9565),(5,t9566),(7,t9567)])
theorem t2934_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,2,0,4,5] [] [] t2934 = true := by
  dsimp only [t2934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9562_ok,t9563_ok,t9564_ok,t9565_ok,t9566_ok,t9567_ok]
  decide +kernel
def t2933 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t2933_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,2,5,4,0] [] [] t2933 = true := by
  decide +kernel
def t2932 : CertTree := (.branch false t9556 [(1,t9557),(3,t9558),(4,t9559),(7,t9560),(9,t9561)])
theorem t2932_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,2,0,4,0] [] [] t2932 = true := by
  dsimp only [t2932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9556_ok,t9557_ok,t9558_ok,t9559_ok,t9560_ok,t9561_ok]
  decide +kernel
def t2931 : CertTree := (.branch false t9550 [(1,t9551),(3,t9552),(5,t9553),(7,t9554),(9,t9555)])
theorem t2931_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,2,0,4,0] [] [] t2931 = true := by
  dsimp only [t2931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9550_ok,t9551_ok,t9552_ok,t9553_ok,t9554_ok,t9555_ok]
  decide +kernel
def t2930 : CertTree := (.branch false t9544 [(1,t9545),(4,t9546),(5,t9547),(7,t9548),(9,t9549)])
theorem t2930_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,2,0,4,0] [] [] t2930 = true := by
  dsimp only [t2930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9544_ok,t9545_ok,t9546_ok,t9547_ok,t9548_ok,t9549_ok]
  decide +kernel
def t2929 : CertTree := (.dual 10001 [(795,p 0x2a52924c941c79e58a41842082102),(341,p 0xa94a49325071e7922106),(1819,p 0xa94a49321071e5922106),(909,p 0x54a5247962108),(2272,p 0xa528294a)] [])
theorem t2929_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,2,0,4,0] [] [] t2929 = true := by
  decide +kernel
def t2928 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t2928_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,2,0,4,0] [5] [] t2928 = true := by
  decide +kernel
def t626 : CertTree := (.branch false t2928 [(1,t2929),(3,t2930),(4,t2931),(5,t2932),(7,t2933),(9,t2934)])
theorem t626_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,2,0,4,0] [] [] t626 = true := by
  dsimp only [t626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2928_ok,t2929_ok,t2930_ok,t2931_ok,t2932_ok,t2933_ok,t2934_ok]
  decide +kernel
end Pure11L72
