import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226301 : CertTree := (.conflictDup 0 5 7 10)
theorem t226301_ok : checkTreeNode 11 72 16 [1,5,3,15,4,12,2,11,10,7] [] [] t226301 = true := by
  decide +kernel
def t226300 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226300_ok : checkTreeNode 11 72 16 [1,5,3,0,4,12,2,11,10,7] [15] [] t226300 = true := by
  decide +kernel
def t221392 : CertTree := (.branch false t226300 [(3,t226301)])
theorem t221392_ok : checkTreeNode 11 72 15 [1,5,3,0,4,12,2,11,10,7] [] [] t221392 = true := by
  dsimp only [t221392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226300_ok,t226301_ok]
  decide +kernel
def t210076 : CertTree := (.advance 5 7 t221392)
theorem t210076_ok : checkTreeNode 11 72 14 [1,5,3,0,4,12,2,11,10,7] [] [] t210076 = true := by
  dsimp only [t210076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221392_ok]
  decide +kernel
def t188123 : CertTree := (.advance 6 8 t210076)
theorem t188123_ok : checkTreeNode 11 72 13 [1,5,3,0,4,12,2,11,10,7] [] [] t188123 = true := by
  dsimp only [t188123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210076_ok]
  decide +kernel
def t188122 : CertTree := (.conflictDup 0 4 7 9)
theorem t188122_ok : checkTreeNode 11 72 13 [1,5,3,12,4,0,2,11,10,7] [] [] t188122 = true := by
  decide +kernel
def t188121 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188121_ok : checkTreeNode 11 72 13 [1,5,3,0,4,0,2,11,10,7] [12] [] t188121 = true := by
  decide +kernel
def t157510 : CertTree := (.conflictDup 6 8 8 10)
theorem t157510_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,2,11,8,5] [] [] t157510 = true := by
  decide +kernel
def t157509 : CertTree := (.conflictDup 5 7 8 10)
theorem t157509_ok : checkTreeNode 11 72 12 [1,6,3,0,4,11,2,0,8,5] [] [] t157509 = true := by
  decide +kernel
def t157508 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157508_ok : checkTreeNode 11 72 12 [1,6,3,11,4,0,2,0,8,5] [] [] t157508 = true := by
  decide +kernel
def t157507 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t157507_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,2,0,8,5] [11] [] t157507 = true := by
  decide +kernel
def t157506 : CertTree := (.conflictDup 6 8 8 10)
theorem t157506_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,2,11,5,8] [] [] t157506 = true := by
  decide +kernel
def t157505 : CertTree := (.conflictDup 5 7 8 10)
theorem t157505_ok : checkTreeNode 11 72 12 [1,6,3,0,4,11,2,0,5,8] [] [] t157505 = true := by
  decide +kernel
def t157504 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157504_ok : checkTreeNode 11 72 12 [1,6,3,11,4,0,2,0,5,8] [] [] t157504 = true := by
  decide +kernel
def t157503 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157503_ok : checkTreeNode 11 72 12 [1,6,3,0,4,0,2,0,5,8] [11] [] t157503 = true := by
  decide +kernel
def t157502 : CertTree := (.branch false t188121 [(3,t188122),(5,t188123)])
theorem t157502_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,2,11,10,7] [] [] t157502 = true := by
  dsimp only [t157502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188121_ok,t188122_ok,t188123_ok]
  decide +kernel
def t157501 : CertTree := (.conflictDup 4 7 8 10)
theorem t157501_ok : checkTreeNode 11 72 12 [1,5,3,0,4,11,2,0,10,7] [] [] t157501 = true := by
  decide +kernel
def t157500 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157500_ok : checkTreeNode 11 72 12 [1,5,3,11,4,0,2,0,10,7] [] [] t157500 = true := by
  decide +kernel
def t157499 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157499_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,2,0,10,7] [11] [] t157499 = true := by
  decide +kernel
def t120512 : CertTree := (.branch false t157507 [(3,t157508),(5,t157509),(7,t157510)])
theorem t120512_ok : checkTreeNode 11 72 11 [1,6,3,0,4,0,2,0,8,5] [] [] t120512 = true := by
  dsimp only [t120512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157507_ok,t157508_ok,t157509_ok,t157510_ok]
  decide +kernel
def t120511 : CertTree := (.branch false t157503 [(3,t157504),(5,t157505),(7,t157506)])
theorem t120511_ok : checkTreeNode 11 72 11 [1,6,3,0,4,0,2,0,5,8] [] [] t120511 = true := by
  dsimp only [t120511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157503_ok,t157504_ok,t157505_ok,t157506_ok]
  decide +kernel
def t120510 : CertTree := (.branch false t157499 [(3,t157500),(5,t157501),(7,t157502)])
theorem t120510_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,2,0,10,7] [] [] t120510 = true := by
  dsimp only [t120510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157499_ok,t157500_ok,t157501_ok,t157502_ok]
  decide +kernel
def t120509 : CertTree := (.dual 11 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x1294873182108)] [])
theorem t120509_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,2,10,0,7] [] [] t120509 = true := by
  decide +kernel
def t120508 : CertTree := (.dual 10002 [(1429,p 0x2a992838841858a41842082102),(1428,p 0x1344841c2108)] [])
theorem t120508_ok : checkTreeNode 11 72 11 [1,5,3,0,4,10,2,0,0,7] [] [] t120508 = true := by
  decide +kernel
def t120507 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t120507_ok : checkTreeNode 11 72 11 [1,5,3,10,4,0,2,0,0,7] [] [] t120507 = true := by
  decide +kernel
def t120506 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t120506_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,2,0,0,7] [10] [] t120506 = true := by
  decide +kernel
def t81946 : CertTree := (.conflictDup 2 4 6 8)
theorem t81946_ok : checkTreeNode 11 72 10 [1,0,3,8,0,4,2,9,7,5] [] [] t81946 = true := by
  decide +kernel
def t81945 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t81945_ok : checkTreeNode 11 72 10 [1,0,3,8,9,4,2,0,7,5] [] [] t81945 = true := by
  decide +kernel
def t81944 : CertTree := (.conflictDup 1 3 8 10)
theorem t81944_ok : checkTreeNode 11 72 10 [1,9,3,8,0,4,2,0,7,5] [] [] t81944 = true := by
  decide +kernel
def t81943 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81943_ok : checkTreeNode 11 72 10 [1,0,3,8,0,4,2,0,7,5] [9] [] t81943 = true := by
  decide +kernel
def t81942 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81942_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,2,9,8,5] [] [] t81942 = true := by
  decide +kernel
def t81941 : CertTree := (.conflictDup 4 6 8 10)
theorem t81941_ok : checkTreeNode 11 72 10 [1,0,3,7,9,4,2,0,8,5] [] [] t81941 = true := by
  decide +kernel
def t81940 : CertTree := (.conflictDup 0 3 8 10)
theorem t81940_ok : checkTreeNode 11 72 10 [1,9,3,7,0,4,2,0,8,5] [] [] t81940 = true := by
  decide +kernel
def t81939 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81939_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,2,0,8,5] [9] [] t81939 = true := by
  decide +kernel
def t81938 : CertTree := (.advance 0 3 t120512)
theorem t81938_ok : checkTreeNode 11 72 10 [1,6,3,0,4,0,2,0,8,5] [] [] t81938 = true := by
  dsimp only [t81938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120512_ok]
  decide +kernel
def t81937 : CertTree := (.advance 0 3 t120511)
theorem t81937_ok : checkTreeNode 11 72 10 [1,6,3,0,4,0,2,0,5,8] [] [] t81937 = true := by
  dsimp only [t81937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120511_ok]
  decide +kernel
def t81936 : CertTree := (.branch false t120506 [(3,t120507),(5,t120508),(7,t120509),(8,t120510)])
theorem t81936_ok : checkTreeNode 11 72 10 [1,5,3,0,4,0,2,0,0,7] [] [] t81936 = true := by
  dsimp only [t81936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120506_ok,t120507_ok,t120508_ok,t120509_ok,t120510_ok]
  decide +kernel
def t48045 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t48045_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,2,8,7,5] [] [] t48045 = true := by
  decide +kernel
def t48044 : CertTree := (.conflictDup 4 6 8 10)
theorem t48044_ok : checkTreeNode 11 72 9 [1,0,3,0,8,4,2,0,7,5] [] [] t48044 = true := by
  decide +kernel
def t48043 : CertTree := (.branch false t81943 [(1,t81944),(4,t81945),(7,t81946)])
theorem t48043_ok : checkTreeNode 11 72 9 [1,0,3,8,0,4,2,0,7,5] [] [] t48043 = true := by
  dsimp only [t48043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81943_ok,t81944_ok,t81945_ok,t81946_ok]
  decide +kernel
def t48042 : CertTree := (.conflictDup 0 3 8 10)
theorem t48042_ok : checkTreeNode 11 72 9 [1,8,3,0,0,4,2,0,7,5] [] [] t48042 = true := by
  decide +kernel
def t48041 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48041_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,2,0,7,5] [8] [] t48041 = true := by
  decide +kernel
def t48040 : CertTree := (.branch false t81939 [(1,t81940),(4,t81941),(7,t81942)])
theorem t48040_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,2,0,8,5] [] [] t48040 = true := by
  dsimp only [t48040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81939_ok,t81940_ok,t81941_ok,t81942_ok]
  decide +kernel
def t48039 : CertTree := (.conflictDup 2 4 6 8)
theorem t48039_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,2,8,0,5] [] [] t48039 = true := by
  decide +kernel
def t48038 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48038_ok : checkTreeNode 11 72 9 [1,0,3,7,8,4,2,0,0,5] [] [] t48038 = true := by
  decide +kernel
def t48037 : CertTree := (.dual 4 [(1,p 0x2a8908388418314a),(1,p 0x548420314a)] [])
theorem t48037_ok : checkTreeNode 11 72 9 [1,8,3,7,0,4,2,0,0,5] [] [] t48037 = true := by
  decide +kernel
def t48036 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48036_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,2,0,0,5] [8] [] t48036 = true := by
  decide +kernel
def t48035 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t48035_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,2,8,5,7] [] [] t48035 = true := by
  decide +kernel
def t48034 : CertTree := (.conflictDup 4 6 8 10)
theorem t48034_ok : checkTreeNode 11 72 9 [1,0,3,0,8,4,2,0,5,7] [] [] t48034 = true := by
  decide +kernel
def t48033 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48033_ok : checkTreeNode 11 72 9 [1,0,3,8,0,4,2,0,5,7] [] [] t48033 = true := by
  decide +kernel
def t48032 : CertTree := (.conflictDup 0 3 8 10)
theorem t48032_ok : checkTreeNode 11 72 9 [1,8,3,0,0,4,2,0,5,7] [] [] t48032 = true := by
  decide +kernel
def t48031 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48031_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,2,0,5,7] [8] [] t48031 = true := by
  decide +kernel
def t48030 : CertTree := (.advance 1 3 t81938)
theorem t48030_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,2,0,8,5] [] [] t48030 = true := by
  dsimp only [t48030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81938_ok]
  decide +kernel
def t48029 : CertTree := (.conflictDup 0 3 6 8)
theorem t48029_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,2,8,0,5] [] [] t48029 = true := by
  decide +kernel
def t48028 : CertTree := (.conflictDup 0 3 5 7)
theorem t48028_ok : checkTreeNode 11 72 9 [1,6,3,0,4,8,2,0,0,5] [] [] t48028 = true := by
  decide +kernel
def t48027 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t48027_ok : checkTreeNode 11 72 9 [1,6,3,8,4,0,2,0,0,5] [] [] t48027 = true := by
  decide +kernel
def t48026 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t48026_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,2,0,0,5] [8] [] t48026 = true := by
  decide +kernel
def t48025 : CertTree := (.advance 1 3 t81937)
theorem t48025_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,2,0,5,8] [] [] t48025 = true := by
  dsimp only [t48025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81937_ok]
  decide +kernel
def t48024 : CertTree := (.conflictDup 0 3 6 8)
theorem t48024_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,2,8,5,0] [] [] t48024 = true := by
  decide +kernel
def t48023 : CertTree := (.conflictDup 0 3 5 7)
theorem t48023_ok : checkTreeNode 11 72 9 [1,6,3,0,4,8,2,0,5,0] [] [] t48023 = true := by
  decide +kernel
def t48022 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48022_ok : checkTreeNode 11 72 9 [1,6,3,8,4,0,2,0,5,0] [] [] t48022 = true := by
  decide +kernel
def t48021 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48021_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,2,0,5,0] [8] [] t48021 = true := by
  decide +kernel
def t48020 : CertTree := (.advance 0 3 t81936)
theorem t48020_ok : checkTreeNode 11 72 9 [1,5,3,0,4,0,2,0,0,7] [] [] t48020 = true := by
  dsimp only [t48020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81936_ok]
  decide +kernel
def t24169 : CertTree := (.branch false t48041 [(1,t48042),(3,t48043),(4,t48044),(7,t48045)])
theorem t24169_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,2,0,7,5] [] [] t24169 = true := by
  dsimp only [t24169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48041_ok,t48042_ok,t48043_ok,t48044_ok,t48045_ok]
  decide +kernel
def t24168 : CertTree := (.dual 5001 [(469,p 0xa94940a49c524c44f1883122082),(156,p 0xa94940a49c524c44b1083122082)] [])
theorem t24168_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,2,7,0,5] [] [] t24168 = true := by
  decide +kernel
def t24167 : CertTree := (.dual 10004 [(81,p 0xaaa520e290614828f1c831e3882),(645,p 0xaaa520e290612828f1c83162882),(968,p 0xaa2420e10840e1882)] [])
theorem t24167_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,2,0,0,5] [] [] t24167 = true := by
  decide +kernel
def t24166 : CertTree := (.branch false t48036 [(1,t48037),(4,t48038),(7,t48039),(8,t48040)])
theorem t24166_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,2,0,0,5] [] [] t24166 = true := by
  dsimp only [t24166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48036_ok,t48037_ok,t48038_ok,t48039_ok,t48040_ok]
  decide +kernel
def t24165 : CertTree := (.dual 8 [(1,p 0x2a89083884187922106),(1,p 0x2a89083884186922106),(1,p 0x5484206922106),(1,p 0x5484205922106)] [])
theorem t24165_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,2,0,0,5] [] [] t24165 = true := by
  decide +kernel
def t24164 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t24164_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,2,0,0,5] [7] [] t24164 = true := by
  decide +kernel
def t24163 : CertTree := (.branch false t48031 [(1,t48032),(3,t48033),(4,t48034),(7,t48035)])
theorem t24163_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,2,0,5,7] [] [] t24163 = true := by
  dsimp only [t24163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48031_ok,t48032_ok,t48033_ok,t48034_ok,t48035_ok]
  decide +kernel
def t24162 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24162_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,2,7,5,0] [] [] t24162 = true := by
  decide +kernel
def t24161 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t24161_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,2,0,5,0] [] [] t24161 = true := by
  decide +kernel
def t24160 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e394814a3162082),(666,p 0x1529492a520e21061e394814a3122082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t24160_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,2,0,5,0] [] [] t24160 = true := by
  decide +kernel
def t24159 : CertTree := (.dual 9999 [(263,p 0x1529492a520e29062278c41852082902),(614,p 0x1529492a4a0e25061e58841842082102),(614,p 0x54a52499283884187922106),(2807,p 0x152949162108)] [])
theorem t24159_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,2,0,5,0] [] [] t24159 = true := by
  decide +kernel
def t24158 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24158_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,2,0,5,0] [7] [] t24158 = true := by
  decide +kernel
def t24157 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24157_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,2,7,6,5] [] [] t24157 = true := by
  decide +kernel
def t24156 : CertTree := (.conflictDup 4 6 8 10)
theorem t24156_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,2,0,6,5] [] [] t24156 = true := by
  decide +kernel
def t24155 : CertTree := (.conflictDup 3 5 8 10)
theorem t24155_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,2,0,6,5] [] [] t24155 = true := by
  decide +kernel
def t24154 : CertTree := (.conflictDup 0 3 8 10)
theorem t24154_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,2,0,6,5] [] [] t24154 = true := by
  decide +kernel
def t24153 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24153_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,2,0,6,5] [7] [] t24153 = true := by
  decide +kernel
def t24152 : CertTree := (.branch false t48026 [(3,t48027),(5,t48028),(7,t48029),(8,t48030)])
theorem t24152_ok : checkTreeNode 11 72 8 [1,6,3,0,4,0,2,0,0,5] [] [] t24152 = true := by
  dsimp only [t24152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48026_ok,t48027_ok,t48028_ok,t48029_ok,t48030_ok]
  decide +kernel
def t24151 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24151_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,2,7,5,6] [] [] t24151 = true := by
  decide +kernel
def t24150 : CertTree := (.conflictDup 4 6 8 10)
theorem t24150_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,2,0,5,6] [] [] t24150 = true := by
  decide +kernel
def t24149 : CertTree := (.conflictDup 3 5 8 10)
theorem t24149_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,2,0,5,6] [] [] t24149 = true := by
  decide +kernel
def t24148 : CertTree := (.conflictDup 0 3 8 10)
theorem t24148_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,2,0,5,6] [] [] t24148 = true := by
  decide +kernel
def t24147 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24147_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,2,0,5,6] [7] [] t24147 = true := by
  decide +kernel
def t24146 : CertTree := (.branch false t48021 [(3,t48022),(5,t48023),(7,t48024),(9,t48025)])
theorem t24146_ok : checkTreeNode 11 72 8 [1,6,3,0,4,0,2,0,5,0] [] [] t24146 = true := by
  dsimp only [t24146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48021_ok,t48022_ok,t48023_ok,t48024_ok,t48025_ok]
  decide +kernel
def t24145 : CertTree := (.advance 1 3 t48020)
theorem t24145_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,2,0,0,7] [] [] t24145 = true := by
  dsimp only [t24145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48020_ok]
  decide +kernel
def t24144 : CertTree := (.dual 10002 [(1429,p 0x152949264a0e44731458a41842082102),(1428,p 0xa52889083873182108),(5714,p 0x5294)] [])
theorem t24144_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,2,0,7,0] [] [] t24144 = true := by
  decide +kernel
def t24143 : CertTree := (.conflictDup 0 3 6 8)
theorem t24143_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,2,7,0,0] [] [] t24143 = true := by
  decide +kernel
def t24142 : CertTree := (.conflictDup 0 3 5 7)
theorem t24142_ok : checkTreeNode 11 72 8 [1,5,3,0,4,7,2,0,0,0] [] [] t24142 = true := by
  decide +kernel
def t24141 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t24141_ok : checkTreeNode 11 72 8 [1,5,3,7,4,0,2,0,0,0] [] [] t24141 = true := by
  decide +kernel
def t24140 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24140_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,2,0,0,0] [7] [] t24140 = true := by
  decide +kernel
def t9543 : CertTree := (.branch false t24164 [(1,t24165),(3,t24166),(4,t24167),(7,t24168),(8,t24169)])
theorem t9543_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,2,0,0,5] [] [] t9543 = true := by
  dsimp only [t9543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24164_ok,t24165_ok,t24166_ok,t24167_ok,t24168_ok,t24169_ok]
  decide +kernel
def t9542 : CertTree := (.branch false t24158 [(1,t24159),(3,t24160),(4,t24161),(7,t24162),(9,t24163)])
theorem t9542_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,2,0,5,0] [] [] t9542 = true := by
  dsimp only [t9542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24158_ok,t24159_ok,t24160_ok,t24161_ok,t24162_ok,t24163_ok]
  decide +kernel
def t9541 : CertTree := (.branch false t24153 [(1,t24154),(3,t24155),(5,t24156),(7,t24157)])
theorem t9541_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,2,0,6,5] [] [] t9541 = true := by
  dsimp only [t9541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24153_ok,t24154_ok,t24155_ok,t24156_ok,t24157_ok]
  decide +kernel
def t9540 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t9540_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,2,6,0,5] [] [] t9540 = true := by
  decide +kernel
def t9539 : CertTree := (.dual 10000 [(789,p 0xaaa520e290612828f1c83162882),(395,p 0xaa2420e10840e1882),(132,p 0x2a421010840e1882),(395,p 0x1521080e1882)] [])
theorem t9539_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,2,0,0,5] [] [] t9539 = true := by
  decide +kernel
def t9538 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t9538_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,2,0,0,5] [] [] t9538 = true := by
  decide +kernel
def t9537 : CertTree := (.advance 0 2 t24152)
theorem t9537_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,2,0,0,5] [] [] t9537 = true := by
  dsimp only [t9537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24152_ok]
  decide +kernel
def t9536 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t9536_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,2,0,0,5] [6] [] t9536 = true := by
  decide +kernel
def t9535 : CertTree := (.branch false t24147 [(1,t24148),(3,t24149),(5,t24150),(7,t24151)])
theorem t9535_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,2,0,5,6] [] [] t9535 = true := by
  dsimp only [t9535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24147_ok,t24148_ok,t24149_ok,t24150_ok,t24151_ok]
  decide +kernel
def t9534 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t9534_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,2,6,5,0] [] [] t9534 = true := by
  decide +kernel
def t9533 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t9533_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,2,0,5,0] [] [] t9533 = true := by
  decide +kernel
def t9532 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9532_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,2,0,5,0] [] [] t9532 = true := by
  decide +kernel
def t9531 : CertTree := (.advance 0 2 t24146)
theorem t9531_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,2,0,5,0] [] [] t9531 = true := by
  dsimp only [t9531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24146_ok]
  decide +kernel
def t9530 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t9530_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,2,0,5,0] [6] [] t9530 = true := by
  decide +kernel
def t9529 : CertTree := (.branch false t24140 [(3,t24141),(5,t24142),(7,t24143),(8,t24144),(9,t24145)])
theorem t9529_ok : checkTreeNode 11 72 7 [1,5,3,0,4,0,2,0,0,0] [] [] t9529 = true := by
  dsimp only [t9529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24140_ok,t24141_ok,t24142_ok,t24143_ok,t24144_ok,t24145_ok]
  decide +kernel
def t2927 : CertTree := (.advance 5 7 t9543)
theorem t2927_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,2,0,0,5] [] [] t2927 = true := by
  dsimp only [t2927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9543_ok]
  decide +kernel
def t2926 : CertTree := (.advance 5 7 t9542)
theorem t2926_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,2,0,5,0] [] [] t2926 = true := by
  dsimp only [t2926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9542_ok]
  decide +kernel
def t2925 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c44f1883162882),(2,p 0x1554a4a0524e3cd1483122082),(2,p 0x2aa94940d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t2925_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,2,5,0,0] [] [] t2925 = true := by
  decide +kernel
def t2924 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2924_ok : checkTreeNode 11 72 6 [1,0,3,0,5,4,2,0,0,0] [] [] t2924 = true := by
  decide +kernel
def t2923 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2923_ok : checkTreeNode 11 72 6 [1,0,3,5,0,4,2,0,0,0] [] [] t2923 = true := by
  decide +kernel
def t2922 : CertTree := (.conflictDup 0 2 5 7)
theorem t2922_ok : checkTreeNode 11 72 6 [1,5,3,0,0,4,2,0,0,0] [] [] t2922 = true := by
  decide +kernel
def t2921 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t2921_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,2,0,0,0] [5] [] t2921 = true := by
  decide +kernel
def t2920 : CertTree := (.branch false t9536 [(1,t9537),(3,t9538),(5,t9539),(7,t9540),(8,t9541)])
theorem t2920_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,2,0,0,5] [] [] t2920 = true := by
  dsimp only [t2920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9536_ok,t9537_ok,t9538_ok,t9539_ok,t9540_ok,t9541_ok]
  decide +kernel
def t2919 : CertTree := (.branch false t9530 [(1,t9531),(3,t9532),(5,t9533),(7,t9534),(9,t9535)])
theorem t2919_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,2,0,5,0] [] [] t2919 = true := by
  dsimp only [t2919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9530_ok,t9531_ok,t9532_ok,t9533_ok,t9534_ok,t9535_ok]
  decide +kernel
def t2918 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2918_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,2,5,0,0] [] [] t2918 = true := by
  decide +kernel
def t2917 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2917_ok : checkTreeNode 11 72 6 [1,0,3,0,4,5,2,0,0,0] [] [] t2917 = true := by
  decide +kernel
def t2916 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2916_ok : checkTreeNode 11 72 6 [1,0,3,5,4,0,2,0,0,0] [] [] t2916 = true := by
  decide +kernel
def t2915 : CertTree := (.advance 0 2 t9529)
theorem t2915_ok : checkTreeNode 11 72 6 [1,5,3,0,4,0,2,0,0,0] [] [] t2915 = true := by
  dsimp only [t2915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9529_ok]
  decide +kernel
def t2914 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2914_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,2,0,0,0] [5] [] t2914 = true := by
  decide +kernel
def t625 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t625_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,2,4,0,0] [] [] t625 = true := by
  decide +kernel
def t624 : CertTree := (.branch false t2921 [(1,t2922),(3,t2923),(4,t2924),(7,t2925),(8,t2926),(9,t2927)])
theorem t624_ok : checkTreeNode 11 72 5 [1,0,3,0,0,4,2,0,0,0] [] [] t624 = true := by
  dsimp only [t624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2921_ok,t2922_ok,t2923_ok,t2924_ok,t2925_ok,t2926_ok,t2927_ok]
  decide +kernel
def t623 : CertTree := (.branch false t2914 [(1,t2915),(3,t2916),(5,t2917),(7,t2918),(8,t2919),(9,t2920)])
theorem t623_ok : checkTreeNode 11 72 5 [1,0,3,0,4,0,2,0,0,0] [] [] t623 = true := by
  dsimp only [t623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2914_ok,t2915_ok,t2916_ok,t2917_ok,t2918_ok,t2919_ok,t2920_ok]
  decide +kernel
end Pure11L72
