import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188000 : CertTree := (.conflictDup 4 7 7 9)
theorem t188000_ok : checkTreeNode 11 72 13 [1,3,5,0,7,12,2,11,10,6] [] [] t188000 = true := by
  decide +kernel
def t187999 : CertTree := (.conflictDup 1 5 7 10)
theorem t187999_ok : checkTreeNode 11 72 13 [1,3,5,12,7,0,2,11,10,6] [] [] t187999 = true := by
  decide +kernel
def t187998 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t187998_ok : checkTreeNode 11 72 13 [1,3,5,0,7,0,2,11,10,6] [12] [] t187998 = true := by
  decide +kernel
def t187997 : CertTree := (.dual 10000 [(1667,p 0x122106),(6666,p 0x2108)] [])
theorem t187997_ok : checkTreeNode 11 72 13 [1,3,5,0,7,11,2,12,10,6] [] [] t187997 = true := by
  decide +kernel
def t187996 : CertTree := (.conflictDup 1 4 4 7)
theorem t187996_ok : checkTreeNode 11 72 13 [1,3,5,12,7,11,2,0,10,6] [] [] t187996 = true := by
  decide +kernel
def t187995 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t187995_ok : checkTreeNode 11 72 13 [1,3,5,0,7,11,2,0,10,6] [12] [] t187995 = true := by
  decide +kernel
def t157173 : CertTree := (.branch false t187998 [(3,t187999),(5,t188000)])
theorem t157173_ok : checkTreeNode 11 72 12 [1,3,5,0,7,0,2,11,10,6] [] [] t157173 = true := by
  dsimp only [t157173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187998_ok,t187999_ok,t188000_ok]
  decide +kernel
def t157172 : CertTree := (.branch false t187995 [(3,t187996),(7,t187997)])
theorem t157172_ok : checkTreeNode 11 72 12 [1,3,5,0,7,11,2,0,10,6] [] [] t157172 = true := by
  dsimp only [t157172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187995_ok,t187996_ok,t187997_ok]
  decide +kernel
def t157171 : CertTree := (.conflictDup 2 4 8 10)
theorem t157171_ok : checkTreeNode 11 72 12 [1,3,5,11,7,0,2,0,10,6] [] [] t157171 = true := by
  decide +kernel
def t157170 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157170_ok : checkTreeNode 11 72 12 [1,3,5,0,7,0,2,0,10,6] [11] [] t157170 = true := by
  decide +kernel
def t157169 : CertTree := (.dual 11 [(1,p 0x44731458a41852082902),(3,p 0x73182108)] [])
theorem t157169_ok : checkTreeNode 11 72 12 [1,3,5,0,6,0,2,11,10,7] [] [] t157169 = true := by
  decide +kernel
def t157168 : CertTree := (.conflictDup 4 6 8 10)
theorem t157168_ok : checkTreeNode 11 72 12 [1,3,5,0,6,11,2,0,10,7] [] [] t157168 = true := by
  decide +kernel
def t157167 : CertTree := (.conflictDup 3 5 8 10)
theorem t157167_ok : checkTreeNode 11 72 12 [1,3,5,11,6,0,2,0,10,7] [] [] t157167 = true := by
  decide +kernel
def t157166 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157166_ok : checkTreeNode 11 72 12 [1,3,5,0,6,0,2,0,10,7] [11] [] t157166 = true := by
  decide +kernel
def t120131 : CertTree := (.branch false t157170 [(3,t157171),(5,t157172),(7,t157173)])
theorem t120131_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,2,0,10,6] [] [] t120131 = true := by
  dsimp only [t120131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157170_ok,t157171_ok,t157172_ok,t157173_ok]
  decide +kernel
def t120130 : CertTree := (.dual 2 [(1,p 0x1294873182108),(1,p 0x94a42108)] [])
theorem t120130_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,2,10,0,6] [] [] t120130 = true := by
  decide +kernel
def t120129 : CertTree := (.dual 2 [(1,p 0x1344841c2108),(1,p 0x94a42108)] [])
theorem t120129_ok : checkTreeNode 11 72 11 [1,3,5,0,7,10,2,0,0,6] [] [] t120129 = true := by
  decide +kernel
def t120128 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t120128_ok : checkTreeNode 11 72 11 [1,3,5,10,7,0,2,0,0,6] [] [] t120128 = true := by
  decide +kernel
def t120127 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t120127_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,2,0,0,6] [10] [] t120127 = true := by
  decide +kernel
def t120126 : CertTree := (.branch false t157166 [(3,t157167),(5,t157168),(7,t157169)])
theorem t120126_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,2,0,10,7] [] [] t120126 = true := by
  dsimp only [t120126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157166_ok,t157167_ok,t157168_ok,t157169_ok]
  decide +kernel
def t120125 : CertTree := (.dual 11 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x1294873182108)] [])
theorem t120125_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,2,10,0,7] [] [] t120125 = true := by
  decide +kernel
def t120124 : CertTree := (.dual 10002 [(1429,p 0x2a992838841858a41842082102),(1428,p 0x1344841c2108)] [])
theorem t120124_ok : checkTreeNode 11 72 11 [1,3,5,0,6,10,2,0,0,7] [] [] t120124 = true := by
  decide +kernel
def t120123 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t120123_ok : checkTreeNode 11 72 11 [1,3,5,10,6,0,2,0,0,7] [] [] t120123 = true := by
  decide +kernel
def t120122 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t120122_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,2,0,0,7] [10] [] t120122 = true := by
  decide +kernel
def t81607 : CertTree := (.branch false t120127 [(3,t120128),(5,t120129),(7,t120130),(8,t120131)])
theorem t81607_ok : checkTreeNode 11 72 10 [1,3,5,0,7,0,2,0,0,6] [] [] t81607 = true := by
  dsimp only [t81607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120127_ok,t120128_ok,t120129_ok,t120130_ok,t120131_ok]
  decide +kernel
def t81606 : CertTree := (.branch false t120122 [(3,t120123),(5,t120124),(7,t120125),(8,t120126)])
theorem t81606_ok : checkTreeNode 11 72 10 [1,3,5,0,6,0,2,0,0,7] [] [] t81606 = true := by
  dsimp only [t81606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120122_ok,t120123_ok,t120124_ok,t120125_ok,t120126_ok]
  decide +kernel
def t47742 : CertTree := (.advance 0 3 t81607)
theorem t47742_ok : checkTreeNode 11 72 9 [1,3,5,0,7,0,2,0,0,6] [] [] t47742 = true := by
  dsimp only [t47742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81607_ok]
  decide +kernel
def t47741 : CertTree := (.advance 0 3 t81606)
theorem t47741_ok : checkTreeNode 11 72 9 [1,3,5,0,6,0,2,0,0,7] [] [] t47741 = true := by
  dsimp only [t47741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81606_ok]
  decide +kernel
def t24020 : CertTree := (.dual 2 [(1,p 0x1121071e5922106),(1,p 0x294a)] [])
theorem t24020_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,2,0,7,6] [] [] t24020 = true := by
  decide +kernel
def t24019 : CertTree := (.conflictDup 0 3 6 8)
theorem t24019_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,2,7,0,6] [] [] t24019 = true := by
  decide +kernel
def t24018 : CertTree := (.conflictDup 0 3 5 7)
theorem t24018_ok : checkTreeNode 11 72 8 [1,3,5,0,0,7,2,0,0,6] [] [] t24018 = true := by
  decide +kernel
def t24017 : CertTree := (.advance 1 3 t47742)
theorem t24017_ok : checkTreeNode 11 72 8 [1,3,5,0,7,0,2,0,0,6] [] [] t24017 = true := by
  dsimp only [t24017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47742_ok]
  decide +kernel
def t24016 : CertTree := (.dual 16 [(2,p 0x55529072278a520528c2944),(1,p 0x55121071e394a),(1,p 0x29291e294a)] [])
theorem t24016_ok : checkTreeNode 11 72 8 [1,3,5,7,0,0,2,0,0,6] [] [] t24016 = true := by
  decide +kernel
def t24015 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t24015_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,2,0,0,6] [7] [] t24015 = true := by
  decide +kernel
def t24014 : CertTree := (.advance 1 3 t47741)
theorem t24014_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,2,0,0,7] [] [] t24014 = true := by
  dsimp only [t24014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47741_ok]
  decide +kernel
def t24013 : CertTree := (.dual 10002 [(1429,p 0x152949264a0e44731458a41842082102),(1428,p 0xa52889083873182108),(5714,p 0x5294)] [])
theorem t24013_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,2,0,7,0] [] [] t24013 = true := by
  decide +kernel
def t24012 : CertTree := (.conflictDup 0 3 6 8)
theorem t24012_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,2,7,0,0] [] [] t24012 = true := by
  decide +kernel
def t24011 : CertTree := (.conflictDup 0 3 5 7)
theorem t24011_ok : checkTreeNode 11 72 8 [1,3,5,0,6,7,2,0,0,0] [] [] t24011 = true := by
  decide +kernel
def t24010 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t24010_ok : checkTreeNode 11 72 8 [1,3,5,7,6,0,2,0,0,0] [] [] t24010 = true := by
  decide +kernel
def t24009 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24009_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,2,0,0,0] [7] [] t24009 = true := by
  decide +kernel
def t9474 : CertTree := (.branch false t24015 [(3,t24016),(4,t24017),(5,t24018),(7,t24019),(8,t24020)])
theorem t9474_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,2,0,0,6] [] [] t9474 = true := by
  dsimp only [t9474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24015_ok,t24016_ok,t24017_ok,t24018_ok,t24019_ok,t24020_ok]
  decide +kernel
def t9473 : CertTree := (.dual 10 [(1,p 0x2a52924c941c79e58a41842082102),(1,p 0xa94a49121071e5922106),(2,p 0x2a529244841c7962108),(2,p 0xa528294a)] [])
theorem t9473_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,2,0,6,0] [] [] t9473 = true := by
  decide +kernel
def t9472 : CertTree := (.conflictDup 1 3 6 8)
theorem t9472_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,2,6,0,0] [] [] t9472 = true := by
  decide +kernel
def t9471 : CertTree := (.conflictDup 1 3 5 7)
theorem t9471_ok : checkTreeNode 11 72 7 [1,3,5,0,0,6,2,0,0,0] [] [] t9471 = true := by
  decide +kernel
def t9470 : CertTree := (.branch false t24009 [(3,t24010),(5,t24011),(7,t24012),(8,t24013),(9,t24014)])
theorem t9470_ok : checkTreeNode 11 72 7 [1,3,5,0,6,0,2,0,0,0] [] [] t9470 = true := by
  dsimp only [t9470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24009_ok,t24010_ok,t24011_ok,t24012_ok,t24013_ok,t24014_ok]
  decide +kernel
def t9469 : CertTree := (.dual 16 [(2,p 0x1555529072278a520528c2944),(1,p 0x1555121071e394a),(1,p 0x1529291e294a),(4,p 0x5294)] [])
theorem t9469_ok : checkTreeNode 11 72 7 [1,3,5,6,0,0,2,0,0,0] [] [] t9469 = true := by
  decide +kernel
def t9468 : CertTree := (.dual 30 [(1,p 0x55554a41caa278c41852082902),(2,p 0x55554a41c89e68a41842082102),(2,p 0x1554a42079a2908),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t9468_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,2,0,0,0] [6] [] t9468 = true := by
  decide +kernel
def t2900 : CertTree := (.branch false t9468 [(3,t9469),(4,t9470),(5,t9471),(7,t9472),(8,t9473),(9,t9474)])
theorem t2900_ok : checkTreeNode 11 72 6 [1,3,5,0,0,0,2,0,0,0] [] [] t2900 = true := by
  dsimp only [t2900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9468_ok,t9469_ok,t9470_ok,t9471_ok,t9472_ok,t9473_ok,t9474_ok]
  decide +kernel
end Pure11L72
