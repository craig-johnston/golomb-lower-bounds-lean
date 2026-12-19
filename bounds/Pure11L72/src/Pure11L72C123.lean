import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230568 : CertTree := (.conflictDup 3 7 7 10)
theorem t230568_ok : checkTreeNode 11 72 20 [1,6,8,3,13,10,2,19,4,5] [] [] t230568 = true := by
  decide +kernel
def t230567 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t230567_ok : checkTreeNode 11 72 20 [1,6,8,3,13,10,2,0,4,5] [19] [] t230567 = true := by
  decide +kernel
def t230566 : CertTree := (.conflictDup 1 5 7 10)
theorem t230566_ok : checkTreeNode 11 72 20 [1,5,9,3,13,8,2,19,4,7] [] [] t230566 = true := by
  decide +kernel
def t230565 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230565_ok : checkTreeNode 11 72 20 [1,5,9,3,13,8,2,0,4,7] [19] [] t230565 = true := by
  decide +kernel
def t230392 : CertTree := (.branch false t230567 [(7,t230568)])
theorem t230392_ok : checkTreeNode 11 72 19 [1,6,8,3,13,10,2,0,4,5] [] [] t230392 = true := by
  dsimp only [t230392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230567_ok,t230568_ok]
  decide +kernel
def t230391 : CertTree := (.branch false t230565 [(7,t230566)])
theorem t230391_ok : checkTreeNode 11 72 19 [1,5,9,3,13,8,2,0,4,7] [] [] t230391 = true := by
  dsimp only [t230391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230565_ok,t230566_ok]
  decide +kernel
def t229929 : CertTree := (.advance 0 4 t230392)
theorem t229929_ok : checkTreeNode 11 72 18 [1,6,8,3,13,10,2,0,4,5] [] [] t229929 = true := by
  dsimp only [t229929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230392_ok]
  decide +kernel
def t229928 : CertTree := (.advance 0 4 t230391)
theorem t229928_ok : checkTreeNode 11 72 18 [1,5,9,3,13,8,2,0,4,7] [] [] t229928 = true := by
  dsimp only [t229928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230391_ok]
  decide +kernel
def t228760 : CertTree := (.advance 1 4 t229929)
theorem t228760_ok : checkTreeNode 11 72 17 [1,6,8,3,13,10,2,0,4,5] [] [] t228760 = true := by
  dsimp only [t228760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229929_ok]
  decide +kernel
def t228759 : CertTree := (.advance 1 4 t229928)
theorem t228759_ok : checkTreeNode 11 72 17 [1,5,9,3,13,8,2,0,4,7] [] [] t228759 = true := by
  dsimp only [t228759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229928_ok]
  decide +kernel
def t226321 : CertTree := (.advance 3 5 t228760)
theorem t226321_ok : checkTreeNode 11 72 16 [1,6,8,3,13,10,2,0,4,5] [] [] t226321 = true := by
  dsimp only [t226321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228760_ok]
  decide +kernel
def t226320 : CertTree := (.advance 3 5 t228759)
theorem t226320_ok : checkTreeNode 11 72 16 [1,5,9,3,13,8,2,0,4,7] [] [] t226320 = true := by
  dsimp only [t226320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228759_ok]
  decide +kernel
def t221425 : CertTree := (.conflictDup 2 4 7 9)
theorem t221425_ok : checkTreeNode 11 72 15 [1,6,14,3,8,10,2,13,4,5] [] [] t221425 = true := by
  decide +kernel
def t221424 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221424_ok : checkTreeNode 11 72 15 [1,6,0,3,8,10,2,13,4,5] [14] [] t221424 = true := by
  decide +kernel
def t221423 : CertTree := (.advance 0 3 t226321)
theorem t221423_ok : checkTreeNode 11 72 15 [1,6,8,3,13,10,2,0,4,5] [] [] t221423 = true := by
  dsimp only [t221423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226321_ok]
  decide +kernel
def t221422 : CertTree := (.advance 0 3 t226320)
theorem t221422_ok : checkTreeNode 11 72 15 [1,5,9,3,13,8,2,0,4,7] [] [] t221422 = true := by
  dsimp only [t221422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226320_ok]
  decide +kernel
def t210152 : CertTree := (.conflictDup 0 4 7 10)
theorem t210152_ok : checkTreeNode 11 72 14 [1,11,7,3,0,6,2,13,4,5] [] [] t210152 = true := by
  decide +kernel
def t210151 : CertTree := (.conflictDup 1 4 4 7)
theorem t210151_ok : checkTreeNode 11 72 14 [1,11,7,3,13,6,2,0,4,5] [] [] t210151 = true := by
  decide +kernel
def t210150 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210150_ok : checkTreeNode 11 72 14 [1,11,7,3,0,6,2,0,4,5] [13] [] t210150 = true := by
  decide +kernel
def t210149 : CertTree := (.conflictDup 4 6 6 10)
theorem t210149_ok : checkTreeNode 11 72 14 [1,6,0,3,8,13,2,10,4,5] [] [] t210149 = true := by
  decide +kernel
def t210148 : CertTree := (.conflictDup 1 3 7 10)
theorem t210148_ok : checkTreeNode 11 72 14 [1,6,13,3,8,0,2,10,4,5] [] [] t210148 = true := by
  decide +kernel
def t210147 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210147_ok : checkTreeNode 11 72 14 [1,6,0,3,8,0,2,10,4,5] [13] [] t210147 = true := by
  decide +kernel
def t210146 : CertTree := (.branch false t221424 [(2,t221425)])
theorem t210146_ok : checkTreeNode 11 72 14 [1,6,0,3,8,10,2,13,4,5] [] [] t210146 = true := by
  dsimp only [t210146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221424_ok,t221425_ok]
  decide +kernel
def t210145 : CertTree := (.conflictDup 0 3 4 7)
theorem t210145_ok : checkTreeNode 11 72 14 [1,6,13,3,8,10,2,0,4,5] [] [] t210145 = true := by
  decide +kernel
def t210144 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t210144_ok : checkTreeNode 11 72 14 [1,6,0,3,8,10,2,0,4,5] [13] [] t210144 = true := by
  decide +kernel
def t210143 : CertTree := (.conflictDup 1 4 7 9)
theorem t210143_ok : checkTreeNode 11 72 14 [1,6,8,3,0,10,2,13,4,5] [] [] t210143 = true := by
  decide +kernel
def t210142 : CertTree := (.advance 1 3 t221423)
theorem t210142_ok : checkTreeNode 11 72 14 [1,6,8,3,13,10,2,0,4,5] [] [] t210142 = true := by
  dsimp only [t210142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221423_ok]
  decide +kernel
def t210141 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210141_ok : checkTreeNode 11 72 14 [1,6,8,3,0,10,2,0,4,5] [13] [] t210141 = true := by
  decide +kernel
def t210140 : CertTree := (.conflictDup 4 6 7 9)
theorem t210140_ok : checkTreeNode 11 72 14 [1,5,0,3,9,8,2,13,4,7] [] [] t210140 = true := by
  decide +kernel
def t210139 : CertTree := (.conflictDup 0 3 4 7)
theorem t210139_ok : checkTreeNode 11 72 14 [1,5,13,3,9,8,2,0,4,7] [] [] t210139 = true := by
  decide +kernel
def t210138 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210138_ok : checkTreeNode 11 72 14 [1,5,0,3,9,8,2,0,4,7] [13] [] t210138 = true := by
  decide +kernel
def t210137 : CertTree := (.conflictDup 1 4 7 9)
theorem t210137_ok : checkTreeNode 11 72 14 [1,5,9,3,0,8,2,13,4,7] [] [] t210137 = true := by
  decide +kernel
def t210136 : CertTree := (.advance 1 3 t221422)
theorem t210136_ok : checkTreeNode 11 72 14 [1,5,9,3,13,8,2,0,4,7] [] [] t210136 = true := by
  dsimp only [t210136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221422_ok]
  decide +kernel
def t210135 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210135_ok : checkTreeNode 11 72 14 [1,5,9,3,0,8,2,0,4,7] [13] [] t210135 = true := by
  decide +kernel
def t188179 : CertTree := (.branch false t210150 [(4,t210151),(7,t210152)])
theorem t188179_ok : checkTreeNode 11 72 13 [1,11,7,3,0,6,2,0,4,5] [] [] t188179 = true := by
  dsimp only [t188179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210150_ok,t210151_ok,t210152_ok]
  decide +kernel
def t188178 : CertTree := (.conflictDup 4 7 7 10)
theorem t188178_ok : checkTreeNode 11 72 13 [1,6,0,3,11,8,2,12,4,5] [] [] t188178 = true := by
  decide +kernel
def t188177 : CertTree := (.conflictDup 1 4 4 7)
theorem t188177_ok : checkTreeNode 11 72 13 [1,6,12,3,11,8,2,0,4,5] [] [] t188177 = true := by
  decide +kernel
def t188176 : CertTree := (.dual 10000 [(682,p 0x15290714830841442083c618828c2),(227,p 0x15290714830841442082c518820c2)] [])
theorem t188176_ok : checkTreeNode 11 72 13 [1,6,0,3,11,8,2,0,4,5] [12] [] t188176 = true := by
  decide +kernel
def t188175 : CertTree := (.conflictDup 0 4 7 10)
theorem t188175_ok : checkTreeNode 11 72 13 [1,6,11,3,0,8,2,12,4,5] [] [] t188175 = true := by
  decide +kernel
def t188174 : CertTree := (.conflictDup 1 4 4 6)
theorem t188174_ok : checkTreeNode 11 72 13 [1,6,11,3,12,8,2,0,4,5] [] [] t188174 = true := by
  decide +kernel
def t188173 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188173_ok : checkTreeNode 11 72 13 [1,6,11,3,0,8,2,0,4,5] [12] [] t188173 = true := by
  decide +kernel
def t188172 : CertTree := (.branch false t210147 [(2,t210148),(5,t210149)])
theorem t188172_ok : checkTreeNode 11 72 13 [1,6,0,3,8,0,2,10,4,5] [] [] t188172 = true := by
  dsimp only [t188172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210147_ok,t210148_ok,t210149_ok]
  decide +kernel
def t188171 : CertTree := (.branch false t210144 [(2,t210145),(7,t210146)])
theorem t188171_ok : checkTreeNode 11 72 13 [1,6,0,3,8,10,2,0,4,5] [] [] t188171 = true := by
  dsimp only [t188171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210144_ok,t210145_ok,t210146_ok]
  decide +kernel
def t188170 : CertTree := (.branch false t210141 [(4,t210142),(7,t210143)])
theorem t188170_ok : checkTreeNode 11 72 13 [1,6,8,3,0,10,2,0,4,5] [] [] t188170 = true := by
  dsimp only [t188170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210141_ok,t210142_ok,t210143_ok]
  decide +kernel
def t188169 : CertTree := (.conflictDup 4 6 7 9)
theorem t188169_ok : checkTreeNode 11 72 13 [1,8,0,3,11,5,2,12,4,6] [] [] t188169 = true := by
  decide +kernel
def t188168 : CertTree := (.conflictDup 0 3 3 7)
theorem t188168_ok : checkTreeNode 11 72 13 [1,8,12,3,11,5,2,0,4,6] [] [] t188168 = true := by
  decide +kernel
def t188167 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188167_ok : checkTreeNode 11 72 13 [1,8,0,3,11,5,2,0,4,6] [12] [] t188167 = true := by
  decide +kernel
def t188166 : CertTree := (.conflictDup 1 4 7 10)
theorem t188166_ok : checkTreeNode 11 72 13 [1,8,11,3,0,5,2,12,4,6] [] [] t188166 = true := by
  decide +kernel
def t188165 : CertTree := (.conflictDup 1 3 4 7)
theorem t188165_ok : checkTreeNode 11 72 13 [1,8,11,3,12,5,2,0,4,6] [] [] t188165 = true := by
  decide +kernel
def t188164 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t188164_ok : checkTreeNode 11 72 13 [1,8,11,3,0,5,2,0,4,6] [12] [] t188164 = true := by
  decide +kernel
def t188163 : CertTree := (.branch false t210138 [(2,t210139),(7,t210140)])
theorem t188163_ok : checkTreeNode 11 72 13 [1,5,0,3,9,8,2,0,4,7] [] [] t188163 = true := by
  dsimp only [t188163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210138_ok,t210139_ok,t210140_ok]
  decide +kernel
def t188162 : CertTree := (.branch false t210135 [(4,t210136),(7,t210137)])
theorem t188162_ok : checkTreeNode 11 72 13 [1,5,9,3,0,8,2,0,4,7] [] [] t188162 = true := by
  dsimp only [t188162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210135_ok,t210136_ok,t210137_ok]
  decide +kernel
def t157606 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t157606_ok : checkTreeNode 11 72 12 [1,0,7,3,0,6,2,11,4,5] [] [] t157606 = true := by
  decide +kernel
def t157605 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t157605_ok : checkTreeNode 11 72 12 [1,0,7,3,11,6,2,0,4,5] [] [] t157605 = true := by
  decide +kernel
def t157604 : CertTree := (.advance 0 2 t188179)
theorem t157604_ok : checkTreeNode 11 72 12 [1,11,7,3,0,6,2,0,4,5] [] [] t157604 = true := by
  dsimp only [t157604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188179_ok]
  decide +kernel
def t157603 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157603_ok : checkTreeNode 11 72 12 [1,0,7,3,0,6,2,0,4,5] [11] [] t157603 = true := by
  decide +kernel
def t157602 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t157602_ok : checkTreeNode 11 72 12 [1,6,0,3,0,8,2,11,4,5] [] [] t157602 = true := by
  decide +kernel
def t157601 : CertTree := (.branch false t188176 [(2,t188177),(7,t188178)])
theorem t157601_ok : checkTreeNode 11 72 12 [1,6,0,3,11,8,2,0,4,5] [] [] t157601 = true := by
  dsimp only [t157601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188176_ok,t188177_ok,t188178_ok]
  decide +kernel
def t157600 : CertTree := (.branch false t188173 [(4,t188174),(7,t188175)])
theorem t157600_ok : checkTreeNode 11 72 12 [1,6,11,3,0,8,2,0,4,5] [] [] t157600 = true := by
  dsimp only [t157600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188173_ok,t188174_ok,t188175_ok]
  decide +kernel
def t157599 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t157599_ok : checkTreeNode 11 72 12 [1,6,0,3,0,8,2,0,4,5] [11] [] t157599 = true := by
  decide +kernel
def t157598 : CertTree := (.advance 6 8 t188172)
theorem t157598_ok : checkTreeNode 11 72 12 [1,6,0,3,8,0,2,10,4,5] [] [] t157598 = true := by
  dsimp only [t157598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188172_ok]
  decide +kernel
def t157597 : CertTree := (.advance 5 7 t188171)
theorem t157597_ok : checkTreeNode 11 72 12 [1,6,0,3,8,10,2,0,4,5] [] [] t157597 = true := by
  dsimp only [t157597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188171_ok]
  decide +kernel
def t157596 : CertTree := (.advance 5 7 t188170)
theorem t157596_ok : checkTreeNode 11 72 12 [1,6,8,3,0,10,2,0,4,5] [] [] t157596 = true := by
  dsimp only [t157596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188170_ok]
  decide +kernel
def t157595 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t157595_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,2,11,4,6] [] [] t157595 = true := by
  decide +kernel
def t157594 : CertTree := (.branch false t188167 [(2,t188168),(7,t188169)])
theorem t157594_ok : checkTreeNode 11 72 12 [1,8,0,3,11,5,2,0,4,6] [] [] t157594 = true := by
  dsimp only [t157594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188167_ok,t188168_ok,t188169_ok]
  decide +kernel
def t157593 : CertTree := (.branch false t188164 [(4,t188165),(7,t188166)])
theorem t157593_ok : checkTreeNode 11 72 12 [1,8,11,3,0,5,2,0,4,6] [] [] t157593 = true := by
  dsimp only [t157593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188164_ok,t188165_ok,t188166_ok]
  decide +kernel
def t157592 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t157592_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,2,0,4,6] [11] [] t157592 = true := by
  decide +kernel
def t157591 : CertTree := (.advance 3 5 t188163)
theorem t157591_ok : checkTreeNode 11 72 12 [1,5,0,3,9,8,2,0,4,7] [] [] t157591 = true := by
  dsimp only [t157591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188163_ok]
  decide +kernel
def t157590 : CertTree := (.advance 2 4 t188162)
theorem t157590_ok : checkTreeNode 11 72 12 [1,5,9,3,0,8,2,0,4,7] [] [] t157590 = true := by
  dsimp only [t157590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188162_ok]
  decide +kernel
def t157589 : CertTree := (.conflictDup 1 3 7 9)
theorem t157589_ok : checkTreeNode 11 72 12 [1,5,10,3,0,7,2,11,4,8] [] [] t157589 = true := by
  decide +kernel
def t157588 : CertTree := (.conflictDup 1 4 4 6)
theorem t157588_ok : checkTreeNode 11 72 12 [1,5,10,3,11,7,2,0,4,8] [] [] t157588 = true := by
  decide +kernel
def t157587 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157587_ok : checkTreeNode 11 72 12 [1,5,10,3,0,7,2,0,4,8] [11] [] t157587 = true := by
  decide +kernel
def t120599 : CertTree := (.branch false t157603 [(1,t157604),(4,t157605),(7,t157606)])
theorem t120599_ok : checkTreeNode 11 72 11 [1,0,7,3,0,6,2,0,4,5] [] [] t120599 = true := by
  dsimp only [t120599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157603_ok,t157604_ok,t157605_ok,t157606_ok]
  decide +kernel
def t120598 : CertTree := (.branch false t157599 [(2,t157600),(4,t157601),(7,t157602)])
theorem t120598_ok : checkTreeNode 11 72 11 [1,6,0,3,0,8,2,0,4,5] [] [] t120598 = true := by
  dsimp only [t120598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157599_ok,t157600_ok,t157601_ok,t157602_ok]
  decide +kernel
def t120597 : CertTree := (.advance 3 5 t157598)
theorem t120597_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,2,10,4,5] [] [] t120597 = true := by
  dsimp only [t120597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157598_ok]
  decide +kernel
def t120596 : CertTree := (.advance 3 5 t157597)
theorem t120596_ok : checkTreeNode 11 72 11 [1,6,0,3,8,10,2,0,4,5] [] [] t120596 = true := by
  dsimp only [t120596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157597_ok]
  decide +kernel
def t120595 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t120595_ok : checkTreeNode 11 72 11 [1,6,10,3,8,0,2,0,4,5] [] [] t120595 = true := by
  decide +kernel
def t120594 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t120594_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,2,0,4,5] [10] [] t120594 = true := by
  decide +kernel
def t120593 : CertTree := (.conflictDup 1 3 7 9)
theorem t120593_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,2,10,4,5] [] [] t120593 = true := by
  decide +kernel
def t120592 : CertTree := (.advance 2 4 t157596)
theorem t120592_ok : checkTreeNode 11 72 11 [1,6,8,3,0,10,2,0,4,5] [] [] t120592 = true := by
  dsimp only [t120592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157596_ok]
  decide +kernel
def t120591 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t120591_ok : checkTreeNode 11 72 11 [1,6,8,3,10,0,2,0,4,5] [] [] t120591 = true := by
  decide +kernel
def t120590 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t120590_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,2,0,4,5] [10] [] t120590 = true := by
  decide +kernel
def t120589 : CertTree := (.branch false t157592 [(2,t157593),(4,t157594),(7,t157595)])
theorem t120589_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,2,0,4,6] [] [] t120589 = true := by
  dsimp only [t120589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157592_ok,t157593_ok,t157594_ok,t157595_ok]
  decide +kernel
def t120588 : CertTree := (.advance 8 10 t157591)
theorem t120588_ok : checkTreeNode 11 72 11 [1,5,0,3,9,8,2,0,4,7] [] [] t120588 = true := by
  dsimp only [t120588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157591_ok]
  decide +kernel
def t120587 : CertTree := (.advance 8 10 t157590)
theorem t120587_ok : checkTreeNode 11 72 11 [1,5,9,3,0,8,2,0,4,7] [] [] t120587 = true := by
  dsimp only [t120587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157590_ok]
  decide +kernel
def t120586 : CertTree := (.conflictDup 6 8 8 10)
theorem t120586_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,2,10,4,8] [] [] t120586 = true := by
  decide +kernel
def t120585 : CertTree := (.dual 9998 [(345,p 0x1529071483094144a083c718838c2),(689,p 0x54a41c4a0c2c418820c2)] [])
theorem t120585_ok : checkTreeNode 11 72 11 [1,5,0,3,10,7,2,0,4,8] [] [] t120585 = true := by
  decide +kernel
def t120584 : CertTree := (.branch false t157587 [(4,t157588),(7,t157589)])
theorem t120584_ok : checkTreeNode 11 72 11 [1,5,10,3,0,7,2,0,4,8] [] [] t120584 = true := by
  dsimp only [t120584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157587_ok,t157588_ok,t157589_ok]
  decide +kernel
def t120583 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120583_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,2,0,4,8] [10] [] t120583 = true := by
  decide +kernel
def t82057 : CertTree := (.advance 2 4 t120599)
theorem t82057_ok : checkTreeNode 11 72 10 [1,0,7,3,0,6,2,0,4,5] [] [] t82057 = true := by
  dsimp only [t82057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120599_ok]
  decide +kernel
def t82056 : CertTree := (.advance 5 7 t120598)
theorem t82056_ok : checkTreeNode 11 72 10 [1,6,0,3,0,8,2,0,4,5] [] [] t82056 = true := by
  dsimp only [t82056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120598_ok]
  decide +kernel
def t82055 : CertTree := (.branch false t120594 [(2,t120595),(5,t120596),(7,t120597)])
theorem t82055_ok : checkTreeNode 11 72 10 [1,6,0,3,8,0,2,0,4,5] [] [] t82055 = true := by
  dsimp only [t82055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120594_ok,t120595_ok,t120596_ok,t120597_ok]
  decide +kernel
def t82054 : CertTree := (.branch false t120590 [(4,t120591),(5,t120592),(7,t120593)])
theorem t82054_ok : checkTreeNode 11 72 10 [1,6,8,3,0,0,2,0,4,5] [] [] t82054 = true := by
  dsimp only [t82054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120590_ok,t120591_ok,t120592_ok,t120593_ok]
  decide +kernel
def t82053 : CertTree := (.advance 8 10 t120589)
theorem t82053_ok : checkTreeNode 11 72 10 [1,8,0,3,0,5,2,0,4,6] [] [] t82053 = true := by
  dsimp only [t82053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120589_ok]
  decide +kernel
def t82052 : CertTree := (.conflictDup 5 7 8 10)
theorem t82052_ok : checkTreeNode 11 72 10 [1,5,0,3,0,9,2,8,4,7] [] [] t82052 = true := by
  decide +kernel
def t82051 : CertTree := (.conflictDup 3 5 7 9)
theorem t82051_ok : checkTreeNode 11 72 10 [1,5,0,3,9,0,2,8,4,7] [] [] t82051 = true := by
  decide +kernel
def t82050 : CertTree := (.conflictDup 2 4 7 9)
theorem t82050_ok : checkTreeNode 11 72 10 [1,5,9,3,0,0,2,8,4,7] [] [] t82050 = true := by
  decide +kernel
def t82049 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t82049_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,2,8,4,7] [9] [] t82049 = true := by
  decide +kernel
def t82048 : CertTree := (.conflictDup 6 8 8 10)
theorem t82048_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,2,9,4,7] [] [] t82048 = true := by
  decide +kernel
def t82047 : CertTree := (.advance 5 7 t120588)
theorem t82047_ok : checkTreeNode 11 72 10 [1,5,0,3,9,8,2,0,4,7] [] [] t82047 = true := by
  dsimp only [t82047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120588_ok]
  decide +kernel
def t82046 : CertTree := (.advance 5 7 t120587)
theorem t82046_ok : checkTreeNode 11 72 10 [1,5,9,3,0,8,2,0,4,7] [] [] t82046 = true := by
  dsimp only [t82046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120587_ok]
  decide +kernel
def t82045 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t82045_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,2,0,4,7] [9] [] t82045 = true := by
  decide +kernel
def t82044 : CertTree := (.branch false t120583 [(2,t120584),(4,t120585),(7,t120586)])
theorem t82044_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,2,0,4,8] [] [] t82044 = true := by
  dsimp only [t82044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120583_ok,t120584_ok,t120585_ok,t120586_ok]
  decide +kernel
def t48174 : CertTree := (.advance 8 10 t82057)
theorem t48174_ok : checkTreeNode 11 72 9 [1,0,7,3,0,6,2,0,4,5] [] [] t48174 = true := by
  dsimp only [t48174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82057_ok]
  decide +kernel
def t48173 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t48173_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,2,8,4,5] [] [] t48173 = true := by
  decide +kernel
def t48172 : CertTree := (.advance 8 10 t82056)
theorem t48172_ok : checkTreeNode 11 72 9 [1,6,0,3,0,8,2,0,4,5] [] [] t48172 = true := by
  dsimp only [t48172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82056_ok]
  decide +kernel
def t48171 : CertTree := (.advance 8 10 t82055)
theorem t48171_ok : checkTreeNode 11 72 9 [1,6,0,3,8,0,2,0,4,5] [] [] t48171 = true := by
  dsimp only [t48171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82055_ok]
  decide +kernel
def t48170 : CertTree := (.advance 8 10 t82054)
theorem t48170_ok : checkTreeNode 11 72 9 [1,6,8,3,0,0,2,0,4,5] [] [] t48170 = true := by
  dsimp only [t48170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82054_ok]
  decide +kernel
def t48169 : CertTree := (.dual 8 [(1,p 0x54a41c89e31482c418820c2),(1,p 0x10840d2c529018c6)] [])
theorem t48169_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,2,0,4,5] [8] [] t48169 = true := by
  decide +kernel
def t48168 : CertTree := (.conflictDup 6 8 8 10)
theorem t48168_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,2,8,4,6] [] [] t48168 = true := by
  decide +kernel
def t48167 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t48167_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,2,0,4,6] [] [] t48167 = true := by
  decide +kernel
def t48166 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48166_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,2,0,4,6] [] [] t48166 = true := by
  decide +kernel
def t48165 : CertTree := (.advance 0 2 t82053)
theorem t48165_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,2,0,4,6] [] [] t48165 = true := by
  dsimp only [t48165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82053_ok]
  decide +kernel
def t48164 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t48164_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,2,0,4,6] [8] [] t48164 = true := by
  decide +kernel
def t48163 : CertTree := (.branch false t82049 [(2,t82050),(4,t82051),(5,t82052)])
theorem t48163_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,2,8,4,7] [] [] t48163 = true := by
  dsimp only [t48163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82049_ok,t82050_ok,t82051_ok,t82052_ok]
  decide +kernel
def t48162 : CertTree := (.branch false t82045 [(2,t82046),(4,t82047),(7,t82048)])
theorem t48162_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,2,0,4,7] [] [] t48162 = true := by
  dsimp only [t48162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82045_ok,t82046_ok,t82047_ok,t82048_ok]
  decide +kernel
def t48161 : CertTree := (.conflictDup 3 5 8 10)
theorem t48161_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,2,0,4,7] [] [] t48161 = true := by
  decide +kernel
def t48160 : CertTree := (.conflictDup 2 4 8 10)
theorem t48160_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,2,0,4,7] [] [] t48160 = true := by
  decide +kernel
def t48159 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48159_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,2,0,4,7] [8] [] t48159 = true := by
  decide +kernel
def t48158 : CertTree := (.advance 5 7 t82044)
theorem t48158_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,2,0,4,8] [] [] t48158 = true := by
  dsimp only [t48158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82044_ok]
  decide +kernel
def t48157 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t48157_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,2,8,4,0] [] [] t48157 = true := by
  decide +kernel
def t48156 : CertTree := (.dual 10002 [(833,p 0x2a529254941c4a0c24418820c2),(834,p 0x2a52924c941c420c24418820c2)] [])
theorem t48156_ok : checkTreeNode 11 72 9 [1,5,0,3,8,7,2,0,4,0] [] [] t48156 = true := by
  decide +kernel
def t48155 : CertTree := (.dual 10002 [(833,p 0x1529492a4a0e25061e3948),(834,p 0x152949264a0e21061e3948)] [])
theorem t48155_ok : checkTreeNode 11 72 9 [1,5,8,3,0,7,2,0,4,0] [] [] t48155 = true := by
  decide +kernel
def t48154 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t48154_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,2,0,4,0] [8] [] t48154 = true := by
  decide +kernel
def t24282 : CertTree := (.conflictDup 6 8 8 10)
theorem t24282_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,2,7,4,5] [] [] t24282 = true := by
  decide +kernel
def t24281 : CertTree := (.dual 10001 [(313,p 0x2a520e290614828941079a3082),(312,p 0x15290714830a41479a3082),(1875,p 0x842038a1082)] [])
theorem t24281_ok : checkTreeNode 11 72 8 [1,0,0,3,7,6,2,0,4,5] [] [] t24281 = true := by
  decide +kernel
def t24280 : CertTree := (.advance 5 7 t48174)
theorem t24280_ok : checkTreeNode 11 72 8 [1,0,7,3,0,6,2,0,4,5] [] [] t24280 = true := by
  dsimp only [t24280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48174_ok]
  decide +kernel
def t24279 : CertTree := (.conflictDup 0 2 5 7)
theorem t24279_ok : checkTreeNode 11 72 8 [1,7,0,3,0,6,2,0,4,5] [] [] t24279 = true := by
  decide +kernel
def t24278 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t24278_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,2,0,4,5] [7] [] t24278 = true := by
  decide +kernel
def t24277 : CertTree := (.branch false t48169 [(2,t48170),(4,t48171),(5,t48172),(7,t48173)])
theorem t24277_ok : checkTreeNode 11 72 8 [1,6,0,3,0,0,2,0,4,5] [] [] t24277 = true := by
  dsimp only [t24277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48169_ok,t48170_ok,t48171_ok,t48172_ok,t48173_ok]
  decide +kernel
def t24276 : CertTree := (.branch false t48164 [(1,t48165),(2,t48166),(4,t48167),(7,t48168)])
theorem t24276_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,2,0,4,6] [] [] t24276 = true := by
  dsimp only [t24276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48164_ok,t48165_ok,t48166_ok,t48167_ok,t48168_ok]
  decide +kernel
def t24275 : CertTree := (.dual 10000 [(1000,p 0x99062883105962882),(333,p 0x48a1082),(334,p 0x38a1082),(333,p 0xa1082)] [])
theorem t24275_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,2,7,4,6] [] [] t24275 = true := by
  decide +kernel
def t24274 : CertTree := (.dual 9998 [(714,p 0x15290714830a4147922082),(1429,p 0x842038a1082),(1428,p 0x38a1082),(715,p 0x18c6)] [])
theorem t24274_ok : checkTreeNode 11 72 8 [1,0,0,3,5,7,2,0,4,6] [] [] t24274 = true := by
  decide +kernel
def t24273 : CertTree := (.conflictDup 2 4 8 10)
theorem t24273_ok : checkTreeNode 11 72 8 [1,0,7,3,5,0,2,0,4,6] [] [] t24273 = true := by
  decide +kernel
def t24272 : CertTree := (.conflictDup 0 2 3 5)
theorem t24272_ok : checkTreeNode 11 72 8 [1,7,0,3,5,0,2,0,4,6] [] [] t24272 = true := by
  decide +kernel
def t24271 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t24271_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,2,0,4,6] [7] [] t24271 = true := by
  decide +kernel
def t24270 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24270_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,2,7,4,6] [] [] t24270 = true := by
  decide +kernel
def t24269 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394818a3122082),(1,p 0xa1082)] [])
theorem t24269_ok : checkTreeNode 11 72 8 [1,0,5,3,0,7,2,0,4,6] [] [] t24269 = true := by
  decide +kernel
def t24268 : CertTree := (.conflictDup 3 5 8 10)
theorem t24268_ok : checkTreeNode 11 72 8 [1,0,5,3,7,0,2,0,4,6] [] [] t24268 = true := by
  decide +kernel
def t24267 : CertTree := (.conflictDup 0 2 2 4)
theorem t24267_ok : checkTreeNode 11 72 8 [1,7,5,3,0,0,2,0,4,6] [] [] t24267 = true := by
  decide +kernel
def t24266 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24266_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,2,0,4,6] [7] [] t24266 = true := by
  decide +kernel
def t24265 : CertTree := (.branch false t48159 [(2,t48160),(4,t48161),(5,t48162),(7,t48163)])
theorem t24265_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,2,0,4,7] [] [] t24265 = true := by
  dsimp only [t24265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48159_ok,t48160_ok,t48161_ok,t48162_ok,t48163_ok]
  decide +kernel
def t24264 : CertTree := (.dual 10002 [(1176,p 0x15294914a40a51c99e39482c418820c2),(295,p 0x15294914a40a51c796294824418820c2),(588,p 0x152949162948)] [])
theorem t24264_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,2,7,4,0] [] [] t24264 = true := by
  decide +kernel
def t24263 : CertTree := (.branch false t48154 [(2,t48155),(4,t48156),(7,t48157),(9,t48158)])
theorem t24263_ok : checkTreeNode 11 72 8 [1,5,0,3,0,7,2,0,4,0] [] [] t24263 = true := by
  dsimp only [t24263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48154_ok,t48155_ok,t48156_ok,t48157_ok,t48158_ok]
  decide +kernel
def t24262 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t24262_ok : checkTreeNode 11 72 8 [1,5,0,3,7,0,2,0,4,0] [] [] t24262 = true := by
  decide +kernel
def t24261 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24261_ok : checkTreeNode 11 72 8 [1,5,7,3,0,0,2,0,4,0] [] [] t24261 = true := by
  decide +kernel
def t24260 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t24260_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,2,0,4,0] [7] [] t24260 = true := by
  decide +kernel
def t9650 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t9650_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,2,6,4,5] [] [] t9650 = true := by
  decide +kernel
def t9649 : CertTree := (.branch false t24278 [(1,t24279),(2,t24280),(4,t24281),(7,t24282)])
theorem t9649_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,2,0,4,5] [] [] t9649 = true := by
  dsimp only [t9649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24278_ok,t24279_ok,t24280_ok,t24281_ok,t24282_ok]
  decide +kernel
def t9648 : CertTree := (.conflictDup 3 5 8 10)
theorem t9648_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,2,0,4,5] [] [] t9648 = true := by
  decide +kernel
def t9647 : CertTree := (.conflictDup 2 4 8 10)
theorem t9647_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,2,0,4,5] [] [] t9647 = true := by
  decide +kernel
def t9646 : CertTree := (.advance 0 2 t24277)
theorem t9646_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,2,0,4,5] [] [] t9646 = true := by
  dsimp only [t9646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24277_ok]
  decide +kernel
def t9645 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t9645_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,2,0,4,5] [6] [] t9645 = true := by
  decide +kernel
def t9644 : CertTree := (.advance 5 7 t24276)
theorem t9644_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,2,0,4,6] [] [] t9644 = true := by
  dsimp only [t9644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24276_ok]
  decide +kernel
def t9643 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9643_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,2,6,4,0] [] [] t9643 = true := by
  decide +kernel
def t9642 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t9642_ok : checkTreeNode 11 72 7 [1,0,0,3,6,5,2,0,4,0] [] [] t9642 = true := by
  decide +kernel
def t9641 : CertTree := (.dual 10008 [(152,p 0x1529492a520e29062641481ca31e3882),(909,p 0x1529492a520e29061e394818a3122082),(1363,p 0x294a0a1082)] [])
theorem t9641_ok : checkTreeNode 11 72 7 [1,0,6,3,0,5,2,0,4,0] [] [] t9641 = true := by
  decide +kernel
def t9640 : CertTree := (.conflictDup 0 2 5 7)
theorem t9640_ok : checkTreeNode 11 72 7 [1,6,0,3,0,5,2,0,4,0] [] [] t9640 = true := by
  decide +kernel
def t9639 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9639_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,2,0,4,0] [6] [] t9639 = true := by
  decide +kernel
def t9638 : CertTree := (.branch false t24271 [(1,t24272),(2,t24273),(5,t24274),(7,t24275)])
theorem t9638_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,2,0,4,6] [] [] t9638 = true := by
  dsimp only [t9638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24271_ok,t24272_ok,t24273_ok,t24274_ok,t24275_ok]
  decide +kernel
def t9637 : CertTree := (.conflictDup 3 5 6 8)
theorem t9637_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,2,6,4,0] [] [] t9637 = true := by
  decide +kernel
def t9636 : CertTree := (.conflictDup 3 5 5 7)
theorem t9636_ok : checkTreeNode 11 72 7 [1,0,0,3,5,6,2,0,4,0] [] [] t9636 = true := by
  decide +kernel
def t9635 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9635_ok : checkTreeNode 11 72 7 [1,0,6,3,5,0,2,0,4,0] [] [] t9635 = true := by
  decide +kernel
def t9634 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2),(2,p 0x5294)] [])
theorem t9634_ok : checkTreeNode 11 72 7 [1,6,0,3,5,0,2,0,4,0] [] [] t9634 = true := by
  decide +kernel
def t9633 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t9633_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,2,0,4,0] [6] [] t9633 = true := by
  decide +kernel
def t9632 : CertTree := (.branch false t24266 [(1,t24267),(4,t24268),(5,t24269),(7,t24270)])
theorem t9632_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,2,0,4,6] [] [] t9632 = true := by
  dsimp only [t9632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24266_ok,t24267_ok,t24268_ok,t24269_ok,t24270_ok]
  decide +kernel
def t9631 : CertTree := (.conflictDup 2 4 6 8)
theorem t9631_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,2,6,4,0] [] [] t9631 = true := by
  decide +kernel
def t9630 : CertTree := (.conflictDup 2 4 5 7)
theorem t9630_ok : checkTreeNode 11 72 7 [1,0,5,3,0,6,2,0,4,0] [] [] t9630 = true := by
  decide +kernel
def t9629 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9629_ok : checkTreeNode 11 72 7 [1,0,5,3,6,0,2,0,4,0] [] [] t9629 = true := by
  decide +kernel
def t9628 : CertTree := (.dual 10 [(1,p 0x54a524992838f3c52902946),(3,p 0xa94a49121071e294a),(2,p 0xa528294a)] [])
theorem t9628_ok : checkTreeNode 11 72 7 [1,6,5,3,0,0,2,0,4,0] [] [] t9628 = true := by
  decide +kernel
def t9627 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9627_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,2,0,4,0] [6] [] t9627 = true := by
  decide +kernel
def t9626 : CertTree := (.branch false t24260 [(2,t24261),(4,t24262),(5,t24263),(7,t24264),(9,t24265)])
theorem t9626_ok : checkTreeNode 11 72 7 [1,5,0,3,0,0,2,0,4,0] [] [] t9626 = true := by
  dsimp only [t9626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24260_ok,t24261_ok,t24262_ok,t24263_ok,t24264_ok,t24265_ok]
  decide +kernel
def t2977 : CertTree := (.branch false t9645 [(1,t9646),(2,t9647),(4,t9648),(5,t9649),(7,t9650)])
theorem t2977_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,0,4,5] [] [] t2977 = true := by
  dsimp only [t2977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9645_ok,t9646_ok,t9647_ok,t9648_ok,t9649_ok,t9650_ok]
  decide +kernel
def t2976 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2976_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,5,4,0] [] [] t2976 = true := by
  decide +kernel
def t2975 : CertTree := (.branch false t9639 [(1,t9640),(2,t9641),(4,t9642),(7,t9643),(9,t9644)])
theorem t2975_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,2,0,4,0] [] [] t2975 = true := by
  dsimp only [t2975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9639_ok,t9640_ok,t9641_ok,t9642_ok,t9643_ok,t9644_ok]
  decide +kernel
def t2974 : CertTree := (.branch false t9633 [(1,t9634),(2,t9635),(5,t9636),(7,t9637),(9,t9638)])
theorem t2974_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,2,0,4,0] [] [] t2974 = true := by
  dsimp only [t2974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9633_ok,t9634_ok,t9635_ok,t9636_ok,t9637_ok,t9638_ok]
  decide +kernel
def t2973 : CertTree := (.branch false t9627 [(1,t9628),(4,t9629),(5,t9630),(7,t9631),(9,t9632)])
theorem t2973_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,2,0,4,0] [] [] t2973 = true := by
  dsimp only [t2973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9627_ok,t9628_ok,t9629_ok,t9630_ok,t9631_ok,t9632_ok]
  decide +kernel
def t2972 : CertTree := (.advance 0 2 t9626)
theorem t2972_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,2,0,4,0] [] [] t2972 = true := by
  dsimp only [t2972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9626_ok]
  decide +kernel
def t2971 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t2971_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,0,4,0] [5] [] t2971 = true := by
  decide +kernel
def t636 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e6962882),(2,p 0xaaaa9483911cc51a5922082),(2,p 0x2aa94840f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t636_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,2,0,0,0] [4] [] t636 = true := by
  decide +kernel
def t634 : CertTree := (.branch false t2971 [(1,t2972),(2,t2973),(4,t2974),(5,t2975),(7,t2976),(9,t2977)])
theorem t634_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,2,0,4,0] [] [] t634 = true := by
  dsimp only [t634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2971_ok,t2972_ok,t2973_ok,t2974_ok,t2975_ok,t2976_ok,t2977_ok]
  decide +kernel
end Pure11L72
