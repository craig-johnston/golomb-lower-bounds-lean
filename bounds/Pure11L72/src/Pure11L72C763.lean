import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230454 : CertTree := (.conflictDup 2 5 6 10)
theorem t230454_ok : checkTreeNode 11 72 19 [1,4,18,6,7,3,12,8,9,2] [14] [] t230454 = true := by
  decide +kernel
def t230453 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230453_ok : checkTreeNode 11 72 19 [1,4,0,6,7,3,12,8,9,2] [18,14] [] t230453 = true := by
  decide +kernel
def t230088 : CertTree := (.branch false t230453 [(2,t230454)])
theorem t230088_ok : checkTreeNode 11 72 18 [1,4,0,6,7,3,12,8,9,2] [14] [] t230088 = true := by
  dsimp only [t230088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230453_ok,t230454_ok]
  decide +kernel
def t229203 : CertTree := (.conflictDup 4 7 7 10)
theorem t229203_ok : checkTreeNode 11 72 17 [1,4,8,6,16,3,7,15,9,2] [] [] t229203 = true := by
  decide +kernel
def t229202 : CertTree := (.dual 1 [] [])
theorem t229202_ok : checkTreeNode 11 72 17 [1,4,8,6,0,3,7,15,9,2] [16] [] t229202 = true := by
  decide +kernel
def t229201 : CertTree := (.advance 7 9 t230088)
theorem t229201_ok : checkTreeNode 11 72 17 [1,4,0,6,7,3,12,8,9,2] [14] [] t229201 = true := by
  dsimp only [t229201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230088_ok]
  decide +kernel
def t227102 : CertTree := (.conflictDup 2 4 7 10)
theorem t227102_ok : checkTreeNode 11 72 16 [1,4,15,6,8,3,13,12,7,2] [10] [] t227102 = true := by
  decide +kernel
def t227101 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227101_ok : checkTreeNode 11 72 16 [1,4,0,6,8,3,13,12,7,2] [15,10] [] t227101 = true := by
  decide +kernel
def t227100 : CertTree := (.conflictDup 2 4 7 10)
theorem t227100_ok : checkTreeNode 11 72 16 [1,4,15,6,11,3,10,12,7,2] [8] [] t227100 = true := by
  decide +kernel
def t227099 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227099_ok : checkTreeNode 11 72 16 [1,4,0,6,11,3,10,12,7,2] [15,8] [] t227099 = true := by
  decide +kernel
def t227098 : CertTree := (.branch false t229202 [(4,t229203)])
theorem t227098_ok : checkTreeNode 11 72 16 [1,4,8,6,0,3,7,15,9,2] [] [] t227098 = true := by
  dsimp only [t227098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229202_ok,t229203_ok]
  decide +kernel
def t227097 : CertTree := (.conflictDup 1 4 4 6)
theorem t227097_ok : checkTreeNode 11 72 16 [1,4,8,6,15,3,7,0,9,2] [] [] t227097 = true := by
  decide +kernel
def t227096 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t227096_ok : checkTreeNode 11 72 16 [1,4,8,6,0,3,7,0,9,2] [15] [] t227096 = true := by
  decide +kernel
def t227095 : CertTree := (.advance 3 6 t229201)
theorem t227095_ok : checkTreeNode 11 72 16 [1,4,0,6,7,3,12,8,9,2] [14] [] t227095 = true := by
  dsimp only [t227095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229201_ok]
  decide +kernel
def t227094 : CertTree := (.conflictDup 2 4 7 9)
theorem t227094_ok : checkTreeNode 11 72 16 [1,4,15,6,7,3,8,9,12,2] [] [] t227094 = true := by
  decide +kernel
def t227093 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227093_ok : checkTreeNode 11 72 16 [1,4,0,6,7,3,8,9,12,2] [15] [] t227093 = true := by
  decide +kernel
def t223150 : CertTree := (.conflictDup 4 7 7 9)
theorem t223150_ok : checkTreeNode 11 72 15 [1,4,0,6,10,3,8,14,7,2] [12] [] t223150 = true := by
  decide +kernel
def t223149 : CertTree := (.conflictDup 0 3 3 6)
theorem t223149_ok : checkTreeNode 11 72 15 [1,4,14,6,10,3,8,0,7,2] [12] [] t223149 = true := by
  decide +kernel
def t223148 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223148_ok : checkTreeNode 11 72 15 [1,4,0,6,10,3,8,0,7,2] [14,12] [] t223148 = true := by
  decide +kernel
def t223147 : CertTree := (.branch false t227101 [(2,t227102)])
theorem t223147_ok : checkTreeNode 11 72 15 [1,4,0,6,8,3,13,12,7,2] [10] [] t223147 = true := by
  dsimp only [t223147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227101_ok,t227102_ok]
  decide +kernel
def t223146 : CertTree := (.branch false t227099 [(2,t227100)])
theorem t223146_ok : checkTreeNode 11 72 15 [1,4,0,6,11,3,10,12,7,2] [8] [] t223146 = true := by
  dsimp only [t223146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227099_ok,t227100_ok]
  decide +kernel
def t223145 : CertTree := (.conflictDup 2 4 7 10)
theorem t223145_ok : checkTreeNode 11 72 15 [1,4,14,6,10,3,12,11,7,2] [8] [] t223145 = true := by
  decide +kernel
def t223144 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223144_ok : checkTreeNode 11 72 15 [1,4,0,6,10,3,12,11,7,2] [14,8] [] t223144 = true := by
  decide +kernel
def t223143 : CertTree := (.branch false t227096 [(4,t227097),(7,t227098)])
theorem t223143_ok : checkTreeNode 11 72 15 [1,4,8,6,0,3,7,0,9,2] [] [] t223143 = true := by
  dsimp only [t223143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227096_ok,t227097_ok,t227098_ok]
  decide +kernel
def t223142 : CertTree := (.conflictDup 0 3 7 10)
theorem t223142_ok : checkTreeNode 11 72 15 [1,4,14,6,7,3,12,8,9,2] [] [] t223142 = true := by
  decide +kernel
def t223141 : CertTree := (.advance 5 7 t227095)
theorem t223141_ok : checkTreeNode 11 72 15 [1,4,0,6,7,3,12,8,9,2] [14] [] t223141 = true := by
  dsimp only [t223141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227095_ok]
  decide +kernel
def t223140 : CertTree := (.conflictDup 5 7 7 9)
theorem t223140_ok : checkTreeNode 11 72 15 [1,4,0,6,7,3,14,8,9,2] [12] [] t223140 = true := by
  decide +kernel
def t223139 : CertTree := (.conflictDup 0 3 7 10)
theorem t223139_ok : checkTreeNode 11 72 15 [1,4,14,6,7,3,0,8,9,2] [12] [] t223139 = true := by
  decide +kernel
def t223138 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223138_ok : checkTreeNode 11 72 15 [1,4,0,6,7,3,0,8,9,2] [14,12] [] t223138 = true := by
  decide +kernel
def t223137 : CertTree := (.branch false t227093 [(2,t227094)])
theorem t223137_ok : checkTreeNode 11 72 15 [1,4,0,6,7,3,8,9,12,2] [] [] t223137 = true := by
  dsimp only [t223137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227093_ok,t227094_ok]
  decide +kernel
def t223136 : CertTree := (.conflictDup 4 6 7 10)
theorem t223136_ok : checkTreeNode 11 72 15 [1,4,6,12,14,3,13,8,7,2] [] [] t223136 = true := by
  decide +kernel
def t223135 : CertTree := (.dual 1 [(1,p 0x318a)] [])
theorem t223135_ok : checkTreeNode 11 72 15 [1,4,6,12,0,3,13,8,7,2] [14] [] t223135 = true := by
  decide +kernel
def t223134 : CertTree := (.conflictDup 5 7 7 10)
theorem t223134_ok : checkTreeNode 11 72 15 [1,4,6,12,13,3,14,8,7,2] [] [] t223134 = true := by
  decide +kernel
def t223133 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t223133_ok : checkTreeNode 11 72 15 [1,4,6,12,13,3,0,8,7,2] [14] [] t223133 = true := by
  decide +kernel
def t213810 : CertTree := (.branch false t223148 [(2,t223149),(7,t223150)])
theorem t213810_ok : checkTreeNode 11 72 14 [1,4,0,6,10,3,8,0,7,2] [12] [] t213810 = true := by
  dsimp only [t213810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223148_ok,t223149_ok,t223150_ok]
  decide +kernel
def t213809 : CertTree := (.conflictDup 1 4 7 9)
theorem t213809_ok : checkTreeNode 11 72 14 [1,4,10,6,0,3,8,13,7,2] [12] [] t213809 = true := by
  decide +kernel
def t213808 : CertTree := (.conflictDup 2 4 4 6)
theorem t213808_ok : checkTreeNode 11 72 14 [1,4,10,6,13,3,8,0,7,2] [12] [] t213808 = true := by
  decide +kernel
def t213807 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213807_ok : checkTreeNode 11 72 14 [1,4,10,6,0,3,8,0,7,2] [13,12] [] t213807 = true := by
  decide +kernel
def t213806 : CertTree := (.conflictDup 3 5 7 9)
theorem t213806_ok : checkTreeNode 11 72 14 [1,4,0,6,13,3,8,12,7,2] [10] [] t213806 = true := by
  decide +kernel
def t213805 : CertTree := (.conflictDup 2 4 7 9)
theorem t213805_ok : checkTreeNode 11 72 14 [1,4,13,6,0,3,8,12,7,2] [10] [] t213805 = true := by
  decide +kernel
def t213804 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t213804_ok : checkTreeNode 11 72 14 [1,4,0,6,0,3,8,12,7,2] [13,10] [] t213804 = true := by
  decide +kernel
def t213803 : CertTree := (.conflictDup 3 6 6 8)
theorem t213803_ok : checkTreeNode 11 72 14 [1,4,0,6,12,3,8,13,7,2] [10] [] t213803 = true := by
  decide +kernel
def t213802 : CertTree := (.conflictDup 1 4 4 7)
theorem t213802_ok : checkTreeNode 11 72 14 [1,4,13,6,12,3,8,0,7,2] [10] [] t213802 = true := by
  decide +kernel
def t213801 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213801_ok : checkTreeNode 11 72 14 [1,4,0,6,12,3,8,0,7,2] [13,10] [] t213801 = true := by
  decide +kernel
def t213800 : CertTree := (.conflictDup 1 4 7 10)
theorem t213800_ok : checkTreeNode 11 72 14 [1,4,12,6,0,3,8,13,7,2] [10] [] t213800 = true := by
  decide +kernel
def t213799 : CertTree := (.conflictDup 1 3 4 6)
theorem t213799_ok : checkTreeNode 11 72 14 [1,4,12,6,13,3,8,0,7,2] [10] [] t213799 = true := by
  decide +kernel
def t213798 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213798_ok : checkTreeNode 11 72 14 [1,4,12,6,0,3,8,0,7,2] [13,10] [] t213798 = true := by
  decide +kernel
def t213797 : CertTree := (.advance 3 5 t223147)
theorem t213797_ok : checkTreeNode 11 72 14 [1,4,0,6,8,3,13,12,7,2] [10] [] t213797 = true := by
  dsimp only [t213797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223147_ok]
  decide +kernel
def t213796 : CertTree := (.conflictDup 2 4 7 9)
theorem t213796_ok : checkTreeNode 11 72 14 [1,4,13,6,8,3,0,12,7,2] [10] [] t213796 = true := by
  decide +kernel
def t213795 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t213795_ok : checkTreeNode 11 72 14 [1,4,0,6,8,3,0,12,7,2] [13,10] [] t213795 = true := by
  decide +kernel
def t213794 : CertTree := (.advance 4 6 t223146)
theorem t213794_ok : checkTreeNode 11 72 14 [1,4,0,6,11,3,10,12,7,2] [8] [] t213794 = true := by
  dsimp only [t213794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223146_ok]
  decide +kernel
def t213793 : CertTree := (.branch false t223144 [(2,t223145)])
theorem t213793_ok : checkTreeNode 11 72 14 [1,4,0,6,10,3,12,11,7,2] [8] [] t213793 = true := by
  dsimp only [t213793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223144_ok,t223145_ok]
  decide +kernel
def t213792 : CertTree := (.advance 2 4 t223143)
theorem t213792_ok : checkTreeNode 11 72 14 [1,4,8,6,0,3,7,0,9,2] [] [] t213792 = true := by
  dsimp only [t213792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223143_ok]
  decide +kernel
def t213791 : CertTree := (.branch false t223141 [(2,t223142)])
theorem t213791_ok : checkTreeNode 11 72 14 [1,4,0,6,7,3,12,8,9,2] [] [] t213791 = true := by
  dsimp only [t213791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223141_ok,t223142_ok]
  decide +kernel
def t213790 : CertTree := (.branch false t223138 [(2,t223139),(6,t223140)])
theorem t213790_ok : checkTreeNode 11 72 14 [1,4,0,6,7,3,0,8,9,2] [12] [] t213790 = true := by
  dsimp only [t213790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223138_ok,t223139_ok,t223140_ok]
  decide +kernel
def t213789 : CertTree := (.advance 8 10 t223137)
theorem t213789_ok : checkTreeNode 11 72 14 [1,4,0,6,7,3,8,9,12,2] [] [] t213789 = true := by
  dsimp only [t213789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223137_ok]
  decide +kernel
def t213788 : CertTree := (.branch false t223135 [(4,t223136)])
theorem t213788_ok : checkTreeNode 11 72 14 [1,4,6,12,0,3,13,8,7,2] [] [] t213788 = true := by
  dsimp only [t213788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223135_ok,t223136_ok]
  decide +kernel
def t213787 : CertTree := (.branch false t223133 [(6,t223134)])
theorem t213787_ok : checkTreeNode 11 72 14 [1,4,6,12,13,3,0,8,7,2] [] [] t213787 = true := by
  dsimp only [t213787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223133_ok,t223134_ok]
  decide +kernel
def t213786 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t213786_ok : checkTreeNode 11 72 14 [1,4,6,12,0,3,0,8,7,2] [13] [] t213786 = true := by
  decide +kernel
def t195140 : CertTree := (.conflictDup 5 7 7 9)
theorem t195140_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,12,8,7,2] [11] [] t195140 = true := by
  decide +kernel
def t195139 : CertTree := (.conflictDup 0 3 7 10)
theorem t195139_ok : checkTreeNode 11 72 13 [1,4,12,6,10,3,0,8,7,2] [11] [] t195139 = true := by
  decide +kernel
def t195138 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195138_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,0,8,7,2] [12,11] [] t195138 = true := by
  decide +kernel
def t195137 : CertTree := (.conflictDup 4 6 7 9)
theorem t195137_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,11,8,7,2] [10] [] t195137 = true := by
  decide +kernel
def t195136 : CertTree := (.conflictDup 0 3 7 10)
theorem t195136_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,11,8,7,2] [10] [] t195136 = true := by
  decide +kernel
def t195135 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195135_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,11,8,7,2] [12,10] [] t195135 = true := by
  decide +kernel
def t195134 : CertTree := (.conflictDup 3 5 6 8)
theorem t195134_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,8,10,7,2] [] [] t195134 = true := by
  decide +kernel
def t195133 : CertTree := (.conflictDup 0 3 7 9)
theorem t195133_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,8,10,7,2] [] [] t195133 = true := by
  decide +kernel
def t195132 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t195132_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,8,10,7,2] [12] [] t195132 = true := by
  decide +kernel
def t195131 : CertTree := (.conflictDup 4 7 7 10)
theorem t195131_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,8,12,7,2] [] [] t195131 = true := by
  decide +kernel
def t195130 : CertTree := (.conflictDup 1 3 3 5)
theorem t195130_ok : checkTreeNode 11 72 13 [1,4,12,6,10,3,8,0,7,2] [] [] t195130 = true := by
  decide +kernel
def t195129 : CertTree := (.advance 4 6 t213810)
theorem t195129_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,8,0,7,2] [12] [] t195129 = true := by
  dsimp only [t195129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213810_ok]
  decide +kernel
def t195128 : CertTree := (.conflictDup 0 4 7 10)
theorem t195128_ok : checkTreeNode 11 72 13 [1,4,10,6,0,3,8,12,7,2] [] [] t195128 = true := by
  decide +kernel
def t195127 : CertTree := (.conflictDup 0 3 4 6)
theorem t195127_ok : checkTreeNode 11 72 13 [1,4,10,6,12,3,8,0,7,2] [] [] t195127 = true := by
  decide +kernel
def t195126 : CertTree := (.branch false t213807 [(4,t213808),(7,t213809)])
theorem t195126_ok : checkTreeNode 11 72 13 [1,4,10,6,0,3,8,0,7,2] [12] [] t195126 = true := by
  dsimp only [t195126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213807_ok,t213808_ok,t213809_ok]
  decide +kernel
def t195125 : CertTree := (.branch false t213804 [(2,t213805),(4,t213806)])
theorem t195125_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,8,12,7,2] [10] [] t195125 = true := by
  dsimp only [t195125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213804_ok,t213805_ok,t213806_ok]
  decide +kernel
def t195124 : CertTree := (.branch false t213801 [(2,t213802),(7,t213803)])
theorem t195124_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,8,0,7,2] [10] [] t195124 = true := by
  dsimp only [t195124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213801_ok,t213802_ok,t213803_ok]
  decide +kernel
def t195123 : CertTree := (.branch false t213798 [(4,t213799),(7,t213800)])
theorem t195123_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,8,0,7,2] [10] [] t195123 = true := by
  dsimp only [t195123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213798_ok,t213799_ok,t213800_ok]
  decide +kernel
def t195122 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t195122_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,8,0,7,2] [12,10] [] t195122 = true := by
  decide +kernel
def t195121 : CertTree := (.conflictDup 4 7 7 10)
theorem t195121_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,10,12,7,2] [] [] t195121 = true := by
  decide +kernel
def t195120 : CertTree := (.conflictDup 0 3 3 6)
theorem t195120_ok : checkTreeNode 11 72 13 [1,4,12,6,8,3,10,0,7,2] [] [] t195120 = true := by
  decide +kernel
def t195119 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t195119_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,10,0,7,2] [12] [] t195119 = true := by
  decide +kernel
def t195118 : CertTree := (.branch false t213795 [(2,t213796),(6,t213797)])
theorem t195118_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,0,12,7,2] [10] [] t195118 = true := by
  dsimp only [t195118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213795_ok,t213796_ok,t213797_ok]
  decide +kernel
def t195117 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t195117_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,12,0,7,2] [10] [] t195117 = true := by
  decide +kernel
def t195116 : CertTree := (.conflictDup 0 3 3 6)
theorem t195116_ok : checkTreeNode 11 72 13 [1,4,12,6,8,3,0,0,7,2] [10] [] t195116 = true := by
  decide +kernel
def t195115 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195115_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,0,0,7,2] [12,10] [] t195115 = true := by
  decide +kernel
def t195114 : CertTree := (.conflictDup 3 6 6 8)
theorem t195114_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,11,10,7,2] [8] [] t195114 = true := by
  decide +kernel
def t195113 : CertTree := (.conflictDup 0 3 7 9)
theorem t195113_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,11,10,7,2] [8] [] t195113 = true := by
  decide +kernel
def t195112 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195112_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,11,10,7,2] [12,8] [] t195112 = true := by
  decide +kernel
def t195111 : CertTree := (.conflictDup 3 5 7 9)
theorem t195111_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,10,11,7,2] [8] [] t195111 = true := by
  decide +kernel
def t195110 : CertTree := (.conflictDup 2 4 7 9)
theorem t195110_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,10,11,7,2] [8] [] t195110 = true := by
  decide +kernel
def t195109 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195109_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,10,11,7,2] [12,8] [] t195109 = true := by
  decide +kernel
def t195108 : CertTree := (.advance 5 7 t213794)
theorem t195108_ok : checkTreeNode 11 72 13 [1,4,0,6,11,3,10,12,7,2] [8] [] t195108 = true := by
  dsimp only [t195108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213794_ok]
  decide +kernel
def t195107 : CertTree := (.conflictDup 0 3 3 5)
theorem t195107_ok : checkTreeNode 11 72 13 [1,4,12,6,11,3,10,0,7,2] [8] [] t195107 = true := by
  decide +kernel
def t195106 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195106_ok : checkTreeNode 11 72 13 [1,4,0,6,11,3,10,0,7,2] [12,8] [] t195106 = true := by
  decide +kernel
def t195105 : CertTree := (.advance 4 6 t213793)
theorem t195105_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,12,11,7,2] [8] [] t195105 = true := by
  dsimp only [t195105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213793_ok]
  decide +kernel
def t195104 : CertTree := (.conflictDup 2 4 7 9)
theorem t195104_ok : checkTreeNode 11 72 13 [1,4,12,6,10,3,0,11,7,2] [8] [] t195104 = true := by
  decide +kernel
def t195103 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195103_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,0,11,7,2] [12,8] [] t195103 = true := by
  decide +kernel
def t195102 : CertTree := (.conflictDup 3 6 7 9)
theorem t195102_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,11,12,7,2] [8] [] t195102 = true := by
  decide +kernel
def t195101 : CertTree := (.conflictDup 1 3 3 5)
theorem t195101_ok : checkTreeNode 11 72 13 [1,4,12,6,10,3,11,0,7,2] [8] [] t195101 = true := by
  decide +kernel
def t195100 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195100_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,11,0,7,2] [12,8] [] t195100 = true := by
  decide +kernel
def t195099 : CertTree := (.conflictDup 4 6 6 8)
theorem t195099_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,7,8,9,2] [] [] t195099 = true := by
  decide +kernel
def t195098 : CertTree := (.conflictDup 0 3 7 9)
theorem t195098_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,7,8,9,2] [] [] t195098 = true := by
  decide +kernel
def t195097 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195097_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,7,8,9,2] [12] [] t195097 = true := by
  decide +kernel
def t195096 : CertTree := (.conflictDup 3 5 8 10)
theorem t195096_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,7,9,12,2] [] [] t195096 = true := by
  decide +kernel
def t195095 : CertTree := (.conflictDup 1 3 6 8)
theorem t195095_ok : checkTreeNode 11 72 13 [1,4,12,6,8,3,7,9,0,2] [] [] t195095 = true := by
  decide +kernel
def t195094 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195094_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,7,9,0,2] [12] [] t195094 = true := by
  decide +kernel
def t195093 : CertTree := (.advance 0 3 t213792)
theorem t195093_ok : checkTreeNode 11 72 13 [1,4,8,6,0,3,7,0,9,2] [] [] t195093 = true := by
  dsimp only [t195093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213792_ok]
  decide +kernel
def t195092 : CertTree := (.advance 3 5 t213791)
theorem t195092_ok : checkTreeNode 11 72 13 [1,4,0,6,7,3,12,8,9,2] [] [] t195092 = true := by
  dsimp only [t195092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213791_ok]
  decide +kernel
def t195091 : CertTree := (.conflictDup 0 3 7 9)
theorem t195091_ok : checkTreeNode 11 72 13 [1,4,12,6,7,3,0,8,9,2] [] [] t195091 = true := by
  decide +kernel
def t195090 : CertTree := (.advance 3 5 t213790)
theorem t195090_ok : checkTreeNode 11 72 13 [1,4,0,6,7,3,0,8,9,2] [12] [] t195090 = true := by
  dsimp only [t195090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213790_ok]
  decide +kernel
def t195089 : CertTree := (.advance 3 5 t213789)
theorem t195089_ok : checkTreeNode 11 72 13 [1,4,0,6,7,3,8,9,12,2] [] [] t195089 = true := by
  dsimp only [t195089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213789_ok]
  decide +kernel
def t195088 : CertTree := (.conflictDup 0 3 6 8)
theorem t195088_ok : checkTreeNode 11 72 13 [1,4,12,6,7,3,8,9,0,2] [] [] t195088 = true := by
  decide +kernel
def t195087 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195087_ok : checkTreeNode 11 72 13 [1,4,0,6,7,3,8,9,0,2] [12] [] t195087 = true := by
  decide +kernel
def t195086 : CertTree := (.conflictDup 5 7 7 9)
theorem t195086_ok : checkTreeNode 11 72 13 [1,4,6,0,0,3,12,8,7,2] [] [] t195086 = true := by
  decide +kernel
def t195085 : CertTree := (.conflictDup 4 6 7 9)
theorem t195085_ok : checkTreeNode 11 72 13 [1,4,6,0,12,3,0,8,7,2] [] [] t195085 = true := by
  decide +kernel
def t195084 : CertTree := (.branch false t213786 [(4,t213787),(6,t213788)])
theorem t195084_ok : checkTreeNode 11 72 13 [1,4,6,12,0,3,0,8,7,2] [] [] t195084 = true := by
  dsimp only [t195084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213786_ok,t213787_ok,t213788_ok]
  decide +kernel
def t195083 : CertTree := (.dual 8 [(1,p 0x111ce61a58a41842082102),(1,p 0x4473986922106),(2,p 0x739c294a)] [])
theorem t195083_ok : checkTreeNode 11 72 13 [1,4,6,0,0,3,0,8,7,2] [12] [] t195083 = true := by
  decide +kernel
def t195082 : CertTree := (.conflictDup 0 4 7 9)
theorem t195082_ok : checkTreeNode 11 72 13 [1,4,6,8,0,3,0,12,7,2] [] [] t195082 = true := by
  decide +kernel
def t195081 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t195081_ok : checkTreeNode 11 72 13 [1,4,6,8,0,3,12,0,7,2] [] [] t195081 = true := by
  decide +kernel
def t195080 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t195080_ok : checkTreeNode 11 72 13 [1,4,6,8,12,3,0,0,7,2] [] [] t195080 = true := by
  decide +kernel
def t195079 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t195079_ok : checkTreeNode 11 72 13 [1,4,6,8,0,3,0,0,7,2] [12] [] t195079 = true := by
  decide +kernel
def t166361 : CertTree := (.conflictDup 3 5 7 10)
theorem t166361_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,10,8,7,2] [] [] t166361 = true := by
  decide +kernel
def t166360 : CertTree := (.conflictDup 2 4 7 10)
theorem t166360_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,10,8,7,2] [] [] t166360 = true := by
  decide +kernel
def t166359 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t166359_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,10,8,7,2] [11] [] t166359 = true := by
  decide +kernel
def t166358 : CertTree := (.conflictDup 3 6 6 8)
theorem t166358_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,11,8,7,2] [] [] t166358 = true := by
  decide +kernel
def t166357 : CertTree := (.conflictDup 2 4 7 10)
theorem t166357_ok : checkTreeNode 11 72 12 [1,4,11,6,10,3,0,8,7,2] [] [] t166357 = true := by
  decide +kernel
def t166356 : CertTree := (.branch false t195138 [(2,t195139),(6,t195140)])
theorem t166356_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,0,8,7,2] [11] [] t166356 = true := by
  dsimp only [t166356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195138_ok,t195139_ok,t195140_ok]
  decide +kernel
def t166355 : CertTree := (.branch false t195135 [(2,t195136),(4,t195137)])
theorem t166355_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,11,8,7,2] [10] [] t166355 = true := by
  dsimp only [t166355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195135_ok,t195136_ok,t195137_ok]
  decide +kernel
def t166354 : CertTree := (.conflictDup 3 5 7 10)
theorem t166354_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,0,8,7,2] [10] [] t166354 = true := by
  decide +kernel
def t166353 : CertTree := (.conflictDup 2 4 7 10)
theorem t166353_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,0,8,7,2] [10] [] t166353 = true := by
  decide +kernel
def t166352 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166352_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,0,8,7,2] [11,10] [] t166352 = true := by
  decide +kernel
def t166351 : CertTree := (.branch false t195132 [(2,t195133),(4,t195134)])
theorem t166351_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,8,10,7,2] [] [] t166351 = true := by
  dsimp only [t166351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195132_ok,t195133_ok,t195134_ok]
  decide +kernel
def t166350 : CertTree := (.branch false t195129 [(2,t195130),(7,t195131)])
theorem t166350_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,8,0,7,2] [] [] t166350 = true := by
  dsimp only [t166350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195129_ok,t195130_ok,t195131_ok]
  decide +kernel
def t166349 : CertTree := (.branch false t195126 [(4,t195127),(7,t195128)])
theorem t166349_ok : checkTreeNode 11 72 12 [1,4,10,6,0,3,8,0,7,2] [] [] t166349 = true := by
  dsimp only [t166349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195126_ok,t195127_ok,t195128_ok]
  decide +kernel
def t166348 : CertTree := (.branch false t195122 [(2,t195123),(4,t195124),(7,t195125)])
theorem t166348_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,8,0,7,2] [10] [] t166348 = true := by
  dsimp only [t166348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195122_ok,t195123_ok,t195124_ok,t195125_ok]
  decide +kernel
def t166347 : CertTree := (.branch false t195119 [(2,t195120),(7,t195121)])
theorem t166347_ok : checkTreeNode 11 72 12 [1,4,0,6,8,3,10,0,7,2] [] [] t166347 = true := by
  dsimp only [t166347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195119_ok,t195120_ok,t195121_ok]
  decide +kernel
def t166346 : CertTree := (.branch false t195115 [(2,t195116),(6,t195117),(7,t195118)])
theorem t166346_ok : checkTreeNode 11 72 12 [1,4,0,6,8,3,0,0,7,2] [10] [] t166346 = true := by
  dsimp only [t166346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195115_ok,t195116_ok,t195117_ok,t195118_ok]
  decide +kernel
def t166345 : CertTree := (.branch false t195112 [(2,t195113),(4,t195114)])
theorem t166345_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,11,10,7,2] [8] [] t166345 = true := by
  dsimp only [t166345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195112_ok,t195113_ok,t195114_ok]
  decide +kernel
def t166344 : CertTree := (.conflictDup 3 5 7 9)
theorem t166344_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,0,10,7,2] [8] [] t166344 = true := by
  decide +kernel
def t166343 : CertTree := (.conflictDup 2 4 7 9)
theorem t166343_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,0,10,7,2] [8] [] t166343 = true := by
  decide +kernel
def t166342 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166342_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,0,10,7,2] [11,8] [] t166342 = true := by
  decide +kernel
def t166341 : CertTree := (.branch false t195109 [(2,t195110),(4,t195111)])
theorem t166341_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,10,11,7,2] [8] [] t166341 = true := by
  dsimp only [t166341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195109_ok,t195110_ok,t195111_ok]
  decide +kernel
def t166340 : CertTree := (.branch false t195106 [(2,t195107),(7,t195108)])
theorem t166340_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,10,0,7,2] [8] [] t166340 = true := by
  dsimp only [t166340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195106_ok,t195107_ok,t195108_ok]
  decide +kernel
def t166339 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t166339_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,10,0,7,2] [8] [] t166339 = true := by
  decide +kernel
def t166338 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t166338_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,10,0,7,2] [11,8] [] t166338 = true := by
  decide +kernel
def t166337 : CertTree := (.branch false t195103 [(2,t195104),(6,t195105)])
theorem t166337_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,0,11,7,2] [8] [] t166337 = true := by
  dsimp only [t166337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195103_ok,t195104_ok,t195105_ok]
  decide +kernel
def t166336 : CertTree := (.branch false t195100 [(2,t195101),(7,t195102)])
theorem t166336_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,11,0,7,2] [8] [] t166336 = true := by
  dsimp only [t166336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195100_ok,t195101_ok,t195102_ok]
  decide +kernel
def t166335 : CertTree := (.conflictDup 0 3 3 5)
theorem t166335_ok : checkTreeNode 11 72 12 [1,4,11,6,10,3,0,0,7,2] [8] [] t166335 = true := by
  decide +kernel
def t166334 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t166334_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,0,0,7,2] [11,8] [] t166334 = true := by
  decide +kernel
def t166333 : CertTree := (.conflictDup 3 5 7 10)
theorem t166333_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,9,7,8,2] [] [] t166333 = true := by
  decide +kernel
def t166332 : CertTree := (.conflictDup 2 4 7 10)
theorem t166332_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,9,7,8,2] [] [] t166332 = true := by
  decide +kernel
def t166331 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t166331_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,9,7,8,2] [11] [] t166331 = true := by
  decide +kernel
def t166330 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t166330_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,11,7,8,2] [9] [] t166330 = true := by
  decide +kernel
def t166329 : CertTree := (.conflictDup 3 5 7 10)
theorem t166329_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,0,7,8,2] [9] [] t166329 = true := by
  decide +kernel
def t166328 : CertTree := (.conflictDup 2 4 7 10)
theorem t166328_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,0,7,8,2] [9] [] t166328 = true := by
  decide +kernel
def t166327 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166327_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,0,7,8,2] [11,9] [] t166327 = true := by
  decide +kernel
def t166326 : CertTree := (.branch false t195097 [(2,t195098),(4,t195099)])
theorem t166326_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,7,8,9,2] [] [] t166326 = true := by
  dsimp only [t166326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195097_ok,t195098_ok,t195099_ok]
  decide +kernel
def t166325 : CertTree := (.branch false t195094 [(2,t195095),(8,t195096)])
theorem t166325_ok : checkTreeNode 11 72 12 [1,4,0,6,8,3,7,9,0,2] [] [] t166325 = true := by
  dsimp only [t166325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195094_ok,t195095_ok,t195096_ok]
  decide +kernel
def t166324 : CertTree := (.advance 1 3 t195093)
theorem t166324_ok : checkTreeNode 11 72 12 [1,4,8,6,0,3,7,0,9,2] [] [] t166324 = true := by
  dsimp only [t166324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195093_ok]
  decide +kernel
def t166323 : CertTree := (.branch false t195090 [(2,t195091),(6,t195092)])
theorem t166323_ok : checkTreeNode 11 72 12 [1,4,0,6,7,3,0,8,9,2] [] [] t166323 = true := by
  dsimp only [t166323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195090_ok,t195091_ok,t195092_ok]
  decide +kernel
def t166322 : CertTree := (.conflictDup 3 5 8 10)
theorem t166322_ok : checkTreeNode 11 72 12 [1,4,0,6,7,3,9,8,11,2] [] [] t166322 = true := by
  decide +kernel
def t166321 : CertTree := (.conflictDup 2 4 6 8)
theorem t166321_ok : checkTreeNode 11 72 12 [1,4,11,6,7,3,9,8,0,2] [] [] t166321 = true := by
  decide +kernel
def t166320 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166320_ok : checkTreeNode 11 72 12 [1,4,0,6,7,3,9,8,0,2] [11] [] t166320 = true := by
  decide +kernel
def t166319 : CertTree := (.branch false t195087 [(2,t195088),(8,t195089)])
theorem t166319_ok : checkTreeNode 11 72 12 [1,4,0,6,7,3,8,9,0,2] [] [] t166319 = true := by
  dsimp only [t166319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195087_ok,t195088_ok,t195089_ok]
  decide +kernel
def t166318 : CertTree := (.branch false t195083 [(3,t195084),(4,t195085),(6,t195086)])
theorem t166318_ok : checkTreeNode 11 72 12 [1,4,6,0,0,3,0,8,7,2] [] [] t166318 = true := by
  dsimp only [t166318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195083_ok,t195084_ok,t195085_ok,t195086_ok]
  decide +kernel
def t166317 : CertTree := (.branch false t195079 [(4,t195080),(6,t195081),(7,t195082)])
theorem t166317_ok : checkTreeNode 11 72 12 [1,4,6,8,0,3,0,0,7,2] [] [] t166317 = true := by
  dsimp only [t166317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195079_ok,t195080_ok,t195081_ok,t195082_ok]
  decide +kernel
def t129832 : CertTree := (.branch false t166359 [(2,t166360),(4,t166361)])
theorem t129832_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,10,8,7,2] [] [] t129832 = true := by
  dsimp only [t129832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166359_ok,t166360_ok,t166361_ok]
  decide +kernel
def t129831 : CertTree := (.branch false t166356 [(2,t166357),(6,t166358)])
theorem t129831_ok : checkTreeNode 11 72 11 [1,4,0,6,10,3,0,8,7,2] [] [] t129831 = true := by
  dsimp only [t129831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166356_ok,t166357_ok,t166358_ok]
  decide +kernel
def t129830 : CertTree := (.conflictDup 0 3 7 9)
theorem t129830_ok : checkTreeNode 11 72 11 [1,4,10,6,0,3,0,8,7,2] [] [] t129830 = true := by
  decide +kernel
def t129829 : CertTree := (.branch false t166352 [(2,t166353),(4,t166354),(6,t166355)])
theorem t129829_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,0,8,7,2] [10] [] t129829 = true := by
  dsimp only [t129829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166352_ok,t166353_ok,t166354_ok,t166355_ok]
  decide +kernel
def t129828 : CertTree := (.advance 5 7 t166351)
theorem t129828_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,8,10,7,2] [] [] t129828 = true := by
  dsimp only [t129828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166351_ok]
  decide +kernel
def t129827 : CertTree := (.advance 5 7 t166350)
theorem t129827_ok : checkTreeNode 11 72 11 [1,4,0,6,10,3,8,0,7,2] [] [] t129827 = true := by
  dsimp only [t129827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166350_ok]
  decide +kernel
def t129826 : CertTree := (.advance 5 7 t166349)
theorem t129826_ok : checkTreeNode 11 72 11 [1,4,10,6,0,3,8,0,7,2] [] [] t129826 = true := by
  dsimp only [t129826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166349_ok]
  decide +kernel
def t129825 : CertTree := (.advance 5 7 t166348)
theorem t129825_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,8,0,7,2] [10] [] t129825 = true := by
  dsimp only [t129825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166348_ok]
  decide +kernel
def t129824 : CertTree := (.conflictDup 3 6 7 9)
theorem t129824_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,10,7,2] [] [] t129824 = true := by
  decide +kernel
def t129823 : CertTree := (.advance 4 6 t166347)
theorem t129823_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,10,0,7,2] [] [] t129823 = true := by
  dsimp only [t129823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166347_ok]
  decide +kernel
def t129822 : CertTree := (.conflictDup 1 3 3 5)
theorem t129822_ok : checkTreeNode 11 72 11 [1,4,10,6,8,3,0,0,7,2] [] [] t129822 = true := by
  decide +kernel
def t129821 : CertTree := (.advance 4 6 t166346)
theorem t129821_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,0,7,2] [10] [] t129821 = true := by
  dsimp only [t129821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166346_ok]
  decide +kernel
def t129820 : CertTree := (.conflictDup 0 4 7 10)
theorem t129820_ok : checkTreeNode 11 72 11 [1,4,8,6,0,3,0,10,7,2] [] [] t129820 = true := by
  decide +kernel
def t129819 : CertTree := (.conflictDup 0 3 5 7)
theorem t129819_ok : checkTreeNode 11 72 11 [1,4,8,6,0,3,10,0,7,2] [] [] t129819 = true := by
  decide +kernel
def t129818 : CertTree := (.conflictDup 0 3 4 6)
theorem t129818_ok : checkTreeNode 11 72 11 [1,4,8,6,10,3,0,0,7,2] [] [] t129818 = true := by
  decide +kernel
def t129817 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t129817_ok : checkTreeNode 11 72 11 [1,4,8,6,0,3,0,0,7,2] [10] [] t129817 = true := by
  decide +kernel
def t129816 : CertTree := (.branch false t166342 [(2,t166343),(4,t166344),(6,t166345)])
theorem t129816_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,0,10,7,2] [8] [] t129816 = true := by
  dsimp only [t129816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166342_ok,t166343_ok,t166344_ok,t166345_ok]
  decide +kernel
def t129815 : CertTree := (.branch false t166338 [(2,t166339),(4,t166340),(7,t166341)])
theorem t129815_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,10,0,7,2] [8] [] t129815 = true := by
  dsimp only [t129815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166338_ok,t166339_ok,t166340_ok,t166341_ok]
  decide +kernel
def t129814 : CertTree := (.branch false t166334 [(2,t166335),(6,t166336),(7,t166337)])
theorem t129814_ok : checkTreeNode 11 72 11 [1,4,0,6,10,3,0,0,7,2] [8] [] t129814 = true := by
  dsimp only [t129814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166334_ok,t166335_ok,t166336_ok,t166337_ok]
  decide +kernel
def t129813 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t129813_ok : checkTreeNode 11 72 11 [1,4,10,6,0,3,0,0,7,2] [8] [] t129813 = true := by
  decide +kernel
def t129812 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t129812_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,0,0,7,2] [10,8] [] t129812 = true := by
  decide +kernel
def t129811 : CertTree := (.branch false t166331 [(2,t166332),(4,t166333)])
theorem t129811_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,9,7,8,2] [] [] t129811 = true := by
  dsimp only [t129811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166331_ok,t166332_ok,t166333_ok]
  decide +kernel
def t129810 : CertTree := (.branch false t166327 [(2,t166328),(4,t166329),(6,t166330)])
theorem t129810_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,0,7,8,2] [9] [] t129810 = true := by
  dsimp only [t129810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166327_ok,t166328_ok,t166329_ok,t166330_ok]
  decide +kernel
def t129809 : CertTree := (.conflictDup 5 7 8 10)
theorem t129809_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,9,7,10,2] [] [] t129809 = true := by
  decide +kernel
def t129808 : CertTree := (.conflictDup 2 4 6 8)
theorem t129808_ok : checkTreeNode 11 72 11 [1,4,10,6,8,3,9,7,0,2] [] [] t129808 = true := by
  decide +kernel
def t129807 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t129807_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,9,7,0,2] [10] [] t129807 = true := by
  decide +kernel
def t129806 : CertTree := (.conflictDup 3 6 7 9)
theorem t129806_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,7,10,2] [9] [] t129806 = true := by
  decide +kernel
def t129805 : CertTree := (.conflictDup 3 6 6 8)
theorem t129805_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,10,7,0,2] [9] [] t129805 = true := by
  decide +kernel
def t129804 : CertTree := (.conflictDup 1 3 3 5)
theorem t129804_ok : checkTreeNode 11 72 11 [1,4,10,6,8,3,0,7,0,2] [9] [] t129804 = true := by
  decide +kernel
def t129803 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t129803_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,7,0,2] [10,9] [] t129803 = true := by
  decide +kernel
def t129802 : CertTree := (.advance 8 10 t166326)
theorem t129802_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,7,8,9,2] [] [] t129802 = true := by
  dsimp only [t129802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166326_ok]
  decide +kernel
def t129801 : CertTree := (.advance 4 6 t166325)
theorem t129801_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,7,9,0,2] [] [] t129801 = true := by
  dsimp only [t129801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166325_ok]
  decide +kernel
def t129800 : CertTree := (.advance 8 10 t166324)
theorem t129800_ok : checkTreeNode 11 72 11 [1,4,8,6,0,3,7,0,9,2] [] [] t129800 = true := by
  dsimp only [t129800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166324_ok]
  decide +kernel
def t129799 : CertTree := (.advance 8 10 t166323)
theorem t129799_ok : checkTreeNode 11 72 11 [1,4,0,6,7,3,0,8,9,2] [] [] t129799 = true := by
  dsimp only [t129799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166323_ok]
  decide +kernel
def t129798 : CertTree := (.branch false t166320 [(2,t166321),(8,t166322)])
theorem t129798_ok : checkTreeNode 11 72 11 [1,4,0,6,7,3,9,8,0,2] [] [] t129798 = true := by
  dsimp only [t129798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166320_ok,t166321_ok,t166322_ok]
  decide +kernel
def t129797 : CertTree := (.advance 5 7 t166319)
theorem t129797_ok : checkTreeNode 11 72 11 [1,4,0,6,7,3,8,9,0,2] [] [] t129797 = true := by
  dsimp only [t129797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166319_ok]
  decide +kernel
def t129796 : CertTree := (.advance 0 3 t166318)
theorem t129796_ok : checkTreeNode 11 72 11 [1,4,6,0,0,3,0,8,7,2] [] [] t129796 = true := by
  dsimp only [t129796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166318_ok]
  decide +kernel
def t129795 : CertTree := (.advance 0 3 t166317)
theorem t129795_ok : checkTreeNode 11 72 11 [1,4,6,8,0,3,0,0,7,2] [] [] t129795 = true := by
  dsimp only [t129795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166317_ok]
  decide +kernel
def t90261 : CertTree := (.branch false t129829 [(2,t129830),(4,t129831),(6,t129832)])
theorem t90261_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,0,8,7,2] [] [] t90261 = true := by
  dsimp only [t90261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129829_ok,t129830_ok,t129831_ok,t129832_ok]
  decide +kernel
def t90260 : CertTree := (.branch false t129825 [(2,t129826),(4,t129827),(7,t129828)])
theorem t90260_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,8,0,7,2] [] [] t90260 = true := by
  dsimp only [t90260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129825_ok,t129826_ok,t129827_ok,t129828_ok]
  decide +kernel
def t90259 : CertTree := (.branch false t129821 [(2,t129822),(6,t129823),(7,t129824)])
theorem t90259_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,0,0,7,2] [] [] t90259 = true := by
  dsimp only [t90259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129821_ok,t129822_ok,t129823_ok,t129824_ok]
  decide +kernel
def t90258 : CertTree := (.branch false t129817 [(4,t129818),(6,t129819),(7,t129820)])
theorem t90258_ok : checkTreeNode 11 72 10 [1,4,8,6,0,3,0,0,7,2] [] [] t90258 = true := by
  dsimp only [t90258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129817_ok,t129818_ok,t129819_ok,t129820_ok]
  decide +kernel
def t90257 : CertTree := (.branch false t129812 [(2,t129813),(4,t129814),(6,t129815),(7,t129816)])
theorem t90257_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,0,0,7,2] [8] [] t90257 = true := by
  dsimp only [t90257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129812_ok,t129813_ok,t129814_ok,t129815_ok,t129816_ok]
  decide +kernel
def t90256 : CertTree := (.advance 8 10 t129811)
theorem t90256_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,9,7,8,2] [] [] t90256 = true := by
  dsimp only [t90256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129811_ok]
  decide +kernel
def t90255 : CertTree := (.conflictDup 3 5 7 9)
theorem t90255_ok : checkTreeNode 11 72 10 [1,4,0,6,9,3,0,7,8,2] [] [] t90255 = true := by
  decide +kernel
def t90254 : CertTree := (.conflictDup 2 4 7 9)
theorem t90254_ok : checkTreeNode 11 72 10 [1,4,9,6,0,3,0,7,8,2] [] [] t90254 = true := by
  decide +kernel
def t90253 : CertTree := (.advance 8 10 t129810)
theorem t90253_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,0,7,8,2] [9] [] t90253 = true := by
  dsimp only [t90253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129810_ok]
  decide +kernel
def t90252 : CertTree := (.conflictDup 5 7 8 10)
theorem t90252_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,8,7,9,2] [] [] t90252 = true := by
  decide +kernel
def t90251 : CertTree := (.conflictDup 3 5 6 8)
theorem t90251_ok : checkTreeNode 11 72 10 [1,4,0,6,9,3,8,7,0,2] [] [] t90251 = true := by
  decide +kernel
def t90250 : CertTree := (.conflictDup 2 4 6 8)
theorem t90250_ok : checkTreeNode 11 72 10 [1,4,9,6,0,3,8,7,0,2] [] [] t90250 = true := by
  decide +kernel
def t90249 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t90249_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,8,7,0,2] [9] [] t90249 = true := by
  decide +kernel
def t90248 : CertTree := (.conflictDup 4 6 8 10)
theorem t90248_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,0,7,9,2] [] [] t90248 = true := by
  decide +kernel
def t90247 : CertTree := (.branch false t129807 [(2,t129808),(8,t129809)])
theorem t90247_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,9,7,0,2] [] [] t90247 = true := by
  dsimp only [t90247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129807_ok,t129808_ok,t129809_ok]
  decide +kernel
def t90246 : CertTree := (.conflictDup 0 3 3 5)
theorem t90246_ok : checkTreeNode 11 72 10 [1,4,9,6,8,3,0,7,0,2] [] [] t90246 = true := by
  decide +kernel
def t90245 : CertTree := (.branch false t129803 [(2,t129804),(6,t129805),(8,t129806)])
theorem t90245_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,0,7,0,2] [9] [] t90245 = true := by
  dsimp only [t90245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129803_ok,t129804_ok,t129805_ok,t129806_ok]
  decide +kernel
def t90244 : CertTree := (.conflictDup 1 4 7 10)
theorem t90244_ok : checkTreeNode 11 72 10 [1,4,8,6,0,3,0,7,9,2] [] [] t90244 = true := by
  decide +kernel
def t90243 : CertTree := (.conflictDup 0 4 5 8)
theorem t90243_ok : checkTreeNode 11 72 10 [1,4,8,6,0,3,9,7,0,2] [] [] t90243 = true := by
  decide +kernel
def t90242 : CertTree := (.conflictDup 1 3 4 6)
theorem t90242_ok : checkTreeNode 11 72 10 [1,4,8,6,9,3,0,7,0,2] [] [] t90242 = true := by
  decide +kernel
def t90241 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90241_ok : checkTreeNode 11 72 10 [1,4,8,6,0,3,0,7,0,2] [9] [] t90241 = true := by
  decide +kernel
def t90240 : CertTree := (.advance 5 7 t129802)
theorem t90240_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,7,8,9,2] [] [] t90240 = true := by
  dsimp only [t90240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129802_ok]
  decide +kernel
def t90239 : CertTree := (.conflictDup 3 5 6 8)
theorem t90239_ok : checkTreeNode 11 72 10 [1,4,0,6,9,3,7,8,0,2] [] [] t90239 = true := by
  decide +kernel
def t90238 : CertTree := (.conflictDup 2 4 6 8)
theorem t90238_ok : checkTreeNode 11 72 10 [1,4,9,6,0,3,7,8,0,2] [] [] t90238 = true := by
  decide +kernel
def t90237 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t90237_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,7,8,0,2] [9] [] t90237 = true := by
  decide +kernel
def t90236 : CertTree := (.conflictDup 4 6 8 10)
theorem t90236_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,7,0,9,2] [] [] t90236 = true := by
  decide +kernel
def t90235 : CertTree := (.advance 5 7 t129801)
theorem t90235_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,7,9,0,2] [] [] t90235 = true := by
  dsimp only [t90235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129801_ok]
  decide +kernel
def t90234 : CertTree := (.conflictDup 0 3 3 5)
theorem t90234_ok : checkTreeNode 11 72 10 [1,4,9,6,8,3,7,0,0,2] [] [] t90234 = true := by
  decide +kernel
def t90233 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t90233_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,7,0,0,2] [9] [] t90233 = true := by
  decide +kernel
def t90232 : CertTree := (.advance 5 7 t129800)
theorem t90232_ok : checkTreeNode 11 72 10 [1,4,8,6,0,3,7,0,9,2] [] [] t90232 = true := by
  dsimp only [t90232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129800_ok]
  decide +kernel
def t90231 : CertTree := (.conflictDup 0 4 5 8)
theorem t90231_ok : checkTreeNode 11 72 10 [1,4,8,6,0,3,7,9,0,2] [] [] t90231 = true := by
  decide +kernel
def t90230 : CertTree := (.conflictDup 0 4 4 7)
theorem t90230_ok : checkTreeNode 11 72 10 [1,4,8,6,9,3,7,0,0,2] [] [] t90230 = true := by
  decide +kernel
def t90229 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t90229_ok : checkTreeNode 11 72 10 [1,4,8,6,0,3,7,0,0,2] [9] [] t90229 = true := by
  decide +kernel
def t90228 : CertTree := (.advance 4 6 t129799)
theorem t90228_ok : checkTreeNode 11 72 10 [1,4,0,6,7,3,0,8,9,2] [] [] t90228 = true := by
  dsimp only [t90228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129799_ok]
  decide +kernel
def t90227 : CertTree := (.advance 4 6 t129798)
theorem t90227_ok : checkTreeNode 11 72 10 [1,4,0,6,7,3,9,8,0,2] [] [] t90227 = true := by
  dsimp only [t90227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129798_ok]
  decide +kernel
def t90226 : CertTree := (.conflictDup 1 3 3 5)
theorem t90226_ok : checkTreeNode 11 72 10 [1,4,9,6,7,3,0,8,0,2] [] [] t90226 = true := by
  decide +kernel
def t90225 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(1667,p 0x5252)] [])
theorem t90225_ok : checkTreeNode 11 72 10 [1,4,0,6,7,3,0,8,0,2] [9] [] t90225 = true := by
  decide +kernel
def t90224 : CertTree := (.conflictDup 5 7 8 10)
theorem t90224_ok : checkTreeNode 11 72 10 [1,4,0,6,7,3,8,0,9,2] [] [] t90224 = true := by
  decide +kernel
def t90223 : CertTree := (.advance 4 6 t129797)
theorem t90223_ok : checkTreeNode 11 72 10 [1,4,0,6,7,3,8,9,0,2] [] [] t90223 = true := by
  dsimp only [t90223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129797_ok]
  decide +kernel
def t90222 : CertTree := (.conflictDup 1 3 3 5)
theorem t90222_ok : checkTreeNode 11 72 10 [1,4,9,6,7,3,8,0,0,2] [] [] t90222 = true := by
  decide +kernel
def t90221 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t90221_ok : checkTreeNode 11 72 10 [1,4,0,6,7,3,8,0,0,2] [9] [] t90221 = true := by
  decide +kernel
def t90220 : CertTree := (.conflictDup 1 4 7 9)
theorem t90220_ok : checkTreeNode 11 72 10 [1,4,7,6,0,3,0,9,8,2] [] [] t90220 = true := by
  decide +kernel
def t90219 : CertTree := (.conflictDup 0 3 5 7)
theorem t90219_ok : checkTreeNode 11 72 10 [1,4,7,6,0,3,9,0,8,2] [] [] t90219 = true := by
  decide +kernel
def t90218 : CertTree := (.conflictDup 0 3 4 6)
theorem t90218_ok : checkTreeNode 11 72 10 [1,4,7,6,9,3,0,0,8,2] [] [] t90218 = true := by
  decide +kernel
def t90217 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t90217_ok : checkTreeNode 11 72 10 [1,4,7,6,0,3,0,0,8,2] [9] [] t90217 = true := by
  decide +kernel
def t90216 : CertTree := (.conflictDup 1 3 8 10)
theorem t90216_ok : checkTreeNode 11 72 10 [1,4,7,6,0,3,0,8,9,2] [] [] t90216 = true := by
  decide +kernel
def t90215 : CertTree := (.conflictDup 1 4 6 8)
theorem t90215_ok : checkTreeNode 11 72 10 [1,4,7,6,0,3,9,8,0,2] [] [] t90215 = true := by
  decide +kernel
def t90214 : CertTree := (.conflictDup 0 3 4 6)
theorem t90214_ok : checkTreeNode 11 72 10 [1,4,7,6,9,3,0,8,0,2] [] [] t90214 = true := by
  decide +kernel
def t90213 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90213_ok : checkTreeNode 11 72 10 [1,4,7,6,0,3,0,8,0,2] [9] [] t90213 = true := by
  decide +kernel
def t90212 : CertTree := (.advance 1 3 t129796)
theorem t90212_ok : checkTreeNode 11 72 10 [1,4,6,0,0,3,0,8,7,2] [] [] t90212 = true := by
  dsimp only [t90212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129796_ok]
  decide +kernel
def t90211 : CertTree := (.advance 1 3 t129795)
theorem t90211_ok : checkTreeNode 11 72 10 [1,4,6,8,0,3,0,0,7,2] [] [] t90211 = true := by
  dsimp only [t90211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129795_ok]
  decide +kernel
def t90210 : CertTree := (.conflictDup 0 3 8 10)
theorem t90210_ok : checkTreeNode 11 72 10 [1,4,6,8,0,3,0,7,9,2] [] [] t90210 = true := by
  decide +kernel
def t90209 : CertTree := (.conflictDup 0 4 5 8)
theorem t90209_ok : checkTreeNode 11 72 10 [1,4,6,8,0,3,9,7,0,2] [] [] t90209 = true := by
  decide +kernel
def t90208 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t90208_ok : checkTreeNode 11 72 10 [1,4,6,8,9,3,0,7,0,2] [] [] t90208 = true := by
  decide +kernel
def t90207 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90207_ok : checkTreeNode 11 72 10 [1,4,6,8,0,3,0,7,0,2] [9] [] t90207 = true := by
  decide +kernel
def t90206 : CertTree := (.conflictDup 0 3 8 10)
theorem t90206_ok : checkTreeNode 11 72 10 [1,4,6,7,0,3,0,8,9,2] [] [] t90206 = true := by
  decide +kernel
def t90205 : CertTree := (.conflictDup 1 4 6 8)
theorem t90205_ok : checkTreeNode 11 72 10 [1,4,6,7,0,3,9,8,0,2] [] [] t90205 = true := by
  decide +kernel
def t90204 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t90204_ok : checkTreeNode 11 72 10 [1,4,6,7,9,3,0,8,0,2] [] [] t90204 = true := by
  decide +kernel
def t90203 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90203_ok : checkTreeNode 11 72 10 [1,4,6,7,0,3,0,8,0,2] [9] [] t90203 = true := by
  decide +kernel
def t54380 : CertTree := (.advance 8 10 t90261)
theorem t54380_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,8,7,2] [] [] t54380 = true := by
  dsimp only [t54380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90261_ok]
  decide +kernel
def t54379 : CertTree := (.advance 8 10 t90260)
theorem t54379_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,8,0,7,2] [] [] t54379 = true := by
  dsimp only [t54379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90260_ok]
  decide +kernel
def t54378 : CertTree := (.advance 8 10 t90259)
theorem t54378_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,0,0,7,2] [] [] t54378 = true := by
  dsimp only [t54378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90259_ok]
  decide +kernel
def t54377 : CertTree := (.advance 8 10 t90258)
theorem t54377_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,0,0,7,2] [] [] t54377 = true := by
  dsimp only [t54377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90258_ok]
  decide +kernel
def t54376 : CertTree := (.advance 8 10 t90257)
theorem t54376_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,0,7,2] [8] [] t54376 = true := by
  dsimp only [t54376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90257_ok]
  decide +kernel
def t54375 : CertTree := (.branch false t90253 [(2,t90254),(4,t90255),(6,t90256)])
theorem t54375_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,7,8,2] [] [] t54375 = true := by
  dsimp only [t54375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90253_ok,t90254_ok,t90255_ok,t90256_ok]
  decide +kernel
def t54374 : CertTree := (.branch false t90249 [(2,t90250),(4,t90251),(8,t90252)])
theorem t54374_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,8,7,0,2] [] [] t54374 = true := by
  dsimp only [t54374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90249_ok,t90250_ok,t90251_ok,t90252_ok]
  decide +kernel
def t54373 : CertTree := (.branch false t90245 [(2,t90246),(6,t90247),(8,t90248)])
theorem t54373_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,0,7,0,2] [] [] t54373 = true := by
  dsimp only [t54373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90245_ok,t90246_ok,t90247_ok,t90248_ok]
  decide +kernel
def t54372 : CertTree := (.branch false t90241 [(4,t90242),(6,t90243),(8,t90244)])
theorem t54372_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,0,7,0,2] [] [] t54372 = true := by
  dsimp only [t54372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90241_ok,t90242_ok,t90243_ok,t90244_ok]
  decide +kernel
def t54371 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t54371_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,7,0,2] [8] [] t54371 = true := by
  decide +kernel
def t54370 : CertTree := (.conflictDup 5 7 8 10)
theorem t54370_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,7,0,8,2] [] [] t54370 = true := by
  decide +kernel
def t54369 : CertTree := (.branch false t90237 [(2,t90238),(4,t90239),(8,t90240)])
theorem t54369_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,7,8,0,2] [] [] t54369 = true := by
  dsimp only [t54369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90237_ok,t90238_ok,t90239_ok,t90240_ok]
  decide +kernel
def t54368 : CertTree := (.branch false t90233 [(2,t90234),(7,t90235),(8,t90236)])
theorem t54368_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,7,0,0,2] [] [] t54368 = true := by
  dsimp only [t54368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90233_ok,t90234_ok,t90235_ok,t90236_ok]
  decide +kernel
def t54367 : CertTree := (.branch false t90229 [(4,t90230),(7,t90231),(8,t90232)])
theorem t54367_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,7,0,0,2] [] [] t54367 = true := by
  dsimp only [t54367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90229_ok,t90230_ok,t90231_ok,t90232_ok]
  decide +kernel
def t54366 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t54366_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,7,0,0,2] [8] [] t54366 = true := by
  decide +kernel
def t54365 : CertTree := (.conflictDup 4 6 8 10)
theorem t54365_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,0,0,8,2] [] [] t54365 = true := by
  decide +kernel
def t54364 : CertTree := (.branch false t90225 [(2,t90226),(6,t90227),(8,t90228)])
theorem t54364_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,0,8,0,2] [] [] t54364 = true := by
  dsimp only [t54364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90225_ok,t90226_ok,t90227_ok,t90228_ok]
  decide +kernel
def t54363 : CertTree := (.branch false t90221 [(2,t90222),(7,t90223),(8,t90224)])
theorem t54363_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,8,0,0,2] [] [] t54363 = true := by
  dsimp only [t54363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90221_ok,t90222_ok,t90223_ok,t90224_ok]
  decide +kernel
def t54362 : CertTree := (.conflictDup 0 3 3 5)
theorem t54362_ok : checkTreeNode 11 72 9 [1,4,8,6,7,3,0,0,0,2] [] [] t54362 = true := by
  decide +kernel
def t54361 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t54361_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,0,0,0,2] [8] [] t54361 = true := by
  decide +kernel
def t54360 : CertTree := (.branch false t90217 [(4,t90218),(6,t90219),(7,t90220)])
theorem t54360_ok : checkTreeNode 11 72 9 [1,4,7,6,0,3,0,0,8,2] [] [] t54360 = true := by
  dsimp only [t54360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90217_ok,t90218_ok,t90219_ok,t90220_ok]
  decide +kernel
def t54359 : CertTree := (.branch false t90213 [(4,t90214),(6,t90215),(8,t90216)])
theorem t54359_ok : checkTreeNode 11 72 9 [1,4,7,6,0,3,0,8,0,2] [] [] t54359 = true := by
  dsimp only [t54359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90213_ok,t90214_ok,t90215_ok,t90216_ok]
  decide +kernel
def t54358 : CertTree := (.conflictDup 1 3 5 7)
theorem t54358_ok : checkTreeNode 11 72 9 [1,4,7,6,0,3,8,0,0,2] [] [] t54358 = true := by
  decide +kernel
def t54357 : CertTree := (.conflictDup 1 3 4 6)
theorem t54357_ok : checkTreeNode 11 72 9 [1,4,7,6,8,3,0,0,0,2] [] [] t54357 = true := by
  decide +kernel
def t54356 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t54356_ok : checkTreeNode 11 72 9 [1,4,7,6,0,3,0,0,0,2] [8] [] t54356 = true := by
  decide +kernel
def t54355 : CertTree := (.advance 8 10 t90212)
theorem t54355_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,0,8,7,2] [] [] t54355 = true := by
  dsimp only [t54355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90212_ok]
  decide +kernel
def t54354 : CertTree := (.conflictDup 0 3 5 7)
theorem t54354_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,8,0,7,2] [] [] t54354 = true := by
  decide +kernel
def t54353 : CertTree := (.conflictDup 0 3 4 6)
theorem t54353_ok : checkTreeNode 11 72 9 [1,4,6,0,8,3,0,0,7,2] [] [] t54353 = true := by
  decide +kernel
def t54352 : CertTree := (.advance 8 10 t90211)
theorem t54352_ok : checkTreeNode 11 72 9 [1,4,6,8,0,3,0,0,7,2] [] [] t54352 = true := by
  dsimp only [t54352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90211_ok]
  decide +kernel
def t54351 : CertTree := (.dual 5 [(1,p 0x153c73986962106),(1,p 0x4cf1ce61a2108),(1,p 0x739c2108)] [])
theorem t54351_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,0,0,7,2] [8] [] t54351 = true := by
  decide +kernel
def t54350 : CertTree := (.conflictDup 1 3 8 10)
theorem t54350_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,0,7,8,2] [] [] t54350 = true := by
  decide +kernel
def t54349 : CertTree := (.conflictDup 0 3 5 7)
theorem t54349_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,8,7,0,2] [] [] t54349 = true := by
  decide +kernel
def t54348 : CertTree := (.conflictDup 0 3 4 6)
theorem t54348_ok : checkTreeNode 11 72 9 [1,4,6,0,8,3,0,7,0,2] [] [] t54348 = true := by
  decide +kernel
def t54347 : CertTree := (.branch false t90207 [(4,t90208),(6,t90209),(8,t90210)])
theorem t54347_ok : checkTreeNode 11 72 9 [1,4,6,8,0,3,0,7,0,2] [] [] t54347 = true := by
  dsimp only [t54347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90207_ok,t90208_ok,t90209_ok,t90210_ok]
  decide +kernel
def t54346 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t54346_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,0,7,0,2] [8] [] t54346 = true := by
  decide +kernel
def t54345 : CertTree := (.conflictDup 1 3 8 10)
theorem t54345_ok : checkTreeNode 11 72 9 [1,4,6,7,0,3,0,0,8,2] [] [] t54345 = true := by
  decide +kernel
def t54344 : CertTree := (.branch false t90203 [(4,t90204),(6,t90205),(8,t90206)])
theorem t54344_ok : checkTreeNode 11 72 9 [1,4,6,7,0,3,0,8,0,2] [] [] t54344 = true := by
  dsimp only [t54344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90203_ok,t90204_ok,t90205_ok,t90206_ok]
  decide +kernel
def t54343 : CertTree := (.conflictDup 0 3 5 7)
theorem t54343_ok : checkTreeNode 11 72 9 [1,4,6,7,0,3,8,0,0,2] [] [] t54343 = true := by
  decide +kernel
def t54342 : CertTree := (.conflictDup 0 3 4 6)
theorem t54342_ok : checkTreeNode 11 72 9 [1,4,6,7,8,3,0,0,0,2] [] [] t54342 = true := by
  decide +kernel
def t54341 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t54341_ok : checkTreeNode 11 72 9 [1,4,6,7,0,3,0,0,0,2] [8] [] t54341 = true := by
  decide +kernel
def t27948 : CertTree := (.branch false t54376 [(2,t54377),(4,t54378),(6,t54379),(7,t54380)])
theorem t27948_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,0,7,2] [] [] t27948 = true := by
  dsimp only [t27948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54376_ok,t54377_ok,t54378_ok,t54379_ok,t54380_ok]
  decide +kernel
def t27947 : CertTree := (.branch false t54371 [(2,t54372),(4,t54373),(6,t54374),(8,t54375)])
theorem t27947_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,7,0,2] [] [] t27947 = true := by
  dsimp only [t27947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54371_ok,t54372_ok,t54373_ok,t54374_ok,t54375_ok]
  decide +kernel
def t27946 : CertTree := (.branch false t54366 [(2,t54367),(4,t54368),(7,t54369),(8,t54370)])
theorem t27946_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,7,0,0,2] [] [] t27946 = true := by
  dsimp only [t27946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54366_ok,t54367_ok,t54368_ok,t54369_ok,t54370_ok]
  decide +kernel
def t27945 : CertTree := (.branch false t54361 [(2,t54362),(6,t54363),(7,t54364),(8,t54365)])
theorem t27945_ok : checkTreeNode 11 72 8 [1,4,0,6,7,3,0,0,0,2] [] [] t27945 = true := by
  dsimp only [t27945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54361_ok,t54362_ok,t54363_ok,t54364_ok,t54365_ok]
  decide +kernel
def t27944 : CertTree := (.branch false t54356 [(4,t54357),(6,t54358),(7,t54359),(8,t54360)])
theorem t27944_ok : checkTreeNode 11 72 8 [1,4,7,6,0,3,0,0,0,2] [] [] t27944 = true := by
  dsimp only [t27944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54356_ok,t54357_ok,t54358_ok,t54359_ok,t54360_ok]
  decide +kernel
def t27943 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t27943_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,0,0,2] [7] [] t27943 = true := by
  decide +kernel
def t27942 : CertTree := (.branch false t54351 [(3,t54352),(4,t54353),(6,t54354),(7,t54355)])
theorem t27942_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,0,0,7,2] [] [] t27942 = true := by
  dsimp only [t27942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54351_ok,t54352_ok,t54353_ok,t54354_ok,t54355_ok]
  decide +kernel
def t27941 : CertTree := (.branch false t54346 [(3,t54347),(4,t54348),(6,t54349),(8,t54350)])
theorem t27941_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,0,7,0,2] [] [] t27941 = true := by
  dsimp only [t27941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54346_ok,t54347_ok,t54348_ok,t54349_ok,t54350_ok]
  decide +kernel
def t27940 : CertTree := (.conflictDup 1 3 5 7)
theorem t27940_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,7,0,0,2] [] [] t27940 = true := by
  decide +kernel
def t27939 : CertTree := (.conflictDup 1 3 4 6)
theorem t27939_ok : checkTreeNode 11 72 8 [1,4,6,0,7,3,0,0,0,2] [] [] t27939 = true := by
  decide +kernel
def t27938 : CertTree := (.branch false t54341 [(4,t54342),(6,t54343),(7,t54344),(8,t54345)])
theorem t27938_ok : checkTreeNode 11 72 8 [1,4,6,7,0,3,0,0,0,2] [] [] t27938 = true := by
  dsimp only [t27938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54341_ok,t54342_ok,t54343_ok,t54344_ok,t54345_ok]
  decide +kernel
def t27937 : CertTree := (.dual 8 [(1,p 0x1555520e61e68a41842082102),(1,p 0x5511ce71a2108)] [])
theorem t27937_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,0,0,0,2] [7] [] t27937 = true := by
  decide +kernel
def t11579 : CertTree := (.branch false t27943 [(2,t27944),(4,t27945),(6,t27946),(7,t27947),(8,t27948)])
theorem t11579_ok : checkTreeNode 11 72 7 [1,4,0,6,0,3,0,0,0,2] [] [] t11579 = true := by
  dsimp only [t11579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27943_ok,t27944_ok,t27945_ok,t27946_ok,t27947_ok,t27948_ok]
  decide +kernel
def t11578 : CertTree := (.branch false t27937 [(3,t27938),(4,t27939),(6,t27940),(7,t27941),(8,t27942)])
theorem t11578_ok : checkTreeNode 11 72 7 [1,4,6,0,0,3,0,0,0,2] [] [] t11578 = true := by
  dsimp only [t11578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27937_ok,t27938_ok,t27939_ok,t27940_ok,t27941_ok,t27942_ok]
  decide +kernel
end Pure11L72
