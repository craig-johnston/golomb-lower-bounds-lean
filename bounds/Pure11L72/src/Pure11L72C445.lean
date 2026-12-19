import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157211 : CertTree := (.conflictDup 5 7 8 10)
theorem t157211_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,2,8,7,6] [] [] t157211 = true := by
  decide +kernel
def t157210 : CertTree := (.conflictDup 0 3 7 9)
theorem t157210_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,2,8,7,6] [] [] t157210 = true := by
  decide +kernel
def t157209 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157209_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,2,8,7,6] [11] [] t157209 = true := by
  decide +kernel
def t157208 : CertTree := (.conflictDup 6 8 8 10)
theorem t157208_ok : checkTreeNode 11 72 12 [1,3,0,5,9,8,2,11,7,6] [] [] t157208 = true := by
  decide +kernel
def t157207 : CertTree := (.conflictDup 1 4 4 7)
theorem t157207_ok : checkTreeNode 11 72 12 [1,3,11,5,9,8,2,0,7,6] [] [] t157207 = true := by
  decide +kernel
def t157206 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157206_ok : checkTreeNode 11 72 12 [1,3,0,5,9,8,2,0,7,6] [11] [] t157206 = true := by
  decide +kernel
def t157205 : CertTree := (.conflictDup 4 6 7 10)
theorem t157205_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,2,7,8,6] [] [] t157205 = true := by
  decide +kernel
def t157204 : CertTree := (.conflictDup 1 3 8 10)
theorem t157204_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,2,7,8,6] [] [] t157204 = true := by
  decide +kernel
def t157203 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157203_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,2,7,8,6] [11] [] t157203 = true := by
  decide +kernel
def t157202 : CertTree := (.conflictDup 5 8 8 10)
theorem t157202_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,2,7,11,6] [] [] t157202 = true := by
  decide +kernel
def t157201 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t157201_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,2,7,0,6] [] [] t157201 = true := by
  decide +kernel
def t157200 : CertTree := (.dual 4 [(1,p 0x2a4a5025271e2948)] [])
theorem t157200_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,2,7,0,6] [] [] t157200 = true := by
  decide +kernel
def t157199 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157199_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,2,7,0,6] [11] [] t157199 = true := by
  decide +kernel
def t157198 : CertTree := (.conflictDup 4 6 6 9)
theorem t157198_ok : checkTreeNode 11 72 12 [1,3,0,5,8,11,2,7,10,6] [] [] t157198 = true := by
  decide +kernel
def t157197 : CertTree := (.conflictDup 2 4 8 10)
theorem t157197_ok : checkTreeNode 11 72 12 [1,3,11,5,8,0,2,7,10,6] [] [] t157197 = true := by
  decide +kernel
def t157196 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157196_ok : checkTreeNode 11 72 12 [1,3,0,5,8,0,2,7,10,6] [11] [] t157196 = true := by
  decide +kernel
def t157195 : CertTree := (.conflictDup 4 6 7 9)
theorem t157195_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,2,10,8,6] [] [] t157195 = true := by
  decide +kernel
def t157194 : CertTree := (.conflictDup 1 3 8 10)
theorem t157194_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,2,10,8,6] [] [] t157194 = true := by
  decide +kernel
def t157193 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157193_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,2,10,8,6] [11] [] t157193 = true := by
  decide +kernel
def t157192 : CertTree := (.conflictDup 4 7 7 9)
theorem t157192_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,2,11,8,6] [] [] t157192 = true := by
  decide +kernel
def t157191 : CertTree := (.conflictDup 1 3 8 10)
theorem t157191_ok : checkTreeNode 11 72 12 [1,3,11,5,10,7,2,0,8,6] [] [] t157191 = true := by
  decide +kernel
def t157190 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157190_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,2,0,8,6] [11] [] t157190 = true := by
  decide +kernel
def t157189 : CertTree := (.conflictDup 5 8 8 10)
theorem t157189_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,2,8,11,6] [] [] t157189 = true := by
  decide +kernel
def t157188 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t157188_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,2,8,0,6] [] [] t157188 = true := by
  decide +kernel
def t157187 : CertTree := (.dual 4 [(1,p 0x2a4a5025271e2948)] [])
theorem t157187_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,2,8,0,6] [] [] t157187 = true := by
  decide +kernel
def t157186 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157186_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,2,8,0,6] [11] [] t157186 = true := by
  decide +kernel
def t157185 : CertTree := (.conflictDup 3 5 6 8)
theorem t157185_ok : checkTreeNode 11 72 12 [1,3,0,5,8,7,2,11,10,6] [] [] t157185 = true := by
  decide +kernel
def t157184 : CertTree := (.conflictDup 2 4 8 10)
theorem t157184_ok : checkTreeNode 11 72 12 [1,3,11,5,8,7,2,0,10,6] [] [] t157184 = true := by
  decide +kernel
def t157183 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157183_ok : checkTreeNode 11 72 12 [1,3,0,5,8,7,2,0,10,6] [11] [] t157183 = true := by
  decide +kernel
def t157182 : CertTree := (.conflictDup 3 6 7 10)
theorem t157182_ok : checkTreeNode 11 72 12 [1,3,0,5,7,11,2,8,9,6] [] [] t157182 = true := by
  decide +kernel
def t157181 : CertTree := (.conflictDup 0 3 8 10)
theorem t157181_ok : checkTreeNode 11 72 12 [1,3,11,5,7,0,2,8,9,6] [] [] t157181 = true := by
  decide +kernel
def t157180 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157180_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,2,8,9,6] [11] [] t157180 = true := by
  decide +kernel
def t157179 : CertTree := (.conflictDup 6 8 8 10)
theorem t157179_ok : checkTreeNode 11 72 12 [1,3,0,5,9,8,2,11,6,7] [] [] t157179 = true := by
  decide +kernel
def t157178 : CertTree := (.conflictDup 1 4 4 7)
theorem t157178_ok : checkTreeNode 11 72 12 [1,3,11,5,9,8,2,0,6,7] [] [] t157178 = true := by
  decide +kernel
def t157177 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157177_ok : checkTreeNode 11 72 12 [1,3,0,5,9,8,2,0,6,7] [11] [] t157177 = true := by
  decide +kernel
def t157176 : CertTree := (.conflictDup 4 6 7 9)
theorem t157176_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,2,11,6,8] [] [] t157176 = true := by
  decide +kernel
def t157175 : CertTree := (.conflictDup 1 3 8 10)
theorem t157175_ok : checkTreeNode 11 72 12 [1,3,11,5,10,7,2,0,6,8] [] [] t157175 = true := by
  decide +kernel
def t157174 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157174_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,2,0,6,8] [11] [] t157174 = true := by
  decide +kernel
def t120175 : CertTree := (.branch false t157209 [(2,t157210),(5,t157211)])
theorem t120175_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,2,8,7,6] [] [] t120175 = true := by
  dsimp only [t120175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157209_ok,t157210_ok,t157211_ok]
  decide +kernel
def t120174 : CertTree := (.branch false t157206 [(2,t157207),(7,t157208)])
theorem t120174_ok : checkTreeNode 11 72 11 [1,3,0,5,9,8,2,0,7,6] [] [] t120174 = true := by
  dsimp only [t120174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157206_ok,t157207_ok,t157208_ok]
  decide +kernel
def t120173 : CertTree := (.branch false t157203 [(2,t157204),(4,t157205)])
theorem t120173_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,2,7,8,6] [] [] t120173 = true := by
  dsimp only [t120173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157203_ok,t157204_ok,t157205_ok]
  decide +kernel
def t120172 : CertTree := (.conflictDup 3 5 7 9)
theorem t120172_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,2,7,8,6] [] [] t120172 = true := by
  decide +kernel
def t120171 : CertTree := (.conflictDup 0 3 8 10)
theorem t120171_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,2,7,8,6] [] [] t120171 = true := by
  decide +kernel
def t120170 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120170_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,2,7,8,6] [10] [] t120170 = true := by
  decide +kernel
def t120169 : CertTree := (.branch false t157199 [(2,t157200),(4,t157201),(8,t157202)])
theorem t120169_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,2,7,0,6] [] [] t120169 = true := by
  dsimp only [t120169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157199_ok,t157200_ok,t157201_ok,t157202_ok]
  decide +kernel
def t120168 : CertTree := (.branch false t157196 [(2,t157197),(5,t157198)])
theorem t120168_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,2,7,10,6] [] [] t120168 = true := by
  dsimp only [t120168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157196_ok,t157197_ok,t157198_ok]
  decide +kernel
def t120167 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t120167_ok : checkTreeNode 11 72 11 [1,3,0,5,8,10,2,7,0,6] [] [] t120167 = true := by
  decide +kernel
def t120166 : CertTree := (.conflictDup 1 3 3 5)
theorem t120166_ok : checkTreeNode 11 72 11 [1,3,10,5,8,0,2,7,0,6] [] [] t120166 = true := by
  decide +kernel
def t120165 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120165_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,2,7,0,6] [10] [] t120165 = true := by
  decide +kernel
def t120164 : CertTree := (.branch false t157193 [(2,t157194),(4,t157195)])
theorem t120164_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,2,10,8,6] [] [] t120164 = true := by
  dsimp only [t120164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157193_ok,t157194_ok,t157195_ok]
  decide +kernel
def t120163 : CertTree := (.branch false t157190 [(2,t157191),(7,t157192)])
theorem t120163_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,2,0,8,6] [] [] t120163 = true := by
  dsimp only [t120163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157190_ok,t157191_ok,t157192_ok]
  decide +kernel
def t120162 : CertTree := (.conflictDup 0 3 8 10)
theorem t120162_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,2,0,8,6] [] [] t120162 = true := by
  decide +kernel
def t120161 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t120161_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,2,0,8,6] [10] [] t120161 = true := by
  decide +kernel
def t120160 : CertTree := (.branch false t157186 [(2,t157187),(4,t157188),(8,t157189)])
theorem t120160_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,2,8,0,6] [] [] t120160 = true := by
  dsimp only [t120160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157186_ok,t157187_ok,t157188_ok,t157189_ok]
  decide +kernel
def t120159 : CertTree := (.branch false t157183 [(2,t157184),(7,t157185)])
theorem t120159_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,2,0,10,6] [] [] t120159 = true := by
  dsimp only [t120159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157183_ok,t157184_ok,t157185_ok]
  decide +kernel
def t120158 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t120158_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,2,10,0,6] [] [] t120158 = true := by
  decide +kernel
def t120157 : CertTree := (.conflictDup 2 4 4 6)
theorem t120157_ok : checkTreeNode 11 72 11 [1,3,10,5,8,7,2,0,0,6] [] [] t120157 = true := by
  decide +kernel
def t120156 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120156_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,2,0,0,6] [10] [] t120156 = true := by
  decide +kernel
def t120155 : CertTree := (.conflictDup 4 6 7 9)
theorem t120155_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,2,9,8,6] [] [] t120155 = true := by
  decide +kernel
def t120154 : CertTree := (.conflictDup 0 3 8 10)
theorem t120154_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,2,9,8,6] [] [] t120154 = true := by
  decide +kernel
def t120153 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t120153_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,2,9,8,6] [10] [] t120153 = true := by
  decide +kernel
def t120152 : CertTree := (.conflictDup 4 7 7 9)
theorem t120152_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,2,10,8,6] [] [] t120152 = true := by
  decide +kernel
def t120151 : CertTree := (.conflictDup 0 3 8 10)
theorem t120151_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,2,0,8,6] [] [] t120151 = true := by
  decide +kernel
def t120150 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t120150_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,2,0,8,6] [10] [] t120150 = true := by
  decide +kernel
def t120149 : CertTree := (.branch false t157180 [(2,t157181),(5,t157182)])
theorem t120149_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,2,8,9,6] [] [] t120149 = true := by
  dsimp only [t120149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157180_ok,t157181_ok,t157182_ok]
  decide +kernel
def t120148 : CertTree := (.branch false t157177 [(2,t157178),(7,t157179)])
theorem t120148_ok : checkTreeNode 11 72 11 [1,3,0,5,9,8,2,0,6,7] [] [] t120148 = true := by
  dsimp only [t120148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157177_ok,t157178_ok,t157179_ok]
  decide +kernel
def t120147 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t120147_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,2,7,6,8] [] [] t120147 = true := by
  decide +kernel
def t120146 : CertTree := (.conflictDup 3 5 6 9)
theorem t120146_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,2,7,6,8] [] [] t120146 = true := by
  decide +kernel
def t120145 : CertTree := (.conflictDup 0 3 8 10)
theorem t120145_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,2,7,6,8] [] [] t120145 = true := by
  decide +kernel
def t120144 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120144_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,2,7,6,8] [10] [] t120144 = true := by
  decide +kernel
def t120143 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t120143_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,2,10,6,8] [] [] t120143 = true := by
  decide +kernel
def t120142 : CertTree := (.branch false t157174 [(2,t157175),(7,t157176)])
theorem t120142_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,2,0,6,8] [] [] t120142 = true := by
  dsimp only [t120142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157174_ok,t157175_ok,t157176_ok]
  decide +kernel
def t120141 : CertTree := (.conflictDup 0 3 8 10)
theorem t120141_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,2,0,6,8] [] [] t120141 = true := by
  decide +kernel
def t120140 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120140_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,2,0,6,8] [10] [] t120140 = true := by
  decide +kernel
def t120139 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t120139_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,2,6,9,7] [] [] t120139 = true := by
  decide +kernel
def t120138 : CertTree := (.conflictDup 3 5 7 9)
theorem t120138_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,2,6,9,7] [] [] t120138 = true := by
  decide +kernel
def t120137 : CertTree := (.conflictDup 2 4 7 9)
theorem t120137_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,2,6,9,7] [] [] t120137 = true := by
  decide +kernel
def t120136 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120136_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,2,6,9,7] [10] [] t120136 = true := by
  decide +kernel
def t120135 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t120135_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,2,10,9,7] [] [] t120135 = true := by
  decide +kernel
def t120134 : CertTree := (.conflictDup 4 6 8 10)
theorem t120134_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,2,0,9,7] [] [] t120134 = true := by
  decide +kernel
def t120133 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t120133_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,2,0,9,7] [] [] t120133 = true := by
  decide +kernel
def t120132 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120132_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,2,0,9,7] [10] [] t120132 = true := by
  decide +kernel
def t81653 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t81653_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,2,8,7,6] [] [] t81653 = true := by
  decide +kernel
def t81652 : CertTree := (.advance 6 8 t120175)
theorem t81652_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,2,8,7,6] [] [] t81652 = true := by
  dsimp only [t81652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120175_ok]
  decide +kernel
def t81651 : CertTree := (.conflictDup 0 3 8 10)
theorem t81651_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,2,8,7,6] [] [] t81651 = true := by
  decide +kernel
def t81650 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81650_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,2,8,7,6] [9] [] t81650 = true := by
  decide +kernel
def t81649 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t81649_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,2,9,7,6] [] [] t81649 = true := by
  decide +kernel
def t81648 : CertTree := (.advance 5 7 t120174)
theorem t81648_ok : checkTreeNode 11 72 10 [1,3,0,5,9,8,2,0,7,6] [] [] t81648 = true := by
  dsimp only [t81648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120174_ok]
  decide +kernel
def t81647 : CertTree := (.conflictDup 0 3 8 10)
theorem t81647_ok : checkTreeNode 11 72 10 [1,3,9,5,0,8,2,0,7,6] [] [] t81647 = true := by
  decide +kernel
def t81646 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t81646_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,2,0,7,6] [9] [] t81646 = true := by
  decide +kernel
def t81645 : CertTree := (.branch false t120170 [(2,t120171),(4,t120172),(5,t120173)])
theorem t81645_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,2,7,8,6] [] [] t81645 = true := by
  dsimp only [t81645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120170_ok,t120171_ok,t120172_ok,t120173_ok]
  decide +kernel
def t81644 : CertTree := (.advance 5 7 t120169)
theorem t81644_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,2,7,0,6] [] [] t81644 = true := by
  dsimp only [t81644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120169_ok]
  decide +kernel
def t81643 : CertTree := (.branch false t120165 [(2,t120166),(5,t120167),(8,t120168)])
theorem t81643_ok : checkTreeNode 11 72 10 [1,3,0,5,8,0,2,7,0,6] [] [] t81643 = true := by
  dsimp only [t81643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120165_ok,t120166_ok,t120167_ok,t120168_ok]
  decide +kernel
def t81642 : CertTree := (.branch false t120161 [(2,t120162),(4,t120163),(7,t120164)])
theorem t81642_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,2,0,8,6] [] [] t81642 = true := by
  dsimp only [t81642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120161_ok,t120162_ok,t120163_ok,t120164_ok]
  decide +kernel
def t81641 : CertTree := (.advance 6 8 t120160)
theorem t81641_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,2,8,0,6] [] [] t81641 = true := by
  dsimp only [t81641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120160_ok]
  decide +kernel
def t81640 : CertTree := (.branch false t120156 [(2,t120157),(7,t120158),(8,t120159)])
theorem t81640_ok : checkTreeNode 11 72 10 [1,3,0,5,8,7,2,0,0,6] [] [] t81640 = true := by
  dsimp only [t81640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120156_ok,t120157_ok,t120158_ok,t120159_ok]
  decide +kernel
def t81639 : CertTree := (.branch false t120153 [(2,t120154),(5,t120155)])
theorem t81639_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,2,9,8,6] [] [] t81639 = true := by
  dsimp only [t81639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120153_ok,t120154_ok,t120155_ok]
  decide +kernel
def t81638 : CertTree := (.branch false t120150 [(2,t120151),(7,t120152)])
theorem t81638_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,2,0,8,6] [] [] t81638 = true := by
  dsimp only [t81638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120150_ok,t120151_ok,t120152_ok]
  decide +kernel
def t81637 : CertTree := (.conflictDup 2 4 8 10)
theorem t81637_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,2,0,8,6] [] [] t81637 = true := by
  decide +kernel
def t81636 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t81636_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,2,0,8,6] [9] [] t81636 = true := by
  decide +kernel
def t81635 : CertTree := (.advance 6 8 t120149)
theorem t81635_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,2,8,9,6] [] [] t81635 = true := by
  dsimp only [t81635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120149_ok]
  decide +kernel
def t81634 : CertTree := (.dual 13 [(1,p 0xa94940a49c4a4c2c418820c2),(1,p 0x54a4a0524e24418820c2)] [])
theorem t81634_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,2,8,0,6] [] [] t81634 = true := by
  decide +kernel
def t81633 : CertTree := (.conflictDup 1 3 3 5)
theorem t81633_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,2,8,0,6] [] [] t81633 = true := by
  decide +kernel
def t81632 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t81632_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,2,8,0,6] [9] [] t81632 = true := by
  decide +kernel
def t81631 : CertTree := (.conflictDup 4 6 8 10)
theorem t81631_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,2,0,9,6] [] [] t81631 = true := by
  decide +kernel
def t81630 : CertTree := (.dual 13 [(1,p 0xa94940a49c4a4c2c418820c2),(1,p 0x54a4a0524e24418820c2)] [])
theorem t81630_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,2,9,0,6] [] [] t81630 = true := by
  decide +kernel
def t81629 : CertTree := (.conflictDup 1 4 4 7)
theorem t81629_ok : checkTreeNode 11 72 10 [1,3,9,5,7,8,2,0,0,6] [] [] t81629 = true := by
  decide +kernel
def t81628 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t81628_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,2,0,0,6] [9] [] t81628 = true := by
  decide +kernel
def t81627 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t81627_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,2,8,6,7] [] [] t81627 = true := by
  decide +kernel
def t81626 : CertTree := (.conflictDup 3 5 7 9)
theorem t81626_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,2,8,6,7] [] [] t81626 = true := by
  decide +kernel
def t81625 : CertTree := (.conflictDup 0 3 8 10)
theorem t81625_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,2,8,6,7] [] [] t81625 = true := by
  decide +kernel
def t81624 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81624_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,2,8,6,7] [9] [] t81624 = true := by
  decide +kernel
def t81623 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t81623_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,2,9,6,7] [] [] t81623 = true := by
  decide +kernel
def t81622 : CertTree := (.advance 5 7 t120148)
theorem t81622_ok : checkTreeNode 11 72 10 [1,3,0,5,9,8,2,0,6,7] [] [] t81622 = true := by
  dsimp only [t81622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120148_ok]
  decide +kernel
def t81621 : CertTree := (.conflictDup 0 3 8 10)
theorem t81621_ok : checkTreeNode 11 72 10 [1,3,9,5,0,8,2,0,6,7] [] [] t81621 = true := by
  decide +kernel
def t81620 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t81620_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,2,0,6,7] [9] [] t81620 = true := by
  decide +kernel
def t81619 : CertTree := (.branch false t120144 [(2,t120145),(4,t120146),(5,t120147)])
theorem t81619_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,2,7,6,8] [] [] t81619 = true := by
  dsimp only [t81619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120144_ok,t120145_ok,t120146_ok,t120147_ok]
  decide +kernel
def t81618 : CertTree := (.branch false t120140 [(2,t120141),(4,t120142),(7,t120143)])
theorem t81618_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,2,0,6,8] [] [] t81618 = true := by
  dsimp only [t81618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120140_ok,t120141_ok,t120142_ok,t120143_ok]
  decide +kernel
def t81617 : CertTree := (.branch false t120136 [(2,t120137),(4,t120138),(5,t120139)])
theorem t81617_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,2,6,9,7] [] [] t81617 = true := by
  dsimp only [t81617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120136_ok,t120137_ok,t120138_ok,t120139_ok]
  decide +kernel
def t81616 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t81616_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,2,6,0,7] [] [] t81616 = true := by
  decide +kernel
def t81615 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2)] [])
theorem t81615_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,2,6,0,7] [] [] t81615 = true := by
  decide +kernel
def t81614 : CertTree := (.dual 5 [(1,p 0x1529281293913462902946)] [])
theorem t81614_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,2,6,0,7] [] [] t81614 = true := by
  decide +kernel
def t81613 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t81613_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,2,6,0,7] [9] [] t81613 = true := by
  decide +kernel
def t81612 : CertTree := (.branch false t120132 [(2,t120133),(4,t120134),(7,t120135)])
theorem t81612_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,2,0,9,7] [] [] t81612 = true := by
  dsimp only [t81612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120132_ok,t120133_ok,t120134_ok,t120135_ok]
  decide +kernel
def t81611 : CertTree := (.dual 9999 [(345,p 0x54a4a0524e292622394834518828c2),(1034,p 0x54a4a0524e25261e394824418820c2)] [])
theorem t81611_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,2,9,0,7] [] [] t81611 = true := by
  decide +kernel
def t81610 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210)] [])
theorem t81610_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,2,0,0,7] [] [] t81610 = true := by
  decide +kernel
def t81609 : CertTree := (.dual 5 [(1,p 0xaa64a0e21061e3148)] [])
theorem t81609_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,2,0,0,7] [] [] t81609 = true := by
  decide +kernel
def t81608 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81608_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,2,0,0,7] [9] [] t81608 = true := by
  decide +kernel
def t47779 : CertTree := (.branch false t81650 [(2,t81651),(4,t81652),(5,t81653)])
theorem t47779_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,8,7,6] [] [] t47779 = true := by
  dsimp only [t47779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81650_ok,t81651_ok,t81652_ok,t81653_ok]
  decide +kernel
def t47778 : CertTree := (.branch false t81646 [(2,t81647),(4,t81648),(7,t81649)])
theorem t47778_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,2,0,7,6] [] [] t47778 = true := by
  dsimp only [t47778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81646_ok,t81647_ok,t81648_ok,t81649_ok]
  decide +kernel
def t47777 : CertTree := (.conflictDup 3 5 8 10)
theorem t47777_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,2,0,7,6] [] [] t47777 = true := by
  decide +kernel
def t47776 : CertTree := (.conflictDup 2 4 8 10)
theorem t47776_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,2,0,7,6] [] [] t47776 = true := by
  decide +kernel
def t47775 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47775_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,0,7,6] [8] [] t47775 = true := by
  decide +kernel
def t47774 : CertTree := (.advance 6 8 t81645)
theorem t47774_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,7,8,6] [] [] t47774 = true := by
  dsimp only [t47774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81645_ok]
  decide +kernel
def t47773 : CertTree := (.advance 6 8 t81644)
theorem t47773_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,2,7,0,6] [] [] t47773 = true := by
  dsimp only [t47773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81644_ok]
  decide +kernel
def t47772 : CertTree := (.advance 6 8 t81643)
theorem t47772_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,2,7,0,6] [] [] t47772 = true := by
  dsimp only [t47772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81643_ok]
  decide +kernel
def t47771 : CertTree := (.dual 6 [(1,p 0x1529281493913c62902946)] [])
theorem t47771_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,2,7,0,6] [] [] t47771 = true := by
  decide +kernel
def t47770 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t47770_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,7,0,6] [8] [] t47770 = true := by
  decide +kernel
def t47769 : CertTree := (.advance 5 7 t81642)
theorem t47769_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,2,0,8,6] [] [] t47769 = true := by
  dsimp only [t47769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81642_ok]
  decide +kernel
def t47768 : CertTree := (.advance 5 7 t81641)
theorem t47768_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,2,8,0,6] [] [] t47768 = true := by
  dsimp only [t47768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81641_ok]
  decide +kernel
def t47767 : CertTree := (.advance 5 7 t81640)
theorem t47767_ok : checkTreeNode 11 72 9 [1,3,0,5,8,7,2,0,0,6] [] [] t47767 = true := by
  dsimp only [t47767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81640_ok]
  decide +kernel
def t47766 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t47766_ok : checkTreeNode 11 72 9 [1,3,8,5,0,7,2,0,0,6] [] [] t47766 = true := by
  decide +kernel
def t47765 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t47765_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,2,0,0,6] [8] [] t47765 = true := by
  decide +kernel
def t47764 : CertTree := (.branch false t81636 [(2,t81637),(5,t81638),(7,t81639)])
theorem t47764_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,2,0,8,6] [] [] t47764 = true := by
  dsimp only [t47764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81636_ok,t81637_ok,t81638_ok,t81639_ok]
  decide +kernel
def t47763 : CertTree := (.branch false t81632 [(2,t81633),(5,t81634),(8,t81635)])
theorem t47763_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,2,8,0,6] [] [] t47763 = true := by
  dsimp only [t47763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81632_ok,t81633_ok,t81634_ok,t81635_ok]
  decide +kernel
def t47762 : CertTree := (.branch false t81628 [(2,t81629),(7,t81630),(8,t81631)])
theorem t47762_ok : checkTreeNode 11 72 9 [1,3,0,5,7,8,2,0,0,6] [] [] t47762 = true := by
  dsimp only [t47762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81628_ok,t81629_ok,t81630_ok,t81631_ok]
  decide +kernel
def t47761 : CertTree := (.conflictDup 0 3 3 5)
theorem t47761_ok : checkTreeNode 11 72 9 [1,3,8,5,7,0,2,0,0,6] [] [] t47761 = true := by
  decide +kernel
def t47760 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t47760_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,2,0,0,6] [8] [] t47760 = true := by
  decide +kernel
def t47759 : CertTree := (.branch false t81624 [(2,t81625),(4,t81626),(5,t81627)])
theorem t47759_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,8,6,7] [] [] t47759 = true := by
  dsimp only [t47759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81624_ok,t81625_ok,t81626_ok,t81627_ok]
  decide +kernel
def t47758 : CertTree := (.branch false t81620 [(2,t81621),(4,t81622),(7,t81623)])
theorem t47758_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,2,0,6,7] [] [] t47758 = true := by
  dsimp only [t47758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81620_ok,t81621_ok,t81622_ok,t81623_ok]
  decide +kernel
def t47757 : CertTree := (.conflictDup 3 5 8 10)
theorem t47757_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,2,0,6,7] [] [] t47757 = true := by
  decide +kernel
def t47756 : CertTree := (.conflictDup 2 4 8 10)
theorem t47756_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,2,0,6,7] [] [] t47756 = true := by
  decide +kernel
def t47755 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47755_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,0,6,7] [8] [] t47755 = true := by
  decide +kernel
def t47754 : CertTree := (.advance 6 8 t81619)
theorem t47754_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,7,6,8] [] [] t47754 = true := by
  dsimp only [t47754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81619_ok]
  decide +kernel
def t47753 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47753_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,2,7,6,0] [] [] t47753 = true := by
  decide +kernel
def t47752 : CertTree := (.conflictDup 3 5 7 9)
theorem t47752_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,2,7,6,0] [] [] t47752 = true := by
  decide +kernel
def t47751 : CertTree := (.conflictDup 2 4 7 9)
theorem t47751_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,2,7,6,0] [] [] t47751 = true := by
  decide +kernel
def t47750 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t47750_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,7,6,0] [8] [] t47750 = true := by
  decide +kernel
def t47749 : CertTree := (.advance 5 7 t81618)
theorem t47749_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,2,0,6,8] [] [] t47749 = true := by
  dsimp only [t47749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81618_ok]
  decide +kernel
def t47748 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47748_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,2,8,6,0] [] [] t47748 = true := by
  decide +kernel
def t47747 : CertTree := (.dual 10005 [(556,p 0xa94a495290714830a41442083c718838c2),(555,p 0x2a52924c941c420c1c318818c2)] [])
theorem t47747_ok : checkTreeNode 11 72 9 [1,3,0,5,8,7,2,0,6,0] [] [] t47747 = true := by
  decide +kernel
def t47746 : CertTree := (.dual 10003 [(417,p 0xa94a49529071483111ca40e51862883142),(833,p 0x1529492a4a0e25061e3148),(5417,p 0x5294)] [])
theorem t47746_ok : checkTreeNode 11 72 9 [1,3,8,5,0,7,2,0,6,0] [] [] t47746 = true := by
  decide +kernel
def t47745 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47745_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,2,0,6,0] [8] [] t47745 = true := by
  decide +kernel
def t47744 : CertTree := (.branch false t81613 [(2,t81614),(4,t81615),(5,t81616),(8,t81617)])
theorem t47744_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,2,6,0,7] [] [] t47744 = true := by
  dsimp only [t47744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81613_ok,t81614_ok,t81615_ok,t81616_ok,t81617_ok]
  decide +kernel
def t47743 : CertTree := (.branch false t81608 [(2,t81609),(4,t81610),(7,t81611),(8,t81612)])
theorem t47743_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,2,0,0,7] [] [] t47743 = true := by
  dsimp only [t47743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81608_ok,t81609_ok,t81610_ok,t81611_ok,t81612_ok]
  decide +kernel
def t24044 : CertTree := (.branch false t47775 [(2,t47776),(4,t47777),(5,t47778),(7,t47779)])
theorem t24044_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,0,7,6] [] [] t24044 = true := by
  dsimp only [t24044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47775_ok,t47776_ok,t47777_ok,t47778_ok,t47779_ok]
  decide +kernel
def t24043 : CertTree := (.branch false t47770 [(2,t47771),(4,t47772),(5,t47773),(8,t47774)])
theorem t24043_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,7,0,6] [] [] t24043 = true := by
  dsimp only [t24043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47770_ok,t47771_ok,t47772_ok,t47773_ok,t47774_ok]
  decide +kernel
def t24042 : CertTree := (.branch false t47765 [(2,t47766),(4,t47767),(7,t47768),(8,t47769)])
theorem t24042_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,2,0,0,6] [] [] t24042 = true := by
  dsimp only [t24042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47765_ok,t47766_ok,t47767_ok,t47768_ok,t47769_ok]
  decide +kernel
def t24041 : CertTree := (.branch false t47760 [(2,t47761),(5,t47762),(7,t47763),(8,t47764)])
theorem t24041_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,2,0,0,6] [] [] t24041 = true := by
  dsimp only [t24041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47760_ok,t47761_ok,t47762_ok,t47763_ok,t47764_ok]
  decide +kernel
def t24040 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t24040_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,2,0,0,6] [] [] t24040 = true := by
  decide +kernel
def t24039 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t24039_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,0,0,6] [7] [] t24039 = true := by
  decide +kernel
def t24038 : CertTree := (.branch false t47755 [(2,t47756),(4,t47757),(5,t47758),(7,t47759)])
theorem t24038_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,0,6,7] [] [] t24038 = true := by
  dsimp only [t24038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47755_ok,t47756_ok,t47757_ok,t47758_ok,t47759_ok]
  decide +kernel
def t24037 : CertTree := (.branch false t47750 [(2,t47751),(4,t47752),(5,t47753),(9,t47754)])
theorem t24037_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,7,6,0] [] [] t24037 = true := by
  dsimp only [t24037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47750_ok,t47751_ok,t47752_ok,t47753_ok,t47754_ok]
  decide +kernel
def t24036 : CertTree := (.branch false t47745 [(2,t47746),(4,t47747),(7,t47748),(9,t47749)])
theorem t24036_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,2,0,6,0] [] [] t24036 = true := by
  dsimp only [t24036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47745_ok,t47746_ok,t47747_ok,t47748_ok,t47749_ok]
  decide +kernel
def t24035 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t24035_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,2,0,6,0] [] [] t24035 = true := by
  decide +kernel
def t24034 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24034_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,2,0,6,0] [] [] t24034 = true := by
  decide +kernel
def t24033 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t24033_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,0,6,0] [7] [] t24033 = true := by
  decide +kernel
def t24032 : CertTree := (.advance 6 8 t47744)
theorem t24032_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,6,0,7] [] [] t24032 = true := by
  dsimp only [t24032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47744_ok]
  decide +kernel
def t24031 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t24031_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,6,7,0] [] [] t24031 = true := by
  decide +kernel
def t24030 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t24030_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,2,6,0,0] [] [] t24030 = true := by
  decide +kernel
def t24029 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e4c731439882c518820c2),(666,p 0x1554a4a0524e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t24029_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,2,6,0,0] [] [] t24029 = true := by
  decide +kernel
def t24028 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e5511ca40c51852882942),(2,p 0x55529281493913c62902946),(2,p 0x1554a4a079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t24028_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,2,6,0,0] [] [] t24028 = true := by
  decide +kernel
def t24027 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t24027_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,2,6,0,0] [7] [] t24027 = true := by
  decide +kernel
def t24026 : CertTree := (.advance 5 7 t47743)
theorem t24026_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,2,0,0,7] [] [] t24026 = true := by
  dsimp only [t24026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47743_ok]
  decide +kernel
def t24025 : CertTree := (.dual 9999 [(115,p 0x1529492a520e29062641483c718838c2),(1034,p 0x1529492a4a0e25061e394824418820c2),(345,p 0x15294926420e21061e314824418820c2),(5632,p 0x5294)] [])
theorem t24025_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,2,0,7,0] [] [] t24025 = true := by
  decide +kernel
def t24024 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t24024_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,2,7,0,0] [] [] t24024 = true := by
  decide +kernel
def t24023 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c2c518820c2),(666,p 0x55554a41c420c2c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t24023_ok : checkTreeNode 11 72 8 [1,3,0,5,7,6,2,0,0,0] [] [] t24023 = true := by
  decide +kernel
def t24022 : CertTree := (.dual 9999 [(667,p 0xaaaa94838941878e520528c2944),(666,p 0x55554a41c420c3c72902946),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t24022_ok : checkTreeNode 11 72 8 [1,3,7,5,0,6,2,0,0,0] [] [] t24022 = true := by
  decide +kernel
def t24021 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t24021_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,2,0,0,0] [7] [] t24021 = true := by
  decide +kernel
def t9481 : CertTree := (.branch false t24039 [(2,t24040),(4,t24041),(5,t24042),(7,t24043),(8,t24044)])
theorem t9481_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,2,0,0,6] [] [] t9481 = true := by
  dsimp only [t9481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24039_ok,t24040_ok,t24041_ok,t24042_ok,t24043_ok,t24044_ok]
  decide +kernel
def t9480 : CertTree := (.branch false t24033 [(2,t24034),(4,t24035),(5,t24036),(7,t24037),(9,t24038)])
theorem t9480_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,2,0,6,0] [] [] t9480 = true := by
  dsimp only [t9480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24033_ok,t24034_ok,t24035_ok,t24036_ok,t24037_ok,t24038_ok]
  decide +kernel
def t9479 : CertTree := (.branch false t24027 [(2,t24028),(4,t24029),(5,t24030),(8,t24031),(9,t24032)])
theorem t9479_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,2,6,0,0] [] [] t9479 = true := by
  dsimp only [t9479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24027_ok,t24028_ok,t24029_ok,t24030_ok,t24031_ok,t24032_ok]
  decide +kernel
def t9478 : CertTree := (.branch false t24021 [(2,t24022),(4,t24023),(7,t24024),(8,t24025),(9,t24026)])
theorem t9478_ok : checkTreeNode 11 72 7 [1,3,0,5,0,6,2,0,0,0] [] [] t9478 = true := by
  dsimp only [t9478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24021_ok,t24022_ok,t24023_ok,t24024_ok,t24025_ok,t24026_ok]
  decide +kernel
def t9477 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t9477_ok : checkTreeNode 11 72 7 [1,3,0,5,6,0,2,0,0,0] [] [] t9477 = true := by
  decide +kernel
def t9476 : CertTree := (.dual 16 [(2,p 0x1555529072278a520528c2944),(1,p 0x1555121071e394a),(1,p 0x1529291e294a),(4,p 0x5294)] [])
theorem t9476_ok : checkTreeNode 11 72 7 [1,3,6,5,0,0,2,0,0,0] [] [] t9476 = true := by
  decide +kernel
def t9475 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t9475_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,2,0,0,0] [6] [] t9475 = true := by
  decide +kernel
def t2901 : CertTree := (.branch false t9475 [(2,t9476),(4,t9477),(5,t9478),(7,t9479),(8,t9480),(9,t9481)])
theorem t2901_ok : checkTreeNode 11 72 6 [1,3,0,5,0,0,2,0,0,0] [] [] t2901 = true := by
  dsimp only [t2901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9475_ok,t9476_ok,t9477_ok,t9478_ok,t9479_ok,t9480_ok,t9481_ok]
  decide +kernel
end Pure11L72
