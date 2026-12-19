import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224772 : CertTree := (.conflictDup 2 4 8 10)
theorem t224772_ok : checkTreeNode 11 72 15 [2,6,1,14,3,10,12,5,11,4] [] [] t224772 = true := by
  decide +kernel
def t224771 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224771_ok : checkTreeNode 11 72 15 [2,6,1,0,3,10,12,5,11,4] [14] [] t224771 = true := by
  decide +kernel
def t217653 : CertTree := (.conflictDup 4 6 8 10)
theorem t217653_ok : checkTreeNode 11 72 14 [2,7,1,0,3,13,6,5,12,4] [] [] t217653 = true := by
  decide +kernel
def t217652 : CertTree := (.conflictDup 3 5 8 10)
theorem t217652_ok : checkTreeNode 11 72 14 [2,7,1,13,3,0,6,5,12,4] [] [] t217652 = true := by
  decide +kernel
def t217651 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217651_ok : checkTreeNode 11 72 14 [2,7,1,0,3,0,6,5,12,4] [13] [] t217651 = true := by
  decide +kernel
def t217650 : CertTree := (.conflictDup 5 7 7 9)
theorem t217650_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,6,5,13,4] [] [] t217650 = true := by
  decide +kernel
def t217649 : CertTree := (.conflictDup 0 4 5 8)
theorem t217649_ok : checkTreeNode 11 72 14 [2,7,1,13,3,12,6,5,0,4] [] [] t217649 = true := by
  decide +kernel
def t217648 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217648_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,6,5,0,4] [13] [] t217648 = true := by
  decide +kernel
def t217647 : CertTree := (.branch false t224771 [(3,t224772)])
theorem t217647_ok : checkTreeNode 11 72 14 [2,6,1,0,3,10,12,5,11,4] [] [] t217647 = true := by
  dsimp only [t217647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224771_ok,t224772_ok]
  decide +kernel
def t217646 : CertTree := (.conflictDup 4 6 8 10)
theorem t217646_ok : checkTreeNode 11 72 14 [2,7,1,0,3,13,5,6,12,4] [] [] t217646 = true := by
  decide +kernel
def t217645 : CertTree := (.conflictDup 3 5 8 10)
theorem t217645_ok : checkTreeNode 11 72 14 [2,7,1,13,3,0,5,6,12,4] [] [] t217645 = true := by
  decide +kernel
def t217644 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217644_ok : checkTreeNode 11 72 14 [2,7,1,0,3,0,5,6,12,4] [13] [] t217644 = true := by
  decide +kernel
def t217643 : CertTree := (.conflictDup 5 7 8 10)
theorem t217643_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,5,6,13,4] [] [] t217643 = true := by
  decide +kernel
def t217642 : CertTree := (.conflictDup 0 4 5 8)
theorem t217642_ok : checkTreeNode 11 72 14 [2,7,1,13,3,12,5,6,0,4] [] [] t217642 = true := by
  decide +kernel
def t217641 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217641_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,5,6,0,4] [13] [] t217641 = true := by
  decide +kernel
def t217640 : CertTree := (.conflictDup 2 4 8 10)
theorem t217640_ok : checkTreeNode 11 72 14 [2,6,1,13,3,12,5,11,10,4] [] [] t217640 = true := by
  decide +kernel
def t217639 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t217639_ok : checkTreeNode 11 72 14 [2,6,1,0,3,12,5,11,10,4] [13] [] t217639 = true := by
  decide +kernel
def t203186 : CertTree := (.branch false t217651 [(3,t217652),(5,t217653)])
theorem t203186_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,6,5,12,4] [] [] t203186 = true := by
  dsimp only [t203186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217651_ok,t217652_ok,t217653_ok]
  decide +kernel
def t203185 : CertTree := (.branch false t217648 [(3,t217649),(8,t217650)])
theorem t203185_ok : checkTreeNode 11 72 13 [2,7,1,0,3,12,6,5,0,4] [] [] t203185 = true := by
  dsimp only [t203185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217648_ok,t217649_ok,t217650_ok]
  decide +kernel
def t203184 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t203184_ok : checkTreeNode 11 72 13 [2,7,1,12,3,0,6,5,0,4] [] [] t203184 = true := by
  decide +kernel
def t203183 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203183_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,6,5,0,4] [12] [] t203183 = true := by
  decide +kernel
def t203182 : CertTree := (.conflictDup 4 6 7 9)
theorem t203182_ok : checkTreeNode 11 72 13 [2,6,1,0,3,12,11,5,10,4] [] [] t203182 = true := by
  decide +kernel
def t203181 : CertTree := (.conflictDup 1 4 7 10)
theorem t203181_ok : checkTreeNode 11 72 13 [2,6,1,12,3,0,11,5,10,4] [] [] t203181 = true := by
  decide +kernel
def t203180 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203180_ok : checkTreeNode 11 72 13 [2,6,1,0,3,0,11,5,10,4] [12] [] t203180 = true := by
  decide +kernel
def t203179 : CertTree := (.conflictDup 5 7 7 10)
theorem t203179_ok : checkTreeNode 11 72 13 [2,6,1,0,3,11,10,5,12,4] [] [] t203179 = true := by
  decide +kernel
def t203178 : CertTree := (.conflictDup 3 5 6 8)
theorem t203178_ok : checkTreeNode 11 72 13 [2,6,1,12,3,11,10,5,0,4] [] [] t203178 = true := by
  decide +kernel
def t203177 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203177_ok : checkTreeNode 11 72 13 [2,6,1,0,3,11,10,5,0,4] [12] [] t203177 = true := by
  decide +kernel
def t203176 : CertTree := (.advance 4 6 t217647)
theorem t203176_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,12,5,11,4] [] [] t203176 = true := by
  dsimp only [t203176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217647_ok]
  decide +kernel
def t203175 : CertTree := (.conflictDup 3 5 8 10)
theorem t203175_ok : checkTreeNode 11 72 13 [2,6,1,12,3,10,0,5,11,4] [] [] t203175 = true := by
  decide +kernel
def t203174 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203174_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,0,5,11,4] [12] [] t203174 = true := by
  decide +kernel
def t203173 : CertTree := (.conflictDup 6 8 8 10)
theorem t203173_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,11,5,12,4] [] [] t203173 = true := by
  decide +kernel
def t203172 : CertTree := (.conflictDup 2 5 6 8)
theorem t203172_ok : checkTreeNode 11 72 13 [2,6,1,12,3,10,11,5,0,4] [] [] t203172 = true := by
  decide +kernel
def t203171 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203171_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,11,5,0,4] [12] [] t203171 = true := by
  decide +kernel
def t203170 : CertTree := (.branch false t217644 [(3,t217645),(5,t217646)])
theorem t203170_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,5,6,12,4] [] [] t203170 = true := by
  dsimp only [t203170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217644_ok,t217645_ok,t217646_ok]
  decide +kernel
def t203169 : CertTree := (.branch false t217641 [(3,t217642),(8,t217643)])
theorem t203169_ok : checkTreeNode 11 72 13 [2,7,1,0,3,12,5,6,0,4] [] [] t203169 = true := by
  dsimp only [t203169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217641_ok,t217642_ok,t217643_ok]
  decide +kernel
def t203168 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t203168_ok : checkTreeNode 11 72 13 [2,7,1,12,3,0,5,6,0,4] [] [] t203168 = true := by
  decide +kernel
def t203167 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203167_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,5,6,0,4] [12] [] t203167 = true := by
  decide +kernel
def t203166 : CertTree := (.branch false t217639 [(3,t217640)])
theorem t203166_ok : checkTreeNode 11 72 13 [2,6,1,0,3,12,5,11,10,4] [] [] t203166 = true := by
  dsimp only [t203166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217639_ok,t217640_ok]
  decide +kernel
def t203165 : CertTree := (.conflictDup 0 4 7 9)
theorem t203165_ok : checkTreeNode 11 72 13 [2,6,1,12,3,0,5,11,10,4] [] [] t203165 = true := by
  decide +kernel
def t203164 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203164_ok : checkTreeNode 11 72 13 [2,6,1,0,3,0,5,11,10,4] [12] [] t203164 = true := by
  decide +kernel
def t203163 : CertTree := (.conflictDup 5 7 8 10)
theorem t203163_ok : checkTreeNode 11 72 13 [2,6,1,0,3,11,5,10,12,4] [] [] t203163 = true := by
  decide +kernel
def t203162 : CertTree := (.conflictDup 3 5 6 8)
theorem t203162_ok : checkTreeNode 11 72 13 [2,6,1,12,3,11,5,10,0,4] [] [] t203162 = true := by
  decide +kernel
def t203161 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203161_ok : checkTreeNode 11 72 13 [2,6,1,0,3,11,5,10,0,4] [12] [] t203161 = true := by
  decide +kernel
def t203160 : CertTree := (.conflictDup 6 8 8 10)
theorem t203160_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,5,11,12,4] [] [] t203160 = true := by
  decide +kernel
def t203159 : CertTree := (.conflictDup 2 5 6 8)
theorem t203159_ok : checkTreeNode 11 72 13 [2,6,1,12,3,10,5,11,0,4] [] [] t203159 = true := by
  decide +kernel
def t203158 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203158_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,5,11,0,4] [12] [] t203158 = true := by
  decide +kernel
def t177070 : CertTree := (.branch false t203183 [(3,t203184),(5,t203185),(8,t203186)])
theorem t177070_ok : checkTreeNode 11 72 12 [2,7,1,0,3,0,6,5,0,4] [] [] t177070 = true := by
  dsimp only [t177070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203183_ok,t203184_ok,t203185_ok,t203186_ok]
  decide +kernel
def t177069 : CertTree := (.branch false t203180 [(3,t203181),(5,t203182)])
theorem t177069_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,11,5,10,4] [] [] t177069 = true := by
  dsimp only [t177069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203180_ok,t203181_ok,t203182_ok]
  decide +kernel
def t177068 : CertTree := (.conflictDup 4 6 8 10)
theorem t177068_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,0,5,10,4] [] [] t177068 = true := by
  decide +kernel
def t177067 : CertTree := (.conflictDup 3 5 8 10)
theorem t177067_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,0,5,10,4] [] [] t177067 = true := by
  decide +kernel
def t177066 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t177066_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,0,5,10,4] [11] [] t177066 = true := by
  decide +kernel
def t177065 : CertTree := (.conflictDup 6 8 8 10)
theorem t177065_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,10,5,11,4] [] [] t177065 = true := by
  decide +kernel
def t177064 : CertTree := (.branch false t203177 [(3,t203178),(8,t203179)])
theorem t177064_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,10,5,0,4] [] [] t177064 = true := by
  dsimp only [t177064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203177_ok,t203178_ok,t203179_ok]
  decide +kernel
def t177063 : CertTree := (.conflictDup 2 5 6 8)
theorem t177063_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,10,5,0,4] [] [] t177063 = true := by
  decide +kernel
def t177062 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177062_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,10,5,0,4] [11] [] t177062 = true := by
  decide +kernel
def t177061 : CertTree := (.branch false t203174 [(3,t203175),(6,t203176)])
theorem t177061_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,0,5,11,4] [] [] t177061 = true := by
  dsimp only [t177061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203174_ok,t203175_ok,t203176_ok]
  decide +kernel
def t177060 : CertTree := (.branch false t203171 [(3,t203172),(8,t203173)])
theorem t177060_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,11,5,0,4] [] [] t177060 = true := by
  dsimp only [t177060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203171_ok,t203172_ok,t203173_ok]
  decide +kernel
def t177059 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177059_ok : checkTreeNode 11 72 12 [2,6,1,11,3,10,0,5,0,4] [] [] t177059 = true := by
  decide +kernel
def t177058 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177058_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,0,5,0,4] [11] [] t177058 = true := by
  decide +kernel
def t177057 : CertTree := (.branch false t203167 [(3,t203168),(5,t203169),(8,t203170)])
theorem t177057_ok : checkTreeNode 11 72 12 [2,7,1,0,3,0,5,6,0,4] [] [] t177057 = true := by
  dsimp only [t177057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203167_ok,t203168_ok,t203169_ok,t203170_ok]
  decide +kernel
def t177056 : CertTree := (.branch false t203164 [(3,t203165),(5,t203166)])
theorem t177056_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,5,11,10,4] [] [] t177056 = true := by
  dsimp only [t177056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203164_ok,t203165_ok,t203166_ok]
  decide +kernel
def t177055 : CertTree := (.conflictDup 4 6 8 10)
theorem t177055_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,5,0,10,4] [] [] t177055 = true := by
  decide +kernel
def t177054 : CertTree := (.conflictDup 3 5 8 10)
theorem t177054_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,5,0,10,4] [] [] t177054 = true := by
  decide +kernel
def t177053 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t177053_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,5,0,10,4] [11] [] t177053 = true := by
  decide +kernel
def t177052 : CertTree := (.conflictDup 6 8 8 10)
theorem t177052_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,5,10,11,4] [] [] t177052 = true := by
  decide +kernel
def t177051 : CertTree := (.branch false t203161 [(3,t203162),(8,t203163)])
theorem t177051_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,5,10,0,4] [] [] t177051 = true := by
  dsimp only [t177051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203161_ok,t203162_ok,t203163_ok]
  decide +kernel
def t177050 : CertTree := (.conflictDup 2 5 6 8)
theorem t177050_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,5,10,0,4] [] [] t177050 = true := by
  decide +kernel
def t177049 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177049_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,5,10,0,4] [11] [] t177049 = true := by
  decide +kernel
def t177048 : CertTree := (.conflictDup 5 7 8 10)
theorem t177048_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,5,0,11,4] [] [] t177048 = true := by
  decide +kernel
def t177047 : CertTree := (.branch false t203158 [(3,t203159),(8,t203160)])
theorem t177047_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,5,11,0,4] [] [] t177047 = true := by
  dsimp only [t177047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203158_ok,t203159_ok,t203160_ok]
  decide +kernel
def t177046 : CertTree := (.conflictDup 2 5 5 7)
theorem t177046_ok : checkTreeNode 11 72 12 [2,6,1,11,3,10,5,0,0,4] [] [] t177046 = true := by
  decide +kernel
def t177045 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t177045_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,5,0,0,4] [11] [] t177045 = true := by
  decide +kernel
def t142580 : CertTree := (.advance 6 8 t177070)
theorem t142580_ok : checkTreeNode 11 72 11 [2,7,1,0,3,0,6,5,0,4] [] [] t142580 = true := by
  dsimp only [t142580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177070_ok]
  decide +kernel
def t142579 : CertTree := (.branch false t177066 [(3,t177067),(5,t177068),(6,t177069)])
theorem t142579_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,0,5,10,4] [] [] t142579 = true := by
  dsimp only [t142579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177066_ok,t177067_ok,t177068_ok,t177069_ok]
  decide +kernel
def t142578 : CertTree := (.branch false t177062 [(3,t177063),(5,t177064),(8,t177065)])
theorem t142578_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,10,5,0,4] [] [] t142578 = true := by
  dsimp only [t142578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177062_ok,t177063_ok,t177064_ok,t177065_ok]
  decide +kernel
def t142577 : CertTree := (.branch false t177058 [(3,t177059),(6,t177060),(8,t177061)])
theorem t142577_ok : checkTreeNode 11 72 11 [2,6,1,0,3,10,0,5,0,4] [] [] t142577 = true := by
  dsimp only [t142577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177058_ok,t177059_ok,t177060_ok,t177061_ok]
  decide +kernel
def t142576 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t142576_ok : checkTreeNode 11 72 11 [2,6,1,10,3,0,0,5,0,4] [] [] t142576 = true := by
  decide +kernel
def t142575 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142575_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,0,5,0,4] [10] [] t142575 = true := by
  decide +kernel
def t142574 : CertTree := (.advance 6 8 t177057)
theorem t142574_ok : checkTreeNode 11 72 11 [2,7,1,0,3,0,5,6,0,4] [] [] t142574 = true := by
  dsimp only [t142574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177057_ok]
  decide +kernel
def t142573 : CertTree := (.branch false t177053 [(3,t177054),(5,t177055),(7,t177056)])
theorem t142573_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,5,0,10,4] [] [] t142573 = true := by
  dsimp only [t142573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177053_ok,t177054_ok,t177055_ok,t177056_ok]
  decide +kernel
def t142572 : CertTree := (.branch false t177049 [(3,t177050),(5,t177051),(8,t177052)])
theorem t142572_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,5,10,0,4] [] [] t142572 = true := by
  dsimp only [t142572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177049_ok,t177050_ok,t177051_ok,t177052_ok]
  decide +kernel
def t142571 : CertTree := (.branch false t177045 [(3,t177046),(7,t177047),(8,t177048)])
theorem t142571_ok : checkTreeNode 11 72 11 [2,6,1,0,3,10,5,0,0,4] [] [] t142571 = true := by
  dsimp only [t142571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177045_ok,t177046_ok,t177047_ok,t177048_ok]
  decide +kernel
def t142570 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t142570_ok : checkTreeNode 11 72 11 [2,6,1,10,3,0,5,0,0,4] [] [] t142570 = true := by
  decide +kernel
def t142569 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t142569_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,5,0,0,4] [10] [] t142569 = true := by
  decide +kernel
def t103129 : CertTree := (.advance 0 3 t142580)
theorem t103129_ok : checkTreeNode 11 72 10 [2,7,1,0,3,0,6,5,0,4] [] [] t103129 = true := by
  dsimp only [t103129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142580_ok]
  decide +kernel
def t103128 : CertTree := (.branch false t142575 [(3,t142576),(5,t142577),(6,t142578),(8,t142579)])
theorem t103128_ok : checkTreeNode 11 72 10 [2,6,1,0,3,0,0,5,0,4] [] [] t103128 = true := by
  dsimp only [t103128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142575_ok,t142576_ok,t142577_ok,t142578_ok,t142579_ok]
  decide +kernel
def t103127 : CertTree := (.advance 0 3 t142574)
theorem t103127_ok : checkTreeNode 11 72 10 [2,7,1,0,3,0,5,6,0,4] [] [] t103127 = true := by
  dsimp only [t103127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142574_ok]
  decide +kernel
def t103126 : CertTree := (.branch false t142569 [(3,t142570),(5,t142571),(7,t142572),(8,t142573)])
theorem t103126_ok : checkTreeNode 11 72 10 [2,6,1,0,3,0,5,0,0,4] [] [] t103126 = true := by
  dsimp only [t103126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142569_ok,t142570_ok,t142571_ok,t142572_ok,t142573_ok]
  decide +kernel
def t103125 : CertTree := (.conflictDup 4 7 7 10)
theorem t103125_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,9,7,6,4] [] [] t103125 = true := by
  decide +kernel
def t103124 : CertTree := (.conflictDup 2 4 8 10)
theorem t103124_ok : checkTreeNode 11 72 10 [2,0,1,9,3,5,0,7,6,4] [] [] t103124 = true := by
  decide +kernel
def t103123 : CertTree := (.conflictDup 1 3 8 10)
theorem t103123_ok : checkTreeNode 11 72 10 [2,9,1,0,3,5,0,7,6,4] [] [] t103123 = true := by
  decide +kernel
def t103122 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103122_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,0,7,6,4] [9] [] t103122 = true := by
  decide +kernel
def t103121 : CertTree := (.conflictDup 4 7 7 9)
theorem t103121_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,7,9,6,4] [] [] t103121 = true := by
  decide +kernel
def t103120 : CertTree := (.conflictDup 2 4 8 10)
theorem t103120_ok : checkTreeNode 11 72 10 [2,0,1,9,3,5,7,0,6,4] [] [] t103120 = true := by
  decide +kernel
def t103119 : CertTree := (.conflictDup 1 3 8 10)
theorem t103119_ok : checkTreeNode 11 72 10 [2,9,1,0,3,5,7,0,6,4] [] [] t103119 = true := by
  decide +kernel
def t103118 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103118_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,7,0,6,4] [9] [] t103118 = true := by
  decide +kernel
def t103117 : CertTree := (.conflictDup 4 7 7 10)
theorem t103117_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,9,6,7,4] [] [] t103117 = true := by
  decide +kernel
def t103116 : CertTree := (.conflictDup 3 6 7 10)
theorem t103116_ok : checkTreeNode 11 72 10 [2,0,1,9,3,5,0,6,7,4] [] [] t103116 = true := by
  decide +kernel
def t103115 : CertTree := (.conflictDup 0 2 8 10)
theorem t103115_ok : checkTreeNode 11 72 10 [2,9,1,0,3,5,0,6,7,4] [] [] t103115 = true := by
  decide +kernel
def t103114 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103114_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,0,6,7,4] [9] [] t103114 = true := by
  decide +kernel
def t103113 : CertTree := (.conflictDup 4 7 7 10)
theorem t103113_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,9,7,4,6] [] [] t103113 = true := by
  decide +kernel
def t103112 : CertTree := (.conflictDup 2 4 8 10)
theorem t103112_ok : checkTreeNode 11 72 10 [2,0,1,9,3,5,0,7,4,6] [] [] t103112 = true := by
  decide +kernel
def t103111 : CertTree := (.conflictDup 1 3 8 10)
theorem t103111_ok : checkTreeNode 11 72 10 [2,9,1,0,3,5,0,7,4,6] [] [] t103111 = true := by
  decide +kernel
def t103110 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103110_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,0,7,4,6] [9] [] t103110 = true := by
  decide +kernel
def t103109 : CertTree := (.conflictDup 4 7 7 10)
theorem t103109_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,9,6,4,7] [] [] t103109 = true := by
  decide +kernel
def t103108 : CertTree := (.conflictDup 3 6 7 10)
theorem t103108_ok : checkTreeNode 11 72 10 [2,0,1,9,3,5,0,6,4,7] [] [] t103108 = true := by
  decide +kernel
def t103107 : CertTree := (.conflictDup 0 2 8 10)
theorem t103107_ok : checkTreeNode 11 72 10 [2,9,1,0,3,5,0,6,4,7] [] [] t103107 = true := by
  decide +kernel
def t103106 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103106_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,0,6,4,7] [9] [] t103106 = true := by
  decide +kernel
def t63860 : CertTree := (.conflictDup 5 7 7 10)
theorem t63860_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,8,6,5,4] [] [] t63860 = true := by
  decide +kernel
def t63859 : CertTree := (.conflictDup 2 4 8 10)
theorem t63859_ok : checkTreeNode 11 72 9 [2,0,1,8,3,7,0,6,5,4] [] [] t63859 = true := by
  decide +kernel
def t63858 : CertTree := (.conflictDup 1 3 8 10)
theorem t63858_ok : checkTreeNode 11 72 9 [2,8,1,0,3,7,0,6,5,4] [] [] t63858 = true := by
  decide +kernel
def t63857 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63857_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,0,6,5,4] [8] [] t63857 = true := by
  decide +kernel
def t63856 : CertTree := (.conflictDup 5 7 7 9)
theorem t63856_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,6,8,5,4] [] [] t63856 = true := by
  decide +kernel
def t63855 : CertTree := (.conflictDup 2 4 8 10)
theorem t63855_ok : checkTreeNode 11 72 9 [2,0,1,8,3,7,6,0,5,4] [] [] t63855 = true := by
  decide +kernel
def t63854 : CertTree := (.conflictDup 1 3 8 10)
theorem t63854_ok : checkTreeNode 11 72 9 [2,8,1,0,3,7,6,0,5,4] [] [] t63854 = true := by
  decide +kernel
def t63853 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t63853_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,6,0,5,4] [8] [] t63853 = true := by
  decide +kernel
def t63852 : CertTree := (.advance 0 2 t103129)
theorem t63852_ok : checkTreeNode 11 72 9 [2,7,1,0,3,0,6,5,0,4] [] [] t63852 = true := by
  dsimp only [t63852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103129_ok]
  decide +kernel
def t63851 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t63851_ok : checkTreeNode 11 72 9 [2,0,1,0,3,6,8,5,7,4] [] [] t63851 = true := by
  decide +kernel
def t63850 : CertTree := (.conflictDup 3 5 8 10)
theorem t63850_ok : checkTreeNode 11 72 9 [2,0,1,8,3,6,0,5,7,4] [] [] t63850 = true := by
  decide +kernel
def t63849 : CertTree := (.conflictDup 0 3 8 10)
theorem t63849_ok : checkTreeNode 11 72 9 [2,8,1,0,3,6,0,5,7,4] [] [] t63849 = true := by
  decide +kernel
def t63848 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63848_ok : checkTreeNode 11 72 9 [2,0,1,0,3,6,0,5,7,4] [8] [] t63848 = true := by
  decide +kernel
def t63847 : CertTree := (.advance 0 3 t103128)
theorem t63847_ok : checkTreeNode 11 72 9 [2,6,1,0,3,0,0,5,0,4] [] [] t63847 = true := by
  dsimp only [t63847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103128_ok]
  decide +kernel
def t63846 : CertTree := (.advance 0 2 t103127)
theorem t63846_ok : checkTreeNode 11 72 9 [2,7,1,0,3,0,5,6,0,4] [] [] t63846 = true := by
  dsimp only [t63846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103127_ok]
  decide +kernel
def t63845 : CertTree := (.advance 0 3 t103126)
theorem t63845_ok : checkTreeNode 11 72 9 [2,6,1,0,3,0,5,0,0,4] [] [] t63845 = true := by
  dsimp only [t63845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103126_ok]
  decide +kernel
def t63844 : CertTree := (.branch false t103122 [(1,t103123),(3,t103124),(6,t103125)])
theorem t63844_ok : checkTreeNode 11 72 9 [2,0,1,0,3,5,0,7,6,4] [] [] t63844 = true := by
  dsimp only [t63844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103122_ok,t103123_ok,t103124_ok,t103125_ok]
  decide +kernel
def t63843 : CertTree := (.branch false t103118 [(1,t103119),(3,t103120),(7,t103121)])
theorem t63843_ok : checkTreeNode 11 72 9 [2,0,1,0,3,5,7,0,6,4] [] [] t63843 = true := by
  dsimp only [t63843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103118_ok,t103119_ok,t103120_ok,t103121_ok]
  decide +kernel
def t63842 : CertTree := (.branch false t103114 [(1,t103115),(3,t103116),(6,t103117)])
theorem t63842_ok : checkTreeNode 11 72 9 [2,0,1,0,3,5,0,6,7,4] [] [] t63842 = true := by
  dsimp only [t63842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103114_ok,t103115_ok,t103116_ok,t103117_ok]
  decide +kernel
def t63841 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t63841_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,6,8,4,5] [] [] t63841 = true := by
  decide +kernel
def t63840 : CertTree := (.conflictDup 2 4 8 10)
theorem t63840_ok : checkTreeNode 11 72 9 [2,0,1,8,3,7,6,0,4,5] [] [] t63840 = true := by
  decide +kernel
def t63839 : CertTree := (.conflictDup 1 3 8 10)
theorem t63839_ok : checkTreeNode 11 72 9 [2,8,1,0,3,7,6,0,4,5] [] [] t63839 = true := by
  decide +kernel
def t63838 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t63838_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,6,0,4,5] [8] [] t63838 = true := by
  decide +kernel
def t63837 : CertTree := (.branch false t103110 [(1,t103111),(3,t103112),(6,t103113)])
theorem t63837_ok : checkTreeNode 11 72 9 [2,0,1,0,3,5,0,7,4,6] [] [] t63837 = true := by
  dsimp only [t63837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103110_ok,t103111_ok,t103112_ok,t103113_ok]
  decide +kernel
def t63836 : CertTree := (.branch false t103106 [(1,t103107),(3,t103108),(6,t103109)])
theorem t63836_ok : checkTreeNode 11 72 9 [2,0,1,0,3,5,0,6,4,7] [] [] t63836 = true := by
  dsimp only [t63836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103106_ok,t103107_ok,t103108_ok,t103109_ok]
  decide +kernel
def t32664 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t32664_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,7,6,5,4] [] [] t32664 = true := by
  decide +kernel
def t32663 : CertTree := (.branch false t63857 [(1,t63858),(3,t63859),(6,t63860)])
theorem t32663_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,0,6,5,4] [] [] t32663 = true := by
  dsimp only [t32663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63857_ok,t63858_ok,t63859_ok,t63860_ok]
  decide +kernel
def t32662 : CertTree := (.conflictDup 2 5 7 9)
theorem t32662_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,0,6,5,4] [] [] t32662 = true := by
  decide +kernel
def t32661 : CertTree := (.conflictDup 0 2 8 10)
theorem t32661_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,0,6,5,4] [] [] t32661 = true := by
  decide +kernel
def t32660 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32660_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,0,6,5,4] [7] [] t32660 = true := by
  decide +kernel
def t32659 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t32659_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,6,7,5,4] [] [] t32659 = true := by
  decide +kernel
def t32658 : CertTree := (.branch false t63853 [(1,t63854),(3,t63855),(7,t63856)])
theorem t32658_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,6,0,5,4] [] [] t32658 = true := by
  dsimp only [t32658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63853_ok,t63854_ok,t63855_ok,t63856_ok]
  decide +kernel
def t32657 : CertTree := (.dual 8 [(1,p 0x2a520e3c731439881cc3162882)] [])
theorem t32657_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,6,0,5,4] [] [] t32657 = true := by
  decide +kernel
def t32656 : CertTree := (.conflictDup 0 2 8 10)
theorem t32656_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,6,0,5,4] [] [] t32656 = true := by
  decide +kernel
def t32655 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32655_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,6,0,5,4] [7] [] t32655 = true := by
  decide +kernel
def t32654 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t32654_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,7,5,6,4] [] [] t32654 = true := by
  decide +kernel
def t32653 : CertTree := (.conflictDup 4 6 8 10)
theorem t32653_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,0,5,6,4] [] [] t32653 = true := by
  decide +kernel
def t32652 : CertTree := (.conflictDup 3 5 8 10)
theorem t32652_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,0,5,6,4] [] [] t32652 = true := by
  decide +kernel
def t32651 : CertTree := (.conflictDup 0 3 8 10)
theorem t32651_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,0,5,6,4] [] [] t32651 = true := by
  decide +kernel
def t32650 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32650_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,0,5,6,4] [7] [] t32650 = true := by
  decide +kernel
def t32649 : CertTree := (.conflictDup 6 8 8 10)
theorem t32649_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,6,5,7,4] [] [] t32649 = true := by
  decide +kernel
def t32648 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32648_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,6,5,0,4] [] [] t32648 = true := by
  decide +kernel
def t32647 : CertTree := (.conflictDup 2 5 6 8)
theorem t32647_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,6,5,0,4] [] [] t32647 = true := by
  decide +kernel
def t32646 : CertTree := (.advance 1 3 t63852)
theorem t32646_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,6,5,0,4] [] [] t32646 = true := by
  dsimp only [t32646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63852_ok]
  decide +kernel
def t32645 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t32645_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,6,5,0,4] [7] [] t32645 = true := by
  decide +kernel
def t32644 : CertTree := (.branch false t63848 [(1,t63849),(3,t63850),(6,t63851)])
theorem t32644_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,0,5,7,4] [] [] t32644 = true := by
  dsimp only [t32644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63848_ok,t63849_ok,t63850_ok,t63851_ok]
  decide +kernel
def t32643 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32643_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,7,5,0,4] [] [] t32643 = true := by
  decide +kernel
def t32642 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32642_ok : checkTreeNode 11 72 8 [2,0,1,7,3,6,0,5,0,4] [] [] t32642 = true := by
  decide +kernel
def t32641 : CertTree := (.conflictDup 0 2 4 6)
theorem t32641_ok : checkTreeNode 11 72 8 [2,7,1,0,3,6,0,5,0,4] [] [] t32641 = true := by
  decide +kernel
def t32640 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32640_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,0,5,0,4] [7] [] t32640 = true := by
  decide +kernel
def t32639 : CertTree := (.advance 0 2 t63847)
theorem t32639_ok : checkTreeNode 11 72 8 [2,6,1,0,3,0,0,5,0,4] [] [] t32639 = true := by
  dsimp only [t32639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63847_ok]
  decide +kernel
def t32638 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t32638_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,5,7,6,4] [] [] t32638 = true := by
  decide +kernel
def t32637 : CertTree := (.conflictDup 4 6 8 10)
theorem t32637_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,5,0,6,4] [] [] t32637 = true := by
  decide +kernel
def t32636 : CertTree := (.conflictDup 3 5 8 10)
theorem t32636_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,5,0,6,4] [] [] t32636 = true := by
  decide +kernel
def t32635 : CertTree := (.conflictDup 0 3 8 10)
theorem t32635_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,5,0,6,4] [] [] t32635 = true := by
  decide +kernel
def t32634 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32634_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,5,0,6,4] [7] [] t32634 = true := by
  decide +kernel
def t32633 : CertTree := (.conflictDup 6 8 8 10)
theorem t32633_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,5,6,7,4] [] [] t32633 = true := by
  decide +kernel
def t32632 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32632_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,5,6,0,4] [] [] t32632 = true := by
  decide +kernel
def t32631 : CertTree := (.conflictDup 2 5 6 8)
theorem t32631_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,5,6,0,4] [] [] t32631 = true := by
  decide +kernel
def t32630 : CertTree := (.advance 1 3 t63846)
theorem t32630_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,5,6,0,4] [] [] t32630 = true := by
  dsimp only [t32630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63846_ok]
  decide +kernel
def t32629 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t32629_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,5,6,0,4] [7] [] t32629 = true := by
  decide +kernel
def t32628 : CertTree := (.conflictDup 5 7 8 10)
theorem t32628_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,5,0,7,4] [] [] t32628 = true := by
  decide +kernel
def t32627 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32627_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,5,7,0,4] [] [] t32627 = true := by
  decide +kernel
def t32626 : CertTree := (.conflictDup 2 5 5 7)
theorem t32626_ok : checkTreeNode 11 72 8 [2,0,1,7,3,6,5,0,0,4] [] [] t32626 = true := by
  decide +kernel
def t32625 : CertTree := (.conflictDup 0 2 4 6)
theorem t32625_ok : checkTreeNode 11 72 8 [2,7,1,0,3,6,5,0,0,4] [] [] t32625 = true := by
  decide +kernel
def t32624 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t32624_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,5,0,0,4] [7] [] t32624 = true := by
  decide +kernel
def t32623 : CertTree := (.advance 0 2 t63845)
theorem t32623_ok : checkTreeNode 11 72 8 [2,6,1,0,3,0,5,0,0,4] [] [] t32623 = true := by
  dsimp only [t32623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63845_ok]
  decide +kernel
def t32622 : CertTree := (.advance 4 6 t63844)
theorem t32622_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,7,6,4] [] [] t32622 = true := by
  dsimp only [t32622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63844_ok]
  decide +kernel
def t32621 : CertTree := (.advance 4 6 t63843)
theorem t32621_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,7,0,6,4] [] [] t32621 = true := by
  dsimp only [t32621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63843_ok]
  decide +kernel
def t32620 : CertTree := (.conflictDup 3 5 8 10)
theorem t32620_ok : checkTreeNode 11 72 8 [2,0,1,7,3,5,0,0,6,4] [] [] t32620 = true := by
  decide +kernel
def t32619 : CertTree := (.conflictDup 0 3 8 10)
theorem t32619_ok : checkTreeNode 11 72 8 [2,7,1,0,3,5,0,0,6,4] [] [] t32619 = true := by
  decide +kernel
def t32618 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t32618_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,0,6,4] [7] [] t32618 = true := by
  decide +kernel
def t32617 : CertTree := (.advance 4 6 t63842)
theorem t32617_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,6,7,4] [] [] t32617 = true := by
  dsimp only [t32617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63842_ok]
  decide +kernel
def t32616 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32616_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,7,6,0,4] [] [] t32616 = true := by
  decide +kernel
def t32615 : CertTree := (.conflictDup 2 4 4 6)
theorem t32615_ok : checkTreeNode 11 72 8 [2,0,1,7,3,5,0,6,0,4] [] [] t32615 = true := by
  decide +kernel
def t32614 : CertTree := (.conflictDup 1 3 4 6)
theorem t32614_ok : checkTreeNode 11 72 8 [2,7,1,0,3,5,0,6,0,4] [] [] t32614 = true := by
  decide +kernel
def t32613 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32613_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,6,0,4] [7] [] t32613 = true := by
  decide +kernel
def t32612 : CertTree := (.conflictDup 5 7 8 10)
theorem t32612_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,6,0,7,4] [] [] t32612 = true := by
  decide +kernel
def t32611 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t32611_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,6,7,0,4] [] [] t32611 = true := by
  decide +kernel
def t32610 : CertTree := (.conflictDup 2 5 5 7)
theorem t32610_ok : checkTreeNode 11 72 8 [2,0,1,7,3,5,6,0,0,4] [] [] t32610 = true := by
  decide +kernel
def t32609 : CertTree := (.conflictDup 1 3 4 6)
theorem t32609_ok : checkTreeNode 11 72 8 [2,7,1,0,3,5,6,0,0,4] [] [] t32609 = true := by
  decide +kernel
def t32608 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t32608_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,6,0,0,4] [7] [] t32608 = true := by
  decide +kernel
def t32607 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32607_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,7,6,4,5] [] [] t32607 = true := by
  decide +kernel
def t32606 : CertTree := (.conflictDup 4 6 7 9)
theorem t32606_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,0,6,4,5] [] [] t32606 = true := by
  decide +kernel
def t32605 : CertTree := (.conflictDup 3 5 7 9)
theorem t32605_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,0,6,4,5] [] [] t32605 = true := by
  decide +kernel
def t32604 : CertTree := (.conflictDup 0 2 8 10)
theorem t32604_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,0,6,4,5] [] [] t32604 = true := by
  decide +kernel
def t32603 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32603_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,0,6,4,5] [7] [] t32603 = true := by
  decide +kernel
def t32602 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32602_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,6,7,4,5] [] [] t32602 = true := by
  decide +kernel
def t32601 : CertTree := (.branch false t63838 [(1,t63839),(3,t63840),(7,t63841)])
theorem t32601_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,6,0,4,5] [] [] t32601 = true := by
  dsimp only [t32601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63838_ok,t63839_ok,t63840_ok,t63841_ok]
  decide +kernel
def t32600 : CertTree := (.dual 8 [(1,p 0x2a520e3c731439881cc3162882)] [])
theorem t32600_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,6,0,4,5] [] [] t32600 = true := by
  decide +kernel
def t32599 : CertTree := (.conflictDup 0 2 8 10)
theorem t32599_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,6,0,4,5] [] [] t32599 = true := by
  decide +kernel
def t32598 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32598_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,6,0,4,5] [7] [] t32598 = true := by
  decide +kernel
def t32597 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32597_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,7,5,4,6] [] [] t32597 = true := by
  decide +kernel
def t32596 : CertTree := (.conflictDup 4 6 8 10)
theorem t32596_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,0,5,4,6] [] [] t32596 = true := by
  decide +kernel
def t32595 : CertTree := (.conflictDup 3 5 8 10)
theorem t32595_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,0,5,4,6] [] [] t32595 = true := by
  decide +kernel
def t32594 : CertTree := (.conflictDup 0 3 8 10)
theorem t32594_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,0,5,4,6] [] [] t32594 = true := by
  decide +kernel
def t32593 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32593_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,0,5,4,6] [7] [] t32593 = true := by
  decide +kernel
def t32592 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32592_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,5,7,4,6] [] [] t32592 = true := by
  decide +kernel
def t32591 : CertTree := (.conflictDup 4 6 8 10)
theorem t32591_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,5,0,4,6] [] [] t32591 = true := by
  decide +kernel
def t32590 : CertTree := (.conflictDup 3 5 8 10)
theorem t32590_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,5,0,4,6] [] [] t32590 = true := by
  decide +kernel
def t32589 : CertTree := (.conflictDup 0 3 8 10)
theorem t32589_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,5,0,4,6] [] [] t32589 = true := by
  decide +kernel
def t32588 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32588_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,5,0,4,6] [7] [] t32588 = true := by
  decide +kernel
def t32587 : CertTree := (.advance 4 6 t63837)
theorem t32587_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,7,4,6] [] [] t32587 = true := by
  dsimp only [t32587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63837_ok]
  decide +kernel
def t32586 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t32586_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,7,0,4,6] [] [] t32586 = true := by
  decide +kernel
def t32585 : CertTree := (.conflictDup 3 5 8 10)
theorem t32585_ok : checkTreeNode 11 72 8 [2,0,1,7,3,5,0,0,4,6] [] [] t32585 = true := by
  decide +kernel
def t32584 : CertTree := (.conflictDup 0 3 8 10)
theorem t32584_ok : checkTreeNode 11 72 8 [2,7,1,0,3,5,0,0,4,6] [] [] t32584 = true := by
  decide +kernel
def t32583 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t32583_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,0,4,6] [7] [] t32583 = true := by
  decide +kernel
def t32582 : CertTree := (.advance 4 6 t63836)
theorem t32582_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,6,4,7] [] [] t32582 = true := by
  dsimp only [t32582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63836_ok]
  decide +kernel
def t32581 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t32581_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,7,6,4,0] [] [] t32581 = true := by
  decide +kernel
def t32580 : CertTree := (.conflictDup 3 5 7 9)
theorem t32580_ok : checkTreeNode 11 72 8 [2,0,1,7,3,5,0,6,4,0] [] [] t32580 = true := by
  decide +kernel
def t32579 : CertTree := (.conflictDup 0 3 7 9)
theorem t32579_ok : checkTreeNode 11 72 8 [2,7,1,0,3,5,0,6,4,0] [] [] t32579 = true := by
  decide +kernel
def t32578 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t32578_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,6,4,0] [7] [] t32578 = true := by
  decide +kernel
def t13895 : CertTree := (.branch false t32660 [(1,t32661),(3,t32662),(5,t32663),(6,t32664)])
theorem t13895_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,6,5,4] [] [] t13895 = true := by
  dsimp only [t13895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32660_ok,t32661_ok,t32662_ok,t32663_ok,t32664_ok]
  decide +kernel
def t13894 : CertTree := (.branch false t32655 [(1,t32656),(3,t32657),(5,t32658),(7,t32659)])
theorem t13894_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,6,0,5,4] [] [] t13894 = true := by
  dsimp only [t13894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32655_ok,t32656_ok,t32657_ok,t32658_ok,t32659_ok]
  decide +kernel
def t13893 : CertTree := (.conflictDup 4 6 8 10)
theorem t13893_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,0,0,5,4] [] [] t13893 = true := by
  decide +kernel
def t13892 : CertTree := (.conflictDup 3 5 8 10)
theorem t13892_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,0,0,5,4] [] [] t13892 = true := by
  decide +kernel
def t13891 : CertTree := (.conflictDup 0 3 8 10)
theorem t13891_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,0,0,5,4] [] [] t13891 = true := by
  decide +kernel
def t13890 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t13890_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,0,5,4] [6] [] t13890 = true := by
  decide +kernel
def t13889 : CertTree := (.branch false t32650 [(1,t32651),(3,t32652),(5,t32653),(6,t32654)])
theorem t13889_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,5,6,4] [] [] t13889 = true := by
  dsimp only [t13889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32650_ok,t32651_ok,t32652_ok,t32653_ok,t32654_ok]
  decide +kernel
def t13888 : CertTree := (.branch false t32645 [(1,t32646),(3,t32647),(5,t32648),(8,t32649)])
theorem t13888_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,6,5,0,4] [] [] t13888 = true := by
  dsimp only [t13888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32645_ok,t32646_ok,t32647_ok,t32648_ok,t32649_ok]
  decide +kernel
def t13887 : CertTree := (.branch false t32640 [(1,t32641),(3,t32642),(6,t32643),(8,t32644)])
theorem t13887_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,0,5,0,4] [] [] t13887 = true := by
  dsimp only [t13887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32640_ok,t32641_ok,t32642_ok,t32643_ok,t32644_ok]
  decide +kernel
def t13886 : CertTree := (.dual 40 [(2,p 0xa949415548314398818c3162882),(3,p 0xa9494153c7314318818c3162882),(6,p 0x4a52)] [])
theorem t13886_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,0,5,0,4] [] [] t13886 = true := by
  decide +kernel
def t13885 : CertTree := (.advance 1 3 t32639)
theorem t13885_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,0,5,0,4] [] [] t13885 = true := by
  dsimp only [t13885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32639_ok]
  decide +kernel
def t13884 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t13884_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,5,0,4] [6] [] t13884 = true := by
  decide +kernel
def t13883 : CertTree := (.branch false t32634 [(1,t32635),(3,t32636),(5,t32637),(7,t32638)])
theorem t13883_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,5,0,6,4] [] [] t13883 = true := by
  dsimp only [t13883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32634_ok,t32635_ok,t32636_ok,t32637_ok,t32638_ok]
  decide +kernel
def t13882 : CertTree := (.branch false t32629 [(1,t32630),(3,t32631),(5,t32632),(8,t32633)])
theorem t13882_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,5,6,0,4] [] [] t13882 = true := by
  dsimp only [t13882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32629_ok,t32630_ok,t32631_ok,t32632_ok,t32633_ok]
  decide +kernel
def t13881 : CertTree := (.branch false t32624 [(1,t32625),(3,t32626),(7,t32627),(8,t32628)])
theorem t13881_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,5,0,0,4] [] [] t13881 = true := by
  dsimp only [t13881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32624_ok,t32625_ok,t32626_ok,t32627_ok,t32628_ok]
  decide +kernel
def t13880 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t13880_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,5,0,0,4] [] [] t13880 = true := by
  decide +kernel
def t13879 : CertTree := (.advance 1 3 t32623)
theorem t13879_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,5,0,0,4] [] [] t13879 = true := by
  dsimp only [t13879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32623_ok]
  decide +kernel
def t13878 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t13878_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,5,0,0,4] [6] [] t13878 = true := by
  decide +kernel
def t13877 : CertTree := (.branch false t32618 [(1,t32619),(3,t32620),(6,t32621),(7,t32622)])
theorem t13877_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,0,6,4] [] [] t13877 = true := by
  dsimp only [t13877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32618_ok,t32619_ok,t32620_ok,t32621_ok,t32622_ok]
  decide +kernel
def t13876 : CertTree := (.branch false t32613 [(1,t32614),(3,t32615),(6,t32616),(8,t32617)])
theorem t13876_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,6,0,4] [] [] t13876 = true := by
  dsimp only [t13876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32613_ok,t32614_ok,t32615_ok,t32616_ok,t32617_ok]
  decide +kernel
def t13875 : CertTree := (.branch false t32608 [(1,t32609),(3,t32610),(7,t32611),(8,t32612)])
theorem t13875_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,6,0,0,4] [] [] t13875 = true := by
  dsimp only [t13875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32608_ok,t32609_ok,t32610_ok,t32611_ok,t32612_ok]
  decide +kernel
def t13874 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t13874_ok : checkTreeNode 11 72 7 [2,0,1,6,3,5,0,0,0,4] [] [] t13874 = true := by
  decide +kernel
def t13873 : CertTree := (.conflictDup 0 2 4 6)
theorem t13873_ok : checkTreeNode 11 72 7 [2,6,1,0,3,5,0,0,0,4] [] [] t13873 = true := by
  decide +kernel
def t13872 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t13872_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,0,0,4] [6] [] t13872 = true := by
  decide +kernel
def t13871 : CertTree := (.branch false t32603 [(1,t32604),(3,t32605),(5,t32606),(6,t32607)])
theorem t13871_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,6,4,5] [] [] t13871 = true := by
  dsimp only [t13871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32603_ok,t32604_ok,t32605_ok,t32606_ok,t32607_ok]
  decide +kernel
def t13870 : CertTree := (.branch false t32598 [(1,t32599),(3,t32600),(5,t32601),(7,t32602)])
theorem t13870_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,6,0,4,5] [] [] t13870 = true := by
  dsimp only [t13870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32598_ok,t32599_ok,t32600_ok,t32601_ok,t32602_ok]
  decide +kernel
def t13869 : CertTree := (.conflictDup 4 6 8 10)
theorem t13869_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,0,0,4,5] [] [] t13869 = true := by
  decide +kernel
def t13868 : CertTree := (.conflictDup 3 5 8 10)
theorem t13868_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,0,0,4,5] [] [] t13868 = true := by
  decide +kernel
def t13867 : CertTree := (.conflictDup 0 3 8 10)
theorem t13867_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,0,0,4,5] [] [] t13867 = true := by
  decide +kernel
def t13866 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t13866_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,0,4,5] [6] [] t13866 = true := by
  decide +kernel
def t13865 : CertTree := (.branch false t32593 [(1,t32594),(3,t32595),(5,t32596),(6,t32597)])
theorem t13865_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,5,4,6] [] [] t13865 = true := by
  dsimp only [t13865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32593_ok,t32594_ok,t32595_ok,t32596_ok,t32597_ok]
  decide +kernel
def t13864 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t13864_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,6,5,4,0] [] [] t13864 = true := by
  decide +kernel
def t13863 : CertTree := (.conflictDup 4 6 7 9)
theorem t13863_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,0,5,4,0] [] [] t13863 = true := by
  decide +kernel
def t13862 : CertTree := (.conflictDup 3 5 7 9)
theorem t13862_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,0,5,4,0] [] [] t13862 = true := by
  decide +kernel
def t13861 : CertTree := (.conflictDup 0 3 7 9)
theorem t13861_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,0,5,4,0] [] [] t13861 = true := by
  decide +kernel
def t13860 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t13860_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,5,4,0] [6] [] t13860 = true := by
  decide +kernel
def t13859 : CertTree := (.branch false t32588 [(1,t32589),(3,t32590),(5,t32591),(7,t32592)])
theorem t13859_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,5,0,4,6] [] [] t13859 = true := by
  dsimp only [t13859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32588_ok,t32589_ok,t32590_ok,t32591_ok,t32592_ok]
  decide +kernel
def t13858 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t13858_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,5,6,4,0] [] [] t13858 = true := by
  decide +kernel
def t13857 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13857_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,5,0,4,0] [] [] t13857 = true := by
  decide +kernel
def t13856 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t13856_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,5,0,4,0] [] [] t13856 = true := by
  decide +kernel
def t13855 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t13855_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,5,0,4,0] [] [] t13855 = true := by
  decide +kernel
def t13854 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t13854_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,5,0,4,0] [6] [] t13854 = true := by
  decide +kernel
def t13853 : CertTree := (.branch false t32583 [(1,t32584),(3,t32585),(6,t32586),(7,t32587)])
theorem t13853_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,0,4,6] [] [] t13853 = true := by
  dsimp only [t13853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32583_ok,t32584_ok,t32585_ok,t32586_ok,t32587_ok]
  decide +kernel
def t13852 : CertTree := (.branch false t32578 [(1,t32579),(3,t32580),(6,t32581),(9,t32582)])
theorem t13852_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,6,4,0] [] [] t13852 = true := by
  dsimp only [t13852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32578_ok,t32579_ok,t32580_ok,t32581_ok,t32582_ok]
  decide +kernel
def t13851 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13851_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,6,0,4,0] [] [] t13851 = true := by
  decide +kernel
def t13850 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t13850_ok : checkTreeNode 11 72 7 [2,0,1,6,3,5,0,0,4,0] [] [] t13850 = true := by
  decide +kernel
def t13849 : CertTree := (.conflictDup 0 2 4 6)
theorem t13849_ok : checkTreeNode 11 72 7 [2,6,1,0,3,5,0,0,4,0] [] [] t13849 = true := by
  decide +kernel
def t13848 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t13848_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,0,4,0] [6] [] t13848 = true := by
  decide +kernel
def t4547 : CertTree := (.branch false t13890 [(1,t13891),(3,t13892),(5,t13893),(6,t13894),(7,t13895)])
theorem t4547_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,0,5,4] [] [] t4547 = true := by
  dsimp only [t4547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13890_ok,t13891_ok,t13892_ok,t13893_ok,t13894_ok,t13895_ok]
  decide +kernel
def t4546 : CertTree := (.branch false t13884 [(1,t13885),(3,t13886),(5,t13887),(6,t13888),(8,t13889)])
theorem t4546_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,5,0,4] [] [] t4546 = true := by
  dsimp only [t4546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13884_ok,t13885_ok,t13886_ok,t13887_ok,t13888_ok,t13889_ok]
  decide +kernel
def t4545 : CertTree := (.branch false t13878 [(1,t13879),(3,t13880),(5,t13881),(7,t13882),(8,t13883)])
theorem t4545_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,5,0,0,4] [] [] t4545 = true := by
  dsimp only [t4545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13878_ok,t13879_ok,t13880_ok,t13881_ok,t13882_ok,t13883_ok]
  decide +kernel
def t4544 : CertTree := (.branch false t13872 [(1,t13873),(3,t13874),(6,t13875),(7,t13876),(8,t13877)])
theorem t4544_ok : checkTreeNode 11 72 6 [2,0,1,0,3,5,0,0,0,4] [] [] t4544 = true := by
  dsimp only [t4544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13872_ok,t13873_ok,t13874_ok,t13875_ok,t13876_ok,t13877_ok]
  decide +kernel
def t4543 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t4543_ok : checkTreeNode 11 72 6 [2,0,1,5,3,0,0,0,0,4] [] [] t4543 = true := by
  decide +kernel
def t4542 : CertTree := (.dual 10000 [(1111,p 0x155533c731468a41852082902),(4445,p 0x2689e318c)] [])
theorem t4542_ok : checkTreeNode 11 72 6 [2,5,1,0,3,0,0,0,0,4] [] [] t4542 = true := by
  decide +kernel
def t4541 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t4541_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,0,0,4] [5] [] t4541 = true := by
  decide +kernel
def t4540 : CertTree := (.branch false t13866 [(1,t13867),(3,t13868),(5,t13869),(6,t13870),(7,t13871)])
theorem t4540_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,0,4,5] [] [] t4540 = true := by
  dsimp only [t4540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13866_ok,t13867_ok,t13868_ok,t13869_ok,t13870_ok,t13871_ok]
  decide +kernel
def t4539 : CertTree := (.branch false t13860 [(1,t13861),(3,t13862),(5,t13863),(6,t13864),(9,t13865)])
theorem t4539_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,5,4,0] [] [] t4539 = true := by
  dsimp only [t4539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13860_ok,t13861_ok,t13862_ok,t13863_ok,t13864_ok,t13865_ok]
  decide +kernel
def t4538 : CertTree := (.branch false t13854 [(1,t13855),(3,t13856),(5,t13857),(7,t13858),(9,t13859)])
theorem t4538_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,5,0,4,0] [] [] t4538 = true := by
  dsimp only [t4538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13854_ok,t13855_ok,t13856_ok,t13857_ok,t13858_ok,t13859_ok]
  decide +kernel
def t4537 : CertTree := (.branch false t13848 [(1,t13849),(3,t13850),(6,t13851),(7,t13852),(9,t13853)])
theorem t4537_ok : checkTreeNode 11 72 6 [2,0,1,0,3,5,0,0,4,0] [] [] t4537 = true := by
  dsimp only [t4537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13848_ok,t13849_ok,t13850_ok,t13851_ok,t13852_ok,t13853_ok]
  decide +kernel
def t4536 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t4536_ok : checkTreeNode 11 72 6 [2,0,1,5,3,0,0,0,4,0] [] [] t4536 = true := by
  decide +kernel
def t4535 : CertTree := (.dual 10002 [(476,p 0x2a52925533c731458a41852082902),(953,p 0x1529492a99e398a2c520c2104),(1428,p 0x2a52924cf3463142108),(1429,p 0x1529491e318c)] [])
theorem t4535_ok : checkTreeNode 11 72 6 [2,5,1,0,3,0,0,0,4,0] [] [] t4535 = true := by
  decide +kernel
def t4534 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t4534_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,0,4,0] [5] [] t4534 = true := by
  decide +kernel
def t1144 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f1883162882),(2,p 0xaaaaaa41cc3cd1483122082),(2,p 0x2aaaa78e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t1144_ok : checkTreeNode 11 72 5 [2,0,1,0,0,3,0,0,0,0] [4] [] t1144 = true := by
  decide +kernel
def t1143 : CertTree := (.branch false t4541 [(1,t4542),(3,t4543),(5,t4544),(6,t4545),(7,t4546),(8,t4547)])
theorem t1143_ok : checkTreeNode 11 72 5 [2,0,1,0,3,0,0,0,0,4] [] [] t1143 = true := by
  dsimp only [t1143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4541_ok,t4542_ok,t4543_ok,t4544_ok,t4545_ok,t4546_ok,t4547_ok]
  decide +kernel
def t1142 : CertTree := (.branch false t4534 [(1,t4535),(3,t4536),(5,t4537),(6,t4538),(7,t4539),(9,t4540)])
theorem t1142_ok : checkTreeNode 11 72 5 [2,0,1,0,3,0,0,0,4,0] [] [] t1142 = true := by
  dsimp only [t1142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4534_ok,t4535_ok,t4536_ok,t4537_ok,t4538_ok,t4539_ok,t4540_ok]
  decide +kernel
end Pure11L72
