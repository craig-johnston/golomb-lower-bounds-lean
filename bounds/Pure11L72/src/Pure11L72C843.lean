import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229482 : CertTree := (.conflictDup 2 5 5 9)
theorem t229482_ok : checkTreeNode 11 72 17 [4,1,16,8,6,11,7,2,10,3] [] [] t229482 = true := by
  decide +kernel
def t229481 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229481_ok : checkTreeNode 11 72 17 [4,1,0,8,6,11,7,2,10,3] [16] [] t229481 = true := by
  decide +kernel
def t229480 : CertTree := (.conflictDup 0 5 5 9)
theorem t229480_ok : checkTreeNode 11 72 17 [4,1,16,7,6,15,8,2,9,3] [] [] t229480 = true := by
  decide +kernel
def t229479 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229479_ok : checkTreeNode 11 72 17 [4,1,0,7,6,15,8,2,9,3] [16] [] t229479 = true := by
  decide +kernel
def t227673 : CertTree := (.conflictDup 4 6 6 8)
theorem t227673_ok : checkTreeNode 11 72 16 [4,1,13,8,11,6,15,2,7,3] [] [] t227673 = true := by
  decide +kernel
def t227672 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t227672_ok : checkTreeNode 11 72 16 [4,1,13,8,11,6,0,2,7,3] [15] [] t227672 = true := by
  decide +kernel
def t227671 : CertTree := (.branch false t229481 [(2,t229482)])
theorem t227671_ok : checkTreeNode 11 72 16 [4,1,0,8,6,11,7,2,10,3] [] [] t227671 = true := by
  dsimp only [t227671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229481_ok,t229482_ok]
  decide +kernel
def t227670 : CertTree := (.branch false t229479 [(2,t229480)])
theorem t227670_ok : checkTreeNode 11 72 16 [4,1,0,7,6,15,8,2,9,3] [] [] t227670 = true := by
  dsimp only [t227670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229479_ok,t229480_ok]
  decide +kernel
def t227669 : CertTree := (.conflictDup 2 4 6 10)
theorem t227669_ok : checkTreeNode 11 72 16 [4,1,15,7,6,0,8,2,9,3] [] [] t227669 = true := by
  decide +kernel
def t227668 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t227668_ok : checkTreeNode 11 72 16 [4,1,0,7,6,0,8,2,9,3] [15] [] t227668 = true := by
  decide +kernel
def t224267 : CertTree := (.conflictDup 1 3 7 10)
theorem t224267_ok : checkTreeNode 11 72 15 [4,1,14,7,9,11,6,2,10,3] [] [] t224267 = true := by
  decide +kernel
def t224266 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224266_ok : checkTreeNode 11 72 15 [4,1,0,7,9,11,6,2,10,3] [14] [] t224266 = true := by
  decide +kernel
def t224265 : CertTree := (.branch false t227672 [(6,t227673)])
theorem t224265_ok : checkTreeNode 11 72 15 [4,1,13,8,11,6,0,2,7,3] [] [] t224265 = true := by
  dsimp only [t224265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227672_ok,t227673_ok]
  decide +kernel
def t224264 : CertTree := (.advance 7 10 t227671)
theorem t224264_ok : checkTreeNode 11 72 15 [4,1,0,8,6,11,7,2,10,3] [] [] t224264 = true := by
  dsimp only [t224264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227671_ok]
  decide +kernel
def t224263 : CertTree := (.branch false t227668 [(2,t227669),(5,t227670)])
theorem t224263_ok : checkTreeNode 11 72 15 [4,1,0,7,6,0,8,2,9,3] [] [] t224263 = true := by
  dsimp only [t224263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227668_ok,t227669_ok,t227670_ok]
  decide +kernel
def t216405 : CertTree := (.branch false t224266 [(2,t224267)])
theorem t216405_ok : checkTreeNode 11 72 14 [4,1,0,7,9,11,6,2,10,3] [] [] t216405 = true := by
  dsimp only [t216405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224266_ok,t224267_ok]
  decide +kernel
def t216404 : CertTree := (.conflictDup 3 6 6 10)
theorem t216404_ok : checkTreeNode 11 72 14 [4,1,0,11,8,6,13,2,7,3] [] [] t216404 = true := by
  decide +kernel
def t216403 : CertTree := (.conflictDup 1 3 4 6)
theorem t216403_ok : checkTreeNode 11 72 14 [4,1,13,11,8,6,0,2,7,3] [] [] t216403 = true := by
  decide +kernel
def t216402 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t216402_ok : checkTreeNode 11 72 14 [4,1,0,11,8,6,0,2,7,3] [13] [] t216402 = true := by
  decide +kernel
def t216401 : CertTree := (.conflictDup 3 6 6 10)
theorem t216401_ok : checkTreeNode 11 72 14 [4,1,0,8,11,6,13,2,7,3] [] [] t216401 = true := by
  decide +kernel
def t216400 : CertTree := (.advance 1 3 t224265)
theorem t216400_ok : checkTreeNode 11 72 14 [4,1,13,8,11,6,0,2,7,3] [] [] t216400 = true := by
  dsimp only [t216400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224265_ok]
  decide +kernel
def t216399 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t216399_ok : checkTreeNode 11 72 14 [4,1,0,8,11,6,0,2,7,3] [13] [] t216399 = true := by
  decide +kernel
def t216398 : CertTree := (.conflictDup 4 6 8 10)
theorem t216398_ok : checkTreeNode 11 72 14 [4,1,7,0,10,6,9,2,13,3] [] [] t216398 = true := by
  decide +kernel
def t216397 : CertTree := (.conflictDup 0 4 4 7)
theorem t216397_ok : checkTreeNode 11 72 14 [4,1,7,13,10,6,9,2,0,3] [] [] t216397 = true := by
  decide +kernel
def t216396 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216396_ok : checkTreeNode 11 72 14 [4,1,7,0,10,6,9,2,0,3] [13] [] t216396 = true := by
  decide +kernel
def t216395 : CertTree := (.advance 3 5 t224264)
theorem t216395_ok : checkTreeNode 11 72 14 [4,1,0,8,6,11,7,2,10,3] [] [] t216395 = true := by
  dsimp only [t216395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224264_ok]
  decide +kernel
def t216394 : CertTree := (.advance 7 10 t224263)
theorem t216394_ok : checkTreeNode 11 72 14 [4,1,0,7,6,0,8,2,9,3] [] [] t216394 = true := by
  dsimp only [t216394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224263_ok]
  decide +kernel
def t216393 : CertTree := (.conflictDup 4 6 8 10)
theorem t216393_ok : checkTreeNode 11 72 14 [4,1,7,0,6,10,9,2,13,3] [] [] t216393 = true := by
  decide +kernel
def t216392 : CertTree := (.conflictDup 1 4 5 8)
theorem t216392_ok : checkTreeNode 11 72 14 [4,1,7,13,6,10,9,2,0,3] [] [] t216392 = true := by
  decide +kernel
def t216391 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216391_ok : checkTreeNode 11 72 14 [4,1,7,0,6,10,9,2,0,3] [13] [] t216391 = true := by
  decide +kernel
def t200224 : CertTree := (.conflictDup 5 7 7 10)
theorem t200224_ok : checkTreeNode 11 72 13 [4,1,9,0,7,11,6,2,12,3] [] [] t200224 = true := by
  decide +kernel
def t200223 : CertTree := (.conflictDup 3 5 5 8)
theorem t200223_ok : checkTreeNode 11 72 13 [4,1,9,12,7,11,6,2,0,3] [] [] t200223 = true := by
  decide +kernel
def t200222 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t200222_ok : checkTreeNode 11 72 13 [4,1,9,0,7,11,6,2,0,3] [12] [] t200222 = true := by
  decide +kernel
def t200221 : CertTree := (.conflictDup 0 3 7 9)
theorem t200221_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,6,2,12,3] [] [] t200221 = true := by
  decide +kernel
def t200220 : CertTree := (.conflictDup 2 4 5 8)
theorem t200220_ok : checkTreeNode 11 72 13 [4,1,9,11,7,12,6,2,0,3] [] [] t200220 = true := by
  decide +kernel
def t200219 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t200219_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,6,2,0,3] [12] [] t200219 = true := by
  decide +kernel
def t200218 : CertTree := (.advance 8 10 t216405)
theorem t200218_ok : checkTreeNode 11 72 13 [4,1,0,7,9,11,6,2,10,3] [] [] t200218 = true := by
  dsimp only [t200218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216405_ok]
  decide +kernel
def t200217 : CertTree := (.branch false t216402 [(2,t216403),(6,t216404)])
theorem t200217_ok : checkTreeNode 11 72 13 [4,1,0,11,8,6,0,2,7,3] [] [] t200217 = true := by
  dsimp only [t200217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216402_ok,t216403_ok,t216404_ok]
  decide +kernel
def t200216 : CertTree := (.branch false t216399 [(2,t216400),(6,t216401)])
theorem t200216_ok : checkTreeNode 11 72 13 [4,1,0,8,11,6,0,2,7,3] [] [] t200216 = true := by
  dsimp only [t200216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216399_ok,t216400_ok,t216401_ok]
  decide +kernel
def t200215 : CertTree := (.conflictDup 3 6 6 9)
theorem t200215_ok : checkTreeNode 11 72 13 [4,1,0,7,9,6,12,2,8,3] [] [] t200215 = true := by
  decide +kernel
def t200214 : CertTree := (.conflictDup 1 3 7 10)
theorem t200214_ok : checkTreeNode 11 72 13 [4,1,12,7,9,6,0,2,8,3] [] [] t200214 = true := by
  decide +kernel
def t200213 : CertTree := (.dual 10000 [(455,p 0x2a49cc24418820c2),(227,p 0x2641cc24418820c2),(454,p 0x2641cc24418818c2),(1591,p 0x20e70e18c4),(228,p 0x1ce70e18c4)] [])
theorem t200213_ok : checkTreeNode 11 72 13 [4,1,0,7,9,6,0,2,8,3] [12] [] t200213 = true := by
  decide +kernel
def t200212 : CertTree := (.branch false t216396 [(3,t216397),(8,t216398)])
theorem t200212_ok : checkTreeNode 11 72 13 [4,1,7,0,10,6,9,2,0,3] [] [] t200212 = true := by
  dsimp only [t200212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216396_ok,t216397_ok,t216398_ok]
  decide +kernel
def t200211 : CertTree := (.advance 8 10 t216395)
theorem t200211_ok : checkTreeNode 11 72 13 [4,1,0,8,6,11,7,2,10,3] [] [] t200211 = true := by
  dsimp only [t200211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216395_ok]
  decide +kernel
def t200210 : CertTree := (.advance 3 5 t216394)
theorem t200210_ok : checkTreeNode 11 72 13 [4,1,0,7,6,0,8,2,9,3] [] [] t200210 = true := by
  dsimp only [t200210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216394_ok]
  decide +kernel
def t200209 : CertTree := (.branch false t216391 [(3,t216392),(8,t216393)])
theorem t200209_ok : checkTreeNode 11 72 13 [4,1,7,0,6,10,9,2,0,3] [] [] t200209 = true := by
  dsimp only [t200209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216391_ok,t216392_ok,t216393_ok]
  decide +kernel
def t173189 : CertTree := (.conflictDup 4 6 7 10)
theorem t173189_ok : checkTreeNode 11 72 12 [4,1,0,10,9,7,6,2,11,3] [] [] t173189 = true := by
  decide +kernel
def t173188 : CertTree := (.conflictDup 1 4 4 7)
theorem t173188_ok : checkTreeNode 11 72 12 [4,1,11,10,9,7,6,2,0,3] [] [] t173188 = true := by
  decide +kernel
def t173187 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173187_ok : checkTreeNode 11 72 12 [4,1,0,10,9,7,6,2,0,3] [11] [] t173187 = true := by
  decide +kernel
def t173186 : CertTree := (.conflictDup 5 7 7 9)
theorem t173186_ok : checkTreeNode 11 72 12 [4,1,0,9,10,7,6,2,11,3] [] [] t173186 = true := by
  decide +kernel
def t173185 : CertTree := (.conflictDup 0 4 4 8)
theorem t173185_ok : checkTreeNode 11 72 12 [4,1,11,9,10,7,6,2,0,3] [] [] t173185 = true := by
  decide +kernel
def t173184 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173184_ok : checkTreeNode 11 72 12 [4,1,0,9,10,7,6,2,0,3] [11] [] t173184 = true := by
  decide +kernel
def t173183 : CertTree := (.conflictDup 4 6 6 9)
theorem t173183_ok : checkTreeNode 11 72 12 [4,1,0,9,7,11,6,2,10,3] [] [] t173183 = true := by
  decide +kernel
def t173182 : CertTree := (.conflictDup 1 3 7 9)
theorem t173182_ok : checkTreeNode 11 72 12 [4,1,11,9,7,0,6,2,10,3] [] [] t173182 = true := by
  decide +kernel
def t173181 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173181_ok : checkTreeNode 11 72 12 [4,1,0,9,7,0,6,2,10,3] [11] [] t173181 = true := by
  decide +kernel
def t173180 : CertTree := (.conflictDup 0 3 8 10)
theorem t173180_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,6,2,11,3] [] [] t173180 = true := by
  decide +kernel
def t173179 : CertTree := (.branch false t200222 [(3,t200223),(8,t200224)])
theorem t173179_ok : checkTreeNode 11 72 12 [4,1,9,0,7,11,6,2,0,3] [] [] t173179 = true := by
  dsimp only [t173179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200222_ok,t200223_ok,t200224_ok]
  decide +kernel
def t173178 : CertTree := (.branch false t200219 [(5,t200220),(8,t200221)])
theorem t173178_ok : checkTreeNode 11 72 12 [4,1,9,11,7,0,6,2,0,3] [] [] t173178 = true := by
  dsimp only [t173178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200219_ok,t200220_ok,t200221_ok]
  decide +kernel
def t173177 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t173177_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,6,2,0,3] [11] [] t173177 = true := by
  decide +kernel
def t173176 : CertTree := (.advance 7 9 t200218)
theorem t173176_ok : checkTreeNode 11 72 12 [4,1,0,7,9,11,6,2,10,3] [] [] t173176 = true := by
  dsimp only [t173176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200218_ok]
  decide +kernel
def t173175 : CertTree := (.conflictDup 1 3 7 9)
theorem t173175_ok : checkTreeNode 11 72 12 [4,1,11,7,9,0,6,2,10,3] [] [] t173175 = true := by
  decide +kernel
def t173174 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173174_ok : checkTreeNode 11 72 12 [4,1,0,7,9,0,6,2,10,3] [11] [] t173174 = true := by
  decide +kernel
def t173173 : CertTree := (.dual 2 [(1,p 0x48e18c4),(1,p 0x2108)] [])
theorem t173173_ok : checkTreeNode 11 72 12 [4,1,0,0,8,6,11,2,7,3] [] [] t173173 = true := by
  decide +kernel
def t173172 : CertTree := (.advance 7 10 t200217)
theorem t173172_ok : checkTreeNode 11 72 12 [4,1,0,11,8,6,0,2,7,3] [] [] t173172 = true := by
  dsimp only [t173172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200217_ok]
  decide +kernel
def t173171 : CertTree := (.conflictDup 1 3 7 10)
theorem t173171_ok : checkTreeNode 11 72 12 [4,1,11,0,8,6,0,2,7,3] [] [] t173171 = true := by
  decide +kernel
def t173170 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173170_ok : checkTreeNode 11 72 12 [4,1,0,0,8,6,0,2,7,3] [11] [] t173170 = true := by
  decide +kernel
def t173169 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t173169_ok : checkTreeNode 11 72 12 [4,1,0,8,0,6,11,2,7,3] [] [] t173169 = true := by
  decide +kernel
def t173168 : CertTree := (.advance 7 10 t200216)
theorem t173168_ok : checkTreeNode 11 72 12 [4,1,0,8,11,6,0,2,7,3] [] [] t173168 = true := by
  dsimp only [t173168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200216_ok]
  decide +kernel
def t173167 : CertTree := (.conflictDup 1 3 7 10)
theorem t173167_ok : checkTreeNode 11 72 12 [4,1,11,8,0,6,0,2,7,3] [] [] t173167 = true := by
  decide +kernel
def t173166 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173166_ok : checkTreeNode 11 72 12 [4,1,0,8,0,6,0,2,7,3] [11] [] t173166 = true := by
  decide +kernel
def t173165 : CertTree := (.conflictDup 4 6 8 10)
theorem t173165_ok : checkTreeNode 11 72 12 [4,1,0,10,8,6,7,2,11,3] [] [] t173165 = true := by
  decide +kernel
def t173164 : CertTree := (.conflictDup 2 4 4 7)
theorem t173164_ok : checkTreeNode 11 72 12 [4,1,11,10,8,6,7,2,0,3] [] [] t173164 = true := by
  decide +kernel
def t173163 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173163_ok : checkTreeNode 11 72 12 [4,1,0,10,8,6,7,2,0,3] [11] [] t173163 = true := by
  decide +kernel
def t173162 : CertTree := (.conflictDup 4 6 7 10)
theorem t173162_ok : checkTreeNode 11 72 12 [4,1,0,8,10,6,7,2,11,3] [] [] t173162 = true := by
  decide +kernel
def t173161 : CertTree := (.conflictDup 0 3 4 6)
theorem t173161_ok : checkTreeNode 11 72 12 [4,1,11,8,10,6,7,2,0,3] [] [] t173161 = true := by
  decide +kernel
def t173160 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173160_ok : checkTreeNode 11 72 12 [4,1,0,8,10,6,7,2,0,3] [11] [] t173160 = true := by
  decide +kernel
def t173159 : CertTree := (.branch false t200213 [(2,t200214),(6,t200215)])
theorem t173159_ok : checkTreeNode 11 72 12 [4,1,0,7,9,6,0,2,8,3] [] [] t173159 = true := by
  dsimp only [t173159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200213_ok,t200214_ok,t200215_ok]
  decide +kernel
def t173158 : CertTree := (.advance 0 3 t200212)
theorem t173158_ok : checkTreeNode 11 72 12 [4,1,7,0,10,6,9,2,0,3] [] [] t173158 = true := by
  dsimp only [t173158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200212_ok]
  decide +kernel
def t173157 : CertTree := (.dual 4 [(1,p 0x41ce),(2,p 0x39ce)] [])
theorem t173157_ok : checkTreeNode 11 72 12 [4,1,7,10,9,6,0,2,11,3] [] [] t173157 = true := by
  decide +kernel
def t173156 : CertTree := (.conflictDup 3 5 5 8)
theorem t173156_ok : checkTreeNode 11 72 12 [4,1,7,10,9,6,11,2,0,3] [] [] t173156 = true := by
  decide +kernel
def t173155 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t173155_ok : checkTreeNode 11 72 12 [4,1,7,10,9,6,0,2,0,3] [11] [] t173155 = true := by
  decide +kernel
def t173154 : CertTree := (.conflictDup 4 6 8 10)
theorem t173154_ok : checkTreeNode 11 72 12 [4,1,0,10,6,8,7,2,11,3] [] [] t173154 = true := by
  decide +kernel
def t173153 : CertTree := (.conflictDup 2 4 4 7)
theorem t173153_ok : checkTreeNode 11 72 12 [4,1,11,10,6,8,7,2,0,3] [] [] t173153 = true := by
  decide +kernel
def t173152 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173152_ok : checkTreeNode 11 72 12 [4,1,0,10,6,8,7,2,0,3] [11] [] t173152 = true := by
  decide +kernel
def t173151 : CertTree := (.advance 7 9 t200211)
theorem t173151_ok : checkTreeNode 11 72 12 [4,1,0,8,6,11,7,2,10,3] [] [] t173151 = true := by
  dsimp only [t173151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200211_ok]
  decide +kernel
def t173150 : CertTree := (.conflictDup 1 3 7 9)
theorem t173150_ok : checkTreeNode 11 72 12 [4,1,11,8,6,0,7,2,10,3] [] [] t173150 = true := by
  decide +kernel
def t173149 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173149_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,7,2,10,3] [11] [] t173149 = true := by
  decide +kernel
def t173148 : CertTree := (.conflictDup 3 5 8 10)
theorem t173148_ok : checkTreeNode 11 72 12 [4,1,0,8,6,10,7,2,11,3] [] [] t173148 = true := by
  decide +kernel
def t173147 : CertTree := (.conflictDup 2 4 5 8)
theorem t173147_ok : checkTreeNode 11 72 12 [4,1,11,8,6,10,7,2,0,3] [] [] t173147 = true := by
  decide +kernel
def t173146 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173146_ok : checkTreeNode 11 72 12 [4,1,0,8,6,10,7,2,0,3] [11] [] t173146 = true := by
  decide +kernel
def t173145 : CertTree := (.advance 8 10 t200210)
theorem t173145_ok : checkTreeNode 11 72 12 [4,1,0,7,6,0,8,2,9,3] [] [] t173145 = true := by
  dsimp only [t173145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200210_ok]
  decide +kernel
def t173144 : CertTree := (.conflictDup 3 5 7 9)
theorem t173144_ok : checkTreeNode 11 72 12 [4,1,0,7,6,9,8,2,11,3] [] [] t173144 = true := by
  decide +kernel
def t173143 : CertTree := (.conflictDup 1 4 5 8)
theorem t173143_ok : checkTreeNode 11 72 12 [4,1,11,7,6,9,8,2,0,3] [] [] t173143 = true := by
  decide +kernel
def t173142 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173142_ok : checkTreeNode 11 72 12 [4,1,0,7,6,9,8,2,0,3] [11] [] t173142 = true := by
  decide +kernel
def t173141 : CertTree := (.advance 0 3 t200209)
theorem t173141_ok : checkTreeNode 11 72 12 [4,1,7,0,6,10,9,2,0,3] [] [] t173141 = true := by
  dsimp only [t173141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200209_ok]
  decide +kernel
def t138388 : CertTree := (.conflictDup 5 7 8 10)
theorem t138388_ok : checkTreeNode 11 72 11 [4,1,0,0,9,7,6,2,10,3] [] [] t138388 = true := by
  decide +kernel
def t138387 : CertTree := (.branch false t173187 [(2,t173188),(8,t173189)])
theorem t138387_ok : checkTreeNode 11 72 11 [4,1,0,10,9,7,6,2,0,3] [] [] t138387 = true := by
  dsimp only [t138387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173187_ok,t173188_ok,t173189_ok]
  decide +kernel
def t138386 : CertTree := (.conflictDup 0 3 5 8)
theorem t138386_ok : checkTreeNode 11 72 11 [4,1,10,0,9,7,6,2,0,3] [] [] t138386 = true := by
  decide +kernel
def t138385 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t138385_ok : checkTreeNode 11 72 11 [4,1,0,0,9,7,6,2,0,3] [10] [] t138385 = true := by
  decide +kernel
def t138384 : CertTree := (.conflictDup 5 7 8 10)
theorem t138384_ok : checkTreeNode 11 72 11 [4,1,0,9,0,7,6,2,10,3] [] [] t138384 = true := by
  decide +kernel
def t138383 : CertTree := (.branch false t173184 [(2,t173185),(8,t173186)])
theorem t138383_ok : checkTreeNode 11 72 11 [4,1,0,9,10,7,6,2,0,3] [] [] t138383 = true := by
  dsimp only [t138383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173184_ok,t173185_ok,t173186_ok]
  decide +kernel
def t138382 : CertTree := (.conflictDup 0 3 5 8)
theorem t138382_ok : checkTreeNode 11 72 11 [4,1,10,9,0,7,6,2,0,3] [] [] t138382 = true := by
  decide +kernel
def t138381 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t138381_ok : checkTreeNode 11 72 11 [4,1,0,9,0,7,6,2,0,3] [10] [] t138381 = true := by
  decide +kernel
def t138380 : CertTree := (.conflictDup 5 7 7 10)
theorem t138380_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,6,2,10,3] [] [] t138380 = true := by
  decide +kernel
def t138379 : CertTree := (.conflictDup 3 5 5 8)
theorem t138379_ok : checkTreeNode 11 72 11 [4,1,0,10,7,9,6,2,0,3] [] [] t138379 = true := by
  decide +kernel
def t138378 : CertTree := (.conflictDup 0 3 5 7)
theorem t138378_ok : checkTreeNode 11 72 11 [4,1,10,0,7,9,6,2,0,3] [] [] t138378 = true := by
  decide +kernel
def t138377 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t138377_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,6,2,0,3] [10] [] t138377 = true := by
  decide +kernel
def t138376 : CertTree := (.branch false t173181 [(2,t173182),(5,t173183)])
theorem t138376_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,6,2,10,3] [] [] t138376 = true := by
  dsimp only [t138376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173181_ok,t173182_ok,t173183_ok]
  decide +kernel
def t138375 : CertTree := (.conflictDup 3 5 5 7)
theorem t138375_ok : checkTreeNode 11 72 11 [4,1,0,9,7,10,6,2,0,3] [] [] t138375 = true := by
  decide +kernel
def t138374 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t138374_ok : checkTreeNode 11 72 11 [4,1,10,9,7,0,6,2,0,3] [] [] t138374 = true := by
  decide +kernel
def t138373 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138373_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,6,2,0,3] [10] [] t138373 = true := by
  decide +kernel
def t138372 : CertTree := (.branch false t173177 [(3,t173178),(5,t173179),(8,t173180)])
theorem t138372_ok : checkTreeNode 11 72 11 [4,1,9,0,7,0,6,2,0,3] [] [] t138372 = true := by
  dsimp only [t138372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173177_ok,t173178_ok,t173179_ok,t173180_ok]
  decide +kernel
def t138371 : CertTree := (.conflictDup 5 7 7 10)
theorem t138371_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,6,2,10,3] [] [] t138371 = true := by
  decide +kernel
def t138370 : CertTree := (.conflictDup 3 5 5 8)
theorem t138370_ok : checkTreeNode 11 72 11 [4,1,0,7,10,9,6,2,0,3] [] [] t138370 = true := by
  decide +kernel
def t138369 : CertTree := (.conflictDup 2 4 5 8)
theorem t138369_ok : checkTreeNode 11 72 11 [4,1,10,7,0,9,6,2,0,3] [] [] t138369 = true := by
  decide +kernel
def t138368 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t138368_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,6,2,0,3] [10] [] t138368 = true := by
  decide +kernel
def t138367 : CertTree := (.branch false t173174 [(2,t173175),(5,t173176)])
theorem t138367_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,6,2,10,3] [] [] t138367 = true := by
  dsimp only [t138367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173174_ok,t173175_ok,t173176_ok]
  decide +kernel
def t138366 : CertTree := (.conflictDup 3 5 5 7)
theorem t138366_ok : checkTreeNode 11 72 11 [4,1,0,7,9,10,6,2,0,3] [] [] t138366 = true := by
  decide +kernel
def t138365 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t138365_ok : checkTreeNode 11 72 11 [4,1,10,7,9,0,6,2,0,3] [] [] t138365 = true := by
  decide +kernel
def t138364 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138364_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,6,2,0,3] [10] [] t138364 = true := by
  decide +kernel
def t138363 : CertTree := (.branch false t173170 [(2,t173171),(3,t173172),(6,t173173)])
theorem t138363_ok : checkTreeNode 11 72 11 [4,1,0,0,8,6,0,2,7,3] [] [] t138363 = true := by
  dsimp only [t138363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173170_ok,t173171_ok,t173172_ok,t173173_ok]
  decide +kernel
def t138362 : CertTree := (.branch false t173166 [(2,t173167),(4,t173168),(6,t173169)])
theorem t138362_ok : checkTreeNode 11 72 11 [4,1,0,8,0,6,0,2,7,3] [] [] t138362 = true := by
  dsimp only [t138362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173166_ok,t173167_ok,t173168_ok,t173169_ok]
  decide +kernel
def t138361 : CertTree := (.conflictDup 5 7 8 10)
theorem t138361_ok : checkTreeNode 11 72 11 [4,1,0,0,8,6,7,2,10,3] [] [] t138361 = true := by
  decide +kernel
def t138360 : CertTree := (.branch false t173163 [(2,t173164),(8,t173165)])
theorem t138360_ok : checkTreeNode 11 72 11 [4,1,0,10,8,6,7,2,0,3] [] [] t138360 = true := by
  dsimp only [t138360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173163_ok,t173164_ok,t173165_ok]
  decide +kernel
def t138359 : CertTree := (.conflictDup 0 3 5 8)
theorem t138359_ok : checkTreeNode 11 72 11 [4,1,10,0,8,6,7,2,0,3] [] [] t138359 = true := by
  decide +kernel
def t138358 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t138358_ok : checkTreeNode 11 72 11 [4,1,0,0,8,6,7,2,0,3] [10] [] t138358 = true := by
  decide +kernel
def t138357 : CertTree := (.conflictDup 5 7 8 10)
theorem t138357_ok : checkTreeNode 11 72 11 [4,1,0,8,0,6,7,2,10,3] [] [] t138357 = true := by
  decide +kernel
def t138356 : CertTree := (.branch false t173160 [(2,t173161),(8,t173162)])
theorem t138356_ok : checkTreeNode 11 72 11 [4,1,0,8,10,6,7,2,0,3] [] [] t138356 = true := by
  dsimp only [t138356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173160_ok,t173161_ok,t173162_ok]
  decide +kernel
def t138355 : CertTree := (.conflictDup 0 3 5 8)
theorem t138355_ok : checkTreeNode 11 72 11 [4,1,10,8,0,6,7,2,0,3] [] [] t138355 = true := by
  decide +kernel
def t138354 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t138354_ok : checkTreeNode 11 72 11 [4,1,0,8,0,6,7,2,0,3] [10] [] t138354 = true := by
  decide +kernel
def t138353 : CertTree := (.conflictDup 6 8 8 10)
theorem t138353_ok : checkTreeNode 11 72 11 [4,1,0,8,7,6,10,2,9,3] [] [] t138353 = true := by
  decide +kernel
def t138352 : CertTree := (.conflictDup 1 3 7 9)
theorem t138352_ok : checkTreeNode 11 72 11 [4,1,10,8,7,6,0,2,9,3] [] [] t138352 = true := by
  decide +kernel
def t138351 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138351_ok : checkTreeNode 11 72 11 [4,1,0,8,7,6,0,2,9,3] [10] [] t138351 = true := by
  decide +kernel
def t138350 : CertTree := (.advance 8 10 t173159)
theorem t138350_ok : checkTreeNode 11 72 11 [4,1,0,7,9,6,0,2,8,3] [] [] t138350 = true := by
  dsimp only [t138350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173159_ok]
  decide +kernel
def t138349 : CertTree := (.conflictDup 5 7 7 10)
theorem t138349_ok : checkTreeNode 11 72 11 [4,1,7,0,0,6,9,2,10,3] [] [] t138349 = true := by
  decide +kernel
def t138348 : CertTree := (.advance 6 8 t173158)
theorem t138348_ok : checkTreeNode 11 72 11 [4,1,7,0,10,6,9,2,0,3] [] [] t138348 = true := by
  dsimp only [t138348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173158_ok]
  decide +kernel
def t138347 : CertTree := (.conflictDup 2 4 5 8)
theorem t138347_ok : checkTreeNode 11 72 11 [4,1,7,10,0,6,9,2,0,3] [] [] t138347 = true := by
  decide +kernel
def t138346 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t138346_ok : checkTreeNode 11 72 11 [4,1,7,0,0,6,9,2,0,3] [10] [] t138346 = true := by
  decide +kernel
def t138345 : CertTree := (.conflictDup 4 6 7 10)
theorem t138345_ok : checkTreeNode 11 72 11 [4,1,7,0,9,6,0,2,10,3] [] [] t138345 = true := by
  decide +kernel
def t138344 : CertTree := (.conflictDup 0 3 6 8)
theorem t138344_ok : checkTreeNode 11 72 11 [4,1,7,0,9,6,10,2,0,3] [] [] t138344 = true := by
  decide +kernel
def t138343 : CertTree := (.branch false t173155 [(6,t173156),(8,t173157)])
theorem t138343_ok : checkTreeNode 11 72 11 [4,1,7,10,9,6,0,2,0,3] [] [] t138343 = true := by
  dsimp only [t138343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173155_ok,t173156_ok,t173157_ok]
  decide +kernel
def t138342 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138342_ok : checkTreeNode 11 72 11 [4,1,7,0,9,6,0,2,0,3] [10] [] t138342 = true := by
  decide +kernel
def t138341 : CertTree := (.conflictDup 5 7 7 10)
theorem t138341_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,7,2,10,3] [] [] t138341 = true := by
  decide +kernel
def t138340 : CertTree := (.branch false t173152 [(2,t173153),(8,t173154)])
theorem t138340_ok : checkTreeNode 11 72 11 [4,1,0,10,6,8,7,2,0,3] [] [] t138340 = true := by
  dsimp only [t138340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173152_ok,t173153_ok,t173154_ok]
  decide +kernel
def t138339 : CertTree := (.conflictDup 0 3 5 7)
theorem t138339_ok : checkTreeNode 11 72 11 [4,1,10,0,6,8,7,2,0,3] [] [] t138339 = true := by
  decide +kernel
def t138338 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t138338_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,7,2,0,3] [10] [] t138338 = true := by
  decide +kernel
def t138337 : CertTree := (.branch false t173149 [(2,t173150),(5,t173151)])
theorem t138337_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,7,2,10,3] [] [] t138337 = true := by
  dsimp only [t138337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173149_ok,t173150_ok,t173151_ok]
  decide +kernel
def t138336 : CertTree := (.branch false t173146 [(2,t173147),(8,t173148)])
theorem t138336_ok : checkTreeNode 11 72 11 [4,1,0,8,6,10,7,2,0,3] [] [] t138336 = true := by
  dsimp only [t138336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173146_ok,t173147_ok,t173148_ok]
  decide +kernel
def t138335 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t138335_ok : checkTreeNode 11 72 11 [4,1,10,8,6,0,7,2,0,3] [] [] t138335 = true := by
  decide +kernel
def t138334 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138334_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,7,2,0,3] [10] [] t138334 = true := by
  decide +kernel
def t138333 : CertTree := (.conflictDup 4 6 8 10)
theorem t138333_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,9,2,10,3] [] [] t138333 = true := by
  decide +kernel
def t138332 : CertTree := (.conflictDup 1 3 6 8)
theorem t138332_ok : checkTreeNode 11 72 11 [4,1,10,8,6,7,9,2,0,3] [] [] t138332 = true := by
  decide +kernel
def t138331 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138331_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,9,2,0,3] [10] [] t138331 = true := by
  decide +kernel
def t138330 : CertTree := (.advance 7 9 t173145)
theorem t138330_ok : checkTreeNode 11 72 11 [4,1,0,7,6,0,8,2,9,3] [] [] t138330 = true := by
  dsimp only [t138330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173145_ok]
  decide +kernel
def t138329 : CertTree := (.branch false t173142 [(2,t173143),(8,t173144)])
theorem t138329_ok : checkTreeNode 11 72 11 [4,1,0,7,6,9,8,2,0,3] [] [] t138329 = true := by
  dsimp only [t138329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173142_ok,t173143_ok,t173144_ok]
  decide +kernel
def t138328 : CertTree := (.conflictDup 3 5 8 10)
theorem t138328_ok : checkTreeNode 11 72 11 [4,1,0,7,6,8,9,2,10,3] [] [] t138328 = true := by
  decide +kernel
def t138327 : CertTree := (.conflictDup 1 3 6 8)
theorem t138327_ok : checkTreeNode 11 72 11 [4,1,10,7,6,8,9,2,0,3] [] [] t138327 = true := by
  decide +kernel
def t138326 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138326_ok : checkTreeNode 11 72 11 [4,1,0,7,6,8,9,2,0,3] [10] [] t138326 = true := by
  decide +kernel
def t138325 : CertTree := (.conflictDup 0 3 7 9)
theorem t138325_ok : checkTreeNode 11 72 11 [4,1,7,0,6,0,9,2,10,3] [] [] t138325 = true := by
  decide +kernel
def t138324 : CertTree := (.advance 6 8 t173141)
theorem t138324_ok : checkTreeNode 11 72 11 [4,1,7,0,6,10,9,2,0,3] [] [] t138324 = true := by
  dsimp only [t138324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173141_ok]
  decide +kernel
def t138323 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t138323_ok : checkTreeNode 11 72 11 [4,1,7,10,6,0,9,2,0,3] [] [] t138323 = true := by
  decide +kernel
def t138322 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t138322_ok : checkTreeNode 11 72 11 [4,1,7,0,6,0,9,2,0,3] [10] [] t138322 = true := by
  decide +kernel
def t138321 : CertTree := (.conflictDup 4 6 7 10)
theorem t138321_ok : checkTreeNode 11 72 11 [4,1,7,0,6,9,0,2,10,3] [] [] t138321 = true := by
  decide +kernel
def t138320 : CertTree := (.conflictDup 0 3 6 8)
theorem t138320_ok : checkTreeNode 11 72 11 [4,1,7,0,6,9,10,2,0,3] [] [] t138320 = true := by
  decide +kernel
def t138319 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t138319_ok : checkTreeNode 11 72 11 [4,1,7,10,6,9,0,2,0,3] [] [] t138319 = true := by
  decide +kernel
def t138318 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138318_ok : checkTreeNode 11 72 11 [4,1,7,0,6,9,0,2,0,3] [10] [] t138318 = true := by
  decide +kernel
def t99595 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t99595_ok : checkTreeNode 11 72 10 [4,1,0,0,0,7,6,2,9,3] [] [] t99595 = true := by
  decide +kernel
def t99594 : CertTree := (.branch false t138385 [(2,t138386),(3,t138387),(8,t138388)])
theorem t99594_ok : checkTreeNode 11 72 10 [4,1,0,0,9,7,6,2,0,3] [] [] t99594 = true := by
  dsimp only [t99594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138385_ok,t138386_ok,t138387_ok,t138388_ok]
  decide +kernel
def t99593 : CertTree := (.branch false t138381 [(2,t138382),(4,t138383),(8,t138384)])
theorem t99593_ok : checkTreeNode 11 72 10 [4,1,0,9,0,7,6,2,0,3] [] [] t99593 = true := by
  dsimp only [t99593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138381_ok,t138382_ok,t138383_ok,t138384_ok]
  decide +kernel
def t99592 : CertTree := (.dual 10002 [(1667,p 0x2a525029272258841842082102),(1666,p 0x162108)] [])
theorem t99592_ok : checkTreeNode 11 72 10 [4,1,9,0,0,7,6,2,0,3] [] [] t99592 = true := by
  decide +kernel
def t99591 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t99591_ok : checkTreeNode 11 72 10 [4,1,0,0,0,7,6,2,0,3] [9] [] t99591 = true := by
  decide +kernel
def t99590 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t99590_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,6,2,9,3] [] [] t99590 = true := by
  decide +kernel
def t99589 : CertTree := (.branch false t138377 [(2,t138378),(3,t138379),(8,t138380)])
theorem t99589_ok : checkTreeNode 11 72 10 [4,1,0,0,7,9,6,2,0,3] [] [] t99589 = true := by
  dsimp only [t99589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138377_ok,t138378_ok,t138379_ok,t138380_ok]
  decide +kernel
def t99588 : CertTree := (.branch false t138373 [(2,t138374),(5,t138375),(8,t138376)])
theorem t99588_ok : checkTreeNode 11 72 10 [4,1,0,9,7,0,6,2,0,3] [] [] t99588 = true := by
  dsimp only [t99588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138373_ok,t138374_ok,t138375_ok,t138376_ok]
  decide +kernel
def t99587 : CertTree := (.advance 1 3 t138372)
theorem t99587_ok : checkTreeNode 11 72 10 [4,1,9,0,7,0,6,2,0,3] [] [] t99587 = true := by
  dsimp only [t99587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138372_ok]
  decide +kernel
def t99586 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t99586_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,6,2,0,3] [9] [] t99586 = true := by
  decide +kernel
def t99585 : CertTree := (.dual 5 [(1,p 0x89a294824418818c2),(1,p 0x1a294a)] [])
theorem t99585_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,6,2,9,3] [] [] t99585 = true := by
  decide +kernel
def t99584 : CertTree := (.branch false t138368 [(2,t138369),(4,t138370),(8,t138371)])
theorem t99584_ok : checkTreeNode 11 72 10 [4,1,0,7,0,9,6,2,0,3] [] [] t99584 = true := by
  dsimp only [t99584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138368_ok,t138369_ok,t138370_ok,t138371_ok]
  decide +kernel
def t99583 : CertTree := (.branch false t138364 [(2,t138365),(5,t138366),(8,t138367)])
theorem t99583_ok : checkTreeNode 11 72 10 [4,1,0,7,9,0,6,2,0,3] [] [] t99583 = true := by
  dsimp only [t99583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138364_ok,t138365_ok,t138366_ok,t138367_ok]
  decide +kernel
def t99582 : CertTree := (.dual 16 [(1,p 0x54a4a0524e45118a40a51852882942),(2,p 0xa94940949c89a2948),(1,p 0x1a294a)] [])
theorem t99582_ok : checkTreeNode 11 72 10 [4,1,9,7,0,0,6,2,0,3] [] [] t99582 = true := by
  decide +kernel
def t99581 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t99581_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,6,2,0,3] [9] [] t99581 = true := by
  decide +kernel
def t99580 : CertTree := (.advance 8 10 t138363)
theorem t99580_ok : checkTreeNode 11 72 10 [4,1,0,0,8,6,0,2,7,3] [] [] t99580 = true := by
  dsimp only [t99580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138363_ok]
  decide +kernel
def t99579 : CertTree := (.advance 8 10 t138362)
theorem t99579_ok : checkTreeNode 11 72 10 [4,1,0,8,0,6,0,2,7,3] [] [] t99579 = true := by
  dsimp only [t99579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138362_ok]
  decide +kernel
def t99578 : CertTree := (.branch false t138358 [(2,t138359),(3,t138360),(8,t138361)])
theorem t99578_ok : checkTreeNode 11 72 10 [4,1,0,0,8,6,7,2,0,3] [] [] t99578 = true := by
  dsimp only [t99578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138358_ok,t138359_ok,t138360_ok,t138361_ok]
  decide +kernel
def t99577 : CertTree := (.branch false t138354 [(2,t138355),(4,t138356),(8,t138357)])
theorem t99577_ok : checkTreeNode 11 72 10 [4,1,0,8,0,6,7,2,0,3] [] [] t99577 = true := by
  dsimp only [t99577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138354_ok,t138355_ok,t138356_ok,t138357_ok]
  decide +kernel
def t99576 : CertTree := (.conflictDup 5 7 7 10)
theorem t99576_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,8,2,9,3] [] [] t99576 = true := by
  decide +kernel
def t99575 : CertTree := (.conflictDup 3 5 5 8)
theorem t99575_ok : checkTreeNode 11 72 10 [4,1,0,9,7,6,8,2,0,3] [] [] t99575 = true := by
  decide +kernel
def t99574 : CertTree := (.conflictDup 1 3 6 8)
theorem t99574_ok : checkTreeNode 11 72 10 [4,1,9,0,7,6,8,2,0,3] [] [] t99574 = true := by
  decide +kernel
def t99573 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t99573_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,8,2,0,3] [9] [] t99573 = true := by
  decide +kernel
def t99572 : CertTree := (.branch false t138351 [(2,t138352),(6,t138353)])
theorem t99572_ok : checkTreeNode 11 72 10 [4,1,0,8,7,6,0,2,9,3] [] [] t99572 = true := by
  dsimp only [t99572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138351_ok,t138352_ok,t138353_ok]
  decide +kernel
def t99571 : CertTree := (.conflictDup 3 5 5 7)
theorem t99571_ok : checkTreeNode 11 72 10 [4,1,0,8,7,6,9,2,0,3] [] [] t99571 = true := by
  decide +kernel
def t99570 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t99570_ok : checkTreeNode 11 72 10 [4,1,9,8,7,6,0,2,0,3] [] [] t99570 = true := by
  decide +kernel
def t99569 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99569_ok : checkTreeNode 11 72 10 [4,1,0,8,7,6,0,2,0,3] [9] [] t99569 = true := by
  decide +kernel
def t99568 : CertTree := (.conflictDup 6 8 8 10)
theorem t99568_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,9,2,8,3] [] [] t99568 = true := by
  decide +kernel
def t99567 : CertTree := (.advance 7 9 t138350)
theorem t99567_ok : checkTreeNode 11 72 10 [4,1,0,7,9,6,0,2,8,3] [] [] t99567 = true := by
  dsimp only [t99567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138350_ok]
  decide +kernel
def t99566 : CertTree := (.conflictDup 1 3 7 9)
theorem t99566_ok : checkTreeNode 11 72 10 [4,1,9,7,0,6,0,2,8,3] [] [] t99566 = true := by
  decide +kernel
def t99565 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99565_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,0,2,8,3] [9] [] t99565 = true := by
  decide +kernel
def t99564 : CertTree := (.conflictDup 5 7 7 10)
theorem t99564_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,8,2,9,3] [] [] t99564 = true := by
  decide +kernel
def t99563 : CertTree := (.conflictDup 3 5 5 8)
theorem t99563_ok : checkTreeNode 11 72 10 [4,1,0,7,9,6,8,2,0,3] [] [] t99563 = true := by
  decide +kernel
def t99562 : CertTree := (.conflictDup 1 3 6 8)
theorem t99562_ok : checkTreeNode 11 72 10 [4,1,9,7,0,6,8,2,0,3] [] [] t99562 = true := by
  decide +kernel
def t99561 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t99561_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,8,2,0,3] [9] [] t99561 = true := by
  decide +kernel
def t99560 : CertTree := (.conflictDup 4 6 7 10)
theorem t99560_ok : checkTreeNode 11 72 10 [4,1,0,7,8,6,0,2,9,3] [] [] t99560 = true := by
  decide +kernel
def t99559 : CertTree := (.conflictDup 3 5 5 7)
theorem t99559_ok : checkTreeNode 11 72 10 [4,1,0,7,8,6,9,2,0,3] [] [] t99559 = true := by
  decide +kernel
def t99558 : CertTree := (.conflictDup 0 3 4 6)
theorem t99558_ok : checkTreeNode 11 72 10 [4,1,9,7,8,6,0,2,0,3] [] [] t99558 = true := by
  decide +kernel
def t99557 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99557_ok : checkTreeNode 11 72 10 [4,1,0,7,8,6,0,2,0,3] [9] [] t99557 = true := by
  decide +kernel
def t99556 : CertTree := (.conflictDup 0 3 8 10)
theorem t99556_ok : checkTreeNode 11 72 10 [4,1,7,0,0,6,0,2,9,3] [] [] t99556 = true := by
  decide +kernel
def t99555 : CertTree := (.branch false t138346 [(3,t138347),(4,t138348),(8,t138349)])
theorem t99555_ok : checkTreeNode 11 72 10 [4,1,7,0,0,6,9,2,0,3] [] [] t99555 = true := by
  dsimp only [t99555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138346_ok,t138347_ok,t138348_ok,t138349_ok]
  decide +kernel
def t99554 : CertTree := (.branch false t138342 [(3,t138343),(6,t138344),(8,t138345)])
theorem t99554_ok : checkTreeNode 11 72 10 [4,1,7,0,9,6,0,2,0,3] [] [] t99554 = true := by
  dsimp only [t99554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138342_ok,t138343_ok,t138344_ok,t138345_ok]
  decide +kernel
def t99553 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t99553_ok : checkTreeNode 11 72 10 [4,1,7,9,0,6,0,2,0,3] [] [] t99553 = true := by
  decide +kernel
def t99552 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t99552_ok : checkTreeNode 11 72 10 [4,1,7,0,0,6,0,2,0,3] [9] [] t99552 = true := by
  decide +kernel
def t99551 : CertTree := (.branch false t138338 [(2,t138339),(3,t138340),(8,t138341)])
theorem t99551_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,7,2,0,3] [] [] t99551 = true := by
  dsimp only [t99551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138338_ok,t138339_ok,t138340_ok,t138341_ok]
  decide +kernel
def t99550 : CertTree := (.branch false t138334 [(2,t138335),(5,t138336),(8,t138337)])
theorem t99550_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,7,2,0,3] [] [] t99550 = true := by
  dsimp only [t99550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138334_ok,t138335_ok,t138336_ok,t138337_ok]
  decide +kernel
def t99549 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t99549_ok : checkTreeNode 11 72 10 [4,1,0,0,6,7,8,2,9,3] [] [] t99549 = true := by
  decide +kernel
def t99548 : CertTree := (.conflictDup 3 5 5 7)
theorem t99548_ok : checkTreeNode 11 72 10 [4,1,0,9,6,7,8,2,0,3] [] [] t99548 = true := by
  decide +kernel
def t99547 : CertTree := (.conflictDup 1 3 6 8)
theorem t99547_ok : checkTreeNode 11 72 10 [4,1,9,0,6,7,8,2,0,3] [] [] t99547 = true := by
  decide +kernel
def t99546 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t99546_ok : checkTreeNode 11 72 10 [4,1,0,0,6,7,8,2,0,3] [9] [] t99546 = true := by
  decide +kernel
def t99545 : CertTree := (.conflictDup 3 5 7 10)
theorem t99545_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,0,2,9,3] [] [] t99545 = true := by
  decide +kernel
def t99544 : CertTree := (.branch false t138331 [(2,t138332),(8,t138333)])
theorem t99544_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,9,2,0,3] [] [] t99544 = true := by
  dsimp only [t99544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138331_ok,t138332_ok,t138333_ok]
  decide +kernel
def t99543 : CertTree := (.conflictDup 0 3 3 5)
theorem t99543_ok : checkTreeNode 11 72 10 [4,1,9,8,6,7,0,2,0,3] [] [] t99543 = true := by
  decide +kernel
def t99542 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99542_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,0,2,0,3] [9] [] t99542 = true := by
  decide +kernel
def t99541 : CertTree := (.advance 6 8 t138330)
theorem t99541_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,8,2,9,3] [] [] t99541 = true := by
  dsimp only [t99541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138330_ok]
  decide +kernel
def t99540 : CertTree := (.advance 6 8 t138329)
theorem t99540_ok : checkTreeNode 11 72 10 [4,1,0,7,6,9,8,2,0,3] [] [] t99540 = true := by
  dsimp only [t99540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138329_ok]
  decide +kernel
def t99539 : CertTree := (.conflictDup 1 3 6 8)
theorem t99539_ok : checkTreeNode 11 72 10 [4,1,9,7,6,0,8,2,0,3] [] [] t99539 = true := by
  decide +kernel
def t99538 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99538_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,8,2,0,3] [9] [] t99538 = true := by
  decide +kernel
def t99537 : CertTree := (.conflictDup 4 6 7 10)
theorem t99537_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,0,2,9,3] [] [] t99537 = true := by
  decide +kernel
def t99536 : CertTree := (.branch false t138326 [(2,t138327),(8,t138328)])
theorem t99536_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,9,2,0,3] [] [] t99536 = true := by
  dsimp only [t99536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138326_ok,t138327_ok,t138328_ok]
  decide +kernel
def t99535 : CertTree := (.conflictDup 0 3 4 6)
theorem t99535_ok : checkTreeNode 11 72 10 [4,1,9,7,6,8,0,2,0,3] [] [] t99535 = true := by
  decide +kernel
def t99534 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99534_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,0,2,0,3] [9] [] t99534 = true := by
  decide +kernel
def t99533 : CertTree := (.conflictDup 0 3 8 10)
theorem t99533_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,0,2,9,3] [] [] t99533 = true := by
  decide +kernel
def t99532 : CertTree := (.branch false t138322 [(3,t138323),(5,t138324),(8,t138325)])
theorem t99532_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,9,2,0,3] [] [] t99532 = true := by
  dsimp only [t99532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138322_ok,t138323_ok,t138324_ok,t138325_ok]
  decide +kernel
def t99531 : CertTree := (.branch false t138318 [(3,t138319),(6,t138320),(8,t138321)])
theorem t99531_ok : checkTreeNode 11 72 10 [4,1,7,0,6,9,0,2,0,3] [] [] t99531 = true := by
  dsimp only [t99531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138318_ok,t138319_ok,t138320_ok,t138321_ok]
  decide +kernel
def t99530 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t99530_ok : checkTreeNode 11 72 10 [4,1,7,9,6,0,0,2,0,3] [] [] t99530 = true := by
  decide +kernel
def t99529 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t99529_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,0,2,0,3] [9] [] t99529 = true := by
  decide +kernel
def t61377 : CertTree := (.branch false t99591 [(2,t99592),(3,t99593),(4,t99594),(8,t99595)])
theorem t61377_ok : checkTreeNode 11 72 9 [4,1,0,0,0,7,6,2,0,3] [] [] t61377 = true := by
  dsimp only [t61377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99591_ok,t99592_ok,t99593_ok,t99594_ok,t99595_ok]
  decide +kernel
def t61376 : CertTree := (.branch false t99586 [(2,t99587),(3,t99588),(5,t99589),(8,t99590)])
theorem t61376_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,6,2,0,3] [] [] t61376 = true := by
  dsimp only [t61376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99586_ok,t99587_ok,t99588_ok,t99589_ok,t99590_ok]
  decide +kernel
def t61375 : CertTree := (.branch false t99581 [(2,t99582),(4,t99583),(5,t99584),(8,t99585)])
theorem t61375_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,6,2,0,3] [] [] t61375 = true := by
  dsimp only [t61375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99581_ok,t99582_ok,t99583_ok,t99584_ok,t99585_ok]
  decide +kernel
def t61374 : CertTree := (.conflictDup 6 8 8 10)
theorem t61374_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,8,2,7,3] [] [] t61374 = true := by
  decide +kernel
def t61373 : CertTree := (.advance 7 9 t99580)
theorem t61373_ok : checkTreeNode 11 72 9 [4,1,0,0,8,6,0,2,7,3] [] [] t61373 = true := by
  dsimp only [t61373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99580_ok]
  decide +kernel
def t61372 : CertTree := (.advance 7 9 t99579)
theorem t61372_ok : checkTreeNode 11 72 9 [4,1,0,8,0,6,0,2,7,3] [] [] t61372 = true := by
  dsimp only [t61372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99579_ok]
  decide +kernel
def t61371 : CertTree := (.conflictDup 1 3 7 9)
theorem t61371_ok : checkTreeNode 11 72 9 [4,1,8,0,0,6,0,2,7,3] [] [] t61371 = true := by
  decide +kernel
def t61370 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61370_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,0,2,7,3] [8] [] t61370 = true := by
  decide +kernel
def t61369 : CertTree := (.conflictDup 5 7 7 10)
theorem t61369_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,7,2,8,3] [] [] t61369 = true := by
  decide +kernel
def t61368 : CertTree := (.advance 6 8 t99578)
theorem t61368_ok : checkTreeNode 11 72 9 [4,1,0,0,8,6,7,2,0,3] [] [] t61368 = true := by
  dsimp only [t61368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99578_ok]
  decide +kernel
def t61367 : CertTree := (.advance 6 8 t99577)
theorem t61367_ok : checkTreeNode 11 72 9 [4,1,0,8,0,6,7,2,0,3] [] [] t61367 = true := by
  dsimp only [t61367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99577_ok]
  decide +kernel
def t61366 : CertTree := (.conflictDup 1 3 6 8)
theorem t61366_ok : checkTreeNode 11 72 9 [4,1,8,0,0,6,7,2,0,3] [] [] t61366 = true := by
  decide +kernel
def t61365 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t61365_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,7,2,0,3] [8] [] t61365 = true := by
  decide +kernel
def t61364 : CertTree := (.conflictDup 4 6 7 10)
theorem t61364_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,0,2,8,3] [] [] t61364 = true := by
  decide +kernel
def t61363 : CertTree := (.branch false t99573 [(2,t99574),(3,t99575),(8,t99576)])
theorem t61363_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,8,2,0,3] [] [] t61363 = true := by
  dsimp only [t61363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99573_ok,t99574_ok,t99575_ok,t99576_ok]
  decide +kernel
def t61362 : CertTree := (.branch false t99569 [(2,t99570),(6,t99571),(8,t99572)])
theorem t61362_ok : checkTreeNode 11 72 9 [4,1,0,8,7,6,0,2,0,3] [] [] t61362 = true := by
  dsimp only [t61362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99569_ok,t99570_ok,t99571_ok,t99572_ok]
  decide +kernel
def t61361 : CertTree := (.conflictDup 0 3 4 6)
theorem t61361_ok : checkTreeNode 11 72 9 [4,1,8,0,7,6,0,2,0,3] [] [] t61361 = true := by
  decide +kernel
def t61360 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61360_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,0,2,0,3] [8] [] t61360 = true := by
  decide +kernel
def t61359 : CertTree := (.branch false t99565 [(2,t99566),(4,t99567),(6,t99568)])
theorem t61359_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,0,2,8,3] [] [] t61359 = true := by
  dsimp only [t61359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99565_ok,t99566_ok,t99567_ok,t99568_ok]
  decide +kernel
def t61358 : CertTree := (.branch false t99561 [(2,t99562),(4,t99563),(8,t99564)])
theorem t61358_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,8,2,0,3] [] [] t61358 = true := by
  dsimp only [t61358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99561_ok,t99562_ok,t99563_ok,t99564_ok]
  decide +kernel
def t61357 : CertTree := (.branch false t99557 [(2,t99558),(6,t99559),(8,t99560)])
theorem t61357_ok : checkTreeNode 11 72 9 [4,1,0,7,8,6,0,2,0,3] [] [] t61357 = true := by
  dsimp only [t61357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99557_ok,t99558_ok,t99559_ok,t99560_ok]
  decide +kernel
def t61356 : CertTree := (.dual 9 [(1,p 0x2a52504c839868c520528c2944),(1,p 0xa94941120e61a2948)] [])
theorem t61356_ok : checkTreeNode 11 72 9 [4,1,8,7,0,6,0,2,0,3] [] [] t61356 = true := by
  decide +kernel
def t61355 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61355_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,0,2,0,3] [8] [] t61355 = true := by
  decide +kernel
def t61354 : CertTree := (.branch false t99552 [(3,t99553),(4,t99554),(6,t99555),(8,t99556)])
theorem t61354_ok : checkTreeNode 11 72 9 [4,1,7,0,0,6,0,2,0,3] [] [] t61354 = true := by
  dsimp only [t61354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99552_ok,t99553_ok,t99554_ok,t99555_ok,t99556_ok]
  decide +kernel
def t61353 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61353_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,7,2,8,3] [] [] t61353 = true := by
  decide +kernel
def t61352 : CertTree := (.advance 6 8 t99551)
theorem t61352_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,7,2,0,3] [] [] t61352 = true := by
  dsimp only [t61352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99551_ok]
  decide +kernel
def t61351 : CertTree := (.advance 6 8 t99550)
theorem t61351_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,7,2,0,3] [] [] t61351 = true := by
  dsimp only [t61351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99550_ok]
  decide +kernel
def t61350 : CertTree := (.conflictDup 1 3 6 8)
theorem t61350_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,7,2,0,3] [] [] t61350 = true := by
  decide +kernel
def t61349 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t61349_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,7,2,0,3] [8] [] t61349 = true := by
  decide +kernel
def t61348 : CertTree := (.conflictDup 4 6 7 10)
theorem t61348_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,0,2,8,3] [] [] t61348 = true := by
  decide +kernel
def t61347 : CertTree := (.branch false t99546 [(2,t99547),(3,t99548),(8,t99549)])
theorem t61347_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,8,2,0,3] [] [] t61347 = true := by
  dsimp only [t61347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99546_ok,t99547_ok,t99548_ok,t99549_ok]
  decide +kernel
def t61346 : CertTree := (.branch false t99542 [(2,t99543),(6,t99544),(8,t99545)])
theorem t61346_ok : checkTreeNode 11 72 9 [4,1,0,8,6,7,0,2,0,3] [] [] t61346 = true := by
  dsimp only [t61346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99542_ok,t99543_ok,t99544_ok,t99545_ok]
  decide +kernel
def t61345 : CertTree := (.conflictDup 0 3 4 6)
theorem t61345_ok : checkTreeNode 11 72 9 [4,1,8,0,6,7,0,2,0,3] [] [] t61345 = true := by
  decide +kernel
def t61344 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61344_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,0,2,0,3] [8] [] t61344 = true := by
  decide +kernel
def t61343 : CertTree := (.conflictDup 3 5 7 10)
theorem t61343_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,0,2,8,3] [] [] t61343 = true := by
  decide +kernel
def t61342 : CertTree := (.branch false t99538 [(2,t99539),(5,t99540),(8,t99541)])
theorem t61342_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,8,2,0,3] [] [] t61342 = true := by
  dsimp only [t61342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99538_ok,t99539_ok,t99540_ok,t99541_ok]
  decide +kernel
def t61341 : CertTree := (.branch false t99534 [(2,t99535),(6,t99536),(8,t99537)])
theorem t61341_ok : checkTreeNode 11 72 9 [4,1,0,7,6,8,0,2,0,3] [] [] t61341 = true := by
  dsimp only [t61341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99534_ok,t99535_ok,t99536_ok,t99537_ok]
  decide +kernel
def t61340 : CertTree := (.conflictDup 0 3 3 5)
theorem t61340_ok : checkTreeNode 11 72 9 [4,1,8,7,6,0,0,2,0,3] [] [] t61340 = true := by
  decide +kernel
def t61339 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61339_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,0,2,0,3] [8] [] t61339 = true := by
  decide +kernel
def t61338 : CertTree := (.branch false t99529 [(3,t99530),(5,t99531),(6,t99532),(8,t99533)])
theorem t61338_ok : checkTreeNode 11 72 9 [4,1,7,0,6,0,0,2,0,3] [] [] t61338 = true := by
  dsimp only [t61338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99529_ok,t99530_ok,t99531_ok,t99532_ok,t99533_ok]
  decide +kernel
def t31325 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31325_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,6,2,7,3] [] [] t31325 = true := by
  decide +kernel
def t31324 : CertTree := (.advance 6 8 t61377)
theorem t31324_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,6,2,0,3] [] [] t31324 = true := by
  dsimp only [t31324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61377_ok]
  decide +kernel
def t31323 : CertTree := (.advance 6 8 t61376)
theorem t31323_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,6,2,0,3] [] [] t31323 = true := by
  dsimp only [t31323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61376_ok]
  decide +kernel
def t31322 : CertTree := (.advance 6 8 t61375)
theorem t31322_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,6,2,0,3] [] [] t31322 = true := by
  dsimp only [t31322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61375_ok]
  decide +kernel
def t31321 : CertTree := (.conflictDup 1 3 6 8)
theorem t31321_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,6,2,0,3] [] [] t31321 = true := by
  decide +kernel
def t31320 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t31320_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,6,2,0,3] [7] [] t31320 = true := by
  decide +kernel
def t31319 : CertTree := (.branch false t61370 [(2,t61371),(3,t61372),(4,t61373),(6,t61374)])
theorem t31319_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,0,2,7,3] [] [] t31319 = true := by
  dsimp only [t31319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61370_ok,t61371_ok,t61372_ok,t61373_ok,t61374_ok]
  decide +kernel
def t31318 : CertTree := (.branch false t61365 [(2,t61366),(3,t61367),(4,t61368),(8,t61369)])
theorem t31318_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,7,2,0,3] [] [] t31318 = true := by
  dsimp only [t31318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61365_ok,t61366_ok,t61367_ok,t61368_ok,t61369_ok]
  decide +kernel
def t31317 : CertTree := (.branch false t61360 [(2,t61361),(3,t61362),(6,t61363),(8,t61364)])
theorem t31317_ok : checkTreeNode 11 72 8 [4,1,0,0,7,6,0,2,0,3] [] [] t31317 = true := by
  dsimp only [t31317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61360_ok,t61361_ok,t61362_ok,t61363_ok,t61364_ok]
  decide +kernel
def t31316 : CertTree := (.branch false t61355 [(2,t61356),(4,t61357),(6,t61358),(8,t61359)])
theorem t31316_ok : checkTreeNode 11 72 8 [4,1,0,7,0,6,0,2,0,3] [] [] t31316 = true := by
  dsimp only [t31316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61355_ok,t61356_ok,t61357_ok,t61358_ok,t61359_ok]
  decide +kernel
def t31315 : CertTree := (.advance 1 3 t61354)
theorem t31315_ok : checkTreeNode 11 72 8 [4,1,7,0,0,6,0,2,0,3] [] [] t31315 = true := by
  dsimp only [t31315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61354_ok]
  decide +kernel
def t31314 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t31314_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,0,2,0,3] [7] [] t31314 = true := by
  decide +kernel
def t31313 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t31313_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,0,2,7,3] [] [] t31313 = true := by
  decide +kernel
def t31312 : CertTree := (.branch false t61349 [(2,t61350),(3,t61351),(5,t61352),(8,t61353)])
theorem t31312_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,7,2,0,3] [] [] t31312 = true := by
  dsimp only [t31312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61349_ok,t61350_ok,t61351_ok,t61352_ok,t61353_ok]
  decide +kernel
def t31311 : CertTree := (.branch false t61344 [(2,t61345),(3,t61346),(6,t61347),(8,t61348)])
theorem t31311_ok : checkTreeNode 11 72 8 [4,1,0,0,6,7,0,2,0,3] [] [] t31311 = true := by
  dsimp only [t31311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61344_ok,t61345_ok,t61346_ok,t61347_ok,t61348_ok]
  decide +kernel
def t31310 : CertTree := (.branch false t61339 [(2,t61340),(5,t61341),(6,t61342),(8,t61343)])
theorem t31310_ok : checkTreeNode 11 72 8 [4,1,0,7,6,0,0,2,0,3] [] [] t31310 = true := by
  dsimp only [t31310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61339_ok,t61340_ok,t61341_ok,t61342_ok,t61343_ok]
  decide +kernel
def t31309 : CertTree := (.advance 1 3 t61338)
theorem t31309_ok : checkTreeNode 11 72 8 [4,1,7,0,6,0,0,2,0,3] [] [] t31309 = true := by
  dsimp only [t31309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61338_ok]
  decide +kernel
def t31308 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t31308_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,0,2,0,3] [7] [] t31308 = true := by
  decide +kernel
def t13180 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t13180_ok : checkTreeNode 11 72 7 [3,1,6,5,0,0,0,0,2,0] [] [] t13180 = true := by
  decide +kernel
def t13179 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t13179_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,0,2,0] [6] [] t13179 = true := by
  decide +kernel
def t13139 : CertTree := (.dual 1 [(1,p 0x79a59218c6)] [])
theorem t13139_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,0,2,6,3] [] [] t13139 = true := by
  decide +kernel
def t13138 : CertTree := (.branch false t31320 [(2,t31321),(3,t31322),(4,t31323),(5,t31324),(8,t31325)])
theorem t13138_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,6,2,0,3] [] [] t13138 = true := by
  dsimp only [t13138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31320_ok,t31321_ok,t31322_ok,t31323_ok,t31324_ok,t31325_ok]
  decide +kernel
def t13137 : CertTree := (.branch false t31314 [(2,t31315),(3,t31316),(4,t31317),(6,t31318),(8,t31319)])
theorem t13137_ok : checkTreeNode 11 72 7 [4,1,0,0,0,6,0,2,0,3] [] [] t13137 = true := by
  dsimp only [t13137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31314_ok,t31315_ok,t31316_ok,t31317_ok,t31318_ok,t31319_ok]
  decide +kernel
def t13136 : CertTree := (.branch false t31308 [(2,t31309),(3,t31310),(5,t31311),(6,t31312),(8,t31313)])
theorem t13136_ok : checkTreeNode 11 72 7 [4,1,0,0,6,0,0,2,0,3] [] [] t13136 = true := by
  dsimp only [t13136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31308_ok,t31309_ok,t31310_ok,t31311_ok,t31312_ok,t31313_ok]
  decide +kernel
end Pure11L72
