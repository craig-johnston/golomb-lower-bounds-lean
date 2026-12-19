import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229253 : CertTree := (.conflictDup 2 4 7 10)
theorem t229253_ok : checkTreeNode 11 72 17 [1,4,16,6,8,7,3,9,11,2] [] [] t229253 = true := by
  decide +kernel
def t229252 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229252_ok : checkTreeNode 11 72 17 [1,4,0,6,8,7,3,9,11,2] [16] [] t229252 = true := by
  decide +kernel
def t229251 : CertTree := (.conflictDup 4 7 7 9)
theorem t229251_ok : checkTreeNode 11 72 17 [1,4,8,6,15,7,3,16,9,2] [] [] t229251 = true := by
  decide +kernel
def t229250 : CertTree := (.dual 1 [] [])
theorem t229250_ok : checkTreeNode 11 72 17 [1,4,8,6,15,7,3,0,9,2] [16] [] t229250 = true := by
  decide +kernel
def t227205 : CertTree := (.branch false t229252 [(2,t229253)])
theorem t227205_ok : checkTreeNode 11 72 16 [1,4,0,6,8,7,3,9,11,2] [] [] t227205 = true := by
  dsimp only [t227205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229252_ok,t229253_ok]
  decide +kernel
def t227204 : CertTree := (.conflictDup 1 4 6 8)
theorem t227204_ok : checkTreeNode 11 72 16 [1,4,8,6,0,7,3,15,9,2] [] [] t227204 = true := by
  decide +kernel
def t227203 : CertTree := (.branch false t229250 [(7,t229251)])
theorem t227203_ok : checkTreeNode 11 72 16 [1,4,8,6,15,7,3,0,9,2] [] [] t227203 = true := by
  dsimp only [t227203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229250_ok,t229251_ok]
  decide +kernel
def t227202 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t227202_ok : checkTreeNode 11 72 16 [1,4,8,6,0,7,3,0,9,2] [15] [] t227202 = true := by
  decide +kernel
def t227201 : CertTree := (.conflictDup 1 3 7 10)
theorem t227201_ok : checkTreeNode 11 72 16 [1,4,15,6,7,11,3,9,8,2] [] [] t227201 = true := by
  decide +kernel
def t227200 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t227200_ok : checkTreeNode 11 72 16 [1,4,0,6,7,11,3,9,8,2] [15] [] t227200 = true := by
  decide +kernel
def t227199 : CertTree := (.conflictDup 4 7 7 10)
theorem t227199_ok : checkTreeNode 11 72 16 [1,4,6,12,8,13,3,15,7,2] [14] [] t227199 = true := by
  decide +kernel
def t227198 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227198_ok : checkTreeNode 11 72 16 [1,4,6,12,8,13,3,0,7,2] [15,14] [] t227198 = true := by
  decide +kernel
def t227197 : CertTree := (.conflictDup 4 6 6 9)
theorem t227197_ok : checkTreeNode 11 72 16 [1,4,6,8,12,13,3,15,7,2] [] [] t227197 = true := by
  decide +kernel
def t227196 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227196_ok : checkTreeNode 11 72 16 [1,4,6,8,12,13,3,0,7,2] [15] [] t227196 = true := by
  decide +kernel
def t223327 : CertTree := (.conflictDup 0 4 7 10)
theorem t223327_ok : checkTreeNode 11 72 15 [1,4,12,6,13,8,3,14,7,2] [10] [] t223327 = true := by
  decide +kernel
def t223326 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223326_ok : checkTreeNode 11 72 15 [1,4,12,6,13,8,3,0,7,2] [14,10] [] t223326 = true := by
  decide +kernel
def t223325 : CertTree := (.advance 4 6 t227205)
theorem t223325_ok : checkTreeNode 11 72 15 [1,4,0,6,8,7,3,9,11,2] [] [] t223325 = true := by
  dsimp only [t223325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227205_ok]
  decide +kernel
def t223324 : CertTree := (.branch false t227202 [(4,t227203),(7,t227204)])
theorem t223324_ok : checkTreeNode 11 72 15 [1,4,8,6,0,7,3,0,9,2] [] [] t223324 = true := by
  dsimp only [t223324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227202_ok,t227203_ok,t227204_ok]
  decide +kernel
def t223323 : CertTree := (.branch false t227200 [(2,t227201)])
theorem t223323_ok : checkTreeNode 11 72 15 [1,4,0,6,7,11,3,9,8,2] [] [] t223323 = true := by
  dsimp only [t223323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227200_ok,t227201_ok]
  decide +kernel
def t223322 : CertTree := (.conflictDup 5 7 7 9)
theorem t223322_ok : checkTreeNode 11 72 15 [1,4,0,6,7,14,3,9,8,2] [11] [] t223322 = true := by
  decide +kernel
def t223321 : CertTree := (.conflictDup 0 3 7 10)
theorem t223321_ok : checkTreeNode 11 72 15 [1,4,14,6,7,0,3,9,8,2] [11] [] t223321 = true := by
  decide +kernel
def t223320 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t223320_ok : checkTreeNode 11 72 15 [1,4,0,6,7,0,3,9,8,2] [14,11] [] t223320 = true := by
  decide +kernel
def t223319 : CertTree := (.conflictDup 3 6 7 9)
theorem t223319_ok : checkTreeNode 11 72 15 [1,4,0,6,7,9,3,14,8,2] [11] [] t223319 = true := by
  decide +kernel
def t223318 : CertTree := (.conflictDup 0 3 4 7)
theorem t223318_ok : checkTreeNode 11 72 15 [1,4,14,6,7,9,3,0,8,2] [11] [] t223318 = true := by
  decide +kernel
def t223317 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223317_ok : checkTreeNode 11 72 15 [1,4,0,6,7,9,3,0,8,2] [14,11] [] t223317 = true := by
  decide +kernel
def t223316 : CertTree := (.conflictDup 0 4 7 10)
theorem t223316_ok : checkTreeNode 11 72 15 [1,4,6,12,8,13,3,14,7,2] [] [] t223316 = true := by
  decide +kernel
def t223315 : CertTree := (.branch false t227198 [(7,t227199)])
theorem t223315_ok : checkTreeNode 11 72 15 [1,4,6,12,8,13,3,0,7,2] [14] [] t223315 = true := by
  dsimp only [t223315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227198_ok,t227199_ok]
  decide +kernel
def t223314 : CertTree := (.branch false t227196 [(7,t227197)])
theorem t223314_ok : checkTreeNode 11 72 15 [1,4,6,8,12,13,3,0,7,2] [] [] t223314 = true := by
  dsimp only [t223314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227196_ok,t227197_ok]
  decide +kernel
def t214197 : CertTree := (.conflictDup 3 5 6 8)
theorem t214197_ok : checkTreeNode 11 72 14 [1,4,0,6,10,8,3,13,7,2] [12] [] t214197 = true := by
  decide +kernel
def t214196 : CertTree := (.conflictDup 0 3 4 6)
theorem t214196_ok : checkTreeNode 11 72 14 [1,4,13,6,10,8,3,0,7,2] [12] [] t214196 = true := by
  decide +kernel
def t214195 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214195_ok : checkTreeNode 11 72 14 [1,4,0,6,10,8,3,0,7,2] [13,12] [] t214195 = true := by
  decide +kernel
def t214194 : CertTree := (.conflictDup 1 4 7 9)
theorem t214194_ok : checkTreeNode 11 72 14 [1,4,10,6,0,8,3,13,7,2] [12] [] t214194 = true := by
  decide +kernel
def t214193 : CertTree := (.conflictDup 0 4 4 6)
theorem t214193_ok : checkTreeNode 11 72 14 [1,4,10,6,13,8,3,0,7,2] [12] [] t214193 = true := by
  decide +kernel
def t214192 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214192_ok : checkTreeNode 11 72 14 [1,4,10,6,0,8,3,0,7,2] [13,12] [] t214192 = true := by
  decide +kernel
def t214191 : CertTree := (.conflictDup 4 6 7 9)
theorem t214191_ok : checkTreeNode 11 72 14 [1,4,0,6,12,8,3,13,7,2] [10] [] t214191 = true := by
  decide +kernel
def t214190 : CertTree := (.conflictDup 1 4 4 7)
theorem t214190_ok : checkTreeNode 11 72 14 [1,4,13,6,12,8,3,0,7,2] [10] [] t214190 = true := by
  decide +kernel
def t214189 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214189_ok : checkTreeNode 11 72 14 [1,4,0,6,12,8,3,0,7,2] [13,10] [] t214189 = true := by
  decide +kernel
def t214188 : CertTree := (.conflictDup 1 4 7 10)
theorem t214188_ok : checkTreeNode 11 72 14 [1,4,12,6,0,8,3,13,7,2] [10] [] t214188 = true := by
  decide +kernel
def t214187 : CertTree := (.branch false t223326 [(7,t223327)])
theorem t214187_ok : checkTreeNode 11 72 14 [1,4,12,6,13,8,3,0,7,2] [10] [] t214187 = true := by
  dsimp only [t214187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223326_ok,t223327_ok]
  decide +kernel
def t214186 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214186_ok : checkTreeNode 11 72 14 [1,4,12,6,0,8,3,0,7,2] [13,10] [] t214186 = true := by
  decide +kernel
def t214185 : CertTree := (.conflictDup 2 4 7 9)
theorem t214185_ok : checkTreeNode 11 72 14 [1,4,13,6,9,8,3,7,12,2] [] [] t214185 = true := by
  decide +kernel
def t214184 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t214184_ok : checkTreeNode 11 72 14 [1,4,0,6,9,8,3,7,12,2] [13] [] t214184 = true := by
  decide +kernel
def t214183 : CertTree := (.conflictDup 0 3 7 10)
theorem t214183_ok : checkTreeNode 11 72 14 [1,4,13,6,8,12,3,7,9,2] [] [] t214183 = true := by
  decide +kernel
def t214182 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t214182_ok : checkTreeNode 11 72 14 [1,4,0,6,8,12,3,7,9,2] [13] [] t214182 = true := by
  decide +kernel
def t214181 : CertTree := (.conflictDup 3 7 7 10)
theorem t214181_ok : checkTreeNode 11 72 14 [1,4,0,6,8,7,3,13,9,2] [12] [] t214181 = true := by
  decide +kernel
def t214180 : CertTree := (.conflictDup 0 3 4 7)
theorem t214180_ok : checkTreeNode 11 72 14 [1,4,13,6,8,7,3,0,9,2] [12] [] t214180 = true := by
  decide +kernel
def t214179 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214179_ok : checkTreeNode 11 72 14 [1,4,0,6,8,7,3,0,9,2] [13,12] [] t214179 = true := by
  decide +kernel
def t214178 : CertTree := (.advance 3 5 t223325)
theorem t214178_ok : checkTreeNode 11 72 14 [1,4,0,6,8,7,3,9,11,2] [] [] t214178 = true := by
  dsimp only [t214178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223325_ok]
  decide +kernel
def t214177 : CertTree := (.advance 2 4 t223324)
theorem t214177_ok : checkTreeNode 11 72 14 [1,4,8,6,0,7,3,0,9,2] [] [] t214177 = true := by
  dsimp only [t214177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223324_ok]
  decide +kernel
def t214176 : CertTree := (.advance 5 7 t223323)
theorem t214176_ok : checkTreeNode 11 72 14 [1,4,0,6,7,11,3,9,8,2] [] [] t214176 = true := by
  dsimp only [t214176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223323_ok]
  decide +kernel
def t214175 : CertTree := (.branch false t223320 [(2,t223321),(5,t223322)])
theorem t214175_ok : checkTreeNode 11 72 14 [1,4,0,6,7,0,3,9,8,2] [11] [] t214175 = true := by
  dsimp only [t214175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223320_ok,t223321_ok,t223322_ok]
  decide +kernel
def t214174 : CertTree := (.branch false t223317 [(2,t223318),(7,t223319)])
theorem t214174_ok : checkTreeNode 11 72 14 [1,4,0,6,7,9,3,0,8,2] [11] [] t214174 = true := by
  dsimp only [t214174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223317_ok,t223318_ok,t223319_ok]
  decide +kernel
def t214173 : CertTree := (.conflictDup 4 6 7 10)
theorem t214173_ok : checkTreeNode 11 72 14 [1,4,6,0,8,13,3,12,7,2] [] [] t214173 = true := by
  decide +kernel
def t214172 : CertTree := (.conflictDup 3 5 7 10)
theorem t214172_ok : checkTreeNode 11 72 14 [1,4,6,13,8,0,3,12,7,2] [] [] t214172 = true := by
  decide +kernel
def t214171 : CertTree := (.dual 10000 [(294,p 0x3c731458a41852082102),(1471,p 0x1e398a2c420c2104),(588,p 0x1e318a24420c2104),(294,p 0x63182108),(882,p 0x318c)] [])
theorem t214171_ok : checkTreeNode 11 72 14 [1,4,6,0,8,0,3,12,7,2] [13] [] t214171 = true := by
  decide +kernel
def t214170 : CertTree := (.conflictDup 4 6 7 9)
theorem t214170_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,3,13,7,2] [] [] t214170 = true := by
  decide +kernel
def t214169 : CertTree := (.conflictDup 1 4 4 7)
theorem t214169_ok : checkTreeNode 11 72 14 [1,4,6,13,8,12,3,0,7,2] [] [] t214169 = true := by
  decide +kernel
def t214168 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t214168_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,3,0,7,2] [13] [] t214168 = true := by
  decide +kernel
def t214167 : CertTree := (.conflictDup 1 4 7 10)
theorem t214167_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,3,13,7,2] [] [] t214167 = true := by
  decide +kernel
def t214166 : CertTree := (.branch false t223315 [(7,t223316)])
theorem t214166_ok : checkTreeNode 11 72 14 [1,4,6,12,8,13,3,0,7,2] [] [] t214166 = true := by
  dsimp only [t214166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223315_ok,t223316_ok]
  decide +kernel
def t214165 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214165_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,3,0,7,2] [13] [] t214165 = true := by
  decide +kernel
def t214164 : CertTree := (.conflictDup 3 5 7 9)
theorem t214164_ok : checkTreeNode 11 72 14 [1,4,6,8,12,0,3,13,7,2] [] [] t214164 = true := by
  decide +kernel
def t214163 : CertTree := (.advance 2 4 t223314)
theorem t214163_ok : checkTreeNode 11 72 14 [1,4,6,8,12,13,3,0,7,2] [] [] t214163 = true := by
  dsimp only [t214163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223314_ok]
  decide +kernel
def t214162 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214162_ok : checkTreeNode 11 72 14 [1,4,6,8,12,0,3,0,7,2] [13] [] t214162 = true := by
  decide +kernel
def t214161 : CertTree := (.conflictDup 3 5 8 10)
theorem t214161_ok : checkTreeNode 11 72 14 [1,4,6,8,7,0,3,9,13,2] [] [] t214161 = true := by
  decide +kernel
def t214160 : CertTree := (.conflictDup 1 5 5 8)
theorem t214160_ok : checkTreeNode 11 72 14 [1,4,6,8,7,13,3,9,0,2] [] [] t214160 = true := by
  decide +kernel
def t214159 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214159_ok : checkTreeNode 11 72 14 [1,4,6,8,7,0,3,9,0,2] [13] [] t214159 = true := by
  decide +kernel
def t195778 : CertTree := (.conflictDup 3 5 6 9)
theorem t195778_ok : checkTreeNode 11 72 13 [1,4,0,6,12,10,3,8,7,2] [] [] t195778 = true := by
  decide +kernel
def t195777 : CertTree := (.conflictDup 0 3 7 10)
theorem t195777_ok : checkTreeNode 11 72 13 [1,4,12,6,0,10,3,8,7,2] [] [] t195777 = true := by
  decide +kernel
def t195776 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195776_ok : checkTreeNode 11 72 13 [1,4,0,6,0,10,3,8,7,2] [12] [] t195776 = true := by
  decide +kernel
def t195775 : CertTree := (.conflictDup 5 7 7 9)
theorem t195775_ok : checkTreeNode 11 72 13 [1,4,0,6,10,12,3,8,7,2] [] [] t195775 = true := by
  decide +kernel
def t195774 : CertTree := (.conflictDup 0 3 7 10)
theorem t195774_ok : checkTreeNode 11 72 13 [1,4,12,6,10,0,3,8,7,2] [] [] t195774 = true := by
  decide +kernel
def t195773 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t195773_ok : checkTreeNode 11 72 13 [1,4,0,6,10,0,3,8,7,2] [12] [] t195773 = true := by
  decide +kernel
def t195772 : CertTree := (.conflictDup 4 6 6 9)
theorem t195772_ok : checkTreeNode 11 72 13 [1,4,0,6,12,8,3,10,7,2] [] [] t195772 = true := by
  decide +kernel
def t195771 : CertTree := (.conflictDup 0 3 7 9)
theorem t195771_ok : checkTreeNode 11 72 13 [1,4,12,6,0,8,3,10,7,2] [] [] t195771 = true := by
  decide +kernel
def t195770 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195770_ok : checkTreeNode 11 72 13 [1,4,0,6,0,8,3,10,7,2] [12] [] t195770 = true := by
  decide +kernel
def t195769 : CertTree := (.conflictDup 4 7 7 10)
theorem t195769_ok : checkTreeNode 11 72 13 [1,4,0,6,10,8,3,12,7,2] [] [] t195769 = true := by
  decide +kernel
def t195768 : CertTree := (.conflictDup 2 4 4 6)
theorem t195768_ok : checkTreeNode 11 72 13 [1,4,12,6,10,8,3,0,7,2] [] [] t195768 = true := by
  decide +kernel
def t195767 : CertTree := (.branch false t214195 [(2,t214196),(7,t214197)])
theorem t195767_ok : checkTreeNode 11 72 13 [1,4,0,6,10,8,3,0,7,2] [12] [] t195767 = true := by
  dsimp only [t195767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214195_ok,t214196_ok,t214197_ok]
  decide +kernel
def t195766 : CertTree := (.conflictDup 0 4 7 10)
theorem t195766_ok : checkTreeNode 11 72 13 [1,4,10,6,0,8,3,12,7,2] [] [] t195766 = true := by
  decide +kernel
def t195765 : CertTree := (.conflictDup 1 4 4 6)
theorem t195765_ok : checkTreeNode 11 72 13 [1,4,10,6,12,8,3,0,7,2] [] [] t195765 = true := by
  decide +kernel
def t195764 : CertTree := (.branch false t214192 [(4,t214193),(7,t214194)])
theorem t195764_ok : checkTreeNode 11 72 13 [1,4,10,6,0,8,3,0,7,2] [12] [] t195764 = true := by
  dsimp only [t195764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214192_ok,t214193_ok,t214194_ok]
  decide +kernel
def t195763 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195763_ok : checkTreeNode 11 72 13 [1,4,0,6,0,8,3,12,7,2] [10] [] t195763 = true := by
  decide +kernel
def t195762 : CertTree := (.branch false t214189 [(2,t214190),(7,t214191)])
theorem t195762_ok : checkTreeNode 11 72 13 [1,4,0,6,12,8,3,0,7,2] [10] [] t195762 = true := by
  dsimp only [t195762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214189_ok,t214190_ok,t214191_ok]
  decide +kernel
def t195761 : CertTree := (.branch false t214186 [(4,t214187),(7,t214188)])
theorem t195761_ok : checkTreeNode 11 72 13 [1,4,12,6,0,8,3,0,7,2] [10] [] t195761 = true := by
  dsimp only [t195761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214186_ok,t214187_ok,t214188_ok]
  decide +kernel
def t195760 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t195760_ok : checkTreeNode 11 72 13 [1,4,0,6,0,8,3,0,7,2] [12,10] [] t195760 = true := by
  decide +kernel
def t195759 : CertTree := (.conflictDup 4 6 6 9)
theorem t195759_ok : checkTreeNode 11 72 13 [1,4,0,6,8,12,3,10,7,2] [11] [] t195759 = true := by
  decide +kernel
def t195758 : CertTree := (.conflictDup 0 3 7 9)
theorem t195758_ok : checkTreeNode 11 72 13 [1,4,12,6,8,0,3,10,7,2] [11] [] t195758 = true := by
  decide +kernel
def t195757 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195757_ok : checkTreeNode 11 72 13 [1,4,0,6,8,0,3,10,7,2] [12,11] [] t195757 = true := by
  decide +kernel
def t195756 : CertTree := (.conflictDup 4 7 7 10)
theorem t195756_ok : checkTreeNode 11 72 13 [1,4,0,6,8,10,3,12,7,2] [11] [] t195756 = true := by
  decide +kernel
def t195755 : CertTree := (.conflictDup 2 4 4 6)
theorem t195755_ok : checkTreeNode 11 72 13 [1,4,12,6,8,10,3,0,7,2] [11] [] t195755 = true := by
  decide +kernel
def t195754 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195754_ok : checkTreeNode 11 72 13 [1,4,0,6,8,10,3,0,7,2] [12,11] [] t195754 = true := by
  decide +kernel
def t195753 : CertTree := (.branch false t214184 [(2,t214185)])
theorem t195753_ok : checkTreeNode 11 72 13 [1,4,0,6,9,8,3,7,12,2] [] [] t195753 = true := by
  dsimp only [t195753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214184_ok,t214185_ok]
  decide +kernel
def t195752 : CertTree := (.conflictDup 2 4 5 8)
theorem t195752_ok : checkTreeNode 11 72 13 [1,4,12,6,9,8,3,7,0,2] [] [] t195752 = true := by
  decide +kernel
def t195751 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195751_ok : checkTreeNode 11 72 13 [1,4,0,6,9,8,3,7,0,2] [12] [] t195751 = true := by
  decide +kernel
def t195750 : CertTree := (.conflictDup 0 3 8 10)
theorem t195750_ok : checkTreeNode 11 72 13 [1,4,9,6,0,8,3,7,12,2] [] [] t195750 = true := by
  decide +kernel
def t195749 : CertTree := (.conflictDup 3 5 5 8)
theorem t195749_ok : checkTreeNode 11 72 13 [1,4,9,6,12,8,3,7,0,2] [] [] t195749 = true := by
  decide +kernel
def t195748 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t195748_ok : checkTreeNode 11 72 13 [1,4,9,6,0,8,3,7,0,2] [12] [] t195748 = true := by
  decide +kernel
def t195747 : CertTree := (.branch false t214182 [(2,t214183)])
theorem t195747_ok : checkTreeNode 11 72 13 [1,4,0,6,8,12,3,7,9,2] [] [] t195747 = true := by
  dsimp only [t195747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214182_ok,t214183_ok]
  decide +kernel
def t195746 : CertTree := (.conflictDup 2 4 7 10)
theorem t195746_ok : checkTreeNode 11 72 13 [1,4,12,6,8,0,3,7,9,2] [] [] t195746 = true := by
  decide +kernel
def t195745 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t195745_ok : checkTreeNode 11 72 13 [1,4,0,6,8,0,3,7,9,2] [12] [] t195745 = true := by
  decide +kernel
def t195744 : CertTree := (.conflictDup 3 6 7 10)
theorem t195744_ok : checkTreeNode 11 72 13 [1,4,0,6,9,7,3,8,12,2] [] [] t195744 = true := by
  decide +kernel
def t195743 : CertTree := (.conflictDup 2 4 5 8)
theorem t195743_ok : checkTreeNode 11 72 13 [1,4,12,6,9,7,3,8,0,2] [] [] t195743 = true := by
  decide +kernel
def t195742 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195742_ok : checkTreeNode 11 72 13 [1,4,0,6,9,7,3,8,0,2] [12] [] t195742 = true := by
  decide +kernel
def t195741 : CertTree := (.conflictDup 0 3 8 10)
theorem t195741_ok : checkTreeNode 11 72 13 [1,4,9,6,0,7,3,8,12,2] [] [] t195741 = true := by
  decide +kernel
def t195740 : CertTree := (.conflictDup 3 5 5 8)
theorem t195740_ok : checkTreeNode 11 72 13 [1,4,9,6,12,7,3,8,0,2] [] [] t195740 = true := by
  decide +kernel
def t195739 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t195739_ok : checkTreeNode 11 72 13 [1,4,9,6,0,7,3,8,0,2] [12] [] t195739 = true := by
  decide +kernel
def t195738 : CertTree := (.conflictDup 3 6 7 9)
theorem t195738_ok : checkTreeNode 11 72 13 [1,4,0,6,8,7,3,12,9,2] [] [] t195738 = true := by
  decide +kernel
def t195737 : CertTree := (.conflictDup 2 4 4 7)
theorem t195737_ok : checkTreeNode 11 72 13 [1,4,12,6,8,7,3,0,9,2] [] [] t195737 = true := by
  decide +kernel
def t195736 : CertTree := (.branch false t214179 [(2,t214180),(7,t214181)])
theorem t195736_ok : checkTreeNode 11 72 13 [1,4,0,6,8,7,3,0,9,2] [12] [] t195736 = true := by
  dsimp only [t195736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214179_ok,t214180_ok,t214181_ok]
  decide +kernel
def t195735 : CertTree := (.advance 8 10 t214178)
theorem t195735_ok : checkTreeNode 11 72 13 [1,4,0,6,8,7,3,9,11,2] [] [] t195735 = true := by
  dsimp only [t195735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214178_ok]
  decide +kernel
def t195734 : CertTree := (.advance 0 3 t214177)
theorem t195734_ok : checkTreeNode 11 72 13 [1,4,8,6,0,7,3,0,9,2] [] [] t195734 = true := by
  dsimp only [t195734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214177_ok]
  decide +kernel
def t195733 : CertTree := (.advance 3 5 t214176)
theorem t195733_ok : checkTreeNode 11 72 13 [1,4,0,6,7,11,3,9,8,2] [] [] t195733 = true := by
  dsimp only [t195733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214176_ok]
  decide +kernel
def t195732 : CertTree := (.advance 3 5 t214175)
theorem t195732_ok : checkTreeNode 11 72 13 [1,4,0,6,7,0,3,9,8,2] [11] [] t195732 = true := by
  dsimp only [t195732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214175_ok]
  decide +kernel
def t195731 : CertTree := (.advance 3 5 t214174)
theorem t195731_ok : checkTreeNode 11 72 13 [1,4,0,6,7,9,3,0,8,2] [11] [] t195731 = true := by
  dsimp only [t195731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214174_ok]
  decide +kernel
def t195730 : CertTree := (.branch false t214171 [(3,t214172),(5,t214173)])
theorem t195730_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,3,12,7,2] [] [] t195730 = true := by
  dsimp only [t195730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214171_ok,t214172_ok,t214173_ok]
  decide +kernel
def t195729 : CertTree := (.branch false t214168 [(3,t214169),(7,t214170)])
theorem t195729_ok : checkTreeNode 11 72 13 [1,4,6,0,8,12,3,0,7,2] [] [] t195729 = true := by
  dsimp only [t195729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214168_ok,t214169_ok,t214170_ok]
  decide +kernel
def t195728 : CertTree := (.branch false t214165 [(5,t214166),(7,t214167)])
theorem t195728_ok : checkTreeNode 11 72 13 [1,4,6,12,8,0,3,0,7,2] [] [] t195728 = true := by
  dsimp only [t195728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214165_ok,t214166_ok,t214167_ok]
  decide +kernel
def t195727 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t195727_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,3,0,7,2] [12] [] t195727 = true := by
  decide +kernel
def t195726 : CertTree := (.conflictDup 0 4 7 9)
theorem t195726_ok : checkTreeNode 11 72 13 [1,4,6,8,0,0,3,12,7,2] [] [] t195726 = true := by
  decide +kernel
def t195725 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t195725_ok : checkTreeNode 11 72 13 [1,4,6,8,0,12,3,0,7,2] [] [] t195725 = true := by
  decide +kernel
def t195724 : CertTree := (.branch false t214162 [(5,t214163),(7,t214164)])
theorem t195724_ok : checkTreeNode 11 72 13 [1,4,6,8,12,0,3,0,7,2] [] [] t195724 = true := by
  dsimp only [t195724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214162_ok,t214163_ok,t214164_ok]
  decide +kernel
def t195723 : CertTree := (.dual 10000 [(294,p 0x1529071e78a520528c2944),(1471,p 0x54841c79e2948),(588,p 0x29081e314a),(294,p 0x25081a294a),(882,p 0x1a294a)] [])
theorem t195723_ok : checkTreeNode 11 72 13 [1,4,6,8,0,0,3,0,7,2] [12] [] t195723 = true := by
  decide +kernel
def t195722 : CertTree := (.branch false t214159 [(5,t214160),(8,t214161)])
theorem t195722_ok : checkTreeNode 11 72 13 [1,4,6,8,7,0,3,9,0,2] [] [] t195722 = true := by
  dsimp only [t195722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214159_ok,t214160_ok,t214161_ok]
  decide +kernel
def t167051 : CertTree := (.branch false t195776 [(2,t195777),(4,t195778)])
theorem t167051_ok : checkTreeNode 11 72 12 [1,4,0,6,0,10,3,8,7,2] [] [] t167051 = true := by
  dsimp only [t167051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195776_ok,t195777_ok,t195778_ok]
  decide +kernel
def t167050 : CertTree := (.branch false t195773 [(2,t195774),(5,t195775)])
theorem t167050_ok : checkTreeNode 11 72 12 [1,4,0,6,10,0,3,8,7,2] [] [] t167050 = true := by
  dsimp only [t167050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195773_ok,t195774_ok,t195775_ok]
  decide +kernel
def t167049 : CertTree := (.branch false t195770 [(2,t195771),(4,t195772)])
theorem t167049_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,3,10,7,2] [] [] t167049 = true := by
  dsimp only [t167049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195770_ok,t195771_ok,t195772_ok]
  decide +kernel
def t167048 : CertTree := (.branch false t195767 [(2,t195768),(7,t195769)])
theorem t167048_ok : checkTreeNode 11 72 12 [1,4,0,6,10,8,3,0,7,2] [] [] t167048 = true := by
  dsimp only [t167048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195767_ok,t195768_ok,t195769_ok]
  decide +kernel
def t167047 : CertTree := (.branch false t195764 [(4,t195765),(7,t195766)])
theorem t167047_ok : checkTreeNode 11 72 12 [1,4,10,6,0,8,3,0,7,2] [] [] t167047 = true := by
  dsimp only [t167047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195764_ok,t195765_ok,t195766_ok]
  decide +kernel
def t167046 : CertTree := (.branch false t195760 [(2,t195761),(4,t195762),(7,t195763)])
theorem t167046_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,3,0,7,2] [10] [] t167046 = true := by
  dsimp only [t167046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195760_ok,t195761_ok,t195762_ok,t195763_ok]
  decide +kernel
def t167045 : CertTree := (.conflictDup 4 6 7 10)
theorem t167045_ok : checkTreeNode 11 72 12 [1,4,0,6,8,11,3,10,7,2] [] [] t167045 = true := by
  decide +kernel
def t167044 : CertTree := (.conflictDup 2 4 7 9)
theorem t167044_ok : checkTreeNode 11 72 12 [1,4,11,6,8,0,3,10,7,2] [] [] t167044 = true := by
  decide +kernel
def t167043 : CertTree := (.branch false t195757 [(2,t195758),(5,t195759)])
theorem t167043_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,3,10,7,2] [11] [] t167043 = true := by
  dsimp only [t167043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195757_ok,t195758_ok,t195759_ok]
  decide +kernel
def t167042 : CertTree := (.conflictDup 4 6 7 9)
theorem t167042_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,3,11,7,2] [] [] t167042 = true := by
  decide +kernel
def t167041 : CertTree := (.conflictDup 1 4 4 7)
theorem t167041_ok : checkTreeNode 11 72 12 [1,4,11,6,8,10,3,0,7,2] [] [] t167041 = true := by
  decide +kernel
def t167040 : CertTree := (.branch false t195754 [(2,t195755),(7,t195756)])
theorem t167040_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,3,0,7,2] [11] [] t167040 = true := by
  dsimp only [t167040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195754_ok,t195755_ok,t195756_ok]
  decide +kernel
def t167039 : CertTree := (.conflictDup 3 5 6 8)
theorem t167039_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,3,11,7,2] [10] [] t167039 = true := by
  decide +kernel
def t167038 : CertTree := (.conflictDup 3 5 5 7)
theorem t167038_ok : checkTreeNode 11 72 12 [1,4,0,6,8,11,3,0,7,2] [10] [] t167038 = true := by
  decide +kernel
def t167037 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t167037_ok : checkTreeNode 11 72 12 [1,4,11,6,8,0,3,0,7,2] [10] [] t167037 = true := by
  decide +kernel
def t167036 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167036_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,3,0,7,2] [11,10] [] t167036 = true := by
  decide +kernel
def t167035 : CertTree := (.conflictDup 1 4 7 9)
theorem t167035_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,3,11,7,2] [] [] t167035 = true := by
  decide +kernel
def t167034 : CertTree := (.conflictDup 2 4 5 7)
theorem t167034_ok : checkTreeNode 11 72 12 [1,4,8,6,10,11,3,0,7,2] [] [] t167034 = true := by
  decide +kernel
def t167033 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t167033_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,3,0,7,2] [11] [] t167033 = true := by
  decide +kernel
def t167032 : CertTree := (.branch false t195751 [(2,t195752),(8,t195753)])
theorem t167032_ok : checkTreeNode 11 72 12 [1,4,0,6,9,8,3,7,0,2] [] [] t167032 = true := by
  dsimp only [t167032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195751_ok,t195752_ok,t195753_ok]
  decide +kernel
def t167031 : CertTree := (.branch false t195748 [(4,t195749),(8,t195750)])
theorem t167031_ok : checkTreeNode 11 72 12 [1,4,9,6,0,8,3,7,0,2] [] [] t167031 = true := by
  dsimp only [t167031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195748_ok,t195749_ok,t195750_ok]
  decide +kernel
def t167030 : CertTree := (.branch false t195745 [(2,t195746),(5,t195747)])
theorem t167030_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,3,7,9,2] [] [] t167030 = true := by
  dsimp only [t167030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195745_ok,t195746_ok,t195747_ok]
  decide +kernel
def t167029 : CertTree := (.conflictDup 4 7 7 10)
theorem t167029_ok : checkTreeNode 11 72 12 [1,4,0,6,8,9,3,7,11,2] [] [] t167029 = true := by
  decide +kernel
def t167028 : CertTree := (.conflictDup 2 4 4 6)
theorem t167028_ok : checkTreeNode 11 72 12 [1,4,11,6,8,9,3,7,0,2] [] [] t167028 = true := by
  decide +kernel
def t167027 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167027_ok : checkTreeNode 11 72 12 [1,4,0,6,8,9,3,7,0,2] [11] [] t167027 = true := by
  decide +kernel
def t167026 : CertTree := (.conflictDup 0 3 8 10)
theorem t167026_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,3,7,11,2] [] [] t167026 = true := by
  decide +kernel
def t167025 : CertTree := (.conflictDup 2 4 5 7)
theorem t167025_ok : checkTreeNode 11 72 12 [1,4,8,6,9,11,3,7,0,2] [] [] t167025 = true := by
  decide +kernel
def t167024 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167024_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,3,7,0,2] [11] [] t167024 = true := by
  decide +kernel
def t167023 : CertTree := (.branch false t195742 [(2,t195743),(8,t195744)])
theorem t167023_ok : checkTreeNode 11 72 12 [1,4,0,6,9,7,3,8,0,2] [] [] t167023 = true := by
  dsimp only [t167023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195742_ok,t195743_ok,t195744_ok]
  decide +kernel
def t167022 : CertTree := (.branch false t195739 [(4,t195740),(8,t195741)])
theorem t167022_ok : checkTreeNode 11 72 12 [1,4,9,6,0,7,3,8,0,2] [] [] t167022 = true := by
  dsimp only [t167022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195739_ok,t195740_ok,t195741_ok]
  decide +kernel
def t167021 : CertTree := (.branch false t195736 [(2,t195737),(7,t195738)])
theorem t167021_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,3,0,9,2] [] [] t167021 = true := by
  dsimp only [t167021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195736_ok,t195737_ok,t195738_ok]
  decide +kernel
def t167020 : CertTree := (.advance 6 8 t195735)
theorem t167020_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,3,9,11,2] [] [] t167020 = true := by
  dsimp only [t167020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195735_ok]
  decide +kernel
def t167019 : CertTree := (.conflictDup 1 3 4 6)
theorem t167019_ok : checkTreeNode 11 72 12 [1,4,11,6,8,7,3,9,0,2] [] [] t167019 = true := by
  decide +kernel
def t167018 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167018_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,3,9,0,2] [11] [] t167018 = true := by
  decide +kernel
def t167017 : CertTree := (.advance 1 3 t195734)
theorem t167017_ok : checkTreeNode 11 72 12 [1,4,8,6,0,7,3,0,9,2] [] [] t167017 = true := by
  dsimp only [t167017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195734_ok]
  decide +kernel
def t167016 : CertTree := (.advance 6 8 t195733)
theorem t167016_ok : checkTreeNode 11 72 12 [1,4,0,6,7,11,3,9,8,2] [] [] t167016 = true := by
  dsimp only [t167016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195733_ok]
  decide +kernel
def t167015 : CertTree := (.conflictDup 2 4 7 9)
theorem t167015_ok : checkTreeNode 11 72 12 [1,4,11,6,7,0,3,9,8,2] [] [] t167015 = true := by
  decide +kernel
def t167014 : CertTree := (.advance 6 8 t195732)
theorem t167014_ok : checkTreeNode 11 72 12 [1,4,0,6,7,0,3,9,8,2] [11] [] t167014 = true := by
  dsimp only [t167014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195732_ok]
  decide +kernel
def t167013 : CertTree := (.conflictDup 4 7 7 9)
theorem t167013_ok : checkTreeNode 11 72 12 [1,4,0,6,7,9,3,11,8,2] [] [] t167013 = true := by
  decide +kernel
def t167012 : CertTree := (.conflictDup 0 3 4 6)
theorem t167012_ok : checkTreeNode 11 72 12 [1,4,11,6,7,9,3,0,8,2] [] [] t167012 = true := by
  decide +kernel
def t167011 : CertTree := (.advance 5 7 t195731)
theorem t167011_ok : checkTreeNode 11 72 12 [1,4,0,6,7,9,3,0,8,2] [11] [] t167011 = true := by
  dsimp only [t167011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195731_ok]
  decide +kernel
def t167010 : CertTree := (.branch false t195727 [(3,t195728),(5,t195729),(7,t195730)])
theorem t167010_ok : checkTreeNode 11 72 12 [1,4,6,0,8,0,3,0,7,2] [] [] t167010 = true := by
  dsimp only [t167010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195727_ok,t195728_ok,t195729_ok,t195730_ok]
  decide +kernel
def t167009 : CertTree := (.branch false t195723 [(4,t195724),(5,t195725),(7,t195726)])
theorem t167009_ok : checkTreeNode 11 72 12 [1,4,6,8,0,0,3,0,7,2] [] [] t167009 = true := by
  dsimp only [t167009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195723_ok,t195724_ok,t195725_ok,t195726_ok]
  decide +kernel
def t167008 : CertTree := (.advance 6 8 t195722)
theorem t167008_ok : checkTreeNode 11 72 12 [1,4,6,8,7,0,3,9,0,2] [] [] t167008 = true := by
  dsimp only [t167008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195722_ok]
  decide +kernel
def t130512 : CertTree := (.advance 6 8 t167051)
theorem t130512_ok : checkTreeNode 11 72 11 [1,4,0,6,0,10,3,8,7,2] [] [] t130512 = true := by
  dsimp only [t130512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167051_ok]
  decide +kernel
def t130511 : CertTree := (.advance 6 8 t167050)
theorem t130511_ok : checkTreeNode 11 72 11 [1,4,0,6,10,0,3,8,7,2] [] [] t130511 = true := by
  dsimp only [t130511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167050_ok]
  decide +kernel
def t130510 : CertTree := (.conflictDup 0 3 7 9)
theorem t130510_ok : checkTreeNode 11 72 11 [1,4,10,6,0,0,3,8,7,2] [] [] t130510 = true := by
  decide +kernel
def t130509 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t130509_ok : checkTreeNode 11 72 11 [1,4,0,6,0,0,3,8,7,2] [10] [] t130509 = true := by
  decide +kernel
def t130508 : CertTree := (.advance 5 7 t167049)
theorem t130508_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,3,10,7,2] [] [] t130508 = true := by
  dsimp only [t130508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167049_ok]
  decide +kernel
def t130507 : CertTree := (.advance 5 7 t167048)
theorem t130507_ok : checkTreeNode 11 72 11 [1,4,0,6,10,8,3,0,7,2] [] [] t130507 = true := by
  dsimp only [t130507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167048_ok]
  decide +kernel
def t130506 : CertTree := (.advance 5 7 t167047)
theorem t130506_ok : checkTreeNode 11 72 11 [1,4,10,6,0,8,3,0,7,2] [] [] t130506 = true := by
  dsimp only [t130506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167047_ok]
  decide +kernel
def t130505 : CertTree := (.advance 5 7 t167046)
theorem t130505_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,3,0,7,2] [10] [] t130505 = true := by
  dsimp only [t130505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167046_ok]
  decide +kernel
def t130504 : CertTree := (.branch false t167043 [(2,t167044),(5,t167045)])
theorem t130504_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,3,10,7,2] [] [] t130504 = true := by
  dsimp only [t130504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167043_ok,t167044_ok,t167045_ok]
  decide +kernel
def t130503 : CertTree := (.branch false t167040 [(2,t167041),(7,t167042)])
theorem t130503_ok : checkTreeNode 11 72 11 [1,4,0,6,8,10,3,0,7,2] [] [] t130503 = true := by
  dsimp only [t130503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167040_ok,t167041_ok,t167042_ok]
  decide +kernel
def t130502 : CertTree := (.conflictDup 1 3 3 5)
theorem t130502_ok : checkTreeNode 11 72 11 [1,4,10,6,8,0,3,0,7,2] [] [] t130502 = true := by
  decide +kernel
def t130501 : CertTree := (.branch false t167036 [(2,t167037),(5,t167038),(7,t167039)])
theorem t130501_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,3,0,7,2] [10] [] t130501 = true := by
  dsimp only [t130501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167036_ok,t167037_ok,t167038_ok,t167039_ok]
  decide +kernel
def t130500 : CertTree := (.conflictDup 0 4 7 10)
theorem t130500_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,3,10,7,2] [] [] t130500 = true := by
  decide +kernel
def t130499 : CertTree := (.conflictDup 0 3 5 7)
theorem t130499_ok : checkTreeNode 11 72 11 [1,4,8,6,0,10,3,0,7,2] [] [] t130499 = true := by
  decide +kernel
def t130498 : CertTree := (.branch false t167033 [(5,t167034),(7,t167035)])
theorem t130498_ok : checkTreeNode 11 72 11 [1,4,8,6,10,0,3,0,7,2] [] [] t130498 = true := by
  dsimp only [t130498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167033_ok,t167034_ok,t167035_ok]
  decide +kernel
def t130497 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t130497_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,3,0,7,2] [10] [] t130497 = true := by
  decide +kernel
def t130496 : CertTree := (.advance 5 7 t167032)
theorem t130496_ok : checkTreeNode 11 72 11 [1,4,0,6,9,8,3,7,0,2] [] [] t130496 = true := by
  dsimp only [t130496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167032_ok]
  decide +kernel
def t130495 : CertTree := (.advance 5 7 t167031)
theorem t130495_ok : checkTreeNode 11 72 11 [1,4,9,6,0,8,3,7,0,2] [] [] t130495 = true := by
  dsimp only [t130495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167031_ok]
  decide +kernel
def t130494 : CertTree := (.advance 8 10 t167030)
theorem t130494_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,3,7,9,2] [] [] t130494 = true := by
  dsimp only [t130494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167030_ok]
  decide +kernel
def t130493 : CertTree := (.branch false t167027 [(2,t167028),(8,t167029)])
theorem t130493_ok : checkTreeNode 11 72 11 [1,4,0,6,8,9,3,7,0,2] [] [] t130493 = true := by
  dsimp only [t130493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167027_ok,t167028_ok,t167029_ok]
  decide +kernel
def t130492 : CertTree := (.branch false t167024 [(5,t167025),(8,t167026)])
theorem t130492_ok : checkTreeNode 11 72 11 [1,4,8,6,9,0,3,7,0,2] [] [] t130492 = true := by
  dsimp only [t130492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167024_ok,t167025_ok,t167026_ok]
  decide +kernel
def t130491 : CertTree := (.advance 6 8 t167023)
theorem t130491_ok : checkTreeNode 11 72 11 [1,4,0,6,9,7,3,8,0,2] [] [] t130491 = true := by
  dsimp only [t130491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167023_ok]
  decide +kernel
def t130490 : CertTree := (.advance 6 8 t167022)
theorem t130490_ok : checkTreeNode 11 72 11 [1,4,9,6,0,7,3,8,0,2] [] [] t130490 = true := by
  dsimp only [t130490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167022_ok]
  decide +kernel
def t130489 : CertTree := (.advance 8 10 t167021)
theorem t130489_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,3,0,9,2] [] [] t130489 = true := by
  dsimp only [t130489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167021_ok]
  decide +kernel
def t130488 : CertTree := (.branch false t167018 [(2,t167019),(8,t167020)])
theorem t130488_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,3,9,0,2] [] [] t130488 = true := by
  dsimp only [t130488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167018_ok,t167019_ok,t167020_ok]
  decide +kernel
def t130487 : CertTree := (.advance 8 10 t167017)
theorem t130487_ok : checkTreeNode 11 72 11 [1,4,8,6,0,7,3,0,9,2] [] [] t130487 = true := by
  dsimp only [t130487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167017_ok]
  decide +kernel
def t130486 : CertTree := (.branch false t167014 [(2,t167015),(5,t167016)])
theorem t130486_ok : checkTreeNode 11 72 11 [1,4,0,6,7,0,3,9,8,2] [] [] t130486 = true := by
  dsimp only [t130486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167014_ok,t167015_ok,t167016_ok]
  decide +kernel
def t130485 : CertTree := (.branch false t167011 [(2,t167012),(7,t167013)])
theorem t130485_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,3,0,8,2] [] [] t130485 = true := by
  dsimp only [t130485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167011_ok,t167012_ok,t167013_ok]
  decide +kernel
def t130484 : CertTree := (.conflictDup 5 7 8 10)
theorem t130484_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,3,8,10,2] [] [] t130484 = true := by
  decide +kernel
def t130483 : CertTree := (.conflictDup 1 4 5 8)
theorem t130483_ok : checkTreeNode 11 72 11 [1,4,10,6,7,9,3,8,0,2] [] [] t130483 = true := by
  decide +kernel
def t130482 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t130482_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,3,8,0,2] [10] [] t130482 = true := by
  decide +kernel
def t130481 : CertTree := (.conflictDup 6 8 8 10)
theorem t130481_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,3,9,10,2] [] [] t130481 = true := by
  decide +kernel
def t130480 : CertTree := (.conflictDup 1 4 5 8)
theorem t130480_ok : checkTreeNode 11 72 11 [1,4,10,6,7,8,3,9,0,2] [] [] t130480 = true := by
  decide +kernel
def t130479 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t130479_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,3,9,0,2] [10] [] t130479 = true := by
  decide +kernel
def t130478 : CertTree := (.advance 0 3 t167010)
theorem t130478_ok : checkTreeNode 11 72 11 [1,4,6,0,8,0,3,0,7,2] [] [] t130478 = true := by
  dsimp only [t130478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167010_ok]
  decide +kernel
def t130477 : CertTree := (.advance 0 3 t167009)
theorem t130477_ok : checkTreeNode 11 72 11 [1,4,6,8,0,0,3,0,7,2] [] [] t130477 = true := by
  dsimp only [t130477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167009_ok]
  decide +kernel
def t130476 : CertTree := (.advance 0 3 t167008)
theorem t130476_ok : checkTreeNode 11 72 11 [1,4,6,8,7,0,3,9,0,2] [] [] t130476 = true := by
  dsimp only [t130476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167008_ok]
  decide +kernel
def t90891 : CertTree := (.branch false t130509 [(2,t130510),(4,t130511),(5,t130512)])
theorem t90891_ok : checkTreeNode 11 72 10 [1,4,0,6,0,0,3,8,7,2] [] [] t90891 = true := by
  dsimp only [t90891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130509_ok,t130510_ok,t130511_ok,t130512_ok]
  decide +kernel
def t90890 : CertTree := (.branch false t130505 [(2,t130506),(4,t130507),(7,t130508)])
theorem t90890_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,3,0,7,2] [] [] t90890 = true := by
  dsimp only [t90890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130505_ok,t130506_ok,t130507_ok,t130508_ok]
  decide +kernel
def t90889 : CertTree := (.branch false t130501 [(2,t130502),(5,t130503),(7,t130504)])
theorem t90889_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,3,0,7,2] [] [] t90889 = true := by
  dsimp only [t90889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130501_ok,t130502_ok,t130503_ok,t130504_ok]
  decide +kernel
def t90888 : CertTree := (.branch false t130497 [(4,t130498),(5,t130499),(7,t130500)])
theorem t90888_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,3,0,7,2] [] [] t90888 = true := by
  dsimp only [t90888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130497_ok,t130498_ok,t130499_ok,t130500_ok]
  decide +kernel
def t90887 : CertTree := (.conflictDup 5 7 8 10)
theorem t90887_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,3,7,9,2] [] [] t90887 = true := by
  decide +kernel
def t90886 : CertTree := (.advance 6 8 t130496)
theorem t90886_ok : checkTreeNode 11 72 10 [1,4,0,6,9,8,3,7,0,2] [] [] t90886 = true := by
  dsimp only [t90886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130496_ok]
  decide +kernel
def t90885 : CertTree := (.advance 6 8 t130495)
theorem t90885_ok : checkTreeNode 11 72 10 [1,4,9,6,0,8,3,7,0,2] [] [] t90885 = true := by
  dsimp only [t90885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130495_ok]
  decide +kernel
def t90884 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t90884_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,3,7,0,2] [9] [] t90884 = true := by
  decide +kernel
def t90883 : CertTree := (.advance 6 8 t130494)
theorem t90883_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,3,7,9,2] [] [] t90883 = true := by
  dsimp only [t90883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130494_ok]
  decide +kernel
def t90882 : CertTree := (.advance 6 8 t130493)
theorem t90882_ok : checkTreeNode 11 72 10 [1,4,0,6,8,9,3,7,0,2] [] [] t90882 = true := by
  dsimp only [t90882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130493_ok]
  decide +kernel
def t90881 : CertTree := (.conflictDup 0 3 3 5)
theorem t90881_ok : checkTreeNode 11 72 10 [1,4,9,6,8,0,3,7,0,2] [] [] t90881 = true := by
  decide +kernel
def t90880 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t90880_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,3,7,0,2] [9] [] t90880 = true := by
  decide +kernel
def t90879 : CertTree := (.conflictDup 1 4 7 10)
theorem t90879_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,3,7,9,2] [] [] t90879 = true := by
  decide +kernel
def t90878 : CertTree := (.conflictDup 0 4 5 8)
theorem t90878_ok : checkTreeNode 11 72 10 [1,4,8,6,0,9,3,7,0,2] [] [] t90878 = true := by
  decide +kernel
def t90877 : CertTree := (.advance 6 8 t130492)
theorem t90877_ok : checkTreeNode 11 72 10 [1,4,8,6,9,0,3,7,0,2] [] [] t90877 = true := by
  dsimp only [t90877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130492_ok]
  decide +kernel
def t90876 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t90876_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,3,7,0,2] [9] [] t90876 = true := by
  decide +kernel
def t90875 : CertTree := (.conflictDup 6 8 8 10)
theorem t90875_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,3,8,9,2] [] [] t90875 = true := by
  decide +kernel
def t90874 : CertTree := (.advance 5 7 t130491)
theorem t90874_ok : checkTreeNode 11 72 10 [1,4,0,6,9,7,3,8,0,2] [] [] t90874 = true := by
  dsimp only [t90874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130491_ok]
  decide +kernel
def t90873 : CertTree := (.advance 5 7 t130490)
theorem t90873_ok : checkTreeNode 11 72 10 [1,4,9,6,0,7,3,8,0,2] [] [] t90873 = true := by
  dsimp only [t90873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130490_ok]
  decide +kernel
def t90872 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t90872_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,3,8,0,2] [9] [] t90872 = true := by
  decide +kernel
def t90871 : CertTree := (.advance 5 7 t130489)
theorem t90871_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,3,0,9,2] [] [] t90871 = true := by
  dsimp only [t90871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130489_ok]
  decide +kernel
def t90870 : CertTree := (.advance 5 7 t130488)
theorem t90870_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,3,9,0,2] [] [] t90870 = true := by
  dsimp only [t90870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130488_ok]
  decide +kernel
def t90869 : CertTree := (.conflictDup 2 4 4 6)
theorem t90869_ok : checkTreeNode 11 72 10 [1,4,9,6,8,7,3,0,0,2] [] [] t90869 = true := by
  decide +kernel
def t90868 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t90868_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,3,0,0,2] [9] [] t90868 = true := by
  decide +kernel
def t90867 : CertTree := (.advance 5 7 t130487)
theorem t90867_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,3,0,9,2] [] [] t90867 = true := by
  dsimp only [t90867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130487_ok]
  decide +kernel
def t90866 : CertTree := (.conflictDup 1 3 6 8)
theorem t90866_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,3,9,0,2] [] [] t90866 = true := by
  decide +kernel
def t90865 : CertTree := (.conflictDup 0 4 4 7)
theorem t90865_ok : checkTreeNode 11 72 10 [1,4,8,6,9,7,3,0,0,2] [] [] t90865 = true := by
  decide +kernel
def t90864 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t90864_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,3,0,0,2] [9] [] t90864 = true := by
  decide +kernel
def t90863 : CertTree := (.advance 8 10 t130486)
theorem t90863_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,3,9,8,2] [] [] t90863 = true := by
  dsimp only [t90863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130486_ok]
  decide +kernel
def t90862 : CertTree := (.advance 8 10 t130485)
theorem t90862_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,3,0,8,2] [] [] t90862 = true := by
  dsimp only [t90862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130485_ok]
  decide +kernel
def t90861 : CertTree := (.conflictDup 1 3 3 5)
theorem t90861_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,3,0,8,2] [] [] t90861 = true := by
  decide +kernel
def t90860 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t90860_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,3,0,8,2] [9] [] t90860 = true := by
  decide +kernel
def t90859 : CertTree := (.conflictDup 6 8 8 10)
theorem t90859_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,3,8,9,2] [] [] t90859 = true := by
  decide +kernel
def t90858 : CertTree := (.branch false t130482 [(2,t130483),(8,t130484)])
theorem t90858_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,3,8,0,2] [] [] t90858 = true := by
  dsimp only [t90858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130482_ok,t130483_ok,t130484_ok]
  decide +kernel
def t90857 : CertTree := (.conflictDup 1 3 3 5)
theorem t90857_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,3,8,0,2] [] [] t90857 = true := by
  decide +kernel
def t90856 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t90856_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,3,8,0,2] [9] [] t90856 = true := by
  decide +kernel
def t90855 : CertTree := (.conflictDup 5 7 8 10)
theorem t90855_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,3,0,9,2] [] [] t90855 = true := by
  decide +kernel
def t90854 : CertTree := (.branch false t130479 [(2,t130480),(8,t130481)])
theorem t90854_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,3,9,0,2] [] [] t90854 = true := by
  dsimp only [t90854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130479_ok,t130480_ok,t130481_ok]
  decide +kernel
def t90853 : CertTree := (.conflictDup 2 4 4 6)
theorem t90853_ok : checkTreeNode 11 72 10 [1,4,9,6,7,8,3,0,0,2] [] [] t90853 = true := by
  decide +kernel
def t90852 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t90852_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,3,0,0,2] [9] [] t90852 = true := by
  decide +kernel
def t90851 : CertTree := (.advance 1 3 t130478)
theorem t90851_ok : checkTreeNode 11 72 10 [1,4,6,0,8,0,3,0,7,2] [] [] t90851 = true := by
  dsimp only [t90851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130478_ok]
  decide +kernel
def t90850 : CertTree := (.advance 1 3 t130477)
theorem t90850_ok : checkTreeNode 11 72 10 [1,4,6,8,0,0,3,0,7,2] [] [] t90850 = true := by
  dsimp only [t90850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130477_ok]
  decide +kernel
def t90849 : CertTree := (.conflictDup 0 3 8 10)
theorem t90849_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,3,0,9,2] [] [] t90849 = true := by
  decide +kernel
def t90848 : CertTree := (.advance 1 3 t130476)
theorem t90848_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,3,9,0,2] [] [] t90848 = true := by
  dsimp only [t90848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130476_ok]
  decide +kernel
def t90847 : CertTree := (.conflictDup 0 4 4 7)
theorem t90847_ok : checkTreeNode 11 72 10 [1,4,6,8,7,9,3,0,0,2] [] [] t90847 = true := by
  decide +kernel
def t90846 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t90846_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,3,0,0,2] [9] [] t90846 = true := by
  decide +kernel
def t54839 : CertTree := (.advance 8 10 t90891)
theorem t54839_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,3,8,7,2] [] [] t54839 = true := by
  dsimp only [t54839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90891_ok]
  decide +kernel
def t54838 : CertTree := (.advance 8 10 t90890)
theorem t54838_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,3,0,7,2] [] [] t54838 = true := by
  dsimp only [t54838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90890_ok]
  decide +kernel
def t54837 : CertTree := (.advance 8 10 t90889)
theorem t54837_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,3,0,7,2] [] [] t54837 = true := by
  dsimp only [t54837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90889_ok]
  decide +kernel
def t54836 : CertTree := (.advance 8 10 t90888)
theorem t54836_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,3,0,7,2] [] [] t54836 = true := by
  dsimp only [t54836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90888_ok]
  decide +kernel
def t54835 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t54835_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,3,0,7,2] [8] [] t54835 = true := by
  decide +kernel
def t54834 : CertTree := (.conflictDup 6 8 8 10)
theorem t54834_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,3,7,8,2] [] [] t54834 = true := by
  decide +kernel
def t54833 : CertTree := (.branch false t90884 [(2,t90885),(4,t90886),(8,t90887)])
theorem t54833_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,3,7,0,2] [] [] t54833 = true := by
  dsimp only [t54833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90884_ok,t90885_ok,t90886_ok,t90887_ok]
  decide +kernel
def t54832 : CertTree := (.branch false t90880 [(2,t90881),(5,t90882),(8,t90883)])
theorem t54832_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,3,7,0,2] [] [] t54832 = true := by
  dsimp only [t54832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90880_ok,t90881_ok,t90882_ok,t90883_ok]
  decide +kernel
def t54831 : CertTree := (.branch false t90876 [(4,t90877),(5,t90878),(8,t90879)])
theorem t54831_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,3,7,0,2] [] [] t54831 = true := by
  dsimp only [t54831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90876_ok,t90877_ok,t90878_ok,t90879_ok]
  decide +kernel
def t54830 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t54830_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,3,7,0,2] [8] [] t54830 = true := by
  decide +kernel
def t54829 : CertTree := (.conflictDup 5 7 8 10)
theorem t54829_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,3,0,8,2] [] [] t54829 = true := by
  decide +kernel
def t54828 : CertTree := (.branch false t90872 [(2,t90873),(4,t90874),(8,t90875)])
theorem t54828_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,3,8,0,2] [] [] t54828 = true := by
  dsimp only [t54828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90872_ok,t90873_ok,t90874_ok,t90875_ok]
  decide +kernel
def t54827 : CertTree := (.branch false t90868 [(2,t90869),(7,t90870),(8,t90871)])
theorem t54827_ok : checkTreeNode 11 72 9 [1,4,0,6,8,7,3,0,0,2] [] [] t54827 = true := by
  dsimp only [t54827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90868_ok,t90869_ok,t90870_ok,t90871_ok]
  decide +kernel
def t54826 : CertTree := (.branch false t90864 [(4,t90865),(7,t90866),(8,t90867)])
theorem t54826_ok : checkTreeNode 11 72 9 [1,4,8,6,0,7,3,0,0,2] [] [] t54826 = true := by
  dsimp only [t54826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90864_ok,t90865_ok,t90866_ok,t90867_ok]
  decide +kernel
def t54825 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t54825_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,3,0,0,2] [8] [] t54825 = true := by
  decide +kernel
def t54824 : CertTree := (.branch false t90860 [(2,t90861),(5,t90862),(7,t90863)])
theorem t54824_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,3,0,8,2] [] [] t54824 = true := by
  dsimp only [t54824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90860_ok,t90861_ok,t90862_ok,t90863_ok]
  decide +kernel
def t54823 : CertTree := (.branch false t90856 [(2,t90857),(5,t90858),(8,t90859)])
theorem t54823_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,3,8,0,2] [] [] t54823 = true := by
  dsimp only [t54823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90856_ok,t90857_ok,t90858_ok,t90859_ok]
  decide +kernel
def t54822 : CertTree := (.branch false t90852 [(2,t90853),(7,t90854),(8,t90855)])
theorem t54822_ok : checkTreeNode 11 72 9 [1,4,0,6,7,8,3,0,0,2] [] [] t54822 = true := by
  dsimp only [t54822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90852_ok,t90853_ok,t90854_ok,t90855_ok]
  decide +kernel
def t54821 : CertTree := (.conflictDup 0 3 3 5)
theorem t54821_ok : checkTreeNode 11 72 9 [1,4,8,6,7,0,3,0,0,2] [] [] t54821 = true := by
  decide +kernel
def t54820 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t54820_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,3,0,0,2] [8] [] t54820 = true := by
  decide +kernel
def t54819 : CertTree := (.conflictDup 0 3 6 8)
theorem t54819_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,3,8,7,2] [] [] t54819 = true := by
  decide +kernel
def t54818 : CertTree := (.conflictDup 0 3 5 7)
theorem t54818_ok : checkTreeNode 11 72 9 [1,4,6,0,0,8,3,0,7,2] [] [] t54818 = true := by
  decide +kernel
def t54817 : CertTree := (.advance 8 10 t90851)
theorem t54817_ok : checkTreeNode 11 72 9 [1,4,6,0,8,0,3,0,7,2] [] [] t54817 = true := by
  dsimp only [t54817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90851_ok]
  decide +kernel
def t54816 : CertTree := (.advance 8 10 t90850)
theorem t54816_ok : checkTreeNode 11 72 9 [1,4,6,8,0,0,3,0,7,2] [] [] t54816 = true := by
  dsimp only [t54816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90850_ok]
  decide +kernel
def t54815 : CertTree := (.dual 10000 [(294,p 0x54a41c79e58a41852082102),(1471,p 0x2a420e3cf2c420c2104),(588,p 0x52103cd24420c2104),(294,p 0x94206962108),(882,p 0x1a294a)] [])
theorem t54815_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,3,0,7,2] [8] [] t54815 = true := by
  decide +kernel
def t54814 : CertTree := (.conflictDup 1 3 8 10)
theorem t54814_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,3,0,8,2] [] [] t54814 = true := by
  decide +kernel
def t54813 : CertTree := (.conflictDup 0 3 6 8)
theorem t54813_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,3,8,0,2] [] [] t54813 = true := by
  decide +kernel
def t54812 : CertTree := (.conflictDup 0 3 5 7)
theorem t54812_ok : checkTreeNode 11 72 9 [1,4,6,0,7,8,3,0,0,2] [] [] t54812 = true := by
  decide +kernel
def t54811 : CertTree := (.branch false t90846 [(5,t90847),(7,t90848),(8,t90849)])
theorem t54811_ok : checkTreeNode 11 72 9 [1,4,6,8,7,0,3,0,0,2] [] [] t54811 = true := by
  dsimp only [t54811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90846_ok,t90847_ok,t90848_ok,t90849_ok]
  decide +kernel
def t54810 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t54810_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,3,0,0,2] [8] [] t54810 = true := by
  decide +kernel
def t28227 : CertTree := (.branch false t54835 [(2,t54836),(4,t54837),(5,t54838),(7,t54839)])
theorem t28227_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,3,0,7,2] [] [] t28227 = true := by
  dsimp only [t28227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54835_ok,t54836_ok,t54837_ok,t54838_ok,t54839_ok]
  decide +kernel
def t28226 : CertTree := (.branch false t54830 [(2,t54831),(4,t54832),(5,t54833),(8,t54834)])
theorem t28226_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,3,7,0,2] [] [] t28226 = true := by
  dsimp only [t28226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54830_ok,t54831_ok,t54832_ok,t54833_ok,t54834_ok]
  decide +kernel
def t28225 : CertTree := (.branch false t54825 [(2,t54826),(4,t54827),(7,t54828),(8,t54829)])
theorem t28225_ok : checkTreeNode 11 72 8 [1,4,0,6,0,7,3,0,0,2] [] [] t28225 = true := by
  dsimp only [t28225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54825_ok,t54826_ok,t54827_ok,t54828_ok,t54829_ok]
  decide +kernel
def t28224 : CertTree := (.branch false t54820 [(2,t54821),(5,t54822),(7,t54823),(8,t54824)])
theorem t28224_ok : checkTreeNode 11 72 8 [1,4,0,6,7,0,3,0,0,2] [] [] t28224 = true := by
  dsimp only [t28224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54820_ok,t54821_ok,t54822_ok,t54823_ok,t54824_ok]
  decide +kernel
def t28223 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t28223_ok : checkTreeNode 11 72 8 [1,4,7,6,0,0,3,0,0,2] [] [] t28223 = true := by
  decide +kernel
def t28222 : CertTree := (.dual 10003 [(714,p 0x1554a41c89e39482c418820c2),(715,p 0x1554a41c89e31482c418820c2),(714,p 0x29291a294a)] [])
theorem t28222_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,3,0,0,2] [7] [] t28222 = true := by
  decide +kernel
def t28221 : CertTree := (.branch false t54815 [(3,t54816),(4,t54817),(5,t54818),(7,t54819)])
theorem t28221_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,3,0,7,2] [] [] t28221 = true := by
  dsimp only [t28221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54815_ok,t54816_ok,t54817_ok,t54818_ok,t54819_ok]
  decide +kernel
def t28220 : CertTree := (.conflictDup 1 3 6 8)
theorem t28220_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,3,7,0,2] [] [] t28220 = true := by
  decide +kernel
def t28219 : CertTree := (.conflictDup 1 3 5 7)
theorem t28219_ok : checkTreeNode 11 72 8 [1,4,6,0,0,7,3,0,0,2] [] [] t28219 = true := by
  decide +kernel
def t28218 : CertTree := (.branch false t54810 [(3,t54811),(5,t54812),(7,t54813),(8,t54814)])
theorem t28218_ok : checkTreeNode 11 72 8 [1,4,6,0,7,0,3,0,0,2] [] [] t28218 = true := by
  dsimp only [t28218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54810_ok,t54811_ok,t54812_ok,t54813_ok,t54814_ok]
  decide +kernel
def t28217 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t28217_ok : checkTreeNode 11 72 8 [1,4,6,7,0,0,3,0,0,2] [] [] t28217 = true := by
  decide +kernel
def t28216 : CertTree := (.dual 16 [(2,p 0xaaa520e44f2c520c2904),(1,p 0xaa2420e3cf24420c2104),(1,p 0xa4a47962108)] [])
theorem t28216_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,3,0,0,2] [7] [] t28216 = true := by
  decide +kernel
def t11734 : CertTree := (.branch false t28222 [(2,t28223),(4,t28224),(5,t28225),(7,t28226),(8,t28227)])
theorem t11734_ok : checkTreeNode 11 72 7 [1,4,0,6,0,0,3,0,0,2] [] [] t11734 = true := by
  dsimp only [t11734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28222_ok,t28223_ok,t28224_ok,t28225_ok,t28226_ok,t28227_ok]
  decide +kernel
def t11733 : CertTree := (.branch false t28216 [(3,t28217),(4,t28218),(5,t28219),(7,t28220),(8,t28221)])
theorem t11733_ok : checkTreeNode 11 72 7 [1,4,6,0,0,0,3,0,0,2] [] [] t11733 = true := by
  dsimp only [t11733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28216_ok,t28217_ok,t28218_ok,t28219_ok,t28220_ok,t28221_ok]
  decide +kernel
end Pure11L72
