import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222375 : CertTree := (.conflictDup 2 4 8 10)
theorem t222375_ok : checkTreeNode 11 72 15 [1,3,5,11,10,12,6,7,14,2] [] [] t222375 = true := by
  decide +kernel
def t222374 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t222374_ok : checkTreeNode 11 72 15 [1,3,5,11,10,12,6,7,0,2] [14] [] t222374 = true := by
  decide +kernel
def t222373 : CertTree := (.conflictDup 4 6 7 10)
theorem t222373_ok : checkTreeNode 11 72 15 [1,3,5,10,12,11,6,7,14,2] [] [] t222373 = true := by
  decide +kernel
def t222372 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t222372_ok : checkTreeNode 11 72 15 [1,3,5,10,12,11,6,7,0,2] [14] [] t222372 = true := by
  decide +kernel
def t222371 : CertTree := (.conflictDup 2 4 8 10)
theorem t222371_ok : checkTreeNode 11 72 15 [1,3,5,11,10,7,6,12,14,2] [] [] t222371 = true := by
  decide +kernel
def t222370 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t222370_ok : checkTreeNode 11 72 15 [1,3,5,11,10,7,6,12,0,2] [14] [] t222370 = true := by
  decide +kernel
def t222369 : CertTree := (.conflictDup 0 4 7 10)
theorem t222369_ok : checkTreeNode 11 72 15 [1,3,5,14,7,12,6,10,11,2] [] [] t222369 = true := by
  decide +kernel
def t222368 : CertTree := (.dual 1 [] [])
theorem t222368_ok : checkTreeNode 11 72 15 [1,3,5,0,7,12,6,10,11,2] [14] [] t222368 = true := by
  decide +kernel
def t222367 : CertTree := (.conflictDup 4 6 8 10)
theorem t222367_ok : checkTreeNode 11 72 15 [1,3,5,12,10,6,7,11,14,2] [] [] t222367 = true := by
  decide +kernel
def t222366 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t222366_ok : checkTreeNode 11 72 15 [1,3,5,12,10,6,7,11,0,2] [14] [] t222366 = true := by
  decide +kernel
def t222365 : CertTree := (.conflictDup 3 5 7 10)
theorem t222365_ok : checkTreeNode 11 72 15 [1,3,5,14,6,10,12,7,11,2] [] [] t222365 = true := by
  decide +kernel
def t222364 : CertTree := (.dual 1 [] [])
theorem t222364_ok : checkTreeNode 11 72 15 [1,3,5,0,6,10,12,7,11,2] [14] [] t222364 = true := by
  decide +kernel
def t222363 : CertTree := (.conflictDup 0 4 7 10)
theorem t222363_ok : checkTreeNode 11 72 15 [1,3,5,14,6,12,7,10,11,2] [] [] t222363 = true := by
  decide +kernel
def t222362 : CertTree := (.dual 1 [] [])
theorem t222362_ok : checkTreeNode 11 72 15 [1,3,5,0,6,12,7,10,11,2] [14] [] t222362 = true := by
  decide +kernel
def t212199 : CertTree := (.branch false t222374 [(8,t222375)])
theorem t212199_ok : checkTreeNode 11 72 14 [1,3,5,11,10,12,6,7,0,2] [] [] t212199 = true := by
  dsimp only [t212199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222374_ok,t222375_ok]
  decide +kernel
def t212198 : CertTree := (.branch false t222372 [(8,t222373)])
theorem t212198_ok : checkTreeNode 11 72 14 [1,3,5,10,12,11,6,7,0,2] [] [] t212198 = true := by
  dsimp only [t212198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222372_ok,t222373_ok]
  decide +kernel
def t212197 : CertTree := (.branch false t222370 [(8,t222371)])
theorem t212197_ok : checkTreeNode 11 72 14 [1,3,5,11,10,7,6,12,0,2] [] [] t212197 = true := by
  dsimp only [t212197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222370_ok,t222371_ok]
  decide +kernel
def t212196 : CertTree := (.branch false t222368 [(3,t222369)])
theorem t212196_ok : checkTreeNode 11 72 14 [1,3,5,0,7,12,6,10,11,2] [] [] t212196 = true := by
  dsimp only [t212196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222368_ok,t222369_ok]
  decide +kernel
def t212195 : CertTree := (.conflictDup 1 4 7 10)
theorem t212195_ok : checkTreeNode 11 72 14 [1,3,5,13,10,6,11,7,12,2] [] [] t212195 = true := by
  decide +kernel
def t212194 : CertTree := (.dual 3 [(1,p 0x24420c2104)] [])
theorem t212194_ok : checkTreeNode 11 72 14 [1,3,5,0,10,6,11,7,12,2] [13] [] t212194 = true := by
  decide +kernel
def t212193 : CertTree := (.branch false t222366 [(8,t222367)])
theorem t212193_ok : checkTreeNode 11 72 14 [1,3,5,12,10,6,7,11,0,2] [] [] t212193 = true := by
  dsimp only [t212193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222366_ok,t222367_ok]
  decide +kernel
def t212192 : CertTree := (.branch false t222364 [(3,t222365)])
theorem t212192_ok : checkTreeNode 11 72 14 [1,3,5,0,6,10,12,7,11,2] [] [] t212192 = true := by
  dsimp only [t212192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222364_ok,t222365_ok]
  decide +kernel
def t212191 : CertTree := (.branch false t222362 [(3,t222363)])
theorem t212191_ok : checkTreeNode 11 72 14 [1,3,5,0,6,12,7,10,11,2] [] [] t212191 = true := by
  dsimp only [t212191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222362_ok,t222363_ok]
  decide +kernel
def t192227 : CertTree := (.conflictDup 4 6 7 10)
theorem t192227_ok : checkTreeNode 11 72 13 [1,3,5,0,11,10,6,7,12,2] [] [] t192227 = true := by
  decide +kernel
def t192226 : CertTree := (.conflictDup 3 5 5 8)
theorem t192226_ok : checkTreeNode 11 72 13 [1,3,5,12,11,10,6,7,0,2] [] [] t192226 = true := by
  decide +kernel
def t192225 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192225_ok : checkTreeNode 11 72 13 [1,3,5,0,11,10,6,7,0,2] [12] [] t192225 = true := by
  decide +kernel
def t192224 : CertTree := (.conflictDup 4 6 7 10)
theorem t192224_ok : checkTreeNode 11 72 13 [1,3,5,0,10,11,6,7,12,2] [] [] t192224 = true := by
  decide +kernel
def t192223 : CertTree := (.conflictDup 2 4 5 7)
theorem t192223_ok : checkTreeNode 11 72 13 [1,3,5,12,10,11,6,7,0,2] [] [] t192223 = true := by
  decide +kernel
def t192222 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192222_ok : checkTreeNode 11 72 13 [1,3,5,0,10,11,6,7,0,2] [12] [] t192222 = true := by
  decide +kernel
def t192221 : CertTree := (.conflictDup 3 5 7 10)
theorem t192221_ok : checkTreeNode 11 72 13 [1,3,5,11,10,0,6,7,12,2] [] [] t192221 = true := by
  decide +kernel
def t192220 : CertTree := (.advance 6 8 t212199)
theorem t192220_ok : checkTreeNode 11 72 13 [1,3,5,11,10,12,6,7,0,2] [] [] t192220 = true := by
  dsimp only [t192220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212199_ok]
  decide +kernel
def t192219 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192219_ok : checkTreeNode 11 72 13 [1,3,5,11,10,0,6,7,0,2] [12] [] t192219 = true := by
  decide +kernel
def t192218 : CertTree := (.conflictDup 0 4 7 9)
theorem t192218_ok : checkTreeNode 11 72 13 [1,3,5,10,0,11,6,7,12,2] [] [] t192218 = true := by
  decide +kernel
def t192217 : CertTree := (.advance 6 8 t212198)
theorem t192217_ok : checkTreeNode 11 72 13 [1,3,5,10,12,11,6,7,0,2] [] [] t192217 = true := by
  dsimp only [t192217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212198_ok]
  decide +kernel
def t192216 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t192216_ok : checkTreeNode 11 72 13 [1,3,5,10,0,11,6,7,0,2] [12] [] t192216 = true := by
  decide +kernel
def t192215 : CertTree := (.conflictDup 3 5 7 10)
theorem t192215_ok : checkTreeNode 11 72 13 [1,3,5,10,11,0,6,7,12,2] [] [] t192215 = true := by
  decide +kernel
def t192214 : CertTree := (.conflictDup 1 4 5 7)
theorem t192214_ok : checkTreeNode 11 72 13 [1,3,5,10,11,12,6,7,0,2] [] [] t192214 = true := by
  decide +kernel
def t192213 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192213_ok : checkTreeNode 11 72 13 [1,3,5,10,11,0,6,7,0,2] [12] [] t192213 = true := by
  decide +kernel
def t192212 : CertTree := (.conflictDup 4 7 7 10)
theorem t192212_ok : checkTreeNode 11 72 13 [1,3,5,0,11,7,6,10,12,2] [] [] t192212 = true := by
  decide +kernel
def t192211 : CertTree := (.conflictDup 3 5 5 8)
theorem t192211_ok : checkTreeNode 11 72 13 [1,3,5,12,11,7,6,10,0,2] [] [] t192211 = true := by
  decide +kernel
def t192210 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192210_ok : checkTreeNode 11 72 13 [1,3,5,0,11,7,6,10,0,2] [12] [] t192210 = true := by
  decide +kernel
def t192209 : CertTree := (.dual 4 [(1,p 0x22420e),(2,p 0x4210)] [])
theorem t192209_ok : checkTreeNode 11 72 13 [1,3,5,11,10,7,6,0,12,2] [] [] t192209 = true := by
  decide +kernel
def t192208 : CertTree := (.advance 5 7 t212197)
theorem t192208_ok : checkTreeNode 11 72 13 [1,3,5,11,10,7,6,12,0,2] [] [] t192208 = true := by
  dsimp only [t192208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212197_ok]
  decide +kernel
def t192207 : CertTree := (.dual 2 [(2,p 0x4210)] [])
theorem t192207_ok : checkTreeNode 11 72 13 [1,3,5,11,10,7,6,0,0,2] [12] [] t192207 = true := by
  decide +kernel
def t192206 : CertTree := (.advance 8 10 t212196)
theorem t192206_ok : checkTreeNode 11 72 13 [1,3,5,0,7,12,6,10,11,2] [] [] t192206 = true := by
  dsimp only [t192206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212196_ok]
  decide +kernel
def t192205 : CertTree := (.conflictDup 0 4 7 9)
theorem t192205_ok : checkTreeNode 11 72 13 [1,3,5,12,7,0,6,10,11,2] [] [] t192205 = true := by
  decide +kernel
def t192204 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192204_ok : checkTreeNode 11 72 13 [1,3,5,0,7,0,6,10,11,2] [12] [] t192204 = true := by
  decide +kernel
def t192203 : CertTree := (.conflictDup 4 7 7 10)
theorem t192203_ok : checkTreeNode 11 72 13 [1,3,5,0,7,11,6,10,12,2] [] [] t192203 = true := by
  decide +kernel
def t192202 : CertTree := (.conflictDup 1 5 5 8)
theorem t192202_ok : checkTreeNode 11 72 13 [1,3,5,12,7,11,6,10,0,2] [] [] t192202 = true := by
  decide +kernel
def t192201 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192201_ok : checkTreeNode 11 72 13 [1,3,5,0,7,11,6,10,0,2] [12] [] t192201 = true := by
  decide +kernel
def t192200 : CertTree := (.conflictDup 4 7 7 9)
theorem t192200_ok : checkTreeNode 11 72 13 [1,3,5,0,7,10,6,12,11,2] [] [] t192200 = true := by
  decide +kernel
def t192199 : CertTree := (.conflictDup 2 4 4 6)
theorem t192199_ok : checkTreeNode 11 72 13 [1,3,5,12,7,10,6,0,11,2] [] [] t192199 = true := by
  decide +kernel
def t192198 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t192198_ok : checkTreeNode 11 72 13 [1,3,5,0,7,10,6,0,11,2] [12] [] t192198 = true := by
  decide +kernel
def t192197 : CertTree := (.conflictDup 1 5 7 10)
theorem t192197_ok : checkTreeNode 11 72 13 [1,3,5,10,7,0,6,12,11,2] [] [] t192197 = true := by
  decide +kernel
def t192196 : CertTree := (.conflictDup 1 4 5 7)
theorem t192196_ok : checkTreeNode 11 72 13 [1,3,5,10,7,12,6,0,11,2] [] [] t192196 = true := by
  decide +kernel
def t192195 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192195_ok : checkTreeNode 11 72 13 [1,3,5,10,7,0,6,0,11,2] [12] [] t192195 = true := by
  decide +kernel
def t192194 : CertTree := (.conflictDup 4 6 7 9)
theorem t192194_ok : checkTreeNode 11 72 13 [1,3,5,0,12,6,10,7,11,2] [] [] t192194 = true := by
  decide +kernel
def t192193 : CertTree := (.conflictDup 1 4 7 10)
theorem t192193_ok : checkTreeNode 11 72 13 [1,3,5,12,0,6,10,7,11,2] [] [] t192193 = true := by
  decide +kernel
def t192192 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192192_ok : checkTreeNode 11 72 13 [1,3,5,0,0,6,10,7,11,2] [12] [] t192192 = true := by
  decide +kernel
def t192191 : CertTree := (.conflictDup 5 7 7 9)
theorem t192191_ok : checkTreeNode 11 72 13 [1,3,5,0,10,6,12,7,11,2] [] [] t192191 = true := by
  decide +kernel
def t192190 : CertTree := (.conflictDup 1 4 7 10)
theorem t192190_ok : checkTreeNode 11 72 13 [1,3,5,12,10,6,0,7,11,2] [] [] t192190 = true := by
  decide +kernel
def t192189 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192189_ok : checkTreeNode 11 72 13 [1,3,5,0,10,6,0,7,11,2] [12] [] t192189 = true := by
  decide +kernel
def t192188 : CertTree := (.branch false t212194 [(3,t212195)])
theorem t192188_ok : checkTreeNode 11 72 13 [1,3,5,0,10,6,11,7,12,2] [] [] t192188 = true := by
  dsimp only [t192188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212194_ok,t212195_ok]
  decide +kernel
def t192187 : CertTree := (.conflictDup 2 4 5 7)
theorem t192187_ok : checkTreeNode 11 72 13 [1,3,5,12,10,6,11,7,0,2] [] [] t192187 = true := by
  decide +kernel
def t192186 : CertTree := (.dual 8 [(1,p 0x54a4a058a41842082102),(1,p 0x2929122106),(2,p 0x4a52)] [])
theorem t192186_ok : checkTreeNode 11 72 13 [1,3,5,0,10,6,11,7,0,2] [12] [] t192186 = true := by
  decide +kernel
def t192185 : CertTree := (.conflictDup 3 5 7 10)
theorem t192185_ok : checkTreeNode 11 72 13 [1,3,5,10,11,6,0,7,12,2] [] [] t192185 = true := by
  decide +kernel
def t192184 : CertTree := (.conflictDup 0 4 6 8)
theorem t192184_ok : checkTreeNode 11 72 13 [1,3,5,10,11,6,12,7,0,2] [] [] t192184 = true := by
  decide +kernel
def t192183 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192183_ok : checkTreeNode 11 72 13 [1,3,5,10,11,6,0,7,0,2] [12] [] t192183 = true := by
  decide +kernel
def t192182 : CertTree := (.dual 1 [(1,p 0x294a)] [])
theorem t192182_ok : checkTreeNode 11 72 13 [1,3,5,11,0,6,7,10,12,2] [] [] t192182 = true := by
  decide +kernel
def t192181 : CertTree := (.conflictDup 3 5 5 8)
theorem t192181_ok : checkTreeNode 11 72 13 [1,3,5,11,12,6,7,10,0,2] [] [] t192181 = true := by
  decide +kernel
def t192180 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t192180_ok : checkTreeNode 11 72 13 [1,3,5,11,0,6,7,10,0,2] [12] [] t192180 = true := by
  decide +kernel
def t192179 : CertTree := (.conflictDup 4 7 7 9)
theorem t192179_ok : checkTreeNode 11 72 13 [1,3,5,0,10,6,7,11,12,2] [] [] t192179 = true := by
  decide +kernel
def t192178 : CertTree := (.advance 5 7 t212193)
theorem t192178_ok : checkTreeNode 11 72 13 [1,3,5,12,10,6,7,11,0,2] [] [] t192178 = true := by
  dsimp only [t192178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212193_ok]
  decide +kernel
def t192177 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192177_ok : checkTreeNode 11 72 13 [1,3,5,0,10,6,7,11,0,2] [12] [] t192177 = true := by
  decide +kernel
def t192176 : CertTree := (.conflictDup 4 7 7 10)
theorem t192176_ok : checkTreeNode 11 72 13 [1,3,5,0,7,6,11,10,12,2] [] [] t192176 = true := by
  decide +kernel
def t192175 : CertTree := (.conflictDup 0 4 6 8)
theorem t192175_ok : checkTreeNode 11 72 13 [1,3,5,12,7,6,11,10,0,2] [] [] t192175 = true := by
  decide +kernel
def t192174 : CertTree := (.dual 10 [(1,p 0x54a4a068c41852082902)] [])
theorem t192174_ok : checkTreeNode 11 72 13 [1,3,5,0,7,6,11,10,0,2] [12] [] t192174 = true := by
  decide +kernel
def t192173 : CertTree := (.conflictDup 3 6 7 10)
theorem t192173_ok : checkTreeNode 11 72 13 [1,3,5,11,7,6,0,10,12,2] [] [] t192173 = true := by
  decide +kernel
def t192172 : CertTree := (.conflictDup 3 5 5 7)
theorem t192172_ok : checkTreeNode 11 72 13 [1,3,5,11,7,6,12,10,0,2] [] [] t192172 = true := by
  decide +kernel
def t192171 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192171_ok : checkTreeNode 11 72 13 [1,3,5,11,7,6,0,10,0,2] [12] [] t192171 = true := by
  decide +kernel
def t192170 : CertTree := (.conflictDup 4 7 7 9)
theorem t192170_ok : checkTreeNode 11 72 13 [1,3,5,0,7,6,10,11,12,2] [] [] t192170 = true := by
  decide +kernel
def t192169 : CertTree := (.conflictDup 0 4 6 8)
theorem t192169_ok : checkTreeNode 11 72 13 [1,3,5,12,7,6,10,11,0,2] [] [] t192169 = true := by
  decide +kernel
def t192168 : CertTree := (.dual 10 [(1,p 0x54a4a068c41852082902)] [])
theorem t192168_ok : checkTreeNode 11 72 13 [1,3,5,0,7,6,10,11,0,2] [12] [] t192168 = true := by
  decide +kernel
def t192167 : CertTree := (.conflictDup 4 6 7 9)
theorem t192167_ok : checkTreeNode 11 72 13 [1,3,5,0,6,12,10,7,11,2] [] [] t192167 = true := by
  decide +kernel
def t192166 : CertTree := (.conflictDup 1 4 7 10)
theorem t192166_ok : checkTreeNode 11 72 13 [1,3,5,12,6,0,10,7,11,2] [] [] t192166 = true := by
  decide +kernel
def t192165 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192165_ok : checkTreeNode 11 72 13 [1,3,5,0,6,0,10,7,11,2] [12] [] t192165 = true := by
  decide +kernel
def t192164 : CertTree := (.advance 8 10 t212192)
theorem t192164_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,12,7,11,2] [] [] t192164 = true := by
  dsimp only [t192164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212192_ok]
  decide +kernel
def t192163 : CertTree := (.conflictDup 1 4 7 10)
theorem t192163_ok : checkTreeNode 11 72 13 [1,3,5,12,6,10,0,7,11,2] [] [] t192163 = true := by
  decide +kernel
def t192162 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192162_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,0,7,11,2] [12] [] t192162 = true := by
  decide +kernel
def t192161 : CertTree := (.conflictDup 5 7 7 10)
theorem t192161_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,11,7,12,2] [] [] t192161 = true := by
  decide +kernel
def t192160 : CertTree := (.conflictDup 3 5 6 8)
theorem t192160_ok : checkTreeNode 11 72 13 [1,3,5,12,6,10,11,7,0,2] [] [] t192160 = true := by
  decide +kernel
def t192159 : CertTree := (.dual 10 [(1,p 0x54a4a068c41852082902)] [])
theorem t192159_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,11,7,0,2] [12] [] t192159 = true := by
  decide +kernel
def t192158 : CertTree := (.advance 8 10 t212191)
theorem t192158_ok : checkTreeNode 11 72 13 [1,3,5,0,6,12,7,10,11,2] [] [] t192158 = true := by
  dsimp only [t192158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212191_ok]
  decide +kernel
def t192157 : CertTree := (.conflictDup 2 5 7 10)
theorem t192157_ok : checkTreeNode 11 72 13 [1,3,5,12,6,0,7,10,11,2] [] [] t192157 = true := by
  decide +kernel
def t192156 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192156_ok : checkTreeNode 11 72 13 [1,3,5,0,6,0,7,10,11,2] [12] [] t192156 = true := by
  decide +kernel
def t192155 : CertTree := (.conflictDup 4 7 7 9)
theorem t192155_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,7,12,11,2] [] [] t192155 = true := by
  decide +kernel
def t192154 : CertTree := (.conflictDup 2 4 5 7)
theorem t192154_ok : checkTreeNode 11 72 13 [1,3,5,12,6,10,7,0,11,2] [] [] t192154 = true := by
  decide +kernel
def t192153 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t192153_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,7,0,11,2] [12] [] t192153 = true := by
  decide +kernel
def t192152 : CertTree := (.conflictDup 4 7 7 9)
theorem t192152_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,7,11,12,2] [] [] t192152 = true := by
  decide +kernel
def t192151 : CertTree := (.conflictDup 3 5 6 8)
theorem t192151_ok : checkTreeNode 11 72 13 [1,3,5,12,6,10,7,11,0,2] [] [] t192151 = true := by
  decide +kernel
def t192150 : CertTree := (.dual 10 [(1,p 0x54a4a068c41852082902)] [])
theorem t192150_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,7,11,0,2] [12] [] t192150 = true := by
  decide +kernel
def t192149 : CertTree := (.conflictDup 0 5 7 10)
theorem t192149_ok : checkTreeNode 11 72 13 [1,3,5,10,6,0,7,12,11,2] [] [] t192149 = true := by
  decide +kernel
def t192148 : CertTree := (.conflictDup 0 4 5 7)
theorem t192148_ok : checkTreeNode 11 72 13 [1,3,5,10,6,12,7,0,11,2] [] [] t192148 = true := by
  decide +kernel
def t192147 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192147_ok : checkTreeNode 11 72 13 [1,3,5,10,6,0,7,0,11,2] [12] [] t192147 = true := by
  decide +kernel
def t192146 : CertTree := (.conflictDup 4 7 7 10)
theorem t192146_ok : checkTreeNode 11 72 13 [1,3,5,0,6,7,11,10,12,2] [] [] t192146 = true := by
  decide +kernel
def t192145 : CertTree := (.conflictDup 0 4 6 8)
theorem t192145_ok : checkTreeNode 11 72 13 [1,3,5,12,6,7,11,10,0,2] [] [] t192145 = true := by
  decide +kernel
def t192144 : CertTree := (.dual 10 [(1,p 0x54a4a068c41852082902)] [])
theorem t192144_ok : checkTreeNode 11 72 13 [1,3,5,0,6,7,11,10,0,2] [12] [] t192144 = true := by
  decide +kernel
def t192143 : CertTree := (.conflictDup 3 6 7 10)
theorem t192143_ok : checkTreeNode 11 72 13 [1,3,5,11,6,7,0,10,12,2] [] [] t192143 = true := by
  decide +kernel
def t192142 : CertTree := (.conflictDup 2 5 6 8)
theorem t192142_ok : checkTreeNode 11 72 13 [1,3,5,11,6,7,12,10,0,2] [] [] t192142 = true := by
  decide +kernel
def t192141 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192141_ok : checkTreeNode 11 72 13 [1,3,5,11,6,7,0,10,0,2] [12] [] t192141 = true := by
  decide +kernel
def t192140 : CertTree := (.conflictDup 4 7 7 9)
theorem t192140_ok : checkTreeNode 11 72 13 [1,3,5,0,6,7,10,11,12,2] [] [] t192140 = true := by
  decide +kernel
def t192139 : CertTree := (.conflictDup 0 4 6 8)
theorem t192139_ok : checkTreeNode 11 72 13 [1,3,5,12,6,7,10,11,0,2] [] [] t192139 = true := by
  decide +kernel
def t192138 : CertTree := (.dual 10 [(1,p 0x54a4a068c41852082902)] [])
theorem t192138_ok : checkTreeNode 11 72 13 [1,3,5,0,6,7,10,11,0,2] [12] [] t192138 = true := by
  decide +kernel
def t162962 : CertTree := (.conflictDup 6 8 8 10)
theorem t162962_ok : checkTreeNode 11 72 12 [1,3,5,0,0,10,6,7,11,2] [] [] t162962 = true := by
  decide +kernel
def t162961 : CertTree := (.branch false t192225 [(3,t192226),(8,t192227)])
theorem t162961_ok : checkTreeNode 11 72 12 [1,3,5,0,11,10,6,7,0,2] [] [] t162961 = true := by
  dsimp only [t162961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192225_ok,t192226_ok,t192227_ok]
  decide +kernel
def t162960 : CertTree := (.conflictDup 2 4 5 7)
theorem t162960_ok : checkTreeNode 11 72 12 [1,3,5,11,0,10,6,7,0,2] [] [] t162960 = true := by
  decide +kernel
def t162959 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e25262268a41852082902),(185,p 0x54a4a0524e25262258a41852082902),(617,p 0x54a4a0524e25262258a41842082102),(247,p 0x2a525029272258a41842082102),(185,p 0x2a525029271e58a41842082102),(62,p 0x94a4294a)] [])
theorem t162959_ok : checkTreeNode 11 72 12 [1,3,5,0,0,10,6,7,0,2] [11] [] t162959 = true := by
  decide +kernel
def t162958 : CertTree := (.conflictDup 6 8 8 10)
theorem t162958_ok : checkTreeNode 11 72 12 [1,3,5,0,10,0,6,7,11,2] [] [] t162958 = true := by
  decide +kernel
def t162957 : CertTree := (.branch false t192222 [(3,t192223),(8,t192224)])
theorem t162957_ok : checkTreeNode 11 72 12 [1,3,5,0,10,11,6,7,0,2] [] [] t162957 = true := by
  dsimp only [t162957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192222_ok,t192223_ok,t192224_ok]
  decide +kernel
def t162956 : CertTree := (.branch false t192219 [(5,t192220),(8,t192221)])
theorem t162956_ok : checkTreeNode 11 72 12 [1,3,5,11,10,0,6,7,0,2] [] [] t162956 = true := by
  dsimp only [t162956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192219_ok,t192220_ok,t192221_ok]
  decide +kernel
def t162955 : CertTree := (.dual 10002 [(395,p 0x54a4a0524e54831468a41852082102),(789,p 0x54a4a0524e44631458a41852082102),(132,p 0x15292822318a24420c2104),(263,p 0x1529281a318a24420c2104),(132,p 0x2a52503463142108),(1973,p 0x318c)] [])
theorem t162955_ok : checkTreeNode 11 72 12 [1,3,5,0,10,0,6,7,0,2] [11] [] t162955 = true := by
  decide +kernel
def t162954 : CertTree := (.conflictDup 6 8 8 10)
theorem t162954_ok : checkTreeNode 11 72 12 [1,3,5,10,0,0,6,7,11,2] [] [] t162954 = true := by
  decide +kernel
def t162953 : CertTree := (.branch false t192216 [(4,t192217),(8,t192218)])
theorem t162953_ok : checkTreeNode 11 72 12 [1,3,5,10,0,11,6,7,0,2] [] [] t162953 = true := by
  dsimp only [t162953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192216_ok,t192217_ok,t192218_ok]
  decide +kernel
def t162952 : CertTree := (.branch false t192213 [(5,t192214),(8,t192215)])
theorem t162952_ok : checkTreeNode 11 72 12 [1,3,5,10,11,0,6,7,0,2] [] [] t162952 = true := by
  dsimp only [t162952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192213_ok,t192214_ok,t192215_ok]
  decide +kernel
def t162951 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t162951_ok : checkTreeNode 11 72 12 [1,3,5,10,0,0,6,7,0,2] [11] [] t162951 = true := by
  decide +kernel
def t162950 : CertTree := (.conflictDup 5 7 8 10)
theorem t162950_ok : checkTreeNode 11 72 12 [1,3,5,0,0,7,6,10,11,2] [] [] t162950 = true := by
  decide +kernel
def t162949 : CertTree := (.branch false t192210 [(3,t192211),(8,t192212)])
theorem t162949_ok : checkTreeNode 11 72 12 [1,3,5,0,11,7,6,10,0,2] [] [] t162949 = true := by
  dsimp only [t162949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192210_ok,t192211_ok,t192212_ok]
  decide +kernel
def t162948 : CertTree := (.conflictDup 2 4 6 8)
theorem t162948_ok : checkTreeNode 11 72 12 [1,3,5,11,0,7,6,10,0,2] [] [] t162948 = true := by
  decide +kernel
def t162947 : CertTree := (.dual 8 [(1,p 0x2a525029271e68a41842082102),(1,p 0x29291a2108)] [])
theorem t162947_ok : checkTreeNode 11 72 12 [1,3,5,0,0,7,6,10,0,2] [11] [] t162947 = true := by
  decide +kernel
def t162946 : CertTree := (.conflictDup 5 7 8 10)
theorem t162946_ok : checkTreeNode 11 72 12 [1,3,5,0,10,7,6,0,11,2] [] [] t162946 = true := by
  decide +kernel
def t162945 : CertTree := (.conflictDup 4 6 6 8)
theorem t162945_ok : checkTreeNode 11 72 12 [1,3,5,0,10,7,6,11,0,2] [] [] t162945 = true := by
  decide +kernel
def t162944 : CertTree := (.branch false t192207 [(7,t192208),(8,t192209)])
theorem t162944_ok : checkTreeNode 11 72 12 [1,3,5,11,10,7,6,0,0,2] [] [] t162944 = true := by
  dsimp only [t162944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192207_ok,t192208_ok,t192209_ok]
  decide +kernel
def t162943 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t162943_ok : checkTreeNode 11 72 12 [1,3,5,0,10,7,6,0,0,2] [11] [] t162943 = true := by
  decide +kernel
def t162942 : CertTree := (.branch false t192204 [(3,t192205),(5,t192206)])
theorem t162942_ok : checkTreeNode 11 72 12 [1,3,5,0,7,0,6,10,11,2] [] [] t162942 = true := by
  dsimp only [t162942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192204_ok,t192205_ok,t192206_ok]
  decide +kernel
def t162941 : CertTree := (.branch false t192201 [(3,t192202),(8,t192203)])
theorem t162941_ok : checkTreeNode 11 72 12 [1,3,5,0,7,11,6,10,0,2] [] [] t162941 = true := by
  dsimp only [t162941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192201_ok,t192202_ok,t192203_ok]
  decide +kernel
def t162940 : CertTree := (.conflictDup 2 4 6 8)
theorem t162940_ok : checkTreeNode 11 72 12 [1,3,5,11,7,0,6,10,0,2] [] [] t162940 = true := by
  decide +kernel
def t162939 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44731468a41842082102),(1,p 0x52523463142108)] [])
theorem t162939_ok : checkTreeNode 11 72 12 [1,3,5,0,7,0,6,10,0,2] [11] [] t162939 = true := by
  decide +kernel
def t162938 : CertTree := (.branch false t192198 [(3,t192199),(7,t192200)])
theorem t162938_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,6,0,11,2] [] [] t162938 = true := by
  dsimp only [t162938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192198_ok,t192199_ok,t192200_ok]
  decide +kernel
def t162937 : CertTree := (.conflictDup 4 6 6 8)
theorem t162937_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,6,11,0,2] [] [] t162937 = true := by
  decide +kernel
def t162936 : CertTree := (.conflictDup 2 4 5 7)
theorem t162936_ok : checkTreeNode 11 72 12 [1,3,5,11,7,10,6,0,0,2] [] [] t162936 = true := by
  decide +kernel
def t162935 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t162935_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,6,0,0,2] [11] [] t162935 = true := by
  decide +kernel
def t162934 : CertTree := (.branch false t192195 [(5,t192196),(7,t192197)])
theorem t162934_ok : checkTreeNode 11 72 12 [1,3,5,10,7,0,6,0,11,2] [] [] t162934 = true := by
  dsimp only [t162934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192195_ok,t192196_ok,t192197_ok]
  decide +kernel
def t162933 : CertTree := (.conflictDup 3 5 6 8)
theorem t162933_ok : checkTreeNode 11 72 12 [1,3,5,10,7,0,6,11,0,2] [] [] t162933 = true := by
  decide +kernel
def t162932 : CertTree := (.conflictDup 3 5 5 7)
theorem t162932_ok : checkTreeNode 11 72 12 [1,3,5,10,7,11,6,0,0,2] [] [] t162932 = true := by
  decide +kernel
def t162931 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t162931_ok : checkTreeNode 11 72 12 [1,3,5,10,7,0,6,0,0,2] [11] [] t162931 = true := by
  decide +kernel
def t162930 : CertTree := (.branch false t192192 [(3,t192193),(4,t192194)])
theorem t162930_ok : checkTreeNode 11 72 12 [1,3,5,0,0,6,10,7,11,2] [] [] t162930 = true := by
  dsimp only [t162930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192192_ok,t192193_ok,t192194_ok]
  decide +kernel
def t162929 : CertTree := (.conflictDup 4 6 6 8)
theorem t162929_ok : checkTreeNode 11 72 12 [1,3,5,0,11,6,10,7,0,2] [] [] t162929 = true := by
  decide +kernel
def t162928 : CertTree := (.conflictDup 2 4 5 7)
theorem t162928_ok : checkTreeNode 11 72 12 [1,3,5,11,0,6,10,7,0,2] [] [] t162928 = true := by
  decide +kernel
def t162927 : CertTree := (.dual 8 [(1,p 0x2a525029271e68a41842082102),(1,p 0x29291a2108)] [])
theorem t162927_ok : checkTreeNode 11 72 12 [1,3,5,0,0,6,10,7,0,2] [11] [] t162927 = true := by
  decide +kernel
def t162926 : CertTree := (.branch false t192189 [(3,t192190),(6,t192191)])
theorem t162926_ok : checkTreeNode 11 72 12 [1,3,5,0,10,6,0,7,11,2] [] [] t162926 = true := by
  dsimp only [t162926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192189_ok,t192190_ok,t192191_ok]
  decide +kernel
def t162925 : CertTree := (.branch false t192186 [(3,t192187),(8,t192188)])
theorem t162925_ok : checkTreeNode 11 72 12 [1,3,5,0,10,6,11,7,0,2] [] [] t162925 = true := by
  dsimp only [t162925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192186_ok,t192187_ok,t192188_ok]
  decide +kernel
def t162924 : CertTree := (.conflictDup 2 4 4 6)
theorem t162924_ok : checkTreeNode 11 72 12 [1,3,5,11,10,6,0,7,0,2] [] [] t162924 = true := by
  decide +kernel
def t162923 : CertTree := (.dual 8 [(1,p 0x2a525044739858a41842082102),(1,p 0x1494911ce6122106),(2,p 0x94a439ce)] [])
theorem t162923_ok : checkTreeNode 11 72 12 [1,3,5,0,10,6,0,7,0,2] [11] [] t162923 = true := by
  decide +kernel
def t162922 : CertTree := (.conflictDup 1 4 7 9)
theorem t162922_ok : checkTreeNode 11 72 12 [1,3,5,10,0,6,0,7,11,2] [] [] t162922 = true := by
  decide +kernel
def t162921 : CertTree := (.conflictDup 1 4 6 8)
theorem t162921_ok : checkTreeNode 11 72 12 [1,3,5,10,0,6,11,7,0,2] [] [] t162921 = true := by
  decide +kernel
def t162920 : CertTree := (.branch false t192183 [(6,t192184),(8,t192185)])
theorem t162920_ok : checkTreeNode 11 72 12 [1,3,5,10,11,6,0,7,0,2] [] [] t162920 = true := by
  dsimp only [t162920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192183_ok,t192184_ok,t192185_ok]
  decide +kernel
def t162919 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t162919_ok : checkTreeNode 11 72 12 [1,3,5,10,0,6,0,7,0,2] [11] [] t162919 = true := by
  decide +kernel
def t162918 : CertTree := (.conflictDup 5 7 8 10)
theorem t162918_ok : checkTreeNode 11 72 12 [1,3,5,0,0,6,7,10,11,2] [] [] t162918 = true := by
  decide +kernel
def t162917 : CertTree := (.conflictDup 4 6 6 8)
theorem t162917_ok : checkTreeNode 11 72 12 [1,3,5,0,11,6,7,10,0,2] [] [] t162917 = true := by
  decide +kernel
def t162916 : CertTree := (.branch false t192180 [(4,t192181),(8,t192182)])
theorem t162916_ok : checkTreeNode 11 72 12 [1,3,5,11,0,6,7,10,0,2] [] [] t162916 = true := by
  dsimp only [t162916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192180_ok,t192181_ok,t192182_ok]
  decide +kernel
def t162915 : CertTree := (.dual 8 [(1,p 0x2a525029271e68a41842082102),(1,p 0x29291a2108)] [])
theorem t162915_ok : checkTreeNode 11 72 12 [1,3,5,0,0,6,7,10,0,2] [11] [] t162915 = true := by
  decide +kernel
def t162914 : CertTree := (.conflictDup 5 7 8 10)
theorem t162914_ok : checkTreeNode 11 72 12 [1,3,5,0,10,6,7,0,11,2] [] [] t162914 = true := by
  decide +kernel
def t162913 : CertTree := (.branch false t192177 [(3,t192178),(8,t192179)])
theorem t162913_ok : checkTreeNode 11 72 12 [1,3,5,0,10,6,7,11,0,2] [] [] t162913 = true := by
  dsimp only [t162913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192177_ok,t192178_ok,t192179_ok]
  decide +kernel
def t162912 : CertTree := (.conflictDup 2 4 4 6)
theorem t162912_ok : checkTreeNode 11 72 12 [1,3,5,11,10,6,7,0,0,2] [] [] t162912 = true := by
  decide +kernel
def t162911 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t162911_ok : checkTreeNode 11 72 12 [1,3,5,0,10,6,7,0,0,2] [11] [] t162911 = true := by
  decide +kernel
def t162910 : CertTree := (.conflictDup 4 6 8 10)
theorem t162910_ok : checkTreeNode 11 72 12 [1,3,5,0,7,6,0,10,11,2] [] [] t162910 = true := by
  decide +kernel
def t162909 : CertTree := (.branch false t192174 [(3,t192175),(8,t192176)])
theorem t162909_ok : checkTreeNode 11 72 12 [1,3,5,0,7,6,11,10,0,2] [] [] t162909 = true := by
  dsimp only [t162909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192174_ok,t192175_ok,t192176_ok]
  decide +kernel
def t162908 : CertTree := (.branch false t192171 [(6,t192172),(8,t192173)])
theorem t162908_ok : checkTreeNode 11 72 12 [1,3,5,11,7,6,0,10,0,2] [] [] t162908 = true := by
  dsimp only [t162908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192171_ok,t192172_ok,t192173_ok]
  decide +kernel
def t162907 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t162907_ok : checkTreeNode 11 72 12 [1,3,5,0,7,6,0,10,0,2] [11] [] t162907 = true := by
  decide +kernel
def t162906 : CertTree := (.conflictDup 4 6 8 10)
theorem t162906_ok : checkTreeNode 11 72 12 [1,3,5,0,7,6,10,0,11,2] [] [] t162906 = true := by
  decide +kernel
def t162905 : CertTree := (.branch false t192168 [(3,t192169),(8,t192170)])
theorem t162905_ok : checkTreeNode 11 72 12 [1,3,5,0,7,6,10,11,0,2] [] [] t162905 = true := by
  dsimp only [t162905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192168_ok,t192169_ok,t192170_ok]
  decide +kernel
def t162904 : CertTree := (.conflictDup 2 4 5 7)
theorem t162904_ok : checkTreeNode 11 72 12 [1,3,5,11,7,6,10,0,0,2] [] [] t162904 = true := by
  decide +kernel
def t162903 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t162903_ok : checkTreeNode 11 72 12 [1,3,5,0,7,6,10,0,0,2] [11] [] t162903 = true := by
  decide +kernel
def t162902 : CertTree := (.branch false t192165 [(3,t192166),(5,t192167)])
theorem t162902_ok : checkTreeNode 11 72 12 [1,3,5,0,6,0,10,7,11,2] [] [] t162902 = true := by
  dsimp only [t162902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192165_ok,t192166_ok,t192167_ok]
  decide +kernel
def t162901 : CertTree := (.conflictDup 4 6 6 8)
theorem t162901_ok : checkTreeNode 11 72 12 [1,3,5,0,6,11,10,7,0,2] [] [] t162901 = true := by
  decide +kernel
def t162900 : CertTree := (.conflictDup 3 5 6 8)
theorem t162900_ok : checkTreeNode 11 72 12 [1,3,5,11,6,0,10,7,0,2] [] [] t162900 = true := by
  decide +kernel
def t162899 : CertTree := (.dual 8 [(1,p 0x2a52503c631458a41842082102),(1,p 0x14948f18c5122106),(2,p 0x94a4318c)] [])
theorem t162899_ok : checkTreeNode 11 72 12 [1,3,5,0,6,0,10,7,0,2] [11] [] t162899 = true := by
  decide +kernel
def t162898 : CertTree := (.branch false t192162 [(3,t192163),(6,t192164)])
theorem t162898_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,0,7,11,2] [] [] t162898 = true := by
  dsimp only [t162898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192162_ok,t192163_ok,t192164_ok]
  decide +kernel
def t162897 : CertTree := (.branch false t192159 [(3,t192160),(8,t192161)])
theorem t162897_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,11,7,0,2] [] [] t162897 = true := by
  dsimp only [t162897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192159_ok,t192160_ok,t192161_ok]
  decide +kernel
def t162896 : CertTree := (.conflictDup 2 4 4 6)
theorem t162896_ok : checkTreeNode 11 72 12 [1,3,5,11,6,10,0,7,0,2] [] [] t162896 = true := by
  decide +kernel
def t162895 : CertTree := (.dual 10000 [(667,p 0x54a4a0a90730839468a41852082902),(666,p 0x2a52504c739839ca2c520c2904),(1334,p 0xa4a439ce)] [])
theorem t162895_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,0,7,0,2] [11] [] t162895 = true := by
  decide +kernel
def t162894 : CertTree := (.branch false t192156 [(3,t192157),(5,t192158)])
theorem t162894_ok : checkTreeNode 11 72 12 [1,3,5,0,6,0,7,10,11,2] [] [] t162894 = true := by
  dsimp only [t162894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192156_ok,t192157_ok,t192158_ok]
  decide +kernel
def t162893 : CertTree := (.conflictDup 4 6 6 8)
theorem t162893_ok : checkTreeNode 11 72 12 [1,3,5,0,6,11,7,10,0,2] [] [] t162893 = true := by
  decide +kernel
def t162892 : CertTree := (.conflictDup 3 5 6 8)
theorem t162892_ok : checkTreeNode 11 72 12 [1,3,5,11,6,0,7,10,0,2] [] [] t162892 = true := by
  decide +kernel
def t162891 : CertTree := (.dual 8 [(1,p 0x2a52503c631458a41842082102),(1,p 0x14948f18c5122106),(2,p 0x94a4318c)] [])
theorem t162891_ok : checkTreeNode 11 72 12 [1,3,5,0,6,0,7,10,0,2] [11] [] t162891 = true := by
  decide +kernel
def t162890 : CertTree := (.branch false t192153 [(3,t192154),(7,t192155)])
theorem t162890_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,7,0,11,2] [] [] t162890 = true := by
  dsimp only [t162890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192153_ok,t192154_ok,t192155_ok]
  decide +kernel
def t162889 : CertTree := (.branch false t192150 [(3,t192151),(8,t192152)])
theorem t162889_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,7,11,0,2] [] [] t162889 = true := by
  dsimp only [t162889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192150_ok,t192151_ok,t192152_ok]
  decide +kernel
def t162888 : CertTree := (.conflictDup 3 5 5 7)
theorem t162888_ok : checkTreeNode 11 72 12 [1,3,5,11,6,10,7,0,0,2] [] [] t162888 = true := by
  decide +kernel
def t162887 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t162887_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,7,0,0,2] [11] [] t162887 = true := by
  decide +kernel
def t162886 : CertTree := (.branch false t192147 [(5,t192148),(7,t192149)])
theorem t162886_ok : checkTreeNode 11 72 12 [1,3,5,10,6,0,7,0,11,2] [] [] t162886 = true := by
  dsimp only [t162886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192147_ok,t192148_ok,t192149_ok]
  decide +kernel
def t162885 : CertTree := (.conflictDup 1 4 6 8)
theorem t162885_ok : checkTreeNode 11 72 12 [1,3,5,10,6,0,7,11,0,2] [] [] t162885 = true := by
  decide +kernel
def t162884 : CertTree := (.conflictDup 1 4 5 7)
theorem t162884_ok : checkTreeNode 11 72 12 [1,3,5,10,6,11,7,0,0,2] [] [] t162884 = true := by
  decide +kernel
def t162883 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t162883_ok : checkTreeNode 11 72 12 [1,3,5,10,6,0,7,0,0,2] [11] [] t162883 = true := by
  decide +kernel
def t162882 : CertTree := (.conflictDup 4 6 8 10)
theorem t162882_ok : checkTreeNode 11 72 12 [1,3,5,0,6,7,0,10,11,2] [] [] t162882 = true := by
  decide +kernel
def t162881 : CertTree := (.branch false t192144 [(3,t192145),(8,t192146)])
theorem t162881_ok : checkTreeNode 11 72 12 [1,3,5,0,6,7,11,10,0,2] [] [] t162881 = true := by
  dsimp only [t162881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192144_ok,t192145_ok,t192146_ok]
  decide +kernel
def t162880 : CertTree := (.branch false t192141 [(6,t192142),(8,t192143)])
theorem t162880_ok : checkTreeNode 11 72 12 [1,3,5,11,6,7,0,10,0,2] [] [] t162880 = true := by
  dsimp only [t162880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192141_ok,t192142_ok,t192143_ok]
  decide +kernel
def t162879 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t162879_ok : checkTreeNode 11 72 12 [1,3,5,0,6,7,0,10,0,2] [11] [] t162879 = true := by
  decide +kernel
def t162878 : CertTree := (.conflictDup 4 6 8 10)
theorem t162878_ok : checkTreeNode 11 72 12 [1,3,5,0,6,7,10,0,11,2] [] [] t162878 = true := by
  decide +kernel
def t162877 : CertTree := (.branch false t192138 [(3,t192139),(8,t192140)])
theorem t162877_ok : checkTreeNode 11 72 12 [1,3,5,0,6,7,10,11,0,2] [] [] t162877 = true := by
  dsimp only [t162877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192138_ok,t192139_ok,t192140_ok]
  decide +kernel
def t162876 : CertTree := (.conflictDup 3 5 5 7)
theorem t162876_ok : checkTreeNode 11 72 12 [1,3,5,11,6,7,10,0,0,2] [] [] t162876 = true := by
  decide +kernel
def t162875 : CertTree := (.dual 8 [(1,p 0x1554841c58a41842082102),(1,p 0x5512107122106),(2,p 0x264210)] [])
theorem t162875_ok : checkTreeNode 11 72 12 [1,3,5,0,6,7,10,0,0,2] [11] [] t162875 = true := by
  decide +kernel
def t126399 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t126399_ok : checkTreeNode 11 72 11 [1,3,5,0,0,0,6,7,10,2] [] [] t126399 = true := by
  decide +kernel
def t126398 : CertTree := (.branch false t162959 [(3,t162960),(4,t162961),(8,t162962)])
theorem t126398_ok : checkTreeNode 11 72 11 [1,3,5,0,0,10,6,7,0,2] [] [] t126398 = true := by
  dsimp only [t126398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162959_ok,t162960_ok,t162961_ok,t162962_ok]
  decide +kernel
def t126397 : CertTree := (.branch false t162955 [(3,t162956),(5,t162957),(8,t162958)])
theorem t126397_ok : checkTreeNode 11 72 11 [1,3,5,0,10,0,6,7,0,2] [] [] t126397 = true := by
  dsimp only [t126397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162955_ok,t162956_ok,t162957_ok,t162958_ok]
  decide +kernel
def t126396 : CertTree := (.branch false t162951 [(4,t162952),(5,t162953),(8,t162954)])
theorem t126396_ok : checkTreeNode 11 72 11 [1,3,5,10,0,0,6,7,0,2] [] [] t126396 = true := by
  dsimp only [t126396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162951_ok,t162952_ok,t162953_ok,t162954_ok]
  decide +kernel
def t126395 : CertTree := (.dual 9997 [(247,p 0xa94940a49c9a268a41852082902),(185,p 0xa94940a49c9a258a41852082902),(617,p 0xa94940a49c9a258a41842082102),(247,p 0xa94940a49c8a258a41842082102),(185,p 0xa94940a49c89e58a41842082102),(62,p 0x94a4294a)] [])
theorem t126395_ok : checkTreeNode 11 72 11 [1,3,5,0,0,0,6,7,0,2] [10] [] t126395 = true := by
  decide +kernel
def t126394 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t126394_ok : checkTreeNode 11 72 11 [1,3,5,0,0,7,6,0,10,2] [] [] t126394 = true := by
  decide +kernel
def t126393 : CertTree := (.branch false t162947 [(3,t162948),(4,t162949),(8,t162950)])
theorem t126393_ok : checkTreeNode 11 72 11 [1,3,5,0,0,7,6,10,0,2] [] [] t126393 = true := by
  dsimp only [t126393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162947_ok,t162948_ok,t162949_ok,t162950_ok]
  decide +kernel
def t126392 : CertTree := (.branch false t162943 [(3,t162944),(7,t162945),(8,t162946)])
theorem t126392_ok : checkTreeNode 11 72 11 [1,3,5,0,10,7,6,0,0,2] [] [] t126392 = true := by
  dsimp only [t126392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162943_ok,t162944_ok,t162945_ok,t162946_ok]
  decide +kernel
def t126391 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t126391_ok : checkTreeNode 11 72 11 [1,3,5,10,0,7,6,0,0,2] [] [] t126391 = true := by
  decide +kernel
def t126390 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t126390_ok : checkTreeNode 11 72 11 [1,3,5,0,0,7,6,0,0,2] [10] [] t126390 = true := by
  decide +kernel
def t126389 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126389_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,6,0,10,2] [] [] t126389 = true := by
  decide +kernel
def t126388 : CertTree := (.branch false t162939 [(3,t162940),(5,t162941),(8,t162942)])
theorem t126388_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,6,10,0,2] [] [] t126388 = true := by
  dsimp only [t126388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162939_ok,t162940_ok,t162941_ok,t162942_ok]
  decide +kernel
def t126387 : CertTree := (.branch false t162935 [(3,t162936),(7,t162937),(8,t162938)])
theorem t126387_ok : checkTreeNode 11 72 11 [1,3,5,0,7,10,6,0,0,2] [] [] t126387 = true := by
  dsimp only [t126387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162935_ok,t162936_ok,t162937_ok,t162938_ok]
  decide +kernel
def t126386 : CertTree := (.branch false t162931 [(5,t162932),(7,t162933),(8,t162934)])
theorem t126386_ok : checkTreeNode 11 72 11 [1,3,5,10,7,0,6,0,0,2] [] [] t126386 = true := by
  dsimp only [t126386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162931_ok,t162932_ok,t162933_ok,t162934_ok]
  decide +kernel
def t126385 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t126385_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,6,0,0,2] [10] [] t126385 = true := by
  decide +kernel
def t126384 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t126384_ok : checkTreeNode 11 72 11 [1,3,5,0,0,6,0,7,10,2] [] [] t126384 = true := by
  decide +kernel
def t126383 : CertTree := (.branch false t162927 [(3,t162928),(4,t162929),(8,t162930)])
theorem t126383_ok : checkTreeNode 11 72 11 [1,3,5,0,0,6,10,7,0,2] [] [] t126383 = true := by
  dsimp only [t126383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162927_ok,t162928_ok,t162929_ok,t162930_ok]
  decide +kernel
def t126382 : CertTree := (.branch false t162923 [(3,t162924),(6,t162925),(8,t162926)])
theorem t126382_ok : checkTreeNode 11 72 11 [1,3,5,0,10,6,0,7,0,2] [] [] t126382 = true := by
  dsimp only [t126382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162923_ok,t162924_ok,t162925_ok,t162926_ok]
  decide +kernel
def t126381 : CertTree := (.branch false t162919 [(4,t162920),(6,t162921),(8,t162922)])
theorem t126381_ok : checkTreeNode 11 72 11 [1,3,5,10,0,6,0,7,0,2] [] [] t126381 = true := by
  dsimp only [t126381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162919_ok,t162920_ok,t162921_ok,t162922_ok]
  decide +kernel
def t126380 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t126380_ok : checkTreeNode 11 72 11 [1,3,5,0,0,6,0,7,0,2] [10] [] t126380 = true := by
  decide +kernel
def t126379 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t126379_ok : checkTreeNode 11 72 11 [1,3,5,0,0,6,7,0,10,2] [] [] t126379 = true := by
  decide +kernel
def t126378 : CertTree := (.branch false t162915 [(3,t162916),(4,t162917),(8,t162918)])
theorem t126378_ok : checkTreeNode 11 72 11 [1,3,5,0,0,6,7,10,0,2] [] [] t126378 = true := by
  dsimp only [t126378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162915_ok,t162916_ok,t162917_ok,t162918_ok]
  decide +kernel
def t126377 : CertTree := (.branch false t162911 [(3,t162912),(7,t162913),(8,t162914)])
theorem t126377_ok : checkTreeNode 11 72 11 [1,3,5,0,10,6,7,0,0,2] [] [] t126377 = true := by
  dsimp only [t126377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162911_ok,t162912_ok,t162913_ok,t162914_ok]
  decide +kernel
def t126376 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t126376_ok : checkTreeNode 11 72 11 [1,3,5,10,0,6,7,0,0,2] [] [] t126376 = true := by
  decide +kernel
def t126375 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t126375_ok : checkTreeNode 11 72 11 [1,3,5,0,0,6,7,0,0,2] [10] [] t126375 = true := by
  decide +kernel
def t126374 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t126374_ok : checkTreeNode 11 72 11 [1,3,5,0,7,6,0,0,10,2] [] [] t126374 = true := by
  decide +kernel
def t126373 : CertTree := (.branch false t162907 [(3,t162908),(6,t162909),(8,t162910)])
theorem t126373_ok : checkTreeNode 11 72 11 [1,3,5,0,7,6,0,10,0,2] [] [] t126373 = true := by
  dsimp only [t126373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162907_ok,t162908_ok,t162909_ok,t162910_ok]
  decide +kernel
def t126372 : CertTree := (.branch false t162903 [(3,t162904),(7,t162905),(8,t162906)])
theorem t126372_ok : checkTreeNode 11 72 11 [1,3,5,0,7,6,10,0,0,2] [] [] t126372 = true := by
  dsimp only [t126372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162903_ok,t162904_ok,t162905_ok,t162906_ok]
  decide +kernel
def t126371 : CertTree := (.dual 2 [(1,p 0x2a89e39cc)] [])
theorem t126371_ok : checkTreeNode 11 72 11 [1,3,5,10,7,6,0,0,0,2] [] [] t126371 = true := by
  decide +kernel
def t126370 : CertTree := (.dual 8 [(1,p 0xaaaa90730739468a41842082102),(1,p 0x1544739c2108)] [])
theorem t126370_ok : checkTreeNode 11 72 11 [1,3,5,0,7,6,0,0,0,2] [10] [] t126370 = true := by
  decide +kernel
def t126369 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t126369_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,0,7,10,2] [] [] t126369 = true := by
  decide +kernel
def t126368 : CertTree := (.branch false t162899 [(3,t162900),(5,t162901),(8,t162902)])
theorem t126368_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,10,7,0,2] [] [] t126368 = true := by
  dsimp only [t126368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162899_ok,t162900_ok,t162901_ok,t162902_ok]
  decide +kernel
def t126367 : CertTree := (.branch false t162895 [(3,t162896),(6,t162897),(8,t162898)])
theorem t126367_ok : checkTreeNode 11 72 11 [1,3,5,0,6,10,0,7,0,2] [] [] t126367 = true := by
  dsimp only [t126367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162895_ok,t162896_ok,t162897_ok,t162898_ok]
  decide +kernel
def t126366 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a)] [])
theorem t126366_ok : checkTreeNode 11 72 11 [1,3,5,10,6,0,0,7,0,2] [] [] t126366 = true := by
  decide +kernel
def t126365 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t126365_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,0,7,0,2] [10] [] t126365 = true := by
  decide +kernel
def t126364 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126364_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,7,0,10,2] [] [] t126364 = true := by
  decide +kernel
def t126363 : CertTree := (.branch false t162891 [(3,t162892),(5,t162893),(8,t162894)])
theorem t126363_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,7,10,0,2] [] [] t126363 = true := by
  dsimp only [t126363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162891_ok,t162892_ok,t162893_ok,t162894_ok]
  decide +kernel
def t126362 : CertTree := (.branch false t162887 [(3,t162888),(7,t162889),(8,t162890)])
theorem t126362_ok : checkTreeNode 11 72 11 [1,3,5,0,6,10,7,0,0,2] [] [] t126362 = true := by
  dsimp only [t126362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162887_ok,t162888_ok,t162889_ok,t162890_ok]
  decide +kernel
def t126361 : CertTree := (.branch false t162883 [(5,t162884),(7,t162885),(8,t162886)])
theorem t126361_ok : checkTreeNode 11 72 11 [1,3,5,10,6,0,7,0,0,2] [] [] t126361 = true := by
  dsimp only [t126361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162883_ok,t162884_ok,t162885_ok,t162886_ok]
  decide +kernel
def t126360 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t126360_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,7,0,0,2] [10] [] t126360 = true := by
  decide +kernel
def t126359 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t126359_ok : checkTreeNode 11 72 11 [1,3,5,0,6,7,0,0,10,2] [] [] t126359 = true := by
  decide +kernel
def t126358 : CertTree := (.branch false t162879 [(3,t162880),(6,t162881),(8,t162882)])
theorem t126358_ok : checkTreeNode 11 72 11 [1,3,5,0,6,7,0,10,0,2] [] [] t126358 = true := by
  dsimp only [t126358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162879_ok,t162880_ok,t162881_ok,t162882_ok]
  decide +kernel
def t126357 : CertTree := (.branch false t162875 [(3,t162876),(7,t162877),(8,t162878)])
theorem t126357_ok : checkTreeNode 11 72 11 [1,3,5,0,6,7,10,0,0,2] [] [] t126357 = true := by
  dsimp only [t126357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162875_ok,t162876_ok,t162877_ok,t162878_ok]
  decide +kernel
def t126356 : CertTree := (.dual 8 [(1,p 0x2aaa239cc),(1,p 0x2a8a239cc),(2,p 0x9a239ce)] [])
theorem t126356_ok : checkTreeNode 11 72 11 [1,3,5,10,6,7,0,0,0,2] [] [] t126356 = true := by
  decide +kernel
def t126355 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t126355_ok : checkTreeNode 11 72 11 [1,3,5,0,6,7,0,0,0,2] [10] [] t126355 = true := by
  decide +kernel
def t87267 : CertTree := (.branch false t126395 [(3,t126396),(4,t126397),(5,t126398),(8,t126399)])
theorem t87267_ok : checkTreeNode 11 72 10 [1,3,5,0,0,0,6,7,0,2] [] [] t87267 = true := by
  dsimp only [t87267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126395_ok,t126396_ok,t126397_ok,t126398_ok,t126399_ok]
  decide +kernel
def t87266 : CertTree := (.branch false t126390 [(3,t126391),(4,t126392),(7,t126393),(8,t126394)])
theorem t87266_ok : checkTreeNode 11 72 10 [1,3,5,0,0,7,6,0,0,2] [] [] t87266 = true := by
  dsimp only [t87266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126390_ok,t126391_ok,t126392_ok,t126393_ok,t126394_ok]
  decide +kernel
def t87265 : CertTree := (.branch false t126385 [(3,t126386),(5,t126387),(7,t126388),(8,t126389)])
theorem t87265_ok : checkTreeNode 11 72 10 [1,3,5,0,7,0,6,0,0,2] [] [] t87265 = true := by
  dsimp only [t87265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126385_ok,t126386_ok,t126387_ok,t126388_ok,t126389_ok]
  decide +kernel
def t87264 : CertTree := (.branch false t126380 [(3,t126381),(4,t126382),(6,t126383),(8,t126384)])
theorem t87264_ok : checkTreeNode 11 72 10 [1,3,5,0,0,6,0,7,0,2] [] [] t87264 = true := by
  dsimp only [t87264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126380_ok,t126381_ok,t126382_ok,t126383_ok,t126384_ok]
  decide +kernel
def t87263 : CertTree := (.branch false t126375 [(3,t126376),(4,t126377),(7,t126378),(8,t126379)])
theorem t87263_ok : checkTreeNode 11 72 10 [1,3,5,0,0,6,7,0,0,2] [] [] t87263 = true := by
  dsimp only [t87263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126375_ok,t126376_ok,t126377_ok,t126378_ok,t126379_ok]
  decide +kernel
def t87262 : CertTree := (.branch false t126370 [(3,t126371),(6,t126372),(7,t126373),(8,t126374)])
theorem t87262_ok : checkTreeNode 11 72 10 [1,3,5,0,7,6,0,0,0,2] [] [] t87262 = true := by
  dsimp only [t87262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126370_ok,t126371_ok,t126372_ok,t126373_ok,t126374_ok]
  decide +kernel
def t87261 : CertTree := (.branch false t126365 [(3,t126366),(5,t126367),(6,t126368),(8,t126369)])
theorem t87261_ok : checkTreeNode 11 72 10 [1,3,5,0,6,0,0,7,0,2] [] [] t87261 = true := by
  dsimp only [t87261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126365_ok,t126366_ok,t126367_ok,t126368_ok,t126369_ok]
  decide +kernel
def t87260 : CertTree := (.branch false t126360 [(3,t126361),(5,t126362),(7,t126363),(8,t126364)])
theorem t87260_ok : checkTreeNode 11 72 10 [1,3,5,0,6,0,7,0,0,2] [] [] t87260 = true := by
  dsimp only [t87260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126360_ok,t126361_ok,t126362_ok,t126363_ok,t126364_ok]
  decide +kernel
def t87259 : CertTree := (.branch false t126355 [(3,t126356),(6,t126357),(7,t126358),(8,t126359)])
theorem t87259_ok : checkTreeNode 11 72 10 [1,3,5,0,6,7,0,0,0,2] [] [] t87259 = true := by
  dsimp only [t87259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126355_ok,t126356_ok,t126357_ok,t126358_ok,t126359_ok]
  decide +kernel
def t52398 : CertTree := (.advance 0 3 t87267)
theorem t52398_ok : checkTreeNode 11 72 9 [1,3,5,0,0,0,6,7,0,2] [] [] t52398 = true := by
  dsimp only [t52398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87267_ok]
  decide +kernel
def t52397 : CertTree := (.advance 0 3 t87266)
theorem t52397_ok : checkTreeNode 11 72 9 [1,3,5,0,0,7,6,0,0,2] [] [] t52397 = true := by
  dsimp only [t52397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87266_ok]
  decide +kernel
def t52396 : CertTree := (.advance 0 3 t87265)
theorem t52396_ok : checkTreeNode 11 72 9 [1,3,5,0,7,0,6,0,0,2] [] [] t52396 = true := by
  dsimp only [t52396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87265_ok]
  decide +kernel
def t52395 : CertTree := (.advance 0 3 t87264)
theorem t52395_ok : checkTreeNode 11 72 9 [1,3,5,0,0,6,0,7,0,2] [] [] t52395 = true := by
  dsimp only [t52395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87264_ok]
  decide +kernel
def t52394 : CertTree := (.advance 0 3 t87263)
theorem t52394_ok : checkTreeNode 11 72 9 [1,3,5,0,0,6,7,0,0,2] [] [] t52394 = true := by
  dsimp only [t52394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87263_ok]
  decide +kernel
def t52393 : CertTree := (.advance 0 3 t87262)
theorem t52393_ok : checkTreeNode 11 72 9 [1,3,5,0,7,6,0,0,0,2] [] [] t52393 = true := by
  dsimp only [t52393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87262_ok]
  decide +kernel
def t52392 : CertTree := (.advance 0 3 t87261)
theorem t52392_ok : checkTreeNode 11 72 9 [1,3,5,0,6,0,0,7,0,2] [] [] t52392 = true := by
  dsimp only [t52392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87261_ok]
  decide +kernel
def t52391 : CertTree := (.advance 0 3 t87260)
theorem t52391_ok : checkTreeNode 11 72 9 [1,3,5,0,6,0,7,0,0,2] [] [] t52391 = true := by
  dsimp only [t52391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87260_ok]
  decide +kernel
def t52390 : CertTree := (.advance 0 3 t87259)
theorem t52390_ok : checkTreeNode 11 72 9 [1,3,5,0,6,7,0,0,0,2] [] [] t52390 = true := by
  dsimp only [t52390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87259_ok]
  decide +kernel
def t26859 : CertTree := (.conflictDup 0 3 8 10)
theorem t26859_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,6,0,7,2] [] [] t26859 = true := by
  decide +kernel
def t26858 : CertTree := (.advance 1 3 t52398)
theorem t26858_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,6,7,0,2] [] [] t26858 = true := by
  dsimp only [t26858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52398_ok]
  decide +kernel
def t26857 : CertTree := (.advance 1 3 t52397)
theorem t26857_ok : checkTreeNode 11 72 8 [1,3,5,0,0,7,6,0,0,2] [] [] t26857 = true := by
  dsimp only [t26857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52397_ok]
  decide +kernel
def t26856 : CertTree := (.advance 1 3 t52396)
theorem t26856_ok : checkTreeNode 11 72 8 [1,3,5,0,7,0,6,0,0,2] [] [] t26856 = true := by
  dsimp only [t26856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52396_ok]
  decide +kernel
def t26855 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t26855_ok : checkTreeNode 11 72 8 [1,3,5,7,0,0,6,0,0,2] [] [] t26855 = true := by
  decide +kernel
def t26854 : CertTree := (.dual 8 [(1,p 0x1554a41c89e68a41842082102),(1,p 0x54842069a2108)] [])
theorem t26854_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,6,0,0,2] [7] [] t26854 = true := by
  decide +kernel
def t26853 : CertTree := (.conflictDup 0 3 8 10)
theorem t26853_ok : checkTreeNode 11 72 8 [1,3,5,0,0,6,0,0,7,2] [] [] t26853 = true := by
  decide +kernel
def t26852 : CertTree := (.advance 1 3 t52395)
theorem t26852_ok : checkTreeNode 11 72 8 [1,3,5,0,0,6,0,7,0,2] [] [] t26852 = true := by
  dsimp only [t26852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52395_ok]
  decide +kernel
def t26851 : CertTree := (.advance 1 3 t52394)
theorem t26851_ok : checkTreeNode 11 72 8 [1,3,5,0,0,6,7,0,0,2] [] [] t26851 = true := by
  dsimp only [t26851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52394_ok]
  decide +kernel
def t26850 : CertTree := (.advance 1 3 t52393)
theorem t26850_ok : checkTreeNode 11 72 8 [1,3,5,0,7,6,0,0,0,2] [] [] t26850 = true := by
  dsimp only [t26850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52393_ok]
  decide +kernel
def t26849 : CertTree := (.dual 8 [(1,p 0x2aaa239cc3452902946),(1,p 0x551447398314a),(2,p 0x1344739c294a)] [])
theorem t26849_ok : checkTreeNode 11 72 8 [1,3,5,7,0,6,0,0,0,2] [] [] t26849 = true := by
  decide +kernel
def t26848 : CertTree := (.dual 8 [(1,p 0x1555520e61e68a41842082102),(1,p 0x5511ce71a2108)] [])
theorem t26848_ok : checkTreeNode 11 72 8 [1,3,5,0,0,6,0,0,0,2] [7] [] t26848 = true := by
  decide +kernel
def t26847 : CertTree := (.conflictDup 0 3 8 10)
theorem t26847_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,0,0,7,2] [] [] t26847 = true := by
  decide +kernel
def t26846 : CertTree := (.advance 1 3 t52392)
theorem t26846_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,0,7,0,2] [] [] t26846 = true := by
  dsimp only [t26846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52392_ok]
  decide +kernel
def t26845 : CertTree := (.advance 1 3 t52391)
theorem t26845_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,7,0,0,2] [] [] t26845 = true := by
  dsimp only [t26845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52391_ok]
  decide +kernel
def t26844 : CertTree := (.advance 1 3 t52390)
theorem t26844_ok : checkTreeNode 11 72 8 [1,3,5,0,6,7,0,0,0,2] [] [] t26844 = true := by
  dsimp only [t26844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52390_ok]
  decide +kernel
def t26843 : CertTree := (.dual 10 [(1,p 0x155554473143988),(1,p 0xaa279a318a),(1,p 0x2a89e318c)] [])
theorem t26843_ok : checkTreeNode 11 72 8 [1,3,5,7,6,0,0,0,0,2] [] [] t26843 = true := by
  decide +kernel
def t26842 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t26842_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,0,0,0,2] [7] [] t26842 = true := by
  decide +kernel
def t11063 : CertTree := (.branch false t26854 [(3,t26855),(4,t26856),(5,t26857),(7,t26858),(8,t26859)])
theorem t11063_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,6,0,0,2] [] [] t11063 = true := by
  dsimp only [t11063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26854_ok,t26855_ok,t26856_ok,t26857_ok,t26858_ok,t26859_ok]
  decide +kernel
def t11062 : CertTree := (.branch false t26848 [(3,t26849),(4,t26850),(6,t26851),(7,t26852),(8,t26853)])
theorem t11062_ok : checkTreeNode 11 72 7 [1,3,5,0,0,6,0,0,0,2] [] [] t11062 = true := by
  dsimp only [t11062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26848_ok,t26849_ok,t26850_ok,t26851_ok,t26852_ok,t26853_ok]
  decide +kernel
def t11061 : CertTree := (.branch false t26842 [(3,t26843),(5,t26844),(6,t26845),(7,t26846),(8,t26847)])
theorem t11061_ok : checkTreeNode 11 72 7 [1,3,5,0,6,0,0,0,0,2] [] [] t11061 = true := by
  dsimp only [t11061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26842_ok,t26843_ok,t26844_ok,t26845_ok,t26846_ok,t26847_ok]
  decide +kernel
end Pure11L72
