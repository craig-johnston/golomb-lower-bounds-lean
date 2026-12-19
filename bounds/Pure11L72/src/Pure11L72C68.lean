import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225981 : CertTree := (.conflictDup 1 3 7 10)
theorem t225981_ok : checkTreeNode 11 72 16 [1,6,15,2,8,3,14,12,4,5] [] [] t225981 = true := by
  decide +kernel
def t225980 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t225980_ok : checkTreeNode 11 72 16 [1,6,0,2,8,3,14,12,4,5] [15] [] t225980 = true := by
  decide +kernel
def t220590 : CertTree := (.conflictDup 3 7 7 10)
theorem t220590_ok : checkTreeNode 11 72 15 [1,6,0,2,10,3,8,14,4,5] [] [] t220590 = true := by
  decide +kernel
def t220589 : CertTree := (.conflictDup 0 3 4 7)
theorem t220589_ok : checkTreeNode 11 72 15 [1,6,14,2,10,3,8,0,4,5] [] [] t220589 = true := by
  decide +kernel
def t220588 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220588_ok : checkTreeNode 11 72 15 [1,6,0,2,10,3,8,0,4,5] [14] [] t220588 = true := by
  decide +kernel
def t220587 : CertTree := (.branch false t225980 [(2,t225981)])
theorem t220587_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,14,12,4,5] [] [] t220587 = true := by
  dsimp only [t220587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225980_ok,t225981_ok]
  decide +kernel
def t220586 : CertTree := (.conflictDup 0 3 7 10)
theorem t220586_ok : checkTreeNode 11 72 15 [1,6,14,2,8,3,0,12,4,5] [] [] t220586 = true := by
  decide +kernel
def t220585 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t220585_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,0,12,4,5] [14] [] t220585 = true := by
  decide +kernel
def t220584 : CertTree := (.conflictDup 4 7 7 10)
theorem t220584_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,12,14,4,5] [] [] t220584 = true := by
  decide +kernel
def t220583 : CertTree := (.conflictDup 0 4 4 7)
theorem t220583_ok : checkTreeNode 11 72 15 [1,6,14,2,8,3,12,0,4,5] [] [] t220583 = true := by
  decide +kernel
def t220582 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220582_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,12,0,4,5] [14] [] t220582 = true := by
  decide +kernel
def t208325 : CertTree := (.conflictDup 1 3 7 9)
theorem t208325_ok : checkTreeNode 11 72 14 [1,11,6,2,0,3,7,13,4,5] [] [] t208325 = true := by
  decide +kernel
def t208324 : CertTree := (.conflictDup 0 3 3 6)
theorem t208324_ok : checkTreeNode 11 72 14 [1,11,6,2,13,3,7,0,4,5] [] [] t208324 = true := by
  decide +kernel
def t208323 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208323_ok : checkTreeNode 11 72 14 [1,11,6,2,0,3,7,0,4,5] [13] [] t208323 = true := by
  decide +kernel
def t208322 : CertTree := (.branch false t220588 [(2,t220589),(7,t220590)])
theorem t208322_ok : checkTreeNode 11 72 14 [1,6,0,2,10,3,8,0,4,5] [] [] t208322 = true := by
  dsimp only [t208322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220588_ok,t220589_ok,t220590_ok]
  decide +kernel
def t208321 : CertTree := (.conflictDup 0 3 7 9)
theorem t208321_ok : checkTreeNode 11 72 14 [1,6,10,2,0,3,8,13,4,5] [] [] t208321 = true := by
  decide +kernel
def t208320 : CertTree := (.conflictDup 1 3 4 6)
theorem t208320_ok : checkTreeNode 11 72 14 [1,6,10,2,13,3,8,0,4,5] [] [] t208320 = true := by
  decide +kernel
def t208319 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208319_ok : checkTreeNode 11 72 14 [1,6,10,2,0,3,8,0,4,5] [13] [] t208319 = true := by
  decide +kernel
def t208318 : CertTree := (.branch false t220585 [(2,t220586),(6,t220587)])
theorem t208318_ok : checkTreeNode 11 72 14 [1,6,0,2,8,3,0,12,4,5] [] [] t208318 = true := by
  dsimp only [t208318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220585_ok,t220586_ok,t220587_ok]
  decide +kernel
def t208317 : CertTree := (.branch false t220582 [(2,t220583),(7,t220584)])
theorem t208317_ok : checkTreeNode 11 72 14 [1,6,0,2,8,3,12,0,4,5] [] [] t208317 = true := by
  dsimp only [t208317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220582_ok,t220583_ok,t220584_ok]
  decide +kernel
def t185197 : CertTree := (.conflictDup 4 6 7 10)
theorem t185197_ok : checkTreeNode 11 72 13 [1,7,0,2,12,3,11,6,4,5] [] [] t185197 = true := by
  decide +kernel
def t185196 : CertTree := (.conflictDup 1 4 6 9)
theorem t185196_ok : checkTreeNode 11 72 13 [1,7,12,2,0,3,11,6,4,5] [] [] t185196 = true := by
  decide +kernel
def t185195 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185195_ok : checkTreeNode 11 72 13 [1,7,0,2,0,3,11,6,4,5] [12] [] t185195 = true := by
  decide +kernel
def t185194 : CertTree := (.conflictDup 5 7 7 10)
theorem t185194_ok : checkTreeNode 11 72 13 [1,7,0,2,11,3,12,6,4,5] [] [] t185194 = true := by
  decide +kernel
def t185193 : CertTree := (.conflictDup 2 4 4 6)
theorem t185193_ok : checkTreeNode 11 72 13 [1,7,12,2,11,3,0,6,4,5] [] [] t185193 = true := by
  decide +kernel
def t185192 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t185192_ok : checkTreeNode 11 72 13 [1,7,0,2,11,3,0,6,4,5] [12] [] t185192 = true := by
  decide +kernel
def t185191 : CertTree := (.conflictDup 5 7 7 10)
theorem t185191_ok : checkTreeNode 11 72 13 [1,7,11,2,0,3,12,6,4,5] [] [] t185191 = true := by
  decide +kernel
def t185190 : CertTree := (.conflictDup 4 6 7 10)
theorem t185190_ok : checkTreeNode 11 72 13 [1,7,11,2,12,3,0,6,4,5] [] [] t185190 = true := by
  decide +kernel
def t185189 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t185189_ok : checkTreeNode 11 72 13 [1,7,11,2,0,3,0,6,4,5] [12] [] t185189 = true := by
  decide +kernel
def t185188 : CertTree := (.branch false t208323 [(4,t208324),(7,t208325)])
theorem t185188_ok : checkTreeNode 11 72 13 [1,11,6,2,0,3,7,0,4,5] [] [] t185188 = true := by
  dsimp only [t185188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208323_ok,t208324_ok,t208325_ok]
  decide +kernel
def t185187 : CertTree := (.conflictDup 3 5 7 9)
theorem t185187_ok : checkTreeNode 11 72 13 [1,6,0,2,12,3,8,10,4,5] [] [] t185187 = true := by
  decide +kernel
def t185186 : CertTree := (.conflictDup 0 3 7 10)
theorem t185186_ok : checkTreeNode 11 72 13 [1,6,12,2,0,3,8,10,4,5] [] [] t185186 = true := by
  decide +kernel
def t185185 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185185_ok : checkTreeNode 11 72 13 [1,6,0,2,0,3,8,10,4,5] [12] [] t185185 = true := by
  decide +kernel
def t185184 : CertTree := (.advance 4 6 t208322)
theorem t185184_ok : checkTreeNode 11 72 13 [1,6,0,2,10,3,8,0,4,5] [] [] t185184 = true := by
  dsimp only [t185184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208322_ok]
  decide +kernel
def t185183 : CertTree := (.branch false t208319 [(4,t208320),(7,t208321)])
theorem t185183_ok : checkTreeNode 11 72 13 [1,6,10,2,0,3,8,0,4,5] [] [] t185183 = true := by
  dsimp only [t185183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208319_ok,t208320_ok,t208321_ok]
  decide +kernel
def t185182 : CertTree := (.advance 3 6 t208318)
theorem t185182_ok : checkTreeNode 11 72 13 [1,6,0,2,8,3,0,12,4,5] [] [] t185182 = true := by
  dsimp only [t185182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208318_ok]
  decide +kernel
def t185181 : CertTree := (.advance 3 6 t208317)
theorem t185181_ok : checkTreeNode 11 72 13 [1,6,0,2,8,3,12,0,4,5] [] [] t185181 = true := by
  dsimp only [t185181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208317_ok]
  decide +kernel
def t185180 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t185180_ok : checkTreeNode 11 72 13 [1,6,12,2,8,3,0,0,4,5] [] [] t185180 = true := by
  decide +kernel
def t185179 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t185179_ok : checkTreeNode 11 72 13 [1,6,0,2,8,3,0,0,4,5] [12] [] t185179 = true := by
  decide +kernel
def t185178 : CertTree := (.conflictDup 4 6 7 10)
theorem t185178_ok : checkTreeNode 11 72 13 [1,7,0,2,12,3,11,5,4,6] [] [] t185178 = true := by
  decide +kernel
def t185177 : CertTree := (.conflictDup 0 3 6 9)
theorem t185177_ok : checkTreeNode 11 72 13 [1,7,12,2,0,3,11,5,4,6] [] [] t185177 = true := by
  decide +kernel
def t185176 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185176_ok : checkTreeNode 11 72 13 [1,7,0,2,0,3,11,5,4,6] [12] [] t185176 = true := by
  decide +kernel
def t185175 : CertTree := (.conflictDup 5 7 7 10)
theorem t185175_ok : checkTreeNode 11 72 13 [1,7,0,2,11,3,12,5,4,6] [] [] t185175 = true := by
  decide +kernel
def t185174 : CertTree := (.conflictDup 2 4 4 6)
theorem t185174_ok : checkTreeNode 11 72 13 [1,7,12,2,11,3,0,5,4,6] [] [] t185174 = true := by
  decide +kernel
def t185173 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185173_ok : checkTreeNode 11 72 13 [1,7,0,2,11,3,0,5,4,6] [12] [] t185173 = true := by
  decide +kernel
def t185172 : CertTree := (.conflictDup 5 7 7 10)
theorem t185172_ok : checkTreeNode 11 72 13 [1,7,11,2,0,3,12,5,4,6] [] [] t185172 = true := by
  decide +kernel
def t185171 : CertTree := (.conflictDup 4 6 7 10)
theorem t185171_ok : checkTreeNode 11 72 13 [1,7,11,2,12,3,0,5,4,6] [] [] t185171 = true := by
  decide +kernel
def t185170 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t185170_ok : checkTreeNode 11 72 13 [1,7,11,2,0,3,0,5,4,6] [12] [] t185170 = true := by
  decide +kernel
def t153364 : CertTree := (.branch false t185195 [(2,t185196),(4,t185197)])
theorem t153364_ok : checkTreeNode 11 72 12 [1,7,0,2,0,3,11,6,4,5] [] [] t153364 = true := by
  dsimp only [t153364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185195_ok,t185196_ok,t185197_ok]
  decide +kernel
def t153363 : CertTree := (.branch false t185192 [(2,t185193),(6,t185194)])
theorem t153363_ok : checkTreeNode 11 72 12 [1,7,0,2,11,3,0,6,4,5] [] [] t153363 = true := by
  dsimp only [t153363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185192_ok,t185193_ok,t185194_ok]
  decide +kernel
def t153362 : CertTree := (.branch false t185189 [(4,t185190),(6,t185191)])
theorem t153362_ok : checkTreeNode 11 72 12 [1,7,11,2,0,3,0,6,4,5] [] [] t153362 = true := by
  dsimp only [t153362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185189_ok,t185190_ok,t185191_ok]
  decide +kernel
def t153361 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t153361_ok : checkTreeNode 11 72 12 [1,7,0,2,0,3,0,6,4,5] [11] [] t153361 = true := by
  decide +kernel
def t153360 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t153360_ok : checkTreeNode 11 72 12 [1,0,6,2,0,3,7,11,4,5] [] [] t153360 = true := by
  decide +kernel
def t153359 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t153359_ok : checkTreeNode 11 72 12 [1,0,6,2,11,3,7,0,4,5] [] [] t153359 = true := by
  decide +kernel
def t153358 : CertTree := (.advance 0 2 t185188)
theorem t153358_ok : checkTreeNode 11 72 12 [1,11,6,2,0,3,7,0,4,5] [] [] t153358 = true := by
  dsimp only [t153358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185188_ok]
  decide +kernel
def t153357 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153357_ok : checkTreeNode 11 72 12 [1,0,6,2,0,3,7,0,4,5] [11] [] t153357 = true := by
  decide +kernel
def t153356 : CertTree := (.conflictDup 3 5 5 7)
theorem t153356_ok : checkTreeNode 11 72 12 [1,6,0,2,11,3,10,8,4,5] [] [] t153356 = true := by
  decide +kernel
def t153355 : CertTree := (.conflictDup 1 3 7 10)
theorem t153355_ok : checkTreeNode 11 72 12 [1,6,11,2,0,3,10,8,4,5] [] [] t153355 = true := by
  decide +kernel
def t153354 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153354_ok : checkTreeNode 11 72 12 [1,6,0,2,0,3,10,8,4,5] [11] [] t153354 = true := by
  decide +kernel
def t153353 : CertTree := (.branch false t185185 [(2,t185186),(4,t185187)])
theorem t153353_ok : checkTreeNode 11 72 12 [1,6,0,2,0,3,8,10,4,5] [] [] t153353 = true := by
  dsimp only [t153353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185185_ok,t185186_ok,t185187_ok]
  decide +kernel
def t153352 : CertTree := (.advance 3 5 t185184)
theorem t153352_ok : checkTreeNode 11 72 12 [1,6,0,2,10,3,8,0,4,5] [] [] t153352 = true := by
  dsimp only [t153352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185184_ok]
  decide +kernel
def t153351 : CertTree := (.advance 2 4 t185183)
theorem t153351_ok : checkTreeNode 11 72 12 [1,6,10,2,0,3,8,0,4,5] [] [] t153351 = true := by
  dsimp only [t153351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185183_ok]
  decide +kernel
def t153350 : CertTree := (.branch false t185179 [(2,t185180),(6,t185181),(7,t185182)])
theorem t153350_ok : checkTreeNode 11 72 12 [1,6,0,2,8,3,0,0,4,5] [] [] t153350 = true := by
  dsimp only [t153350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185179_ok,t185180_ok,t185181_ok,t185182_ok]
  decide +kernel
def t153349 : CertTree := (.conflictDup 0 3 7 9)
theorem t153349_ok : checkTreeNode 11 72 12 [1,6,8,2,0,3,0,11,4,5] [] [] t153349 = true := by
  decide +kernel
def t153348 : CertTree := (.conflictDup 1 3 5 7)
theorem t153348_ok : checkTreeNode 11 72 12 [1,6,8,2,0,3,11,0,4,5] [] [] t153348 = true := by
  decide +kernel
def t153347 : CertTree := (.conflictDup 1 3 4 6)
theorem t153347_ok : checkTreeNode 11 72 12 [1,6,8,2,11,3,0,0,4,5] [] [] t153347 = true := by
  decide +kernel
def t153346 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t153346_ok : checkTreeNode 11 72 12 [1,6,8,2,0,3,0,0,4,5] [11] [] t153346 = true := by
  decide +kernel
def t153345 : CertTree := (.branch false t185176 [(2,t185177),(4,t185178)])
theorem t153345_ok : checkTreeNode 11 72 12 [1,7,0,2,0,3,11,5,4,6] [] [] t153345 = true := by
  dsimp only [t153345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185176_ok,t185177_ok,t185178_ok]
  decide +kernel
def t153344 : CertTree := (.branch false t185173 [(2,t185174),(6,t185175)])
theorem t153344_ok : checkTreeNode 11 72 12 [1,7,0,2,11,3,0,5,4,6] [] [] t153344 = true := by
  dsimp only [t153344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185173_ok,t185174_ok,t185175_ok]
  decide +kernel
def t153343 : CertTree := (.branch false t185170 [(4,t185171),(6,t185172)])
theorem t153343_ok : checkTreeNode 11 72 12 [1,7,11,2,0,3,0,5,4,6] [] [] t153343 = true := by
  dsimp only [t153343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185170_ok,t185171_ok,t185172_ok]
  decide +kernel
def t153342 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t153342_ok : checkTreeNode 11 72 12 [1,7,0,2,0,3,0,5,4,6] [11] [] t153342 = true := by
  decide +kernel
def t115520 : CertTree := (.branch false t153361 [(2,t153362),(4,t153363),(6,t153364)])
theorem t115520_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,0,6,4,5] [] [] t115520 = true := by
  dsimp only [t115520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153361_ok,t153362_ok,t153363_ok,t153364_ok]
  decide +kernel
def t115519 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t115519_ok : checkTreeNode 11 72 11 [1,0,6,2,0,3,10,7,4,5] [] [] t115519 = true := by
  decide +kernel
def t115518 : CertTree := (.dual 10002 [(294,p 0xa94730939441c81ce31a3082),(1177,p 0x1320e6122082)] [])
theorem t115518_ok : checkTreeNode 11 72 11 [1,0,6,2,10,3,0,7,4,5] [] [] t115518 = true := by
  decide +kernel
def t115517 : CertTree := (.conflictDup 1 3 7 10)
theorem t115517_ok : checkTreeNode 11 72 11 [1,10,6,2,0,3,0,7,4,5] [] [] t115517 = true := by
  decide +kernel
def t115516 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t115516_ok : checkTreeNode 11 72 11 [1,0,6,2,0,3,0,7,4,5] [10] [] t115516 = true := by
  decide +kernel
def t115515 : CertTree := (.branch false t153357 [(1,t153358),(4,t153359),(7,t153360)])
theorem t115515_ok : checkTreeNode 11 72 11 [1,0,6,2,0,3,7,0,4,5] [] [] t115515 = true := by
  dsimp only [t115515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153357_ok,t153358_ok,t153359_ok,t153360_ok]
  decide +kernel
def t115514 : CertTree := (.branch false t153354 [(2,t153355),(4,t153356)])
theorem t115514_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,10,8,4,5] [] [] t115514 = true := by
  dsimp only [t115514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153354_ok,t153355_ok,t153356_ok]
  decide +kernel
def t115513 : CertTree := (.conflictDup 3 5 7 9)
theorem t115513_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,0,8,4,5] [] [] t115513 = true := by
  decide +kernel
def t115512 : CertTree := (.conflictDup 0 3 7 10)
theorem t115512_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,0,8,4,5] [] [] t115512 = true := by
  decide +kernel
def t115511 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t115511_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,0,8,4,5] [10] [] t115511 = true := by
  decide +kernel
def t115510 : CertTree := (.advance 5 7 t153353)
theorem t115510_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,8,10,4,5] [] [] t115510 = true := by
  dsimp only [t115510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153353_ok]
  decide +kernel
def t115509 : CertTree := (.advance 5 7 t153352)
theorem t115509_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,8,0,4,5] [] [] t115509 = true := by
  dsimp only [t115509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153352_ok]
  decide +kernel
def t115508 : CertTree := (.advance 5 7 t153351)
theorem t115508_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,8,0,4,5] [] [] t115508 = true := by
  dsimp only [t115508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153351_ok]
  decide +kernel
def t115507 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115507_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,8,0,4,5] [10] [] t115507 = true := by
  decide +kernel
def t115506 : CertTree := (.advance 4 6 t153350)
theorem t115506_ok : checkTreeNode 11 72 11 [1,6,0,2,8,3,0,0,4,5] [] [] t115506 = true := by
  dsimp only [t115506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153350_ok]
  decide +kernel
def t115505 : CertTree := (.branch false t153346 [(4,t153347),(6,t153348),(7,t153349)])
theorem t115505_ok : checkTreeNode 11 72 11 [1,6,8,2,0,3,0,0,4,5] [] [] t115505 = true := by
  dsimp only [t115505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153346_ok,t153347_ok,t153348_ok,t153349_ok]
  decide +kernel
def t115504 : CertTree := (.branch false t153342 [(2,t153343),(4,t153344),(6,t153345)])
theorem t115504_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,0,5,4,6] [] [] t115504 = true := by
  dsimp only [t115504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153342_ok,t153343_ok,t153344_ok,t153345_ok]
  decide +kernel
def t115503 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t115503_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,10,5,4,8] [] [] t115503 = true := by
  decide +kernel
def t115502 : CertTree := (.conflictDup 3 5 8 10)
theorem t115502_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,0,5,4,8] [] [] t115502 = true := by
  decide +kernel
def t115501 : CertTree := (.conflictDup 2 4 8 10)
theorem t115501_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,0,5,4,8] [] [] t115501 = true := by
  decide +kernel
def t115500 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115500_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,0,5,4,8] [10] [] t115500 = true := by
  decide +kernel
def t77005 : CertTree := (.advance 7 9 t115520)
theorem t77005_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,0,6,4,5] [] [] t77005 = true := by
  dsimp only [t77005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115520_ok]
  decide +kernel
def t77004 : CertTree := (.branch false t115516 [(1,t115517),(4,t115518),(6,t115519)])
theorem t77004_ok : checkTreeNode 11 72 10 [1,0,6,2,0,3,0,7,4,5] [] [] t77004 = true := by
  dsimp only [t77004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115516_ok,t115517_ok,t115518_ok,t115519_ok]
  decide +kernel
def t77003 : CertTree := (.advance 5 7 t115515)
theorem t77003_ok : checkTreeNode 11 72 10 [1,0,6,2,0,3,7,0,4,5] [] [] t77003 = true := by
  dsimp only [t77003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115515_ok]
  decide +kernel
def t77002 : CertTree := (.branch false t115511 [(2,t115512),(4,t115513),(6,t115514)])
theorem t77002_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,0,8,4,5] [] [] t77002 = true := by
  dsimp only [t77002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115511_ok,t115512_ok,t115513_ok,t115514_ok]
  decide +kernel
def t77001 : CertTree := (.branch false t115507 [(2,t115508),(4,t115509),(7,t115510)])
theorem t77001_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,8,0,4,5] [] [] t77001 = true := by
  dsimp only [t77001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115507_ok,t115508_ok,t115509_ok,t115510_ok]
  decide +kernel
def t77000 : CertTree := (.advance 3 5 t115506)
theorem t77000_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,0,0,4,5] [] [] t77000 = true := by
  dsimp only [t77000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115506_ok]
  decide +kernel
def t76999 : CertTree := (.advance 2 4 t115505)
theorem t76999_ok : checkTreeNode 11 72 10 [1,6,8,2,0,3,0,0,4,5] [] [] t76999 = true := by
  dsimp only [t76999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115505_ok]
  decide +kernel
def t76998 : CertTree := (.advance 8 10 t115504)
theorem t76998_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,0,5,4,6] [] [] t76998 = true := by
  dsimp only [t76998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115504_ok]
  decide +kernel
def t76997 : CertTree := (.branch false t115500 [(2,t115501),(4,t115502),(6,t115503)])
theorem t76997_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,0,5,4,8] [] [] t76997 = true := by
  dsimp only [t76997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115500_ok,t115501_ok,t115502_ok,t115503_ok]
  decide +kernel
def t76996 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76996_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,8,9,4,6] [] [] t76996 = true := by
  decide +kernel
def t76995 : CertTree := (.conflictDup 3 5 5 7)
theorem t76995_ok : checkTreeNode 11 72 10 [1,0,5,2,9,3,8,0,4,6] [] [] t76995 = true := by
  decide +kernel
def t76994 : CertTree := (.conflictDup 0 2 8 10)
theorem t76994_ok : checkTreeNode 11 72 10 [1,9,5,2,0,3,8,0,4,6] [] [] t76994 = true := by
  decide +kernel
def t76993 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76993_ok : checkTreeNode 11 72 10 [1,0,5,2,0,3,8,0,4,6] [9] [] t76993 = true := by
  decide +kernel
def t76992 : CertTree := (.conflictDup 5 7 7 9)
theorem t76992_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,9,8,4,7] [] [] t76992 = true := by
  decide +kernel
def t76991 : CertTree := (.conflictDup 3 5 8 10)
theorem t76991_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,0,8,4,7] [] [] t76991 = true := by
  decide +kernel
def t76990 : CertTree := (.conflictDup 2 4 8 10)
theorem t76990_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,0,8,4,7] [] [] t76990 = true := by
  decide +kernel
def t76989 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76989_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,0,8,4,7] [9] [] t76989 = true := by
  decide +kernel
def t76988 : CertTree := (.conflictDup 5 7 8 10)
theorem t76988_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,9,7,4,8] [] [] t76988 = true := by
  decide +kernel
def t76987 : CertTree := (.conflictDup 4 6 8 10)
theorem t76987_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,0,7,4,8] [] [] t76987 = true := by
  decide +kernel
def t76986 : CertTree := (.conflictDup 2 4 7 9)
theorem t76986_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,0,7,4,8] [] [] t76986 = true := by
  decide +kernel
def t76985 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76985_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,0,7,4,8] [9] [] t76985 = true := by
  decide +kernel
def t76984 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t76984_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,7,9,4,8] [] [] t76984 = true := by
  decide +kernel
def t76983 : CertTree := (.conflictDup 4 6 8 10)
theorem t76983_ok : checkTreeNode 11 72 10 [1,5,0,2,9,3,7,0,4,8] [] [] t76983 = true := by
  decide +kernel
def t76982 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t76982_ok : checkTreeNode 11 72 10 [1,5,9,2,0,3,7,0,4,8] [] [] t76982 = true := by
  decide +kernel
def t76981 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76981_ok : checkTreeNode 11 72 10 [1,5,0,2,0,3,7,0,4,8] [9] [] t76981 = true := by
  decide +kernel
def t43902 : CertTree := (.advance 8 10 t77005)
theorem t43902_ok : checkTreeNode 11 72 9 [1,7,0,2,0,3,0,6,4,5] [] [] t43902 = true := by
  dsimp only [t43902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77005_ok]
  decide +kernel
def t43901 : CertTree := (.advance 8 10 t77004)
theorem t43901_ok : checkTreeNode 11 72 9 [1,0,6,2,0,3,0,7,4,5] [] [] t43901 = true := by
  dsimp only [t43901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77004_ok]
  decide +kernel
def t43900 : CertTree := (.advance 8 10 t77003)
theorem t43900_ok : checkTreeNode 11 72 9 [1,0,6,2,0,3,7,0,4,5] [] [] t43900 = true := by
  dsimp only [t43900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77003_ok]
  decide +kernel
def t43899 : CertTree := (.advance 8 10 t77002)
theorem t43899_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,8,4,5] [] [] t43899 = true := by
  dsimp only [t43899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77002_ok]
  decide +kernel
def t43898 : CertTree := (.advance 8 10 t77001)
theorem t43898_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,8,0,4,5] [] [] t43898 = true := by
  dsimp only [t43898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77001_ok]
  decide +kernel
def t43897 : CertTree := (.advance 8 10 t77000)
theorem t43897_ok : checkTreeNode 11 72 9 [1,6,0,2,8,3,0,0,4,5] [] [] t43897 = true := by
  dsimp only [t43897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77000_ok]
  decide +kernel
def t43896 : CertTree := (.advance 8 10 t76999)
theorem t43896_ok : checkTreeNode 11 72 9 [1,6,8,2,0,3,0,0,4,5] [] [] t43896 = true := by
  dsimp only [t43896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76999_ok]
  decide +kernel
def t43895 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t43895_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,0,4,5] [8] [] t43895 = true := by
  decide +kernel
def t43894 : CertTree := (.advance 7 9 t76998)
theorem t43894_ok : checkTreeNode 11 72 9 [1,7,0,2,0,3,0,5,4,6] [] [] t43894 = true := by
  dsimp only [t43894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76998_ok]
  decide +kernel
def t43893 : CertTree := (.advance 7 9 t76997)
theorem t43893_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,5,4,8] [] [] t43893 = true := by
  dsimp only [t43893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76997_ok]
  decide +kernel
def t43892 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43892_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,8,5,4,0] [] [] t43892 = true := by
  decide +kernel
def t43891 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730839441c834618830c2),(6667,p 0x5294)] [])
theorem t43891_ok : checkTreeNode 11 72 9 [1,6,0,2,8,3,0,5,4,0] [] [] t43891 = true := by
  decide +kernel
def t43890 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43890_ok : checkTreeNode 11 72 9 [1,6,8,2,0,3,0,5,4,0] [] [] t43890 = true := by
  decide +kernel
def t43889 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43889_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,5,4,0] [8] [] t43889 = true := by
  decide +kernel
def t43888 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t43888_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,0,8,4,6] [] [] t43888 = true := by
  decide +kernel
def t43887 : CertTree := (.branch false t76993 [(1,t76994),(4,t76995),(7,t76996)])
theorem t43887_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,8,0,4,6] [] [] t43887 = true := by
  dsimp only [t43887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76993_ok,t76994_ok,t76995_ok,t76996_ok]
  decide +kernel
def t43886 : CertTree := (.conflictDup 3 5 8 10)
theorem t43886_ok : checkTreeNode 11 72 9 [1,0,5,2,8,3,0,0,4,6] [] [] t43886 = true := by
  decide +kernel
def t43885 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t43885_ok : checkTreeNode 11 72 9 [1,8,5,2,0,3,0,0,4,6] [] [] t43885 = true := by
  decide +kernel
def t43884 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43884_ok : checkTreeNode 11 72 9 [1,0,5,2,0,3,0,0,4,6] [8] [] t43884 = true := by
  decide +kernel
def t43883 : CertTree := (.branch false t76989 [(2,t76990),(4,t76991),(6,t76992)])
theorem t43883_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,8,4,7] [] [] t43883 = true := by
  dsimp only [t43883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76989_ok,t76990_ok,t76991_ok,t76992_ok]
  decide +kernel
def t43882 : CertTree := (.conflictDup 5 7 8 10)
theorem t43882_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,8,0,4,7] [] [] t43882 = true := by
  decide +kernel
def t43881 : CertTree := (.conflictDup 4 6 8 10)
theorem t43881_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,0,0,4,7] [] [] t43881 = true := by
  decide +kernel
def t43880 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t43880_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,0,0,4,7] [] [] t43880 = true := by
  decide +kernel
def t43879 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43879_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,0,4,7] [8] [] t43879 = true := by
  decide +kernel
def t43878 : CertTree := (.branch false t76985 [(2,t76986),(4,t76987),(6,t76988)])
theorem t43878_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,7,4,8] [] [] t43878 = true := by
  dsimp only [t43878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76985_ok,t76986_ok,t76987_ok,t76988_ok]
  decide +kernel
def t43877 : CertTree := (.conflictDup 5 7 7 9)
theorem t43877_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,8,7,4,0] [] [] t43877 = true := by
  decide +kernel
def t43876 : CertTree := (.conflictDup 4 6 7 9)
theorem t43876_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,0,7,4,0] [] [] t43876 = true := by
  decide +kernel
def t43875 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t43875_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,0,7,4,0] [] [] t43875 = true := by
  decide +kernel
def t43874 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43874_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,0,7,4,0] [8] [] t43874 = true := by
  decide +kernel
def t43873 : CertTree := (.branch false t76981 [(2,t76982),(4,t76983),(7,t76984)])
theorem t43873_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,7,0,4,8] [] [] t43873 = true := by
  dsimp only [t43873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76981_ok,t76982_ok,t76983_ok,t76984_ok]
  decide +kernel
def t43872 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t43872_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,7,8,4,0] [] [] t43872 = true := by
  decide +kernel
def t43871 : CertTree := (.conflictDup 3 5 5 7)
theorem t43871_ok : checkTreeNode 11 72 9 [1,5,0,2,8,3,7,0,4,0] [] [] t43871 = true := by
  decide +kernel
def t43870 : CertTree := (.conflictDup 2 4 5 7)
theorem t43870_ok : checkTreeNode 11 72 9 [1,5,8,2,0,3,7,0,4,0] [] [] t43870 = true := by
  decide +kernel
def t43869 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43869_ok : checkTreeNode 11 72 9 [1,5,0,2,0,3,7,0,4,0] [8] [] t43869 = true := by
  decide +kernel
def t21425 : CertTree := (.conflictDup 5 7 7 9)
theorem t21425_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,7,6,4,5] [] [] t21425 = true := by
  decide +kernel
def t21424 : CertTree := (.conflictDup 3 5 8 10)
theorem t21424_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,0,6,4,5] [] [] t21424 = true := by
  decide +kernel
def t21423 : CertTree := (.conflictDup 2 4 8 10)
theorem t21423_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,0,6,4,5] [] [] t21423 = true := by
  decide +kernel
def t21422 : CertTree := (.advance 0 2 t43902)
theorem t21422_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,0,6,4,5] [] [] t21422 = true := by
  dsimp only [t21422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43902_ok]
  decide +kernel
def t21421 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21421_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,0,6,4,5] [7] [] t21421 = true := by
  decide +kernel
def t21420 : CertTree := (.advance 2 4 t43901)
theorem t21420_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,0,7,4,5] [] [] t21420 = true := by
  dsimp only [t21420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43901_ok]
  decide +kernel
def t21419 : CertTree := (.advance 2 4 t43900)
theorem t21419_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,7,0,4,5] [] [] t21419 = true := by
  dsimp only [t21419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43900_ok]
  decide +kernel
def t21418 : CertTree := (.conflictDup 3 5 8 10)
theorem t21418_ok : checkTreeNode 11 72 8 [1,0,6,2,7,3,0,0,4,5] [] [] t21418 = true := by
  decide +kernel
def t21417 : CertTree := (.conflictDup 0 2 2 4)
theorem t21417_ok : checkTreeNode 11 72 8 [1,7,6,2,0,3,0,0,4,5] [] [] t21417 = true := by
  decide +kernel
def t21416 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21416_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,0,0,4,5] [7] [] t21416 = true := by
  decide +kernel
def t21415 : CertTree := (.branch false t43895 [(2,t43896),(4,t43897),(6,t43898),(7,t43899)])
theorem t21415_ok : checkTreeNode 11 72 8 [1,6,0,2,0,3,0,0,4,5] [] [] t21415 = true := by
  dsimp only [t21415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43895_ok,t43896_ok,t43897_ok,t43898_ok,t43899_ok]
  decide +kernel
def t21414 : CertTree := (.conflictDup 5 7 8 10)
theorem t21414_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,7,5,4,6] [] [] t21414 = true := by
  decide +kernel
def t21413 : CertTree := (.conflictDup 4 6 8 10)
theorem t21413_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,0,5,4,6] [] [] t21413 = true := by
  decide +kernel
def t21412 : CertTree := (.conflictDup 2 4 7 9)
theorem t21412_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,0,5,4,6] [] [] t21412 = true := by
  decide +kernel
def t21411 : CertTree := (.advance 0 2 t43894)
theorem t21411_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,0,5,4,6] [] [] t21411 = true := by
  dsimp only [t21411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43894_ok]
  decide +kernel
def t21410 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21410_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,0,5,4,6] [7] [] t21410 = true := by
  decide +kernel
def t21409 : CertTree := (.branch false t43889 [(2,t43890),(4,t43891),(6,t43892),(9,t43893)])
theorem t21409_ok : checkTreeNode 11 72 8 [1,6,0,2,0,3,0,5,4,0] [] [] t21409 = true := by
  dsimp only [t21409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43889_ok,t43890_ok,t43891_ok,t43892_ok,t43893_ok]
  decide +kernel
def t21408 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t21408_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,5,7,4,6] [] [] t21408 = true := by
  decide +kernel
def t21407 : CertTree := (.conflictDup 4 6 8 10)
theorem t21407_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,5,0,4,6] [] [] t21407 = true := by
  decide +kernel
def t21406 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t21406_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,5,0,4,6] [] [] t21406 = true := by
  decide +kernel
def t21405 : CertTree := (.conflictDup 0 2 5 7)
theorem t21405_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,5,0,4,6] [] [] t21405 = true := by
  decide +kernel
def t21404 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t21404_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,5,0,4,6] [7] [] t21404 = true := by
  decide +kernel
def t21403 : CertTree := (.branch false t43884 [(1,t43885),(4,t43886),(6,t43887),(7,t43888)])
theorem t21403_ok : checkTreeNode 11 72 8 [1,0,5,2,0,3,0,0,4,6] [] [] t21403 = true := by
  dsimp only [t21403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43884_ok,t43885_ok,t43886_ok,t43887_ok,t43888_ok]
  decide +kernel
def t21402 : CertTree := (.branch false t43879 [(2,t43880),(4,t43881),(6,t43882),(7,t43883)])
theorem t21402_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,0,4,7] [] [] t21402 = true := by
  dsimp only [t21402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43879_ok,t43880_ok,t43881_ok,t43882_ok,t43883_ok]
  decide +kernel
def t21401 : CertTree := (.branch false t43874 [(2,t43875),(4,t43876),(6,t43877),(9,t43878)])
theorem t21401_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,7,4,0] [] [] t21401 = true := by
  dsimp only [t21401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43874_ok,t43875_ok,t43876_ok,t43877_ok,t43878_ok]
  decide +kernel
def t21400 : CertTree := (.branch false t43869 [(2,t43870),(4,t43871),(7,t43872),(9,t43873)])
theorem t21400_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,7,0,4,0] [] [] t21400 = true := by
  dsimp only [t21400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43869_ok,t43870_ok,t43871_ok,t43872_ok,t43873_ok]
  decide +kernel
def t21399 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730839441c834618830c2),(834,p 0x294a2239ce),(833,p 0xa5284210)] [])
theorem t21399_ok : checkTreeNode 11 72 8 [1,5,0,2,7,3,0,0,4,0] [] [] t21399 = true := by
  decide +kernel
def t21398 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t21398_ok : checkTreeNode 11 72 8 [1,5,7,2,0,3,0,0,4,0] [] [] t21398 = true := by
  decide +kernel
def t21397 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t21397_ok : checkTreeNode 11 72 8 [1,5,0,2,0,3,0,0,4,0] [7] [] t21397 = true := by
  decide +kernel
def t7963 : CertTree := (.branch false t21421 [(1,t21422),(2,t21423),(4,t21424),(6,t21425)])
theorem t7963_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,6,4,5] [] [] t7963 = true := by
  dsimp only [t7963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21421_ok,t21422_ok,t21423_ok,t21424_ok,t21425_ok]
  decide +kernel
def t7962 : CertTree := (.conflictDup 5 7 8 10)
theorem t7962_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,6,0,4,5] [] [] t7962 = true := by
  decide +kernel
def t7961 : CertTree := (.conflictDup 4 6 8 10)
theorem t7961_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,0,0,4,5] [] [] t7961 = true := by
  decide +kernel
def t7960 : CertTree := (.branch false t21416 [(1,t21417),(4,t21418),(6,t21419),(7,t21420)])
theorem t7960_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,0,0,4,5] [] [] t7960 = true := by
  dsimp only [t7960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21416_ok,t21417_ok,t21418_ok,t21419_ok,t21420_ok]
  decide +kernel
def t7959 : CertTree := (.advance 0 2 t21415)
theorem t7959_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,0,0,4,5] [] [] t7959 = true := by
  dsimp only [t7959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21415_ok]
  decide +kernel
def t7958 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t7958_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,0,4,5] [6] [] t7958 = true := by
  decide +kernel
def t7957 : CertTree := (.branch false t21410 [(1,t21411),(2,t21412),(4,t21413),(6,t21414)])
theorem t7957_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,5,4,6] [] [] t7957 = true := by
  dsimp only [t7957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21410_ok,t21411_ok,t21412_ok,t21413_ok,t21414_ok]
  decide +kernel
def t7956 : CertTree := (.conflictDup 5 7 7 9)
theorem t7956_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,6,5,4,0] [] [] t7956 = true := by
  decide +kernel
def t7955 : CertTree := (.conflictDup 4 6 7 9)
theorem t7955_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,0,5,4,0] [] [] t7955 = true := by
  decide +kernel
def t7954 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7954_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,0,5,4,0] [] [] t7954 = true := by
  decide +kernel
def t7953 : CertTree := (.advance 0 2 t21409)
theorem t7953_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,0,5,4,0] [] [] t7953 = true := by
  dsimp only [t7953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21409_ok]
  decide +kernel
def t7952 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t7952_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,5,4,0] [6] [] t7952 = true := by
  decide +kernel
def t7951 : CertTree := (.branch false t21404 [(1,t21405),(2,t21406),(4,t21407),(7,t21408)])
theorem t7951_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,5,0,4,6] [] [] t7951 = true := by
  dsimp only [t7951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21404_ok,t21405_ok,t21406_ok,t21407_ok,t21408_ok]
  decide +kernel
def t7950 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t7950_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,5,6,4,0] [] [] t7950 = true := by
  decide +kernel
def t7949 : CertTree := (.conflictDup 3 5 5 7)
theorem t7949_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,5,0,4,0] [] [] t7949 = true := by
  decide +kernel
def t7948 : CertTree := (.conflictDup 2 4 5 7)
theorem t7948_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,5,0,4,0] [] [] t7948 = true := by
  decide +kernel
def t7947 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394834418820c2),(2,p 0x5294)] [])
theorem t7947_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,5,0,4,0] [] [] t7947 = true := by
  decide +kernel
def t7946 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t7946_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,5,0,4,0] [6] [] t7946 = true := by
  decide +kernel
def t7945 : CertTree := (.advance 2 4 t21403)
theorem t7945_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,0,0,4,6] [] [] t7945 = true := by
  dsimp only [t7945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21403_ok]
  decide +kernel
def t7944 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7944_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,0,6,4,0] [] [] t7944 = true := by
  decide +kernel
def t7943 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t7943_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,6,0,4,0] [] [] t7943 = true := by
  decide +kernel
def t7942 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t7942_ok : checkTreeNode 11 72 7 [1,0,5,2,6,3,0,0,4,0] [] [] t7942 = true := by
  decide +kernel
def t7941 : CertTree := (.conflictDup 0 2 2 4)
theorem t7941_ok : checkTreeNode 11 72 7 [1,6,5,2,0,3,0,0,4,0] [] [] t7941 = true := by
  decide +kernel
def t7940 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t7940_ok : checkTreeNode 11 72 7 [1,0,5,2,0,3,0,0,4,0] [6] [] t7940 = true := by
  decide +kernel
def t7939 : CertTree := (.branch false t21397 [(2,t21398),(4,t21399),(6,t21400),(7,t21401),(9,t21402)])
theorem t7939_ok : checkTreeNode 11 72 7 [1,5,0,2,0,3,0,0,4,0] [] [] t7939 = true := by
  dsimp only [t7939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21397_ok,t21398_ok,t21399_ok,t21400_ok,t21401_ok,t21402_ok]
  decide +kernel
def t2296 : CertTree := (.branch false t7958 [(1,t7959),(2,t7960),(4,t7961),(6,t7962),(7,t7963)])
theorem t2296_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,0,4,5] [] [] t2296 = true := by
  dsimp only [t2296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7958_ok,t7959_ok,t7960_ok,t7961_ok,t7962_ok,t7963_ok]
  decide +kernel
def t2295 : CertTree := (.branch false t7952 [(1,t7953),(2,t7954),(4,t7955),(6,t7956),(9,t7957)])
theorem t2295_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,5,4,0] [] [] t2295 = true := by
  dsimp only [t2295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7952_ok,t7953_ok,t7954_ok,t7955_ok,t7956_ok,t7957_ok]
  decide +kernel
def t2294 : CertTree := (.branch false t7946 [(1,t7947),(2,t7948),(4,t7949),(7,t7950),(9,t7951)])
theorem t2294_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,5,0,4,0] [] [] t2294 = true := by
  dsimp only [t2294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7946_ok,t7947_ok,t7948_ok,t7949_ok,t7950_ok,t7951_ok]
  decide +kernel
def t2293 : CertTree := (.dual 10004 [(650,p 0x2a529255528e612728939069a3082),(73,p 0x2a529254f1ce60e728739069a3082),(606,p 0x2a52924c739c48a1082),(58,p 0xa94a48942048a1082),(607,p 0x1529490a1082)] [])
theorem t2293_ok : checkTreeNode 11 72 6 [1,0,0,2,5,3,0,0,4,0] [] [] t2293 = true := by
  decide +kernel
def t2292 : CertTree := (.branch false t7940 [(1,t7941),(4,t7942),(6,t7943),(7,t7944),(9,t7945)])
theorem t2292_ok : checkTreeNode 11 72 6 [1,0,5,2,0,3,0,0,4,0] [] [] t2292 = true := by
  dsimp only [t2292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7940_ok,t7941_ok,t7942_ok,t7943_ok,t7944_ok,t7945_ok]
  decide +kernel
def t2291 : CertTree := (.advance 0 2 t7939)
theorem t2291_ok : checkTreeNode 11 72 6 [1,5,0,2,0,3,0,0,4,0] [] [] t2291 = true := by
  dsimp only [t2291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7939_ok]
  decide +kernel
def t2290 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t2290_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,0,4,0] [5] [] t2290 = true := by
  decide +kernel
def t473 : CertTree := (.dual 30 [(1,p 0xaaaa9483954472906962882),(2,p 0xaaaa9483913c62905922082),(2,p 0x2aa94840f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t473_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,3,0,0,0] [4] [] t473 = true := by
  decide +kernel
def t471 : CertTree := (.branch false t2290 [(1,t2291),(2,t2292),(4,t2293),(6,t2294),(7,t2295),(9,t2296)])
theorem t471_ok : checkTreeNode 11 72 5 [1,0,0,2,0,3,0,0,4,0] [] [] t471 = true := by
  dsimp only [t471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2290_ok,t2291_ok,t2292_ok,t2293_ok,t2294_ok,t2295_ok,t2296_ok]
  decide +kernel
end Pure11L72
