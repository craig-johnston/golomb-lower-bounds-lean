import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230109 : CertTree := (.conflictDup 3 5 7 10)
theorem t230109_ok : checkTreeNode 11 72 18 [1,7,4,17,5,10,3,6,14,2] [] [] t230109 = true := by
  decide +kernel
def t230108 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230108_ok : checkTreeNode 11 72 18 [1,7,4,0,5,10,3,6,14,2] [17] [] t230108 = true := by
  decide +kernel
def t229265 : CertTree := (.branch false t230108 [(3,t230109)])
theorem t229265_ok : checkTreeNode 11 72 17 [1,7,4,0,5,10,3,6,14,2] [] [] t229265 = true := by
  dsimp only [t229265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230108_ok,t230109_ok]
  decide +kernel
def t229264 : CertTree := (.conflictDup 0 5 7 10)
theorem t229264_ok : checkTreeNode 11 72 17 [1,5,4,13,7,8,3,16,12,2] [] [] t229264 = true := by
  decide +kernel
def t229263 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t229263_ok : checkTreeNode 11 72 17 [1,5,4,13,7,8,3,0,12,2] [16] [] t229263 = true := by
  decide +kernel
def t227230 : CertTree := (.conflictDup 0 4 7 9)
theorem t227230_ok : checkTreeNode 11 72 16 [1,9,4,7,5,0,3,15,6,2] [] [] t227230 = true := by
  decide +kernel
def t227229 : CertTree := (.conflictDup 1 4 4 6)
theorem t227229_ok : checkTreeNode 11 72 16 [1,9,4,7,5,15,3,0,6,2] [] [] t227229 = true := by
  decide +kernel
def t227228 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t227228_ok : checkTreeNode 11 72 16 [1,9,4,7,5,0,3,0,6,2] [15] [] t227228 = true := by
  decide +kernel
def t227227 : CertTree := (.advance 8 10 t229265)
theorem t227227_ok : checkTreeNode 11 72 16 [1,7,4,0,5,10,3,6,14,2] [] [] t227227 = true := by
  dsimp only [t227227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229265_ok]
  decide +kernel
def t227226 : CertTree := (.branch false t229263 [(7,t229264)])
theorem t227226_ok : checkTreeNode 11 72 16 [1,5,4,13,7,8,3,0,12,2] [] [] t227226 = true := by
  dsimp only [t227226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229263_ok,t229264_ok]
  decide +kernel
def t223389 : CertTree := (.branch false t227228 [(5,t227229),(7,t227230)])
theorem t223389_ok : checkTreeNode 11 72 15 [1,9,4,7,5,0,3,0,6,2] [] [] t223389 = true := by
  dsimp only [t223389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227228_ok,t227229_ok,t227230_ok]
  decide +kernel
def t223388 : CertTree := (.advance 4 6 t227227)
theorem t223388_ok : checkTreeNode 11 72 15 [1,7,4,0,5,10,3,6,14,2] [] [] t223388 = true := by
  dsimp only [t223388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227227_ok]
  decide +kernel
def t223387 : CertTree := (.conflictDup 3 5 5 8)
theorem t223387_ok : checkTreeNode 11 72 15 [1,7,4,14,5,10,3,6,0,2] [] [] t223387 = true := by
  decide +kernel
def t223386 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t223386_ok : checkTreeNode 11 72 15 [1,7,4,0,5,10,3,6,0,2] [14] [] t223386 = true := by
  decide +kernel
def t223385 : CertTree := (.advance 4 6 t227226)
theorem t223385_ok : checkTreeNode 11 72 15 [1,5,4,13,7,8,3,0,12,2] [] [] t223385 = true := by
  dsimp only [t223385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227226_ok]
  decide +kernel
def t214337 : CertTree := (.conflictDup 4 6 6 10)
theorem t214337_ok : checkTreeNode 11 72 14 [1,6,4,0,9,13,3,5,12,2] [] [] t214337 = true := by
  decide +kernel
def t214336 : CertTree := (.conflictDup 2 4 7 9)
theorem t214336_ok : checkTreeNode 11 72 14 [1,6,4,13,9,0,3,5,12,2] [] [] t214336 = true := by
  decide +kernel
def t214335 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t214335_ok : checkTreeNode 11 72 14 [1,6,4,0,9,0,3,5,12,2] [13] [] t214335 = true := by
  decide +kernel
def t214334 : CertTree := (.conflictDup 5 7 8 10)
theorem t214334_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,3,5,13,2] [] [] t214334 = true := by
  decide +kernel
def t214333 : CertTree := (.conflictDup 0 4 4 7)
theorem t214333_ok : checkTreeNode 11 72 14 [1,6,4,13,9,12,3,5,0,2] [] [] t214333 = true := by
  decide +kernel
def t214332 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214332_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,3,5,0,2] [13] [] t214332 = true := by
  decide +kernel
def t214331 : CertTree := (.conflictDup 0 4 6 10)
theorem t214331_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,3,5,13,2] [] [] t214331 = true := by
  decide +kernel
def t214330 : CertTree := (.conflictDup 3 5 5 8)
theorem t214330_ok : checkTreeNode 11 72 14 [1,6,4,12,9,13,3,5,0,2] [] [] t214330 = true := by
  decide +kernel
def t214329 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214329_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,3,5,0,2] [13] [] t214329 = true := by
  decide +kernel
def t214328 : CertTree := (.conflictDup 0 4 7 10)
theorem t214328_ok : checkTreeNode 11 72 14 [1,11,4,6,0,5,3,13,7,2] [] [] t214328 = true := by
  decide +kernel
def t214327 : CertTree := (.conflictDup 1 4 4 7)
theorem t214327_ok : checkTreeNode 11 72 14 [1,11,4,6,13,5,3,0,7,2] [] [] t214327 = true := by
  decide +kernel
def t214326 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t214326_ok : checkTreeNode 11 72 14 [1,11,4,6,0,5,3,0,7,2] [13] [] t214326 = true := by
  decide +kernel
def t214325 : CertTree := (.advance 0 3 t223389)
theorem t214325_ok : checkTreeNode 11 72 14 [1,9,4,7,5,0,3,0,6,2] [] [] t214325 = true := by
  dsimp only [t214325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223389_ok]
  decide +kernel
def t214324 : CertTree := (.branch false t223386 [(3,t223387),(8,t223388)])
theorem t214324_ok : checkTreeNode 11 72 14 [1,7,4,0,5,10,3,6,0,2] [] [] t214324 = true := by
  dsimp only [t214324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223386_ok,t223387_ok,t223388_ok]
  decide +kernel
def t214323 : CertTree := (.conflictDup 0 4 7 10)
theorem t214323_ok : checkTreeNode 11 72 14 [1,11,4,5,0,7,3,13,6,2] [] [] t214323 = true := by
  decide +kernel
def t214322 : CertTree := (.conflictDup 1 4 4 6)
theorem t214322_ok : checkTreeNode 11 72 14 [1,11,4,5,13,7,3,0,6,2] [] [] t214322 = true := by
  decide +kernel
def t214321 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t214321_ok : checkTreeNode 11 72 14 [1,11,4,5,0,7,3,0,6,2] [13] [] t214321 = true := by
  decide +kernel
def t214320 : CertTree := (.conflictDup 1 4 7 9)
theorem t214320_ok : checkTreeNode 11 72 14 [1,10,4,5,7,0,3,13,6,2] [] [] t214320 = true := by
  decide +kernel
def t214319 : CertTree := (.conflictDup 2 5 5 7)
theorem t214319_ok : checkTreeNode 11 72 14 [1,10,4,5,7,13,3,0,6,2] [] [] t214319 = true := by
  decide +kernel
def t214318 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t214318_ok : checkTreeNode 11 72 14 [1,10,4,5,7,0,3,0,6,2] [13] [] t214318 = true := by
  decide +kernel
def t214317 : CertTree := (.conflictDup 4 6 7 9)
theorem t214317_ok : checkTreeNode 11 72 14 [1,5,4,0,7,13,3,8,12,2] [] [] t214317 = true := by
  decide +kernel
def t214316 : CertTree := (.conflictDup 1 4 7 10)
theorem t214316_ok : checkTreeNode 11 72 14 [1,5,4,13,7,0,3,8,12,2] [] [] t214316 = true := by
  decide +kernel
def t214315 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t214315_ok : checkTreeNode 11 72 14 [1,5,4,0,7,0,3,8,12,2] [13] [] t214315 = true := by
  decide +kernel
def t214314 : CertTree := (.conflictDup 5 7 8 10)
theorem t214314_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,3,8,13,2] [] [] t214314 = true := by
  decide +kernel
def t214313 : CertTree := (.conflictDup 0 4 5 8)
theorem t214313_ok : checkTreeNode 11 72 14 [1,5,4,13,7,12,3,8,0,2] [] [] t214313 = true := by
  decide +kernel
def t214312 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t214312_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,3,8,0,2] [13] [] t214312 = true := by
  decide +kernel
def t214311 : CertTree := (.conflictDup 2 5 7 10)
theorem t214311_ok : checkTreeNode 11 72 14 [1,5,4,12,7,0,3,8,13,2] [] [] t214311 = true := by
  decide +kernel
def t214310 : CertTree := (.conflictDup 2 4 5 7)
theorem t214310_ok : checkTreeNode 11 72 14 [1,5,4,12,7,13,3,8,0,2] [] [] t214310 = true := by
  decide +kernel
def t214309 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214309_ok : checkTreeNode 11 72 14 [1,5,4,12,7,0,3,8,0,2] [13] [] t214309 = true := by
  decide +kernel
def t214308 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t214308_ok : checkTreeNode 11 72 14 [1,5,4,0,7,8,3,13,12,2] [] [] t214308 = true := by
  decide +kernel
def t214307 : CertTree := (.advance 8 10 t223385)
theorem t214307_ok : checkTreeNode 11 72 14 [1,5,4,13,7,8,3,0,12,2] [] [] t214307 = true := by
  dsimp only [t214307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223385_ok]
  decide +kernel
def t214306 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t214306_ok : checkTreeNode 11 72 14 [1,5,4,0,7,8,3,0,12,2] [13] [] t214306 = true := by
  decide +kernel
def t195996 : CertTree := (.branch false t214335 [(3,t214336),(5,t214337)])
theorem t195996_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,3,5,12,2] [] [] t195996 = true := by
  dsimp only [t195996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214335_ok,t214336_ok,t214337_ok]
  decide +kernel
def t195995 : CertTree := (.branch false t214332 [(3,t214333),(8,t214334)])
theorem t195995_ok : checkTreeNode 11 72 13 [1,6,4,0,9,12,3,5,0,2] [] [] t195995 = true := by
  dsimp only [t195995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214332_ok,t214333_ok,t214334_ok]
  decide +kernel
def t195994 : CertTree := (.branch false t214329 [(5,t214330),(8,t214331)])
theorem t195994_ok : checkTreeNode 11 72 13 [1,6,4,12,9,0,3,5,0,2] [] [] t195994 = true := by
  dsimp only [t195994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214329_ok,t214330_ok,t214331_ok]
  decide +kernel
def t195993 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t195993_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,3,5,0,2] [12] [] t195993 = true := by
  decide +kernel
def t195992 : CertTree := (.conflictDup 4 7 7 10)
theorem t195992_ok : checkTreeNode 11 72 13 [1,0,4,6,12,5,3,11,7,2] [] [] t195992 = true := by
  decide +kernel
def t195991 : CertTree := (.conflictDup 0 4 6 10)
theorem t195991_ok : checkTreeNode 11 72 13 [1,12,4,6,0,5,3,11,7,2] [] [] t195991 = true := by
  decide +kernel
def t195990 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195990_ok : checkTreeNode 11 72 13 [1,0,4,6,0,5,3,11,7,2] [12] [] t195990 = true := by
  decide +kernel
def t195989 : CertTree := (.conflictDup 2 5 7 10)
theorem t195989_ok : checkTreeNode 11 72 13 [1,0,4,6,11,5,3,12,7,2] [] [] t195989 = true := by
  decide +kernel
def t195988 : CertTree := (.conflictDup 1 3 4 6)
theorem t195988_ok : checkTreeNode 11 72 13 [1,12,4,6,11,5,3,0,7,2] [] [] t195988 = true := by
  decide +kernel
def t195987 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195987_ok : checkTreeNode 11 72 13 [1,0,4,6,11,5,3,0,7,2] [12] [] t195987 = true := by
  decide +kernel
def t195986 : CertTree := (.branch false t214326 [(4,t214327),(7,t214328)])
theorem t195986_ok : checkTreeNode 11 72 13 [1,11,4,6,0,5,3,0,7,2] [] [] t195986 = true := by
  dsimp only [t195986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214326_ok,t214327_ok,t214328_ok]
  decide +kernel
def t195985 : CertTree := (.advance 1 3 t214325)
theorem t195985_ok : checkTreeNode 11 72 13 [1,9,4,7,5,0,3,0,6,2] [] [] t195985 = true := by
  dsimp only [t195985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214325_ok]
  decide +kernel
def t195984 : CertTree := (.advance 5 7 t214324)
theorem t195984_ok : checkTreeNode 11 72 13 [1,7,4,0,5,10,3,6,0,2] [] [] t195984 = true := by
  dsimp only [t195984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214324_ok]
  decide +kernel
def t195983 : CertTree := (.conflictDup 4 6 7 10)
theorem t195983_ok : checkTreeNode 11 72 13 [1,0,4,5,12,7,3,11,6,2] [] [] t195983 = true := by
  decide +kernel
def t195982 : CertTree := (.conflictDup 0 3 7 9)
theorem t195982_ok : checkTreeNode 11 72 13 [1,12,4,5,0,7,3,11,6,2] [] [] t195982 = true := by
  decide +kernel
def t195981 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195981_ok : checkTreeNode 11 72 13 [1,0,4,5,0,7,3,11,6,2] [12] [] t195981 = true := by
  decide +kernel
def t195980 : CertTree := (.conflictDup 2 5 7 10)
theorem t195980_ok : checkTreeNode 11 72 13 [1,0,4,5,11,7,3,12,6,2] [] [] t195980 = true := by
  decide +kernel
def t195979 : CertTree := (.conflictDup 1 4 4 7)
theorem t195979_ok : checkTreeNode 11 72 13 [1,12,4,5,11,7,3,0,6,2] [] [] t195979 = true := by
  decide +kernel
def t195978 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195978_ok : checkTreeNode 11 72 13 [1,0,4,5,11,7,3,0,6,2] [12] [] t195978 = true := by
  decide +kernel
def t195977 : CertTree := (.branch false t214321 [(4,t214322),(7,t214323)])
theorem t195977_ok : checkTreeNode 11 72 13 [1,11,4,5,0,7,3,0,6,2] [] [] t195977 = true := by
  dsimp only [t195977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214321_ok,t214322_ok,t214323_ok]
  decide +kernel
def t195976 : CertTree := (.branch false t214318 [(5,t214319),(7,t214320)])
theorem t195976_ok : checkTreeNode 11 72 13 [1,10,4,5,7,0,3,0,6,2] [] [] t195976 = true := by
  dsimp only [t195976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214318_ok,t214319_ok,t214320_ok]
  decide +kernel
def t195975 : CertTree := (.branch false t214315 [(3,t214316),(5,t214317)])
theorem t195975_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,3,8,12,2] [] [] t195975 = true := by
  dsimp only [t195975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214315_ok,t214316_ok,t214317_ok]
  decide +kernel
def t195974 : CertTree := (.branch false t214312 [(3,t214313),(8,t214314)])
theorem t195974_ok : checkTreeNode 11 72 13 [1,5,4,0,7,12,3,8,0,2] [] [] t195974 = true := by
  dsimp only [t195974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214312_ok,t214313_ok,t214314_ok]
  decide +kernel
def t195973 : CertTree := (.branch false t214309 [(5,t214310),(8,t214311)])
theorem t195973_ok : checkTreeNode 11 72 13 [1,5,4,12,7,0,3,8,0,2] [] [] t195973 = true := by
  dsimp only [t195973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214309_ok,t214310_ok,t214311_ok]
  decide +kernel
def t195972 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t195972_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,3,8,0,2] [12] [] t195972 = true := by
  decide +kernel
def t195971 : CertTree := (.branch false t214306 [(3,t214307),(7,t214308)])
theorem t195971_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,3,0,12,2] [] [] t195971 = true := by
  dsimp only [t195971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214306_ok,t214307_ok,t214308_ok]
  decide +kernel
def t195970 : CertTree := (.conflictDup 4 6 6 8)
theorem t195970_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,3,12,0,2] [] [] t195970 = true := by
  decide +kernel
def t195969 : CertTree := (.dual 2 [(1,p 0xaa2420e)] [])
theorem t195969_ok : checkTreeNode 11 72 13 [1,5,4,12,7,8,3,0,0,2] [] [] t195969 = true := by
  decide +kernel
def t195968 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t195968_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,3,0,0,2] [12] [] t195968 = true := by
  decide +kernel
def t167305 : CertTree := (.branch false t195993 [(3,t195994),(5,t195995),(8,t195996)])
theorem t167305_ok : checkTreeNode 11 72 12 [1,6,4,0,9,0,3,5,0,2] [] [] t167305 = true := by
  dsimp only [t167305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195993_ok,t195994_ok,t195995_ok,t195996_ok]
  decide +kernel
def t167304 : CertTree := (.branch false t195990 [(1,t195991),(4,t195992)])
theorem t167304_ok : checkTreeNode 11 72 12 [1,0,4,6,0,5,3,11,7,2] [] [] t167304 = true := by
  dsimp only [t167304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195990_ok,t195991_ok,t195992_ok]
  decide +kernel
def t167303 : CertTree := (.branch false t195987 [(1,t195988),(7,t195989)])
theorem t167303_ok : checkTreeNode 11 72 12 [1,0,4,6,11,5,3,0,7,2] [] [] t167303 = true := by
  dsimp only [t167303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195987_ok,t195988_ok,t195989_ok]
  decide +kernel
def t167302 : CertTree := (.advance 0 2 t195986)
theorem t167302_ok : checkTreeNode 11 72 12 [1,11,4,6,0,5,3,0,7,2] [] [] t167302 = true := by
  dsimp only [t167302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195986_ok]
  decide +kernel
def t167301 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t167301_ok : checkTreeNode 11 72 12 [1,0,4,6,0,5,3,0,7,2] [11] [] t167301 = true := by
  decide +kernel
def t167300 : CertTree := (.conflictDup 3 5 6 8)
theorem t167300_ok : checkTreeNode 11 72 12 [1,0,4,9,5,7,3,11,6,2] [] [] t167300 = true := by
  decide +kernel
def t167299 : CertTree := (.conflictDup 1 3 4 7)
theorem t167299_ok : checkTreeNode 11 72 12 [1,11,4,9,5,7,3,0,6,2] [] [] t167299 = true := by
  decide +kernel
def t167298 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167298_ok : checkTreeNode 11 72 12 [1,0,4,9,5,7,3,0,6,2] [11] [] t167298 = true := by
  decide +kernel
def t167297 : CertTree := (.advance 3 5 t195985)
theorem t167297_ok : checkTreeNode 11 72 12 [1,9,4,7,5,0,3,0,6,2] [] [] t167297 = true := by
  dsimp only [t167297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195985_ok]
  decide +kernel
def t167296 : CertTree := (.advance 0 3 t195984)
theorem t167296_ok : checkTreeNode 11 72 12 [1,7,4,0,5,10,3,6,0,2] [] [] t167296 = true := by
  dsimp only [t167296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195984_ok]
  decide +kernel
def t167295 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t167295_ok : checkTreeNode 11 72 12 [1,0,4,5,0,11,3,7,6,2] [] [] t167295 = true := by
  decide +kernel
def t167294 : CertTree := (.conflictDup 3 5 6 9)
theorem t167294_ok : checkTreeNode 11 72 12 [1,0,4,5,11,0,3,7,6,2] [] [] t167294 = true := by
  decide +kernel
def t167293 : CertTree := (.conflictDup 1 3 7 10)
theorem t167293_ok : checkTreeNode 11 72 12 [1,11,4,5,0,0,3,7,6,2] [] [] t167293 = true := by
  decide +kernel
def t167292 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t167292_ok : checkTreeNode 11 72 12 [1,0,4,5,0,0,3,7,6,2] [11] [] t167292 = true := by
  decide +kernel
def t167291 : CertTree := (.branch false t195981 [(1,t195982),(4,t195983)])
theorem t167291_ok : checkTreeNode 11 72 12 [1,0,4,5,0,7,3,11,6,2] [] [] t167291 = true := by
  dsimp only [t167291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195981_ok,t195982_ok,t195983_ok]
  decide +kernel
def t167290 : CertTree := (.branch false t195978 [(1,t195979),(7,t195980)])
theorem t167290_ok : checkTreeNode 11 72 12 [1,0,4,5,11,7,3,0,6,2] [] [] t167290 = true := by
  dsimp only [t167290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195978_ok,t195979_ok,t195980_ok]
  decide +kernel
def t167289 : CertTree := (.advance 0 2 t195977)
theorem t167289_ok : checkTreeNode 11 72 12 [1,11,4,5,0,7,3,0,6,2] [] [] t167289 = true := by
  dsimp only [t167289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195977_ok]
  decide +kernel
def t167288 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t167288_ok : checkTreeNode 11 72 12 [1,0,4,5,0,7,3,0,6,2] [11] [] t167288 = true := by
  decide +kernel
def t167287 : CertTree := (.conflictDup 4 6 7 9)
theorem t167287_ok : checkTreeNode 11 72 12 [1,0,4,5,7,10,3,11,6,2] [] [] t167287 = true := by
  decide +kernel
def t167286 : CertTree := (.conflictDup 1 4 4 7)
theorem t167286_ok : checkTreeNode 11 72 12 [1,11,4,5,7,10,3,0,6,2] [] [] t167286 = true := by
  decide +kernel
def t167285 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167285_ok : checkTreeNode 11 72 12 [1,0,4,5,7,10,3,0,6,2] [11] [] t167285 = true := by
  decide +kernel
def t167284 : CertTree := (.advance 3 5 t195976)
theorem t167284_ok : checkTreeNode 11 72 12 [1,10,4,5,7,0,3,0,6,2] [] [] t167284 = true := by
  dsimp only [t167284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195976_ok]
  decide +kernel
def t167283 : CertTree := (.branch false t195972 [(3,t195973),(5,t195974),(8,t195975)])
theorem t167283_ok : checkTreeNode 11 72 12 [1,5,4,0,7,0,3,8,0,2] [] [] t167283 = true := by
  dsimp only [t167283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195972_ok,t195973_ok,t195974_ok,t195975_ok]
  decide +kernel
def t167282 : CertTree := (.branch false t195968 [(3,t195969),(7,t195970),(8,t195971)])
theorem t167282_ok : checkTreeNode 11 72 12 [1,5,4,0,7,8,3,0,0,2] [] [] t167282 = true := by
  dsimp only [t167282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195968_ok,t195969_ok,t195970_ok,t195971_ok]
  decide +kernel
def t130712 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t130712_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,3,5,10,2] [] [] t130712 = true := by
  decide +kernel
def t130711 : CertTree := (.conflictDup 2 4 5 8)
theorem t130711_ok : checkTreeNode 11 72 11 [1,0,4,10,7,6,3,5,0,2] [] [] t130711 = true := by
  decide +kernel
def t130710 : CertTree := (.conflictDup 1 3 5 8)
theorem t130710_ok : checkTreeNode 11 72 11 [1,10,4,0,7,6,3,5,0,2] [] [] t130710 = true := by
  decide +kernel
def t130709 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t130709_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,3,5,0,2] [10] [] t130709 = true := by
  decide +kernel
def t130708 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130708_ok : checkTreeNode 11 72 11 [1,0,4,7,0,6,3,5,10,2] [] [] t130708 = true := by
  decide +kernel
def t130707 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t130707_ok : checkTreeNode 11 72 11 [1,0,4,7,10,6,3,5,0,2] [] [] t130707 = true := by
  decide +kernel
def t130706 : CertTree := (.conflictDup 1 3 5 8)
theorem t130706_ok : checkTreeNode 11 72 11 [1,10,4,7,0,6,3,5,0,2] [] [] t130706 = true := by
  decide +kernel
def t130705 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t130705_ok : checkTreeNode 11 72 11 [1,0,4,7,0,6,3,5,0,2] [10] [] t130705 = true := by
  decide +kernel
def t130704 : CertTree := (.advance 0 3 t167305)
theorem t130704_ok : checkTreeNode 11 72 11 [1,6,4,0,9,0,3,5,0,2] [] [] t130704 = true := by
  dsimp only [t130704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167305_ok]
  decide +kernel
def t130703 : CertTree := (.conflictDup 4 6 8 10)
theorem t130703_ok : checkTreeNode 11 72 11 [1,0,4,0,7,5,3,6,10,2] [] [] t130703 = true := by
  decide +kernel
def t130702 : CertTree := (.conflictDup 2 4 5 8)
theorem t130702_ok : checkTreeNode 11 72 11 [1,0,4,10,7,5,3,6,0,2] [] [] t130702 = true := by
  decide +kernel
def t130701 : CertTree := (.conflictDup 1 3 5 8)
theorem t130701_ok : checkTreeNode 11 72 11 [1,10,4,0,7,5,3,6,0,2] [] [] t130701 = true := by
  decide +kernel
def t130700 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t130700_ok : checkTreeNode 11 72 11 [1,0,4,0,7,5,3,6,0,2] [10] [] t130700 = true := by
  decide +kernel
def t130699 : CertTree := (.dual 10000 [(263,p 0x22394818a3162882),(1053,p 0x1e314814a3122082),(789,p 0x14a50a1082)] [])
theorem t130699_ok : checkTreeNode 11 72 11 [1,0,4,7,0,5,3,6,10,2] [] [] t130699 = true := by
  decide +kernel
def t130698 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t130698_ok : checkTreeNode 11 72 11 [1,0,4,7,10,5,3,6,0,2] [] [] t130698 = true := by
  decide +kernel
def t130697 : CertTree := (.conflictDup 1 3 5 8)
theorem t130697_ok : checkTreeNode 11 72 11 [1,10,4,7,0,5,3,6,0,2] [] [] t130697 = true := by
  decide +kernel
def t130696 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t130696_ok : checkTreeNode 11 72 11 [1,0,4,7,0,5,3,6,0,2] [10] [] t130696 = true := by
  decide +kernel
def t130695 : CertTree := (.dual 4 [(1,p 0xd10830e1882)] [])
theorem t130695_ok : checkTreeNode 11 72 11 [1,0,4,0,6,5,3,10,7,2] [] [] t130695 = true := by
  decide +kernel
def t130694 : CertTree := (.conflictDup 2 4 4 7)
theorem t130694_ok : checkTreeNode 11 72 11 [1,0,4,10,6,5,3,0,7,2] [] [] t130694 = true := by
  decide +kernel
def t130693 : CertTree := (.conflictDup 1 3 4 7)
theorem t130693_ok : checkTreeNode 11 72 11 [1,10,4,0,6,5,3,0,7,2] [] [] t130693 = true := by
  decide +kernel
def t130692 : CertTree := (.dual 10000 [(714,p 0x2a520e290610828f1c83122082),(1429,p 0x890838910830e1882)] [])
theorem t130692_ok : checkTreeNode 11 72 11 [1,0,4,0,6,5,3,0,7,2] [10] [] t130692 = true := by
  decide +kernel
def t130691 : CertTree := (.branch false t167301 [(1,t167302),(4,t167303),(7,t167304)])
theorem t130691_ok : checkTreeNode 11 72 11 [1,0,4,6,0,5,3,0,7,2] [] [] t130691 = true := by
  dsimp only [t130691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167301_ok,t167302_ok,t167303_ok,t167304_ok]
  decide +kernel
def t130690 : CertTree := (.branch false t167298 [(1,t167299),(7,t167300)])
theorem t130690_ok : checkTreeNode 11 72 11 [1,0,4,9,5,7,3,0,6,2] [] [] t130690 = true := by
  dsimp only [t130690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167298_ok,t167299_ok,t167300_ok]
  decide +kernel
def t130689 : CertTree := (.advance 2 4 t167297)
theorem t130689_ok : checkTreeNode 11 72 11 [1,9,4,7,5,0,3,0,6,2] [] [] t130689 = true := by
  dsimp only [t130689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167297_ok]
  decide +kernel
def t130688 : CertTree := (.conflictDup 0 3 8 10)
theorem t130688_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,3,6,10,2] [] [] t130688 = true := by
  decide +kernel
def t130687 : CertTree := (.advance 1 3 t167296)
theorem t130687_ok : checkTreeNode 11 72 11 [1,7,4,0,5,10,3,6,0,2] [] [] t130687 = true := by
  dsimp only [t130687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167296_ok]
  decide +kernel
def t130686 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t130686_ok : checkTreeNode 11 72 11 [1,7,4,10,5,0,3,6,0,2] [] [] t130686 = true := by
  decide +kernel
def t130685 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t130685_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,3,6,0,2] [10] [] t130685 = true := by
  decide +kernel
def t130684 : CertTree := (.branch false t167292 [(1,t167293),(4,t167294),(5,t167295)])
theorem t130684_ok : checkTreeNode 11 72 11 [1,0,4,5,0,0,3,7,6,2] [] [] t130684 = true := by
  dsimp only [t130684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167292_ok,t167293_ok,t167294_ok,t167295_ok]
  decide +kernel
def t130683 : CertTree := (.branch false t167288 [(1,t167289),(4,t167290),(7,t167291)])
theorem t130683_ok : checkTreeNode 11 72 11 [1,0,4,5,0,7,3,0,6,2] [] [] t130683 = true := by
  dsimp only [t130683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167288_ok,t167289_ok,t167290_ok,t167291_ok]
  decide +kernel
def t130682 : CertTree := (.conflictDup 2 5 7 9)
theorem t130682_ok : checkTreeNode 11 72 11 [1,0,4,5,7,0,3,10,6,2] [] [] t130682 = true := by
  decide +kernel
def t130681 : CertTree := (.branch false t167285 [(1,t167286),(7,t167287)])
theorem t130681_ok : checkTreeNode 11 72 11 [1,0,4,5,7,10,3,0,6,2] [] [] t130681 = true := by
  dsimp only [t130681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167285_ok,t167286_ok,t167287_ok]
  decide +kernel
def t130680 : CertTree := (.advance 0 2 t167284)
theorem t130680_ok : checkTreeNode 11 72 11 [1,10,4,5,7,0,3,0,6,2] [] [] t130680 = true := by
  dsimp only [t130680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167284_ok]
  decide +kernel
def t130679 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t130679_ok : checkTreeNode 11 72 11 [1,0,4,5,7,0,3,0,6,2] [10] [] t130679 = true := by
  decide +kernel
def t130678 : CertTree := (.advance 6 8 t167283)
theorem t130678_ok : checkTreeNode 11 72 11 [1,5,4,0,7,0,3,8,0,2] [] [] t130678 = true := by
  dsimp only [t130678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167283_ok]
  decide +kernel
def t130677 : CertTree := (.advance 5 7 t167282)
theorem t130677_ok : checkTreeNode 11 72 11 [1,5,4,0,7,8,3,0,0,2] [] [] t130677 = true := by
  dsimp only [t130677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167282_ok]
  decide +kernel
def t91033 : CertTree := (.branch false t130709 [(1,t130710),(3,t130711),(8,t130712)])
theorem t91033_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,3,5,0,2] [] [] t91033 = true := by
  dsimp only [t91033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130709_ok,t130710_ok,t130711_ok,t130712_ok]
  decide +kernel
def t91032 : CertTree := (.branch false t130705 [(1,t130706),(4,t130707),(8,t130708)])
theorem t91032_ok : checkTreeNode 11 72 10 [1,0,4,7,0,6,3,5,0,2] [] [] t91032 = true := by
  dsimp only [t91032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130705_ok,t130706_ok,t130707_ok,t130708_ok]
  decide +kernel
def t91031 : CertTree := (.conflictDup 4 7 7 10)
theorem t91031_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,3,5,9,2] [] [] t91031 = true := by
  decide +kernel
def t91030 : CertTree := (.conflictDup 3 5 5 8)
theorem t91030_ok : checkTreeNode 11 72 10 [1,0,4,9,6,7,3,5,0,2] [] [] t91030 = true := by
  decide +kernel
def t91029 : CertTree := (.conflictDup 0 2 5 7)
theorem t91029_ok : checkTreeNode 11 72 10 [1,9,4,0,6,7,3,5,0,2] [] [] t91029 = true := by
  decide +kernel
def t91028 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t91028_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,3,5,0,2] [9] [] t91028 = true := by
  decide +kernel
def t91027 : CertTree := (.conflictDup 2 4 8 10)
theorem t91027_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,3,5,9,2] [] [] t91027 = true := by
  decide +kernel
def t91026 : CertTree := (.conflictDup 2 5 5 8)
theorem t91026_ok : checkTreeNode 11 72 10 [1,0,4,7,6,9,3,5,0,2] [] [] t91026 = true := by
  decide +kernel
def t91025 : CertTree := (.conflictDup 1 3 3 5)
theorem t91025_ok : checkTreeNode 11 72 10 [1,9,4,7,6,0,3,5,0,2] [] [] t91025 = true := by
  decide +kernel
def t91024 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91024_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,3,5,0,2] [9] [] t91024 = true := by
  decide +kernel
def t91023 : CertTree := (.conflictDup 2 5 6 9)
theorem t91023_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,3,5,9,2] [] [] t91023 = true := by
  decide +kernel
def t91022 : CertTree := (.conflictDup 2 5 5 8)
theorem t91022_ok : checkTreeNode 11 72 10 [1,0,4,6,7,9,3,5,0,2] [] [] t91022 = true := by
  decide +kernel
def t91021 : CertTree := (.conflictDup 1 3 3 5)
theorem t91021_ok : checkTreeNode 11 72 10 [1,9,4,6,7,0,3,5,0,2] [] [] t91021 = true := by
  decide +kernel
def t91020 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91020_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,3,5,0,2] [9] [] t91020 = true := by
  decide +kernel
def t91019 : CertTree := (.conflictDup 0 3 8 10)
theorem t91019_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,3,5,9,2] [] [] t91019 = true := by
  decide +kernel
def t91018 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t91018_ok : checkTreeNode 11 72 10 [1,6,4,0,0,9,3,5,0,2] [] [] t91018 = true := by
  decide +kernel
def t91017 : CertTree := (.advance 1 3 t130704)
theorem t91017_ok : checkTreeNode 11 72 10 [1,6,4,0,9,0,3,5,0,2] [] [] t91017 = true := by
  dsimp only [t91017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130704_ok]
  decide +kernel
def t91016 : CertTree := (.dual 10002 [(1667,p 0x1529281493913452902946),(3333,p 0x1a294a)] [])
theorem t91016_ok : checkTreeNode 11 72 10 [1,6,4,9,0,0,3,5,0,2] [] [] t91016 = true := by
  decide +kernel
def t91015 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t91015_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,3,5,0,2] [9] [] t91015 = true := by
  decide +kernel
def t91014 : CertTree := (.branch false t130700 [(1,t130701),(3,t130702),(8,t130703)])
theorem t91014_ok : checkTreeNode 11 72 10 [1,0,4,0,7,5,3,6,0,2] [] [] t91014 = true := by
  dsimp only [t91014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130700_ok,t130701_ok,t130702_ok,t130703_ok]
  decide +kernel
def t91013 : CertTree := (.branch false t130696 [(1,t130697),(4,t130698),(8,t130699)])
theorem t91013_ok : checkTreeNode 11 72 10 [1,0,4,7,0,5,3,6,0,2] [] [] t91013 = true := by
  dsimp only [t91013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130696_ok,t130697_ok,t130698_ok,t130699_ok]
  decide +kernel
def t91012 : CertTree := (.branch false t130692 [(1,t130693),(3,t130694),(7,t130695)])
theorem t91012_ok : checkTreeNode 11 72 10 [1,0,4,0,6,5,3,0,7,2] [] [] t91012 = true := by
  dsimp only [t91012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130692_ok,t130693_ok,t130694_ok,t130695_ok]
  decide +kernel
def t91011 : CertTree := (.advance 2 4 t130691)
theorem t91011_ok : checkTreeNode 11 72 10 [1,0,4,6,0,5,3,0,7,2] [] [] t91011 = true := by
  dsimp only [t91011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130691_ok]
  decide +kernel
def t91010 : CertTree := (.conflictDup 0 3 8 10)
theorem t91010_ok : checkTreeNode 11 72 10 [1,6,4,0,0,5,3,0,9,2] [] [] t91010 = true := by
  decide +kernel
def t91009 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t91009_ok : checkTreeNode 11 72 10 [1,6,4,0,0,5,3,9,0,2] [] [] t91009 = true := by
  decide +kernel
def t91008 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t91008_ok : checkTreeNode 11 72 10 [1,6,4,0,9,5,3,0,0,2] [] [] t91008 = true := by
  decide +kernel
def t91007 : CertTree := (.dual 10001 [(1667,p 0xaa2420e21061e2948),(1666,p 0x1544841c294a),(1667,p 0x548420294a)] [])
theorem t91007_ok : checkTreeNode 11 72 10 [1,6,4,9,0,5,3,0,0,2] [] [] t91007 = true := by
  decide +kernel
def t91006 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t91006_ok : checkTreeNode 11 72 10 [1,6,4,0,0,5,3,0,0,2] [9] [] t91006 = true := by
  decide +kernel
def t91005 : CertTree := (.conflictDup 4 7 7 9)
theorem t91005_ok : checkTreeNode 11 72 10 [1,0,4,0,5,7,3,9,6,2] [] [] t91005 = true := by
  decide +kernel
def t91004 : CertTree := (.advance 5 7 t130690)
theorem t91004_ok : checkTreeNode 11 72 10 [1,0,4,9,5,7,3,0,6,2] [] [] t91004 = true := by
  dsimp only [t91004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130690_ok]
  decide +kernel
def t91003 : CertTree := (.conflictDup 0 2 5 7)
theorem t91003_ok : checkTreeNode 11 72 10 [1,9,4,0,5,7,3,0,6,2] [] [] t91003 = true := by
  decide +kernel
def t91002 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t91002_ok : checkTreeNode 11 72 10 [1,0,4,0,5,7,3,0,6,2] [9] [] t91002 = true := by
  decide +kernel
def t91001 : CertTree := (.conflictDup 3 5 6 8)
theorem t91001_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,3,9,6,2] [] [] t91001 = true := by
  decide +kernel
def t91000 : CertTree := (.conflictDup 3 5 5 7)
theorem t91000_ok : checkTreeNode 11 72 10 [1,0,4,7,5,9,3,0,6,2] [] [] t91000 = true := by
  decide +kernel
def t90999 : CertTree := (.advance 0 2 t130689)
theorem t90999_ok : checkTreeNode 11 72 10 [1,9,4,7,5,0,3,0,6,2] [] [] t90999 = true := by
  dsimp only [t90999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130689_ok]
  decide +kernel
def t90998 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t90998_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,3,0,6,2] [9] [] t90998 = true := by
  decide +kernel
def t90997 : CertTree := (.branch false t130685 [(3,t130686),(5,t130687),(8,t130688)])
theorem t90997_ok : checkTreeNode 11 72 10 [1,7,4,0,5,0,3,6,0,2] [] [] t90997 = true := by
  dsimp only [t90997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130685_ok,t130686_ok,t130687_ok,t130688_ok]
  decide +kernel
def t90996 : CertTree := (.advance 6 8 t130684)
theorem t90996_ok : checkTreeNode 11 72 10 [1,0,4,5,0,0,3,7,6,2] [] [] t90996 = true := by
  dsimp only [t90996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130684_ok]
  decide +kernel
def t90995 : CertTree := (.advance 5 7 t130683)
theorem t90995_ok : checkTreeNode 11 72 10 [1,0,4,5,0,7,3,0,6,2] [] [] t90995 = true := by
  dsimp only [t90995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130683_ok]
  decide +kernel
def t90994 : CertTree := (.branch false t130679 [(1,t130680),(5,t130681),(7,t130682)])
theorem t90994_ok : checkTreeNode 11 72 10 [1,0,4,5,7,0,3,0,6,2] [] [] t90994 = true := by
  dsimp only [t90994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130679_ok,t130680_ok,t130681_ok,t130682_ok]
  decide +kernel
def t90993 : CertTree := (.advance 0 3 t130678)
theorem t90993_ok : checkTreeNode 11 72 10 [1,5,4,0,7,0,3,8,0,2] [] [] t90993 = true := by
  dsimp only [t90993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130678_ok]
  decide +kernel
def t90992 : CertTree := (.advance 0 3 t130677)
theorem t90992_ok : checkTreeNode 11 72 10 [1,5,4,0,7,8,3,0,0,2] [] [] t90992 = true := by
  dsimp only [t90992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130677_ok]
  decide +kernel
def t54962 : CertTree := (.advance 5 7 t91033)
theorem t54962_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,3,5,0,2] [] [] t54962 = true := by
  dsimp only [t54962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91033_ok]
  decide +kernel
def t54961 : CertTree := (.advance 5 7 t91032)
theorem t54961_ok : checkTreeNode 11 72 9 [1,0,4,7,0,6,3,5,0,2] [] [] t54961 = true := by
  dsimp only [t54961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91032_ok]
  decide +kernel
def t54960 : CertTree := (.branch false t91028 [(1,t91029),(3,t91030),(8,t91031)])
theorem t54960_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,3,5,0,2] [] [] t54960 = true := by
  dsimp only [t54960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91028_ok,t91029_ok,t91030_ok,t91031_ok]
  decide +kernel
def t54959 : CertTree := (.branch false t91024 [(1,t91025),(5,t91026),(8,t91027)])
theorem t54959_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,3,5,0,2] [] [] t54959 = true := by
  dsimp only [t54959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91024_ok,t91025_ok,t91026_ok,t91027_ok]
  decide +kernel
def t54958 : CertTree := (.branch false t91020 [(1,t91021),(5,t91022),(8,t91023)])
theorem t54958_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,3,5,0,2] [] [] t54958 = true := by
  dsimp only [t54958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91020_ok,t91021_ok,t91022_ok,t91023_ok]
  decide +kernel
def t54957 : CertTree := (.branch false t91015 [(3,t91016),(4,t91017),(5,t91018),(8,t91019)])
theorem t54957_ok : checkTreeNode 11 72 9 [1,6,4,0,0,0,3,5,0,2] [] [] t54957 = true := by
  dsimp only [t54957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91015_ok,t91016_ok,t91017_ok,t91018_ok,t91019_ok]
  decide +kernel
def t54956 : CertTree := (.advance 6 8 t91014)
theorem t54956_ok : checkTreeNode 11 72 9 [1,0,4,0,7,5,3,6,0,2] [] [] t54956 = true := by
  dsimp only [t54956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91014_ok]
  decide +kernel
def t54955 : CertTree := (.advance 6 8 t91013)
theorem t54955_ok : checkTreeNode 11 72 9 [1,0,4,7,0,5,3,6,0,2] [] [] t54955 = true := by
  dsimp only [t54955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91013_ok]
  decide +kernel
def t54954 : CertTree := (.advance 8 10 t91012)
theorem t54954_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,3,0,7,2] [] [] t54954 = true := by
  dsimp only [t54954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91012_ok]
  decide +kernel
def t54953 : CertTree := (.advance 8 10 t91011)
theorem t54953_ok : checkTreeNode 11 72 9 [1,0,4,6,0,5,3,0,7,2] [] [] t54953 = true := by
  dsimp only [t54953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91011_ok]
  decide +kernel
def t54952 : CertTree := (.branch false t91006 [(3,t91007),(4,t91008),(7,t91009),(8,t91010)])
theorem t54952_ok : checkTreeNode 11 72 9 [1,6,4,0,0,5,3,0,0,2] [] [] t54952 = true := by
  dsimp only [t54952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91006_ok,t91007_ok,t91008_ok,t91009_ok,t91010_ok]
  decide +kernel
def t54951 : CertTree := (.branch false t91002 [(1,t91003),(3,t91004),(7,t91005)])
theorem t54951_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,3,0,6,2] [] [] t54951 = true := by
  dsimp only [t54951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91002_ok,t91003_ok,t91004_ok,t91005_ok]
  decide +kernel
def t54950 : CertTree := (.branch false t90998 [(1,t90999),(5,t91000),(7,t91001)])
theorem t54950_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,3,0,6,2] [] [] t54950 = true := by
  dsimp only [t54950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90998_ok,t90999_ok,t91000_ok,t91001_ok]
  decide +kernel
def t54949 : CertTree := (.conflictDup 5 7 8 10)
theorem t54949_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,3,6,8,2] [] [] t54949 = true := by
  decide +kernel
def t54948 : CertTree := (.conflictDup 2 4 4 6)
theorem t54948_ok : checkTreeNode 11 72 9 [1,0,4,8,5,7,3,6,0,2] [] [] t54948 = true := by
  decide +kernel
def t54947 : CertTree := (.conflictDup 0 2 6 8)
theorem t54947_ok : checkTreeNode 11 72 9 [1,8,4,0,5,7,3,6,0,2] [] [] t54947 = true := by
  decide +kernel
def t54946 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54946_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,3,6,0,2] [8] [] t54946 = true := by
  decide +kernel
def t54945 : CertTree := (.conflictDup 2 5 7 10)
theorem t54945_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,3,6,8,2] [] [] t54945 = true := by
  decide +kernel
def t54944 : CertTree := (.conflictDup 2 4 5 7)
theorem t54944_ok : checkTreeNode 11 72 9 [1,0,4,7,5,8,3,6,0,2] [] [] t54944 = true := by
  decide +kernel
def t54943 : CertTree := (.conflictDup 0 2 6 8)
theorem t54943_ok : checkTreeNode 11 72 9 [1,8,4,7,5,0,3,6,0,2] [] [] t54943 = true := by
  decide +kernel
def t54942 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t54942_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,3,6,0,2] [8] [] t54942 = true := by
  decide +kernel
def t54941 : CertTree := (.advance 6 8 t90997)
theorem t54941_ok : checkTreeNode 11 72 9 [1,7,4,0,5,0,3,6,0,2] [] [] t54941 = true := by
  dsimp only [t54941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90997_ok]
  decide +kernel
def t54940 : CertTree := (.conflictDup 6 8 8 10)
theorem t54940_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,3,7,8,2] [] [] t54940 = true := by
  decide +kernel
def t54939 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t54939_ok : checkTreeNode 11 72 9 [1,0,4,8,5,6,3,7,0,2] [] [] t54939 = true := by
  decide +kernel
def t54938 : CertTree := (.conflictDup 0 2 5 7)
theorem t54938_ok : checkTreeNode 11 72 9 [1,8,4,0,5,6,3,7,0,2] [] [] t54938 = true := by
  decide +kernel
def t54937 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54937_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,3,7,0,2] [8] [] t54937 = true := by
  decide +kernel
def t54936 : CertTree := (.conflictDup 2 5 7 9)
theorem t54936_ok : checkTreeNode 11 72 9 [1,0,4,6,5,0,3,8,7,2] [] [] t54936 = true := by
  decide +kernel
def t54935 : CertTree := (.conflictDup 3 5 5 7)
theorem t54935_ok : checkTreeNode 11 72 9 [1,0,4,6,5,8,3,0,7,2] [] [] t54935 = true := by
  decide +kernel
def t54934 : CertTree := (.conflictDup 0 2 8 10)
theorem t54934_ok : checkTreeNode 11 72 9 [1,8,4,6,5,0,3,0,7,2] [] [] t54934 = true := by
  decide +kernel
def t54933 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t54933_ok : checkTreeNode 11 72 9 [1,0,4,6,5,0,3,0,7,2] [8] [] t54933 = true := by
  decide +kernel
def t54932 : CertTree := (.conflictDup 1 3 8 10)
theorem t54932_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,3,0,8,2] [] [] t54932 = true := by
  decide +kernel
def t54931 : CertTree := (.conflictDup 0 3 6 8)
theorem t54931_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,3,8,0,2] [] [] t54931 = true := by
  decide +kernel
def t54930 : CertTree := (.conflictDup 0 3 5 7)
theorem t54930_ok : checkTreeNode 11 72 9 [1,6,4,0,5,8,3,0,0,2] [] [] t54930 = true := by
  decide +kernel
def t54929 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t54929_ok : checkTreeNode 11 72 9 [1,6,4,8,5,0,3,0,0,2] [] [] t54929 = true := by
  decide +kernel
def t54928 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t54928_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,3,0,0,2] [8] [] t54928 = true := by
  decide +kernel
def t54927 : CertTree := (.advance 2 4 t90996)
theorem t54927_ok : checkTreeNode 11 72 9 [1,0,4,5,0,0,3,7,6,2] [] [] t54927 = true := by
  dsimp only [t54927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90996_ok]
  decide +kernel
def t54926 : CertTree := (.advance 2 4 t90995)
theorem t54926_ok : checkTreeNode 11 72 9 [1,0,4,5,0,7,3,0,6,2] [] [] t54926 = true := by
  dsimp only [t54926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90995_ok]
  decide +kernel
def t54925 : CertTree := (.advance 2 4 t90994)
theorem t54925_ok : checkTreeNode 11 72 9 [1,0,4,5,7,0,3,0,6,2] [] [] t54925 = true := by
  dsimp only [t54925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90994_ok]
  decide +kernel
def t54924 : CertTree := (.conflictDup 6 8 8 10)
theorem t54924_ok : checkTreeNode 11 72 9 [1,0,4,5,6,0,3,7,8,2] [] [] t54924 = true := by
  decide +kernel
def t54923 : CertTree := (.conflictDup 3 5 5 7)
theorem t54923_ok : checkTreeNode 11 72 9 [1,0,4,5,6,8,3,7,0,2] [] [] t54923 = true := by
  decide +kernel
def t54922 : CertTree := (.conflictDup 0 2 2 4)
theorem t54922_ok : checkTreeNode 11 72 9 [1,8,4,5,6,0,3,7,0,2] [] [] t54922 = true := by
  decide +kernel
def t54921 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t54921_ok : checkTreeNode 11 72 9 [1,0,4,5,6,0,3,7,0,2] [8] [] t54921 = true := by
  decide +kernel
def t54920 : CertTree := (.conflictDup 0 3 8 10)
theorem t54920_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,3,0,8,2] [] [] t54920 = true := by
  decide +kernel
def t54919 : CertTree := (.advance 1 3 t90993)
theorem t54919_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,3,8,0,2] [] [] t54919 = true := by
  dsimp only [t54919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90993_ok]
  decide +kernel
def t54918 : CertTree := (.advance 1 3 t90992)
theorem t54918_ok : checkTreeNode 11 72 9 [1,5,4,0,7,8,3,0,0,2] [] [] t54918 = true := by
  dsimp only [t54918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90992_ok]
  decide +kernel
def t54917 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t54917_ok : checkTreeNode 11 72 9 [1,5,4,8,7,0,3,0,0,2] [] [] t54917 = true := by
  decide +kernel
def t54916 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t54916_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,3,0,0,2] [8] [] t54916 = true := by
  decide +kernel
def t28320 : CertTree := (.conflictDup 5 7 8 10)
theorem t28320_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,3,5,7,2] [] [] t28320 = true := by
  decide +kernel
def t28319 : CertTree := (.advance 6 8 t54962)
theorem t28319_ok : checkTreeNode 11 72 8 [1,0,4,0,7,6,3,5,0,2] [] [] t28319 = true := by
  dsimp only [t28319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54962_ok]
  decide +kernel
def t28318 : CertTree := (.advance 6 8 t54961)
theorem t28318_ok : checkTreeNode 11 72 8 [1,0,4,7,0,6,3,5,0,2] [] [] t28318 = true := by
  dsimp only [t28318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54961_ok]
  decide +kernel
def t28317 : CertTree := (.conflictDup 0 2 6 8)
theorem t28317_ok : checkTreeNode 11 72 8 [1,7,4,0,0,6,3,5,0,2] [] [] t28317 = true := by
  decide +kernel
def t28316 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28316_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,3,5,0,2] [7] [] t28316 = true := by
  decide +kernel
def t28315 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t28315_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,3,5,7,2] [] [] t28315 = true := by
  decide +kernel
def t28314 : CertTree := (.advance 6 8 t54960)
theorem t28314_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,3,5,0,2] [] [] t28314 = true := by
  dsimp only [t28314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54960_ok]
  decide +kernel
def t28313 : CertTree := (.advance 6 8 t54959)
theorem t28313_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,3,5,0,2] [] [] t28313 = true := by
  dsimp only [t28313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54959_ok]
  decide +kernel
def t28312 : CertTree := (.conflictDup 0 2 6 8)
theorem t28312_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,3,5,0,2] [] [] t28312 = true := by
  decide +kernel
def t28311 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28311_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,3,5,0,2] [7] [] t28311 = true := by
  decide +kernel
def t28310 : CertTree := (.dual 8 [(2,p 0x896294814a30e1882),(1,p 0x7962948)] [])
theorem t28310_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,3,5,7,2] [] [] t28310 = true := by
  decide +kernel
def t28309 : CertTree := (.conflictDup 2 4 5 7)
theorem t28309_ok : checkTreeNode 11 72 8 [1,0,4,6,0,7,3,5,0,2] [] [] t28309 = true := by
  decide +kernel
def t28308 : CertTree := (.advance 6 8 t54958)
theorem t28308_ok : checkTreeNode 11 72 8 [1,0,4,6,7,0,3,5,0,2] [] [] t28308 = true := by
  dsimp only [t28308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54958_ok]
  decide +kernel
def t28307 : CertTree := (.conflictDup 0 2 6 8)
theorem t28307_ok : checkTreeNode 11 72 8 [1,7,4,6,0,0,3,5,0,2] [] [] t28307 = true := by
  decide +kernel
def t28306 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t28306_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,3,5,0,2] [7] [] t28306 = true := by
  decide +kernel
def t28305 : CertTree := (.advance 6 8 t54957)
theorem t28305_ok : checkTreeNode 11 72 8 [1,6,4,0,0,0,3,5,0,2] [] [] t28305 = true := by
  dsimp only [t28305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54957_ok]
  decide +kernel
def t28304 : CertTree := (.conflictDup 6 8 8 10)
theorem t28304_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,3,6,7,2] [] [] t28304 = true := by
  decide +kernel
def t28303 : CertTree := (.advance 5 7 t54956)
theorem t28303_ok : checkTreeNode 11 72 8 [1,0,4,0,7,5,3,6,0,2] [] [] t28303 = true := by
  dsimp only [t28303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54956_ok]
  decide +kernel
def t28302 : CertTree := (.advance 5 7 t54955)
theorem t28302_ok : checkTreeNode 11 72 8 [1,0,4,7,0,5,3,6,0,2] [] [] t28302 = true := by
  dsimp only [t28302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54955_ok]
  decide +kernel
def t28301 : CertTree := (.conflictDup 0 2 5 7)
theorem t28301_ok : checkTreeNode 11 72 8 [1,7,4,0,0,5,3,6,0,2] [] [] t28301 = true := by
  decide +kernel
def t28300 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28300_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,3,6,0,2] [7] [] t28300 = true := by
  decide +kernel
def t28299 : CertTree := (.advance 5 7 t54954)
theorem t28299_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,3,0,7,2] [] [] t28299 = true := by
  dsimp only [t28299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54954_ok]
  decide +kernel
def t28298 : CertTree := (.dual 10000 [(595,p 0x54a4a0524e29261492911c83162882),(476,p 0x15292812938b10830e1882),(834,p 0x525210840e1882)] [])
theorem t28298_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,3,7,0,2] [] [] t28298 = true := by
  decide +kernel
def t28297 : CertTree := (.conflictDup 2 4 4 6)
theorem t28297_ok : checkTreeNode 11 72 8 [1,0,4,7,6,5,3,0,0,2] [] [] t28297 = true := by
  decide +kernel
def t28296 : CertTree := (.conflictDup 0 2 5 7)
theorem t28296_ok : checkTreeNode 11 72 8 [1,7,4,0,6,5,3,0,0,2] [] [] t28296 = true := by
  decide +kernel
def t28295 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t28295_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,3,0,0,2] [7] [] t28295 = true := by
  decide +kernel
def t28294 : CertTree := (.advance 5 7 t54953)
theorem t28294_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,3,0,7,2] [] [] t28294 = true := by
  dsimp only [t28294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54953_ok]
  decide +kernel
def t28293 : CertTree := (.conflictDup 2 4 6 8)
theorem t28293_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,3,7,0,2] [] [] t28293 = true := by
  decide +kernel
def t28292 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t28292_ok : checkTreeNode 11 72 8 [1,0,4,6,7,5,3,0,0,2] [] [] t28292 = true := by
  decide +kernel
def t28291 : CertTree := (.conflictDup 0 2 5 7)
theorem t28291_ok : checkTreeNode 11 72 8 [1,7,4,6,0,5,3,0,0,2] [] [] t28291 = true := by
  decide +kernel
def t28290 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t28290_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,3,0,0,2] [7] [] t28290 = true := by
  decide +kernel
def t28289 : CertTree := (.advance 5 7 t54952)
theorem t28289_ok : checkTreeNode 11 72 8 [1,6,4,0,0,5,3,0,0,2] [] [] t28289 = true := by
  dsimp only [t28289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54952_ok]
  decide +kernel
def t28288 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t28288_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,3,7,6,2] [] [] t28288 = true := by
  decide +kernel
def t28287 : CertTree := (.advance 8 10 t54951)
theorem t28287_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,3,0,6,2] [] [] t28287 = true := by
  dsimp only [t28287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54951_ok]
  decide +kernel
def t28286 : CertTree := (.advance 8 10 t54950)
theorem t28286_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,3,0,6,2] [] [] t28286 = true := by
  dsimp only [t28286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54950_ok]
  decide +kernel
def t28285 : CertTree := (.conflictDup 0 2 8 10)
theorem t28285_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,3,0,6,2] [] [] t28285 = true := by
  decide +kernel
def t28284 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d1483122082),(1,p 0x4c841c78e628b10830e1882)] [])
theorem t28284_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,3,0,6,2] [7] [] t28284 = true := by
  decide +kernel
def t28283 : CertTree := (.conflictDup 6 8 8 10)
theorem t28283_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,3,6,7,2] [] [] t28283 = true := by
  decide +kernel
def t28282 : CertTree := (.branch false t54946 [(1,t54947),(3,t54948),(8,t54949)])
theorem t28282_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,3,6,0,2] [] [] t28282 = true := by
  dsimp only [t28282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54946_ok,t54947_ok,t54948_ok,t54949_ok]
  decide +kernel
def t28281 : CertTree := (.branch false t54942 [(1,t54943),(5,t54944),(8,t54945)])
theorem t28281_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,3,6,0,2] [] [] t28281 = true := by
  dsimp only [t28281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54942_ok,t54943_ok,t54944_ok,t54945_ok]
  decide +kernel
def t28280 : CertTree := (.advance 0 2 t54941)
theorem t28280_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,3,6,0,2] [] [] t28280 = true := by
  dsimp only [t28280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54941_ok]
  decide +kernel
def t28279 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28279_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,3,6,0,2] [7] [] t28279 = true := by
  decide +kernel
def t28278 : CertTree := (.conflictDup 5 7 8 10)
theorem t28278_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,3,0,7,2] [] [] t28278 = true := by
  decide +kernel
def t28277 : CertTree := (.branch false t54937 [(1,t54938),(3,t54939),(8,t54940)])
theorem t28277_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,3,7,0,2] [] [] t28277 = true := by
  dsimp only [t28277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54937_ok,t54938_ok,t54939_ok,t54940_ok]
  decide +kernel
def t28276 : CertTree := (.conflictDup 2 4 4 6)
theorem t28276_ok : checkTreeNode 11 72 8 [1,0,4,7,5,6,3,0,0,2] [] [] t28276 = true := by
  decide +kernel
def t28275 : CertTree := (.conflictDup 1 3 4 6)
theorem t28275_ok : checkTreeNode 11 72 8 [1,7,4,0,5,6,3,0,0,2] [] [] t28275 = true := by
  decide +kernel
def t28274 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t28274_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,3,0,0,2] [7] [] t28274 = true := by
  decide +kernel
def t28273 : CertTree := (.branch false t54933 [(1,t54934),(5,t54935),(7,t54936)])
theorem t28273_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,3,0,7,2] [] [] t28273 = true := by
  dsimp only [t28273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54933_ok,t54934_ok,t54935_ok,t54936_ok]
  decide +kernel
def t28272 : CertTree := (.conflictDup 2 4 6 8)
theorem t28272_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,3,7,0,2] [] [] t28272 = true := by
  decide +kernel
def t28271 : CertTree := (.conflictDup 2 4 5 7)
theorem t28271_ok : checkTreeNode 11 72 8 [1,0,4,6,5,7,3,0,0,2] [] [] t28271 = true := by
  decide +kernel
def t28270 : CertTree := (.conflictDup 1 3 3 5)
theorem t28270_ok : checkTreeNode 11 72 8 [1,7,4,6,5,0,3,0,0,2] [] [] t28270 = true := by
  decide +kernel
def t28269 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t28269_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,3,0,0,2] [7] [] t28269 = true := by
  decide +kernel
def t28268 : CertTree := (.branch false t54928 [(3,t54929),(5,t54930),(7,t54931),(8,t54932)])
theorem t28268_ok : checkTreeNode 11 72 8 [1,6,4,0,5,0,3,0,0,2] [] [] t28268 = true := by
  dsimp only [t28268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54928_ok,t54929_ok,t54930_ok,t54931_ok,t54932_ok]
  decide +kernel
def t28267 : CertTree := (.advance 8 10 t54927)
theorem t28267_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,3,7,6,2] [] [] t28267 = true := by
  dsimp only [t28267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54927_ok]
  decide +kernel
def t28266 : CertTree := (.advance 8 10 t54926)
theorem t28266_ok : checkTreeNode 11 72 8 [1,0,4,5,0,7,3,0,6,2] [] [] t28266 = true := by
  dsimp only [t28266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54926_ok]
  decide +kernel
def t28265 : CertTree := (.advance 8 10 t54925)
theorem t28265_ok : checkTreeNode 11 72 8 [1,0,4,5,7,0,3,0,6,2] [] [] t28265 = true := by
  dsimp only [t28265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54925_ok]
  decide +kernel
def t28264 : CertTree := (.conflictDup 0 2 8 10)
theorem t28264_ok : checkTreeNode 11 72 8 [1,7,4,5,0,0,3,0,6,2] [] [] t28264 = true := by
  decide +kernel
def t28263 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t28263_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,3,0,6,2] [7] [] t28263 = true := by
  decide +kernel
def t28262 : CertTree := (.conflictDup 2 4 8 10)
theorem t28262_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,3,0,7,2] [] [] t28262 = true := by
  decide +kernel
def t28261 : CertTree := (.branch false t54921 [(1,t54922),(5,t54923),(8,t54924)])
theorem t28261_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,3,7,0,2] [] [] t28261 = true := by
  dsimp only [t28261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54921_ok,t54922_ok,t54923_ok,t54924_ok]
  decide +kernel
def t28260 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t28260_ok : checkTreeNode 11 72 8 [1,0,4,5,6,7,3,0,0,2] [] [] t28260 = true := by
  decide +kernel
def t28259 : CertTree := (.conflictDup 1 3 3 5)
theorem t28259_ok : checkTreeNode 11 72 8 [1,7,4,5,6,0,3,0,0,2] [] [] t28259 = true := by
  decide +kernel
def t28258 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t28258_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,3,0,0,2] [7] [] t28258 = true := by
  decide +kernel
def t28257 : CertTree := (.conflictDup 1 3 8 10)
theorem t28257_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,3,0,7,2] [] [] t28257 = true := by
  decide +kernel
def t28256 : CertTree := (.conflictDup 0 3 6 8)
theorem t28256_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,3,7,0,2] [] [] t28256 = true := by
  decide +kernel
def t28255 : CertTree := (.conflictDup 0 3 5 7)
theorem t28255_ok : checkTreeNode 11 72 8 [1,5,4,0,0,7,3,0,0,2] [] [] t28255 = true := by
  decide +kernel
def t28254 : CertTree := (.branch false t54916 [(3,t54917),(5,t54918),(7,t54919),(8,t54920)])
theorem t28254_ok : checkTreeNode 11 72 8 [1,5,4,0,7,0,3,0,0,2] [] [] t28254 = true := by
  dsimp only [t28254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54916_ok,t54917_ok,t54918_ok,t54919_ok,t54920_ok]
  decide +kernel
def t28253 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t28253_ok : checkTreeNode 11 72 8 [1,5,4,7,0,0,3,0,0,2] [] [] t28253 = true := by
  decide +kernel
def t28252 : CertTree := (.dual 16 [(2,p 0xaaa520e44f2c520c2904),(1,p 0xaa2420e3cf24420c2104),(1,p 0xa4a47962108)] [])
theorem t28252_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,3,0,0,2] [7] [] t28252 = true := by
  decide +kernel
def t11763 : CertTree := (.conflictDup 6 8 8 10)
theorem t11763_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,3,5,6,2] [] [] t11763 = true := by
  decide +kernel
def t11762 : CertTree := (.branch false t28316 [(1,t28317),(3,t28318),(4,t28319),(8,t28320)])
theorem t11762_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,3,5,0,2] [] [] t11762 = true := by
  dsimp only [t11762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28316_ok,t28317_ok,t28318_ok,t28319_ok,t28320_ok]
  decide +kernel
def t11761 : CertTree := (.branch false t28311 [(1,t28312),(3,t28313),(5,t28314),(8,t28315)])
theorem t11761_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,3,5,0,2] [] [] t11761 = true := by
  dsimp only [t11761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28311_ok,t28312_ok,t28313_ok,t28314_ok,t28315_ok]
  decide +kernel
def t11760 : CertTree := (.branch false t28306 [(1,t28307),(4,t28308),(5,t28309),(8,t28310)])
theorem t11760_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,3,5,0,2] [] [] t11760 = true := by
  dsimp only [t11760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28306_ok,t28307_ok,t28308_ok,t28309_ok,t28310_ok]
  decide +kernel
def t11759 : CertTree := (.advance 0 2 t28305)
theorem t11759_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,3,5,0,2] [] [] t11759 = true := by
  dsimp only [t11759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28305_ok]
  decide +kernel
def t11758 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t11758_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,3,5,0,2] [6] [] t11758 = true := by
  decide +kernel
def t11757 : CertTree := (.conflictDup 5 7 8 10)
theorem t11757_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,3,0,6,2] [] [] t11757 = true := by
  decide +kernel
def t11756 : CertTree := (.branch false t28300 [(1,t28301),(3,t28302),(4,t28303),(8,t28304)])
theorem t11756_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,3,6,0,2] [] [] t11756 = true := by
  dsimp only [t11756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28300_ok,t28301_ok,t28302_ok,t28303_ok,t28304_ok]
  decide +kernel
def t11755 : CertTree := (.branch false t28295 [(1,t28296),(3,t28297),(7,t28298),(8,t28299)])
theorem t11755_ok : checkTreeNode 11 72 7 [1,0,4,0,6,5,3,0,0,2] [] [] t11755 = true := by
  dsimp only [t11755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28295_ok,t28296_ok,t28297_ok,t28298_ok,t28299_ok]
  decide +kernel
def t11754 : CertTree := (.branch false t28290 [(1,t28291),(4,t28292),(7,t28293),(8,t28294)])
theorem t11754_ok : checkTreeNode 11 72 7 [1,0,4,6,0,5,3,0,0,2] [] [] t11754 = true := by
  dsimp only [t11754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28290_ok,t28291_ok,t28292_ok,t28293_ok,t28294_ok]
  decide +kernel
def t11753 : CertTree := (.advance 0 2 t28289)
theorem t11753_ok : checkTreeNode 11 72 7 [1,6,4,0,0,5,3,0,0,2] [] [] t11753 = true := by
  dsimp only [t11753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28289_ok]
  decide +kernel
def t11752 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t11752_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,3,0,0,2] [6] [] t11752 = true := by
  decide +kernel
def t11751 : CertTree := (.branch false t28284 [(1,t28285),(3,t28286),(5,t28287),(7,t28288)])
theorem t11751_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,3,0,6,2] [] [] t11751 = true := by
  dsimp only [t11751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28284_ok,t28285_ok,t28286_ok,t28287_ok,t28288_ok]
  decide +kernel
def t11750 : CertTree := (.branch false t28279 [(1,t28280),(3,t28281),(5,t28282),(8,t28283)])
theorem t11750_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,3,6,0,2] [] [] t11750 = true := by
  dsimp only [t11750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28279_ok,t28280_ok,t28281_ok,t28282_ok,t28283_ok]
  decide +kernel
def t11749 : CertTree := (.branch false t28274 [(1,t28275),(3,t28276),(7,t28277),(8,t28278)])
theorem t11749_ok : checkTreeNode 11 72 7 [1,0,4,0,5,6,3,0,0,2] [] [] t11749 = true := by
  dsimp only [t11749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28274_ok,t28275_ok,t28276_ok,t28277_ok,t28278_ok]
  decide +kernel
def t11748 : CertTree := (.branch false t28269 [(1,t28270),(5,t28271),(7,t28272),(8,t28273)])
theorem t11748_ok : checkTreeNode 11 72 7 [1,0,4,6,5,0,3,0,0,2] [] [] t11748 = true := by
  dsimp only [t11748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28269_ok,t28270_ok,t28271_ok,t28272_ok,t28273_ok]
  decide +kernel
def t11747 : CertTree := (.advance 0 2 t28268)
theorem t11747_ok : checkTreeNode 11 72 7 [1,6,4,0,5,0,3,0,0,2] [] [] t11747 = true := by
  dsimp only [t11747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28268_ok]
  decide +kernel
def t11746 : CertTree := (.dual 5001 [(682,p 0x1554a41c88e628d1483122082),(227,p 0x1521081e398a10840e1882)] [])
theorem t11746_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,3,0,0,2] [6] [] t11746 = true := by
  decide +kernel
def t11745 : CertTree := (.branch false t28263 [(1,t28264),(4,t28265),(5,t28266),(7,t28267)])
theorem t11745_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,3,0,6,2] [] [] t11745 = true := by
  dsimp only [t11745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28263_ok,t28264_ok,t28265_ok,t28266_ok,t28267_ok]
  decide +kernel
def t11744 : CertTree := (.conflictDup 2 4 6 8)
theorem t11744_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,3,6,0,2] [] [] t11744 = true := by
  decide +kernel
def t11743 : CertTree := (.conflictDup 2 4 5 7)
theorem t11743_ok : checkTreeNode 11 72 7 [1,0,4,5,0,6,3,0,0,2] [] [] t11743 = true := by
  decide +kernel
def t11742 : CertTree := (.branch false t28258 [(1,t28259),(5,t28260),(7,t28261),(8,t28262)])
theorem t11742_ok : checkTreeNode 11 72 7 [1,0,4,5,6,0,3,0,0,2] [] [] t11742 = true := by
  dsimp only [t11742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28258_ok,t28259_ok,t28260_ok,t28261_ok,t28262_ok]
  decide +kernel
def t11741 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t11741_ok : checkTreeNode 11 72 7 [1,6,4,5,0,0,3,0,0,2] [] [] t11741 = true := by
  decide +kernel
def t11740 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11740_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,3,0,0,2] [6] [] t11740 = true := by
  decide +kernel
def t11739 : CertTree := (.branch false t28252 [(3,t28253),(4,t28254),(5,t28255),(7,t28256),(8,t28257)])
theorem t11739_ok : checkTreeNode 11 72 7 [1,5,4,0,0,0,3,0,0,2] [] [] t11739 = true := by
  dsimp only [t11739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28252_ok,t28253_ok,t28254_ok,t28255_ok,t28256_ok,t28257_ok]
  decide +kernel
def t3716 : CertTree := (.branch false t11758 [(1,t11759),(3,t11760),(4,t11761),(5,t11762),(8,t11763)])
theorem t3716_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,3,5,0,2] [] [] t3716 = true := by
  dsimp only [t3716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11758_ok,t11759_ok,t11760_ok,t11761_ok,t11762_ok,t11763_ok]
  decide +kernel
def t3715 : CertTree := (.branch false t11752 [(1,t11753),(3,t11754),(4,t11755),(7,t11756),(8,t11757)])
theorem t3715_ok : checkTreeNode 11 72 6 [1,0,4,0,0,5,3,0,0,2] [] [] t3715 = true := by
  dsimp only [t3715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11752_ok,t11753_ok,t11754_ok,t11755_ok,t11756_ok,t11757_ok]
  decide +kernel
def t3714 : CertTree := (.branch false t11746 [(1,t11747),(3,t11748),(5,t11749),(7,t11750),(8,t11751)])
theorem t3714_ok : checkTreeNode 11 72 6 [1,0,4,0,5,0,3,0,0,2] [] [] t3714 = true := by
  dsimp only [t3714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11746_ok,t11747_ok,t11748_ok,t11749_ok,t11750_ok,t11751_ok]
  decide +kernel
def t3713 : CertTree := (.branch false t11740 [(1,t11741),(4,t11742),(5,t11743),(7,t11744),(8,t11745)])
theorem t3713_ok : checkTreeNode 11 72 6 [1,0,4,5,0,0,3,0,0,2] [] [] t3713 = true := by
  dsimp only [t3713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11740_ok,t11741_ok,t11742_ok,t11743_ok,t11744_ok,t11745_ok]
  decide +kernel
def t3712 : CertTree := (.advance 0 2 t11739)
theorem t3712_ok : checkTreeNode 11 72 6 [1,5,4,0,0,0,3,0,0,2] [] [] t3712 = true := by
  dsimp only [t3712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11739_ok]
  decide +kernel
def t3711 : CertTree := (.dual 10002 [(1364,p 0x2aa9483913cd1483122082),(454,p 0x2a42103cd10840a1082),(455,p 0x14948d14a50a1082)] [])
theorem t3711_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,3,0,0,2] [5] [] t3711 = true := by
  decide +kernel
end Pure11L72
