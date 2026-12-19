import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187178 : CertTree := (.conflictDup 3 5 6 8)
theorem t187178_ok : checkTreeNode 12 85 14 [1,2,0,10,9,8,6,13,5,7,4] [] [] t187178 = true := by
  decide +kernel
def t187177 : CertTree := (.conflictDup 0 3 8 11)
theorem t187177_ok : checkTreeNode 12 85 14 [1,2,13,10,9,8,6,0,5,7,4] [] [] t187177 = true := by
  decide +kernel
def t187176 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187176_ok : checkTreeNode 12 85 14 [1,2,0,10,9,8,6,0,5,7,4] [13] [] t187176 = true := by
  decide +kernel
def t187175 : CertTree := (.conflictDup 4 6 7 9)
theorem t187175_ok : checkTreeNode 12 85 14 [1,2,0,9,10,8,6,13,5,7,4] [] [] t187175 = true := by
  decide +kernel
def t187174 : CertTree := (.conflictDup 0 3 8 11)
theorem t187174_ok : checkTreeNode 12 85 14 [1,2,13,9,10,8,6,0,5,7,4] [] [] t187174 = true := by
  decide +kernel
def t187173 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187173_ok : checkTreeNode 12 85 14 [1,2,0,9,10,8,6,0,5,7,4] [13] [] t187173 = true := by
  decide +kernel
def t187172 : CertTree := (.conflictDup 3 5 7 9)
theorem t187172_ok : checkTreeNode 12 85 14 [1,2,0,10,8,9,6,13,5,7,4] [] [] t187172 = true := by
  decide +kernel
def t187171 : CertTree := (.conflictDup 0 3 8 11)
theorem t187171_ok : checkTreeNode 12 85 14 [1,2,13,10,8,9,6,0,5,7,4] [] [] t187171 = true := by
  decide +kernel
def t187170 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187170_ok : checkTreeNode 12 85 14 [1,2,0,10,8,9,6,0,5,7,4] [13] [] t187170 = true := by
  decide +kernel
def t187169 : CertTree := (.conflictDup 4 7 7 10)
theorem t187169_ok : checkTreeNode 12 85 14 [1,2,0,8,10,9,6,13,5,7,4] [] [] t187169 = true := by
  decide +kernel
def t187168 : CertTree := (.conflictDup 0 3 8 11)
theorem t187168_ok : checkTreeNode 12 85 14 [1,2,13,8,10,9,6,0,5,7,4] [] [] t187168 = true := by
  decide +kernel
def t187167 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187167_ok : checkTreeNode 12 85 14 [1,2,0,8,10,9,6,0,5,7,4] [13] [] t187167 = true := by
  decide +kernel
def t187166 : CertTree := (.conflictDup 7 9 9 11)
theorem t187166_ok : checkTreeNode 12 85 14 [1,2,8,0,7,9,6,12,5,13,4] [] [] t187166 = true := by
  decide +kernel
def t187165 : CertTree := (.conflictDup 1 4 6 9)
theorem t187165_ok : checkTreeNode 12 85 14 [1,2,8,13,7,9,6,12,5,0,4] [] [] t187165 = true := by
  decide +kernel
def t187164 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t187164_ok : checkTreeNode 12 85 14 [1,2,8,0,7,9,6,12,5,0,4] [13] [] t187164 = true := by
  decide +kernel
def t159254 : CertTree := (.branch false t187176 [(2,t187177),(7,t187178)])
theorem t159254_ok : checkTreeNode 12 85 13 [1,2,0,10,9,8,6,0,5,7,4] [] [] t159254 = true := by
  dsimp only [t159254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187176_ok,t187177_ok,t187178_ok]
  decide +kernel
def t159253 : CertTree := (.branch false t187173 [(2,t187174),(7,t187175)])
theorem t159253_ok : checkTreeNode 12 85 13 [1,2,0,9,10,8,6,0,5,7,4] [] [] t159253 = true := by
  dsimp only [t159253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187173_ok,t187174_ok,t187175_ok]
  decide +kernel
def t159252 : CertTree := (.branch false t187170 [(2,t187171),(7,t187172)])
theorem t159252_ok : checkTreeNode 12 85 13 [1,2,0,10,8,9,6,0,5,7,4] [] [] t159252 = true := by
  dsimp only [t159252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187170_ok,t187171_ok,t187172_ok]
  decide +kernel
def t159251 : CertTree := (.branch false t187167 [(2,t187168),(7,t187169)])
theorem t159251_ok : checkTreeNode 12 85 13 [1,2,0,8,10,9,6,0,5,7,4] [] [] t159251 = true := by
  dsimp only [t159251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187167_ok,t187168_ok,t187169_ok]
  decide +kernel
def t159250 : CertTree := (.conflictDup 4 6 9 11)
theorem t159250_ok : checkTreeNode 12 85 13 [1,2,8,0,7,9,6,0,5,12,4] [] [] t159250 = true := by
  decide +kernel
def t159249 : CertTree := (.branch false t187164 [(3,t187165),(9,t187166)])
theorem t159249_ok : checkTreeNode 12 85 13 [1,2,8,0,7,9,6,12,5,0,4] [] [] t159249 = true := by
  dsimp only [t159249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187164_ok,t187165_ok,t187166_ok]
  decide +kernel
def t159248 : CertTree := (.conflictDup 1 4 4 7)
theorem t159248_ok : checkTreeNode 12 85 13 [1,2,8,12,7,9,6,0,5,0,4] [] [] t159248 = true := by
  decide +kernel
def t159247 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159247_ok : checkTreeNode 12 85 13 [1,2,8,0,7,9,6,0,5,0,4] [12] [] t159247 = true := by
  decide +kernel
def t120318 : CertTree := (.advance 8 10 t159254)
theorem t120318_ok : checkTreeNode 12 85 12 [1,2,0,10,9,8,6,0,5,7,4] [] [] t120318 = true := by
  dsimp only [t120318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159254_ok]
  decide +kernel
def t120317 : CertTree := (.advance 8 10 t159253)
theorem t120317_ok : checkTreeNode 12 85 12 [1,2,0,9,10,8,6,0,5,7,4] [] [] t120317 = true := by
  dsimp only [t120317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159253_ok]
  decide +kernel
def t120316 : CertTree := (.advance 8 10 t159252)
theorem t120316_ok : checkTreeNode 12 85 12 [1,2,0,10,8,9,6,0,5,7,4] [] [] t120316 = true := by
  dsimp only [t120316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159252_ok]
  decide +kernel
def t120315 : CertTree := (.advance 8 10 t159251)
theorem t120315_ok : checkTreeNode 12 85 12 [1,2,0,8,10,9,6,0,5,7,4] [] [] t120315 = true := by
  dsimp only [t120315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159251_ok]
  decide +kernel
def t120314 : CertTree := (.conflictDup 3 7 7 11)
theorem t120314_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,6,11,5,10,4] [] [] t120314 = true := by
  decide +kernel
def t120313 : CertTree := (.conflictDup 0 3 9 11)
theorem t120313_ok : checkTreeNode 12 85 12 [1,2,11,8,9,7,6,0,5,10,4] [] [] t120313 = true := by
  decide +kernel
def t120312 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t120312_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,6,0,5,10,4] [11] [] t120312 = true := by
  decide +kernel
def t120311 : CertTree := (.conflictDup 3 6 7 10)
theorem t120311_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,11,5,9,4] [] [] t120311 = true := by
  decide +kernel
def t120310 : CertTree := (.conflictDup 1 3 9 11)
theorem t120310_ok : checkTreeNode 12 85 12 [1,2,11,8,7,10,6,0,5,9,4] [] [] t120310 = true := by
  decide +kernel
def t120309 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t120309_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,0,5,9,4] [11] [] t120309 = true := by
  decide +kernel
def t120308 : CertTree := (.branch false t159247 [(3,t159248),(7,t159249),(9,t159250)])
theorem t120308_ok : checkTreeNode 12 85 12 [1,2,8,0,7,9,6,0,5,0,4] [] [] t120308 = true := by
  dsimp only [t120308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159247_ok,t159248_ok,t159249_ok,t159250_ok]
  decide +kernel
def t83304 : CertTree := (.conflictDup 6 8 8 11)
theorem t83304_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,6,10,5,7,4] [] [] t83304 = true := by
  decide +kernel
def t83303 : CertTree := (.advance 9 11 t120318)
theorem t83303_ok : checkTreeNode 12 85 11 [1,2,0,10,9,8,6,0,5,7,4] [] [] t83303 = true := by
  dsimp only [t83303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120318_ok]
  decide +kernel
def t83302 : CertTree := (.conflictDup 1 3 8 10)
theorem t83302_ok : checkTreeNode 12 85 11 [1,2,10,0,9,8,6,0,5,7,4] [] [] t83302 = true := by
  decide +kernel
def t83301 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83301_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,6,0,5,7,4] [10] [] t83301 = true := by
  decide +kernel
def t83300 : CertTree := (.conflictDup 6 8 8 11)
theorem t83300_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,6,10,5,7,4] [] [] t83300 = true := by
  decide +kernel
def t83299 : CertTree := (.advance 9 11 t120317)
theorem t83299_ok : checkTreeNode 12 85 11 [1,2,0,9,10,8,6,0,5,7,4] [] [] t83299 = true := by
  dsimp only [t83299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120317_ok]
  decide +kernel
def t83298 : CertTree := (.conflictDup 1 3 8 10)
theorem t83298_ok : checkTreeNode 12 85 11 [1,2,10,9,0,8,6,0,5,7,4] [] [] t83298 = true := by
  decide +kernel
def t83297 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83297_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,6,0,5,7,4] [10] [] t83297 = true := by
  decide +kernel
def t83296 : CertTree := (.conflictDup 6 8 8 11)
theorem t83296_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,6,10,5,7,4] [] [] t83296 = true := by
  decide +kernel
def t83295 : CertTree := (.advance 9 11 t120316)
theorem t83295_ok : checkTreeNode 12 85 11 [1,2,0,10,8,9,6,0,5,7,4] [] [] t83295 = true := by
  dsimp only [t83295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120316_ok]
  decide +kernel
def t83294 : CertTree := (.conflictDup 1 3 8 10)
theorem t83294_ok : checkTreeNode 12 85 11 [1,2,10,0,8,9,6,0,5,7,4] [] [] t83294 = true := by
  decide +kernel
def t83293 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83293_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,6,0,5,7,4] [10] [] t83293 = true := by
  decide +kernel
def t83292 : CertTree := (.conflictDup 6 8 8 11)
theorem t83292_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,6,10,5,7,4] [] [] t83292 = true := by
  decide +kernel
def t83291 : CertTree := (.conflictDup 5 7 8 11)
theorem t83291_ok : checkTreeNode 12 85 11 [1,2,0,9,8,10,6,0,5,7,4] [] [] t83291 = true := by
  decide +kernel
def t83290 : CertTree := (.conflictDup 1 3 8 10)
theorem t83290_ok : checkTreeNode 12 85 11 [1,2,10,9,8,0,6,0,5,7,4] [] [] t83290 = true := by
  decide +kernel
def t83289 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83289_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,6,0,5,7,4] [10] [] t83289 = true := by
  decide +kernel
def t83288 : CertTree := (.conflictDup 6 8 8 11)
theorem t83288_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,6,10,5,7,4] [] [] t83288 = true := by
  decide +kernel
def t83287 : CertTree := (.advance 9 11 t120315)
theorem t83287_ok : checkTreeNode 12 85 11 [1,2,0,8,10,9,6,0,5,7,4] [] [] t83287 = true := by
  dsimp only [t83287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120315_ok]
  decide +kernel
def t83286 : CertTree := (.conflictDup 1 3 8 10)
theorem t83286_ok : checkTreeNode 12 85 11 [1,2,10,8,0,9,6,0,5,7,4] [] [] t83286 = true := by
  decide +kernel
def t83285 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83285_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,6,0,5,7,4] [10] [] t83285 = true := by
  decide +kernel
def t83284 : CertTree := (.conflictDup 6 8 8 11)
theorem t83284_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,6,10,5,7,4] [] [] t83284 = true := by
  decide +kernel
def t83283 : CertTree := (.conflictDup 5 7 8 11)
theorem t83283_ok : checkTreeNode 12 85 11 [1,2,0,8,9,10,6,0,5,7,4] [] [] t83283 = true := by
  decide +kernel
def t83282 : CertTree := (.conflictDup 1 3 8 10)
theorem t83282_ok : checkTreeNode 12 85 11 [1,2,10,8,9,0,6,0,5,7,4] [] [] t83282 = true := by
  decide +kernel
def t83281 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83281_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,6,0,5,7,4] [10] [] t83281 = true := by
  decide +kernel
def t83280 : CertTree := (.conflictDup 4 6 8 10)
theorem t83280_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,6,0,5,10,4] [] [] t83280 = true := by
  decide +kernel
def t83279 : CertTree := (.conflictDup 4 6 7 9)
theorem t83279_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,6,10,5,0,4] [] [] t83279 = true := by
  decide +kernel
def t83278 : CertTree := (.conflictDup 0 3 5 7)
theorem t83278_ok : checkTreeNode 12 85 11 [1,2,10,9,8,7,6,0,5,0,4] [] [] t83278 = true := by
  decide +kernel
def t83277 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83277_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,6,0,5,0,4] [10] [] t83277 = true := by
  decide +kernel
def t83276 : CertTree := (.conflictDup 4 6 8 10)
theorem t83276_ok : checkTreeNode 12 85 11 [1,2,9,0,8,7,6,0,5,10,4] [] [] t83276 = true := by
  decide +kernel
def t83275 : CertTree := (.conflictDup 4 6 7 9)
theorem t83275_ok : checkTreeNode 12 85 11 [1,2,9,0,8,7,6,10,5,0,4] [] [] t83275 = true := by
  decide +kernel
def t83274 : CertTree := (.conflictDup 1 4 4 7)
theorem t83274_ok : checkTreeNode 12 85 11 [1,2,9,10,8,7,6,0,5,0,4] [] [] t83274 = true := by
  decide +kernel
def t83273 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t83273_ok : checkTreeNode 12 85 11 [1,2,9,0,8,7,6,0,5,0,4] [10] [] t83273 = true := by
  decide +kernel
def t83272 : CertTree := (.branch false t120312 [(2,t120313),(7,t120314)])
theorem t83272_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,6,0,5,10,4] [] [] t83272 = true := by
  dsimp only [t83272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120312_ok,t120313_ok,t120314_ok]
  decide +kernel
def t83271 : CertTree := (.conflictDup 4 6 6 8)
theorem t83271_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,6,10,5,0,4] [] [] t83271 = true := by
  decide +kernel
def t83270 : CertTree := (.conflictDup 0 3 5 7)
theorem t83270_ok : checkTreeNode 12 85 11 [1,2,10,8,9,7,6,0,5,0,4] [] [] t83270 = true := by
  decide +kernel
def t83269 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83269_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,6,0,5,0,4] [10] [] t83269 = true := by
  decide +kernel
def t83268 : CertTree := (.conflictDup 5 7 7 9)
theorem t83268_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,6,10,5,8,4] [] [] t83268 = true := by
  decide +kernel
def t83267 : CertTree := (.conflictDup 3 5 8 11)
theorem t83267_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,6,0,5,8,4] [] [] t83267 = true := by
  decide +kernel
def t83266 : CertTree := (.conflictDup 1 3 9 11)
theorem t83266_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,6,0,5,8,4] [] [] t83266 = true := by
  decide +kernel
def t83265 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83265_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,6,0,5,8,4] [10] [] t83265 = true := by
  decide +kernel
def t83264 : CertTree := (.conflictDup 3 5 6 8)
theorem t83264_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,6,10,5,8,4] [] [] t83264 = true := by
  decide +kernel
def t83263 : CertTree := (.conflictDup 4 6 8 11)
theorem t83263_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,6,0,5,8,4] [] [] t83263 = true := by
  decide +kernel
def t83262 : CertTree := (.conflictDup 1 3 9 11)
theorem t83262_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,6,0,5,8,4] [] [] t83262 = true := by
  decide +kernel
def t83261 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83261_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,6,0,5,8,4] [10] [] t83261 = true := by
  decide +kernel
def t83260 : CertTree := (.conflictDup 5 7 9 11)
theorem t83260_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,6,0,5,10,4] [] [] t83260 = true := by
  decide +kernel
def t83259 : CertTree := (.conflictDup 4 6 7 9)
theorem t83259_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,6,10,5,0,4] [] [] t83259 = true := by
  decide +kernel
def t83258 : CertTree := (.conflictDup 1 4 4 7)
theorem t83258_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,6,0,5,0,4] [] [] t83258 = true := by
  decide +kernel
def t83257 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83257_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,6,0,5,0,4] [10] [] t83257 = true := by
  decide +kernel
def t83256 : CertTree := (.conflictDup 5 7 9 11)
theorem t83256_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,6,0,5,10,4] [] [] t83256 = true := by
  decide +kernel
def t83255 : CertTree := (.conflictDup 4 6 7 9)
theorem t83255_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,6,10,5,0,4] [] [] t83255 = true := by
  decide +kernel
def t83254 : CertTree := (.conflictDup 1 4 4 7)
theorem t83254_ok : checkTreeNode 12 85 11 [1,2,9,10,7,8,6,0,5,0,4] [] [] t83254 = true := by
  decide +kernel
def t83253 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t83253_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,6,0,5,0,4] [10] [] t83253 = true := by
  decide +kernel
def t83252 : CertTree := (.conflictDup 3 5 7 9)
theorem t83252_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,10,5,9,4] [] [] t83252 = true := by
  decide +kernel
def t83251 : CertTree := (.branch false t120309 [(2,t120310),(7,t120311)])
theorem t83251_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,6,0,5,9,4] [] [] t83251 = true := by
  dsimp only [t83251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120309_ok,t120310_ok,t120311_ok]
  decide +kernel
def t83250 : CertTree := (.conflictDup 0 3 9 11)
theorem t83250_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,6,0,5,9,4] [] [] t83250 = true := by
  decide +kernel
def t83249 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83249_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,0,5,9,4] [10] [] t83249 = true := by
  decide +kernel
def t83248 : CertTree := (.advance 0 3 t120308)
theorem t83248_ok : checkTreeNode 12 85 11 [1,2,8,0,7,9,6,0,5,0,4] [] [] t83248 = true := by
  dsimp only [t83248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120308_ok]
  decide +kernel
def t83247 : CertTree := (.conflictDup 5 7 7 9)
theorem t83247_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,6,10,5,8,4] [] [] t83247 = true := by
  decide +kernel
def t83246 : CertTree := (.conflictDup 3 5 8 11)
theorem t83246_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,6,0,5,8,4] [] [] t83246 = true := by
  decide +kernel
def t83245 : CertTree := (.conflictDup 1 3 9 11)
theorem t83245_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,6,0,5,8,4] [] [] t83245 = true := by
  decide +kernel
def t83244 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83244_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,6,0,5,8,4] [10] [] t83244 = true := by
  decide +kernel
def t83243 : CertTree := (.conflictDup 3 5 6 8)
theorem t83243_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,6,10,5,8,4] [] [] t83243 = true := by
  decide +kernel
def t83242 : CertTree := (.conflictDup 3 5 5 7)
theorem t83242_ok : checkTreeNode 12 85 11 [1,2,0,7,9,10,6,0,5,8,4] [] [] t83242 = true := by
  decide +kernel
def t83241 : CertTree := (.conflictDup 1 3 9 11)
theorem t83241_ok : checkTreeNode 12 85 11 [1,2,10,7,9,0,6,0,5,8,4] [] [] t83241 = true := by
  decide +kernel
def t83240 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83240_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,6,0,5,8,4] [10] [] t83240 = true := by
  decide +kernel
def t83239 : CertTree := (.conflictDup 5 7 9 11)
theorem t83239_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,6,0,5,10,4] [] [] t83239 = true := by
  decide +kernel
def t83238 : CertTree := (.conflictDup 3 5 6 8)
theorem t83238_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,6,10,5,0,4] [] [] t83238 = true := by
  decide +kernel
def t83237 : CertTree := (.conflictDup 2 4 4 6)
theorem t83237_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,6,0,5,0,4] [] [] t83237 = true := by
  decide +kernel
def t83236 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83236_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,6,0,5,0,4] [10] [] t83236 = true := by
  decide +kernel
def t83235 : CertTree := (.conflictDup 3 5 7 9)
theorem t83235_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,10,5,9,4] [] [] t83235 = true := by
  decide +kernel
def t83234 : CertTree := (.conflictDup 4 6 8 11)
theorem t83234_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,6,0,5,9,4] [] [] t83234 = true := by
  decide +kernel
def t83233 : CertTree := (.conflictDup 0 3 9 11)
theorem t83233_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,6,0,5,9,4] [] [] t83233 = true := by
  decide +kernel
def t83232 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83232_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,0,5,9,4] [10] [] t83232 = true := by
  decide +kernel
def t47588 : CertTree := (.conflictDup 5 7 7 9)
theorem t47588_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,9,5,7,4] [] [] t47588 = true := by
  decide +kernel
def t47587 : CertTree := (.branch false t83301 [(2,t83302),(3,t83303),(7,t83304)])
theorem t47587_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,6,0,5,7,4] [] [] t47587 = true := by
  dsimp only [t47587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83301_ok,t83302_ok,t83303_ok,t83304_ok]
  decide +kernel
def t47586 : CertTree := (.branch false t83297 [(2,t83298),(4,t83299),(7,t83300)])
theorem t47586_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,6,0,5,7,4] [] [] t47586 = true := by
  dsimp only [t47586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83297_ok,t83298_ok,t83299_ok,t83300_ok]
  decide +kernel
def t47585 : CertTree := (.conflictDup 1 3 9 11)
theorem t47585_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,6,0,5,7,4] [] [] t47585 = true := by
  decide +kernel
def t47584 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t47584_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,0,5,7,4] [9] [] t47584 = true := by
  decide +kernel
def t47583 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47583_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,9,5,7,4] [] [] t47583 = true := by
  decide +kernel
def t47582 : CertTree := (.branch false t83293 [(2,t83294),(3,t83295),(7,t83296)])
theorem t47582_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,6,0,5,7,4] [] [] t47582 = true := by
  dsimp only [t47582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83293_ok,t83294_ok,t83295_ok,t83296_ok]
  decide +kernel
def t47581 : CertTree := (.branch false t83289 [(2,t83290),(5,t83291),(7,t83292)])
theorem t47581_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,6,0,5,7,4] [] [] t47581 = true := by
  dsimp only [t47581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83289_ok,t83290_ok,t83291_ok,t83292_ok]
  decide +kernel
def t47580 : CertTree := (.conflictDup 1 3 9 11)
theorem t47580_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,6,0,5,7,4] [] [] t47580 = true := by
  decide +kernel
def t47579 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t47579_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,0,5,7,4] [9] [] t47579 = true := by
  decide +kernel
def t47578 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47578_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,9,5,7,4] [] [] t47578 = true := by
  decide +kernel
def t47577 : CertTree := (.branch false t83285 [(2,t83286),(4,t83287),(7,t83288)])
theorem t47577_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,6,0,5,7,4] [] [] t47577 = true := by
  dsimp only [t47577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83285_ok,t83286_ok,t83287_ok,t83288_ok]
  decide +kernel
def t47576 : CertTree := (.branch false t83281 [(2,t83282),(5,t83283),(7,t83284)])
theorem t47576_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,6,0,5,7,4] [] [] t47576 = true := by
  dsimp only [t47576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83281_ok,t83282_ok,t83283_ok,t83284_ok]
  decide +kernel
def t47575 : CertTree := (.conflictDup 1 3 9 11)
theorem t47575_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,6,0,5,7,4] [] [] t47575 = true := by
  decide +kernel
def t47574 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t47574_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,0,5,7,4] [9] [] t47574 = true := by
  decide +kernel
def t47573 : CertTree := (.conflictDup 5 7 9 11)
theorem t47573_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,0,5,9,4] [] [] t47573 = true := by
  decide +kernel
def t47572 : CertTree := (.conflictDup 4 6 6 8)
theorem t47572_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,9,5,0,4] [] [] t47572 = true := by
  decide +kernel
def t47571 : CertTree := (.branch false t83277 [(2,t83278),(7,t83279),(9,t83280)])
theorem t47571_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,6,0,5,0,4] [] [] t47571 = true := by
  dsimp only [t47571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83277_ok,t83278_ok,t83279_ok,t83280_ok]
  decide +kernel
def t47570 : CertTree := (.branch false t83273 [(3,t83274),(7,t83275),(9,t83276)])
theorem t47570_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,6,0,5,0,4] [] [] t47570 = true := by
  dsimp only [t47570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83273_ok,t83274_ok,t83275_ok,t83276_ok]
  decide +kernel
def t47569 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t47569_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,0,5,0,4] [9] [] t47569 = true := by
  decide +kernel
def t47568 : CertTree := (.conflictDup 5 7 9 11)
theorem t47568_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,0,5,9,4] [] [] t47568 = true := by
  decide +kernel
def t47567 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47567_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,9,5,0,4] [] [] t47567 = true := by
  decide +kernel
def t47566 : CertTree := (.branch false t83269 [(2,t83270),(7,t83271),(9,t83272)])
theorem t47566_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,6,0,5,0,4] [] [] t47566 = true := by
  dsimp only [t47566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83269_ok,t83270_ok,t83271_ok,t83272_ok]
  decide +kernel
def t47565 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t47565_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,6,0,5,0,4] [] [] t47565 = true := by
  decide +kernel
def t47564 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t47564_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,0,5,0,4] [9] [] t47564 = true := by
  decide +kernel
def t47563 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47563_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,9,5,8,4] [] [] t47563 = true := by
  decide +kernel
def t47562 : CertTree := (.branch false t83265 [(2,t83266),(3,t83267),(7,t83268)])
theorem t47562_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,6,0,5,8,4] [] [] t47562 = true := by
  dsimp only [t47562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83265_ok,t83266_ok,t83267_ok,t83268_ok]
  decide +kernel
def t47561 : CertTree := (.branch false t83261 [(2,t83262),(5,t83263),(7,t83264)])
theorem t47561_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,6,0,5,8,4] [] [] t47561 = true := by
  dsimp only [t47561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83261_ok,t83262_ok,t83263_ok,t83264_ok]
  decide +kernel
def t47560 : CertTree := (.conflictDup 0 3 9 11)
theorem t47560_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,6,0,5,8,4] [] [] t47560 = true := by
  decide +kernel
def t47559 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t47559_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,0,5,8,4] [9] [] t47559 = true := by
  decide +kernel
def t47558 : CertTree := (.conflictDup 5 7 8 10)
theorem t47558_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,0,5,9,4] [] [] t47558 = true := by
  decide +kernel
def t47557 : CertTree := (.conflictDup 5 7 7 9)
theorem t47557_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,9,5,0,4] [] [] t47557 = true := by
  decide +kernel
def t47556 : CertTree := (.branch false t83257 [(2,t83258),(7,t83259),(9,t83260)])
theorem t47556_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,6,0,5,0,4] [] [] t47556 = true := by
  dsimp only [t47556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83257_ok,t83258_ok,t83259_ok,t83260_ok]
  decide +kernel
def t47555 : CertTree := (.branch false t83253 [(3,t83254),(7,t83255),(9,t83256)])
theorem t47555_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,6,0,5,0,4] [] [] t47555 = true := by
  dsimp only [t47555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83253_ok,t83254_ok,t83255_ok,t83256_ok]
  decide +kernel
def t47554 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t47554_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,0,5,0,4] [9] [] t47554 = true := by
  decide +kernel
def t47553 : CertTree := (.branch false t83249 [(2,t83250),(5,t83251),(7,t83252)])
theorem t47553_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,0,5,9,4] [] [] t47553 = true := by
  dsimp only [t47553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83249_ok,t83250_ok,t83251_ok,t83252_ok]
  decide +kernel
def t47552 : CertTree := (.conflictDup 3 5 6 8)
theorem t47552_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,9,5,0,4] [] [] t47552 = true := by
  decide +kernel
def t47551 : CertTree := (.conflictDup 3 5 5 7)
theorem t47551_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,6,0,5,0,4] [] [] t47551 = true := by
  decide +kernel
def t47550 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47550_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,6,0,5,0,4] [] [] t47550 = true := by
  decide +kernel
def t47549 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t47549_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,0,5,0,4] [9] [] t47549 = true := by
  decide +kernel
def t47548 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t47548_ok : checkTreeNode 12 85 10 [1,2,8,0,7,0,6,0,5,9,4] [] [] t47548 = true := by
  decide +kernel
def t47547 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t47547_ok : checkTreeNode 12 85 10 [1,2,8,0,7,0,6,9,5,0,4] [] [] t47547 = true := by
  decide +kernel
def t47546 : CertTree := (.advance 1 3 t83248)
theorem t47546_ok : checkTreeNode 12 85 10 [1,2,8,0,7,9,6,0,5,0,4] [] [] t47546 = true := by
  dsimp only [t47546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83248_ok]
  decide +kernel
def t47545 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47545_ok : checkTreeNode 12 85 10 [1,2,8,9,7,0,6,0,5,0,4] [] [] t47545 = true := by
  decide +kernel
def t47544 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t47544_ok : checkTreeNode 12 85 10 [1,2,8,0,7,0,6,0,5,0,4] [9] [] t47544 = true := by
  decide +kernel
def t47543 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47543_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,9,5,8,4] [] [] t47543 = true := by
  decide +kernel
def t47542 : CertTree := (.branch false t83244 [(2,t83245),(4,t83246),(7,t83247)])
theorem t47542_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,6,0,5,8,4] [] [] t47542 = true := by
  dsimp only [t47542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83244_ok,t83245_ok,t83246_ok,t83247_ok]
  decide +kernel
def t47541 : CertTree := (.branch false t83240 [(2,t83241),(5,t83242),(7,t83243)])
theorem t47541_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,6,0,5,8,4] [] [] t47541 = true := by
  dsimp only [t47541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83240_ok,t83241_ok,t83242_ok,t83243_ok]
  decide +kernel
def t47540 : CertTree := (.conflictDup 0 3 9 11)
theorem t47540_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,6,0,5,8,4] [] [] t47540 = true := by
  decide +kernel
def t47539 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t47539_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,0,5,8,4] [9] [] t47539 = true := by
  decide +kernel
def t47538 : CertTree := (.conflictDup 5 7 8 10)
theorem t47538_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,0,5,9,4] [] [] t47538 = true := by
  decide +kernel
def t47537 : CertTree := (.conflictDup 5 7 7 9)
theorem t47537_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,9,5,0,4] [] [] t47537 = true := by
  decide +kernel
def t47536 : CertTree := (.branch false t83236 [(2,t83237),(7,t83238),(9,t83239)])
theorem t47536_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,6,0,5,0,4] [] [] t47536 = true := by
  dsimp only [t47536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83236_ok,t83237_ok,t83238_ok,t83239_ok]
  decide +kernel
def t47535 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t47535_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,6,0,5,0,4] [] [] t47535 = true := by
  decide +kernel
def t47534 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t47534_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,0,5,0,4] [9] [] t47534 = true := by
  decide +kernel
def t47533 : CertTree := (.branch false t83232 [(2,t83233),(5,t83234),(7,t83235)])
theorem t47533_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,0,5,9,4] [] [] t47533 = true := by
  dsimp only [t47533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83232_ok,t83233_ok,t83234_ok,t83235_ok]
  decide +kernel
def t47532 : CertTree := (.conflictDup 3 5 6 8)
theorem t47532_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,9,5,0,4] [] [] t47532 = true := by
  decide +kernel
def t47531 : CertTree := (.conflictDup 3 5 5 7)
theorem t47531_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,6,0,5,0,4] [] [] t47531 = true := by
  decide +kernel
def t47530 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47530_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,6,0,5,0,4] [] [] t47530 = true := by
  decide +kernel
def t47529 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t47529_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,0,5,0,4] [9] [] t47529 = true := by
  decide +kernel
def t24134 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t24134_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,8,5,7,4] [] [] t24134 = true := by
  decide +kernel
def t24133 : CertTree := (.branch false t47584 [(2,t47585),(3,t47586),(4,t47587),(7,t47588)])
theorem t24133_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,0,5,7,4] [] [] t24133 = true := by
  dsimp only [t24133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47584_ok,t47585_ok,t47586_ok,t47587_ok,t47588_ok]
  decide +kernel
def t24132 : CertTree := (.branch false t47579 [(2,t47580),(3,t47581),(5,t47582),(7,t47583)])
theorem t24132_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,0,5,7,4] [] [] t24132 = true := by
  dsimp only [t24132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47579_ok,t47580_ok,t47581_ok,t47582_ok,t47583_ok]
  decide +kernel
def t24131 : CertTree := (.branch false t47574 [(2,t47575),(4,t47576),(5,t47577),(7,t47578)])
theorem t24131_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,0,5,7,4] [] [] t24131 = true := by
  dsimp only [t24131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47574_ok,t47575_ok,t47576_ok,t47577_ok,t47578_ok]
  decide +kernel
def t24130 : CertTree := (.conflictDup 0 3 9 11)
theorem t24130_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,0,5,7,4] [] [] t24130 = true := by
  decide +kernel
def t24129 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t24129_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,0,5,7,4] [8] [] t24129 = true := by
  decide +kernel
def t24128 : CertTree := (.conflictDup 5 7 8 10)
theorem t24128_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,5,8,4] [] [] t24128 = true := by
  decide +kernel
def t24127 : CertTree := (.conflictDup 5 7 7 9)
theorem t24127_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,8,5,0,4] [] [] t24127 = true := by
  decide +kernel
def t24126 : CertTree := (.branch false t47569 [(2,t47570),(3,t47571),(7,t47572),(9,t47573)])
theorem t24126_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,6,0,5,0,4] [] [] t24126 = true := by
  dsimp only [t24126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47569_ok,t47570_ok,t47571_ok,t47572_ok,t47573_ok]
  decide +kernel
def t24125 : CertTree := (.branch false t47564 [(2,t47565),(4,t47566),(7,t47567),(9,t47568)])
theorem t24125_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,6,0,5,0,4] [] [] t24125 = true := by
  dsimp only [t24125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47564_ok,t47565_ok,t47566_ok,t47567_ok,t47568_ok]
  decide +kernel
def t24124 : CertTree := (.dual 11 [(2,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e529221081a2108)] [])
theorem t24124_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,6,0,5,0,4] [] [] t24124 = true := by
  decide +kernel
def t24123 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t24123_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,5,0,4] [8] [] t24123 = true := by
  decide +kernel
def t24122 : CertTree := (.branch false t47559 [(2,t47560),(3,t47561),(5,t47562),(7,t47563)])
theorem t24122_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,5,8,4] [] [] t24122 = true := by
  dsimp only [t24122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47559_ok,t47560_ok,t47561_ok,t47562_ok,t47563_ok]
  decide +kernel
def t24121 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t24121_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,8,5,0,4] [] [] t24121 = true := by
  decide +kernel
def t24120 : CertTree := (.branch false t47554 [(2,t47555),(3,t47556),(7,t47557),(9,t47558)])
theorem t24120_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,6,0,5,0,4] [] [] t24120 = true := by
  dsimp only [t24120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47554_ok,t47555_ok,t47556_ok,t47557_ok,t47558_ok]
  decide +kernel
def t24119 : CertTree := (.branch false t47549 [(2,t47550),(5,t47551),(7,t47552),(9,t47553)])
theorem t24119_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,6,0,5,0,4] [] [] t24119 = true := by
  dsimp only [t24119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47549_ok,t47550_ok,t47551_ok,t47552_ok,t47553_ok]
  decide +kernel
def t24118 : CertTree := (.branch false t47544 [(3,t47545),(5,t47546),(7,t47547),(9,t47548)])
theorem t24118_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,6,0,5,0,4] [] [] t24118 = true := by
  dsimp only [t24118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47544_ok,t47545_ok,t47546_ok,t47547_ok,t47548_ok]
  decide +kernel
def t24117 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t24117_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,5,0,4] [8] [] t24117 = true := by
  decide +kernel
def t24116 : CertTree := (.branch false t47539 [(2,t47540),(4,t47541),(5,t47542),(7,t47543)])
theorem t24116_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,5,8,4] [] [] t24116 = true := by
  dsimp only [t24116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47539_ok,t47540_ok,t47541_ok,t47542_ok,t47543_ok]
  decide +kernel
def t24115 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24115_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,8,5,0,4] [] [] t24115 = true := by
  decide +kernel
def t24114 : CertTree := (.branch false t47534 [(2,t47535),(4,t47536),(7,t47537),(9,t47538)])
theorem t24114_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,6,0,5,0,4] [] [] t24114 = true := by
  dsimp only [t24114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47534_ok,t47535_ok,t47536_ok,t47537_ok,t47538_ok]
  decide +kernel
def t24113 : CertTree := (.branch false t47529 [(2,t47530),(5,t47531),(7,t47532),(9,t47533)])
theorem t24113_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,6,0,5,0,4] [] [] t24113 = true := by
  dsimp only [t24113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47529_ok,t47530_ok,t47531_ok,t47532_ok,t47533_ok]
  decide +kernel
def t24112 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t24112_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,6,0,5,0,4] [] [] t24112 = true := by
  decide +kernel
def t24111 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t24111_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,5,0,4] [8] [] t24111 = true := by
  decide +kernel
def t11448 : CertTree := (.branch false t24129 [(2,t24130),(3,t24131),(4,t24132),(5,t24133),(7,t24134)])
theorem t11448_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,5,7,4] [] [] t11448 = true := by
  dsimp only [t11448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24129_ok,t24130_ok,t24131_ok,t24132_ok,t24133_ok,t24134_ok]
  decide +kernel
def t11447 : CertTree := (.dual 10000 [(227,p 0x2e5a922d4816a39344f34518828c2),(455,p 0x2e5a922d4816a39344d2c518828c2),(113,p 0x2e5a922d4816a39344d24418820c2),(455,p 0x2e5a922d4816a3933cd24418820c2)] [])
theorem t11447_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,7,5,0,4] [] [] t11447 = true := by
  decide +kernel
def t11446 : CertTree := (.branch false t24123 [(2,t24124),(3,t24125),(4,t24126),(7,t24127),(9,t24128)])
theorem t11446_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,0,5,0,4] [] [] t11446 = true := by
  dsimp only [t11446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24123_ok,t24124_ok,t24125_ok,t24126_ok,t24127_ok,t24128_ok]
  decide +kernel
def t11445 : CertTree := (.branch false t24117 [(2,t24118),(3,t24119),(5,t24120),(7,t24121),(9,t24122)])
theorem t11445_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,0,5,0,4] [] [] t11445 = true := by
  dsimp only [t11445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24117_ok,t24118_ok,t24119_ok,t24120_ok,t24121_ok,t24122_ok]
  decide +kernel
def t11444 : CertTree := (.branch false t24111 [(2,t24112),(4,t24113),(5,t24114),(7,t24115),(9,t24116)])
theorem t11444_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,0,5,0,4] [] [] t11444 = true := by
  dsimp only [t11444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24111_ok,t24112_ok,t24113_ok,t24114_ok,t24115_ok,t24116_ok]
  decide +kernel
def t11443 : CertTree := (.dual 11 [(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e52924c841c79a2108)] [])
theorem t11443_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,0,5,0,4] [] [] t11443 = true := by
  decide +kernel
def t11442 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t11442_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,5,0,4] [7] [] t11442 = true := by
  decide +kernel
def t4593 : CertTree := (.branch false t11442 [(2,t11443),(3,t11444),(4,t11445),(5,t11446),(7,t11447),(9,t11448)])
theorem t4593_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,0,5,0,4] [] [] t4593 = true := by
  dsimp only [t4593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11442_ok,t11443_ok,t11444_ok,t11445_ok,t11446_ok,t11447_ok,t11448_ok]
  decide +kernel
end Pure12L85
