import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211241 : CertTree := (.conflictDup 3 5 8 11)
theorem t211241_ok : checkTreeNode 12 85 20 [1,4,7,19,3,10,8,9,6,14,2] [] [] t211241 = true := by
  decide +kernel
def t211240 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211240_ok : checkTreeNode 12 85 20 [1,4,7,0,3,10,8,9,6,14,2] [19] [] t211240 = true := by
  decide +kernel
def t211170 : CertTree := (.branch false t211240 [(3,t211241)])
theorem t211170_ok : checkTreeNode 12 85 19 [1,4,7,0,3,10,8,9,6,14,2] [] [] t211170 = true := by
  dsimp only [t211170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211240_ok,t211241_ok]
  decide +kernel
def t211027 : CertTree := (.advance 5 7 t211170)
theorem t211027_ok : checkTreeNode 12 85 18 [1,4,7,0,3,10,8,9,6,14,2] [] [] t211027 = true := by
  dsimp only [t211027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211170_ok]
  decide +kernel
def t210574 : CertTree := (.advance 6 8 t211027)
theorem t210574_ok : checkTreeNode 12 85 17 [1,4,7,0,3,10,8,9,6,14,2] [] [] t210574 = true := by
  dsimp only [t210574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211027_ok]
  decide +kernel
def t209269 : CertTree := (.conflictDup 6 8 9 11)
theorem t209269_ok : checkTreeNode 12 85 16 [1,4,7,0,3,10,9,8,6,15,2] [] [] t209269 = true := by
  decide +kernel
def t209268 : CertTree := (.conflictDup 0 4 5 8)
theorem t209268_ok : checkTreeNode 12 85 16 [1,4,7,15,3,10,9,8,6,0,2] [] [] t209268 = true := by
  decide +kernel
def t209267 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t209267_ok : checkTreeNode 12 85 16 [1,4,7,0,3,10,9,8,6,0,2] [15] [] t209267 = true := by
  decide +kernel
def t209266 : CertTree := (.advance 9 11 t210574)
theorem t209266_ok : checkTreeNode 12 85 16 [1,4,7,0,3,10,8,9,6,14,2] [] [] t209266 = true := by
  dsimp only [t209266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210574_ok]
  decide +kernel
def t209265 : CertTree := (.conflictDup 4 7 8 11)
theorem t209265_ok : checkTreeNode 12 85 16 [1,4,8,0,3,11,10,6,15,7,2] [] [] t209265 = true := by
  decide +kernel
def t209264 : CertTree := (.conflictDup 1 4 5 8)
theorem t209264_ok : checkTreeNode 12 85 16 [1,4,8,15,3,11,10,6,0,7,2] [] [] t209264 = true := by
  decide +kernel
def t209263 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209263_ok : checkTreeNode 12 85 16 [1,4,8,0,3,11,10,6,0,7,2] [15] [] t209263 = true := by
  decide +kernel
def t205186 : CertTree := (.conflictDup 6 8 8 10)
theorem t205186_ok : checkTreeNode 12 85 15 [1,4,8,0,3,7,11,9,6,14,2] [] [] t205186 = true := by
  decide +kernel
def t205185 : CertTree := (.conflictDup 1 4 6 9)
theorem t205185_ok : checkTreeNode 12 85 15 [1,4,8,14,3,7,11,9,6,0,2] [] [] t205185 = true := by
  decide +kernel
def t205184 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t205184_ok : checkTreeNode 12 85 15 [1,4,8,0,3,7,11,9,6,0,2] [14] [] t205184 = true := by
  decide +kernel
def t205183 : CertTree := (.conflictDup 5 7 9 11)
theorem t205183_ok : checkTreeNode 12 85 15 [1,4,8,0,3,7,9,11,6,14,2] [] [] t205183 = true := by
  decide +kernel
def t205182 : CertTree := (.conflictDup 3 5 7 9)
theorem t205182_ok : checkTreeNode 12 85 15 [1,4,8,14,3,7,9,11,6,0,2] [] [] t205182 = true := by
  decide +kernel
def t205181 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t205181_ok : checkTreeNode 12 85 15 [1,4,8,0,3,7,9,11,6,0,2] [14] [] t205181 = true := by
  decide +kernel
def t205180 : CertTree := (.conflictDup 0 5 7 11)
theorem t205180_ok : checkTreeNode 12 85 15 [1,4,14,7,3,13,8,12,6,9,2] [] [] t205180 = true := by
  decide +kernel
def t205179 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205179_ok : checkTreeNode 12 85 15 [1,4,0,7,3,13,8,12,6,9,2] [14] [] t205179 = true := by
  decide +kernel
def t205178 : CertTree := (.branch false t209267 [(3,t209268),(9,t209269)])
theorem t205178_ok : checkTreeNode 12 85 15 [1,4,7,0,3,10,9,8,6,0,2] [] [] t205178 = true := by
  dsimp only [t205178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209267_ok,t209268_ok,t209269_ok]
  decide +kernel
def t205177 : CertTree := (.advance 7 9 t209266)
theorem t205177_ok : checkTreeNode 12 85 15 [1,4,7,0,3,10,8,9,6,14,2] [] [] t205177 = true := by
  dsimp only [t205177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209266_ok]
  decide +kernel
def t205176 : CertTree := (.conflictDup 3 5 6 8)
theorem t205176_ok : checkTreeNode 12 85 15 [1,4,7,14,3,10,8,9,6,0,2] [] [] t205176 = true := by
  decide +kernel
def t205175 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t205175_ok : checkTreeNode 12 85 15 [1,4,7,0,3,10,8,9,6,0,2] [14] [] t205175 = true := by
  decide +kernel
def t205174 : CertTree := (.conflictDup 2 4 7 10)
theorem t205174_ok : checkTreeNode 12 85 15 [1,4,14,12,3,8,10,6,13,7,2] [] [] t205174 = true := by
  decide +kernel
def t205173 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205173_ok : checkTreeNode 12 85 15 [1,4,0,12,3,8,10,6,13,7,2] [14] [] t205173 = true := by
  decide +kernel
def t205172 : CertTree := (.conflictDup 4 7 8 11)
theorem t205172_ok : checkTreeNode 12 85 15 [1,4,0,10,3,8,12,6,14,7,2] [] [] t205172 = true := by
  decide +kernel
def t205171 : CertTree := (.conflictDup 1 3 6 8)
theorem t205171_ok : checkTreeNode 12 85 15 [1,4,14,10,3,8,12,6,0,7,2] [] [] t205171 = true := by
  decide +kernel
def t205170 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205170_ok : checkTreeNode 12 85 15 [1,4,0,10,3,8,12,6,0,7,2] [14] [] t205170 = true := by
  decide +kernel
def t205169 : CertTree := (.conflictDup 3 6 8 10)
theorem t205169_ok : checkTreeNode 12 85 15 [1,4,0,8,3,10,12,6,14,7,2] [] [] t205169 = true := by
  decide +kernel
def t205168 : CertTree := (.conflictDup 1 3 6 8)
theorem t205168_ok : checkTreeNode 12 85 15 [1,4,14,8,3,10,12,6,0,7,2] [] [] t205168 = true := by
  decide +kernel
def t205167 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205167_ok : checkTreeNode 12 85 15 [1,4,0,8,3,10,12,6,0,7,2] [14] [] t205167 = true := by
  decide +kernel
def t205166 : CertTree := (.conflictDup 5 7 7 10)
theorem t205166_ok : checkTreeNode 12 85 15 [1,4,8,0,3,14,10,6,11,7,2] [] [] t205166 = true := by
  decide +kernel
def t205165 : CertTree := (.conflictDup 1 4 7 11)
theorem t205165_ok : checkTreeNode 12 85 15 [1,4,8,14,3,0,10,6,11,7,2] [] [] t205165 = true := by
  decide +kernel
def t205164 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205164_ok : checkTreeNode 12 85 15 [1,4,8,0,3,0,10,6,11,7,2] [14] [] t205164 = true := by
  decide +kernel
def t205163 : CertTree := (.branch false t209263 [(3,t209264),(8,t209265)])
theorem t205163_ok : checkTreeNode 12 85 15 [1,4,8,0,3,11,10,6,0,7,2] [] [] t205163 = true := by
  dsimp only [t205163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209263_ok,t209264_ok,t209265_ok]
  decide +kernel
def t194417 : CertTree := (.branch false t205184 [(3,t205185),(9,t205186)])
theorem t194417_ok : checkTreeNode 12 85 14 [1,4,8,0,3,7,11,9,6,0,2] [] [] t194417 = true := by
  dsimp only [t194417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205184_ok,t205185_ok,t205186_ok]
  decide +kernel
def t194416 : CertTree := (.branch false t205181 [(3,t205182),(9,t205183)])
theorem t194416_ok : checkTreeNode 12 85 14 [1,4,8,0,3,7,9,11,6,0,2] [] [] t194416 = true := by
  dsimp only [t194416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205181_ok,t205182_ok,t205183_ok]
  decide +kernel
def t194415 : CertTree := (.conflictDup 5 7 7 11)
theorem t194415_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,12,8,6,9,2] [] [] t194415 = true := by
  decide +kernel
def t194414 : CertTree := (.conflictDup 1 3 8 11)
theorem t194414_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,12,8,6,9,2] [] [] t194414 = true := by
  decide +kernel
def t194413 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194413_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,12,8,6,9,2] [13] [] t194413 = true := by
  decide +kernel
def t194412 : CertTree := (.branch false t205179 [(2,t205180)])
theorem t194412_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,8,12,6,9,2] [] [] t194412 = true := by
  dsimp only [t194412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205179_ok,t205180_ok]
  decide +kernel
def t194411 : CertTree := (.conflictDup 1 3 8 11)
theorem t194411_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,8,12,6,9,2] [] [] t194411 = true := by
  decide +kernel
def t194410 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194410_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,8,12,6,9,2] [13] [] t194410 = true := by
  decide +kernel
def t194409 : CertTree := (.advance 7 9 t205178)
theorem t194409_ok : checkTreeNode 12 85 14 [1,4,7,0,3,10,9,8,6,0,2] [] [] t194409 = true := by
  dsimp only [t194409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205178_ok]
  decide +kernel
def t194408 : CertTree := (.branch false t205175 [(3,t205176),(9,t205177)])
theorem t194408_ok : checkTreeNode 12 85 14 [1,4,7,0,3,10,8,9,6,0,2] [] [] t194408 = true := by
  dsimp only [t194408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205175_ok,t205176_ok,t205177_ok]
  decide +kernel
def t194407 : CertTree := (.branch false t205173 [(2,t205174)])
theorem t194407_ok : checkTreeNode 12 85 14 [1,4,0,12,3,8,10,6,13,7,2] [] [] t194407 = true := by
  dsimp only [t194407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205173_ok,t205174_ok]
  decide +kernel
def t194406 : CertTree := (.conflictDup 0 3 5 7)
theorem t194406_ok : checkTreeNode 12 85 14 [1,4,13,12,3,8,10,6,0,7,2] [] [] t194406 = true := by
  decide +kernel
def t194405 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194405_ok : checkTreeNode 12 85 14 [1,4,0,12,3,8,10,6,0,7,2] [13] [] t194405 = true := by
  decide +kernel
def t194404 : CertTree := (.branch false t205170 [(2,t205171),(8,t205172)])
theorem t194404_ok : checkTreeNode 12 85 14 [1,4,0,10,3,8,12,6,0,7,2] [] [] t194404 = true := by
  dsimp only [t194404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205170_ok,t205171_ok,t205172_ok]
  decide +kernel
def t194403 : CertTree := (.conflictDup 5 7 8 11)
theorem t194403_ok : checkTreeNode 12 85 14 [1,4,10,0,3,8,13,6,12,7,2] [] [] t194403 = true := by
  decide +kernel
def t194402 : CertTree := (.conflictDup 1 4 7 11)
theorem t194402_ok : checkTreeNode 12 85 14 [1,4,10,13,3,8,0,6,12,7,2] [] [] t194402 = true := by
  decide +kernel
def t194401 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194401_ok : checkTreeNode 12 85 14 [1,4,10,0,3,8,0,6,12,7,2] [13] [] t194401 = true := by
  decide +kernel
def t194400 : CertTree := (.conflictDup 5 7 8 10)
theorem t194400_ok : checkTreeNode 12 85 14 [1,4,10,0,3,8,12,6,13,7,2] [] [] t194400 = true := by
  decide +kernel
def t194399 : CertTree := (.conflictDup 2 5 5 8)
theorem t194399_ok : checkTreeNode 12 85 14 [1,4,10,13,3,8,12,6,0,7,2] [] [] t194399 = true := by
  decide +kernel
def t194398 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194398_ok : checkTreeNode 12 85 14 [1,4,10,0,3,8,12,6,0,7,2] [13] [] t194398 = true := by
  decide +kernel
def t194397 : CertTree := (.conflictDup 5 7 7 11)
theorem t194397_ok : checkTreeNode 12 85 14 [1,4,0,8,3,13,12,6,10,7,2] [] [] t194397 = true := by
  decide +kernel
def t194396 : CertTree := (.conflictDup 1 3 8 10)
theorem t194396_ok : checkTreeNode 12 85 14 [1,4,13,8,3,0,12,6,10,7,2] [] [] t194396 = true := by
  decide +kernel
def t194395 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194395_ok : checkTreeNode 12 85 14 [1,4,0,8,3,0,12,6,10,7,2] [13] [] t194395 = true := by
  decide +kernel
def t194394 : CertTree := (.conflictDup 4 6 6 8)
theorem t194394_ok : checkTreeNode 12 85 14 [1,4,0,8,3,13,10,6,12,7,2] [] [] t194394 = true := by
  decide +kernel
def t194393 : CertTree := (.conflictDup 2 4 8 11)
theorem t194393_ok : checkTreeNode 12 85 14 [1,4,13,8,3,0,10,6,12,7,2] [] [] t194393 = true := by
  decide +kernel
def t194392 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194392_ok : checkTreeNode 12 85 14 [1,4,0,8,3,0,10,6,12,7,2] [13] [] t194392 = true := by
  decide +kernel
def t194391 : CertTree := (.conflictDup 5 7 8 11)
theorem t194391_ok : checkTreeNode 12 85 14 [1,4,0,8,3,12,10,6,13,7,2] [] [] t194391 = true := by
  decide +kernel
def t194390 : CertTree := (.conflictDup 1 5 5 8)
theorem t194390_ok : checkTreeNode 12 85 14 [1,4,13,8,3,12,10,6,0,7,2] [] [] t194390 = true := by
  decide +kernel
def t194389 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194389_ok : checkTreeNode 12 85 14 [1,4,0,8,3,12,10,6,0,7,2] [13] [] t194389 = true := by
  decide +kernel
def t194388 : CertTree := (.branch false t205167 [(2,t205168),(8,t205169)])
theorem t194388_ok : checkTreeNode 12 85 14 [1,4,0,8,3,10,12,6,0,7,2] [] [] t194388 = true := by
  dsimp only [t194388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205167_ok,t205168_ok,t205169_ok]
  decide +kernel
def t194387 : CertTree := (.branch false t205164 [(3,t205165),(5,t205166)])
theorem t194387_ok : checkTreeNode 12 85 14 [1,4,8,0,3,0,10,6,11,7,2] [] [] t194387 = true := by
  dsimp only [t194387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205164_ok,t205165_ok,t205166_ok]
  decide +kernel
def t194386 : CertTree := (.advance 4 6 t205163)
theorem t194386_ok : checkTreeNode 12 85 14 [1,4,8,0,3,11,10,6,0,7,2] [] [] t194386 = true := by
  dsimp only [t194386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205163_ok]
  decide +kernel
def t172823 : CertTree := (.dual 9999 [(3333,p 0xd1c318818c2)] [])
theorem t172823_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,12,8,6,9,2] [] [] t172823 = true := by
  decide +kernel
def t172822 : CertTree := (.conflictDup 3 5 8 10)
theorem t172822_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,0,8,6,9,2] [] [] t172822 = true := by
  decide +kernel
def t172821 : CertTree := (.conflictDup 0 3 8 11)
theorem t172821_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,0,8,6,9,2] [] [] t172821 = true := by
  decide +kernel
def t172820 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172820_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,0,8,6,9,2] [12] [] t172820 = true := by
  decide +kernel
def t172819 : CertTree := (.conflictDup 0 3 9 11)
theorem t172819_ok : checkTreeNode 12 85 13 [1,4,9,0,3,7,8,11,6,12,2] [] [] t172819 = true := by
  decide +kernel
def t172818 : CertTree := (.conflictDup 1 4 6 9)
theorem t172818_ok : checkTreeNode 12 85 13 [1,4,9,12,3,7,8,11,6,0,2] [] [] t172818 = true := by
  decide +kernel
def t172817 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t172817_ok : checkTreeNode 12 85 13 [1,4,9,0,3,7,8,11,6,0,2] [12] [] t172817 = true := by
  decide +kernel
def t172816 : CertTree := (.advance 0 3 t194417)
theorem t172816_ok : checkTreeNode 12 85 13 [1,4,8,0,3,7,11,9,6,0,2] [] [] t172816 = true := by
  dsimp only [t172816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194417_ok]
  decide +kernel
def t172815 : CertTree := (.advance 0 3 t194416)
theorem t172815_ok : checkTreeNode 12 85 13 [1,4,8,0,3,7,9,11,6,0,2] [] [] t172815 = true := by
  dsimp only [t172815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194416_ok]
  decide +kernel
def t172814 : CertTree := (.branch false t194413 [(2,t194414),(5,t194415)])
theorem t172814_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,12,8,6,9,2] [] [] t172814 = true := by
  dsimp only [t172814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194413_ok,t194414_ok,t194415_ok]
  decide +kernel
def t172813 : CertTree := (.conflictDup 4 6 8 10)
theorem t172813_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,0,8,6,9,2] [] [] t172813 = true := by
  decide +kernel
def t172812 : CertTree := (.conflictDup 0 3 8 11)
theorem t172812_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,0,8,6,9,2] [] [] t172812 = true := by
  decide +kernel
def t172811 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172811_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,0,8,6,9,2] [12] [] t172811 = true := by
  decide +kernel
def t172810 : CertTree := (.branch false t194410 [(2,t194411),(5,t194412)])
theorem t172810_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,8,12,6,9,2] [] [] t172810 = true := by
  dsimp only [t172810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194410_ok,t194411_ok,t194412_ok]
  decide +kernel
def t172809 : CertTree := (.conflictDup 4 6 8 10)
theorem t172809_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,8,0,6,9,2] [] [] t172809 = true := by
  decide +kernel
def t172808 : CertTree := (.conflictDup 0 3 8 11)
theorem t172808_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,8,0,6,9,2] [] [] t172808 = true := by
  decide +kernel
def t172807 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172807_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,8,0,6,9,2] [12] [] t172807 = true := by
  decide +kernel
def t172806 : CertTree := (.advance 4 6 t194409)
theorem t172806_ok : checkTreeNode 12 85 13 [1,4,7,0,3,10,9,8,6,0,2] [] [] t172806 = true := by
  dsimp only [t172806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194409_ok]
  decide +kernel
def t172805 : CertTree := (.advance 4 6 t194408)
theorem t172805_ok : checkTreeNode 12 85 13 [1,4,7,0,3,10,8,9,6,0,2] [] [] t172805 = true := by
  dsimp only [t172805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194408_ok]
  decide +kernel
def t172804 : CertTree := (.conflictDup 4 7 8 11)
theorem t172804_ok : checkTreeNode 12 85 13 [1,4,11,0,3,10,8,6,12,7,2] [] [] t172804 = true := by
  decide +kernel
def t172803 : CertTree := (.conflictDup 1 4 4 8)
theorem t172803_ok : checkTreeNode 12 85 13 [1,4,11,12,3,10,8,6,0,7,2] [] [] t172803 = true := by
  decide +kernel
def t172802 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t172802_ok : checkTreeNode 12 85 13 [1,4,11,0,3,10,8,6,0,7,2] [12] [] t172802 = true := by
  decide +kernel
def t172801 : CertTree := (.conflictDup 5 7 8 11)
theorem t172801_ok : checkTreeNode 12 85 13 [1,4,0,10,3,12,8,6,11,7,2] [] [] t172801 = true := by
  decide +kernel
def t172800 : CertTree := (.conflictDup 1 4 7 11)
theorem t172800_ok : checkTreeNode 12 85 13 [1,4,12,10,3,0,8,6,11,7,2] [] [] t172800 = true := by
  decide +kernel
def t172799 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172799_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,8,6,11,7,2] [12] [] t172799 = true := by
  decide +kernel
def t172798 : CertTree := (.conflictDup 2 4 8 11)
theorem t172798_ok : checkTreeNode 12 85 13 [1,4,11,10,3,0,8,6,12,7,2] [] [] t172798 = true := by
  decide +kernel
def t172797 : CertTree := (.conflictDup 0 4 5 8)
theorem t172797_ok : checkTreeNode 12 85 13 [1,4,11,10,3,12,8,6,0,7,2] [] [] t172797 = true := by
  decide +kernel
def t172796 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t172796_ok : checkTreeNode 12 85 13 [1,4,11,10,3,0,8,6,0,7,2] [12] [] t172796 = true := by
  decide +kernel
def t172795 : CertTree := (.conflictDup 4 7 7 10)
theorem t172795_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,12,6,10,7,2] [] [] t172795 = true := by
  decide +kernel
def t172794 : CertTree := (.conflictDup 3 6 7 10)
theorem t172794_ok : checkTreeNode 12 85 13 [1,4,0,12,3,8,0,6,10,7,2] [] [] t172794 = true := by
  decide +kernel
def t172793 : CertTree := (.conflictDup 0 3 8 10)
theorem t172793_ok : checkTreeNode 12 85 13 [1,4,12,0,3,8,0,6,10,7,2] [] [] t172793 = true := by
  decide +kernel
def t172792 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172792_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,0,6,10,7,2] [12] [] t172792 = true := by
  decide +kernel
def t172791 : CertTree := (.conflictDup 4 7 8 11)
theorem t172791_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,10,6,12,7,2] [] [] t172791 = true := by
  decide +kernel
def t172790 : CertTree := (.branch false t194405 [(2,t194406),(8,t194407)])
theorem t172790_ok : checkTreeNode 12 85 13 [1,4,0,12,3,8,10,6,0,7,2] [] [] t172790 = true := by
  dsimp only [t172790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194405_ok,t194406_ok,t194407_ok]
  decide +kernel
def t172789 : CertTree := (.conflictDup 1 3 6 8)
theorem t172789_ok : checkTreeNode 12 85 13 [1,4,12,0,3,8,10,6,0,7,2] [] [] t172789 = true := by
  decide +kernel
def t172788 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t172788_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,10,6,0,7,2] [12] [] t172788 = true := by
  decide +kernel
def t172787 : CertTree := (.conflictDup 3 6 8 11)
theorem t172787_ok : checkTreeNode 12 85 13 [1,4,0,10,3,8,0,6,12,7,2] [] [] t172787 = true := by
  decide +kernel
def t172786 : CertTree := (.advance 3 5 t194404)
theorem t172786_ok : checkTreeNode 12 85 13 [1,4,0,10,3,8,12,6,0,7,2] [] [] t172786 = true := by
  dsimp only [t172786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194404_ok]
  decide +kernel
def t172785 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t172785_ok : checkTreeNode 12 85 13 [1,4,12,10,3,8,0,6,0,7,2] [] [] t172785 = true := by
  decide +kernel
def t172784 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172784_ok : checkTreeNode 12 85 13 [1,4,0,10,3,8,0,6,0,7,2] [12] [] t172784 = true := by
  decide +kernel
def t172783 : CertTree := (.branch false t194401 [(3,t194402),(6,t194403)])
theorem t172783_ok : checkTreeNode 12 85 13 [1,4,10,0,3,8,0,6,12,7,2] [] [] t172783 = true := by
  dsimp only [t172783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194401_ok,t194402_ok,t194403_ok]
  decide +kernel
def t172782 : CertTree := (.branch false t194398 [(3,t194399),(8,t194400)])
theorem t172782_ok : checkTreeNode 12 85 13 [1,4,10,0,3,8,12,6,0,7,2] [] [] t172782 = true := by
  dsimp only [t172782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194398_ok,t194399_ok,t194400_ok]
  decide +kernel
def t172781 : CertTree := (.conflictDup 0 3 3 5)
theorem t172781_ok : checkTreeNode 12 85 13 [1,4,10,12,3,8,0,6,0,7,2] [] [] t172781 = true := by
  decide +kernel
def t172780 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t172780_ok : checkTreeNode 12 85 13 [1,4,10,0,3,8,0,6,0,7,2] [12] [] t172780 = true := by
  decide +kernel
def t172779 : CertTree := (.branch false t194395 [(2,t194396),(5,t194397)])
theorem t172779_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,12,6,10,7,2] [] [] t172779 = true := by
  dsimp only [t172779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194395_ok,t194396_ok,t194397_ok]
  decide +kernel
def t172778 : CertTree := (.conflictDup 3 6 7 10)
theorem t172778_ok : checkTreeNode 12 85 13 [1,4,0,8,3,12,0,6,10,7,2] [] [] t172778 = true := by
  decide +kernel
def t172777 : CertTree := (.conflictDup 0 3 8 10)
theorem t172777_ok : checkTreeNode 12 85 13 [1,4,12,8,3,0,0,6,10,7,2] [] [] t172777 = true := by
  decide +kernel
def t172776 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172776_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,0,6,10,7,2] [12] [] t172776 = true := by
  decide +kernel
def t172775 : CertTree := (.branch false t194392 [(2,t194393),(5,t194394)])
theorem t172775_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,10,6,12,7,2] [] [] t172775 = true := by
  dsimp only [t172775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194392_ok,t194393_ok,t194394_ok]
  decide +kernel
def t172774 : CertTree := (.branch false t194389 [(2,t194390),(8,t194391)])
theorem t172774_ok : checkTreeNode 12 85 13 [1,4,0,8,3,12,10,6,0,7,2] [] [] t172774 = true := by
  dsimp only [t172774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194389_ok,t194390_ok,t194391_ok]
  decide +kernel
def t172773 : CertTree := (.conflictDup 1 3 6 8)
theorem t172773_ok : checkTreeNode 12 85 13 [1,4,12,8,3,0,10,6,0,7,2] [] [] t172773 = true := by
  decide +kernel
def t172772 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172772_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,10,6,0,7,2] [12] [] t172772 = true := by
  decide +kernel
def t172771 : CertTree := (.conflictDup 3 6 8 11)
theorem t172771_ok : checkTreeNode 12 85 13 [1,4,0,8,3,10,0,6,12,7,2] [] [] t172771 = true := by
  decide +kernel
def t172770 : CertTree := (.advance 4 6 t194388)
theorem t172770_ok : checkTreeNode 12 85 13 [1,4,0,8,3,10,12,6,0,7,2] [] [] t172770 = true := by
  dsimp only [t172770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194388_ok]
  decide +kernel
def t172769 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172769_ok : checkTreeNode 12 85 13 [1,4,12,8,3,10,0,6,0,7,2] [] [] t172769 = true := by
  decide +kernel
def t172768 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172768_ok : checkTreeNode 12 85 13 [1,4,0,8,3,10,0,6,0,7,2] [12] [] t172768 = true := by
  decide +kernel
def t172767 : CertTree := (.advance 0 3 t194387)
theorem t172767_ok : checkTreeNode 12 85 13 [1,4,8,0,3,0,10,6,11,7,2] [] [] t172767 = true := by
  dsimp only [t172767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194387_ok]
  decide +kernel
def t172766 : CertTree := (.advance 0 3 t194386)
theorem t172766_ok : checkTreeNode 12 85 13 [1,4,8,0,3,11,10,6,0,7,2] [] [] t172766 = true := by
  dsimp only [t172766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194386_ok]
  decide +kernel
def t138565 : CertTree := (.branch false t172820 [(2,t172821),(3,t172822),(6,t172823)])
theorem t138565_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,8,6,9,2] [] [] t138565 = true := by
  dsimp only [t138565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172820_ok,t172821_ok,t172822_ok,t172823_ok]
  decide +kernel
def t138564 : CertTree := (.conflictDup 3 6 8 11)
theorem t138564_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,0,8,6,11,2] [] [] t138564 = true := by
  decide +kernel
def t138563 : CertTree := (.conflictDup 3 6 6 8)
theorem t138563_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,11,8,6,0,2] [] [] t138563 = true := by
  decide +kernel
def t138562 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138562_ok : checkTreeNode 12 85 12 [1,4,11,9,3,7,0,8,6,0,2] [] [] t138562 = true := by
  decide +kernel
def t138561 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138561_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,0,8,6,0,2] [11] [] t138561 = true := by
  decide +kernel
def t138560 : CertTree := (.conflictDup 3 6 8 11)
theorem t138560_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,8,0,6,11,2] [] [] t138560 = true := by
  decide +kernel
def t138559 : CertTree := (.conflictDup 3 6 6 8)
theorem t138559_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,8,11,6,0,2] [] [] t138559 = true := by
  decide +kernel
def t138558 : CertTree := (.conflictDup 1 3 5 7)
theorem t138558_ok : checkTreeNode 12 85 12 [1,4,11,9,3,7,8,0,6,0,2] [] [] t138558 = true := by
  decide +kernel
def t138557 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t138557_ok : checkTreeNode 12 85 12 [1,4,0,9,3,7,8,0,6,0,2] [11] [] t138557 = true := by
  decide +kernel
def t138556 : CertTree := (.conflictDup 1 3 9 11)
theorem t138556_ok : checkTreeNode 12 85 12 [1,4,9,0,3,7,8,0,6,11,2] [] [] t138556 = true := by
  decide +kernel
def t138555 : CertTree := (.branch false t172817 [(3,t172818),(9,t172819)])
theorem t138555_ok : checkTreeNode 12 85 12 [1,4,9,0,3,7,8,11,6,0,2] [] [] t138555 = true := by
  dsimp only [t138555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172817_ok,t172818_ok,t172819_ok]
  decide +kernel
def t138554 : CertTree := (.conflictDup 0 3 3 5)
theorem t138554_ok : checkTreeNode 12 85 12 [1,4,9,11,3,7,8,0,6,0,2] [] [] t138554 = true := by
  decide +kernel
def t138553 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t138553_ok : checkTreeNode 12 85 12 [1,4,9,0,3,7,8,0,6,0,2] [11] [] t138553 = true := by
  decide +kernel
def t138552 : CertTree := (.conflictDup 0 3 9 11)
theorem t138552_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,0,9,6,11,2] [] [] t138552 = true := by
  decide +kernel
def t138551 : CertTree := (.advance 1 3 t172816)
theorem t138551_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,11,9,6,0,2] [] [] t138551 = true := by
  dsimp only [t138551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172816_ok]
  decide +kernel
def t138550 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138550_ok : checkTreeNode 12 85 12 [1,4,8,11,3,7,0,9,6,0,2] [] [] t138550 = true := by
  decide +kernel
def t138549 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138549_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,0,9,6,0,2] [11] [] t138549 = true := by
  decide +kernel
def t138548 : CertTree := (.conflictDup 0 3 9 11)
theorem t138548_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,9,0,6,11,2] [] [] t138548 = true := by
  decide +kernel
def t138547 : CertTree := (.advance 1 3 t172815)
theorem t138547_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,9,11,6,0,2] [] [] t138547 = true := by
  dsimp only [t138547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172815_ok]
  decide +kernel
def t138546 : CertTree := (.conflictDup 2 4 4 7)
theorem t138546_ok : checkTreeNode 12 85 12 [1,4,8,11,3,7,9,0,6,0,2] [] [] t138546 = true := by
  decide +kernel
def t138545 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t138545_ok : checkTreeNode 12 85 12 [1,4,8,0,3,7,9,0,6,0,2] [11] [] t138545 = true := by
  decide +kernel
def t138544 : CertTree := (.branch false t172811 [(2,t172812),(5,t172813),(6,t172814)])
theorem t138544_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,0,8,6,9,2] [] [] t138544 = true := by
  dsimp only [t138544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172811_ok,t172812_ok,t172813_ok,t172814_ok]
  decide +kernel
def t138543 : CertTree := (.conflictDup 3 6 8 11)
theorem t138543_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,0,8,6,11,2] [] [] t138543 = true := by
  decide +kernel
def t138542 : CertTree := (.conflictDup 3 6 6 8)
theorem t138542_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,11,8,6,0,2] [] [] t138542 = true := by
  decide +kernel
def t138541 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138541_ok : checkTreeNode 12 85 12 [1,4,11,7,3,9,0,8,6,0,2] [] [] t138541 = true := by
  decide +kernel
def t138540 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138540_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,0,8,6,0,2] [11] [] t138540 = true := by
  decide +kernel
def t138539 : CertTree := (.branch false t172807 [(2,t172808),(5,t172809),(7,t172810)])
theorem t138539_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,8,0,6,9,2] [] [] t138539 = true := by
  dsimp only [t138539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172807_ok,t172808_ok,t172809_ok,t172810_ok]
  decide +kernel
def t138538 : CertTree := (.conflictDup 3 6 8 11)
theorem t138538_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,8,0,6,11,2] [] [] t138538 = true := by
  decide +kernel
def t138537 : CertTree := (.conflictDup 5 7 7 9)
theorem t138537_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,8,11,6,0,2] [] [] t138537 = true := by
  decide +kernel
def t138536 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t138536_ok : checkTreeNode 12 85 12 [1,4,11,7,3,9,8,0,6,0,2] [] [] t138536 = true := by
  decide +kernel
def t138535 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t138535_ok : checkTreeNode 12 85 12 [1,4,0,7,3,9,8,0,6,0,2] [11] [] t138535 = true := by
  decide +kernel
def t138534 : CertTree := (.advance 0 3 t172806)
theorem t138534_ok : checkTreeNode 12 85 12 [1,4,7,0,3,10,9,8,6,0,2] [] [] t138534 = true := by
  dsimp only [t138534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172806_ok]
  decide +kernel
def t138533 : CertTree := (.advance 0 3 t172805)
theorem t138533_ok : checkTreeNode 12 85 12 [1,4,7,0,3,10,8,9,6,0,2] [] [] t138533 = true := by
  dsimp only [t138533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172805_ok]
  decide +kernel
def t138532 : CertTree := (.conflictDup 5 7 7 10)
theorem t138532_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,10,6,8,7,2] [] [] t138532 = true := by
  decide +kernel
def t138531 : CertTree := (.conflictDup 3 5 7 9)
theorem t138531_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,10,6,8,7,2] [] [] t138531 = true := by
  decide +kernel
def t138530 : CertTree := (.conflictDup 1 3 8 10)
theorem t138530_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,10,6,8,7,2] [] [] t138530 = true := by
  decide +kernel
def t138529 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138529_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,10,6,8,7,2] [11] [] t138529 = true := by
  decide +kernel
def t138528 : CertTree := (.conflictDup 6 8 8 11)
theorem t138528_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,11,6,8,7,2] [] [] t138528 = true := by
  decide +kernel
def t138527 : CertTree := (.conflictDup 3 5 7 9)
theorem t138527_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,0,6,8,7,2] [] [] t138527 = true := by
  decide +kernel
def t138526 : CertTree := (.conflictDup 1 3 8 10)
theorem t138526_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,0,6,8,7,2] [] [] t138526 = true := by
  decide +kernel
def t138525 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138525_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,0,6,8,7,2] [11] [] t138525 = true := by
  decide +kernel
def t138524 : CertTree := (.conflictDup 6 8 8 11)
theorem t138524_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,11,6,8,7,2] [] [] t138524 = true := by
  decide +kernel
def t138523 : CertTree := (.conflictDup 4 6 7 9)
theorem t138523_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,0,6,8,7,2] [] [] t138523 = true := by
  decide +kernel
def t138522 : CertTree := (.conflictDup 1 3 8 10)
theorem t138522_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,0,6,8,7,2] [] [] t138522 = true := by
  decide +kernel
def t138521 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138521_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,0,6,8,7,2] [11] [] t138521 = true := by
  decide +kernel
def t138520 : CertTree := (.conflictDup 5 7 8 11)
theorem t138520_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,8,6,10,7,2] [] [] t138520 = true := by
  decide +kernel
def t138519 : CertTree := (.conflictDup 3 5 6 8)
theorem t138519_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,8,6,10,7,2] [] [] t138519 = true := by
  decide +kernel
def t138518 : CertTree := (.conflictDup 0 3 7 9)
theorem t138518_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,8,6,10,7,2] [] [] t138518 = true := by
  decide +kernel
def t138517 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138517_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,8,6,10,7,2] [11] [] t138517 = true := by
  decide +kernel
def t138516 : CertTree := (.conflictDup 5 7 8 10)
theorem t138516_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,8,6,11,7,2] [] [] t138516 = true := by
  decide +kernel
def t138515 : CertTree := (.conflictDup 3 5 6 8)
theorem t138515_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,8,6,0,7,2] [] [] t138515 = true := by
  decide +kernel
def t138514 : CertTree := (.branch false t172802 [(3,t172803),(8,t172804)])
theorem t138514_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,8,6,0,7,2] [] [] t138514 = true := by
  dsimp only [t138514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172802_ok,t172803_ok,t172804_ok]
  decide +kernel
def t138513 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138513_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,8,6,0,7,2] [11] [] t138513 = true := by
  decide +kernel
def t138512 : CertTree := (.branch false t172799 [(2,t172800),(5,t172801)])
theorem t138512_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,8,6,11,7,2] [] [] t138512 = true := by
  dsimp only [t138512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172799_ok,t172800_ok,t172801_ok]
  decide +kernel
def t138511 : CertTree := (.conflictDup 4 6 6 8)
theorem t138511_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,8,6,0,7,2] [] [] t138511 = true := by
  decide +kernel
def t138510 : CertTree := (.branch false t172796 [(5,t172797),(8,t172798)])
theorem t138510_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,8,6,0,7,2] [] [] t138510 = true := by
  dsimp only [t138510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172796_ok,t172797_ok,t172798_ok]
  decide +kernel
def t138509 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138509_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,8,6,0,7,2] [11] [] t138509 = true := by
  decide +kernel
def t138508 : CertTree := (.branch false t172792 [(2,t172793),(3,t172794),(6,t172795)])
theorem t138508_ok : checkTreeNode 12 85 12 [1,4,0,0,3,8,0,6,10,7,2] [] [] t138508 = true := by
  dsimp only [t138508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172792_ok,t172793_ok,t172794_ok,t172795_ok]
  decide +kernel
def t138507 : CertTree := (.branch false t172788 [(2,t172789),(3,t172790),(8,t172791)])
theorem t138507_ok : checkTreeNode 12 85 12 [1,4,0,0,3,8,10,6,0,7,2] [] [] t138507 = true := by
  dsimp only [t138507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172788_ok,t172789_ok,t172790_ok,t172791_ok]
  decide +kernel
def t138506 : CertTree := (.branch false t172784 [(2,t172785),(6,t172786),(8,t172787)])
theorem t138506_ok : checkTreeNode 12 85 12 [1,4,0,10,3,8,0,6,0,7,2] [] [] t138506 = true := by
  dsimp only [t138506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172784_ok,t172785_ok,t172786_ok,t172787_ok]
  decide +kernel
def t138505 : CertTree := (.branch false t172780 [(3,t172781),(6,t172782),(8,t172783)])
theorem t138505_ok : checkTreeNode 12 85 12 [1,4,10,0,3,8,0,6,0,7,2] [] [] t138505 = true := by
  dsimp only [t138505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172780_ok,t172781_ok,t172782_ok,t172783_ok]
  decide +kernel
def t138504 : CertTree := (.branch false t172776 [(2,t172777),(5,t172778),(6,t172779)])
theorem t138504_ok : checkTreeNode 12 85 12 [1,4,0,8,3,0,0,6,10,7,2] [] [] t138504 = true := by
  dsimp only [t138504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172776_ok,t172777_ok,t172778_ok,t172779_ok]
  decide +kernel
def t138503 : CertTree := (.branch false t172772 [(2,t172773),(5,t172774),(8,t172775)])
theorem t138503_ok : checkTreeNode 12 85 12 [1,4,0,8,3,0,10,6,0,7,2] [] [] t138503 = true := by
  dsimp only [t138503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172772_ok,t172773_ok,t172774_ok,t172775_ok]
  decide +kernel
def t138502 : CertTree := (.branch false t172768 [(2,t172769),(6,t172770),(8,t172771)])
theorem t138502_ok : checkTreeNode 12 85 12 [1,4,0,8,3,10,0,6,0,7,2] [] [] t138502 = true := by
  dsimp only [t138502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172768_ok,t172769_ok,t172770_ok,t172771_ok]
  decide +kernel
def t138501 : CertTree := (.advance 1 3 t172767)
theorem t138501_ok : checkTreeNode 12 85 12 [1,4,8,0,3,0,10,6,11,7,2] [] [] t138501 = true := by
  dsimp only [t138501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172767_ok]
  decide +kernel
def t138500 : CertTree := (.advance 1 3 t172766)
theorem t138500_ok : checkTreeNode 12 85 12 [1,4,8,0,3,11,10,6,0,7,2] [] [] t138500 = true := by
  dsimp only [t138500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172766_ok]
  decide +kernel
def t138499 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t138499_ok : checkTreeNode 12 85 12 [1,4,8,11,3,0,10,6,0,7,2] [] [] t138499 = true := by
  decide +kernel
def t138498 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138498_ok : checkTreeNode 12 85 12 [1,4,8,0,3,0,10,6,0,7,2] [11] [] t138498 = true := by
  decide +kernel
def t99855 : CertTree := (.advance 9 11 t138565)
theorem t99855_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,0,8,6,9,2] [] [] t99855 = true := by
  dsimp only [t99855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138565_ok]
  decide +kernel
def t99854 : CertTree := (.branch false t138561 [(2,t138562),(6,t138563),(9,t138564)])
theorem t99854_ok : checkTreeNode 12 85 11 [1,4,0,9,3,7,0,8,6,0,2] [] [] t99854 = true := by
  dsimp only [t99854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138561_ok,t138562_ok,t138563_ok,t138564_ok]
  decide +kernel
def t99853 : CertTree := (.branch false t138557 [(2,t138558),(7,t138559),(9,t138560)])
theorem t99853_ok : checkTreeNode 12 85 11 [1,4,0,9,3,7,8,0,6,0,2] [] [] t99853 = true := by
  dsimp only [t99853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138557_ok,t138558_ok,t138559_ok,t138560_ok]
  decide +kernel
def t99852 : CertTree := (.branch false t138553 [(3,t138554),(7,t138555),(9,t138556)])
theorem t99852_ok : checkTreeNode 12 85 11 [1,4,9,0,3,7,8,0,6,0,2] [] [] t99852 = true := by
  dsimp only [t99852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138553_ok,t138554_ok,t138555_ok,t138556_ok]
  decide +kernel
def t99851 : CertTree := (.branch false t138549 [(3,t138550),(6,t138551),(9,t138552)])
theorem t99851_ok : checkTreeNode 12 85 11 [1,4,8,0,3,7,0,9,6,0,2] [] [] t99851 = true := by
  dsimp only [t99851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138549_ok,t138550_ok,t138551_ok,t138552_ok]
  decide +kernel
def t99850 : CertTree := (.branch false t138545 [(3,t138546),(7,t138547),(9,t138548)])
theorem t99850_ok : checkTreeNode 12 85 11 [1,4,8,0,3,7,9,0,6,0,2] [] [] t99850 = true := by
  dsimp only [t99850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138545_ok,t138546_ok,t138547_ok,t138548_ok]
  decide +kernel
def t99849 : CertTree := (.advance 9 11 t138544)
theorem t99849_ok : checkTreeNode 12 85 11 [1,4,0,7,3,0,0,8,6,9,2] [] [] t99849 = true := by
  dsimp only [t99849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138544_ok]
  decide +kernel
def t99848 : CertTree := (.branch false t138540 [(2,t138541),(6,t138542),(9,t138543)])
theorem t99848_ok : checkTreeNode 12 85 11 [1,4,0,7,3,9,0,8,6,0,2] [] [] t99848 = true := by
  dsimp only [t99848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138540_ok,t138541_ok,t138542_ok,t138543_ok]
  decide +kernel
def t99847 : CertTree := (.advance 9 11 t138539)
theorem t99847_ok : checkTreeNode 12 85 11 [1,4,0,7,3,0,8,0,6,9,2] [] [] t99847 = true := by
  dsimp only [t99847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138539_ok]
  decide +kernel
def t99846 : CertTree := (.branch false t138535 [(2,t138536),(7,t138537),(9,t138538)])
theorem t99846_ok : checkTreeNode 12 85 11 [1,4,0,7,3,9,8,0,6,0,2] [] [] t99846 = true := by
  dsimp only [t99846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138535_ok,t138536_ok,t138537_ok,t138538_ok]
  decide +kernel
def t99845 : CertTree := (.conflictDup 0 3 9 11)
theorem t99845_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,8,6,10,2] [] [] t99845 = true := by
  decide +kernel
def t99844 : CertTree := (.advance 1 3 t138534)
theorem t99844_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,9,8,6,0,2] [] [] t99844 = true := by
  dsimp only [t99844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138534_ok]
  decide +kernel
def t99843 : CertTree := (.conflictDup 2 4 6 8)
theorem t99843_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,9,8,6,0,2] [] [] t99843 = true := by
  decide +kernel
def t99842 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99842_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,8,6,0,2] [10] [] t99842 = true := by
  decide +kernel
def t99841 : CertTree := (.conflictDup 0 3 9 11)
theorem t99841_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,8,9,6,10,2] [] [] t99841 = true := by
  decide +kernel
def t99840 : CertTree := (.advance 1 3 t138533)
theorem t99840_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,8,9,6,0,2] [] [] t99840 = true := by
  dsimp only [t99840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138533_ok]
  decide +kernel
def t99839 : CertTree := (.conflictDup 2 4 6 8)
theorem t99839_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,8,9,6,0,2] [] [] t99839 = true := by
  decide +kernel
def t99838 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99838_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,8,9,6,0,2] [10] [] t99838 = true := by
  decide +kernel
def t99837 : CertTree := (.branch false t138529 [(2,t138530),(3,t138531),(5,t138532)])
theorem t99837_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,10,6,8,7,2] [] [] t99837 = true := by
  dsimp only [t99837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138529_ok,t138530_ok,t138531_ok,t138532_ok]
  decide +kernel
def t99836 : CertTree := (.branch false t138525 [(2,t138526),(3,t138527),(6,t138528)])
theorem t99836_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,0,6,8,7,2] [] [] t99836 = true := by
  dsimp only [t99836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138525_ok,t138526_ok,t138527_ok,t138528_ok]
  decide +kernel
def t99835 : CertTree := (.branch false t138521 [(2,t138522),(5,t138523),(6,t138524)])
theorem t99835_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,0,6,8,7,2] [] [] t99835 = true := by
  dsimp only [t99835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138521_ok,t138522_ok,t138523_ok,t138524_ok]
  decide +kernel
def t99834 : CertTree := (.conflictDup 0 3 8 10)
theorem t99834_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,0,6,8,7,2] [] [] t99834 = true := by
  decide +kernel
def t99833 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t99833_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,0,6,8,7,2] [10] [] t99833 = true := by
  decide +kernel
def t99832 : CertTree := (.branch false t138517 [(2,t138518),(3,t138519),(5,t138520)])
theorem t99832_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,8,6,10,7,2] [] [] t99832 = true := by
  dsimp only [t99832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138517_ok,t138518_ok,t138519_ok,t138520_ok]
  decide +kernel
def t99831 : CertTree := (.branch false t138513 [(2,t138514),(3,t138515),(8,t138516)])
theorem t99831_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,8,6,0,7,2] [] [] t99831 = true := by
  dsimp only [t99831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138513_ok,t138514_ok,t138515_ok,t138516_ok]
  decide +kernel
def t99830 : CertTree := (.branch false t138509 [(2,t138510),(5,t138511),(8,t138512)])
theorem t99830_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,8,6,0,7,2] [] [] t99830 = true := by
  dsimp only [t99830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138509_ok,t138510_ok,t138511_ok,t138512_ok]
  decide +kernel
def t99829 : CertTree := (.conflictDup 1 3 6 8)
theorem t99829_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,8,6,0,7,2] [] [] t99829 = true := by
  decide +kernel
def t99828 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99828_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,8,6,0,7,2] [10] [] t99828 = true := by
  decide +kernel
def t99827 : CertTree := (.advance 4 6 t138508)
theorem t99827_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,0,6,10,7,2] [] [] t99827 = true := by
  dsimp only [t99827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138508_ok]
  decide +kernel
def t99826 : CertTree := (.advance 4 6 t138507)
theorem t99826_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,10,6,0,7,2] [] [] t99826 = true := by
  dsimp only [t99826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138507_ok]
  decide +kernel
def t99825 : CertTree := (.advance 4 6 t138506)
theorem t99825_ok : checkTreeNode 12 85 11 [1,4,0,10,3,8,0,6,0,7,2] [] [] t99825 = true := by
  dsimp only [t99825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138506_ok]
  decide +kernel
def t99824 : CertTree := (.advance 4 6 t138505)
theorem t99824_ok : checkTreeNode 12 85 11 [1,4,10,0,3,8,0,6,0,7,2] [] [] t99824 = true := by
  dsimp only [t99824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138505_ok]
  decide +kernel
def t99823 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99823_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,0,6,0,7,2] [10] [] t99823 = true := by
  decide +kernel
def t99822 : CertTree := (.advance 3 5 t138504)
theorem t99822_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,0,6,10,7,2] [] [] t99822 = true := by
  dsimp only [t99822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138504_ok]
  decide +kernel
def t99821 : CertTree := (.advance 3 5 t138503)
theorem t99821_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,10,6,0,7,2] [] [] t99821 = true := by
  dsimp only [t99821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138503_ok]
  decide +kernel
def t99820 : CertTree := (.advance 3 5 t138502)
theorem t99820_ok : checkTreeNode 12 85 11 [1,4,0,8,3,10,0,6,0,7,2] [] [] t99820 = true := by
  dsimp only [t99820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138502_ok]
  decide +kernel
def t99819 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t99819_ok : checkTreeNode 12 85 11 [1,4,10,8,3,0,0,6,0,7,2] [] [] t99819 = true := by
  decide +kernel
def t99818 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99818_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,0,6,0,7,2] [10] [] t99818 = true := by
  decide +kernel
def t99817 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t99817_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,0,6,10,7,2] [] [] t99817 = true := by
  decide +kernel
def t99816 : CertTree := (.branch false t138498 [(3,t138499),(5,t138500),(8,t138501)])
theorem t99816_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,10,6,0,7,2] [] [] t99816 = true := by
  dsimp only [t99816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138498_ok,t138499_ok,t138500_ok,t138501_ok]
  decide +kernel
def t99815 : CertTree := (.conflictDup 0 3 4 6)
theorem t99815_ok : checkTreeNode 12 85 11 [1,4,8,0,3,10,0,6,0,7,2] [] [] t99815 = true := by
  decide +kernel
def t99814 : CertTree := (.conflictDup 0 3 3 5)
theorem t99814_ok : checkTreeNode 12 85 11 [1,4,8,10,3,0,0,6,0,7,2] [] [] t99814 = true := by
  decide +kernel
def t99813 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t99813_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,0,6,0,7,2] [10] [] t99813 = true := by
  decide +kernel
def t61951 : CertTree := (.advance 4 6 t99855)
theorem t61951_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,8,6,9,2] [] [] t61951 = true := by
  dsimp only [t61951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99855_ok]
  decide +kernel
def t61950 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t61950_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,9,8,6,0,2] [] [] t61950 = true := by
  decide +kernel
def t61949 : CertTree := (.advance 4 6 t99854)
theorem t61949_ok : checkTreeNode 12 85 10 [1,4,0,9,3,7,0,8,6,0,2] [] [] t61949 = true := by
  dsimp only [t61949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99854_ok]
  decide +kernel
def t61948 : CertTree := (.conflictDup 0 3 7 9)
theorem t61948_ok : checkTreeNode 12 85 10 [1,4,9,0,3,7,0,8,6,0,2] [] [] t61948 = true := by
  decide +kernel
def t61947 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t61947_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,8,6,0,2] [9] [] t61947 = true := by
  decide +kernel
def t61946 : CertTree := (.conflictDup 5 7 8 10)
theorem t61946_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,8,0,6,9,2] [] [] t61946 = true := by
  decide +kernel
def t61945 : CertTree := (.conflictDup 5 7 7 9)
theorem t61945_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,8,9,6,0,2] [] [] t61945 = true := by
  decide +kernel
def t61944 : CertTree := (.advance 4 6 t99853)
theorem t61944_ok : checkTreeNode 12 85 10 [1,4,0,9,3,7,8,0,6,0,2] [] [] t61944 = true := by
  dsimp only [t61944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99853_ok]
  decide +kernel
def t61943 : CertTree := (.advance 4 6 t99852)
theorem t61943_ok : checkTreeNode 12 85 10 [1,4,9,0,3,7,8,0,6,0,2] [] [] t61943 = true := by
  dsimp only [t61943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99852_ok]
  decide +kernel
def t61942 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t61942_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,8,0,6,0,2] [9] [] t61942 = true := by
  decide +kernel
def t61941 : CertTree := (.conflictDup 3 5 9 11)
theorem t61941_ok : checkTreeNode 12 85 10 [1,4,0,8,3,7,0,0,6,9,2] [] [] t61941 = true := by
  decide +kernel
def t61940 : CertTree := (.dual 9998 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2),(3750,p 0x5294)] [])
theorem t61940_ok : checkTreeNode 12 85 10 [1,4,0,8,3,7,0,9,6,0,2] [] [] t61940 = true := by
  decide +kernel
def t61939 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941442083c618830c2),(3846,p 0x5294)] [])
theorem t61939_ok : checkTreeNode 12 85 10 [1,4,0,8,3,7,9,0,6,0,2] [] [] t61939 = true := by
  decide +kernel
def t61938 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t61938_ok : checkTreeNode 12 85 10 [1,4,9,8,3,7,0,0,6,0,2] [] [] t61938 = true := by
  decide +kernel
def t61937 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t61937_ok : checkTreeNode 12 85 10 [1,4,0,8,3,7,0,0,6,0,2] [9] [] t61937 = true := by
  decide +kernel
def t61936 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t61936_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,0,0,6,9,2] [] [] t61936 = true := by
  decide +kernel
def t61935 : CertTree := (.advance 4 6 t99851)
theorem t61935_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,0,9,6,0,2] [] [] t61935 = true := by
  dsimp only [t61935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99851_ok]
  decide +kernel
def t61934 : CertTree := (.advance 4 6 t99850)
theorem t61934_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,9,0,6,0,2] [] [] t61934 = true := by
  dsimp only [t61934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99850_ok]
  decide +kernel
def t61933 : CertTree := (.conflictDup 1 3 3 5)
theorem t61933_ok : checkTreeNode 12 85 10 [1,4,8,9,3,7,0,0,6,0,2] [] [] t61933 = true := by
  decide +kernel
def t61932 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t61932_ok : checkTreeNode 12 85 10 [1,4,8,0,3,7,0,0,6,0,2] [9] [] t61932 = true := by
  decide +kernel
def t61931 : CertTree := (.advance 3 5 t99849)
theorem t61931_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,0,8,6,9,2] [] [] t61931 = true := by
  dsimp only [t61931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99849_ok]
  decide +kernel
def t61930 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61930_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,9,8,6,0,2] [] [] t61930 = true := by
  decide +kernel
def t61929 : CertTree := (.advance 3 5 t99848)
theorem t61929_ok : checkTreeNode 12 85 10 [1,4,0,7,3,9,0,8,6,0,2] [] [] t61929 = true := by
  dsimp only [t61929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99848_ok]
  decide +kernel
def t61928 : CertTree := (.conflictDup 0 3 7 9)
theorem t61928_ok : checkTreeNode 12 85 10 [1,4,9,7,3,0,0,8,6,0,2] [] [] t61928 = true := by
  decide +kernel
def t61927 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t61927_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,0,8,6,0,2] [9] [] t61927 = true := by
  decide +kernel
def t61926 : CertTree := (.advance 3 5 t99847)
theorem t61926_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,8,0,6,9,2] [] [] t61926 = true := by
  dsimp only [t61926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99847_ok]
  decide +kernel
def t61925 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61925_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,8,9,6,0,2] [] [] t61925 = true := by
  decide +kernel
def t61924 : CertTree := (.advance 3 5 t99846)
theorem t61924_ok : checkTreeNode 12 85 10 [1,4,0,7,3,9,8,0,6,0,2] [] [] t61924 = true := by
  dsimp only [t61924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99846_ok]
  decide +kernel
def t61923 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61923_ok : checkTreeNode 12 85 10 [1,4,9,7,3,0,8,0,6,0,2] [] [] t61923 = true := by
  decide +kernel
def t61922 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61922_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,8,0,6,0,2] [9] [] t61922 = true := by
  decide +kernel
def t61921 : CertTree := (.conflictDup 4 6 9 11)
theorem t61921_ok : checkTreeNode 12 85 10 [1,4,0,7,3,8,0,0,6,9,2] [] [] t61921 = true := by
  decide +kernel
def t61920 : CertTree := (.dual 9998 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2),(3750,p 0x5294)] [])
theorem t61920_ok : checkTreeNode 12 85 10 [1,4,0,7,3,8,0,9,6,0,2] [] [] t61920 = true := by
  decide +kernel
def t61919 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941442083c618830c2),(3846,p 0x5294)] [])
theorem t61919_ok : checkTreeNode 12 85 10 [1,4,0,7,3,8,9,0,6,0,2] [] [] t61919 = true := by
  decide +kernel
def t61918 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t61918_ok : checkTreeNode 12 85 10 [1,4,9,7,3,8,0,0,6,0,2] [] [] t61918 = true := by
  decide +kernel
def t61917 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t61917_ok : checkTreeNode 12 85 10 [1,4,0,7,3,8,0,0,6,0,2] [9] [] t61917 = true := by
  decide +kernel
def t61916 : CertTree := (.conflictDup 1 3 9 11)
theorem t61916_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,8,6,9,2] [] [] t61916 = true := by
  decide +kernel
def t61915 : CertTree := (.branch false t99842 [(3,t99843),(5,t99844),(9,t99845)])
theorem t61915_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,9,8,6,0,2] [] [] t61915 = true := by
  dsimp only [t61915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99842_ok,t99843_ok,t99844_ok,t99845_ok]
  decide +kernel
def t61914 : CertTree := (.conflictDup 0 3 4 6)
theorem t61914_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,0,8,6,0,2] [] [] t61914 = true := by
  decide +kernel
def t61913 : CertTree := (.conflictDup 0 3 3 5)
theorem t61913_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,0,8,6,0,2] [] [] t61913 = true := by
  decide +kernel
def t61912 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t61912_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,8,6,0,2] [9] [] t61912 = true := by
  decide +kernel
def t61911 : CertTree := (.conflictDup 1 3 9 11)
theorem t61911_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,8,0,6,9,2] [] [] t61911 = true := by
  decide +kernel
def t61910 : CertTree := (.branch false t99838 [(3,t99839),(5,t99840),(9,t99841)])
theorem t61910_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,8,9,6,0,2] [] [] t61910 = true := by
  dsimp only [t61910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99838_ok,t99839_ok,t99840_ok,t99841_ok]
  decide +kernel
def t61909 : CertTree := (.conflictDup 0 3 4 6)
theorem t61909_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,8,0,6,0,2] [] [] t61909 = true := by
  decide +kernel
def t61908 : CertTree := (.conflictDup 0 3 3 5)
theorem t61908_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,8,0,6,0,2] [] [] t61908 = true := by
  decide +kernel
def t61907 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t61907_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,8,0,6,0,2] [9] [] t61907 = true := by
  decide +kernel
def t61906 : CertTree := (.branch false t99833 [(2,t99834),(3,t99835),(5,t99836),(6,t99837)])
theorem t61906_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,6,8,7,2] [] [] t61906 = true := by
  dsimp only [t61906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99833_ok,t99834_ok,t99835_ok,t99836_ok,t99837_ok]
  decide +kernel
def t61905 : CertTree := (.branch false t99828 [(2,t99829),(3,t99830),(5,t99831),(8,t99832)])
theorem t61905_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,8,6,0,7,2] [] [] t61905 = true := by
  dsimp only [t61905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99828_ok,t99829_ok,t99830_ok,t99831_ok,t99832_ok]
  decide +kernel
def t61904 : CertTree := (.branch false t99823 [(2,t99824),(3,t99825),(6,t99826),(8,t99827)])
theorem t61904_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,0,6,0,7,2] [] [] t61904 = true := by
  dsimp only [t61904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99823_ok,t99824_ok,t99825_ok,t99826_ok,t99827_ok]
  decide +kernel
def t61903 : CertTree := (.branch false t99818 [(2,t99819),(5,t99820),(6,t99821),(8,t99822)])
theorem t61903_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,0,6,0,7,2] [] [] t61903 = true := by
  dsimp only [t61903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99818_ok,t99819_ok,t99820_ok,t99821_ok,t99822_ok]
  decide +kernel
def t61902 : CertTree := (.branch false t99813 [(3,t99814),(5,t99815),(6,t99816),(8,t99817)])
theorem t61902_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,0,6,0,7,2] [] [] t61902 = true := by
  dsimp only [t61902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99813_ok,t99814_ok,t99815_ok,t99816_ok,t99817_ok]
  decide +kernel
def t32921 : CertTree := (.conflictDup 4 6 9 11)
theorem t32921_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,0,6,8,2] [] [] t32921 = true := by
  decide +kernel
def t32920 : CertTree := (.branch false t61947 [(2,t61948),(3,t61949),(6,t61950),(9,t61951)])
theorem t32920_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,8,6,0,2] [] [] t32920 = true := by
  dsimp only [t32920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61947_ok,t61948_ok,t61949_ok,t61950_ok,t61951_ok]
  decide +kernel
def t32919 : CertTree := (.branch false t61942 [(2,t61943),(3,t61944),(7,t61945),(9,t61946)])
theorem t32919_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,8,0,6,0,2] [] [] t32919 = true := by
  dsimp only [t32919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61942_ok,t61943_ok,t61944_ok,t61945_ok,t61946_ok]
  decide +kernel
def t32918 : CertTree := (.branch false t61937 [(2,t61938),(6,t61939),(7,t61940),(9,t61941)])
theorem t32918_ok : checkTreeNode 12 85 9 [1,4,0,8,3,7,0,0,6,0,2] [] [] t32918 = true := by
  dsimp only [t32918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61937_ok,t61938_ok,t61939_ok,t61940_ok,t61941_ok]
  decide +kernel
def t32917 : CertTree := (.branch false t61932 [(3,t61933),(6,t61934),(7,t61935),(9,t61936)])
theorem t32917_ok : checkTreeNode 12 85 9 [1,4,8,0,3,7,0,0,6,0,2] [] [] t32917 = true := by
  dsimp only [t32917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61932_ok,t61933_ok,t61934_ok,t61935_ok,t61936_ok]
  decide +kernel
def t32916 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t32916_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,0,6,0,2] [8] [] t32916 = true := by
  decide +kernel
def t32915 : CertTree := (.conflictDup 3 5 9 11)
theorem t32915_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,0,0,6,8,2] [] [] t32915 = true := by
  decide +kernel
def t32914 : CertTree := (.branch false t61927 [(2,t61928),(5,t61929),(6,t61930),(9,t61931)])
theorem t32914_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,0,8,6,0,2] [] [] t32914 = true := by
  dsimp only [t32914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61927_ok,t61928_ok,t61929_ok,t61930_ok,t61931_ok]
  decide +kernel
def t32913 : CertTree := (.branch false t61922 [(2,t61923),(5,t61924),(7,t61925),(9,t61926)])
theorem t32913_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,8,0,6,0,2] [] [] t32913 = true := by
  dsimp only [t32913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61922_ok,t61923_ok,t61924_ok,t61925_ok,t61926_ok]
  decide +kernel
def t32912 : CertTree := (.branch false t61917 [(2,t61918),(6,t61919),(7,t61920),(9,t61921)])
theorem t32912_ok : checkTreeNode 12 85 9 [1,4,0,7,3,8,0,0,6,0,2] [] [] t32912 = true := by
  dsimp only [t32912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61917_ok,t61918_ok,t61919_ok,t61920_ok,t61921_ok]
  decide +kernel
def t32911 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t32911_ok : checkTreeNode 12 85 9 [1,4,8,7,3,0,0,0,6,0,2] [] [] t32911 = true := by
  decide +kernel
def t32910 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t32910_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,0,0,6,0,2] [8] [] t32910 = true := by
  decide +kernel
def t32909 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t32909_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,0,0,6,8,2] [] [] t32909 = true := by
  decide +kernel
def t32908 : CertTree := (.branch false t61912 [(3,t61913),(5,t61914),(6,t61915),(9,t61916)])
theorem t32908_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,0,8,6,0,2] [] [] t32908 = true := by
  dsimp only [t32908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61912_ok,t61913_ok,t61914_ok,t61915_ok,t61916_ok]
  decide +kernel
def t32907 : CertTree := (.branch false t61907 [(3,t61908),(5,t61909),(7,t61910),(9,t61911)])
theorem t32907_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,8,0,6,0,2] [] [] t32907 = true := by
  dsimp only [t32907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61907_ok,t61908_ok,t61909_ok,t61910_ok,t61911_ok]
  decide +kernel
def t32906 : CertTree := (.conflictDup 1 3 4 6)
theorem t32906_ok : checkTreeNode 12 85 9 [1,4,7,0,3,8,0,0,6,0,2] [] [] t32906 = true := by
  decide +kernel
def t32905 : CertTree := (.conflictDup 1 3 3 5)
theorem t32905_ok : checkTreeNode 12 85 9 [1,4,7,8,3,0,0,0,6,0,2] [] [] t32905 = true := by
  decide +kernel
def t32904 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t32904_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,0,0,6,0,2] [8] [] t32904 = true := by
  decide +kernel
def t32903 : CertTree := (.advance 9 11 t61906)
theorem t32903_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,6,8,7,2] [] [] t32903 = true := by
  dsimp only [t32903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61906_ok]
  decide +kernel
def t32902 : CertTree := (.advance 9 11 t61905)
theorem t32902_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,8,6,0,7,2] [] [] t32902 = true := by
  dsimp only [t32902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61905_ok]
  decide +kernel
def t32901 : CertTree := (.advance 9 11 t61904)
theorem t32901_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,0,6,0,7,2] [] [] t32901 = true := by
  dsimp only [t32901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61904_ok]
  decide +kernel
def t32900 : CertTree := (.advance 9 11 t61903)
theorem t32900_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,0,6,0,7,2] [] [] t32900 = true := by
  dsimp only [t32900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61903_ok]
  decide +kernel
def t32899 : CertTree := (.advance 9 11 t61902)
theorem t32899_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,0,6,0,7,2] [] [] t32899 = true := by
  dsimp only [t32899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61902_ok]
  decide +kernel
def t32898 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t32898_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,6,0,7,2] [8] [] t32898 = true := by
  decide +kernel
def t16476 : CertTree := (.branch false t32916 [(2,t32917),(3,t32918),(6,t32919),(7,t32920),(9,t32921)])
theorem t16476_ok : checkTreeNode 12 85 8 [1,4,0,0,3,7,0,0,6,0,2] [] [] t16476 = true := by
  dsimp only [t16476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32916_ok,t32917_ok,t32918_ok,t32919_ok,t32920_ok,t32921_ok]
  decide +kernel
def t16475 : CertTree := (.branch false t32910 [(2,t32911),(5,t32912),(6,t32913),(7,t32914),(9,t32915)])
theorem t16475_ok : checkTreeNode 12 85 8 [1,4,0,7,3,0,0,0,6,0,2] [] [] t16475 = true := by
  dsimp only [t16475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32910_ok,t32911_ok,t32912_ok,t32913_ok,t32914_ok,t32915_ok]
  decide +kernel
def t16474 : CertTree := (.branch false t32904 [(3,t32905),(5,t32906),(6,t32907),(7,t32908),(9,t32909)])
theorem t16474_ok : checkTreeNode 12 85 8 [1,4,7,0,3,0,0,0,6,0,2] [] [] t16474 = true := by
  dsimp only [t16474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32904_ok,t32905_ok,t32906_ok,t32907_ok,t32908_ok,t32909_ok]
  decide +kernel
def t16473 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t16473_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,0,6,0,2] [7] [] t16473 = true := by
  decide +kernel
def t16472 : CertTree := (.branch false t32898 [(2,t32899),(3,t32900),(5,t32901),(6,t32902),(8,t32903)])
theorem t16472_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,6,0,7,2] [] [] t16472 = true := by
  dsimp only [t16472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32898_ok,t32899_ok,t32900_ok,t32901_ok,t32902_ok,t32903_ok]
  decide +kernel
end Pure12L85
