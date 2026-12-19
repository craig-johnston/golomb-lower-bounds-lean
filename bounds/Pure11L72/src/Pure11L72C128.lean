import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228773 : CertTree := (.conflictDup 2 5 7 10)
theorem t228773_ok : checkTreeNode 11 72 17 [1,10,4,8,13,5,2,16,3,6] [] [] t228773 = true := by
  decide +kernel
def t228772 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228772_ok : checkTreeNode 11 72 17 [1,10,4,8,13,5,2,0,3,6] [16] [] t228772 = true := by
  decide +kernel
def t226341 : CertTree := (.branch false t228772 [(7,t228773)])
theorem t226341_ok : checkTreeNode 11 72 16 [1,10,4,8,13,5,2,0,3,6] [] [] t226341 = true := by
  dsimp only [t226341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228772_ok,t228773_ok]
  decide +kernel
def t226340 : CertTree := (.conflictDup 3 5 6 9)
theorem t226340_ok : checkTreeNode 11 72 16 [1,5,4,13,7,12,2,15,3,8] [] [] t226340 = true := by
  decide +kernel
def t226339 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226339_ok : checkTreeNode 11 72 16 [1,5,4,13,7,12,2,0,3,8] [15] [] t226339 = true := by
  decide +kernel
def t221474 : CertTree := (.advance 0 3 t226341)
theorem t221474_ok : checkTreeNode 11 72 15 [1,10,4,8,13,5,2,0,3,6] [] [] t221474 = true := by
  dsimp only [t221474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226341_ok]
  decide +kernel
def t221473 : CertTree := (.branch false t226339 [(7,t226340)])
theorem t221473_ok : checkTreeNode 11 72 15 [1,5,4,13,7,12,2,0,3,8] [] [] t221473 = true := by
  dsimp only [t221473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226339_ok,t226340_ok]
  decide +kernel
def t210259 : CertTree := (.conflictDup 1 4 7 10)
theorem t210259_ok : checkTreeNode 11 72 14 [1,11,4,6,0,7,2,13,3,5] [] [] t210259 = true := by
  decide +kernel
def t210258 : CertTree := (.conflictDup 0 4 4 7)
theorem t210258_ok : checkTreeNode 11 72 14 [1,11,4,6,13,7,2,0,3,5] [] [] t210258 = true := by
  decide +kernel
def t210257 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210257_ok : checkTreeNode 11 72 14 [1,11,4,6,0,7,2,0,3,5] [13] [] t210257 = true := by
  decide +kernel
def t210256 : CertTree := (.conflictDup 4 6 7 10)
theorem t210256_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,2,13,3,5] [] [] t210256 = true := by
  decide +kernel
def t210255 : CertTree := (.conflictDup 1 4 4 7)
theorem t210255_ok : checkTreeNode 11 72 14 [1,6,4,13,9,12,2,0,3,5] [] [] t210255 = true := by
  decide +kernel
def t210254 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t210254_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,2,0,3,5] [13] [] t210254 = true := by
  decide +kernel
def t210253 : CertTree := (.conflictDup 3 5 7 10)
theorem t210253_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,2,13,3,5] [] [] t210253 = true := by
  decide +kernel
def t210252 : CertTree := (.conflictDup 1 4 4 6)
theorem t210252_ok : checkTreeNode 11 72 14 [1,6,4,12,9,13,2,0,3,5] [] [] t210252 = true := by
  decide +kernel
def t210251 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t210251_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,2,0,3,5] [13] [] t210251 = true := by
  decide +kernel
def t210250 : CertTree := (.conflictDup 1 4 7 10)
theorem t210250_ok : checkTreeNode 11 72 14 [1,10,4,8,0,5,2,13,3,6] [] [] t210250 = true := by
  decide +kernel
def t210249 : CertTree := (.advance 1 3 t221474)
theorem t210249_ok : checkTreeNode 11 72 14 [1,10,4,8,13,5,2,0,3,6] [] [] t210249 = true := by
  dsimp only [t210249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221474_ok]
  decide +kernel
def t210248 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210248_ok : checkTreeNode 11 72 14 [1,10,4,8,0,5,2,0,3,6] [13] [] t210248 = true := by
  decide +kernel
def t210247 : CertTree := (.conflictDup 0 4 7 10)
theorem t210247_ok : checkTreeNode 11 72 14 [1,7,4,10,5,0,2,13,3,6] [] [] t210247 = true := by
  decide +kernel
def t210246 : CertTree := (.conflictDup 3 5 5 7)
theorem t210246_ok : checkTreeNode 11 72 14 [1,7,4,10,5,13,2,0,3,6] [] [] t210246 = true := by
  decide +kernel
def t210245 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210245_ok : checkTreeNode 11 72 14 [1,7,4,10,5,0,2,0,3,6] [13] [] t210245 = true := by
  decide +kernel
def t210244 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t210244_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,2,13,3,8] [] [] t210244 = true := by
  decide +kernel
def t210243 : CertTree := (.advance 5 7 t221473)
theorem t210243_ok : checkTreeNode 11 72 14 [1,5,4,13,7,12,2,0,3,8] [] [] t210243 = true := by
  dsimp only [t210243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221473_ok]
  decide +kernel
def t210242 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t210242_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,2,0,3,8] [13] [] t210242 = true := by
  decide +kernel
def t188391 : CertTree := (.branch false t210257 [(4,t210258),(7,t210259)])
theorem t188391_ok : checkTreeNode 11 72 13 [1,11,4,6,0,7,2,0,3,5] [] [] t188391 = true := by
  dsimp only [t188391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210257_ok,t210258_ok,t210259_ok]
  decide +kernel
def t188390 : CertTree := (.dual 2 [(1,p 0x1cc6122106)] [])
theorem t188390_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,2,12,3,5] [] [] t188390 = true := by
  decide +kernel
def t188389 : CertTree := (.branch false t210254 [(3,t210255),(7,t210256)])
theorem t188389_ok : checkTreeNode 11 72 13 [1,6,4,0,9,12,2,0,3,5] [] [] t188389 = true := by
  dsimp only [t188389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210254_ok,t210255_ok,t210256_ok]
  decide +kernel
def t188388 : CertTree := (.branch false t210251 [(5,t210252),(7,t210253)])
theorem t188388_ok : checkTreeNode 11 72 13 [1,6,4,12,9,0,2,0,3,5] [] [] t188388 = true := by
  dsimp only [t188388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210251_ok,t210252_ok,t210253_ok]
  decide +kernel
def t188387 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t188387_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,2,0,3,5] [12] [] t188387 = true := by
  decide +kernel
def t188386 : CertTree := (.branch false t210248 [(4,t210249),(7,t210250)])
theorem t188386_ok : checkTreeNode 11 72 13 [1,10,4,8,0,5,2,0,3,6] [] [] t188386 = true := by
  dsimp only [t188386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210248_ok,t210249_ok,t210250_ok]
  decide +kernel
def t188385 : CertTree := (.branch false t210245 [(5,t210246),(7,t210247)])
theorem t188385_ok : checkTreeNode 11 72 13 [1,7,4,10,5,0,2,0,3,6] [] [] t188385 = true := by
  dsimp only [t188385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210245_ok,t210246_ok,t210247_ok]
  decide +kernel
def t188384 : CertTree := (.dual 2 [(1,p 0x1cc6122106)] [])
theorem t188384_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,2,12,3,8] [] [] t188384 = true := by
  decide +kernel
def t188383 : CertTree := (.branch false t210242 [(3,t210243),(7,t210244)])
theorem t188383_ok : checkTreeNode 11 72 13 [1,5,4,0,7,12,2,0,3,8] [] [] t188383 = true := by
  dsimp only [t188383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210242_ok,t210243_ok,t210244_ok]
  decide +kernel
def t188382 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t188382_ok : checkTreeNode 11 72 13 [1,5,4,12,7,0,2,0,3,8] [] [] t188382 = true := by
  decide +kernel
def t188381 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t188381_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,2,0,3,8] [12] [] t188381 = true := by
  decide +kernel
def t157909 : CertTree := (.conflictDup 2 4 7 9)
theorem t157909_ok : checkTreeNode 11 72 12 [1,0,4,10,6,7,2,11,3,5] [] [] t157909 = true := by
  decide +kernel
def t157908 : CertTree := (.conflictDup 1 3 4 7)
theorem t157908_ok : checkTreeNode 11 72 12 [1,11,4,10,6,7,2,0,3,5] [] [] t157908 = true := by
  decide +kernel
def t157907 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t157907_ok : checkTreeNode 11 72 12 [1,0,4,10,6,7,2,0,3,5] [11] [] t157907 = true := by
  decide +kernel
def t157906 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t157906_ok : checkTreeNode 11 72 12 [1,0,4,6,0,7,2,11,3,5] [] [] t157906 = true := by
  decide +kernel
def t157905 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t157905_ok : checkTreeNode 11 72 12 [1,0,4,6,11,7,2,0,3,5] [] [] t157905 = true := by
  decide +kernel
def t157904 : CertTree := (.advance 0 2 t188391)
theorem t157904_ok : checkTreeNode 11 72 12 [1,11,4,6,0,7,2,0,3,5] [] [] t157904 = true := by
  dsimp only [t157904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188391_ok]
  decide +kernel
def t157903 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157903_ok : checkTreeNode 11 72 12 [1,0,4,6,0,7,2,0,3,5] [11] [] t157903 = true := by
  decide +kernel
def t157902 : CertTree := (.branch false t188387 [(3,t188388),(5,t188389),(7,t188390)])
theorem t157902_ok : checkTreeNode 11 72 12 [1,6,4,0,9,0,2,0,3,5] [] [] t157902 = true := by
  dsimp only [t157902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188387_ok,t188388_ok,t188389_ok,t188390_ok]
  decide +kernel
def t157901 : CertTree := (.advance 2 4 t188386)
theorem t157901_ok : checkTreeNode 11 72 12 [1,10,4,8,0,5,2,0,3,6] [] [] t157901 = true := by
  dsimp only [t157901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188386_ok]
  decide +kernel
def t157900 : CertTree := (.advance 0 3 t188385)
theorem t157900_ok : checkTreeNode 11 72 12 [1,7,4,10,5,0,2,0,3,6] [] [] t157900 = true := by
  dsimp only [t157900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188385_ok]
  decide +kernel
def t157899 : CertTree := (.branch false t188381 [(3,t188382),(5,t188383),(7,t188384)])
theorem t157899_ok : checkTreeNode 11 72 12 [1,5,4,0,7,0,2,0,3,8] [] [] t157899 = true := by
  dsimp only [t157899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188381_ok,t188382_ok,t188383_ok,t188384_ok]
  decide +kernel
def t120961 : CertTree := (.conflictDup 4 6 7 9)
theorem t120961_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,2,10,3,5] [] [] t120961 = true := by
  decide +kernel
def t120960 : CertTree := (.branch false t157907 [(1,t157908),(7,t157909)])
theorem t120960_ok : checkTreeNode 11 72 11 [1,0,4,10,6,7,2,0,3,5] [] [] t120960 = true := by
  dsimp only [t120960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157907_ok,t157908_ok,t157909_ok]
  decide +kernel
def t120959 : CertTree := (.conflictDup 0 3 4 7)
theorem t120959_ok : checkTreeNode 11 72 11 [1,10,4,0,6,7,2,0,3,5] [] [] t120959 = true := by
  decide +kernel
def t120958 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t120958_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,2,0,3,5] [10] [] t120958 = true := by
  decide +kernel
def t120957 : CertTree := (.branch false t157903 [(1,t157904),(4,t157905),(7,t157906)])
theorem t120957_ok : checkTreeNode 11 72 11 [1,0,4,6,0,7,2,0,3,5] [] [] t120957 = true := by
  dsimp only [t120957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157903_ok,t157904_ok,t157905_ok,t157906_ok]
  decide +kernel
def t120956 : CertTree := (.advance 0 3 t157902)
theorem t120956_ok : checkTreeNode 11 72 11 [1,6,4,0,9,0,2,0,3,5] [] [] t120956 = true := by
  dsimp only [t120956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157902_ok]
  decide +kernel
def t120955 : CertTree := (.conflictDup 4 6 7 9)
theorem t120955_ok : checkTreeNode 11 72 11 [1,0,4,0,8,5,2,10,3,6] [] [] t120955 = true := by
  decide +kernel
def t120954 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t120954_ok : checkTreeNode 11 72 11 [1,0,4,10,8,5,2,0,3,6] [] [] t120954 = true := by
  decide +kernel
def t120953 : CertTree := (.conflictDup 0 3 4 7)
theorem t120953_ok : checkTreeNode 11 72 11 [1,10,4,0,8,5,2,0,3,6] [] [] t120953 = true := by
  decide +kernel
def t120952 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t120952_ok : checkTreeNode 11 72 11 [1,0,4,0,8,5,2,0,3,6] [10] [] t120952 = true := by
  decide +kernel
def t120951 : CertTree := (.conflictDup 2 4 6 8)
theorem t120951_ok : checkTreeNode 11 72 11 [1,0,4,8,0,5,2,10,3,6] [] [] t120951 = true := by
  decide +kernel
def t120950 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t120950_ok : checkTreeNode 11 72 11 [1,0,4,8,10,5,2,0,3,6] [] [] t120950 = true := by
  decide +kernel
def t120949 : CertTree := (.advance 0 2 t157901)
theorem t120949_ok : checkTreeNode 11 72 11 [1,10,4,8,0,5,2,0,3,6] [] [] t120949 = true := by
  dsimp only [t120949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157901_ok]
  decide +kernel
def t120948 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t120948_ok : checkTreeNode 11 72 11 [1,0,4,8,0,5,2,0,3,6] [10] [] t120948 = true := by
  decide +kernel
def t120947 : CertTree := (.conflictDup 0 3 6 8)
theorem t120947_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,2,10,3,6] [] [] t120947 = true := by
  decide +kernel
def t120946 : CertTree := (.conflictDup 0 3 5 7)
theorem t120946_ok : checkTreeNode 11 72 11 [1,7,4,0,5,10,2,0,3,6] [] [] t120946 = true := by
  decide +kernel
def t120945 : CertTree := (.advance 1 3 t157900)
theorem t120945_ok : checkTreeNode 11 72 11 [1,7,4,10,5,0,2,0,3,6] [] [] t120945 = true := by
  dsimp only [t120945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157900_ok]
  decide +kernel
def t120944 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t120944_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,2,0,3,6] [10] [] t120944 = true := by
  decide +kernel
def t120943 : CertTree := (.advance 8 10 t157899)
theorem t120943_ok : checkTreeNode 11 72 11 [1,5,4,0,7,0,2,0,3,8] [] [] t120943 = true := by
  dsimp only [t120943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157899_ok]
  decide +kernel
def t82403 : CertTree := (.branch false t120958 [(1,t120959),(3,t120960),(7,t120961)])
theorem t82403_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,2,0,3,5] [] [] t82403 = true := by
  dsimp only [t82403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120958_ok,t120959_ok,t120960_ok,t120961_ok]
  decide +kernel
def t82402 : CertTree := (.conflictDup 2 5 7 10)
theorem t82402_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,2,9,3,5] [] [] t82402 = true := by
  decide +kernel
def t82401 : CertTree := (.conflictDup 2 4 5 7)
theorem t82401_ok : checkTreeNode 11 72 10 [1,0,4,7,6,9,2,0,3,5] [] [] t82401 = true := by
  decide +kernel
def t82400 : CertTree := (.conflictDup 1 3 3 5)
theorem t82400_ok : checkTreeNode 11 72 10 [1,9,4,7,6,0,2,0,3,5] [] [] t82400 = true := by
  decide +kernel
def t82399 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82399_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,2,0,3,5] [9] [] t82399 = true := by
  decide +kernel
def t82398 : CertTree := (.advance 2 4 t120957)
theorem t82398_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,2,0,3,5] [] [] t82398 = true := by
  dsimp only [t82398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120957_ok]
  decide +kernel
def t82397 : CertTree := (.conflictDup 2 5 7 10)
theorem t82397_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,2,9,3,5] [] [] t82397 = true := by
  decide +kernel
def t82396 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t82396_ok : checkTreeNode 11 72 10 [1,0,4,6,7,9,2,0,3,5] [] [] t82396 = true := by
  decide +kernel
def t82395 : CertTree := (.conflictDup 1 3 3 5)
theorem t82395_ok : checkTreeNode 11 72 10 [1,9,4,6,7,0,2,0,3,5] [] [] t82395 = true := by
  decide +kernel
def t82394 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82394_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,2,0,3,5] [9] [] t82394 = true := by
  decide +kernel
def t82393 : CertTree := (.conflictDup 0 3 6 8)
theorem t82393_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,2,9,3,5] [] [] t82393 = true := by
  decide +kernel
def t82392 : CertTree := (.conflictDup 0 3 5 7)
theorem t82392_ok : checkTreeNode 11 72 10 [1,6,4,0,0,9,2,0,3,5] [] [] t82392 = true := by
  decide +kernel
def t82391 : CertTree := (.advance 1 3 t120956)
theorem t82391_ok : checkTreeNode 11 72 10 [1,6,4,0,9,0,2,0,3,5] [] [] t82391 = true := by
  dsimp only [t82391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120956_ok]
  decide +kernel
def t82390 : CertTree := (.dual 10000 [(909,p 0xa94838f2c52902946),(909,p 0x1525071e294a),(6364,p 0x1a294a)] [])
theorem t82390_ok : checkTreeNode 11 72 10 [1,6,4,9,0,0,2,0,3,5] [] [] t82390 = true := by
  decide +kernel
def t82389 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t82389_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,2,0,3,5] [9] [] t82389 = true := by
  decide +kernel
def t82388 : CertTree := (.branch false t120952 [(1,t120953),(3,t120954),(7,t120955)])
theorem t82388_ok : checkTreeNode 11 72 10 [1,0,4,0,8,5,2,0,3,6] [] [] t82388 = true := by
  dsimp only [t82388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120952_ok,t120953_ok,t120954_ok,t120955_ok]
  decide +kernel
def t82387 : CertTree := (.branch false t120948 [(1,t120949),(4,t120950),(7,t120951)])
theorem t82387_ok : checkTreeNode 11 72 10 [1,0,4,8,0,5,2,0,3,6] [] [] t82387 = true := by
  dsimp only [t82387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120948_ok,t120949_ok,t120950_ok,t120951_ok]
  decide +kernel
def t82386 : CertTree := (.branch false t120944 [(3,t120945),(5,t120946),(7,t120947)])
theorem t82386_ok : checkTreeNode 11 72 10 [1,7,4,0,5,0,2,0,3,6] [] [] t82386 = true := by
  dsimp only [t82386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120944_ok,t120945_ok,t120946_ok,t120947_ok]
  decide +kernel
def t82385 : CertTree := (.advance 0 3 t120943)
theorem t82385_ok : checkTreeNode 11 72 10 [1,5,4,0,7,0,2,0,3,8] [] [] t82385 = true := by
  dsimp only [t82385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120943_ok]
  decide +kernel
def t48561 : CertTree := (.advance 5 7 t82403)
theorem t48561_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,2,0,3,5] [] [] t48561 = true := by
  dsimp only [t48561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82403_ok]
  decide +kernel
def t48560 : CertTree := (.branch false t82399 [(1,t82400),(5,t82401),(7,t82402)])
theorem t48560_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,2,0,3,5] [] [] t48560 = true := by
  dsimp only [t48560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82399_ok,t82400_ok,t82401_ok,t82402_ok]
  decide +kernel
def t48559 : CertTree := (.advance 5 7 t82398)
theorem t48559_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,2,0,3,5] [] [] t48559 = true := by
  dsimp only [t48559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82398_ok]
  decide +kernel
def t48558 : CertTree := (.branch false t82394 [(1,t82395),(5,t82396),(7,t82397)])
theorem t48558_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,2,0,3,5] [] [] t48558 = true := by
  dsimp only [t48558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82394_ok,t82395_ok,t82396_ok,t82397_ok]
  decide +kernel
def t48557 : CertTree := (.branch false t82389 [(3,t82390),(4,t82391),(5,t82392),(7,t82393)])
theorem t48557_ok : checkTreeNode 11 72 9 [1,6,4,0,0,0,2,0,3,5] [] [] t48557 = true := by
  dsimp only [t48557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82389_ok,t82390_ok,t82391_ok,t82392_ok,t82393_ok]
  decide +kernel
def t48556 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t48556_ok : checkTreeNode 11 72 9 [1,0,4,0,0,5,2,8,3,6] [] [] t48556 = true := by
  decide +kernel
def t48555 : CertTree := (.advance 8 10 t82388)
theorem t48555_ok : checkTreeNode 11 72 9 [1,0,4,0,8,5,2,0,3,6] [] [] t48555 = true := by
  dsimp only [t48555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82388_ok]
  decide +kernel
def t48554 : CertTree := (.advance 8 10 t82387)
theorem t48554_ok : checkTreeNode 11 72 9 [1,0,4,8,0,5,2,0,3,6] [] [] t48554 = true := by
  dsimp only [t48554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82387_ok]
  decide +kernel
def t48553 : CertTree := (.conflictDup 0 2 8 10)
theorem t48553_ok : checkTreeNode 11 72 9 [1,8,4,0,0,5,2,0,3,6] [] [] t48553 = true := by
  decide +kernel
def t48552 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48552_ok : checkTreeNode 11 72 9 [1,0,4,0,0,5,2,0,3,6] [8] [] t48552 = true := by
  decide +kernel
def t48551 : CertTree := (.conflictDup 2 4 7 9)
theorem t48551_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,2,8,3,6] [] [] t48551 = true := by
  decide +kernel
def t48550 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t48550_ok : checkTreeNode 11 72 9 [1,0,4,7,5,8,2,0,3,6] [] [] t48550 = true := by
  decide +kernel
def t48549 : CertTree := (.conflictDup 0 2 8 10)
theorem t48549_ok : checkTreeNode 11 72 9 [1,8,4,7,5,0,2,0,3,6] [] [] t48549 = true := by
  decide +kernel
def t48548 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48548_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,2,0,3,6] [8] [] t48548 = true := by
  decide +kernel
def t48547 : CertTree := (.advance 8 10 t82386)
theorem t48547_ok : checkTreeNode 11 72 9 [1,7,4,0,5,0,2,0,3,6] [] [] t48547 = true := by
  dsimp only [t48547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82386_ok]
  decide +kernel
def t48546 : CertTree := (.conflictDup 0 3 8 10)
theorem t48546_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,2,0,3,8] [] [] t48546 = true := by
  decide +kernel
def t48545 : CertTree := (.conflictDup 0 3 7 9)
theorem t48545_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,2,8,3,0] [] [] t48545 = true := by
  decide +kernel
def t48544 : CertTree := (.conflictDup 1 3 5 7)
theorem t48544_ok : checkTreeNode 11 72 9 [1,6,4,0,5,8,2,0,3,0] [] [] t48544 = true := by
  decide +kernel
def t48543 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48543_ok : checkTreeNode 11 72 9 [1,6,4,8,5,0,2,0,3,0] [] [] t48543 = true := by
  decide +kernel
def t48542 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48542_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,2,0,3,0] [8] [] t48542 = true := by
  decide +kernel
def t48541 : CertTree := (.advance 1 3 t82385)
theorem t48541_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,2,0,3,8] [] [] t48541 = true := by
  dsimp only [t48541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82385_ok]
  decide +kernel
def t48540 : CertTree := (.conflictDup 0 3 6 8)
theorem t48540_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,2,8,3,0] [] [] t48540 = true := by
  decide +kernel
def t48539 : CertTree := (.conflictDup 0 3 5 7)
theorem t48539_ok : checkTreeNode 11 72 9 [1,5,4,0,7,8,2,0,3,0] [] [] t48539 = true := by
  decide +kernel
def t48538 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48538_ok : checkTreeNode 11 72 9 [1,5,4,8,7,0,2,0,3,0] [] [] t48538 = true := by
  decide +kernel
def t48537 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48537_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,2,0,3,0] [8] [] t48537 = true := by
  decide +kernel
def t24528 : CertTree := (.dual 10000 [(1667,p 0x88e628b14830e1882),(555,p 0x1e318a14840a1082),(1111,p 0x14840a1082)] [])
theorem t24528_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,2,7,3,5] [] [] t24528 = true := by
  decide +kernel
def t24527 : CertTree := (.advance 8 10 t48561)
theorem t24527_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,2,0,3,5] [] [] t24527 = true := by
  dsimp only [t24527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48561_ok]
  decide +kernel
def t24526 : CertTree := (.advance 8 10 t48560)
theorem t24526_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,2,0,3,5] [] [] t24526 = true := by
  dsimp only [t24526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48560_ok]
  decide +kernel
def t24525 : CertTree := (.conflictDup 0 2 8 10)
theorem t24525_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,2,0,3,5] [] [] t24525 = true := by
  decide +kernel
def t24524 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24524_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,2,0,3,5] [7] [] t24524 = true := by
  decide +kernel
def t24523 : CertTree := (.conflictDup 2 4 7 9)
theorem t24523_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,2,7,3,5] [] [] t24523 = true := by
  decide +kernel
def t24522 : CertTree := (.advance 8 10 t48559)
theorem t24522_ok : checkTreeNode 11 72 8 [1,0,4,6,0,7,2,0,3,5] [] [] t24522 = true := by
  dsimp only [t24522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48559_ok]
  decide +kernel
def t24521 : CertTree := (.advance 8 10 t48558)
theorem t24521_ok : checkTreeNode 11 72 8 [1,0,4,6,7,0,2,0,3,5] [] [] t24521 = true := by
  dsimp only [t24521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48558_ok]
  decide +kernel
def t24520 : CertTree := (.conflictDup 0 2 8 10)
theorem t24520_ok : checkTreeNode 11 72 8 [1,7,4,6,0,0,2,0,3,5] [] [] t24520 = true := by
  decide +kernel
def t24519 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24519_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,2,0,3,5] [7] [] t24519 = true := by
  decide +kernel
def t24518 : CertTree := (.advance 8 10 t48557)
theorem t24518_ok : checkTreeNode 11 72 8 [1,6,4,0,0,0,2,0,3,5] [] [] t24518 = true := by
  dsimp only [t24518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48557_ok]
  decide +kernel
def t24517 : CertTree := (.branch false t48552 [(1,t48553),(3,t48554),(4,t48555),(7,t48556)])
theorem t24517_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,2,0,3,6] [] [] t24517 = true := by
  dsimp only [t24517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48552_ok,t48553_ok,t48554_ok,t48555_ok,t48556_ok]
  decide +kernel
def t24516 : CertTree := (.conflictDup 6 8 8 10)
theorem t24516_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,2,7,3,6] [] [] t24516 = true := by
  decide +kernel
def t24515 : CertTree := (.conflictDup 5 7 8 10)
theorem t24515_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,2,0,3,6] [] [] t24515 = true := by
  decide +kernel
def t24514 : CertTree := (.branch false t48548 [(1,t48549),(5,t48550),(7,t48551)])
theorem t24514_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,2,0,3,6] [] [] t24514 = true := by
  dsimp only [t24514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48548_ok,t48549_ok,t48550_ok,t48551_ok]
  decide +kernel
def t24513 : CertTree := (.advance 0 2 t48547)
theorem t24513_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,2,0,3,6] [] [] t24513 = true := by
  dsimp only [t24513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48547_ok]
  decide +kernel
def t24512 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24512_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,2,0,3,6] [7] [] t24512 = true := by
  decide +kernel
def t24511 : CertTree := (.branch false t48542 [(3,t48543),(5,t48544),(7,t48545),(9,t48546)])
theorem t24511_ok : checkTreeNode 11 72 8 [1,6,4,0,5,0,2,0,3,0] [] [] t24511 = true := by
  dsimp only [t24511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48542_ok,t48543_ok,t48544_ok,t48545_ok,t48546_ok]
  decide +kernel
def t24510 : CertTree := (.conflictDup 0 3 8 10)
theorem t24510_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,2,0,3,7] [] [] t24510 = true := by
  decide +kernel
def t24509 : CertTree := (.conflictDup 0 3 7 9)
theorem t24509_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,2,7,3,0] [] [] t24509 = true := by
  decide +kernel
def t24508 : CertTree := (.conflictDup 1 3 5 7)
theorem t24508_ok : checkTreeNode 11 72 8 [1,5,4,0,0,7,2,0,3,0] [] [] t24508 = true := by
  decide +kernel
def t24507 : CertTree := (.branch false t48537 [(3,t48538),(5,t48539),(7,t48540),(9,t48541)])
theorem t24507_ok : checkTreeNode 11 72 8 [1,5,4,0,7,0,2,0,3,0] [] [] t24507 = true := by
  dsimp only [t24507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48537_ok,t48538_ok,t48539_ok,t48540_ok,t48541_ok]
  decide +kernel
def t24506 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24506_ok : checkTreeNode 11 72 8 [1,5,4,7,0,0,2,0,3,0] [] [] t24506 = true := by
  decide +kernel
def t24505 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa278c41852082902),(2,p 0x2a529254a41c89e68a41842082102),(2,p 0xa94a48a42079a2908),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t24505_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,2,0,3,0] [7] [] t24505 = true := by
  decide +kernel
def t9818 : CertTree := (.conflictDup 6 8 8 10)
theorem t9818_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,2,6,3,5] [] [] t9818 = true := by
  decide +kernel
def t9817 : CertTree := (.conflictDup 5 7 8 10)
theorem t9817_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,2,0,3,5] [] [] t9817 = true := by
  decide +kernel
def t9816 : CertTree := (.branch false t24524 [(1,t24525),(3,t24526),(5,t24527),(7,t24528)])
theorem t9816_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,2,0,3,5] [] [] t9816 = true := by
  dsimp only [t9816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24524_ok,t24525_ok,t24526_ok,t24527_ok,t24528_ok]
  decide +kernel
def t9815 : CertTree := (.branch false t24519 [(1,t24520),(4,t24521),(5,t24522),(7,t24523)])
theorem t9815_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,2,0,3,5] [] [] t9815 = true := by
  dsimp only [t9815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24519_ok,t24520_ok,t24521_ok,t24522_ok,t24523_ok]
  decide +kernel
def t9814 : CertTree := (.advance 0 2 t24518)
theorem t9814_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,2,0,3,5] [] [] t9814 = true := by
  dsimp only [t9814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24518_ok]
  decide +kernel
def t9813 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t9813_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,2,0,3,5] [6] [] t9813 = true := by
  decide +kernel
def t9812 : CertTree := (.advance 5 7 t24517)
theorem t9812_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,2,0,3,6] [] [] t9812 = true := by
  dsimp only [t9812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24517_ok]
  decide +kernel
def t9811 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9811_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,2,6,3,0] [] [] t9811 = true := by
  decide +kernel
def t9810 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t9810_ok : checkTreeNode 11 72 7 [1,0,4,0,6,5,2,0,3,0] [] [] t9810 = true := by
  decide +kernel
def t9809 : CertTree := (.dual 50 [(2,p 0x1529492a520e29061e39481ca3162882),(4,p 0x1529492a520e25061e394814a3122082),(5,p 0x1529490a1082)] [])
theorem t9809_ok : checkTreeNode 11 72 7 [1,0,4,6,0,5,2,0,3,0] [] [] t9809 = true := by
  decide +kernel
def t9808 : CertTree := (.conflictDup 0 2 5 7)
theorem t9808_ok : checkTreeNode 11 72 7 [1,6,4,0,0,5,2,0,3,0] [] [] t9808 = true := by
  decide +kernel
def t9807 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9807_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,2,0,3,0] [6] [] t9807 = true := by
  decide +kernel
def t9806 : CertTree := (.branch false t24512 [(1,t24513),(3,t24514),(5,t24515),(7,t24516)])
theorem t9806_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,2,0,3,6] [] [] t9806 = true := by
  dsimp only [t9806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24512_ok,t24513_ok,t24514_ok,t24515_ok,t24516_ok]
  decide +kernel
def t9805 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t9805_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,2,6,3,0] [] [] t9805 = true := by
  decide +kernel
def t9804 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t9804_ok : checkTreeNode 11 72 7 [1,0,4,0,5,6,2,0,3,0] [] [] t9804 = true := by
  decide +kernel
def t9803 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9803_ok : checkTreeNode 11 72 7 [1,0,4,6,5,0,2,0,3,0] [] [] t9803 = true := by
  decide +kernel
def t9802 : CertTree := (.advance 0 2 t24511)
theorem t9802_ok : checkTreeNode 11 72 7 [1,6,4,0,5,0,2,0,3,0] [] [] t9802 = true := by
  dsimp only [t9802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24511_ok]
  decide +kernel
def t9801 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t9801_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,2,0,3,0] [6] [] t9801 = true := by
  decide +kernel
def t9800 : CertTree := (.conflictDup 2 4 8 10)
theorem t9800_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,2,0,3,6] [] [] t9800 = true := by
  decide +kernel
def t9799 : CertTree := (.conflictDup 2 4 7 9)
theorem t9799_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,2,6,3,0] [] [] t9799 = true := by
  decide +kernel
def t9798 : CertTree := (.dual 50 [(2,p 0x1529492a520e29061e39481ca3162882),(4,p 0x1529492a520e25061e394814a3122082),(5,p 0x1529490a1082)] [])
theorem t9798_ok : checkTreeNode 11 72 7 [1,0,4,5,0,6,2,0,3,0] [] [] t9798 = true := by
  decide +kernel
def t9797 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9797_ok : checkTreeNode 11 72 7 [1,0,4,5,6,0,2,0,3,0] [] [] t9797 = true := by
  decide +kernel
def t9796 : CertTree := (.dual 10 [(1,p 0x54a524992838f3c52902946),(3,p 0xa94a49121071e294a),(2,p 0xa528294a)] [])
theorem t9796_ok : checkTreeNode 11 72 7 [1,6,4,5,0,0,2,0,3,0] [] [] t9796 = true := by
  decide +kernel
def t9795 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9795_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,2,0,3,0] [6] [] t9795 = true := by
  decide +kernel
def t9794 : CertTree := (.branch false t24505 [(3,t24506),(4,t24507),(5,t24508),(7,t24509),(9,t24510)])
theorem t9794_ok : checkTreeNode 11 72 7 [1,5,4,0,0,0,2,0,3,0] [] [] t9794 = true := by
  dsimp only [t9794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24505_ok,t24506_ok,t24507_ok,t24508_ok,t24509_ok,t24510_ok]
  decide +kernel
def t3032 : CertTree := (.branch false t9813 [(1,t9814),(3,t9815),(4,t9816),(5,t9817),(7,t9818)])
theorem t3032_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,2,0,3,5] [] [] t3032 = true := by
  dsimp only [t3032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9813_ok,t9814_ok,t9815_ok,t9816_ok,t9817_ok,t9818_ok]
  decide +kernel
def t3031 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t3031_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,2,5,3,0] [] [] t3031 = true := by
  decide +kernel
def t3030 : CertTree := (.branch false t9807 [(1,t9808),(3,t9809),(4,t9810),(7,t9811),(9,t9812)])
theorem t3030_ok : checkTreeNode 11 72 6 [1,0,4,0,0,5,2,0,3,0] [] [] t3030 = true := by
  dsimp only [t3030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9807_ok,t9808_ok,t9809_ok,t9810_ok,t9811_ok,t9812_ok]
  decide +kernel
def t3029 : CertTree := (.branch false t9801 [(1,t9802),(3,t9803),(5,t9804),(7,t9805),(9,t9806)])
theorem t3029_ok : checkTreeNode 11 72 6 [1,0,4,0,5,0,2,0,3,0] [] [] t3029 = true := by
  dsimp only [t3029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9801_ok,t9802_ok,t9803_ok,t9804_ok,t9805_ok,t9806_ok]
  decide +kernel
def t3028 : CertTree := (.branch false t9795 [(1,t9796),(4,t9797),(5,t9798),(7,t9799),(9,t9800)])
theorem t3028_ok : checkTreeNode 11 72 6 [1,0,4,5,0,0,2,0,3,0] [] [] t3028 = true := by
  dsimp only [t3028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9795_ok,t9796_ok,t9797_ok,t9798_ok,t9799_ok,t9800_ok]
  decide +kernel
def t3027 : CertTree := (.advance 0 2 t9794)
theorem t3027_ok : checkTreeNode 11 72 6 [1,5,4,0,0,0,2,0,3,0] [] [] t3027 = true := by
  dsimp only [t3027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9794_ok]
  decide +kernel
def t3026 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t3026_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,2,0,3,0] [5] [] t3026 = true := by
  decide +kernel
def t662 : CertTree := (.branch false t3026 [(1,t3027),(3,t3028),(4,t3029),(5,t3030),(7,t3031),(9,t3032)])
theorem t662_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,2,0,3,0] [] [] t662 = true := by
  dsimp only [t662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3026_ok,t3027_ok,t3028_ok,t3029_ok,t3030_ok,t3031_ok,t3032_ok]
  decide +kernel
end Pure11L72
