import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226547 : CertTree := (.conflictDup 0 4 6 10)
theorem t226547_ok : checkTreeNode 11 72 16 [1,13,3,9,10,8,15,5,2,4] [] [] t226547 = true := by
  decide +kernel
def t226546 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t226546_ok : checkTreeNode 11 72 16 [1,13,3,9,10,8,0,5,2,4] [15] [] t226546 = true := by
  decide +kernel
def t226545 : CertTree := (.conflictDup 4 6 7 10)
theorem t226545_ok : checkTreeNode 11 72 16 [1,7,3,13,12,9,5,15,2,4] [] [] t226545 = true := by
  decide +kernel
def t226544 : CertTree := (.dual 1 [] [])
theorem t226544_ok : checkTreeNode 11 72 16 [1,7,3,13,12,9,5,0,2,4] [15] [] t226544 = true := by
  decide +kernel
def t221985 : CertTree := (.conflictDup 5 7 7 10)
theorem t221985_ok : checkTreeNode 11 72 15 [1,10,5,3,9,13,7,14,2,4] [] [] t221985 = true := by
  decide +kernel
def t221984 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221984_ok : checkTreeNode 11 72 15 [1,10,5,3,9,13,7,0,2,4] [14] [] t221984 = true := by
  decide +kernel
def t221983 : CertTree := (.conflictDup 0 2 7 10)
theorem t221983_ok : checkTreeNode 11 72 15 [1,14,5,3,10,7,12,9,2,4] [] [] t221983 = true := by
  decide +kernel
def t221982 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t221982_ok : checkTreeNode 11 72 15 [1,0,5,3,10,7,12,9,2,4] [14] [] t221982 = true := by
  decide +kernel
def t221981 : CertTree := (.conflictDup 1 5 6 10)
theorem t221981_ok : checkTreeNode 11 72 15 [1,14,5,3,7,9,12,11,2,4] [] [] t221981 = true := by
  decide +kernel
def t221980 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t221980_ok : checkTreeNode 11 72 15 [1,0,5,3,7,9,12,11,2,4] [14] [] t221980 = true := by
  decide +kernel
def t221946 : CertTree := (.branch false t226546 [(6,t226547)])
theorem t221946_ok : checkTreeNode 11 72 15 [1,13,3,9,10,8,0,5,2,4] [] [] t221946 = true := by
  dsimp only [t221946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226546_ok,t226547_ok]
  decide +kernel
def t221945 : CertTree := (.conflictDup 1 4 7 10)
theorem t221945_ok : checkTreeNode 11 72 15 [1,9,3,8,7,0,5,14,2,4] [] [] t221945 = true := by
  decide +kernel
def t221944 : CertTree := (.conflictDup 0 4 4 6)
theorem t221944_ok : checkTreeNode 11 72 15 [1,9,3,8,7,14,5,0,2,4] [] [] t221944 = true := by
  decide +kernel
def t221943 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t221943_ok : checkTreeNode 11 72 15 [1,9,3,8,7,0,5,0,2,4] [14] [] t221943 = true := by
  decide +kernel
def t221942 : CertTree := (.conflictDup 3 5 7 10)
theorem t221942_ok : checkTreeNode 11 72 15 [1,8,3,13,7,10,5,14,2,4] [] [] t221942 = true := by
  decide +kernel
def t221941 : CertTree := (.dual 10001 [(1429,p 0x2a4a0e),(1428,p 0x4a10)] [])
theorem t221941_ok : checkTreeNode 11 72 15 [1,8,3,13,7,10,5,0,2,4] [14] [] t221941 = true := by
  decide +kernel
def t221940 : CertTree := (.conflictDup 2 5 7 10)
theorem t221940_ok : checkTreeNode 11 72 15 [1,8,3,10,7,0,5,14,2,4] [] [] t221940 = true := by
  decide +kernel
def t221939 : CertTree := (.conflictDup 1 4 4 6)
theorem t221939_ok : checkTreeNode 11 72 15 [1,8,3,10,7,14,5,0,2,4] [] [] t221939 = true := by
  decide +kernel
def t221938 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t221938_ok : checkTreeNode 11 72 15 [1,8,3,10,7,0,5,0,2,4] [14] [] t221938 = true := by
  decide +kernel
def t221937 : CertTree := (.branch false t226544 [(7,t226545)])
theorem t221937_ok : checkTreeNode 11 72 15 [1,7,3,13,12,9,5,0,2,4] [] [] t221937 = true := by
  dsimp only [t221937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226544_ok,t226545_ok]
  decide +kernel
def t221936 : CertTree := (.conflictDup 1 4 6 10)
theorem t221936_ok : checkTreeNode 11 72 15 [1,7,3,14,9,12,5,13,2,4] [] [] t221936 = true := by
  decide +kernel
def t221935 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221935_ok : checkTreeNode 11 72 15 [1,7,3,0,9,12,5,13,2,4] [14] [] t221935 = true := by
  decide +kernel
def t221934 : CertTree := (.conflictDup 2 4 7 9)
theorem t221934_ok : checkTreeNode 11 72 15 [1,7,3,13,9,12,5,14,2,4] [] [] t221934 = true := by
  decide +kernel
def t221933 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t221933_ok : checkTreeNode 11 72 15 [1,7,3,13,9,12,5,0,2,4] [14] [] t221933 = true := by
  decide +kernel
def t211278 : CertTree := (.conflictDup 0 4 7 10)
theorem t211278_ok : checkTreeNode 11 72 14 [1,10,5,3,9,0,7,13,2,4] [] [] t211278 = true := by
  decide +kernel
def t211277 : CertTree := (.branch false t221984 [(7,t221985)])
theorem t211277_ok : checkTreeNode 11 72 14 [1,10,5,3,9,13,7,0,2,4] [] [] t211277 = true := by
  dsimp only [t211277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221984_ok,t221985_ok]
  decide +kernel
def t211276 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211276_ok : checkTreeNode 11 72 14 [1,10,5,3,9,0,7,0,2,4] [13] [] t211276 = true := by
  decide +kernel
def t211275 : CertTree := (.branch false t221982 [(1,t221983)])
theorem t211275_ok : checkTreeNode 11 72 14 [1,0,5,3,10,7,12,9,2,4] [] [] t211275 = true := by
  dsimp only [t211275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221982_ok,t221983_ok]
  decide +kernel
def t211274 : CertTree := (.branch false t221980 [(1,t221981)])
theorem t211274_ok : checkTreeNode 11 72 14 [1,0,5,3,7,9,12,11,2,4] [] [] t211274 = true := by
  dsimp only [t211274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221980_ok,t221981_ok]
  decide +kernel
def t211273 : CertTree := (.conflictDup 1 3 7 10)
theorem t211273_ok : checkTreeNode 11 72 14 [1,13,5,3,7,9,11,12,2,4] [] [] t211273 = true := by
  decide +kernel
def t211272 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t211272_ok : checkTreeNode 11 72 14 [1,0,5,3,7,9,11,12,2,4] [13] [] t211272 = true := by
  decide +kernel
def t211181 : CertTree := (.conflictDup 4 6 6 8)
theorem t211181_ok : checkTreeNode 11 72 14 [1,0,3,9,10,8,13,5,2,4] [] [] t211181 = true := by
  decide +kernel
def t211180 : CertTree := (.advance 0 2 t221946)
theorem t211180_ok : checkTreeNode 11 72 14 [1,13,3,9,10,8,0,5,2,4] [] [] t211180 = true := by
  dsimp only [t211180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221946_ok]
  decide +kernel
def t211179 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211179_ok : checkTreeNode 11 72 14 [1,0,3,9,10,8,0,5,2,4] [13] [] t211179 = true := by
  decide +kernel
def t211178 : CertTree := (.conflictDup 2 5 6 9)
theorem t211178_ok : checkTreeNode 11 72 14 [1,0,3,9,8,10,13,5,2,4] [] [] t211178 = true := by
  decide +kernel
def t211177 : CertTree := (.conflictDup 0 3 3 5)
theorem t211177_ok : checkTreeNode 11 72 14 [1,13,3,9,8,10,0,5,2,4] [] [] t211177 = true := by
  decide +kernel
def t211176 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211176_ok : checkTreeNode 11 72 14 [1,0,3,9,8,10,0,5,2,4] [13] [] t211176 = true := by
  decide +kernel
def t211175 : CertTree := (.branch false t221943 [(5,t221944),(7,t221945)])
theorem t211175_ok : checkTreeNode 11 72 14 [1,9,3,8,7,0,5,0,2,4] [] [] t211175 = true := by
  dsimp only [t211175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221943_ok,t221944_ok,t221945_ok]
  decide +kernel
def t211174 : CertTree := (.conflictDup 5 7 7 9)
theorem t211174_ok : checkTreeNode 11 72 14 [1,8,3,0,7,10,5,13,2,4] [] [] t211174 = true := by
  decide +kernel
def t211173 : CertTree := (.branch false t221941 [(7,t221942)])
theorem t211173_ok : checkTreeNode 11 72 14 [1,8,3,13,7,10,5,0,2,4] [] [] t211173 = true := by
  dsimp only [t211173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221941_ok,t221942_ok]
  decide +kernel
def t211172 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t211172_ok : checkTreeNode 11 72 14 [1,8,3,0,7,10,5,0,2,4] [13] [] t211172 = true := by
  decide +kernel
def t211171 : CertTree := (.branch false t221938 [(5,t221939),(7,t221940)])
theorem t211171_ok : checkTreeNode 11 72 14 [1,8,3,10,7,0,5,0,2,4] [] [] t211171 = true := by
  dsimp only [t211171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221938_ok,t221939_ok,t221940_ok]
  decide +kernel
def t211170 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t211170_ok : checkTreeNode 11 72 14 [1,7,3,0,12,9,5,13,2,4] [] [] t211170 = true := by
  decide +kernel
def t211169 : CertTree := (.advance 5 7 t221937)
theorem t211169_ok : checkTreeNode 11 72 14 [1,7,3,13,12,9,5,0,2,4] [] [] t211169 = true := by
  dsimp only [t211169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221937_ok]
  decide +kernel
def t211168 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t211168_ok : checkTreeNode 11 72 14 [1,7,3,0,12,9,5,0,2,4] [13] [] t211168 = true := by
  decide +kernel
def t211167 : CertTree := (.conflictDup 5 7 7 10)
theorem t211167_ok : checkTreeNode 11 72 14 [1,7,3,0,9,13,5,12,2,4] [] [] t211167 = true := by
  decide +kernel
def t211166 : CertTree := (.conflictDup 1 4 6 10)
theorem t211166_ok : checkTreeNode 11 72 14 [1,7,3,13,9,0,5,12,2,4] [] [] t211166 = true := by
  decide +kernel
def t211165 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t211165_ok : checkTreeNode 11 72 14 [1,7,3,0,9,0,5,12,2,4] [13] [] t211165 = true := by
  decide +kernel
def t211164 : CertTree := (.branch false t221935 [(3,t221936)])
theorem t211164_ok : checkTreeNode 11 72 14 [1,7,3,0,9,12,5,13,2,4] [] [] t211164 = true := by
  dsimp only [t211164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221935_ok,t221936_ok]
  decide +kernel
def t211163 : CertTree := (.branch false t221933 [(7,t221934)])
theorem t211163_ok : checkTreeNode 11 72 14 [1,7,3,13,9,12,5,0,2,4] [] [] t211163 = true := by
  dsimp only [t211163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221933_ok,t221934_ok]
  decide +kernel
def t211162 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t211162_ok : checkTreeNode 11 72 14 [1,7,3,0,9,12,5,0,2,4] [13] [] t211162 = true := by
  decide +kernel
def t211161 : CertTree := (.conflictDup 2 4 7 9)
theorem t211161_ok : checkTreeNode 11 72 14 [1,7,3,12,9,0,5,13,2,4] [] [] t211161 = true := by
  decide +kernel
def t211160 : CertTree := (.conflictDup 1 4 4 6)
theorem t211160_ok : checkTreeNode 11 72 14 [1,7,3,12,9,13,5,0,2,4] [] [] t211160 = true := by
  decide +kernel
def t211159 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t211159_ok : checkTreeNode 11 72 14 [1,7,3,12,9,0,5,0,2,4] [13] [] t211159 = true := by
  decide +kernel
def t190354 : CertTree := (.conflictDup 4 6 6 10)
theorem t190354_ok : checkTreeNode 11 72 13 [1,0,5,3,12,11,10,7,2,4] [] [] t190354 = true := by
  decide +kernel
def t190353 : CertTree := (.conflictDup 0 2 7 10)
theorem t190353_ok : checkTreeNode 11 72 13 [1,12,5,3,0,11,10,7,2,4] [] [] t190353 = true := by
  decide +kernel
def t190352 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190352_ok : checkTreeNode 11 72 13 [1,0,5,3,0,11,10,7,2,4] [12] [] t190352 = true := by
  decide +kernel
def t190351 : CertTree := (.conflictDup 2 5 6 9)
theorem t190351_ok : checkTreeNode 11 72 13 [1,0,5,3,12,10,11,7,2,4] [] [] t190351 = true := by
  decide +kernel
def t190350 : CertTree := (.conflictDup 0 2 7 10)
theorem t190350_ok : checkTreeNode 11 72 13 [1,12,5,3,0,10,11,7,2,4] [] [] t190350 = true := by
  decide +kernel
def t190349 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190349_ok : checkTreeNode 11 72 13 [1,0,5,3,0,10,11,7,2,4] [12] [] t190349 = true := by
  decide +kernel
def t190348 : CertTree := (.conflictDup 4 6 6 9)
theorem t190348_ok : checkTreeNode 11 72 13 [1,0,5,3,11,10,12,7,2,4] [] [] t190348 = true := by
  decide +kernel
def t190347 : CertTree := (.conflictDup 0 2 7 10)
theorem t190347_ok : checkTreeNode 11 72 13 [1,12,5,3,11,10,0,7,2,4] [] [] t190347 = true := by
  decide +kernel
def t190346 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190346_ok : checkTreeNode 11 72 13 [1,0,5,3,11,10,0,7,2,4] [12] [] t190346 = true := by
  decide +kernel
def t190345 : CertTree := (.conflictDup 3 5 7 10)
theorem t190345_ok : checkTreeNode 11 72 13 [1,0,5,3,12,10,7,9,2,4] [] [] t190345 = true := by
  decide +kernel
def t190344 : CertTree := (.conflictDup 0 3 6 9)
theorem t190344_ok : checkTreeNode 11 72 13 [1,12,5,3,0,10,7,9,2,4] [] [] t190344 = true := by
  decide +kernel
def t190343 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190343_ok : checkTreeNode 11 72 13 [1,0,5,3,0,10,7,9,2,4] [12] [] t190343 = true := by
  decide +kernel
def t190342 : CertTree := (.branch false t211276 [(5,t211277),(7,t211278)])
theorem t190342_ok : checkTreeNode 11 72 13 [1,10,5,3,9,0,7,0,2,4] [] [] t190342 = true := by
  dsimp only [t190342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211276_ok,t211277_ok,t211278_ok]
  decide +kernel
def t190341 : CertTree := (.conflictDup 3 5 7 10)
theorem t190341_ok : checkTreeNode 11 72 13 [1,0,5,3,12,7,10,9,2,4] [] [] t190341 = true := by
  decide +kernel
def t190340 : CertTree := (.conflictDup 0 4 6 9)
theorem t190340_ok : checkTreeNode 11 72 13 [1,12,5,3,0,7,10,9,2,4] [] [] t190340 = true := by
  decide +kernel
def t190339 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190339_ok : checkTreeNode 11 72 13 [1,0,5,3,0,7,10,9,2,4] [12] [] t190339 = true := by
  decide +kernel
def t190338 : CertTree := (.advance 3 5 t211275)
theorem t190338_ok : checkTreeNode 11 72 13 [1,0,5,3,10,7,12,9,2,4] [] [] t190338 = true := by
  dsimp only [t190338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211275_ok]
  decide +kernel
def t190337 : CertTree := (.conflictDup 1 3 4 6)
theorem t190337_ok : checkTreeNode 11 72 13 [1,12,5,3,10,7,0,9,2,4] [] [] t190337 = true := by
  decide +kernel
def t190336 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190336_ok : checkTreeNode 11 72 13 [1,0,5,3,10,7,0,9,2,4] [12] [] t190336 = true := by
  decide +kernel
def t190335 : CertTree := (.conflictDup 3 6 6 9)
theorem t190335_ok : checkTreeNode 11 72 13 [1,0,5,3,7,12,9,11,2,4] [] [] t190335 = true := by
  decide +kernel
def t190334 : CertTree := (.conflictDup 1 3 7 10)
theorem t190334_ok : checkTreeNode 11 72 13 [1,12,5,3,7,0,9,11,2,4] [] [] t190334 = true := by
  decide +kernel
def t190333 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t190333_ok : checkTreeNode 11 72 13 [1,0,5,3,7,0,9,11,2,4] [12] [] t190333 = true := by
  decide +kernel
def t190332 : CertTree := (.conflictDup 4 6 7 10)
theorem t190332_ok : checkTreeNode 11 72 13 [1,0,5,3,7,11,9,12,2,4] [] [] t190332 = true := by
  decide +kernel
def t190331 : CertTree := (.conflictDup 1 4 5 7)
theorem t190331_ok : checkTreeNode 11 72 13 [1,12,5,3,7,11,9,0,2,4] [] [] t190331 = true := by
  decide +kernel
def t190330 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190330_ok : checkTreeNode 11 72 13 [1,0,5,3,7,11,9,0,2,4] [12] [] t190330 = true := by
  decide +kernel
def t190329 : CertTree := (.advance 7 9 t211274)
theorem t190329_ok : checkTreeNode 11 72 13 [1,0,5,3,7,9,12,11,2,4] [] [] t190329 = true := by
  dsimp only [t190329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211274_ok]
  decide +kernel
def t190328 : CertTree := (.conflictDup 1 3 7 10)
theorem t190328_ok : checkTreeNode 11 72 13 [1,12,5,3,7,9,0,11,2,4] [] [] t190328 = true := by
  decide +kernel
def t190327 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190327_ok : checkTreeNode 11 72 13 [1,0,5,3,7,9,0,11,2,4] [12] [] t190327 = true := by
  decide +kernel
def t190326 : CertTree := (.branch false t211272 [(1,t211273)])
theorem t190326_ok : checkTreeNode 11 72 13 [1,0,5,3,7,9,11,12,2,4] [] [] t190326 = true := by
  dsimp only [t190326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211272_ok,t211273_ok]
  decide +kernel
def t190325 : CertTree := (.conflictDup 1 4 5 7)
theorem t190325_ok : checkTreeNode 11 72 13 [1,12,5,3,7,9,11,0,2,4] [] [] t190325 = true := by
  decide +kernel
def t190324 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190324_ok : checkTreeNode 11 72 13 [1,0,5,3,7,9,11,0,2,4] [12] [] t190324 = true := by
  decide +kernel
def t190146 : CertTree := (.conflictDup 3 5 6 9)
theorem t190146_ok : checkTreeNode 11 72 13 [1,0,3,10,9,8,12,5,2,4] [] [] t190146 = true := by
  decide +kernel
def t190145 : CertTree := (.conflictDup 0 2 2 4)
theorem t190145_ok : checkTreeNode 11 72 13 [1,12,3,10,9,8,0,5,2,4] [] [] t190145 = true := by
  decide +kernel
def t190144 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190144_ok : checkTreeNode 11 72 13 [1,0,3,10,9,8,0,5,2,4] [12] [] t190144 = true := by
  decide +kernel
def t190143 : CertTree := (.branch false t211179 [(1,t211180),(6,t211181)])
theorem t190143_ok : checkTreeNode 11 72 13 [1,0,3,9,10,8,0,5,2,4] [] [] t190143 = true := by
  dsimp only [t190143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211179_ok,t211180_ok,t211181_ok]
  decide +kernel
def t190142 : CertTree := (.conflictDup 4 6 6 8)
theorem t190142_ok : checkTreeNode 11 72 13 [1,0,3,10,8,9,12,5,2,4] [] [] t190142 = true := by
  decide +kernel
def t190141 : CertTree := (.conflictDup 0 2 2 4)
theorem t190141_ok : checkTreeNode 11 72 13 [1,12,3,10,8,9,0,5,2,4] [] [] t190141 = true := by
  decide +kernel
def t190140 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190140_ok : checkTreeNode 11 72 13 [1,0,3,10,8,9,0,5,2,4] [12] [] t190140 = true := by
  decide +kernel
def t190139 : CertTree := (.branch false t211176 [(1,t211177),(6,t211178)])
theorem t190139_ok : checkTreeNode 11 72 13 [1,0,3,9,8,10,0,5,2,4] [] [] t190139 = true := by
  dsimp only [t190139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211176_ok,t211177_ok,t211178_ok]
  decide +kernel
def t190138 : CertTree := (.advance 0 3 t211175)
theorem t190138_ok : checkTreeNode 11 72 13 [1,9,3,8,7,0,5,0,2,4] [] [] t190138 = true := by
  dsimp only [t190138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211175_ok]
  decide +kernel
def t190137 : CertTree := (.branch false t211172 [(3,t211173),(7,t211174)])
theorem t190137_ok : checkTreeNode 11 72 13 [1,8,3,0,7,10,5,0,2,4] [] [] t190137 = true := by
  dsimp only [t190137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211172_ok,t211173_ok,t211174_ok]
  decide +kernel
def t190136 : CertTree := (.advance 2 4 t211171)
theorem t190136_ok : checkTreeNode 11 72 13 [1,8,3,10,7,0,5,0,2,4] [] [] t190136 = true := by
  dsimp only [t190136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211171_ok]
  decide +kernel
def t190135 : CertTree := (.conflictDup 5 7 7 9)
theorem t190135_ok : checkTreeNode 11 72 13 [1,7,3,0,0,9,5,12,2,4] [] [] t190135 = true := by
  decide +kernel
def t190134 : CertTree := (.branch false t211168 [(3,t211169),(7,t211170)])
theorem t190134_ok : checkTreeNode 11 72 13 [1,7,3,0,12,9,5,0,2,4] [] [] t190134 = true := by
  dsimp only [t190134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211168_ok,t211169_ok,t211170_ok]
  decide +kernel
def t190133 : CertTree := (.dual 2 [(1,p 0x9420294a)] [])
theorem t190133_ok : checkTreeNode 11 72 13 [1,7,3,12,0,9,5,0,2,4] [] [] t190133 = true := by
  decide +kernel
def t190132 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t190132_ok : checkTreeNode 11 72 13 [1,7,3,0,0,9,5,0,2,4] [12] [] t190132 = true := by
  decide +kernel
def t190131 : CertTree := (.branch false t211165 [(3,t211166),(5,t211167)])
theorem t190131_ok : checkTreeNode 11 72 13 [1,7,3,0,9,0,5,12,2,4] [] [] t190131 = true := by
  dsimp only [t190131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211165_ok,t211166_ok,t211167_ok]
  decide +kernel
def t190130 : CertTree := (.branch false t211162 [(3,t211163),(7,t211164)])
theorem t190130_ok : checkTreeNode 11 72 13 [1,7,3,0,9,12,5,0,2,4] [] [] t190130 = true := by
  dsimp only [t190130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211162_ok,t211163_ok,t211164_ok]
  decide +kernel
def t190129 : CertTree := (.branch false t211159 [(5,t211160),(7,t211161)])
theorem t190129_ok : checkTreeNode 11 72 13 [1,7,3,12,9,0,5,0,2,4] [] [] t190129 = true := by
  dsimp only [t190129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211159_ok,t211160_ok,t211161_ok]
  decide +kernel
def t190128 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t190128_ok : checkTreeNode 11 72 13 [1,7,3,0,9,0,5,0,2,4] [12] [] t190128 = true := by
  decide +kernel
def t160583 : CertTree := (.branch false t190352 [(1,t190353),(4,t190354)])
theorem t160583_ok : checkTreeNode 11 72 12 [1,0,5,3,0,11,10,7,2,4] [] [] t160583 = true := by
  dsimp only [t160583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190352_ok,t190353_ok,t190354_ok]
  decide +kernel
def t160582 : CertTree := (.conflictDup 2 5 6 9)
theorem t160582_ok : checkTreeNode 11 72 12 [1,0,5,3,11,0,10,7,2,4] [] [] t160582 = true := by
  decide +kernel
def t160581 : CertTree := (.conflictDup 1 4 6 9)
theorem t160581_ok : checkTreeNode 11 72 12 [1,11,5,3,0,0,10,7,2,4] [] [] t160581 = true := by
  decide +kernel
def t160580 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t160580_ok : checkTreeNode 11 72 12 [1,0,5,3,0,0,10,7,2,4] [11] [] t160580 = true := by
  decide +kernel
def t160579 : CertTree := (.branch false t190349 [(1,t190350),(4,t190351)])
theorem t160579_ok : checkTreeNode 11 72 12 [1,0,5,3,0,10,11,7,2,4] [] [] t160579 = true := by
  dsimp only [t160579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190349_ok,t190350_ok,t190351_ok]
  decide +kernel
def t160578 : CertTree := (.branch false t190346 [(1,t190347),(6,t190348)])
theorem t160578_ok : checkTreeNode 11 72 12 [1,0,5,3,11,10,0,7,2,4] [] [] t160578 = true := by
  dsimp only [t160578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190346_ok,t190347_ok,t190348_ok]
  decide +kernel
def t160577 : CertTree := (.dual 2 [(1,p 0x20e7162948)] [])
theorem t160577_ok : checkTreeNode 11 72 12 [1,11,5,3,0,10,0,7,2,4] [] [] t160577 = true := by
  decide +kernel
def t160576 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t160576_ok : checkTreeNode 11 72 12 [1,0,5,3,0,10,0,7,2,4] [11] [] t160576 = true := by
  decide +kernel
def t160575 : CertTree := (.branch false t190343 [(1,t190344),(4,t190345)])
theorem t160575_ok : checkTreeNode 11 72 12 [1,0,5,3,0,10,7,9,2,4] [] [] t160575 = true := by
  dsimp only [t160575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190343_ok,t190344_ok,t190345_ok]
  decide +kernel
def t160574 : CertTree := (.conflictDup 3 5 7 9)
theorem t160574_ok : checkTreeNode 11 72 12 [1,0,5,3,10,9,7,11,2,4] [] [] t160574 = true := by
  decide +kernel
def t160573 : CertTree := (.conflictDup 1 3 5 7)
theorem t160573_ok : checkTreeNode 11 72 12 [1,11,5,3,10,9,7,0,2,4] [] [] t160573 = true := by
  decide +kernel
def t160572 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160572_ok : checkTreeNode 11 72 12 [1,0,5,3,10,9,7,0,2,4] [11] [] t160572 = true := by
  decide +kernel
def t160571 : CertTree := (.advance 3 5 t190342)
theorem t160571_ok : checkTreeNode 11 72 12 [1,10,5,3,9,0,7,0,2,4] [] [] t160571 = true := by
  dsimp only [t160571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190342_ok]
  decide +kernel
def t160570 : CertTree := (.conflictDup 1 4 7 10)
theorem t160570_ok : checkTreeNode 11 72 12 [1,9,5,3,0,0,7,11,2,4] [] [] t160570 = true := by
  decide +kernel
def t160569 : CertTree := (.conflictDup 0 4 5 7)
theorem t160569_ok : checkTreeNode 11 72 12 [1,9,5,3,0,11,7,0,2,4] [] [] t160569 = true := by
  decide +kernel
def t160568 : CertTree := (.conflictDup 1 3 3 5)
theorem t160568_ok : checkTreeNode 11 72 12 [1,9,5,3,11,0,7,0,2,4] [] [] t160568 = true := by
  decide +kernel
def t160567 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t160567_ok : checkTreeNode 11 72 12 [1,9,5,3,0,0,7,0,2,4] [11] [] t160567 = true := by
  decide +kernel
def t160566 : CertTree := (.branch false t190339 [(1,t190340),(4,t190341)])
theorem t160566_ok : checkTreeNode 11 72 12 [1,0,5,3,0,7,10,9,2,4] [] [] t160566 = true := by
  dsimp only [t160566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190339_ok,t190340_ok,t190341_ok]
  decide +kernel
def t160565 : CertTree := (.branch false t190336 [(1,t190337),(6,t190338)])
theorem t160565_ok : checkTreeNode 11 72 12 [1,0,5,3,10,7,0,9,2,4] [] [] t160565 = true := by
  dsimp only [t160565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190336_ok,t190337_ok,t190338_ok]
  decide +kernel
def t160564 : CertTree := (.conflictDup 4 6 7 10)
theorem t160564_ok : checkTreeNode 11 72 12 [1,0,5,3,10,7,9,11,2,4] [] [] t160564 = true := by
  decide +kernel
def t160563 : CertTree := (.conflictDup 1 3 5 7)
theorem t160563_ok : checkTreeNode 11 72 12 [1,11,5,3,10,7,9,0,2,4] [] [] t160563 = true := by
  decide +kernel
def t160562 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160562_ok : checkTreeNode 11 72 12 [1,0,5,3,10,7,9,0,2,4] [11] [] t160562 = true := by
  decide +kernel
def t160561 : CertTree := (.conflictDup 1 4 7 10)
theorem t160561_ok : checkTreeNode 11 72 12 [1,9,5,3,0,7,0,11,2,4] [] [] t160561 = true := by
  decide +kernel
def t160560 : CertTree := (.conflictDup 0 4 5 7)
theorem t160560_ok : checkTreeNode 11 72 12 [1,9,5,3,0,7,11,0,2,4] [] [] t160560 = true := by
  decide +kernel
def t160559 : CertTree := (.conflictDup 0 4 4 6)
theorem t160559_ok : checkTreeNode 11 72 12 [1,9,5,3,11,7,0,0,2,4] [] [] t160559 = true := by
  decide +kernel
def t160558 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t160558_ok : checkTreeNode 11 72 12 [1,9,5,3,0,7,0,0,2,4] [11] [] t160558 = true := by
  decide +kernel
def t160557 : CertTree := (.branch false t190333 [(1,t190334),(5,t190335)])
theorem t160557_ok : checkTreeNode 11 72 12 [1,0,5,3,7,0,9,11,2,4] [] [] t160557 = true := by
  dsimp only [t160557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190333_ok,t190334_ok,t190335_ok]
  decide +kernel
def t160556 : CertTree := (.branch false t190330 [(1,t190331),(7,t190332)])
theorem t160556_ok : checkTreeNode 11 72 12 [1,0,5,3,7,11,9,0,2,4] [] [] t160556 = true := by
  dsimp only [t160556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190330_ok,t190331_ok,t190332_ok]
  decide +kernel
def t160555 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t160555_ok : checkTreeNode 11 72 12 [1,11,5,3,7,0,9,0,2,4] [] [] t160555 = true := by
  decide +kernel
def t160554 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t160554_ok : checkTreeNode 11 72 12 [1,0,5,3,7,0,9,0,2,4] [11] [] t160554 = true := by
  decide +kernel
def t160553 : CertTree := (.branch false t190327 [(1,t190328),(6,t190329)])
theorem t160553_ok : checkTreeNode 11 72 12 [1,0,5,3,7,9,0,11,2,4] [] [] t160553 = true := by
  dsimp only [t160553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190327_ok,t190328_ok,t190329_ok]
  decide +kernel
def t160552 : CertTree := (.branch false t190324 [(1,t190325),(7,t190326)])
theorem t160552_ok : checkTreeNode 11 72 12 [1,0,5,3,7,9,11,0,2,4] [] [] t160552 = true := by
  dsimp only [t160552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190324_ok,t190325_ok,t190326_ok]
  decide +kernel
def t160551 : CertTree := (.conflictDup 1 3 4 6)
theorem t160551_ok : checkTreeNode 11 72 12 [1,11,5,3,7,9,0,0,2,4] [] [] t160551 = true := by
  decide +kernel
def t160550 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t160550_ok : checkTreeNode 11 72 12 [1,0,5,3,7,9,0,0,2,4] [11] [] t160550 = true := by
  decide +kernel
def t160352 : CertTree := (.branch false t190144 [(1,t190145),(6,t190146)])
theorem t160352_ok : checkTreeNode 11 72 12 [1,0,3,10,9,8,0,5,2,4] [] [] t160352 = true := by
  dsimp only [t160352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190144_ok,t190145_ok,t190146_ok]
  decide +kernel
def t160351 : CertTree := (.advance 2 4 t190143)
theorem t160351_ok : checkTreeNode 11 72 12 [1,0,3,9,10,8,0,5,2,4] [] [] t160351 = true := by
  dsimp only [t160351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190143_ok]
  decide +kernel
def t160350 : CertTree := (.branch false t190140 [(1,t190141),(6,t190142)])
theorem t160350_ok : checkTreeNode 11 72 12 [1,0,3,10,8,9,0,5,2,4] [] [] t160350 = true := by
  dsimp only [t160350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190140_ok,t190141_ok,t190142_ok]
  decide +kernel
def t160349 : CertTree := (.advance 2 4 t190139)
theorem t160349_ok : checkTreeNode 11 72 12 [1,0,3,9,8,10,0,5,2,4] [] [] t160349 = true := by
  dsimp only [t160349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190139_ok]
  decide +kernel
def t160348 : CertTree := (.advance 1 3 t190138)
theorem t160348_ok : checkTreeNode 11 72 12 [1,9,3,8,7,0,5,0,2,4] [] [] t160348 = true := by
  dsimp only [t160348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190138_ok]
  decide +kernel
def t160347 : CertTree := (.advance 0 3 t190137)
theorem t160347_ok : checkTreeNode 11 72 12 [1,8,3,0,7,10,5,0,2,4] [] [] t160347 = true := by
  dsimp only [t160347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190137_ok]
  decide +kernel
def t160346 : CertTree := (.advance 0 3 t190136)
theorem t160346_ok : checkTreeNode 11 72 12 [1,8,3,10,7,0,5,0,2,4] [] [] t160346 = true := by
  dsimp only [t160346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190136_ok]
  decide +kernel
def t160345 : CertTree := (.conflictDup 4 6 7 10)
theorem t160345_ok : checkTreeNode 11 72 12 [1,0,3,7,9,8,5,11,2,4] [] [] t160345 = true := by
  decide +kernel
def t160344 : CertTree := (.conflictDup 0 4 4 7)
theorem t160344_ok : checkTreeNode 11 72 12 [1,11,3,7,9,8,5,0,2,4] [] [] t160344 = true := by
  decide +kernel
def t160343 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160343_ok : checkTreeNode 11 72 12 [1,0,3,7,9,8,5,0,2,4] [11] [] t160343 = true := by
  decide +kernel
def t160342 : CertTree := (.conflictDup 4 6 7 10)
theorem t160342_ok : checkTreeNode 11 72 12 [1,0,3,7,8,9,5,11,2,4] [] [] t160342 = true := by
  decide +kernel
def t160341 : CertTree := (.conflictDup 1 3 5 7)
theorem t160341_ok : checkTreeNode 11 72 12 [1,11,3,7,8,9,5,0,2,4] [] [] t160341 = true := by
  decide +kernel
def t160340 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160340_ok : checkTreeNode 11 72 12 [1,0,3,7,8,9,5,0,2,4] [11] [] t160340 = true := by
  decide +kernel
def t160339 : CertTree := (.branch false t190132 [(3,t190133),(4,t190134),(7,t190135)])
theorem t160339_ok : checkTreeNode 11 72 12 [1,7,3,0,0,9,5,0,2,4] [] [] t160339 = true := by
  dsimp only [t160339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190132_ok,t190133_ok,t190134_ok,t190135_ok]
  decide +kernel
def t160338 : CertTree := (.branch false t190128 [(3,t190129),(5,t190130),(7,t190131)])
theorem t160338_ok : checkTreeNode 11 72 12 [1,7,3,0,9,0,5,0,2,4] [] [] t160338 = true := by
  dsimp only [t160338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190128_ok,t190129_ok,t190130_ok,t190131_ok]
  decide +kernel
def t124282 : CertTree := (.branch false t160580 [(1,t160581),(4,t160582),(5,t160583)])
theorem t124282_ok : checkTreeNode 11 72 11 [1,0,5,3,0,0,10,7,2,4] [] [] t124282 = true := by
  dsimp only [t124282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160580_ok,t160581_ok,t160582_ok,t160583_ok]
  decide +kernel
def t124281 : CertTree := (.branch false t160576 [(1,t160577),(4,t160578),(6,t160579)])
theorem t124281_ok : checkTreeNode 11 72 11 [1,0,5,3,0,10,0,7,2,4] [] [] t124281 = true := by
  dsimp only [t124281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160576_ok,t160577_ok,t160578_ok,t160579_ok]
  decide +kernel
def t124280 : CertTree := (.conflictDup 3 5 7 10)
theorem t124280_ok : checkTreeNode 11 72 11 [1,0,5,3,10,0,0,7,2,4] [] [] t124280 = true := by
  decide +kernel
def t124279 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t124279_ok : checkTreeNode 11 72 11 [1,10,5,3,0,0,0,7,2,4] [] [] t124279 = true := by
  decide +kernel
def t124278 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t124278_ok : checkTreeNode 11 72 11 [1,0,5,3,0,0,0,7,2,4] [10] [] t124278 = true := by
  decide +kernel
def t124277 : CertTree := (.advance 7 9 t160575)
theorem t124277_ok : checkTreeNode 11 72 11 [1,0,5,3,0,10,7,9,2,4] [] [] t124277 = true := by
  dsimp only [t124277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160575_ok]
  decide +kernel
def t124276 : CertTree := (.conflictDup 2 5 6 9)
theorem t124276_ok : checkTreeNode 11 72 11 [1,0,5,3,10,0,7,9,2,4] [] [] t124276 = true := by
  decide +kernel
def t124275 : CertTree := (.conflictDup 1 3 7 10)
theorem t124275_ok : checkTreeNode 11 72 11 [1,10,5,3,0,0,7,9,2,4] [] [] t124275 = true := by
  decide +kernel
def t124274 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t124274_ok : checkTreeNode 11 72 11 [1,0,5,3,0,0,7,9,2,4] [10] [] t124274 = true := by
  decide +kernel
def t124273 : CertTree := (.conflictDup 5 7 7 10)
theorem t124273_ok : checkTreeNode 11 72 11 [1,0,5,3,0,9,7,10,2,4] [] [] t124273 = true := by
  decide +kernel
def t124272 : CertTree := (.branch false t160572 [(1,t160573),(7,t160574)])
theorem t124272_ok : checkTreeNode 11 72 11 [1,0,5,3,10,9,7,0,2,4] [] [] t124272 = true := by
  dsimp only [t124272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160572_ok,t160573_ok,t160574_ok]
  decide +kernel
def t124271 : CertTree := (.conflictDup 0 3 5 7)
theorem t124271_ok : checkTreeNode 11 72 11 [1,10,5,3,0,9,7,0,2,4] [] [] t124271 = true := by
  decide +kernel
def t124270 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124270_ok : checkTreeNode 11 72 11 [1,0,5,3,0,9,7,0,2,4] [10] [] t124270 = true := by
  decide +kernel
def t124269 : CertTree := (.conflictDup 3 5 7 9)
theorem t124269_ok : checkTreeNode 11 72 11 [1,0,5,3,9,0,7,10,2,4] [] [] t124269 = true := by
  decide +kernel
def t124268 : CertTree := (.conflictDup 2 5 5 7)
theorem t124268_ok : checkTreeNode 11 72 11 [1,0,5,3,9,10,7,0,2,4] [] [] t124268 = true := by
  decide +kernel
def t124267 : CertTree := (.advance 0 2 t160571)
theorem t124267_ok : checkTreeNode 11 72 11 [1,10,5,3,9,0,7,0,2,4] [] [] t124267 = true := by
  dsimp only [t124267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160571_ok]
  decide +kernel
def t124266 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124266_ok : checkTreeNode 11 72 11 [1,0,5,3,9,0,7,0,2,4] [10] [] t124266 = true := by
  decide +kernel
def t124265 : CertTree := (.branch false t160567 [(4,t160568),(5,t160569),(7,t160570)])
theorem t124265_ok : checkTreeNode 11 72 11 [1,9,5,3,0,0,7,0,2,4] [] [] t124265 = true := by
  dsimp only [t124265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160567_ok,t160568_ok,t160569_ok,t160570_ok]
  decide +kernel
def t124264 : CertTree := (.advance 7 9 t160566)
theorem t124264_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,10,9,2,4] [] [] t124264 = true := by
  dsimp only [t124264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160566_ok]
  decide +kernel
def t124263 : CertTree := (.advance 7 9 t160565)
theorem t124263_ok : checkTreeNode 11 72 11 [1,0,5,3,10,7,0,9,2,4] [] [] t124263 = true := by
  dsimp only [t124263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160565_ok]
  decide +kernel
def t124262 : CertTree := (.conflictDup 1 3 7 10)
theorem t124262_ok : checkTreeNode 11 72 11 [1,10,5,3,0,7,0,9,2,4] [] [] t124262 = true := by
  decide +kernel
def t124261 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124261_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,0,9,2,4] [10] [] t124261 = true := by
  decide +kernel
def t124260 : CertTree := (.conflictDup 5 7 7 10)
theorem t124260_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,9,10,2,4] [] [] t124260 = true := by
  decide +kernel
def t124259 : CertTree := (.branch false t160562 [(1,t160563),(7,t160564)])
theorem t124259_ok : checkTreeNode 11 72 11 [1,0,5,3,10,7,9,0,2,4] [] [] t124259 = true := by
  dsimp only [t124259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160562_ok,t160563_ok,t160564_ok]
  decide +kernel
def t124258 : CertTree := (.conflictDup 0 3 5 7)
theorem t124258_ok : checkTreeNode 11 72 11 [1,10,5,3,0,7,9,0,2,4] [] [] t124258 = true := by
  decide +kernel
def t124257 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124257_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,9,0,2,4] [10] [] t124257 = true := by
  decide +kernel
def t124256 : CertTree := (.conflictDup 4 6 7 10)
theorem t124256_ok : checkTreeNode 11 72 11 [1,0,5,3,9,7,0,10,2,4] [] [] t124256 = true := by
  decide +kernel
def t124255 : CertTree := (.conflictDup 2 5 5 7)
theorem t124255_ok : checkTreeNode 11 72 11 [1,0,5,3,9,7,10,0,2,4] [] [] t124255 = true := by
  decide +kernel
def t124254 : CertTree := (.conflictDup 0 3 4 6)
theorem t124254_ok : checkTreeNode 11 72 11 [1,10,5,3,9,7,0,0,2,4] [] [] t124254 = true := by
  decide +kernel
def t124253 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t124253_ok : checkTreeNode 11 72 11 [1,0,5,3,9,7,0,0,2,4] [10] [] t124253 = true := by
  decide +kernel
def t124252 : CertTree := (.branch false t160558 [(4,t160559),(6,t160560),(7,t160561)])
theorem t124252_ok : checkTreeNode 11 72 11 [1,9,5,3,0,7,0,0,2,4] [] [] t124252 = true := by
  dsimp only [t124252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160558_ok,t160559_ok,t160560_ok,t160561_ok]
  decide +kernel
def t124251 : CertTree := (.branch false t160554 [(1,t160555),(5,t160556),(7,t160557)])
theorem t124251_ok : checkTreeNode 11 72 11 [1,0,5,3,7,0,9,0,2,4] [] [] t124251 = true := by
  dsimp only [t124251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160554_ok,t160555_ok,t160556_ok,t160557_ok]
  decide +kernel
def t124250 : CertTree := (.branch false t160550 [(1,t160551),(6,t160552),(7,t160553)])
theorem t124250_ok : checkTreeNode 11 72 11 [1,0,5,3,7,9,0,0,2,4] [] [] t124250 = true := by
  dsimp only [t124250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160550_ok,t160551_ok,t160552_ok,t160553_ok]
  decide +kernel
def t124066 : CertTree := (.conflictDup 4 6 6 9)
theorem t124066_ok : checkTreeNode 11 72 11 [1,0,3,0,9,8,10,5,2,4] [] [] t124066 = true := by
  decide +kernel
def t124065 : CertTree := (.advance 7 10 t160352)
theorem t124065_ok : checkTreeNode 11 72 11 [1,0,3,10,9,8,0,5,2,4] [] [] t124065 = true := by
  dsimp only [t124065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160352_ok]
  decide +kernel
def t124064 : CertTree := (.conflictDup 0 2 7 10)
theorem t124064_ok : checkTreeNode 11 72 11 [1,10,3,0,9,8,0,5,2,4] [] [] t124064 = true := by
  decide +kernel
def t124063 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124063_ok : checkTreeNode 11 72 11 [1,0,3,0,9,8,0,5,2,4] [10] [] t124063 = true := by
  decide +kernel
def t124062 : CertTree := (.dual 4 [(1,p 0x1a294814a30e1882)] [])
theorem t124062_ok : checkTreeNode 11 72 11 [1,0,3,9,0,8,10,5,2,4] [] [] t124062 = true := by
  decide +kernel
def t124061 : CertTree := (.advance 7 10 t160351)
theorem t124061_ok : checkTreeNode 11 72 11 [1,0,3,9,10,8,0,5,2,4] [] [] t124061 = true := by
  dsimp only [t124061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160351_ok]
  decide +kernel
def t124060 : CertTree := (.conflictDup 0 2 7 10)
theorem t124060_ok : checkTreeNode 11 72 11 [1,10,3,9,0,8,0,5,2,4] [] [] t124060 = true := by
  decide +kernel
def t124059 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124059_ok : checkTreeNode 11 72 11 [1,0,3,9,0,8,0,5,2,4] [10] [] t124059 = true := by
  decide +kernel
def t124058 : CertTree := (.conflictDup 4 6 6 9)
theorem t124058_ok : checkTreeNode 11 72 11 [1,0,3,0,8,9,10,5,2,4] [] [] t124058 = true := by
  decide +kernel
def t124057 : CertTree := (.advance 7 10 t160350)
theorem t124057_ok : checkTreeNode 11 72 11 [1,0,3,10,8,9,0,5,2,4] [] [] t124057 = true := by
  dsimp only [t124057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160350_ok]
  decide +kernel
def t124056 : CertTree := (.conflictDup 0 2 7 10)
theorem t124056_ok : checkTreeNode 11 72 11 [1,10,3,0,8,9,0,5,2,4] [] [] t124056 = true := by
  decide +kernel
def t124055 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124055_ok : checkTreeNode 11 72 11 [1,0,3,0,8,9,0,5,2,4] [10] [] t124055 = true := by
  decide +kernel
def t124054 : CertTree := (.conflictDup 3 5 6 9)
theorem t124054_ok : checkTreeNode 11 72 11 [1,0,3,9,8,0,10,5,2,4] [] [] t124054 = true := by
  decide +kernel
def t124053 : CertTree := (.advance 7 10 t160349)
theorem t124053_ok : checkTreeNode 11 72 11 [1,0,3,9,8,10,0,5,2,4] [] [] t124053 = true := by
  dsimp only [t124053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160349_ok]
  decide +kernel
def t124052 : CertTree := (.conflictDup 0 2 7 10)
theorem t124052_ok : checkTreeNode 11 72 11 [1,10,3,9,8,0,0,5,2,4] [] [] t124052 = true := by
  decide +kernel
def t124051 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t124051_ok : checkTreeNode 11 72 11 [1,0,3,9,8,0,0,5,2,4] [10] [] t124051 = true := by
  decide +kernel
def t124050 : CertTree := (.conflictDup 4 6 7 10)
theorem t124050_ok : checkTreeNode 11 72 11 [1,0,3,8,9,7,5,10,2,4] [] [] t124050 = true := by
  decide +kernel
def t124049 : CertTree := (.conflictDup 1 4 4 7)
theorem t124049_ok : checkTreeNode 11 72 11 [1,10,3,8,9,7,5,0,2,4] [] [] t124049 = true := by
  decide +kernel
def t124048 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124048_ok : checkTreeNode 11 72 11 [1,0,3,8,9,7,5,0,2,4] [10] [] t124048 = true := by
  decide +kernel
def t124047 : CertTree := (.conflictDup 3 5 7 10)
theorem t124047_ok : checkTreeNode 11 72 11 [1,0,3,9,7,8,5,10,2,4] [] [] t124047 = true := by
  decide +kernel
def t124046 : CertTree := (.conflictDup 1 3 5 7)
theorem t124046_ok : checkTreeNode 11 72 11 [1,10,3,9,7,8,5,0,2,4] [] [] t124046 = true := by
  decide +kernel
def t124045 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124045_ok : checkTreeNode 11 72 11 [1,0,3,9,7,8,5,0,2,4] [10] [] t124045 = true := by
  decide +kernel
def t124044 : CertTree := (.conflictDup 4 6 7 10)
theorem t124044_ok : checkTreeNode 11 72 11 [1,0,3,8,7,9,5,10,2,4] [] [] t124044 = true := by
  decide +kernel
def t124043 : CertTree := (.conflictDup 0 3 5 7)
theorem t124043_ok : checkTreeNode 11 72 11 [1,10,3,8,7,9,5,0,2,4] [] [] t124043 = true := by
  decide +kernel
def t124042 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124042_ok : checkTreeNode 11 72 11 [1,0,3,8,7,9,5,0,2,4] [10] [] t124042 = true := by
  decide +kernel
def t124041 : CertTree := (.advance 2 4 t160348)
theorem t124041_ok : checkTreeNode 11 72 11 [1,9,3,8,7,0,5,0,2,4] [] [] t124041 = true := by
  dsimp only [t124041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160348_ok]
  decide +kernel
def t124040 : CertTree := (.conflictDup 0 3 7 9)
theorem t124040_ok : checkTreeNode 11 72 11 [1,8,3,0,7,0,5,10,2,4] [] [] t124040 = true := by
  decide +kernel
def t124039 : CertTree := (.advance 1 3 t160347)
theorem t124039_ok : checkTreeNode 11 72 11 [1,8,3,0,7,10,5,0,2,4] [] [] t124039 = true := by
  dsimp only [t124039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160347_ok]
  decide +kernel
def t124038 : CertTree := (.advance 1 3 t160346)
theorem t124038_ok : checkTreeNode 11 72 11 [1,8,3,10,7,0,5,0,2,4] [] [] t124038 = true := by
  dsimp only [t124038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160346_ok]
  decide +kernel
def t124037 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t124037_ok : checkTreeNode 11 72 11 [1,8,3,0,7,0,5,0,2,4] [10] [] t124037 = true := by
  decide +kernel
def t124036 : CertTree := (.branch false t160343 [(1,t160344),(7,t160345)])
theorem t124036_ok : checkTreeNode 11 72 11 [1,0,3,7,9,8,5,0,2,4] [] [] t124036 = true := by
  dsimp only [t124036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160343_ok,t160344_ok,t160345_ok]
  decide +kernel
def t124035 : CertTree := (.branch false t160340 [(1,t160341),(7,t160342)])
theorem t124035_ok : checkTreeNode 11 72 11 [1,0,3,7,8,9,5,0,2,4] [] [] t124035 = true := by
  dsimp only [t124035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160340_ok,t160341_ok,t160342_ok]
  decide +kernel
def t124034 : CertTree := (.advance 0 3 t160339)
theorem t124034_ok : checkTreeNode 11 72 11 [1,7,3,0,0,9,5,0,2,4] [] [] t124034 = true := by
  dsimp only [t124034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160339_ok]
  decide +kernel
def t124033 : CertTree := (.advance 0 3 t160338)
theorem t124033_ok : checkTreeNode 11 72 11 [1,7,3,0,9,0,5,0,2,4] [] [] t124033 = true := by
  dsimp only [t124033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160338_ok]
  decide +kernel
def t85412 : CertTree := (.branch false t124278 [(1,t124279),(4,t124280),(5,t124281),(6,t124282)])
theorem t85412_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,0,7,2,4] [] [] t85412 = true := by
  dsimp only [t85412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124278_ok,t124279_ok,t124280_ok,t124281_ok,t124282_ok]
  decide +kernel
def t85411 : CertTree := (.branch false t124274 [(1,t124275),(4,t124276),(5,t124277)])
theorem t85411_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,7,9,2,4] [] [] t85411 = true := by
  dsimp only [t85411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124274_ok,t124275_ok,t124276_ok,t124277_ok]
  decide +kernel
def t85410 : CertTree := (.branch false t124270 [(1,t124271),(4,t124272),(7,t124273)])
theorem t85410_ok : checkTreeNode 11 72 10 [1,0,5,3,0,9,7,0,2,4] [] [] t85410 = true := by
  dsimp only [t85410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124270_ok,t124271_ok,t124272_ok,t124273_ok]
  decide +kernel
def t85409 : CertTree := (.branch false t124266 [(1,t124267),(5,t124268),(7,t124269)])
theorem t85409_ok : checkTreeNode 11 72 10 [1,0,5,3,9,0,7,0,2,4] [] [] t85409 = true := by
  dsimp only [t85409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124266_ok,t124267_ok,t124268_ok,t124269_ok]
  decide +kernel
def t85408 : CertTree := (.advance 0 2 t124265)
theorem t85408_ok : checkTreeNode 11 72 10 [1,9,5,3,0,0,7,0,2,4] [] [] t85408 = true := by
  dsimp only [t85408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124265_ok]
  decide +kernel
def t85407 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t85407_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,7,0,2,4] [9] [] t85407 = true := by
  decide +kernel
def t85406 : CertTree := (.branch false t124261 [(1,t124262),(4,t124263),(6,t124264)])
theorem t85406_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,0,9,2,4] [] [] t85406 = true := by
  dsimp only [t85406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124261_ok,t124262_ok,t124263_ok,t124264_ok]
  decide +kernel
def t85405 : CertTree := (.branch false t124257 [(1,t124258),(4,t124259),(7,t124260)])
theorem t85405_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,9,0,2,4] [] [] t85405 = true := by
  dsimp only [t85405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124257_ok,t124258_ok,t124259_ok,t124260_ok]
  decide +kernel
def t85404 : CertTree := (.branch false t124253 [(1,t124254),(6,t124255),(7,t124256)])
theorem t85404_ok : checkTreeNode 11 72 10 [1,0,5,3,9,7,0,0,2,4] [] [] t85404 = true := by
  dsimp only [t85404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124253_ok,t124254_ok,t124255_ok,t124256_ok]
  decide +kernel
def t85403 : CertTree := (.advance 0 2 t124252)
theorem t85403_ok : checkTreeNode 11 72 10 [1,9,5,3,0,7,0,0,2,4] [] [] t85403 = true := by
  dsimp only [t85403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124252_ok]
  decide +kernel
def t85402 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85402_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,0,0,2,4] [9] [] t85402 = true := by
  decide +kernel
def t85401 : CertTree := (.conflictDup 2 5 7 10)
theorem t85401_ok : checkTreeNode 11 72 10 [1,0,5,3,7,0,0,9,2,4] [] [] t85401 = true := by
  decide +kernel
def t85400 : CertTree := (.advance 3 5 t124251)
theorem t85400_ok : checkTreeNode 11 72 10 [1,0,5,3,7,0,9,0,2,4] [] [] t85400 = true := by
  dsimp only [t85400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124251_ok]
  decide +kernel
def t85399 : CertTree := (.advance 3 5 t124250)
theorem t85399_ok : checkTreeNode 11 72 10 [1,0,5,3,7,9,0,0,2,4] [] [] t85399 = true := by
  dsimp only [t85399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124250_ok]
  decide +kernel
def t85398 : CertTree := (.conflictDup 0 2 3 5)
theorem t85398_ok : checkTreeNode 11 72 10 [1,9,5,3,7,0,0,0,2,4] [] [] t85398 = true := by
  decide +kernel
def t85397 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t85397_ok : checkTreeNode 11 72 10 [1,0,5,3,7,0,0,0,2,4] [9] [] t85397 = true := by
  decide +kernel
def t85240 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t85240_ok : checkTreeNode 11 72 10 [1,0,3,0,0,8,9,5,2,4] [] [] t85240 = true := by
  decide +kernel
def t85239 : CertTree := (.branch false t124063 [(1,t124064),(3,t124065),(6,t124066)])
theorem t85239_ok : checkTreeNode 11 72 10 [1,0,3,0,9,8,0,5,2,4] [] [] t85239 = true := by
  dsimp only [t85239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124063_ok,t124064_ok,t124065_ok,t124066_ok]
  decide +kernel
def t85238 : CertTree := (.branch false t124059 [(1,t124060),(4,t124061),(6,t124062)])
theorem t85238_ok : checkTreeNode 11 72 10 [1,0,3,9,0,8,0,5,2,4] [] [] t85238 = true := by
  dsimp only [t85238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124059_ok,t124060_ok,t124061_ok,t124062_ok]
  decide +kernel
def t85237 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t85237_ok : checkTreeNode 11 72 10 [1,9,3,0,0,8,0,5,2,4] [] [] t85237 = true := by
  decide +kernel
def t85236 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t85236_ok : checkTreeNode 11 72 10 [1,0,3,0,0,8,0,5,2,4] [9] [] t85236 = true := by
  decide +kernel
def t85235 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t85235_ok : checkTreeNode 11 72 10 [1,0,3,0,8,0,9,5,2,4] [] [] t85235 = true := by
  decide +kernel
def t85234 : CertTree := (.branch false t124055 [(1,t124056),(3,t124057),(6,t124058)])
theorem t85234_ok : checkTreeNode 11 72 10 [1,0,3,0,8,9,0,5,2,4] [] [] t85234 = true := by
  dsimp only [t85234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124055_ok,t124056_ok,t124057_ok,t124058_ok]
  decide +kernel
def t85233 : CertTree := (.branch false t124051 [(1,t124052),(5,t124053),(6,t124054)])
theorem t85233_ok : checkTreeNode 11 72 10 [1,0,3,9,8,0,0,5,2,4] [] [] t85233 = true := by
  dsimp only [t85233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124051_ok,t124052_ok,t124053_ok,t124054_ok]
  decide +kernel
def t85232 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t85232_ok : checkTreeNode 11 72 10 [1,9,3,0,8,0,0,5,2,4] [] [] t85232 = true := by
  decide +kernel
def t85231 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85231_ok : checkTreeNode 11 72 10 [1,0,3,0,8,0,0,5,2,4] [9] [] t85231 = true := by
  decide +kernel
def t85230 : CertTree := (.conflictDup 4 6 7 10)
theorem t85230_ok : checkTreeNode 11 72 10 [1,0,3,0,8,7,5,9,2,4] [] [] t85230 = true := by
  decide +kernel
def t85229 : CertTree := (.conflictDup 2 4 5 7)
theorem t85229_ok : checkTreeNode 11 72 10 [1,0,3,9,8,7,5,0,2,4] [] [] t85229 = true := by
  decide +kernel
def t85228 : CertTree := (.conflictDup 1 3 5 7)
theorem t85228_ok : checkTreeNode 11 72 10 [1,9,3,0,8,7,5,0,2,4] [] [] t85228 = true := by
  decide +kernel
def t85227 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85227_ok : checkTreeNode 11 72 10 [1,0,3,0,8,7,5,0,2,4] [9] [] t85227 = true := by
  decide +kernel
def t85226 : CertTree := (.conflictDup 2 4 7 9)
theorem t85226_ok : checkTreeNode 11 72 10 [1,0,3,8,0,7,5,9,2,4] [] [] t85226 = true := by
  decide +kernel
def t85225 : CertTree := (.branch false t124048 [(1,t124049),(7,t124050)])
theorem t85225_ok : checkTreeNode 11 72 10 [1,0,3,8,9,7,5,0,2,4] [] [] t85225 = true := by
  dsimp only [t85225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124048_ok,t124049_ok,t124050_ok]
  decide +kernel
def t85224 : CertTree := (.conflictDup 1 3 5 7)
theorem t85224_ok : checkTreeNode 11 72 10 [1,9,3,8,0,7,5,0,2,4] [] [] t85224 = true := by
  decide +kernel
def t85223 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85223_ok : checkTreeNode 11 72 10 [1,0,3,8,0,7,5,0,2,4] [9] [] t85223 = true := by
  decide +kernel
def t85222 : CertTree := (.conflictDup 4 6 7 10)
theorem t85222_ok : checkTreeNode 11 72 10 [1,0,3,0,7,8,5,9,2,4] [] [] t85222 = true := by
  decide +kernel
def t85221 : CertTree := (.branch false t124045 [(1,t124046),(7,t124047)])
theorem t85221_ok : checkTreeNode 11 72 10 [1,0,3,9,7,8,5,0,2,4] [] [] t85221 = true := by
  dsimp only [t85221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124045_ok,t124046_ok,t124047_ok]
  decide +kernel
def t85220 : CertTree := (.conflictDup 0 3 5 7)
theorem t85220_ok : checkTreeNode 11 72 10 [1,9,3,0,7,8,5,0,2,4] [] [] t85220 = true := by
  decide +kernel
def t85219 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85219_ok : checkTreeNode 11 72 10 [1,0,3,0,7,8,5,0,2,4] [9] [] t85219 = true := by
  decide +kernel
def t85218 : CertTree := (.conflictDup 3 5 7 10)
theorem t85218_ok : checkTreeNode 11 72 10 [1,0,3,8,7,0,5,9,2,4] [] [] t85218 = true := by
  decide +kernel
def t85217 : CertTree := (.branch false t124042 [(1,t124043),(7,t124044)])
theorem t85217_ok : checkTreeNode 11 72 10 [1,0,3,8,7,9,5,0,2,4] [] [] t85217 = true := by
  dsimp only [t85217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124042_ok,t124043_ok,t124044_ok]
  decide +kernel
def t85216 : CertTree := (.advance 0 2 t124041)
theorem t85216_ok : checkTreeNode 11 72 10 [1,9,3,8,7,0,5,0,2,4] [] [] t85216 = true := by
  dsimp only [t85216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124041_ok]
  decide +kernel
def t85215 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85215_ok : checkTreeNode 11 72 10 [1,0,3,8,7,0,5,0,2,4] [9] [] t85215 = true := by
  decide +kernel
def t85214 : CertTree := (.branch false t124037 [(3,t124038),(5,t124039),(7,t124040)])
theorem t85214_ok : checkTreeNode 11 72 10 [1,8,3,0,7,0,5,0,2,4] [] [] t85214 = true := by
  dsimp only [t85214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124037_ok,t124038_ok,t124039_ok,t124040_ok]
  decide +kernel
def t85213 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t85213_ok : checkTreeNode 11 72 10 [1,0,3,7,0,8,5,9,2,4] [] [] t85213 = true := by
  decide +kernel
def t85212 : CertTree := (.advance 2 4 t124036)
theorem t85212_ok : checkTreeNode 11 72 10 [1,0,3,7,9,8,5,0,2,4] [] [] t85212 = true := by
  dsimp only [t85212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124036_ok]
  decide +kernel
def t85211 : CertTree := (.conflictDup 0 3 5 7)
theorem t85211_ok : checkTreeNode 11 72 10 [1,9,3,7,0,8,5,0,2,4] [] [] t85211 = true := by
  decide +kernel
def t85210 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85210_ok : checkTreeNode 11 72 10 [1,0,3,7,0,8,5,0,2,4] [9] [] t85210 = true := by
  decide +kernel
def t85209 : CertTree := (.conflictDup 3 5 7 10)
theorem t85209_ok : checkTreeNode 11 72 10 [1,0,3,7,8,0,5,9,2,4] [] [] t85209 = true := by
  decide +kernel
def t85208 : CertTree := (.advance 2 4 t124035)
theorem t85208_ok : checkTreeNode 11 72 10 [1,0,3,7,8,9,5,0,2,4] [] [] t85208 = true := by
  dsimp only [t85208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124035_ok]
  decide +kernel
def t85207 : CertTree := (.conflictDup 0 2 2 4)
theorem t85207_ok : checkTreeNode 11 72 10 [1,9,3,7,8,0,5,0,2,4] [] [] t85207 = true := by
  decide +kernel
def t85206 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85206_ok : checkTreeNode 11 72 10 [1,0,3,7,8,0,5,0,2,4] [9] [] t85206 = true := by
  decide +kernel
def t85205 : CertTree := (.conflictDup 0 3 7 9)
theorem t85205_ok : checkTreeNode 11 72 10 [1,7,3,0,0,0,5,9,2,4] [] [] t85205 = true := by
  decide +kernel
def t85204 : CertTree := (.advance 1 3 t124034)
theorem t85204_ok : checkTreeNode 11 72 10 [1,7,3,0,0,9,5,0,2,4] [] [] t85204 = true := by
  dsimp only [t85204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124034_ok]
  decide +kernel
def t85203 : CertTree := (.advance 1 3 t124033)
theorem t85203_ok : checkTreeNode 11 72 10 [1,7,3,0,9,0,5,0,2,4] [] [] t85203 = true := by
  dsimp only [t85203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124033_ok]
  decide +kernel
def t85202 : CertTree := (.dual 5 [(1,p 0xa92838f2c52902946),(2,p 0x1a294a),(1,p 0x318c)] [])
theorem t85202_ok : checkTreeNode 11 72 10 [1,7,3,9,0,0,5,0,2,4] [] [] t85202 = true := by
  decide +kernel
def t85201 : CertTree := (.dual 9 [(1,p 0x54a41c89e58841842082102),(2,p 0x84207962108)] [])
theorem t85201_ok : checkTreeNode 11 72 10 [1,7,3,0,0,0,5,0,2,4] [9] [] t85201 = true := by
  decide +kernel
def t51127 : CertTree := (.advance 7 9 t85412)
theorem t51127_ok : checkTreeNode 11 72 9 [1,0,5,3,0,0,0,7,2,4] [] [] t51127 = true := by
  dsimp only [t51127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85412_ok]
  decide +kernel
def t51126 : CertTree := (.branch false t85407 [(1,t85408),(4,t85409),(5,t85410),(7,t85411)])
theorem t51126_ok : checkTreeNode 11 72 9 [1,0,5,3,0,0,7,0,2,4] [] [] t51126 = true := by
  dsimp only [t51126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85407_ok,t85408_ok,t85409_ok,t85410_ok,t85411_ok]
  decide +kernel
def t51125 : CertTree := (.branch false t85402 [(1,t85403),(4,t85404),(6,t85405),(7,t85406)])
theorem t51125_ok : checkTreeNode 11 72 9 [1,0,5,3,0,7,0,0,2,4] [] [] t51125 = true := by
  dsimp only [t51125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85402_ok,t85403_ok,t85404_ok,t85405_ok,t85406_ok]
  decide +kernel
def t51124 : CertTree := (.branch false t85397 [(1,t85398),(5,t85399),(6,t85400),(7,t85401)])
theorem t51124_ok : checkTreeNode 11 72 9 [1,0,5,3,7,0,0,0,2,4] [] [] t51124 = true := by
  dsimp only [t51124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85397_ok,t85398_ok,t85399_ok,t85400_ok,t85401_ok]
  decide +kernel
def t50970 : CertTree := (.dual 4 [(1,p 0xf34b14830e1882)] [])
theorem t50970_ok : checkTreeNode 11 72 9 [1,0,3,0,0,0,8,5,2,4] [] [] t50970 = true := by
  decide +kernel
def t50969 : CertTree := (.branch false t85236 [(1,t85237),(3,t85238),(4,t85239),(6,t85240)])
theorem t50969_ok : checkTreeNode 11 72 9 [1,0,3,0,0,8,0,5,2,4] [] [] t50969 = true := by
  dsimp only [t50969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85236_ok,t85237_ok,t85238_ok,t85239_ok,t85240_ok]
  decide +kernel
def t50968 : CertTree := (.branch false t85231 [(1,t85232),(3,t85233),(5,t85234),(6,t85235)])
theorem t50968_ok : checkTreeNode 11 72 9 [1,0,3,0,8,0,0,5,2,4] [] [] t50968 = true := by
  dsimp only [t50968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85231_ok,t85232_ok,t85233_ok,t85234_ok,t85235_ok]
  decide +kernel
def t50967 : CertTree := (.conflictDup 2 4 7 10)
theorem t50967_ok : checkTreeNode 11 72 9 [1,0,3,8,0,0,0,5,2,4] [] [] t50967 = true := by
  decide +kernel
def t50966 : CertTree := (.conflictDup 1 3 7 10)
theorem t50966_ok : checkTreeNode 11 72 9 [1,8,3,0,0,0,0,5,2,4] [] [] t50966 = true := by
  decide +kernel
def t50965 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t50965_ok : checkTreeNode 11 72 9 [1,0,3,0,0,0,0,5,2,4] [8] [] t50965 = true := by
  decide +kernel
def t50964 : CertTree := (.dual 10 [(1,p 0x3cd1483122082),(1,p 0x3cb10830e1882)] [])
theorem t50964_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,5,8,2,4] [] [] t50964 = true := by
  decide +kernel
def t50963 : CertTree := (.branch false t85227 [(1,t85228),(3,t85229),(7,t85230)])
theorem t50963_ok : checkTreeNode 11 72 9 [1,0,3,0,8,7,5,0,2,4] [] [] t50963 = true := by
  dsimp only [t50963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85227_ok,t85228_ok,t85229_ok,t85230_ok]
  decide +kernel
def t50962 : CertTree := (.branch false t85223 [(1,t85224),(4,t85225),(7,t85226)])
theorem t50962_ok : checkTreeNode 11 72 9 [1,0,3,8,0,7,5,0,2,4] [] [] t50962 = true := by
  dsimp only [t50962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85223_ok,t85224_ok,t85225_ok,t85226_ok]
  decide +kernel
def t50961 : CertTree := (.conflictDup 0 3 5 7)
theorem t50961_ok : checkTreeNode 11 72 9 [1,8,3,0,0,7,5,0,2,4] [] [] t50961 = true := by
  decide +kernel
def t50960 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t50960_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,5,0,2,4] [8] [] t50960 = true := by
  decide +kernel
def t50959 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t50959_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,5,8,2,4] [] [] t50959 = true := by
  decide +kernel
def t50958 : CertTree := (.branch false t85219 [(1,t85220),(3,t85221),(7,t85222)])
theorem t50958_ok : checkTreeNode 11 72 9 [1,0,3,0,7,8,5,0,2,4] [] [] t50958 = true := by
  dsimp only [t50958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85219_ok,t85220_ok,t85221_ok,t85222_ok]
  decide +kernel
def t50957 : CertTree := (.branch false t85215 [(1,t85216),(5,t85217),(7,t85218)])
theorem t50957_ok : checkTreeNode 11 72 9 [1,0,3,8,7,0,5,0,2,4] [] [] t50957 = true := by
  dsimp only [t50957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85215_ok,t85216_ok,t85217_ok,t85218_ok]
  decide +kernel
def t50956 : CertTree := (.advance 0 2 t85214)
theorem t50956_ok : checkTreeNode 11 72 9 [1,8,3,0,7,0,5,0,2,4] [] [] t50956 = true := by
  dsimp only [t50956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85214_ok]
  decide +kernel
def t50955 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t50955_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,5,0,2,4] [8] [] t50955 = true := by
  decide +kernel
def t50954 : CertTree := (.conflictDup 2 4 7 9)
theorem t50954_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,5,8,2,4] [] [] t50954 = true := by
  decide +kernel
def t50953 : CertTree := (.branch false t85210 [(1,t85211),(4,t85212),(7,t85213)])
theorem t50953_ok : checkTreeNode 11 72 9 [1,0,3,7,0,8,5,0,2,4] [] [] t50953 = true := by
  dsimp only [t50953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85210_ok,t85211_ok,t85212_ok,t85213_ok]
  decide +kernel
def t50952 : CertTree := (.branch false t85206 [(1,t85207),(5,t85208),(7,t85209)])
theorem t50952_ok : checkTreeNode 11 72 9 [1,0,3,7,8,0,5,0,2,4] [] [] t50952 = true := by
  dsimp only [t50952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85206_ok,t85207_ok,t85208_ok,t85209_ok]
  decide +kernel
def t50951 : CertTree := (.dual 10000 [(909,p 0xa94838f2c52902946),(909,p 0x1525071e294a),(6364,p 0x1a294a)] [])
theorem t50951_ok : checkTreeNode 11 72 9 [1,8,3,7,0,0,5,0,2,4] [] [] t50951 = true := by
  decide +kernel
def t50950 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t50950_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,5,0,2,4] [8] [] t50950 = true := by
  decide +kernel
def t50949 : CertTree := (.branch false t85201 [(3,t85202),(4,t85203),(5,t85204),(7,t85205)])
theorem t50949_ok : checkTreeNode 11 72 9 [1,7,3,0,0,0,5,0,2,4] [] [] t50949 = true := by
  dsimp only [t50949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85201_ok,t85202_ok,t85203_ok,t85204_ok,t85205_ok]
  decide +kernel
def t26212 : CertTree := (.advance 2 4 t51127)
theorem t26212_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,0,7,2,4] [] [] t26212 = true := by
  dsimp only [t26212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51127_ok]
  decide +kernel
def t26211 : CertTree := (.advance 2 4 t51126)
theorem t26211_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,7,0,2,4] [] [] t26211 = true := by
  dsimp only [t26211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51126_ok]
  decide +kernel
def t26210 : CertTree := (.advance 2 4 t51125)
theorem t26210_ok : checkTreeNode 11 72 8 [1,0,5,3,0,7,0,0,2,4] [] [] t26210 = true := by
  dsimp only [t26210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51125_ok]
  decide +kernel
def t26209 : CertTree := (.advance 2 4 t51124)
theorem t26209_ok : checkTreeNode 11 72 8 [1,0,5,3,7,0,0,0,2,4] [] [] t26209 = true := by
  dsimp only [t26209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51124_ok]
  decide +kernel
def t26208 : CertTree := (.conflictDup 0 2 2 4)
theorem t26208_ok : checkTreeNode 11 72 8 [1,7,5,3,0,0,0,0,2,4] [] [] t26208 = true := by
  decide +kernel
def t26207 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t26207_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,0,0,2,4] [7] [] t26207 = true := by
  decide +kernel
def t26128 : CertTree := (.branch false t50965 [(1,t50966),(3,t50967),(4,t50968),(5,t50969),(6,t50970)])
theorem t26128_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,0,5,2,4] [] [] t26128 = true := by
  dsimp only [t26128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50965_ok,t50966_ok,t50967_ok,t50968_ok,t50969_ok,t50970_ok]
  decide +kernel
def t26127 : CertTree := (.dual 40 [(1,p 0x1544b1483122082),(1,p 0x153cb1483122082),(1,p 0x153cb14830e1882),(6,p 0xf34b14830e1882)] [])
theorem t26127_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,5,7,2,4] [] [] t26127 = true := by
  decide +kernel
def t26126 : CertTree := (.branch false t50960 [(1,t50961),(3,t50962),(4,t50963),(7,t50964)])
theorem t26126_ok : checkTreeNode 11 72 8 [1,0,3,0,0,7,5,0,2,4] [] [] t26126 = true := by
  dsimp only [t26126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50960_ok,t50961_ok,t50962_ok,t50963_ok,t50964_ok]
  decide +kernel
def t26125 : CertTree := (.branch false t50955 [(1,t50956),(3,t50957),(5,t50958),(7,t50959)])
theorem t26125_ok : checkTreeNode 11 72 8 [1,0,3,0,7,0,5,0,2,4] [] [] t26125 = true := by
  dsimp only [t26125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50955_ok,t50956_ok,t50957_ok,t50958_ok,t50959_ok]
  decide +kernel
def t26124 : CertTree := (.branch false t50950 [(1,t50951),(4,t50952),(5,t50953),(7,t50954)])
theorem t26124_ok : checkTreeNode 11 72 8 [1,0,3,7,0,0,5,0,2,4] [] [] t26124 = true := by
  dsimp only [t26124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50950_ok,t50951_ok,t50952_ok,t50953_ok,t50954_ok]
  decide +kernel
def t26123 : CertTree := (.advance 0 2 t50949)
theorem t26123_ok : checkTreeNode 11 72 8 [1,7,3,0,0,0,5,0,2,4] [] [] t26123 = true := by
  dsimp only [t26123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50949_ok]
  decide +kernel
def t26122 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t26122_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,5,0,2,4] [7] [] t26122 = true := by
  decide +kernel
def t10724 : CertTree := (.branch false t26207 [(1,t26208),(4,t26209),(5,t26210),(6,t26211),(7,t26212)])
theorem t10724_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,0,0,2,4] [] [] t10724 = true := by
  dsimp only [t10724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26207_ok,t26208_ok,t26209_ok,t26210_ok,t26211_ok,t26212_ok]
  decide +kernel
def t10644 : CertTree := (.advance 7 9 t26128)
theorem t10644_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,0,5,2,4] [] [] t10644 = true := by
  dsimp only [t10644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26128_ok]
  decide +kernel
def t10643 : CertTree := (.branch false t26122 [(1,t26123),(3,t26124),(4,t26125),(5,t26126),(7,t26127)])
theorem t10643_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,5,0,2,4] [] [] t10643 = true := by
  dsimp only [t10643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26122_ok,t26123_ok,t26124_ok,t26125_ok,t26126_ok,t26127_ok]
  decide +kernel
def t3392 : CertTree := (.advance 8 10 t10724)
theorem t3392_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,0,0,2,4] [] [] t3392 = true := by
  dsimp only [t3392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10724_ok]
  decide +kernel
def t3391 : CertTree := (.conflictDup 0 2 8 10)
theorem t3391_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,0,0,2,4] [] [] t3391 = true := by
  decide +kernel
def t3390 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t3390_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,0,2,4] [5] [] t3390 = true := by
  decide +kernel
def t3353 : CertTree := (.advance 8 10 t10644)
theorem t3353_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,5,2,4] [] [] t3353 = true := by
  dsimp only [t3353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10644_ok]
  decide +kernel
def t3352 : CertTree := (.advance 8 10 t10643)
theorem t3352_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,5,0,2,4] [] [] t3352 = true := by
  dsimp only [t3352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10643_ok]
  decide +kernel
end Pure11L72
