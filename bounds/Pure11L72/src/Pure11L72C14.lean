import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t103523 : CertTree := (.conflictDup 0 2 6 8)
theorem t103523_ok : checkTreeNode 11 72 10 [5,7,1,0,2,0,3,9,6,4] [] [] t103523 = true := by
  decide +kernel
def t103522 : CertTree := (.conflictDup 0 2 5 7)
theorem t103522_ok : checkTreeNode 11 72 10 [5,7,1,0,2,9,3,0,6,4] [] [] t103522 = true := by
  decide +kernel
def t103521 : CertTree := (.conflictDup 2 4 8 10)
theorem t103521_ok : checkTreeNode 11 72 10 [5,7,1,9,2,0,3,0,6,4] [] [] t103521 = true := by
  decide +kernel
def t103520 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t103520_ok : checkTreeNode 11 72 10 [5,7,1,0,2,0,3,0,6,4] [9] [] t103520 = true := by
  decide +kernel
def t103519 : CertTree := (.dual 10002 [(1111,p 0x44831458a41852082102),(556,p 0x22418a2c420c2104)] [])
theorem t103519_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,3,9,8,5] [] [] t103519 = true := by
  decide +kernel
def t103518 : CertTree := (.conflictDup 0 3 4 6)
theorem t103518_ok : checkTreeNode 11 72 10 [4,6,1,0,2,9,3,0,8,5] [] [] t103518 = true := by
  decide +kernel
def t103517 : CertTree := (.conflictDup 0 3 3 5)
theorem t103517_ok : checkTreeNode 11 72 10 [4,6,1,9,2,0,3,0,8,5] [] [] t103517 = true := by
  decide +kernel
def t103516 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t103516_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,3,0,8,5] [9] [] t103516 = true := by
  decide +kernel
def t64361 : CertTree := (.branch false t103520 [(3,t103521),(5,t103522),(7,t103523)])
theorem t64361_ok : checkTreeNode 11 72 9 [5,7,1,0,2,0,3,0,6,4] [] [] t64361 = true := by
  dsimp only [t64361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103520_ok,t103521_ok,t103522_ok,t103523_ok]
  decide +kernel
def t64360 : CertTree := (.conflictDup 0 3 8 10)
theorem t64360_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,3,0,8,4] [] [] t64360 = true := by
  decide +kernel
def t64359 : CertTree := (.conflictDup 0 2 6 8)
theorem t64359_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,3,8,0,4] [] [] t64359 = true := by
  decide +kernel
def t64358 : CertTree := (.conflictDup 0 2 5 7)
theorem t64358_ok : checkTreeNode 11 72 9 [5,6,1,0,2,8,3,0,0,4] [] [] t64358 = true := by
  decide +kernel
def t64357 : CertTree := (.conflictDup 0 2 2 5)
theorem t64357_ok : checkTreeNode 11 72 9 [5,6,1,8,2,0,3,0,0,4] [] [] t64357 = true := by
  decide +kernel
def t64356 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64356_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,3,0,0,4] [8] [] t64356 = true := by
  decide +kernel
def t64355 : CertTree := (.branch false t103516 [(3,t103517),(5,t103518),(7,t103519)])
theorem t64355_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,3,0,8,5] [] [] t64355 = true := by
  dsimp only [t64355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103516_ok,t103517_ok,t103518_ok,t103519_ok]
  decide +kernel
def t64354 : CertTree := (.conflictDup 0 3 6 8)
theorem t64354_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,3,8,0,5] [] [] t64354 = true := by
  decide +kernel
def t64353 : CertTree := (.conflictDup 0 3 5 7)
theorem t64353_ok : checkTreeNode 11 72 9 [4,6,1,0,2,8,3,0,0,5] [] [] t64353 = true := by
  decide +kernel
def t64352 : CertTree := (.conflictDup 0 2 3 5)
theorem t64352_ok : checkTreeNode 11 72 9 [4,6,1,8,2,0,3,0,0,5] [] [] t64352 = true := by
  decide +kernel
def t64351 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64351_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,3,0,0,5] [8] [] t64351 = true := by
  decide +kernel
def t33376 : CertTree := (.conflictDup 6 8 8 10)
theorem t33376_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,7,3,6,4] [] [] t33376 = true := by
  decide +kernel
def t33375 : CertTree := (.conflictDup 4 6 7 9)
theorem t33375_ok : checkTreeNode 11 72 8 [5,0,1,0,2,7,0,3,6,4] [] [] t33375 = true := by
  decide +kernel
def t33374 : CertTree := (.conflictDup 2 5 8 10)
theorem t33374_ok : checkTreeNode 11 72 8 [5,0,1,7,2,0,0,3,6,4] [] [] t33374 = true := by
  decide +kernel
def t33373 : CertTree := (.conflictDup 0 3 7 10)
theorem t33373_ok : checkTreeNode 11 72 8 [5,7,1,0,2,0,0,3,6,4] [] [] t33373 = true := by
  decide +kernel
def t33372 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33372_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,0,3,6,4] [7] [] t33372 = true := by
  decide +kernel
def t33371 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33371_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,7,3,6,5] [] [] t33371 = true := by
  decide +kernel
def t33370 : CertTree := (.conflictDup 4 6 7 9)
theorem t33370_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,0,3,6,5] [] [] t33370 = true := by
  decide +kernel
def t33369 : CertTree := (.conflictDup 3 5 7 9)
theorem t33369_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,0,3,6,5] [] [] t33369 = true := by
  decide +kernel
def t33368 : CertTree := (.conflictDup 0 2 8 10)
theorem t33368_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,0,3,6,5] [] [] t33368 = true := by
  decide +kernel
def t33367 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33367_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,0,3,6,5] [7] [] t33367 = true := by
  decide +kernel
def t33366 : CertTree := (.conflictDup 6 8 8 10)
theorem t33366_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,3,7,6,4] [] [] t33366 = true := by
  decide +kernel
def t33365 : CertTree := (.conflictDup 5 7 8 10)
theorem t33365_ok : checkTreeNode 11 72 8 [5,0,1,0,2,7,3,0,6,4] [] [] t33365 = true := by
  decide +kernel
def t33364 : CertTree := (.conflictDup 2 5 8 10)
theorem t33364_ok : checkTreeNode 11 72 8 [5,0,1,7,2,0,3,0,6,4] [] [] t33364 = true := by
  decide +kernel
def t33363 : CertTree := (.advance 1 3 t64361)
theorem t33363_ok : checkTreeNode 11 72 8 [5,7,1,0,2,0,3,0,6,4] [] [] t33363 = true := by
  dsimp only [t33363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64361_ok]
  decide +kernel
def t33362 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33362_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,3,0,6,4] [7] [] t33362 = true := by
  decide +kernel
def t33361 : CertTree := (.branch false t64356 [(3,t64357),(5,t64358),(7,t64359),(8,t64360)])
theorem t33361_ok : checkTreeNode 11 72 8 [5,6,1,0,2,0,3,0,0,4] [] [] t33361 = true := by
  dsimp only [t33361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64356_ok,t64357_ok,t64358_ok,t64359_ok,t64360_ok]
  decide +kernel
def t33360 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33360_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,3,7,6,5] [] [] t33360 = true := by
  decide +kernel
def t33359 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33359_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,3,0,6,5] [] [] t33359 = true := by
  decide +kernel
def t33358 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33358_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,3,0,6,5] [] [] t33358 = true := by
  decide +kernel
def t33357 : CertTree := (.conflictDup 0 2 8 10)
theorem t33357_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,3,0,6,5] [] [] t33357 = true := by
  decide +kernel
def t33356 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33356_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,3,0,6,5] [7] [] t33356 = true := by
  decide +kernel
def t33355 : CertTree := (.branch false t64351 [(3,t64352),(5,t64353),(7,t64354),(8,t64355)])
theorem t33355_ok : checkTreeNode 11 72 8 [4,6,1,0,2,0,3,0,0,5] [] [] t33355 = true := by
  dsimp only [t33355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64351_ok,t64352_ok,t64353_ok,t64354_ok,t64355_ok]
  decide +kernel
def t14463 : CertTree := (.branch false t33372 [(1,t33373),(3,t33374),(5,t33375),(6,t33376)])
theorem t14463_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,3,6,4] [] [] t14463 = true := by
  dsimp only [t14463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33372_ok,t33373_ok,t33374_ok,t33375_ok,t33376_ok]
  decide +kernel
def t14462 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14462_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,6,3,0,4] [] [] t14462 = true := by
  decide +kernel
def t14461 : CertTree := (.dual 10000 [(909,p 0xa94941528e612728d18831a2882),(455,p 0x5494a01884),(454,p 0x94a41884)] [])
theorem t14461_ok : checkTreeNode 11 72 7 [5,0,1,0,2,6,0,3,0,4] [] [] t14461 = true := by
  decide +kernel
def t14460 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t14460_ok : checkTreeNode 11 72 7 [5,0,1,6,2,0,0,3,0,4] [] [] t14460 = true := by
  decide +kernel
def t14459 : CertTree := (.dual 9999 [(882,p 0xa94941544831468c41852082902),(294,p 0x2a525044d18c5162906),(1177,p 0x5494a089a318a)] [])
theorem t14459_ok : checkTreeNode 11 72 7 [5,6,1,0,2,0,0,3,0,4] [] [] t14459 = true := by
  decide +kernel
def t14458 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14458_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,3,0,4] [6] [] t14458 = true := by
  decide +kernel
def t14457 : CertTree := (.branch false t33367 [(1,t33368),(3,t33369),(5,t33370),(6,t33371)])
theorem t14457_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,3,6,5] [] [] t14457 = true := by
  dsimp only [t14457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33367_ok,t33368_ok,t33369_ok,t33370_ok,t33371_ok]
  decide +kernel
def t14456 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14456_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,6,3,0,5] [] [] t14456 = true := by
  decide +kernel
def t14455 : CertTree := (.dual 10001 [(909,p 0xa94941528e612728d18831a2882),(455,p 0x1525280e1882)] [])
theorem t14455_ok : checkTreeNode 11 72 7 [4,0,1,0,2,6,0,3,0,5] [] [] t14455 = true := by
  decide +kernel
def t14454 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t14454_ok : checkTreeNode 11 72 7 [4,0,1,6,2,0,0,3,0,5] [] [] t14454 = true := by
  decide +kernel
def t14453 : CertTree := (.dual 9999 [(882,p 0xa94941544831468c41852082902),(294,p 0x2a525044d18c5162906),(1177,p 0x5494a089a318a)] [])
theorem t14453_ok : checkTreeNode 11 72 7 [4,6,1,0,2,0,0,3,0,5] [] [] t14453 = true := by
  decide +kernel
def t14452 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14452_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,3,0,5] [6] [] t14452 = true := by
  decide +kernel
def t14451 : CertTree := (.branch false t33362 [(1,t33363),(3,t33364),(5,t33365),(7,t33366)])
theorem t14451_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,3,0,6,4] [] [] t14451 = true := by
  dsimp only [t14451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33362_ok,t33363_ok,t33364_ok,t33365_ok,t33366_ok]
  decide +kernel
def t14450 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14450_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,3,6,0,4] [] [] t14450 = true := by
  decide +kernel
def t14449 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14449_ok : checkTreeNode 11 72 7 [5,0,1,0,2,6,3,0,0,4] [] [] t14449 = true := by
  decide +kernel
def t14448 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14448_ok : checkTreeNode 11 72 7 [5,0,1,6,2,0,3,0,0,4] [] [] t14448 = true := by
  decide +kernel
def t14447 : CertTree := (.advance 1 3 t33361)
theorem t14447_ok : checkTreeNode 11 72 7 [5,6,1,0,2,0,3,0,0,4] [] [] t14447 = true := by
  dsimp only [t14447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33361_ok]
  decide +kernel
def t14446 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14446_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,3,0,0,4] [6] [] t14446 = true := by
  decide +kernel
def t14445 : CertTree := (.branch false t33356 [(1,t33357),(3,t33358),(5,t33359),(7,t33360)])
theorem t14445_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,3,0,6,5] [] [] t14445 = true := by
  dsimp only [t14445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33356_ok,t33357_ok,t33358_ok,t33359_ok,t33360_ok]
  decide +kernel
def t14444 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14444_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,3,6,0,5] [] [] t14444 = true := by
  decide +kernel
def t14443 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14443_ok : checkTreeNode 11 72 7 [4,0,1,0,2,6,3,0,0,5] [] [] t14443 = true := by
  decide +kernel
def t14442 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14442_ok : checkTreeNode 11 72 7 [4,0,1,6,2,0,3,0,0,5] [] [] t14442 = true := by
  decide +kernel
def t14441 : CertTree := (.advance 1 3 t33355)
theorem t14441_ok : checkTreeNode 11 72 7 [4,6,1,0,2,0,3,0,0,5] [] [] t14441 = true := by
  dsimp only [t14441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33355_ok]
  decide +kernel
def t14440 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14440_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,3,0,0,5] [6] [] t14440 = true := by
  decide +kernel
def t4772 : CertTree := (.dual 10004 [(556,p 0x55528c51a31062cb),(555,p 0x4cf18c51629061c7),(278,p 0x44d18c51629061c7),(278,p 0x3cd18c51629061c7),(277,p 0x79a318a1c7)] [])
theorem t4772_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,3,5,4] [] [] t4772 = true := by
  decide +kernel
def t4771 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a29062c7),(295,p 0x15292814939120c51629061c7),(294,p 0x54a4a02908145),(1176,p 0x143)] [])
theorem t4771_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,5,3,0,4] [] [] t4771 = true := by
  decide +kernel
def t4770 : CertTree := (.dual 9999 [(714,p 0x1529282a51cc28e522310634d),(715,p 0x2a4a50143),(714,p 0x4a52143),(1428,p 0x143),(2858,p 0x3)] [])
theorem t4770_ok : checkTreeNode 11 72 6 [0,0,1,0,2,5,0,3,0,4] [] [] t4770 = true := by
  decide +kernel
def t4769 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t4769_ok : checkTreeNode 11 72 6 [0,0,1,5,2,0,0,3,0,4] [] [] t4769 = true := by
  decide +kernel
def t4768 : CertTree := (.dual 10000 [(333,p 0x1529282a890628d18830c410b),(667,p 0x1529282a890628d14830a4109),(1000,p 0x2a525044d18c5084207),(333,p 0xc6305),(2000,p 0x3)] [])
theorem t4768_ok : checkTreeNode 11 72 6 [0,5,1,0,2,0,0,3,0,4] [] [] t4768 = true := by
  decide +kernel
def t4767 : CertTree := (.branch false t14458 [(1,t14459),(3,t14460),(5,t14461),(6,t14462),(8,t14463)])
theorem t4767_ok : checkTreeNode 11 72 6 [5,0,1,0,2,0,0,3,0,4] [] [] t4767 = true := by
  dsimp only [t4767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14458_ok,t14459_ok,t14460_ok,t14461_ok,t14462_ok,t14463_ok]
  decide +kernel
def t4766 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t4766_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,3,0,4] [5] [] t4766 = true := by
  decide +kernel
def t4765 : CertTree := (.branch false t14452 [(1,t14453),(3,t14454),(5,t14455),(6,t14456),(8,t14457)])
theorem t4765_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,3,0,5] [] [] t4765 = true := by
  dsimp only [t4765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14452_ok,t14453_ok,t14454_ok,t14455_ok,t14456_ok,t14457_ok]
  decide +kernel
def t4764 : CertTree := (.dual 10000 [(789,p 0x2a529229482a992628d1883162882),(264,p 0x2a529229482678c628b14830e1882),(263,p 0x2a529229482268c628b14830e1882),(131,p 0x54a524529044d18c50e1882),(264,p 0x54a52452903cd18c50e1882)] [])
theorem t4764_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,3,5,0] [] [] t4764 = true := by
  decide +kernel
def t4763 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4763_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,5,3,0,0] [] [] t4763 = true := by
  decide +kernel
def t4762 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728f1c831a3082),(476,p 0x1525290e1082),(1429,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4762_ok : checkTreeNode 11 72 6 [4,0,1,0,2,5,0,3,0,0] [] [] t4762 = true := by
  decide +kernel
def t4761 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t4761_ok : checkTreeNode 11 72 6 [4,0,1,5,2,0,0,3,0,0] [] [] t4761 = true := by
  decide +kernel
def t4760 : CertTree := (.dual 16 [(1,p 0x2aa94941544831468c41852082902),(1,p 0xaaa525044d18c5162106),(3,p 0x2a99294113463142108),(6,p 0x5294)] [])
theorem t4760_ok : checkTreeNode 11 72 6 [4,5,1,0,2,0,0,3,0,0] [] [] t4760 = true := by
  decide +kernel
def t4759 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t4759_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,3,0,0] [5] [] t4759 = true := by
  decide +kernel
def t4758 : CertTree := (.dual 9998 [(476,p 0xa94839528c51e390634b),(476,p 0xa94838f1cc51629062c7),(238,p 0xa94838f1cc51629061c7),(953,p 0x1c3)] [])
theorem t4758_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,3,0,5,4] [] [] t4758 = true := by
  decide +kernel
def t4757 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a29062c7),(295,p 0x15292814939120c51629061c7),(294,p 0x54a4a02908145),(1176,p 0x143)] [])
theorem t4757_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,3,5,0,4] [] [] t4757 = true := by
  decide +kernel
def t4756 : CertTree := (.dual 10006 [(313,p 0x1554a41c520c29051e39062cb),(312,p 0x1554a41c520c21051e31062cb),(313,p 0x1554a41c520c21051e31062c7),(937,p 0x5252143),(5000,p 0x3)] [])
theorem t4756_ok : checkTreeNode 11 72 6 [0,0,1,0,2,5,3,0,0,4] [] [] t4756 = true := by
  decide +kernel
def t4755 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731031862cb),(2,p 0xaaa520e4473143188249),(2,p 0x1529081e318a1c7),(1,p 0xa4a4318c145),(9,p 0x3)] [])
theorem t4755_ok : checkTreeNode 11 72 6 [0,0,1,5,2,0,3,0,0,4] [] [] t4755 = true := by
  decide +kernel
def t4754 : CertTree := (.dual 9999 [(714,p 0x1554a41ca90628f18830a410b),(357,p 0x1554a41c890628b14830a4107),(2143,p 0x129483),(3215,p 0x3)] [])
theorem t4754_ok : checkTreeNode 11 72 6 [0,5,1,0,2,0,3,0,0,4] [] [] t4754 = true := by
  decide +kernel
def t4753 : CertTree := (.branch false t14446 [(1,t14447),(3,t14448),(5,t14449),(7,t14450),(8,t14451)])
theorem t4753_ok : checkTreeNode 11 72 6 [5,0,1,0,2,0,3,0,0,4] [] [] t4753 = true := by
  dsimp only [t4753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14446_ok,t14447_ok,t14448_ok,t14449_ok,t14450_ok,t14451_ok]
  decide +kernel
def t4752 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t4752_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,3,0,0,4] [5] [] t4752 = true := by
  decide +kernel
def t4751 : CertTree := (.branch false t14440 [(1,t14441),(3,t14442),(5,t14443),(7,t14444),(8,t14445)])
theorem t4751_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,3,0,0,5] [] [] t4751 = true := by
  dsimp only [t4751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14440_ok,t14441_ok,t14442_ok,t14443_ok,t14444_ok,t14445_ok]
  decide +kernel
def t4750 : CertTree := (.dual 20 [(1,p 0x2a529254a41c992628f1c83162882),(2,p 0x2a529254941c78e628b14830e1882),(2,p 0xa5281884)] [])
theorem t4750_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,3,0,5,0] [] [] t4750 = true := by
  decide +kernel
def t4749 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4749_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,3,5,0,0] [] [] t4749 = true := by
  decide +kernel
def t4748 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4748_ok : checkTreeNode 11 72 6 [4,0,1,0,2,5,3,0,0,0] [] [] t4748 = true := by
  decide +kernel
def t4747 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398818c3162882),(2,p 0x15555290722398a18c4122082),(2,p 0x2aa94840f18c50e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t4747_ok : checkTreeNode 11 72 6 [4,0,1,5,2,0,3,0,0,0] [] [] t4747 = true := by
  decide +kernel
def t4746 : CertTree := (.dual 10000 [(1111,p 0x2aaaa520e44831468a41852082902),(1111,p 0x55321081a318a),(2222,p 0x2a4a52),(2223,p 0x5294)] [])
theorem t4746_ok : checkTreeNode 11 72 6 [4,5,1,0,2,0,3,0,0,0] [] [] t4746 = true := by
  decide +kernel
def t4745 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t4745_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,3,0,0,0] [5] [] t4745 = true := by
  decide +kernel
def t1207 : CertTree := (.branch false t4766 [(0,t4767),(1,t4768),(3,t4769),(5,t4770),(6,t4771),(8,t4772)])
theorem t1207_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,3,0,4] [] [] t1207 = true := by
  dsimp only [t1207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4766_ok,t4767_ok,t4768_ok,t4769_ok,t4770_ok,t4771_ok,t4772_ok]
  decide +kernel
def t1206 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1206_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,3,4,0] [] [] t1206 = true := by
  decide +kernel
def t1205 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a2906249),(1000,p 0x55529281493911cc51a2906249),(334,p 0x1554a4a0524e44731429081c5),(3333,p 0x14a503)] [])
theorem t1205_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,4,3,0,0] [] [] t1205 = true := by
  decide +kernel
def t1204 : CertTree := (.dual 10000 [(714,p 0x55529282a51cc28e51e390634d),(715,p 0xaaa4a501c7),(3571,p 0x14a503)] [])
theorem t1204_ok : checkTreeNode 11 72 5 [0,0,1,0,2,4,0,3,0,0] [] [] t1204 = true := by
  decide +kernel
def t1203 : CertTree := (.dual 30 [(1,p 0x55529282aa90628731031862cb),(2,p 0x2aa9494154473143188249),(2,p 0x1554a4a079e318a1c7),(1,p 0x1529291e318c145),(9,p 0x14a503)] [])
theorem t1203_ok : checkTreeNode 11 72 5 [0,0,1,4,2,0,0,3,0,0] [] [] t1203 = true := by
  decide +kernel
def t1202 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d14830a410b),(666,p 0x55529282678e628b14830a4107),(1334,p 0x1529291e68c6287),(666,p 0x14a503)] [])
theorem t1202_ok : checkTreeNode 11 72 5 [0,4,1,0,2,0,0,3,0,0] [] [] t1202 = true := by
  decide +kernel
def t1201 : CertTree := (.branch false t4759 [(1,t4760),(3,t4761),(5,t4762),(6,t4763),(8,t4764),(9,t4765)])
theorem t1201_ok : checkTreeNode 11 72 5 [4,0,1,0,2,0,0,3,0,0] [] [] t1201 = true := by
  dsimp only [t1201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4759_ok,t4760_ok,t4761_ok,t4762_ok,t4763_ok,t4764_ok,t4765_ok]
  decide +kernel
def t1200 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e31062cb),(2,p 0xaaa52505511cc51a2906249),(2,p 0x2aa94940f3c631429081c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t1200_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,3,0,0] [4] [] t1200 = true := by
  decide +kernel
def t1199 : CertTree := (.branch false t4752 [(0,t4753),(1,t4754),(3,t4755),(5,t4756),(7,t4757),(8,t4758)])
theorem t1199_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,3,0,0,4] [] [] t1199 = true := by
  dsimp only [t1199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4752_ok,t4753_ok,t4754_ok,t4755_ok,t4756_ok,t4757_ok,t4758_ok]
  decide +kernel
def t1198 : CertTree := (.dual 10001 [(667,p 0x54a524a94839520c51e31062cb),(666,p 0x54a524a92838f1cc51629061c7),(1000,p 0x52941c3),(3667,p 0x14a503)] [])
theorem t1198_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,3,0,4,0] [] [] t1198 = true := by
  decide +kernel
def t1197 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a2906249),(1000,p 0x55529281493911cc51a2906249),(334,p 0x1554a4a0524e44731429081c5),(3333,p 0x14a503)] [])
theorem t1197_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,3,4,0,0] [] [] t1197 = true := by
  decide +kernel
def t1196 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e31062cb),(2,p 0x2aaaa520e21061a2906249),(2,p 0x1554a42029081c7),(1,p 0x54a4a42108145),(9,p 0x14a503)] [])
theorem t1196_ok : checkTreeNode 11 72 5 [0,0,1,0,2,4,3,0,0,0] [] [] t1196 = true := by
  decide +kernel
def t1195 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628731031862cb),(2,p 0x2aaaa520e4473143188249),(2,p 0x55529081e318a1c7),(1,p 0x54a4a4318c145),(9,p 0x14a503)] [])
theorem t1195_ok : checkTreeNode 11 72 5 [0,0,1,4,2,0,3,0,0,0] [] [] t1195 = true := by
  decide +kernel
def t1194 : CertTree := (.dual 10001 [(667,p 0x55554a41c890628d14830a410b),(666,p 0x55554941c78e628b14830a4107),(1334,p 0x1554842068c6287),(666,p 0x14a503)] [])
theorem t1194_ok : checkTreeNode 11 72 5 [0,4,1,0,2,0,3,0,0,0] [] [] t1194 = true := by
  decide +kernel
def t1193 : CertTree := (.branch false t4745 [(1,t4746),(3,t4747),(5,t4748),(7,t4749),(8,t4750),(9,t4751)])
theorem t1193_ok : checkTreeNode 11 72 5 [4,0,1,0,2,0,3,0,0,0] [] [] t1193 = true := by
  dsimp only [t1193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4745_ok,t4746_ok,t4747_ok,t4748_ok,t4749_ok,t4750_ok,t4751_ok]
  decide +kernel
def t1192 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e31062cb),(2,p 0xaaaa9483911cc51a2906249),(2,p 0xaaa52103c631429081c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t1192_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,3,0,0,0] [4] [] t1192 = true := by
  decide +kernel
def t209 : CertTree := (.branch false t1200 [(0,t1201),(1,t1202),(3,t1203),(5,t1204),(6,t1205),(8,t1206),(9,t1207)])
theorem t209_ok : checkTreeNode 11 72 4 [0,0,1,0,2,0,0,3,0,0] [] [] t209 = true := by
  dsimp only [t209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1200_ok,t1201_ok,t1202_ok,t1203_ok,t1204_ok,t1205_ok,t1206_ok,t1207_ok]
  decide +kernel
def t208 : CertTree := (.branch false t1192 [(0,t1193),(1,t1194),(3,t1195),(5,t1196),(7,t1197),(8,t1198),(9,t1199)])
theorem t208_ok : checkTreeNode 11 72 4 [0,0,1,0,2,0,3,0,0,0] [] [] t208 = true := by
  dsimp only [t208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1192_ok,t1193_ok,t1194_ok,t1195_ok,t1196_ok,t1197_ok,t1198_ok,t1199_ok]
  decide +kernel
def t207 : CertTree := (.dual 10000 [(714,p 0xaaaaaa51cc28e51e390634d),(715,p 0xaaa4a101c7),(3571,p 0x14a503)] [])
theorem t207_ok : checkTreeNode 11 72 4 [0,0,1,0,2,3,0,0,0,0] [] [] t207 = true := by
  decide +kernel
def t206 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628731031862cb),(2,p 0x5555554473143188249),(2,p 0x2aaaa79e318a1c7),(1,p 0x1529291e318c145),(9,p 0x14a503)] [])
theorem t206_ok : checkTreeNode 11 72 4 [0,0,1,3,2,0,0,0,0,0] [] [] t206 = true := by
  decide +kernel
def t205 : CertTree := (.dual 10001 [(345,p 0xaaaaaa890628d18830c410b),(1034,p 0xaaaaa678e628b14830a4107),(1380,p 0xaaa89e68c6287),(1034,p 0x14a503)] [])
theorem t205_ok : checkTreeNode 11 72 4 [0,3,1,0,2,0,0,0,0,0] [] [] t205 = true := by
  decide +kernel
def t203 : CertTree := (.dual 30 [(1,p 0x1555555520c51e31062cb),(2,p 0x155555511cc51a2906249),(2,p 0x55554f3c631429081c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t203_ok : checkTreeNode 11 72 4 [0,0,1,0,2,0,0,0,0,0] [3] [] t203 = true := by
  decide +kernel
def t196 : CertTree := (.dual 10000 [(263,p 0xaaaaaa99e39481ca3162882),(921,p 0xaaaaaa89a314818a3122082),(132,p 0xaaaaa679a314818a3122082),(263,p 0xaaa9a2796294814a3122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t196_ok : checkTreeNode 11 72 4 [2,0,1,3,0,0,0,0,0,0] [] [] t196 = true := by
  decide +kernel
end Pure11L72
