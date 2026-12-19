import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230398 : CertTree := (.conflictDup 0 3 7 10)
theorem t230398_ok : checkTreeNode 11 72 19 [1,5,18,8,4,9,2,14,3,7] [] [] t230398 = true := by
  decide +kernel
def t230397 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230397_ok : checkTreeNode 11 72 19 [1,5,0,8,4,9,2,14,3,7] [18] [] t230397 = true := by
  decide +kernel
def t229933 : CertTree := (.branch false t230397 [(2,t230398)])
theorem t229933_ok : checkTreeNode 11 72 18 [1,5,0,8,4,9,2,14,3,7] [] [] t229933 = true := by
  dsimp only [t229933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230397_ok,t230398_ok]
  decide +kernel
def t228778 : CertTree := (.conflictDup 0 3 7 9)
theorem t228778_ok : checkTreeNode 11 72 17 [1,6,12,10,4,9,2,16,3,5] [] [] t228778 = true := by
  decide +kernel
def t228777 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t228777_ok : checkTreeNode 11 72 17 [1,6,12,10,4,9,2,0,3,5] [16] [] t228777 = true := by
  decide +kernel
def t228776 : CertTree := (.advance 7 9 t229933)
theorem t228776_ok : checkTreeNode 11 72 17 [1,5,0,8,4,9,2,14,3,7] [] [] t228776 = true := by
  dsimp only [t228776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229933_ok]
  decide +kernel
def t228775 : CertTree := (.conflictDup 2 5 7 10)
theorem t228775_ok : checkTreeNode 11 72 17 [1,5,14,8,4,9,2,16,3,7] [] [] t228775 = true := by
  decide +kernel
def t228774 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228774_ok : checkTreeNode 11 72 17 [1,5,14,8,4,9,2,0,3,7] [16] [] t228774 = true := by
  decide +kernel
def t226346 : CertTree := (.branch false t228777 [(7,t228778)])
theorem t226346_ok : checkTreeNode 11 72 16 [1,6,12,10,4,9,2,0,3,5] [] [] t226346 = true := by
  dsimp only [t226346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228777_ok,t228778_ok]
  decide +kernel
def t226345 : CertTree := (.conflictDup 3 6 7 10)
theorem t226345_ok : checkTreeNode 11 72 16 [1,6,11,9,4,10,2,15,3,5] [] [] t226345 = true := by
  decide +kernel
def t226344 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t226344_ok : checkTreeNode 11 72 16 [1,6,11,9,4,10,2,0,3,5] [15] [] t226344 = true := by
  decide +kernel
def t226343 : CertTree := (.advance 6 8 t228776)
theorem t226343_ok : checkTreeNode 11 72 16 [1,5,0,8,4,9,2,14,3,7] [] [] t226343 = true := by
  dsimp only [t226343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228776_ok]
  decide +kernel
def t226342 : CertTree := (.branch false t228774 [(7,t228775)])
theorem t226342_ok : checkTreeNode 11 72 16 [1,5,14,8,4,9,2,0,3,7] [] [] t226342 = true := by
  dsimp only [t226342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228774_ok,t228775_ok]
  decide +kernel
def t221479 : CertTree := (.advance 4 7 t226346)
theorem t221479_ok : checkTreeNode 11 72 15 [1,6,12,10,4,9,2,0,3,5] [] [] t221479 = true := by
  dsimp only [t221479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226346_ok]
  decide +kernel
def t221478 : CertTree := (.branch false t226344 [(7,t226345)])
theorem t221478_ok : checkTreeNode 11 72 15 [1,6,11,9,4,10,2,0,3,5] [] [] t221478 = true := by
  dsimp only [t221478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226344_ok,t226345_ok]
  decide +kernel
def t221477 : CertTree := (.advance 4 7 t226343)
theorem t221477_ok : checkTreeNode 11 72 15 [1,5,0,8,4,9,2,14,3,7] [] [] t221477 = true := by
  dsimp only [t221477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226343_ok]
  decide +kernel
def t221476 : CertTree := (.advance 4 7 t226342)
theorem t221476_ok : checkTreeNode 11 72 15 [1,5,14,8,4,9,2,0,3,7] [] [] t221476 = true := by
  dsimp only [t221476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226342_ok]
  decide +kernel
def t221475 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221475_ok : checkTreeNode 11 72 15 [1,5,0,8,4,9,2,0,3,7] [14] [] t221475 = true := by
  decide +kernel
def t210271 : CertTree := (.advance 3 5 t221479)
theorem t210271_ok : checkTreeNode 11 72 14 [1,6,12,10,4,9,2,0,3,5] [] [] t210271 = true := by
  dsimp only [t210271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221479_ok]
  decide +kernel
def t210270 : CertTree := (.advance 4 6 t221478)
theorem t210270_ok : checkTreeNode 11 72 14 [1,6,11,9,4,10,2,0,3,5] [] [] t210270 = true := by
  dsimp only [t210270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221478_ok]
  decide +kernel
def t210269 : CertTree := (.branch false t221475 [(2,t221476),(7,t221477)])
theorem t210269_ok : checkTreeNode 11 72 14 [1,5,0,8,4,9,2,0,3,7] [] [] t210269 = true := by
  dsimp only [t210269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221475_ok,t221476_ok,t221477_ok]
  decide +kernel
def t188414 : CertTree := (.conflictDup 4 7 7 9)
theorem t188414_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,2,12,3,5] [] [] t188414 = true := by
  decide +kernel
def t188413 : CertTree := (.advance 4 6 t210271)
theorem t188413_ok : checkTreeNode 11 72 13 [1,6,12,10,4,9,2,0,3,5] [] [] t188413 = true := by
  dsimp only [t188413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210271_ok]
  decide +kernel
def t188412 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t188412_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,2,0,3,5] [12] [] t188412 = true := by
  decide +kernel
def t188411 : CertTree := (.conflictDup 4 7 7 9)
theorem t188411_ok : checkTreeNode 11 72 13 [1,6,10,0,4,9,2,12,3,5] [] [] t188411 = true := by
  decide +kernel
def t188410 : CertTree := (.conflictDup 1 3 3 5)
theorem t188410_ok : checkTreeNode 11 72 13 [1,6,10,12,4,9,2,0,3,5] [] [] t188410 = true := by
  decide +kernel
def t188409 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t188409_ok : checkTreeNode 11 72 13 [1,6,10,0,4,9,2,0,3,5] [12] [] t188409 = true := by
  decide +kernel
def t188408 : CertTree := (.advance 3 5 t210270)
theorem t188408_ok : checkTreeNode 11 72 13 [1,6,11,9,4,10,2,0,3,5] [] [] t188408 = true := by
  dsimp only [t188408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210270_ok]
  decide +kernel
def t188407 : CertTree := (.advance 4 6 t210269)
theorem t188407_ok : checkTreeNode 11 72 13 [1,5,0,8,4,9,2,0,3,7] [] [] t188407 = true := by
  dsimp only [t188407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210269_ok]
  decide +kernel
def t157946 : CertTree := (.branch false t188412 [(2,t188413),(7,t188414)])
theorem t157946_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,2,0,3,5] [] [] t157946 = true := by
  dsimp only [t157946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188412_ok,t188413_ok,t188414_ok]
  decide +kernel
def t157945 : CertTree := (.branch false t188409 [(3,t188410),(7,t188411)])
theorem t157945_ok : checkTreeNode 11 72 12 [1,6,10,0,4,9,2,0,3,5] [] [] t157945 = true := by
  dsimp only [t157945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188409_ok,t188410_ok,t188411_ok]
  decide +kernel
def t157944 : CertTree := (.conflictDup 4 6 7 9)
theorem t157944_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,2,11,3,5] [] [] t157944 = true := by
  decide +kernel
def t157943 : CertTree := (.advance 5 7 t188408)
theorem t157943_ok : checkTreeNode 11 72 12 [1,6,11,9,4,10,2,0,3,5] [] [] t157943 = true := by
  dsimp only [t157943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188408_ok]
  decide +kernel
def t157942 : CertTree := (.dual 11 [(1,p 0xa94838a4184a0a2c418820c2),(4,p 0x18c6)] [])
theorem t157942_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,2,0,3,5] [11] [] t157942 = true := by
  decide +kernel
def t157941 : CertTree := (.conflictDup 2 4 7 10)
theorem t157941_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,2,11,3,5] [] [] t157941 = true := by
  decide +kernel
def t157940 : CertTree := (.conflictDup 3 5 5 7)
theorem t157940_ok : checkTreeNode 11 72 12 [1,6,10,9,4,11,2,0,3,5] [] [] t157940 = true := by
  decide +kernel
def t157939 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t157939_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,2,0,3,5] [11] [] t157939 = true := by
  decide +kernel
def t157938 : CertTree := (.conflictDup 2 4 7 10)
theorem t157938_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,2,11,3,5] [] [] t157938 = true := by
  decide +kernel
def t157937 : CertTree := (.conflictDup 1 3 4 6)
theorem t157937_ok : checkTreeNode 11 72 12 [1,6,9,10,4,11,2,0,3,5] [] [] t157937 = true := by
  decide +kernel
def t157936 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157936_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,2,0,3,5] [11] [] t157936 = true := by
  decide +kernel
def t157935 : CertTree := (.conflictDup 3 5 7 9)
theorem t157935_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,2,11,3,6] [] [] t157935 = true := by
  decide +kernel
def t157934 : CertTree := (.conflictDup 0 3 5 7)
theorem t157934_ok : checkTreeNode 11 72 12 [1,7,5,10,4,11,2,0,3,6] [] [] t157934 = true := by
  decide +kernel
def t157933 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157933_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,2,0,3,6] [11] [] t157933 = true := by
  decide +kernel
def t157932 : CertTree := (.advance 3 5 t188407)
theorem t157932_ok : checkTreeNode 11 72 12 [1,5,0,8,4,9,2,0,3,7] [] [] t157932 = true := by
  dsimp only [t157932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188407_ok]
  decide +kernel
def t121012 : CertTree := (.conflictDup 4 7 7 9)
theorem t121012_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,2,10,3,5] [] [] t121012 = true := by
  decide +kernel
def t121011 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t121011_ok : checkTreeNode 11 72 11 [1,0,6,10,4,7,2,0,3,5] [] [] t121011 = true := by
  decide +kernel
def t121010 : CertTree := (.conflictDup 0 2 4 6)
theorem t121010_ok : checkTreeNode 11 72 11 [1,10,6,0,4,7,2,0,3,5] [] [] t121010 = true := by
  decide +kernel
def t121009 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t121009_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,2,0,3,5] [10] [] t121009 = true := by
  decide +kernel
def t121008 : CertTree := (.conflictDup 5 7 7 9)
theorem t121008_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,2,9,3,5] [] [] t121008 = true := by
  decide +kernel
def t121007 : CertTree := (.conflictDup 3 5 6 9)
theorem t121007_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,2,9,3,5] [] [] t121007 = true := by
  decide +kernel
def t121006 : CertTree := (.conflictDup 0 3 7 10)
theorem t121006_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,2,9,3,5] [] [] t121006 = true := by
  decide +kernel
def t121005 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121005_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,2,9,3,5] [10] [] t121005 = true := by
  decide +kernel
def t121004 : CertTree := (.conflictDup 4 6 7 9)
theorem t121004_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,2,10,3,5] [] [] t121004 = true := by
  decide +kernel
def t121003 : CertTree := (.advance 5 7 t157946)
theorem t121003_ok : checkTreeNode 11 72 11 [1,6,0,10,4,9,2,0,3,5] [] [] t121003 = true := by
  dsimp only [t121003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157946_ok]
  decide +kernel
def t121002 : CertTree := (.advance 5 7 t157945)
theorem t121002_ok : checkTreeNode 11 72 11 [1,6,10,0,4,9,2,0,3,5] [] [] t121002 = true := by
  dsimp only [t121002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157945_ok]
  decide +kernel
def t121001 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x89083891c318818c2),(5000,p 0x2108)] [])
theorem t121001_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,2,0,3,5] [10] [] t121001 = true := by
  decide +kernel
def t121000 : CertTree := (.conflictDup 3 5 7 9)
theorem t121000_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,2,10,3,5] [] [] t121000 = true := by
  decide +kernel
def t120999 : CertTree := (.branch false t157942 [(2,t157943),(7,t157944)])
theorem t120999_ok : checkTreeNode 11 72 11 [1,6,0,9,4,10,2,0,3,5] [] [] t120999 = true := by
  dsimp only [t120999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157942_ok,t157943_ok,t157944_ok]
  decide +kernel
def t120998 : CertTree := (.branch false t157939 [(5,t157940),(7,t157941)])
theorem t120998_ok : checkTreeNode 11 72 11 [1,6,10,9,4,0,2,0,3,5] [] [] t120998 = true := by
  dsimp only [t120998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157939_ok,t157940_ok,t157941_ok]
  decide +kernel
def t120997 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t120997_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,2,0,3,5] [10] [] t120997 = true := by
  decide +kernel
def t120996 : CertTree := (.conflictDup 1 3 6 9)
theorem t120996_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,2,10,3,5] [] [] t120996 = true := by
  decide +kernel
def t120995 : CertTree := (.conflictDup 0 3 4 7)
theorem t120995_ok : checkTreeNode 11 72 11 [1,6,9,0,4,10,2,0,3,5] [] [] t120995 = true := by
  decide +kernel
def t120994 : CertTree := (.branch false t157936 [(5,t157937),(7,t157938)])
theorem t120994_ok : checkTreeNode 11 72 11 [1,6,9,10,4,0,2,0,3,5] [] [] t120994 = true := by
  dsimp only [t120994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157936_ok,t157937_ok,t157938_ok]
  decide +kernel
def t120993 : CertTree := (.dual 13 [(1,p 0x2a520e4c831478a41852082902),(1,p 0x992838f1cc5162106)] [])
theorem t120993_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,2,0,3,5] [10] [] t120993 = true := by
  decide +kernel
def t120992 : CertTree := (.conflictDup 0 3 7 9)
theorem t120992_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,2,10,3,6] [] [] t120992 = true := by
  decide +kernel
def t120991 : CertTree := (.conflictDup 1 3 5 7)
theorem t120991_ok : checkTreeNode 11 72 11 [1,7,5,0,4,10,2,0,3,6] [] [] t120991 = true := by
  decide +kernel
def t120990 : CertTree := (.branch false t157933 [(5,t157934),(7,t157935)])
theorem t120990_ok : checkTreeNode 11 72 11 [1,7,5,10,4,0,2,0,3,6] [] [] t120990 = true := by
  dsimp only [t120990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157933_ok,t157934_ok,t157935_ok]
  decide +kernel
def t120989 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t120989_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,2,0,3,6] [10] [] t120989 = true := by
  decide +kernel
def t120988 : CertTree := (.advance 5 7 t157932)
theorem t120988_ok : checkTreeNode 11 72 11 [1,5,0,8,4,9,2,0,3,7] [] [] t120988 = true := by
  dsimp only [t120988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157932_ok]
  decide +kernel
def t82454 : CertTree := (.conflictDup 2 5 7 10)
theorem t82454_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,2,9,3,5] [] [] t82454 = true := by
  decide +kernel
def t82453 : CertTree := (.conflictDup 2 4 4 6)
theorem t82453_ok : checkTreeNode 11 72 10 [1,0,7,6,4,9,2,0,3,5] [] [] t82453 = true := by
  decide +kernel
def t82452 : CertTree := (.conflictDup 0 2 3 5)
theorem t82452_ok : checkTreeNode 11 72 10 [1,9,7,6,4,0,2,0,3,5] [] [] t82452 = true := by
  decide +kernel
def t82451 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82451_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,2,0,3,5] [9] [] t82451 = true := by
  decide +kernel
def t82450 : CertTree := (.branch false t121009 [(1,t121010),(3,t121011),(7,t121012)])
theorem t82450_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,2,0,3,5] [] [] t82450 = true := by
  dsimp only [t82450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121009_ok,t121010_ok,t121011_ok,t121012_ok]
  decide +kernel
def t82449 : CertTree := (.conflictDup 2 5 7 10)
theorem t82449_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,2,9,3,5] [] [] t82449 = true := by
  decide +kernel
def t82448 : CertTree := (.conflictDup 3 5 5 7)
theorem t82448_ok : checkTreeNode 11 72 10 [1,0,6,7,4,9,2,0,3,5] [] [] t82448 = true := by
  decide +kernel
def t82447 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t82447_ok : checkTreeNode 11 72 10 [1,9,6,7,4,0,2,0,3,5] [] [] t82447 = true := by
  decide +kernel
def t82446 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82446_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,2,0,3,5] [9] [] t82446 = true := by
  decide +kernel
def t82445 : CertTree := (.branch false t121005 [(2,t121006),(3,t121007),(5,t121008)])
theorem t82445_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,2,9,3,5] [] [] t82445 = true := by
  dsimp only [t82445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121005_ok,t121006_ok,t121007_ok,t121008_ok]
  decide +kernel
def t82444 : CertTree := (.branch false t121001 [(2,t121002),(3,t121003),(7,t121004)])
theorem t82444_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,2,0,3,5] [] [] t82444 = true := by
  dsimp only [t82444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121001_ok,t121002_ok,t121003_ok,t121004_ok]
  decide +kernel
def t82443 : CertTree := (.branch false t120997 [(2,t120998),(5,t120999),(7,t121000)])
theorem t82443_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,2,0,3,5] [] [] t82443 = true := by
  dsimp only [t82443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120997_ok,t120998_ok,t120999_ok,t121000_ok]
  decide +kernel
def t82442 : CertTree := (.branch false t120993 [(3,t120994),(5,t120995),(7,t120996)])
theorem t82442_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,2,0,3,5] [] [] t82442 = true := by
  dsimp only [t82442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120993_ok,t120994_ok,t120995_ok,t120996_ok]
  decide +kernel
def t82441 : CertTree := (.dual 49 [(3,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(1,p 0x54941c78e628b1c318818c2)] [])
theorem t82441_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,2,0,3,5] [9] [] t82441 = true := by
  decide +kernel
def t82440 : CertTree := (.branch false t120989 [(3,t120990),(5,t120991),(7,t120992)])
theorem t82440_ok : checkTreeNode 11 72 10 [1,7,5,0,4,0,2,0,3,6] [] [] t82440 = true := by
  dsimp only [t82440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120989_ok,t120990_ok,t120991_ok,t120992_ok]
  decide +kernel
def t82439 : CertTree := (.conflictDup 3 5 7 9)
theorem t82439_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,2,9,3,7] [] [] t82439 = true := by
  decide +kernel
def t82438 : CertTree := (.advance 8 10 t120988)
theorem t82438_ok : checkTreeNode 11 72 10 [1,5,0,8,4,9,2,0,3,7] [] [] t82438 = true := by
  dsimp only [t82438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120988_ok]
  decide +kernel
def t82437 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t82437_ok : checkTreeNode 11 72 10 [1,5,9,8,4,0,2,0,3,7] [] [] t82437 = true := by
  decide +kernel
def t82436 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82436_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,2,0,3,7] [9] [] t82436 = true := by
  decide +kernel
def t82435 : CertTree := (.conflictDup 0 3 6 9)
theorem t82435_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,2,9,3,7] [] [] t82435 = true := by
  decide +kernel
def t82434 : CertTree := (.conflictDup 1 3 4 6)
theorem t82434_ok : checkTreeNode 11 72 10 [1,5,8,0,4,9,2,0,3,7] [] [] t82434 = true := by
  decide +kernel
def t82433 : CertTree := (.conflictDup 1 3 3 5)
theorem t82433_ok : checkTreeNode 11 72 10 [1,5,8,9,4,0,2,0,3,7] [] [] t82433 = true := by
  decide +kernel
def t82432 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82432_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,2,0,3,7] [9] [] t82432 = true := by
  decide +kernel
def t82431 : CertTree := (.conflictDup 6 8 8 10)
theorem t82431_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,2,9,3,8] [] [] t82431 = true := by
  decide +kernel
def t82430 : CertTree := (.conflictDup 5 7 8 10)
theorem t82430_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,2,0,3,8] [] [] t82430 = true := by
  decide +kernel
def t82429 : CertTree := (.conflictDup 0 3 3 5)
theorem t82429_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,2,0,3,8] [] [] t82429 = true := by
  decide +kernel
def t82428 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82428_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,2,0,3,8] [9] [] t82428 = true := by
  decide +kernel
def t48619 : CertTree := (.branch false t82451 [(1,t82452),(5,t82453),(7,t82454)])
theorem t48619_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,2,0,3,5] [] [] t48619 = true := by
  dsimp only [t48619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82451_ok,t82452_ok,t82453_ok,t82454_ok]
  decide +kernel
def t48618 : CertTree := (.advance 5 7 t82450)
theorem t48618_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,2,0,3,5] [] [] t48618 = true := by
  dsimp only [t48618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82450_ok]
  decide +kernel
def t48617 : CertTree := (.branch false t82446 [(1,t82447),(5,t82448),(7,t82449)])
theorem t48617_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,2,0,3,5] [] [] t48617 = true := by
  dsimp only [t48617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82446_ok,t82447_ok,t82448_ok,t82449_ok]
  decide +kernel
def t48616 : CertTree := (.branch false t82441 [(2,t82442),(3,t82443),(5,t82444),(7,t82445)])
theorem t48616_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,2,0,3,5] [] [] t48616 = true := by
  dsimp only [t48616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82441_ok,t82442_ok,t82443_ok,t82444_ok,t82445_ok]
  decide +kernel
def t48615 : CertTree := (.conflictDup 3 5 7 9)
theorem t48615_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,2,8,3,6] [] [] t48615 = true := by
  decide +kernel
def t48614 : CertTree := (.conflictDup 2 4 4 6)
theorem t48614_ok : checkTreeNode 11 72 9 [1,0,5,7,4,8,2,0,3,6] [] [] t48614 = true := by
  decide +kernel
def t48613 : CertTree := (.conflictDup 0 2 8 10)
theorem t48613_ok : checkTreeNode 11 72 9 [1,8,5,7,4,0,2,0,3,6] [] [] t48613 = true := by
  decide +kernel
def t48612 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48612_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,2,0,3,6] [8] [] t48612 = true := by
  decide +kernel
def t48611 : CertTree := (.advance 8 10 t82440)
theorem t48611_ok : checkTreeNode 11 72 9 [1,7,5,0,4,0,2,0,3,6] [] [] t48611 = true := by
  dsimp only [t48611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82440_ok]
  decide +kernel
def t48610 : CertTree := (.conflictDup 1 3 8 10)
theorem t48610_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,2,0,3,8] [] [] t48610 = true := by
  decide +kernel
def t48609 : CertTree := (.conflictDup 1 3 7 9)
theorem t48609_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,2,8,3,0] [] [] t48609 = true := by
  decide +kernel
def t48608 : CertTree := (.conflictDup 0 3 4 6)
theorem t48608_ok : checkTreeNode 11 72 9 [1,6,5,0,4,8,2,0,3,0] [] [] t48608 = true := by
  decide +kernel
def t48607 : CertTree := (.conflictDup 0 3 3 5)
theorem t48607_ok : checkTreeNode 11 72 9 [1,6,5,8,4,0,2,0,3,0] [] [] t48607 = true := by
  decide +kernel
def t48606 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48606_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,2,0,3,0] [8] [] t48606 = true := by
  decide +kernel
def t48605 : CertTree := (.conflictDup 6 8 8 10)
theorem t48605_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,2,8,3,7] [] [] t48605 = true := by
  decide +kernel
def t48604 : CertTree := (.conflictDup 5 7 8 10)
theorem t48604_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,2,0,3,7] [] [] t48604 = true := by
  decide +kernel
def t48603 : CertTree := (.branch false t82436 [(2,t82437),(5,t82438),(7,t82439)])
theorem t48603_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,2,0,3,7] [] [] t48603 = true := by
  dsimp only [t48603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82436_ok,t82437_ok,t82438_ok,t82439_ok]
  decide +kernel
def t48602 : CertTree := (.branch false t82432 [(3,t82433),(5,t82434),(7,t82435)])
theorem t48602_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,2,0,3,7] [] [] t48602 = true := by
  dsimp only [t48602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82432_ok,t82433_ok,t82434_ok,t82435_ok]
  decide +kernel
def t48601 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t48601_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,2,0,3,7] [8] [] t48601 = true := by
  decide +kernel
def t48600 : CertTree := (.conflictDup 4 6 8 10)
theorem t48600_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,2,0,3,8] [] [] t48600 = true := by
  decide +kernel
def t48599 : CertTree := (.conflictDup 4 6 7 9)
theorem t48599_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,2,8,3,0] [] [] t48599 = true := by
  decide +kernel
def t48598 : CertTree := (.dual 9999 [(577,p 0xa94a495290714830a4144a083c718838c2),(192,p 0x54a524a9483894184a0a2c418820c2)] [])
theorem t48598_ok : checkTreeNode 11 72 9 [1,5,0,8,4,7,2,0,3,0] [] [] t48598 = true := by
  decide +kernel
def t48597 : CertTree := (.conflictDup 1 3 4 7)
theorem t48597_ok : checkTreeNode 11 72 9 [1,5,8,0,4,7,2,0,3,0] [] [] t48597 = true := by
  decide +kernel
def t48596 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t48596_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,2,0,3,0] [8] [] t48596 = true := by
  decide +kernel
def t48595 : CertTree := (.conflictDup 3 5 8 10)
theorem t48595_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,2,0,3,8] [] [] t48595 = true := by
  decide +kernel
def t48594 : CertTree := (.conflictDup 3 5 7 9)
theorem t48594_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,2,8,3,0] [] [] t48594 = true := by
  decide +kernel
def t48593 : CertTree := (.dual 9999 [(577,p 0xa94a495290714830a4144a083c718838c2),(192,p 0x54a524a9483894184a0a2c418820c2)] [])
theorem t48593_ok : checkTreeNode 11 72 9 [1,5,0,7,4,8,2,0,3,0] [] [] t48593 = true := by
  decide +kernel
def t48592 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t48592_ok : checkTreeNode 11 72 9 [1,5,8,7,4,0,2,0,3,0] [] [] t48592 = true := by
  decide +kernel
def t48591 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48591_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,2,0,3,0] [8] [] t48591 = true := by
  decide +kernel
def t48590 : CertTree := (.branch false t82428 [(3,t82429),(5,t82430),(7,t82431)])
theorem t48590_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,2,0,3,8] [] [] t48590 = true := by
  dsimp only [t48590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82428_ok,t82429_ok,t82430_ok,t82431_ok]
  decide +kernel
def t48589 : CertTree := (.conflictDup 0 3 6 9)
theorem t48589_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,2,8,3,0] [] [] t48589 = true := by
  decide +kernel
def t48588 : CertTree := (.conflictDup 1 3 4 6)
theorem t48588_ok : checkTreeNode 11 72 9 [1,5,7,0,4,8,2,0,3,0] [] [] t48588 = true := by
  decide +kernel
def t48587 : CertTree := (.conflictDup 1 3 3 5)
theorem t48587_ok : checkTreeNode 11 72 9 [1,5,7,8,4,0,2,0,3,0] [] [] t48587 = true := by
  decide +kernel
def t48586 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48586_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,2,0,3,0] [8] [] t48586 = true := by
  decide +kernel
def t24569 : CertTree := (.conflictDup 3 5 7 9)
theorem t24569_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,2,7,3,5] [] [] t24569 = true := by
  decide +kernel
def t24568 : CertTree := (.dual 9998 [(714,p 0x15290714830a4147922082),(1429,p 0x842038a1082),(1428,p 0x38a1082),(715,p 0x18c6)] [])
theorem t24568_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,2,0,3,5] [] [] t24568 = true := by
  decide +kernel
def t24567 : CertTree := (.advance 8 10 t48619)
theorem t24567_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,2,0,3,5] [] [] t24567 = true := by
  dsimp only [t24567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48619_ok]
  decide +kernel
def t24566 : CertTree := (.conflictDup 0 2 8 10)
theorem t24566_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,2,0,3,5] [] [] t24566 = true := by
  decide +kernel
def t24565 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t24565_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,2,0,3,5] [7] [] t24565 = true := by
  decide +kernel
def t24564 : CertTree := (.dual 10000 [(1667,p 0x88e628b14830e1882),(555,p 0x1e318a14840a1082),(1111,p 0x14840a1082)] [])
theorem t24564_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,2,7,3,5] [] [] t24564 = true := by
  decide +kernel
def t24563 : CertTree := (.advance 8 10 t48618)
theorem t24563_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,2,0,3,5] [] [] t24563 = true := by
  dsimp only [t24563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48618_ok]
  decide +kernel
def t24562 : CertTree := (.advance 8 10 t48617)
theorem t24562_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,2,0,3,5] [] [] t24562 = true := by
  dsimp only [t24562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48617_ok]
  decide +kernel
def t24561 : CertTree := (.conflictDup 0 2 8 10)
theorem t24561_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,2,0,3,5] [] [] t24561 = true := by
  decide +kernel
def t24560 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24560_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,2,0,3,5] [7] [] t24560 = true := by
  decide +kernel
def t24559 : CertTree := (.advance 8 10 t48616)
theorem t24559_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,2,0,3,5] [] [] t24559 = true := by
  dsimp only [t24559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48616_ok]
  decide +kernel
def t24558 : CertTree := (.conflictDup 6 8 8 10)
theorem t24558_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,2,7,3,6] [] [] t24558 = true := by
  decide +kernel
def t24557 : CertTree := (.conflictDup 5 7 8 10)
theorem t24557_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,2,0,3,6] [] [] t24557 = true := by
  decide +kernel
def t24556 : CertTree := (.branch false t48612 [(1,t48613),(5,t48614),(7,t48615)])
theorem t24556_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,2,0,3,6] [] [] t24556 = true := by
  dsimp only [t24556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48612_ok,t48613_ok,t48614_ok,t48615_ok]
  decide +kernel
def t24555 : CertTree := (.advance 0 2 t48611)
theorem t24555_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,2,0,3,6] [] [] t24555 = true := by
  dsimp only [t24555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48611_ok]
  decide +kernel
def t24554 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24554_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,2,0,3,6] [7] [] t24554 = true := by
  decide +kernel
def t24553 : CertTree := (.branch false t48606 [(3,t48607),(5,t48608),(7,t48609),(9,t48610)])
theorem t24553_ok : checkTreeNode 11 72 8 [1,6,5,0,4,0,2,0,3,0] [] [] t24553 = true := by
  dsimp only [t24553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48606_ok,t48607_ok,t48608_ok,t48609_ok,t48610_ok]
  decide +kernel
def t24552 : CertTree := (.branch false t48601 [(2,t48602),(3,t48603),(5,t48604),(7,t48605)])
theorem t24552_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,2,0,3,7] [] [] t24552 = true := by
  dsimp only [t24552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48601_ok,t48602_ok,t48603_ok,t48604_ok,t48605_ok]
  decide +kernel
def t24551 : CertTree := (.dual 10000 [(167,p 0x15294914a40a51c992628f2c518828c2),(166,p 0x15294914a40a51c88e628d2c418820c2),(1500,p 0x15294914a40a51c78e628b24318818c2),(1334,p 0x2a529218c61618c6)] [])
theorem t24551_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,2,7,3,0] [] [] t24551 = true := by
  decide +kernel
def t24550 : CertTree := (.branch false t48596 [(2,t48597),(3,t48598),(7,t48599),(9,t48600)])
theorem t24550_ok : checkTreeNode 11 72 8 [1,5,0,0,4,7,2,0,3,0] [] [] t24550 = true := by
  dsimp only [t24550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48596_ok,t48597_ok,t48598_ok,t48599_ok,t48600_ok]
  decide +kernel
def t24549 : CertTree := (.branch false t48591 [(2,t48592),(5,t48593),(7,t48594),(9,t48595)])
theorem t24549_ok : checkTreeNode 11 72 8 [1,5,0,7,4,0,2,0,3,0] [] [] t24549 = true := by
  dsimp only [t24549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48591_ok,t48592_ok,t48593_ok,t48594_ok,t48595_ok]
  decide +kernel
def t24548 : CertTree := (.branch false t48586 [(3,t48587),(5,t48588),(7,t48589),(9,t48590)])
theorem t24548_ok : checkTreeNode 11 72 8 [1,5,7,0,4,0,2,0,3,0] [] [] t24548 = true := by
  dsimp only [t24548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48586_ok,t48587_ok,t48588_ok,t48589_ok,t48590_ok]
  decide +kernel
def t24547 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t24547_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,2,0,3,0] [7] [] t24547 = true := by
  decide +kernel
def t9862 : CertTree := (.conflictDup 6 8 8 10)
theorem t9862_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,2,6,3,5] [] [] t9862 = true := by
  decide +kernel
def t9861 : CertTree := (.conflictDup 5 7 8 10)
theorem t9861_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,2,0,3,5] [] [] t9861 = true := by
  decide +kernel
def t9860 : CertTree := (.branch false t24565 [(1,t24566),(2,t24567),(5,t24568),(7,t24569)])
theorem t9860_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,2,0,3,5] [] [] t9860 = true := by
  dsimp only [t9860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24565_ok,t24566_ok,t24567_ok,t24568_ok,t24569_ok]
  decide +kernel
def t9859 : CertTree := (.branch false t24560 [(1,t24561),(3,t24562),(5,t24563),(7,t24564)])
theorem t9859_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,2,0,3,5] [] [] t9859 = true := by
  dsimp only [t9859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24560_ok,t24561_ok,t24562_ok,t24563_ok,t24564_ok]
  decide +kernel
def t9858 : CertTree := (.advance 0 2 t24559)
theorem t9858_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,2,0,3,5] [] [] t9858 = true := by
  dsimp only [t9858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24559_ok]
  decide +kernel
def t9857 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t9857_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,2,0,3,5] [6] [] t9857 = true := by
  decide +kernel
def t9856 : CertTree := (.conflictDup 3 5 8 10)
theorem t9856_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,2,0,3,6] [] [] t9856 = true := by
  decide +kernel
def t9855 : CertTree := (.conflictDup 3 5 7 9)
theorem t9855_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,2,6,3,0] [] [] t9855 = true := by
  decide +kernel
def t9854 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t9854_ok : checkTreeNode 11 72 7 [1,0,0,5,4,6,2,0,3,0] [] [] t9854 = true := by
  decide +kernel
def t9853 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9853_ok : checkTreeNode 11 72 7 [1,0,6,5,4,0,2,0,3,0] [] [] t9853 = true := by
  decide +kernel
def t9852 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t9852_ok : checkTreeNode 11 72 7 [1,6,0,5,4,0,2,0,3,0] [] [] t9852 = true := by
  decide +kernel
def t9851 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t9851_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,2,0,3,0] [6] [] t9851 = true := by
  decide +kernel
def t9850 : CertTree := (.branch false t24554 [(1,t24555),(3,t24556),(5,t24557),(7,t24558)])
theorem t9850_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,2,0,3,6] [] [] t9850 = true := by
  dsimp only [t9850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24554_ok,t24555_ok,t24556_ok,t24557_ok,t24558_ok]
  decide +kernel
def t9849 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t9849_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,2,6,3,0] [] [] t9849 = true := by
  decide +kernel
def t9848 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t9848_ok : checkTreeNode 11 72 7 [1,0,5,0,4,6,2,0,3,0] [] [] t9848 = true := by
  decide +kernel
def t9847 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9847_ok : checkTreeNode 11 72 7 [1,0,5,6,4,0,2,0,3,0] [] [] t9847 = true := by
  decide +kernel
def t9846 : CertTree := (.advance 0 2 t24553)
theorem t9846_ok : checkTreeNode 11 72 7 [1,6,5,0,4,0,2,0,3,0] [] [] t9846 = true := by
  dsimp only [t9846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24553_ok]
  decide +kernel
def t9845 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t9845_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,2,0,3,0] [6] [] t9845 = true := by
  decide +kernel
def t9844 : CertTree := (.branch false t24547 [(2,t24548),(3,t24549),(5,t24550),(7,t24551),(9,t24552)])
theorem t9844_ok : checkTreeNode 11 72 7 [1,5,0,0,4,0,2,0,3,0] [] [] t9844 = true := by
  dsimp only [t9844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24547_ok,t24548_ok,t24549_ok,t24550_ok,t24551_ok,t24552_ok]
  decide +kernel
def t3046 : CertTree := (.branch false t9857 [(1,t9858),(2,t9859),(3,t9860),(5,t9861),(7,t9862)])
theorem t3046_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,2,0,3,5] [] [] t3046 = true := by
  dsimp only [t3046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9857_ok,t9858_ok,t9859_ok,t9860_ok,t9861_ok,t9862_ok]
  decide +kernel
def t3045 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3045_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,2,5,3,0] [] [] t3045 = true := by
  decide +kernel
def t3044 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3044_ok : checkTreeNode 11 72 6 [1,0,0,0,4,5,2,0,3,0] [] [] t3044 = true := by
  decide +kernel
def t3043 : CertTree := (.branch false t9851 [(1,t9852),(2,t9853),(5,t9854),(7,t9855),(9,t9856)])
theorem t3043_ok : checkTreeNode 11 72 6 [1,0,0,5,4,0,2,0,3,0] [] [] t3043 = true := by
  dsimp only [t3043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9851_ok,t9852_ok,t9853_ok,t9854_ok,t9855_ok,t9856_ok]
  decide +kernel
def t3042 : CertTree := (.branch false t9845 [(1,t9846),(3,t9847),(5,t9848),(7,t9849),(9,t9850)])
theorem t3042_ok : checkTreeNode 11 72 6 [1,0,5,0,4,0,2,0,3,0] [] [] t3042 = true := by
  dsimp only [t3042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9845_ok,t9846_ok,t9847_ok,t9848_ok,t9849_ok,t9850_ok]
  decide +kernel
def t3041 : CertTree := (.advance 0 2 t9844)
theorem t3041_ok : checkTreeNode 11 72 6 [1,5,0,0,4,0,2,0,3,0] [] [] t3041 = true := by
  dsimp only [t3041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9844_ok]
  decide +kernel
def t3040 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t3040_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,2,0,3,0] [5] [] t3040 = true := by
  decide +kernel
def t664 : CertTree := (.branch false t3040 [(1,t3041),(2,t3042),(3,t3043),(5,t3044),(7,t3045),(9,t3046)])
theorem t664_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,2,0,3,0] [] [] t664 = true := by
  dsimp only [t664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3040_ok,t3041_ok,t3042_ok,t3043_ok,t3044_ok,t3045_ok,t3046_ok]
  decide +kernel
end Pure11L72
