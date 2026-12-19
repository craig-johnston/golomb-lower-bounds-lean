import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227976 : CertTree := (.conflictDup 1 4 6 10)
theorem t227976_ok : checkTreeNode 11 72 16 [5,11,1,15,2,8,14,6,3,4] [] [] t227976 = true := by
  decide +kernel
def t227975 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227975_ok : checkTreeNode 11 72 16 [5,11,1,0,2,8,14,6,3,4] [15] [] t227975 = true := by
  decide +kernel
def t224829 : CertTree := (.branch false t227975 [(3,t227976)])
theorem t224829_ok : checkTreeNode 11 72 15 [5,11,1,0,2,8,14,6,3,4] [] [] t224829 = true := by
  dsimp only [t224829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227975_ok,t227976_ok]
  decide +kernel
def t224828 : CertTree := (.conflictDup 0 2 3 5)
theorem t224828_ok : checkTreeNode 11 72 15 [5,11,1,14,2,8,0,6,3,4] [] [] t224828 = true := by
  decide +kernel
def t224827 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t224827_ok : checkTreeNode 11 72 15 [5,11,1,0,2,8,0,6,3,4] [14] [] t224827 = true := by
  decide +kernel
def t217801 : CertTree := (.branch false t224827 [(3,t224828),(6,t224829)])
theorem t217801_ok : checkTreeNode 11 72 14 [5,11,1,0,2,8,0,6,3,4] [] [] t217801 = true := by
  dsimp only [t217801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224827_ok,t224828_ok,t224829_ok]
  decide +kernel
def t217800 : CertTree := (.conflictDup 5 7 7 10)
theorem t217800_ok : checkTreeNode 11 72 14 [4,6,1,0,2,12,9,13,3,5] [] [] t217800 = true := by
  decide +kernel
def t217799 : CertTree := (.conflictDup 2 4 4 6)
theorem t217799_ok : checkTreeNode 11 72 14 [4,6,1,13,2,12,9,0,3,5] [] [] t217799 = true := by
  decide +kernel
def t217798 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217798_ok : checkTreeNode 11 72 14 [4,6,1,0,2,12,9,0,3,5] [13] [] t217798 = true := by
  decide +kernel
def t203408 : CertTree := (.advance 7 10 t217801)
theorem t203408_ok : checkTreeNode 11 72 13 [5,11,1,0,2,8,0,6,3,4] [] [] t203408 = true := by
  dsimp only [t203408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217801_ok]
  decide +kernel
def t203407 : CertTree := (.conflictDup 4 7 7 10)
theorem t203407_ok : checkTreeNode 11 72 13 [5,9,1,0,2,6,11,12,3,4] [] [] t203407 = true := by
  decide +kernel
def t203406 : CertTree := (.conflictDup 0 2 3 5)
theorem t203406_ok : checkTreeNode 11 72 13 [5,9,1,12,2,6,11,0,3,4] [] [] t203406 = true := by
  decide +kernel
def t203405 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203405_ok : checkTreeNode 11 72 13 [5,9,1,0,2,6,11,0,3,4] [12] [] t203405 = true := by
  decide +kernel
def t203404 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t203404_ok : checkTreeNode 11 72 13 [4,6,1,0,2,0,9,12,3,5] [] [] t203404 = true := by
  decide +kernel
def t203403 : CertTree := (.branch false t217798 [(3,t217799),(7,t217800)])
theorem t203403_ok : checkTreeNode 11 72 13 [4,6,1,0,2,12,9,0,3,5] [] [] t203403 = true := by
  dsimp only [t203403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217798_ok,t217799_ok,t217800_ok]
  decide +kernel
def t203402 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203402_ok : checkTreeNode 11 72 13 [4,6,1,12,2,0,9,0,3,5] [] [] t203402 = true := by
  decide +kernel
def t203401 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203401_ok : checkTreeNode 11 72 13 [4,6,1,0,2,0,9,0,3,5] [12] [] t203401 = true := by
  decide +kernel
def t177346 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t177346_ok : checkTreeNode 11 72 12 [5,0,1,0,2,8,11,6,3,4] [] [] t177346 = true := by
  decide +kernel
def t177345 : CertTree := (.conflictDup 3 5 7 10)
theorem t177345_ok : checkTreeNode 11 72 12 [5,0,1,11,2,8,0,6,3,4] [] [] t177345 = true := by
  decide +kernel
def t177344 : CertTree := (.advance 1 3 t203408)
theorem t177344_ok : checkTreeNode 11 72 12 [5,11,1,0,2,8,0,6,3,4] [] [] t177344 = true := by
  dsimp only [t177344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203408_ok]
  decide +kernel
def t177343 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177343_ok : checkTreeNode 11 72 12 [5,0,1,0,2,8,0,6,3,4] [11] [] t177343 = true := by
  decide +kernel
def t177342 : CertTree := (.conflictDup 4 7 7 10)
theorem t177342_ok : checkTreeNode 11 72 12 [5,8,1,0,2,10,6,11,3,4] [] [] t177342 = true := by
  decide +kernel
def t177341 : CertTree := (.conflictDup 2 4 4 6)
theorem t177341_ok : checkTreeNode 11 72 12 [5,8,1,11,2,10,6,0,3,4] [] [] t177341 = true := by
  decide +kernel
def t177340 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177340_ok : checkTreeNode 11 72 12 [5,8,1,0,2,10,6,0,3,4] [11] [] t177340 = true := by
  decide +kernel
def t177339 : CertTree := (.conflictDup 0 2 7 9)
theorem t177339_ok : checkTreeNode 11 72 12 [5,9,1,0,2,6,0,11,3,4] [] [] t177339 = true := by
  decide +kernel
def t177338 : CertTree := (.branch false t203405 [(3,t203406),(7,t203407)])
theorem t177338_ok : checkTreeNode 11 72 12 [5,9,1,0,2,6,11,0,3,4] [] [] t177338 = true := by
  dsimp only [t177338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203405_ok,t203406_ok,t203407_ok]
  decide +kernel
def t177337 : CertTree := (.conflictDup 0 2 2 5)
theorem t177337_ok : checkTreeNode 11 72 12 [5,9,1,11,2,6,0,0,3,4] [] [] t177337 = true := by
  decide +kernel
def t177336 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177336_ok : checkTreeNode 11 72 12 [5,9,1,0,2,6,0,0,3,4] [11] [] t177336 = true := by
  decide +kernel
def t177335 : CertTree := (.branch false t203401 [(3,t203402),(5,t203403),(7,t203404)])
theorem t177335_ok : checkTreeNode 11 72 12 [4,6,1,0,2,0,9,0,3,5] [] [] t177335 = true := by
  dsimp only [t177335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203401_ok,t203402_ok,t203403_ok,t203404_ok]
  decide +kernel
def t142993 : CertTree := (.conflictDup 0 3 6 8)
theorem t142993_ok : checkTreeNode 11 72 11 [6,8,1,0,2,0,5,10,3,4] [] [] t142993 = true := by
  decide +kernel
def t142992 : CertTree := (.conflictDup 0 3 5 7)
theorem t142992_ok : checkTreeNode 11 72 11 [6,8,1,0,2,10,5,0,3,4] [] [] t142992 = true := by
  decide +kernel
def t142991 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t142991_ok : checkTreeNode 11 72 11 [6,8,1,10,2,0,5,0,3,4] [] [] t142991 = true := by
  decide +kernel
def t142990 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t142990_ok : checkTreeNode 11 72 11 [6,8,1,0,2,0,5,0,3,4] [10] [] t142990 = true := by
  decide +kernel
def t142989 : CertTree := (.branch false t177343 [(1,t177344),(3,t177345),(6,t177346)])
theorem t142989_ok : checkTreeNode 11 72 11 [5,0,1,0,2,8,0,6,3,4] [] [] t142989 = true := by
  dsimp only [t142989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177343_ok,t177344_ok,t177345_ok,t177346_ok]
  decide +kernel
def t142988 : CertTree := (.conflictDup 0 2 7 9)
theorem t142988_ok : checkTreeNode 11 72 11 [5,8,1,0,2,0,6,10,3,4] [] [] t142988 = true := by
  decide +kernel
def t142987 : CertTree := (.branch false t177340 [(3,t177341),(7,t177342)])
theorem t142987_ok : checkTreeNode 11 72 11 [5,8,1,0,2,10,6,0,3,4] [] [] t142987 = true := by
  dsimp only [t142987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177340_ok,t177341_ok,t177342_ok]
  decide +kernel
def t142986 : CertTree := (.conflictDup 0 2 2 5)
theorem t142986_ok : checkTreeNode 11 72 11 [5,8,1,10,2,0,6,0,3,4] [] [] t142986 = true := by
  decide +kernel
def t142985 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t142985_ok : checkTreeNode 11 72 11 [5,8,1,0,2,0,6,0,3,4] [10] [] t142985 = true := by
  decide +kernel
def t142984 : CertTree := (.conflictDup 5 7 7 10)
theorem t142984_ok : checkTreeNode 11 72 11 [5,0,1,0,2,6,10,9,3,4] [] [] t142984 = true := by
  decide +kernel
def t142983 : CertTree := (.conflictDup 3 5 7 9)
theorem t142983_ok : checkTreeNode 11 72 11 [5,0,1,10,2,6,0,9,3,4] [] [] t142983 = true := by
  decide +kernel
def t142982 : CertTree := (.conflictDup 0 3 7 10)
theorem t142982_ok : checkTreeNode 11 72 11 [5,10,1,0,2,6,0,9,3,4] [] [] t142982 = true := by
  decide +kernel
def t142981 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142981_ok : checkTreeNode 11 72 11 [5,0,1,0,2,6,0,9,3,4] [10] [] t142981 = true := by
  decide +kernel
def t142980 : CertTree := (.branch false t177336 [(3,t177337),(6,t177338),(7,t177339)])
theorem t142980_ok : checkTreeNode 11 72 11 [5,9,1,0,2,6,0,0,3,4] [] [] t142980 = true := by
  dsimp only [t142980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177336_ok,t177337_ok,t177338_ok,t177339_ok]
  decide +kernel
def t142979 : CertTree := (.advance 0 3 t177335)
theorem t142979_ok : checkTreeNode 11 72 11 [4,6,1,0,2,0,9,0,3,5] [] [] t142979 = true := by
  dsimp only [t142979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177335_ok]
  decide +kernel
def t142978 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t142978_ok : checkTreeNode 11 72 11 [4,7,1,0,2,0,5,10,3,6] [] [] t142978 = true := by
  decide +kernel
def t142977 : CertTree := (.conflictDup 0 3 4 6)
theorem t142977_ok : checkTreeNode 11 72 11 [4,7,1,0,2,10,5,0,3,6] [] [] t142977 = true := by
  decide +kernel
def t142976 : CertTree := (.conflictDup 0 3 3 5)
theorem t142976_ok : checkTreeNode 11 72 11 [4,7,1,10,2,0,5,0,3,6] [] [] t142976 = true := by
  decide +kernel
def t142975 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t142975_ok : checkTreeNode 11 72 11 [4,7,1,0,2,0,5,0,3,6] [10] [] t142975 = true := by
  decide +kernel
def t103541 : CertTree := (.branch false t142990 [(3,t142991),(5,t142992),(7,t142993)])
theorem t103541_ok : checkTreeNode 11 72 10 [6,8,1,0,2,0,5,0,3,4] [] [] t103541 = true := by
  dsimp only [t103541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142990_ok,t142991_ok,t142992_ok,t142993_ok]
  decide +kernel
def t103540 : CertTree := (.advance 4 6 t142989)
theorem t103540_ok : checkTreeNode 11 72 10 [5,0,1,0,2,8,0,6,3,4] [] [] t103540 = true := by
  dsimp only [t103540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142989_ok]
  decide +kernel
def t103539 : CertTree := (.conflictDup 4 7 7 10)
theorem t103539_ok : checkTreeNode 11 72 10 [5,0,1,0,2,8,6,9,3,4] [] [] t103539 = true := by
  decide +kernel
def t103538 : CertTree := (.conflictDup 2 4 4 6)
theorem t103538_ok : checkTreeNode 11 72 10 [5,0,1,9,2,8,6,0,3,4] [] [] t103538 = true := by
  decide +kernel
def t103537 : CertTree := (.conflictDup 0 2 5 7)
theorem t103537_ok : checkTreeNode 11 72 10 [5,9,1,0,2,8,6,0,3,4] [] [] t103537 = true := by
  decide +kernel
def t103536 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103536_ok : checkTreeNode 11 72 10 [5,0,1,0,2,8,6,0,3,4] [9] [] t103536 = true := by
  decide +kernel
def t103535 : CertTree := (.branch false t142985 [(3,t142986),(5,t142987),(7,t142988)])
theorem t103535_ok : checkTreeNode 11 72 10 [5,8,1,0,2,0,6,0,3,4] [] [] t103535 = true := by
  dsimp only [t103535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142985_ok,t142986_ok,t142987_ok,t142988_ok]
  decide +kernel
def t103534 : CertTree := (.branch false t142981 [(1,t142982),(3,t142983),(6,t142984)])
theorem t103534_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,0,9,3,4] [] [] t103534 = true := by
  dsimp only [t103534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142981_ok,t142982_ok,t142983_ok,t142984_ok]
  decide +kernel
def t103533 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x84201884)] [])
theorem t103533_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,9,0,3,4] [] [] t103533 = true := by
  decide +kernel
def t103532 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t103532_ok : checkTreeNode 11 72 10 [5,0,1,9,2,6,0,0,3,4] [] [] t103532 = true := by
  decide +kernel
def t103531 : CertTree := (.advance 1 3 t142980)
theorem t103531_ok : checkTreeNode 11 72 10 [5,9,1,0,2,6,0,0,3,4] [] [] t103531 = true := by
  dsimp only [t103531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142980_ok]
  decide +kernel
def t103530 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103530_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,0,0,3,4] [9] [] t103530 = true := by
  decide +kernel
def t103529 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t103529_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,0,9,3,5] [] [] t103529 = true := by
  decide +kernel
def t103528 : CertTree := (.advance 0 2 t142979)
theorem t103528_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,9,0,3,5] [] [] t103528 = true := by
  dsimp only [t103528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142979_ok]
  decide +kernel
def t103527 : CertTree := (.conflictDup 0 3 4 6)
theorem t103527_ok : checkTreeNode 11 72 10 [4,6,1,0,2,9,0,0,3,5] [] [] t103527 = true := by
  decide +kernel
def t103526 : CertTree := (.conflictDup 0 3 3 5)
theorem t103526_ok : checkTreeNode 11 72 10 [4,6,1,9,2,0,0,0,3,5] [] [] t103526 = true := by
  decide +kernel
def t103525 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t103525_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,0,0,3,5] [9] [] t103525 = true := by
  decide +kernel
def t103524 : CertTree := (.branch false t142975 [(3,t142976),(5,t142977),(7,t142978)])
theorem t103524_ok : checkTreeNode 11 72 10 [4,7,1,0,2,0,5,0,3,6] [] [] t103524 = true := by
  dsimp only [t103524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142975_ok,t142976_ok,t142977_ok,t142978_ok]
  decide +kernel
def t64379 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64379_ok : checkTreeNode 11 72 9 [6,0,1,0,2,0,5,8,3,4] [] [] t64379 = true := by
  decide +kernel
def t64378 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t64378_ok : checkTreeNode 11 72 9 [6,0,1,0,2,8,5,0,3,4] [] [] t64378 = true := by
  decide +kernel
def t64377 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64377_ok : checkTreeNode 11 72 9 [6,0,1,8,2,0,5,0,3,4] [] [] t64377 = true := by
  decide +kernel
def t64376 : CertTree := (.advance 1 3 t103541)
theorem t64376_ok : checkTreeNode 11 72 9 [6,8,1,0,2,0,5,0,3,4] [] [] t64376 = true := by
  dsimp only [t64376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103541_ok]
  decide +kernel
def t64375 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64375_ok : checkTreeNode 11 72 9 [6,0,1,0,2,0,5,0,3,4] [8] [] t64375 = true := by
  decide +kernel
def t64374 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64374_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,8,6,3,4] [] [] t64374 = true := by
  decide +kernel
def t64373 : CertTree := (.advance 7 9 t103540)
theorem t64373_ok : checkTreeNode 11 72 9 [5,0,1,0,2,8,0,6,3,4] [] [] t64373 = true := by
  dsimp only [t64373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103540_ok]
  decide +kernel
def t64372 : CertTree := (.conflictDup 2 4 7 9)
theorem t64372_ok : checkTreeNode 11 72 9 [5,0,1,8,2,0,0,6,3,4] [] [] t64372 = true := by
  decide +kernel
def t64371 : CertTree := (.conflictDup 0 2 7 10)
theorem t64371_ok : checkTreeNode 11 72 9 [5,8,1,0,2,0,0,6,3,4] [] [] t64371 = true := by
  decide +kernel
def t64370 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64370_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,0,6,3,4] [8] [] t64370 = true := by
  decide +kernel
def t64369 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64369_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,6,8,3,4] [] [] t64369 = true := by
  decide +kernel
def t64368 : CertTree := (.branch false t103536 [(1,t103537),(3,t103538),(7,t103539)])
theorem t64368_ok : checkTreeNode 11 72 9 [5,0,1,0,2,8,6,0,3,4] [] [] t64368 = true := by
  dsimp only [t64368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103536_ok,t103537_ok,t103538_ok,t103539_ok]
  decide +kernel
def t64367 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64367_ok : checkTreeNode 11 72 9 [5,0,1,8,2,0,6,0,3,4] [] [] t64367 = true := by
  decide +kernel
def t64366 : CertTree := (.advance 1 3 t103535)
theorem t64366_ok : checkTreeNode 11 72 9 [5,8,1,0,2,0,6,0,3,4] [] [] t64366 = true := by
  dsimp only [t64366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103535_ok]
  decide +kernel
def t64365 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64365_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,6,0,3,4] [8] [] t64365 = true := by
  decide +kernel
def t64364 : CertTree := (.branch false t103530 [(1,t103531),(3,t103532),(6,t103533),(7,t103534)])
theorem t64364_ok : checkTreeNode 11 72 9 [5,0,1,0,2,6,0,0,3,4] [] [] t64364 = true := by
  dsimp only [t64364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103530_ok,t103531_ok,t103532_ok,t103533_ok,t103534_ok]
  decide +kernel
def t64363 : CertTree := (.branch false t103525 [(3,t103526),(5,t103527),(6,t103528),(7,t103529)])
theorem t64363_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,0,0,3,5] [] [] t64363 = true := by
  dsimp only [t64363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103525_ok,t103526_ok,t103527_ok,t103528_ok,t103529_ok]
  decide +kernel
def t64362 : CertTree := (.advance 8 10 t103524)
theorem t64362_ok : checkTreeNode 11 72 9 [4,7,1,0,2,0,5,0,3,6] [] [] t64362 = true := by
  dsimp only [t64362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103524_ok]
  decide +kernel
def t33549 : CertTree := (.conflictDup 5 7 7 9)
theorem t33549_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,7,3,6,5] [] [] t33549 = true := by
  decide +kernel
def t33548 : CertTree := (.conflictDup 4 6 7 9)
theorem t33548_ok : checkTreeNode 11 72 8 [4,0,1,0,7,2,0,3,6,5] [] [] t33548 = true := by
  decide +kernel
def t33547 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33547_ok : checkTreeNode 11 72 8 [4,0,1,7,0,2,0,3,6,5] [] [] t33547 = true := by
  decide +kernel
def t33546 : CertTree := (.conflictDup 0 2 8 10)
theorem t33546_ok : checkTreeNode 11 72 8 [4,7,1,0,0,2,0,3,6,5] [] [] t33546 = true := by
  decide +kernel
def t33545 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33545_ok : checkTreeNode 11 72 8 [4,0,1,0,0,2,0,3,6,5] [7] [] t33545 = true := by
  decide +kernel
def t33396 : CertTree := (.branch false t64375 [(1,t64376),(3,t64377),(5,t64378),(7,t64379)])
theorem t33396_ok : checkTreeNode 11 72 8 [6,0,1,0,2,0,5,0,3,4] [] [] t33396 = true := by
  dsimp only [t33396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64375_ok,t64376_ok,t64377_ok,t64378_ok,t64379_ok]
  decide +kernel
def t33395 : CertTree := (.branch false t64370 [(1,t64371),(3,t64372),(5,t64373),(6,t64374)])
theorem t33395_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,0,6,3,4] [] [] t33395 = true := by
  dsimp only [t33395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64370_ok,t64371_ok,t64372_ok,t64373_ok,t64374_ok]
  decide +kernel
def t33394 : CertTree := (.branch false t64365 [(1,t64366),(3,t64367),(5,t64368),(7,t64369)])
theorem t33394_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,6,0,3,4] [] [] t33394 = true := by
  dsimp only [t33394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64365_ok,t64366_ok,t64367_ok,t64368_ok,t64369_ok]
  decide +kernel
def t33393 : CertTree := (.advance 4 6 t64364)
theorem t33393_ok : checkTreeNode 11 72 8 [5,0,1,0,2,6,0,0,3,4] [] [] t33393 = true := by
  dsimp only [t33393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64364_ok]
  decide +kernel
def t33392 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33392_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,7,6,3,5] [] [] t33392 = true := by
  decide +kernel
def t33391 : CertTree := (.conflictDup 4 6 7 9)
theorem t33391_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,0,6,3,5] [] [] t33391 = true := by
  decide +kernel
def t33390 : CertTree := (.conflictDup 2 4 8 10)
theorem t33390_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,0,6,3,5] [] [] t33390 = true := by
  decide +kernel
def t33389 : CertTree := (.conflictDup 1 3 8 10)
theorem t33389_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,0,6,3,5] [] [] t33389 = true := by
  decide +kernel
def t33388 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33388_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,0,6,3,5] [7] [] t33388 = true := by
  decide +kernel
def t33387 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33387_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,6,7,3,5] [] [] t33387 = true := by
  decide +kernel
def t33386 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33386_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,6,0,3,5] [] [] t33386 = true := by
  decide +kernel
def t33385 : CertTree := (.conflictDup 2 4 8 10)
theorem t33385_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,6,0,3,5] [] [] t33385 = true := by
  decide +kernel
def t33384 : CertTree := (.conflictDup 1 3 8 10)
theorem t33384_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,6,0,3,5] [] [] t33384 = true := by
  decide +kernel
def t33383 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33383_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,6,0,3,5] [7] [] t33383 = true := by
  decide +kernel
def t33382 : CertTree := (.advance 8 10 t64363)
theorem t33382_ok : checkTreeNode 11 72 8 [4,6,1,0,2,0,0,0,3,5] [] [] t33382 = true := by
  dsimp only [t33382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64363_ok]
  decide +kernel
def t33381 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33381_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,5,7,3,6] [] [] t33381 = true := by
  decide +kernel
def t33380 : CertTree := (.conflictDup 4 6 8 10)
theorem t33380_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,5,0,3,6] [] [] t33380 = true := by
  decide +kernel
def t33379 : CertTree := (.conflictDup 3 5 8 10)
theorem t33379_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,5,0,3,6] [] [] t33379 = true := by
  decide +kernel
def t33378 : CertTree := (.advance 1 3 t64362)
theorem t33378_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,5,0,3,6] [] [] t33378 = true := by
  dsimp only [t33378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64362_ok]
  decide +kernel
def t33377 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33377_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,5,0,3,6] [7] [] t33377 = true := by
  decide +kernel
def t14634 : CertTree := (.dual 11 [(1,p 0x2a51cc44d1883162082),(1,p 0x39ce34910830e1882)] [])
theorem t14634_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,3,6,4] [] [] t14634 = true := by
  decide +kernel
def t14633 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14633_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,6,3,0,4] [] [] t14633 = true := by
  decide +kernel
def t14632 : CertTree := (.dual 10000 [(909,p 0xa94941528e612728d18831a2882),(455,p 0x5494a01884),(454,p 0x94a41884)] [])
theorem t14632_ok : checkTreeNode 11 72 7 [5,0,1,0,6,2,0,3,0,4] [] [] t14632 = true := by
  decide +kernel
def t14631 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14631_ok : checkTreeNode 11 72 7 [5,0,1,6,0,2,0,3,0,4] [] [] t14631 = true := by
  decide +kernel
def t14630 : CertTree := (.dual 16 [(1,p 0xa94941528e62268c41862083102),(2,p 0x2a52504473986922106)] [])
theorem t14630_ok : checkTreeNode 11 72 7 [5,6,1,0,0,2,0,3,0,4] [] [] t14630 = true := by
  decide +kernel
def t14629 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14629_ok : checkTreeNode 11 72 7 [5,0,1,0,0,2,0,3,0,4] [6] [] t14629 = true := by
  decide +kernel
def t14628 : CertTree := (.branch false t33545 [(1,t33546),(3,t33547),(4,t33548),(6,t33549)])
theorem t14628_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,3,6,5] [] [] t14628 = true := by
  dsimp only [t14628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33545_ok,t33546_ok,t33547_ok,t33548_ok,t33549_ok]
  decide +kernel
def t14627 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14627_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,6,3,0,5] [] [] t14627 = true := by
  decide +kernel
def t14626 : CertTree := (.dual 10000 [(909,p 0xa94941528e612728d18831a2882),(455,p 0x5494a01884),(454,p 0x94a41884)] [])
theorem t14626_ok : checkTreeNode 11 72 7 [4,0,1,0,6,2,0,3,0,5] [] [] t14626 = true := by
  decide +kernel
def t14625 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14625_ok : checkTreeNode 11 72 7 [4,0,1,6,0,2,0,3,0,5] [] [] t14625 = true := by
  decide +kernel
def t14624 : CertTree := (.dual 16 [(1,p 0xa94941528e62268c41862083102),(2,p 0x2a52504473986922106)] [])
theorem t14624_ok : checkTreeNode 11 72 7 [4,6,1,0,0,2,0,3,0,5] [] [] t14624 = true := by
  decide +kernel
def t14623 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14623_ok : checkTreeNode 11 72 7 [4,0,1,0,0,2,0,3,0,5] [6] [] t14623 = true := by
  decide +kernel
def t14487 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14487_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,5,6,3,4] [] [] t14487 = true := by
  decide +kernel
def t14486 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t14486_ok : checkTreeNode 11 72 7 [0,0,1,0,2,6,5,0,3,4] [] [] t14486 = true := by
  decide +kernel
def t14485 : CertTree := (.conflictDup 2 4 8 10)
theorem t14485_ok : checkTreeNode 11 72 7 [0,0,1,6,2,0,5,0,3,4] [] [] t14485 = true := by
  decide +kernel
def t14484 : CertTree := (.conflictDup 1 3 8 10)
theorem t14484_ok : checkTreeNode 11 72 7 [0,6,1,0,2,0,5,0,3,4] [] [] t14484 = true := by
  decide +kernel
def t14483 : CertTree := (.advance 8 10 t33396)
theorem t14483_ok : checkTreeNode 11 72 7 [6,0,1,0,2,0,5,0,3,4] [] [] t14483 = true := by
  dsimp only [t14483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33396_ok]
  decide +kernel
def t14482 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14482_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,5,0,3,4] [6] [] t14482 = true := by
  decide +kernel
def t14481 : CertTree := (.advance 8 10 t33395)
theorem t14481_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,6,3,4] [] [] t14481 = true := by
  dsimp only [t14481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33395_ok]
  decide +kernel
def t14480 : CertTree := (.advance 8 10 t33394)
theorem t14480_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,6,0,3,4] [] [] t14480 = true := by
  dsimp only [t14480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33394_ok]
  decide +kernel
def t14479 : CertTree := (.advance 8 10 t33393)
theorem t14479_ok : checkTreeNode 11 72 7 [5,0,1,0,2,6,0,0,3,4] [] [] t14479 = true := by
  dsimp only [t14479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33393_ok]
  decide +kernel
def t14478 : CertTree := (.conflictDup 2 4 8 10)
theorem t14478_ok : checkTreeNode 11 72 7 [5,0,1,6,2,0,0,0,3,4] [] [] t14478 = true := by
  decide +kernel
def t14477 : CertTree := (.conflictDup 1 3 8 10)
theorem t14477_ok : checkTreeNode 11 72 7 [5,6,1,0,2,0,0,0,3,4] [] [] t14477 = true := by
  decide +kernel
def t14476 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14476_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,0,3,4] [6] [] t14476 = true := by
  decide +kernel
def t14475 : CertTree := (.branch false t33388 [(1,t33389),(3,t33390),(5,t33391),(6,t33392)])
theorem t14475_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,6,3,5] [] [] t14475 = true := by
  dsimp only [t14475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33388_ok,t33389_ok,t33390_ok,t33391_ok,t33392_ok]
  decide +kernel
def t14474 : CertTree := (.branch false t33383 [(1,t33384),(3,t33385),(5,t33386),(7,t33387)])
theorem t14474_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,6,0,3,5] [] [] t14474 = true := by
  dsimp only [t14474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33383_ok,t33384_ok,t33385_ok,t33386_ok,t33387_ok]
  decide +kernel
def t14473 : CertTree := (.conflictDup 4 6 8 10)
theorem t14473_ok : checkTreeNode 11 72 7 [4,0,1,0,2,6,0,0,3,5] [] [] t14473 = true := by
  decide +kernel
def t14472 : CertTree := (.conflictDup 3 5 8 10)
theorem t14472_ok : checkTreeNode 11 72 7 [4,0,1,6,2,0,0,0,3,5] [] [] t14472 = true := by
  decide +kernel
def t14471 : CertTree := (.advance 1 3 t33382)
theorem t14471_ok : checkTreeNode 11 72 7 [4,6,1,0,2,0,0,0,3,5] [] [] t14471 = true := by
  dsimp only [t14471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33382_ok]
  decide +kernel
def t14470 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14470_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,0,3,5] [6] [] t14470 = true := by
  decide +kernel
def t14469 : CertTree := (.branch false t33377 [(1,t33378),(3,t33379),(5,t33380),(7,t33381)])
theorem t14469_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,5,0,3,6] [] [] t14469 = true := by
  dsimp only [t14469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33377_ok,t33378_ok,t33379_ok,t33380_ok,t33381_ok]
  decide +kernel
def t14468 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14468_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,5,6,3,0] [] [] t14468 = true := by
  decide +kernel
def t14467 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14467_ok : checkTreeNode 11 72 7 [4,0,1,0,2,6,5,0,3,0] [] [] t14467 = true := by
  decide +kernel
def t14466 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14466_ok : checkTreeNode 11 72 7 [4,0,1,6,2,0,5,0,3,0] [] [] t14466 = true := by
  decide +kernel
def t14465 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931468c41852082902),(6,p 0x5294)] [])
theorem t14465_ok : checkTreeNode 11 72 7 [4,6,1,0,2,0,5,0,3,0] [] [] t14465 = true := by
  decide +kernel
def t14464 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14464_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,5,0,3,0] [6] [] t14464 = true := by
  decide +kernel
def t4857 : CertTree := (.dual 20 [(1,p 0x54a39899a3106249),(1,p 0x54a39879a3106249),(2,p 0x69221061c7)] [])
theorem t4857_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,3,5,4] [] [] t4857 = true := by
  decide +kernel
def t4856 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e31062cb),(2,p 0xa94940a49c79a2906249),(2,p 0x1529281a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t4856_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,5,3,0,4] [] [] t4856 = true := by
  decide +kernel
def t4855 : CertTree := (.dual 16 [(2,p 0x1529282a41cc20e51a31062c7),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t4855_ok : checkTreeNode 11 72 6 [0,0,1,0,5,2,0,3,0,4] [] [] t4855 = true := by
  decide +kernel
def t4854 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t4854_ok : checkTreeNode 11 72 6 [0,0,1,5,0,2,0,3,0,4] [] [] t4854 = true := by
  decide +kernel
def t4853 : CertTree := (.dual 50 [(1,p 0x1529282a51cc44d18830c4109),(10,p 0x1529282241cc34b1083084107),(2,p 0x25290c5285),(6,p 0xa5285)] [])
theorem t4853_ok : checkTreeNode 11 72 6 [0,5,1,0,0,2,0,3,0,4] [] [] t4853 = true := by
  decide +kernel
def t4852 : CertTree := (.branch false t14629 [(1,t14630),(3,t14631),(4,t14632),(6,t14633),(8,t14634)])
theorem t4852_ok : checkTreeNode 11 72 6 [5,0,1,0,0,2,0,3,0,4] [] [] t4852 = true := by
  dsimp only [t4852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14629_ok,t14630_ok,t14631_ok,t14632_ok,t14633_ok,t14634_ok]
  decide +kernel
def t4851 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e31062cb),(2,p 0x2a525054839879a2906249),(2,p 0xa94940f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t4851_ok : checkTreeNode 11 72 6 [0,0,1,0,0,2,0,3,0,4] [5] [] t4851 = true := by
  decide +kernel
def t4850 : CertTree := (.branch false t14623 [(1,t14624),(3,t14625),(4,t14626),(6,t14627),(8,t14628)])
theorem t4850_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,3,0,5] [] [] t4850 = true := by
  dsimp only [t4850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14623_ok,t14624_ok,t14625_ok,t14626_ok,t14627_ok,t14628_ok]
  decide +kernel
def t4849 : CertTree := (.dual 10001 [(500,p 0x2a529229482a51cc4cd1883122082),(500,p 0x2a529229482a49cc3cd1883122082),(167,p 0x2a529229482239cc34910830e1882),(833,p 0x54a524529034910830e1882)] [])
theorem t4849_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,3,5,0] [] [] t4849 = true := by
  decide +kernel
def t4848 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c44f1883162882),(2,p 0x1554a4a0524e3cd1483122082),(2,p 0x2aa94940d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t4848_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,5,3,0,0] [] [] t4848 = true := by
  decide +kernel
def t4847 : CertTree := (.dual 10000 [(714,p 0x2aa94941528e614728f1c831a3082),(715,p 0x55525280e1882),(3571,p 0x5294)] [])
theorem t4847_ok : checkTreeNode 11 72 6 [4,0,1,0,5,2,0,3,0,0] [] [] t4847 = true := by
  decide +kernel
def t4846 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t4846_ok : checkTreeNode 11 72 6 [4,0,1,5,0,2,0,3,0,0] [] [] t4846 = true := by
  decide +kernel
def t4845 : CertTree := (.dual 10001 [(91,p 0x2aa94941324e62268c41852082902),(1454,p 0x2aa94941120e61a58841842082102),(819,p 0xaaa52504483986922106),(181,p 0xaa64a501ce71a2108),(2728,p 0xa528294a)] [])
theorem t4845_ok : checkTreeNode 11 72 6 [4,5,1,0,0,2,0,3,0,0] [] [] t4845 = true := by
  decide +kernel
def t4844 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t4844_ok : checkTreeNode 11 72 6 [4,0,1,0,0,2,0,3,0,0] [5] [] t4844 = true := by
  decide +kernel
def t4786 : CertTree := (.dual 10004 [(556,p 0x55528c51a31062cb),(555,p 0x4cf18c51629061c7),(278,p 0x44d18c51629061c7),(278,p 0x3cd18c51629061c7),(277,p 0x79a318a1c7)] [])
theorem t4786_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,5,3,4] [] [] t4786 = true := by
  decide +kernel
def t4785 : CertTree := (.branch false t14482 [(0,t14483),(1,t14484),(3,t14485),(5,t14486),(7,t14487)])
theorem t4785_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,5,0,3,4] [] [] t4785 = true := by
  dsimp only [t4785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14482_ok,t14483_ok,t14484_ok,t14485_ok,t14486_ok,t14487_ok]
  decide +kernel
def t4784 : CertTree := (.conflictDup 4 6 8 10)
theorem t4784_ok : checkTreeNode 11 72 6 [0,0,1,0,2,5,0,0,3,4] [] [] t4784 = true := by
  decide +kernel
def t4783 : CertTree := (.conflictDup 3 5 8 10)
theorem t4783_ok : checkTreeNode 11 72 6 [0,0,1,5,2,0,0,0,3,4] [] [] t4783 = true := by
  decide +kernel
def t4782 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(1666,p 0x89e68c6285),(1667,p 0x3)] [])
theorem t4782_ok : checkTreeNode 11 72 6 [0,5,1,0,2,0,0,0,3,4] [] [] t4782 = true := by
  decide +kernel
def t4781 : CertTree := (.branch false t14476 [(1,t14477),(3,t14478),(5,t14479),(6,t14480),(7,t14481)])
theorem t4781_ok : checkTreeNode 11 72 6 [5,0,1,0,2,0,0,0,3,4] [] [] t4781 = true := by
  dsimp only [t4781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14476_ok,t14477_ok,t14478_ok,t14479_ok,t14480_ok,t14481_ok]
  decide +kernel
def t4780 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t4780_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,0,3,4] [5] [] t4780 = true := by
  decide +kernel
def t4779 : CertTree := (.branch false t14470 [(1,t14471),(3,t14472),(5,t14473),(6,t14474),(7,t14475)])
theorem t4779_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,0,3,5] [] [] t4779 = true := by
  dsimp only [t4779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14470_ok,t14471_ok,t14472_ok,t14473_ok,t14474_ok,t14475_ok]
  decide +kernel
def t4778 : CertTree := (.dual 10000 [(789,p 0x2a529229482a992628d1883162882),(264,p 0x2a529229482678c628b14830e1882),(263,p 0x2a529229482268c628b14830e1882),(131,p 0x54a524529044d18c50e1882),(264,p 0x54a52452903cd18c50e1882)] [])
theorem t4778_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,5,3,0] [] [] t4778 = true := by
  decide +kernel
def t4777 : CertTree := (.branch false t14464 [(1,t14465),(3,t14466),(5,t14467),(7,t14468),(9,t14469)])
theorem t4777_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,5,0,3,0] [] [] t4777 = true := by
  dsimp only [t4777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14464_ok,t14465_ok,t14466_ok,t14467_ok,t14468_ok,t14469_ok]
  decide +kernel
def t4776 : CertTree := (.dual 10000 [(714,p 0x2a529255528e614728f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t4776_ok : checkTreeNode 11 72 6 [4,0,1,0,2,5,0,0,3,0] [] [] t4776 = true := by
  decide +kernel
def t4775 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t4775_ok : checkTreeNode 11 72 6 [4,0,1,5,2,0,0,0,3,0] [] [] t4775 = true := by
  decide +kernel
def t4774 : CertTree := (.dual 10002 [(476,p 0x2a52925533c731458a41852082902),(953,p 0x1529492a99e398a2c520c2104),(1428,p 0x2a52924cf3463142108),(1429,p 0x1529491e318c)] [])
theorem t4774_ok : checkTreeNode 11 72 6 [4,5,1,0,2,0,0,0,3,0] [] [] t4774 = true := by
  decide +kernel
def t4773 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t4773_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,0,3,0] [5] [] t4773 = true := by
  decide +kernel
def t1239 : CertTree := (.branch false t4851 [(0,t4852),(1,t4853),(3,t4854),(4,t4855),(6,t4856),(8,t4857)])
theorem t1239_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,3,0,4] [] [] t1239 = true := by
  dsimp only [t1239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4851_ok,t4852_ok,t4853_ok,t4854_ok,t4855_ok,t4856_ok,t4857_ok]
  decide +kernel
def t1238 : CertTree := (.dual 10001 [(667,p 0x54a524529054a39899a3106249),(222,p 0x54a52452904c939869a3106249),(111,p 0x54a524529044839869a3106249),(222,p 0x54a524529044839869221061c7),(778,p 0xa94a48a52069221061c7),(2667,p 0x14a503)] [])
theorem t1238_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,3,4,0] [] [] t1238 = true := by
  decide +kernel
def t1237 : CertTree := (.dual 30 [(1,p 0x555292814938a49889e31062cb),(2,p 0x2aa94940a49c79a2906249),(2,p 0x55529281a29081c7),(1,p 0x152929162108145),(9,p 0x14a503)] [])
theorem t1237_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,4,3,0,0] [] [] t1237 = true := by
  decide +kernel
def t1236 : CertTree := (.dual 10000 [(714,p 0x55529282a51cc28e51e390634d),(715,p 0xaaa4a501c7),(3571,p 0x14a503)] [])
theorem t1236_ok : checkTreeNode 11 72 5 [0,0,1,0,4,2,0,3,0,0] [] [] t1236 = true := by
  decide +kernel
def t1235 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44729031462cb),(2,p 0x55529282a41cc3c62902946249),(2,p 0x2aa94940f1ce61a29481c7),(1,p 0xa94948739c294a145),(9,p 0x14a503)] [])
theorem t1235_ok : checkTreeNode 11 72 5 [0,0,1,4,0,2,0,3,0,0] [] [] t1235 = true := by
  decide +kernel
def t1234 : CertTree := (.dual 16 [(1,p 0x55529282649cc3cd18830c4109),(1,p 0x55529282241cc3c91083084107),(1,p 0x55529281e39cc3491083084107),(1,p 0xa94948f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t1234_ok : checkTreeNode 11 72 5 [0,4,1,0,0,2,0,3,0,0] [] [] t1234 = true := by
  decide +kernel
def t1233 : CertTree := (.branch false t4844 [(1,t4845),(3,t4846),(4,t4847),(6,t4848),(8,t4849),(9,t4850)])
theorem t1233_ok : checkTreeNode 11 72 5 [4,0,1,0,0,2,0,3,0,0] [] [] t1233 = true := by
  dsimp only [t1233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4844_ok,t4845_ok,t4846_ok,t4847_ok,t4848_ok,t4849_ok,t4850_ok]
  decide +kernel
def t1232 : CertTree := (.dual 30 [(1,p 0xaaa525054a39889e31062cb),(2,p 0xaaa525054839879a2906249),(2,p 0x2aa94940f1ce61a29081c7),(1,p 0x2a52521ce7162108145),(9,p 0x14a503)] [])
theorem t1232_ok : checkTreeNode 11 72 5 [0,0,1,0,0,2,0,3,0,0] [4] [] t1232 = true := by
  decide +kernel
def t1215 : CertTree := (.branch false t4780 [(0,t4781),(1,t4782),(3,t4783),(5,t4784),(6,t4785),(7,t4786)])
theorem t1215_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,0,3,4] [] [] t1215 = true := by
  dsimp only [t1215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4780_ok,t4781_ok,t4782_ok,t4783_ok,t4784_ok,t4785_ok,t4786_ok]
  decide +kernel
def t1214 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1214_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,4,3,0] [] [] t1214 = true := by
  decide +kernel
def t1213 : CertTree := (.dual 9998 [(588,p 0x54a524a94839524c51e39062cb),(588,p 0x54a524a94838f1cc5162906247),(1177,p 0x52941c3),(3529,p 0x14a503)] [])
theorem t1213_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,4,0,3,0] [] [] t1213 = true := by
  decide +kernel
def t1212 : CertTree := (.dual 10000 [(714,p 0x54a524aaa51cc28e51e390634d),(715,p 0x54a5244a101c7),(3571,p 0x14a503)] [])
theorem t1212_ok : checkTreeNode 11 72 5 [0,0,1,0,2,4,0,0,3,0] [] [] t1212 = true := by
  decide +kernel
def t1211 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628731031862cb),(2,p 0x2a52925554473143188249),(2,p 0x1529492a79e318a1c7),(1,p 0x1529491e318c145),(9,p 0x14a503)] [])
theorem t1211_ok : checkTreeNode 11 72 5 [0,0,1,4,2,0,0,0,3,0] [] [] t1211 = true := by
  decide +kernel
def t1210 : CertTree := (.dual 10001 [(667,p 0x54a524aaa890628d14830a410b),(666,p 0x54a524aa678e628b14830a4107),(1334,p 0x54a52489e68c6287),(666,p 0x14a503)] [])
theorem t1210_ok : checkTreeNode 11 72 5 [0,4,1,0,2,0,0,0,3,0] [] [] t1210 = true := by
  decide +kernel
def t1209 : CertTree := (.branch false t4773 [(1,t4774),(3,t4775),(5,t4776),(6,t4777),(7,t4778),(9,t4779)])
theorem t1209_ok : checkTreeNode 11 72 5 [4,0,1,0,2,0,0,0,3,0] [] [] t1209 = true := by
  dsimp only [t1209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4773_ok,t4774_ok,t4775_ok,t4776_ok,t4777_ok,t4778_ok,t4779_ok]
  decide +kernel
def t1208 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e31062cb),(2,p 0xa94a4955511cc51a2906249),(2,p 0x2a529254f3c631429081c7),(1,p 0x2a52923c63182108145),(9,p 0x14a503)] [])
theorem t1208_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,0,3,0] [4] [] t1208 = true := by
  decide +kernel
def t218 : CertTree := (.branch false t1232 [(0,t1233),(1,t1234),(3,t1235),(4,t1236),(6,t1237),(8,t1238),(9,t1239)])
theorem t218_ok : checkTreeNode 11 72 4 [0,0,1,0,0,2,0,3,0,0] [] [] t218 = true := by
  dsimp only [t218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1232_ok,t1233_ok,t1234_ok,t1235_ok,t1236_ok,t1237_ok,t1238_ok,t1239_ok]
  decide +kernel
def t217 : CertTree := (.dual 10005 [(556,p 0xaaaa94838a41889e3906349),(1111,p 0xaaa99083884187922106247),(4444,p 0x14a503)] [])
theorem t217_ok : checkTreeNode 11 72 4 [0,0,1,0,0,2,3,0,0,0] [] [] t217 = true := by
  decide +kernel
def t216 : CertTree := (.dual 10000 [(714,p 0xaaaaaa51cc28e51e390634d),(715,p 0xaaa4a101c7),(3571,p 0x14a503)] [])
theorem t216_ok : checkTreeNode 11 72 4 [0,0,1,0,3,2,0,0,0,0] [] [] t216 = true := by
  decide +kernel
def t215 : CertTree := (.dual 10003 [(53,p 0xaaaaaa49cc3c7290394634d),(263,p 0xaaaaaa41cc3c62903146249),(947,p 0xaaaaaa41cc3c62902946249),(53,p 0xaaaaa641cc3c62902946249),(263,p 0xaaaa9e39cc3462902946249),(158,p 0xa94948739c294a145),(316,p 0xa929483),(2947,p 0x14a503)] [])
theorem t215_ok : checkTreeNode 11 72 4 [0,0,1,3,0,2,0,0,0,0] [] [] t215 = true := by
  decide +kernel
def t214 : CertTree := (.dual 16 [(1,p 0xaaaaa649cc3cd18830c4109),(1,p 0xaaaaa241cc3c91083084107),(1,p 0xaaaa9e39cc3491083084107),(1,p 0x55544f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t214_ok : checkTreeNode 11 72 4 [0,3,1,0,0,2,0,0,0,0] [] [] t214 = true := by
  decide +kernel
def t212 : CertTree := (.dual 30 [(1,p 0x1555554a39889e31062cb),(2,p 0x1555554839879a2906249),(2,p 0x55554f1ce61a29081c7),(1,p 0x2a52521ce7162108145),(9,p 0x14a503)] [])
theorem t212_ok : checkTreeNode 11 72 4 [0,0,1,0,0,2,0,0,0,0] [3] [] t212 = true := by
  decide +kernel
def t210 : CertTree := (.branch false t1208 [(0,t1209),(1,t1210),(3,t1211),(5,t1212),(6,t1213),(7,t1214),(9,t1215)])
theorem t210_ok : checkTreeNode 11 72 4 [0,0,1,0,2,0,0,0,3,0] [] [] t210 = true := by
  dsimp only [t210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1208_ok,t1209_ok,t1210_ok,t1211_ok,t1212_ok,t1213_ok,t1214_ok,t1215_ok]
  decide +kernel
end Pure11L72
