import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209707 : CertTree := (.conflictDup 3 6 6 8)
theorem t209707_ok : checkTreeNode 11 72 14 [1,0,4,7,10,2,13,6,3,5] [] [] t209707 = true := by
  decide +kernel
def t209706 : CertTree := (.conflictDup 0 2 7 10)
theorem t209706_ok : checkTreeNode 11 72 14 [1,13,4,7,10,2,0,6,3,5] [] [] t209706 = true := by
  decide +kernel
def t209705 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209705_ok : checkTreeNode 11 72 14 [1,0,4,7,10,2,0,6,3,5] [13] [] t209705 = true := by
  decide +kernel
def t209704 : CertTree := (.conflictDup 1 4 7 10)
theorem t209704_ok : checkTreeNode 11 72 14 [1,11,4,6,0,2,7,13,3,5] [] [] t209704 = true := by
  decide +kernel
def t209703 : CertTree := (.conflictDup 0 4 4 7)
theorem t209703_ok : checkTreeNode 11 72 14 [1,11,4,6,13,2,7,0,3,5] [] [] t209703 = true := by
  decide +kernel
def t209702 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209702_ok : checkTreeNode 11 72 14 [1,11,4,6,0,2,7,0,3,5] [13] [] t209702 = true := by
  decide +kernel
def t209701 : CertTree := (.conflictDup 2 5 6 9)
theorem t209701_ok : checkTreeNode 11 72 14 [1,0,4,7,10,2,13,5,3,6] [] [] t209701 = true := by
  decide +kernel
def t209700 : CertTree := (.conflictDup 0 2 7 10)
theorem t209700_ok : checkTreeNode 11 72 14 [1,13,4,7,10,2,0,5,3,6] [] [] t209700 = true := by
  decide +kernel
def t209699 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209699_ok : checkTreeNode 11 72 14 [1,0,4,7,10,2,0,5,3,6] [13] [] t209699 = true := by
  decide +kernel
def t209698 : CertTree := (.conflictDup 1 4 7 10)
theorem t209698_ok : checkTreeNode 11 72 14 [1,10,4,8,0,2,5,13,3,6] [] [] t209698 = true := by
  decide +kernel
def t209697 : CertTree := (.conflictDup 0 3 4 6)
theorem t209697_ok : checkTreeNode 11 72 14 [1,10,4,8,13,2,5,0,3,6] [] [] t209697 = true := by
  decide +kernel
def t209696 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209696_ok : checkTreeNode 11 72 14 [1,10,4,8,0,2,5,0,3,6] [13] [] t209696 = true := by
  decide +kernel
def t187442 : CertTree := (.branch false t209705 [(1,t209706),(6,t209707)])
theorem t187442_ok : checkTreeNode 11 72 13 [1,0,4,7,10,2,0,6,3,5] [] [] t187442 = true := by
  dsimp only [t187442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209705_ok,t209706_ok,t209707_ok]
  decide +kernel
def t187441 : CertTree := (.branch false t209702 [(4,t209703),(7,t209704)])
theorem t187441_ok : checkTreeNode 11 72 13 [1,11,4,6,0,2,7,0,3,5] [] [] t187441 = true := by
  dsimp only [t187441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209702_ok,t209703_ok,t209704_ok]
  decide +kernel
def t187440 : CertTree := (.branch false t209699 [(1,t209700),(6,t209701)])
theorem t187440_ok : checkTreeNode 11 72 13 [1,0,4,7,10,2,0,5,3,6] [] [] t187440 = true := by
  dsimp only [t187440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209699_ok,t209700_ok,t209701_ok]
  decide +kernel
def t187439 : CertTree := (.branch false t209696 [(4,t209697),(7,t209698)])
theorem t187439_ok : checkTreeNode 11 72 13 [1,10,4,8,0,2,5,0,3,6] [] [] t187439 = true := by
  dsimp only [t187439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209696_ok,t209697_ok,t209698_ok]
  decide +kernel
def t156519 : CertTree := (.advance 4 6 t187442)
theorem t156519_ok : checkTreeNode 11 72 12 [1,0,4,7,10,2,0,6,3,5] [] [] t156519 = true := by
  dsimp only [t156519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187442_ok]
  decide +kernel
def t156518 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t156518_ok : checkTreeNode 11 72 12 [1,0,4,6,0,2,7,11,3,5] [] [] t156518 = true := by
  decide +kernel
def t156517 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t156517_ok : checkTreeNode 11 72 12 [1,0,4,6,11,2,7,0,3,5] [] [] t156517 = true := by
  decide +kernel
def t156516 : CertTree := (.advance 0 2 t187441)
theorem t156516_ok : checkTreeNode 11 72 12 [1,11,4,6,0,2,7,0,3,5] [] [] t156516 = true := by
  dsimp only [t156516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187441_ok]
  decide +kernel
def t156515 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156515_ok : checkTreeNode 11 72 12 [1,0,4,6,0,2,7,0,3,5] [11] [] t156515 = true := by
  decide +kernel
def t156514 : CertTree := (.advance 4 6 t187440)
theorem t156514_ok : checkTreeNode 11 72 12 [1,0,4,7,10,2,0,5,3,6] [] [] t156514 = true := by
  dsimp only [t156514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187440_ok]
  decide +kernel
def t156513 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t156513_ok : checkTreeNode 11 72 12 [1,0,4,0,8,2,5,11,3,6] [] [] t156513 = true := by
  decide +kernel
def t156512 : CertTree := (.conflictDup 2 4 4 7)
theorem t156512_ok : checkTreeNode 11 72 12 [1,0,4,11,8,2,5,0,3,6] [] [] t156512 = true := by
  decide +kernel
def t156511 : CertTree := (.conflictDup 1 3 4 7)
theorem t156511_ok : checkTreeNode 11 72 12 [1,11,4,0,8,2,5,0,3,6] [] [] t156511 = true := by
  decide +kernel
def t156510 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t156510_ok : checkTreeNode 11 72 12 [1,0,4,0,8,2,5,0,3,6] [11] [] t156510 = true := by
  decide +kernel
def t156509 : CertTree := (.advance 2 4 t187439)
theorem t156509_ok : checkTreeNode 11 72 12 [1,10,4,8,0,2,5,0,3,6] [] [] t156509 = true := by
  dsimp only [t156509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187439_ok]
  decide +kernel
def t156508 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t156508_ok : checkTreeNode 11 72 12 [1,0,4,0,5,2,8,11,3,6] [] [] t156508 = true := by
  decide +kernel
def t156507 : CertTree := (.conflictDup 2 4 4 7)
theorem t156507_ok : checkTreeNode 11 72 12 [1,0,4,11,5,2,8,0,3,6] [] [] t156507 = true := by
  decide +kernel
def t156506 : CertTree := (.conflictDup 1 3 4 7)
theorem t156506_ok : checkTreeNode 11 72 12 [1,11,4,0,5,2,8,0,3,6] [] [] t156506 = true := by
  decide +kernel
def t156505 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t156505_ok : checkTreeNode 11 72 12 [1,0,4,0,5,2,8,0,3,6] [11] [] t156505 = true := by
  decide +kernel
def t119373 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119373_ok : checkTreeNode 11 72 11 [1,0,4,7,0,2,10,6,3,5] [] [] t119373 = true := by
  decide +kernel
def t119372 : CertTree := (.advance 2 4 t156519)
theorem t119372_ok : checkTreeNode 11 72 11 [1,0,4,7,10,2,0,6,3,5] [] [] t119372 = true := by
  dsimp only [t119372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156519_ok]
  decide +kernel
def t119371 : CertTree := (.conflictDup 1 3 7 10)
theorem t119371_ok : checkTreeNode 11 72 11 [1,10,4,7,0,2,0,6,3,5] [] [] t119371 = true := by
  decide +kernel
def t119370 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119370_ok : checkTreeNode 11 72 11 [1,0,4,7,0,2,0,6,3,5] [10] [] t119370 = true := by
  decide +kernel
def t119369 : CertTree := (.branch false t156515 [(1,t156516),(4,t156517),(7,t156518)])
theorem t119369_ok : checkTreeNode 11 72 11 [1,0,4,6,0,2,7,0,3,5] [] [] t119369 = true := by
  dsimp only [t119369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156515_ok,t156516_ok,t156517_ok,t156518_ok]
  decide +kernel
def t119368 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119368_ok : checkTreeNode 11 72 11 [1,0,4,7,0,2,10,5,3,6] [] [] t119368 = true := by
  decide +kernel
def t119367 : CertTree := (.advance 2 4 t156514)
theorem t119367_ok : checkTreeNode 11 72 11 [1,0,4,7,10,2,0,5,3,6] [] [] t119367 = true := by
  dsimp only [t119367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156514_ok]
  decide +kernel
def t119366 : CertTree := (.conflictDup 1 3 7 10)
theorem t119366_ok : checkTreeNode 11 72 11 [1,10,4,7,0,2,0,5,3,6] [] [] t119366 = true := by
  decide +kernel
def t119365 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119365_ok : checkTreeNode 11 72 11 [1,0,4,7,0,2,0,5,3,6] [10] [] t119365 = true := by
  decide +kernel
def t119364 : CertTree := (.branch false t156510 [(1,t156511),(3,t156512),(7,t156513)])
theorem t119364_ok : checkTreeNode 11 72 11 [1,0,4,0,8,2,5,0,3,6] [] [] t119364 = true := by
  dsimp only [t119364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156510_ok,t156511_ok,t156512_ok,t156513_ok]
  decide +kernel
def t119363 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119363_ok : checkTreeNode 11 72 11 [1,0,4,8,0,2,5,10,3,6] [] [] t119363 = true := by
  decide +kernel
def t119362 : CertTree := (.conflictDup 2 4 4 6)
theorem t119362_ok : checkTreeNode 11 72 11 [1,0,4,8,10,2,5,0,3,6] [] [] t119362 = true := by
  decide +kernel
def t119361 : CertTree := (.advance 0 2 t156509)
theorem t119361_ok : checkTreeNode 11 72 11 [1,10,4,8,0,2,5,0,3,6] [] [] t119361 = true := by
  dsimp only [t119361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156509_ok]
  decide +kernel
def t119360 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t119360_ok : checkTreeNode 11 72 11 [1,0,4,8,0,2,5,0,3,6] [10] [] t119360 = true := by
  decide +kernel
def t119359 : CertTree := (.conflictDup 4 7 7 10)
theorem t119359_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,10,8,3,6] [] [] t119359 = true := by
  decide +kernel
def t119358 : CertTree := (.conflictDup 3 6 7 10)
theorem t119358_ok : checkTreeNode 11 72 11 [1,0,4,10,5,2,0,8,3,6] [] [] t119358 = true := by
  decide +kernel
def t119357 : CertTree := (.conflictDup 0 2 7 9)
theorem t119357_ok : checkTreeNode 11 72 11 [1,10,4,0,5,2,0,8,3,6] [] [] t119357 = true := by
  decide +kernel
def t119356 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t119356_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,0,8,3,6] [10] [] t119356 = true := by
  decide +kernel
def t119355 : CertTree := (.branch false t156505 [(1,t156506),(3,t156507),(7,t156508)])
theorem t119355_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,8,0,3,6] [] [] t119355 = true := by
  dsimp only [t119355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156505_ok,t156506_ok,t156507_ok,t156508_ok]
  decide +kernel
def t119354 : CertTree := (.conflictDup 4 7 7 10)
theorem t119354_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,10,6,3,8] [] [] t119354 = true := by
  decide +kernel
def t119353 : CertTree := (.conflictDup 3 6 7 10)
theorem t119353_ok : checkTreeNode 11 72 11 [1,0,4,10,5,2,0,6,3,8] [] [] t119353 = true := by
  decide +kernel
def t119352 : CertTree := (.conflictDup 0 2 8 10)
theorem t119352_ok : checkTreeNode 11 72 11 [1,10,4,0,5,2,0,6,3,8] [] [] t119352 = true := by
  decide +kernel
def t119351 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t119351_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,0,6,3,8] [10] [] t119351 = true := by
  decide +kernel
def t80936 : CertTree := (.branch false t119370 [(1,t119371),(4,t119372),(6,t119373)])
theorem t80936_ok : checkTreeNode 11 72 10 [1,0,4,7,0,2,0,6,3,5] [] [] t80936 = true := by
  dsimp only [t80936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119370_ok,t119371_ok,t119372_ok,t119373_ok]
  decide +kernel
def t80935 : CertTree := (.advance 2 4 t119369)
theorem t80935_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,7,0,3,5] [] [] t80935 = true := by
  dsimp only [t80935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119369_ok]
  decide +kernel
def t80934 : CertTree := (.branch false t119365 [(1,t119366),(4,t119367),(6,t119368)])
theorem t80934_ok : checkTreeNode 11 72 10 [1,0,4,7,0,2,0,5,3,6] [] [] t80934 = true := by
  dsimp only [t80934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119365_ok,t119366_ok,t119367_ok,t119368_ok]
  decide +kernel
def t80933 : CertTree := (.advance 4 6 t119364)
theorem t80933_ok : checkTreeNode 11 72 10 [1,0,4,0,8,2,5,0,3,6] [] [] t80933 = true := by
  dsimp only [t80933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119364_ok]
  decide +kernel
def t80932 : CertTree := (.branch false t119360 [(1,t119361),(4,t119362),(7,t119363)])
theorem t80932_ok : checkTreeNode 11 72 10 [1,0,4,8,0,2,5,0,3,6] [] [] t80932 = true := by
  dsimp only [t80932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119360_ok,t119361_ok,t119362_ok,t119363_ok]
  decide +kernel
def t80931 : CertTree := (.branch false t119356 [(1,t119357),(3,t119358),(6,t119359)])
theorem t80931_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,0,8,3,6] [] [] t80931 = true := by
  dsimp only [t80931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119356_ok,t119357_ok,t119358_ok,t119359_ok]
  decide +kernel
def t80930 : CertTree := (.advance 5 7 t119355)
theorem t80930_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,8,0,3,6] [] [] t80930 = true := by
  dsimp only [t80930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119355_ok]
  decide +kernel
def t80929 : CertTree := (.branch false t119351 [(1,t119352),(3,t119353),(6,t119354)])
theorem t80929_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,0,6,3,8] [] [] t80929 = true := by
  dsimp only [t80929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119351_ok,t119352_ok,t119353_ok,t119354_ok]
  decide +kernel
def t47259 : CertTree := (.advance 7 9 t80936)
theorem t47259_ok : checkTreeNode 11 72 9 [1,0,4,7,0,2,0,6,3,5] [] [] t47259 = true := by
  dsimp only [t47259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80936_ok]
  decide +kernel
def t47258 : CertTree := (.advance 5 7 t80935)
theorem t47258_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,7,0,3,5] [] [] t47258 = true := by
  dsimp only [t47258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80935_ok]
  decide +kernel
def t47257 : CertTree := (.advance 8 10 t80934)
theorem t47257_ok : checkTreeNode 11 72 9 [1,0,4,7,0,2,0,5,3,6] [] [] t47257 = true := by
  dsimp only [t47257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80934_ok]
  decide +kernel
def t47256 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47256_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,5,8,3,6] [] [] t47256 = true := by
  decide +kernel
def t47255 : CertTree := (.advance 8 10 t80933)
theorem t47255_ok : checkTreeNode 11 72 9 [1,0,4,0,8,2,5,0,3,6] [] [] t47255 = true := by
  dsimp only [t47255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80933_ok]
  decide +kernel
def t47254 : CertTree := (.advance 8 10 t80932)
theorem t47254_ok : checkTreeNode 11 72 9 [1,0,4,8,0,2,5,0,3,6] [] [] t47254 = true := by
  dsimp only [t47254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80932_ok]
  decide +kernel
def t47253 : CertTree := (.conflictDup 0 2 8 10)
theorem t47253_ok : checkTreeNode 11 72 9 [1,8,4,0,0,2,5,0,3,6] [] [] t47253 = true := by
  decide +kernel
def t47252 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t47252_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,5,0,3,6] [8] [] t47252 = true := by
  decide +kernel
def t47251 : CertTree := (.advance 8 10 t80931)
theorem t47251_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,8,3,6] [] [] t47251 = true := by
  dsimp only [t47251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80931_ok]
  decide +kernel
def t47250 : CertTree := (.advance 8 10 t80930)
theorem t47250_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,8,0,3,6] [] [] t47250 = true := by
  dsimp only [t47250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80930_ok]
  decide +kernel
def t47249 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t47249_ok : checkTreeNode 11 72 9 [1,0,4,8,5,2,0,0,3,6] [] [] t47249 = true := by
  decide +kernel
def t47248 : CertTree := (.conflictDup 0 2 8 10)
theorem t47248_ok : checkTreeNode 11 72 9 [1,8,4,0,5,2,0,0,3,6] [] [] t47248 = true := by
  decide +kernel
def t47247 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47247_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,0,3,6] [8] [] t47247 = true := by
  decide +kernel
def t47246 : CertTree := (.advance 7 9 t80929)
theorem t47246_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,6,3,8] [] [] t47246 = true := by
  dsimp only [t47246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80929_ok]
  decide +kernel
def t47245 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t47245_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,8,6,3,0] [] [] t47245 = true := by
  decide +kernel
def t47244 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t47244_ok : checkTreeNode 11 72 9 [1,0,4,8,5,2,0,6,3,0] [] [] t47244 = true := by
  decide +kernel
def t47243 : CertTree := (.conflictDup 0 2 7 9)
theorem t47243_ok : checkTreeNode 11 72 9 [1,8,4,0,5,2,0,6,3,0] [] [] t47243 = true := by
  decide +kernel
def t47242 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t47242_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,6,3,0] [8] [] t47242 = true := by
  decide +kernel
def t23686 : CertTree := (.conflictDup 5 7 7 9)
theorem t23686_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,7,6,3,5] [] [] t23686 = true := by
  decide +kernel
def t23685 : CertTree := (.conflictDup 4 6 7 9)
theorem t23685_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,0,6,3,5] [] [] t23685 = true := by
  decide +kernel
def t23684 : CertTree := (.advance 8 10 t47259)
theorem t23684_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,0,6,3,5] [] [] t23684 = true := by
  dsimp only [t23684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47259_ok]
  decide +kernel
def t23683 : CertTree := (.conflictDup 0 2 8 10)
theorem t23683_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,0,6,3,5] [] [] t23683 = true := by
  decide +kernel
def t23682 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23682_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,0,6,3,5] [7] [] t23682 = true := by
  decide +kernel
def t23681 : CertTree := (.conflictDup 2 4 7 9)
theorem t23681_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,0,7,3,5] [] [] t23681 = true := by
  decide +kernel
def t23680 : CertTree := (.advance 8 10 t47258)
theorem t23680_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,7,0,3,5] [] [] t23680 = true := by
  dsimp only [t23680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47258_ok]
  decide +kernel
def t23679 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t23679_ok : checkTreeNode 11 72 8 [1,0,4,6,7,2,0,0,3,5] [] [] t23679 = true := by
  decide +kernel
def t23678 : CertTree := (.conflictDup 0 2 8 10)
theorem t23678_ok : checkTreeNode 11 72 8 [1,7,4,6,0,2,0,0,3,5] [] [] t23678 = true := by
  decide +kernel
def t23677 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23677_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,0,0,3,5] [7] [] t23677 = true := by
  decide +kernel
def t23676 : CertTree := (.conflictDup 5 7 8 10)
theorem t23676_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,7,5,3,6] [] [] t23676 = true := by
  decide +kernel
def t23675 : CertTree := (.conflictDup 4 6 8 10)
theorem t23675_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,0,5,3,6] [] [] t23675 = true := by
  decide +kernel
def t23674 : CertTree := (.advance 7 9 t47257)
theorem t23674_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,0,5,3,6] [] [] t23674 = true := by
  dsimp only [t23674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47257_ok]
  decide +kernel
def t23673 : CertTree := (.conflictDup 0 2 7 9)
theorem t23673_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,0,5,3,6] [] [] t23673 = true := by
  decide +kernel
def t23672 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23672_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,0,5,3,6] [7] [] t23672 = true := by
  decide +kernel
def t23671 : CertTree := (.branch false t47252 [(1,t47253),(3,t47254),(4,t47255),(7,t47256)])
theorem t23671_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,5,0,3,6] [] [] t23671 = true := by
  dsimp only [t23671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47252_ok,t47253_ok,t47254_ok,t47255_ok,t47256_ok]
  decide +kernel
def t23670 : CertTree := (.branch false t47247 [(1,t47248),(3,t47249),(6,t47250),(7,t47251)])
theorem t23670_ok : checkTreeNode 11 72 8 [1,0,4,0,5,2,0,0,3,6] [] [] t23670 = true := by
  dsimp only [t23670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47247_ok,t47248_ok,t47249_ok,t47250_ok,t47251_ok]
  decide +kernel
def t23669 : CertTree := (.branch false t47242 [(1,t47243),(3,t47244),(6,t47245),(9,t47246)])
theorem t23669_ok : checkTreeNode 11 72 8 [1,0,4,0,5,2,0,6,3,0] [] [] t23669 = true := by
  dsimp only [t23669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47242_ok,t47243_ok,t47244_ok,t47245_ok,t47246_ok]
  decide +kernel
def t9279 : CertTree := (.branch false t23682 [(1,t23683),(3,t23684),(4,t23685),(6,t23686)])
theorem t9279_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,6,3,5] [] [] t9279 = true := by
  dsimp only [t9279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23682_ok,t23683_ok,t23684_ok,t23685_ok,t23686_ok]
  decide +kernel
def t9278 : CertTree := (.conflictDup 5 7 8 10)
theorem t9278_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,6,0,3,5] [] [] t9278 = true := by
  decide +kernel
def t9277 : CertTree := (.conflictDup 4 6 8 10)
theorem t9277_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,0,0,3,5] [] [] t9277 = true := by
  decide +kernel
def t9276 : CertTree := (.branch false t23677 [(1,t23678),(4,t23679),(6,t23680),(7,t23681)])
theorem t9276_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,0,0,3,5] [] [] t9276 = true := by
  dsimp only [t9276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23677_ok,t23678_ok,t23679_ok,t23680_ok,t23681_ok]
  decide +kernel
def t9275 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t9275_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,0,0,3,5] [] [] t9275 = true := by
  decide +kernel
def t9274 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t9274_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,0,3,5] [6] [] t9274 = true := by
  decide +kernel
def t9273 : CertTree := (.branch false t23672 [(1,t23673),(3,t23674),(4,t23675),(6,t23676)])
theorem t9273_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,5,3,6] [] [] t9273 = true := by
  dsimp only [t9273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23672_ok,t23673_ok,t23674_ok,t23675_ok,t23676_ok]
  decide +kernel
def t9272 : CertTree := (.conflictDup 5 7 7 9)
theorem t9272_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,6,5,3,0] [] [] t9272 = true := by
  decide +kernel
def t9271 : CertTree := (.conflictDup 4 6 7 9)
theorem t9271_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,0,5,3,0] [] [] t9271 = true := by
  decide +kernel
def t9270 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t9270_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,0,5,3,0] [] [] t9270 = true := by
  decide +kernel
def t9269 : CertTree := (.dual 10002 [(385,p 0x15294914a41324e61e68c41842082102),(1153,p 0x54a52452904c83986922106),(385,p 0x54a52452904483986922106),(1731,p 0x54a5246922106),(384,p 0x1529491a2108)] [])
theorem t9269_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,0,5,3,0] [] [] t9269 = true := by
  decide +kernel
def t9268 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t9268_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,5,3,0] [6] [] t9268 = true := by
  decide +kernel
def t9267 : CertTree := (.advance 5 7 t23671)
theorem t9267_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,5,0,3,6] [] [] t9267 = true := by
  dsimp only [t9267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23671_ok]
  decide +kernel
def t9266 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9266_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,5,6,3,0] [] [] t9266 = true := by
  decide +kernel
def t9265 : CertTree := (.dual 9998 [(637,p 0x1529492a520e290614828f1c831a3082),(196,p 0x54a524a94838a418520a1c840e1882),(294,p 0x2a529210840a1082),(1128,p 0x1529490a1082)] [])
theorem t9265_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,5,0,3,0] [] [] t9265 = true := by
  decide +kernel
def t9264 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t9264_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,5,0,3,0] [] [] t9264 = true := by
  decide +kernel
def t9263 : CertTree := (.conflictDup 0 2 5 7)
theorem t9263_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,5,0,3,0] [] [] t9263 = true := by
  decide +kernel
def t9262 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9262_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,5,0,3,0] [6] [] t9262 = true := by
  decide +kernel
def t9261 : CertTree := (.advance 4 6 t23670)
theorem t9261_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,0,3,6] [] [] t9261 = true := by
  dsimp only [t9261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23670_ok]
  decide +kernel
def t9260 : CertTree := (.advance 4 6 t23669)
theorem t9260_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,6,3,0] [] [] t9260 = true := by
  dsimp only [t9260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23669_ok]
  decide +kernel
def t9259 : CertTree := (.dual 9998 [(637,p 0x1529492a520e290614828f1c831a3082),(196,p 0x54a524a94838a418520a1c840e1882),(294,p 0x2a529210840a1082),(1128,p 0x1529490a1082)] [])
theorem t9259_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,6,0,3,0] [] [] t9259 = true := by
  decide +kernel
def t9258 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t9258_ok : checkTreeNode 11 72 7 [1,0,4,6,5,2,0,0,3,0] [] [] t9258 = true := by
  decide +kernel
def t9257 : CertTree := (.conflictDup 0 2 4 6)
theorem t9257_ok : checkTreeNode 11 72 7 [1,6,4,0,5,2,0,0,3,0] [] [] t9257 = true := by
  decide +kernel
def t9256 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t9256_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,0,3,0] [6] [] t9256 = true := by
  decide +kernel
def t9255 : CertTree := (.conflictDup 2 4 8 10)
theorem t9255_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,0,0,3,6] [] [] t9255 = true := by
  decide +kernel
def t9254 : CertTree := (.conflictDup 2 4 7 9)
theorem t9254_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,0,6,3,0] [] [] t9254 = true := by
  decide +kernel
def t9253 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t9253_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,6,0,3,0] [] [] t9253 = true := by
  decide +kernel
def t9252 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t9252_ok : checkTreeNode 11 72 7 [1,0,4,5,6,2,0,0,3,0] [] [] t9252 = true := by
  decide +kernel
def t9251 : CertTree := (.dual 8 [(1,p 0x2a52924cf1ce61a2948),(2,p 0xa94a4933c7398314a),(1,p 0xa94a4933c7398294a)] [])
theorem t9251_ok : checkTreeNode 11 72 7 [1,6,4,5,0,2,0,0,3,0] [] [] t9251 = true := by
  decide +kernel
def t9250 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9250_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,0,0,3,0] [6] [] t9250 = true := by
  decide +kernel
def t2820 : CertTree := (.branch false t9274 [(1,t9275),(3,t9276),(4,t9277),(6,t9278),(7,t9279)])
theorem t2820_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,0,3,5] [] [] t2820 = true := by
  dsimp only [t2820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9274_ok,t9275_ok,t9276_ok,t9277_ok,t9278_ok,t9279_ok]
  decide +kernel
def t2819 : CertTree := (.branch false t9268 [(1,t9269),(3,t9270),(4,t9271),(6,t9272),(9,t9273)])
theorem t2819_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,5,3,0] [] [] t2819 = true := by
  dsimp only [t2819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9268_ok,t9269_ok,t9270_ok,t9271_ok,t9272_ok,t9273_ok]
  decide +kernel
def t2818 : CertTree := (.branch false t9262 [(1,t9263),(3,t9264),(4,t9265),(7,t9266),(9,t9267)])
theorem t2818_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,5,0,3,0] [] [] t2818 = true := by
  dsimp only [t2818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9262_ok,t9263_ok,t9264_ok,t9265_ok,t9266_ok,t9267_ok]
  decide +kernel
def t2817 : CertTree := (.branch false t9256 [(1,t9257),(3,t9258),(6,t9259),(7,t9260),(9,t9261)])
theorem t2817_ok : checkTreeNode 11 72 6 [1,0,4,0,5,2,0,0,3,0] [] [] t2817 = true := by
  dsimp only [t2817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9256_ok,t9257_ok,t9258_ok,t9259_ok,t9260_ok,t9261_ok]
  decide +kernel
def t2816 : CertTree := (.branch false t9250 [(1,t9251),(4,t9252),(6,t9253),(7,t9254),(9,t9255)])
theorem t2816_ok : checkTreeNode 11 72 6 [1,0,4,5,0,2,0,0,3,0] [] [] t2816 = true := by
  dsimp only [t2816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9250_ok,t9251_ok,t9252_ok,t9253_ok,t9254_ok,t9255_ok]
  decide +kernel
def t2815 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t2815_ok : checkTreeNode 11 72 6 [1,5,4,0,0,2,0,0,3,0] [] [] t2815 = true := by
  decide +kernel
def t2814 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t2814_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,0,3,0] [5] [] t2814 = true := by
  decide +kernel
def t605 : CertTree := (.branch false t2814 [(1,t2815),(3,t2816),(4,t2817),(6,t2818),(7,t2819),(9,t2820)])
theorem t605_ok : checkTreeNode 11 72 5 [1,0,4,0,0,2,0,0,3,0] [] [] t605 = true := by
  dsimp only [t605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2814_ok,t2815_ok,t2816_ok,t2817_ok,t2818_ok,t2819_ok,t2820_ok]
  decide +kernel
end Pure11L72
