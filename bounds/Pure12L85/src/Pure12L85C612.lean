import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206589 : CertTree := (.dual 5000 [(682,p 0x122082),(227,p 0xe1882)] [])
theorem t206589_ok : checkTreeNode 12 85 15 [1,0,8,4,14,7,10,13,6,3,2] [] [] t206589 = true := by
  decide +kernel
def t206588 : CertTree := (.conflictDup 1 3 7 10)
theorem t206588_ok : checkTreeNode 12 85 15 [1,14,8,4,0,7,10,13,6,3,2] [] [] t206588 = true := by
  decide +kernel
def t206587 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t206587_ok : checkTreeNode 12 85 15 [1,0,8,4,0,7,10,13,6,3,2] [14] [] t206587 = true := by
  decide +kernel
def t197330 : CertTree := (.dual 5001 [(682,p 0x1e314818a3122082),(227,p 0x14a50e1882)] [])
theorem t197330_ok : checkTreeNode 12 85 14 [1,0,8,4,0,10,7,13,6,3,2] [] [] t197330 = true := by
  decide +kernel
def t197329 : CertTree := (.conflictDup 3 5 5 7)
theorem t197329_ok : checkTreeNode 12 85 14 [1,0,8,4,13,10,7,0,6,3,2] [] [] t197329 = true := by
  decide +kernel
def t197328 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t197328_ok : checkTreeNode 12 85 14 [1,13,8,4,0,10,7,0,6,3,2] [] [] t197328 = true := by
  decide +kernel
def t197327 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t197327_ok : checkTreeNode 12 85 14 [1,0,8,4,0,10,7,0,6,3,2] [13] [] t197327 = true := by
  decide +kernel
def t197326 : CertTree := (.branch false t206587 [(1,t206588),(4,t206589)])
theorem t197326_ok : checkTreeNode 12 85 14 [1,0,8,4,0,7,10,13,6,3,2] [] [] t197326 = true := by
  dsimp only [t197326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206587_ok,t206588_ok,t206589_ok]
  decide +kernel
def t197325 : CertTree := (.conflictDup 3 5 5 7)
theorem t197325_ok : checkTreeNode 12 85 14 [1,0,8,4,13,7,10,0,6,3,2] [] [] t197325 = true := by
  decide +kernel
def t197324 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t197324_ok : checkTreeNode 12 85 14 [1,13,8,4,0,7,10,0,6,3,2] [] [] t197324 = true := by
  decide +kernel
def t197323 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t197323_ok : checkTreeNode 12 85 14 [1,0,8,4,0,7,10,0,6,3,2] [13] [] t197323 = true := by
  decide +kernel
def t177547 : CertTree := (.branch false t197327 [(1,t197328),(4,t197329),(7,t197330)])
theorem t177547_ok : checkTreeNode 12 85 13 [1,0,8,4,0,10,7,0,6,3,2] [] [] t177547 = true := by
  dsimp only [t177547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197327_ok,t197328_ok,t197329_ok,t197330_ok]
  decide +kernel
def t177546 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t177546_ok : checkTreeNode 12 85 13 [1,0,10,4,0,7,8,12,6,3,2] [] [] t177546 = true := by
  decide +kernel
def t177545 : CertTree := (.dual 16 [(1,p 0x2e5a0e2906122082),(5,p 0x21080a1082)] [])
theorem t177545_ok : checkTreeNode 12 85 13 [1,0,10,4,12,7,8,0,6,3,2] [] [] t177545 = true := by
  decide +kernel
def t177544 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t177544_ok : checkTreeNode 12 85 13 [1,12,10,4,0,7,8,0,6,3,2] [] [] t177544 = true := by
  decide +kernel
def t177543 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t177543_ok : checkTreeNode 12 85 13 [1,0,10,4,0,7,8,0,6,3,2] [12] [] t177543 = true := by
  decide +kernel
def t177542 : CertTree := (.branch false t197323 [(1,t197324),(4,t197325),(7,t197326)])
theorem t177542_ok : checkTreeNode 12 85 13 [1,0,8,4,0,7,10,0,6,3,2] [] [] t177542 = true := by
  dsimp only [t177542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197323_ok,t197324_ok,t197325_ok,t197326_ok]
  decide +kernel
def t144620 : CertTree := (.advance 2 4 t177547)
theorem t144620_ok : checkTreeNode 12 85 12 [1,0,8,4,0,10,7,0,6,3,2] [] [] t144620 = true := by
  dsimp only [t144620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177547_ok]
  decide +kernel
def t144619 : CertTree := (.branch false t177543 [(1,t177544),(4,t177545),(7,t177546)])
theorem t144619_ok : checkTreeNode 12 85 12 [1,0,10,4,0,7,8,0,6,3,2] [] [] t144619 = true := by
  dsimp only [t144619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177543_ok,t177544_ok,t177545_ok,t177546_ok]
  decide +kernel
def t144618 : CertTree := (.advance 2 4 t177542)
theorem t144618_ok : checkTreeNode 12 85 12 [1,0,8,4,0,7,10,0,6,3,2] [] [] t144618 = true := by
  dsimp only [t144618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177542_ok]
  decide +kernel
def t105486 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t105486_ok : checkTreeNode 12 85 11 [1,0,0,4,0,8,7,10,6,3,2] [] [] t105486 = true := by
  decide +kernel
def t105485 : CertTree := (.dual 9998 [(833,p 0xb9683884185922082),(1667,p 0x842048a1082),(833,p 0x842038a1082)] [])
theorem t105485_ok : checkTreeNode 12 85 11 [1,0,0,4,10,8,7,0,6,3,2] [] [] t105485 = true := by
  decide +kernel
def t105484 : CertTree := (.dual 9998 [(714,p 0x2e5a0e25061e394818a3122082),(1429,p 0x10840b14a40a1082),(1428,p 0x421014a50a1082)] [])
theorem t105484_ok : checkTreeNode 12 85 11 [1,0,10,4,0,8,7,0,6,3,2] [] [] t105484 = true := by
  decide +kernel
def t105483 : CertTree := (.conflictDup 0 2 8 11)
theorem t105483_ok : checkTreeNode 12 85 11 [1,10,0,4,0,8,7,0,6,3,2] [] [] t105483 = true := by
  decide +kernel
def t105482 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t105482_ok : checkTreeNode 12 85 11 [1,0,0,4,0,8,7,0,6,3,2] [10] [] t105482 = true := by
  decide +kernel
def t105481 : CertTree := (.dual 10001 [(234,p 0xb8e62873106922082),(351,p 0x78e62863105922082),(351,p 0x78e628631058e1882),(204,p 0x78e628631048e1882),(410,p 0x3c631448e1882),(146,p 0x3c631448a1082),(29,p 0x3c631438a1082),(1140,p 0x631838a1082)] [])
theorem t105481_ok : checkTreeNode 12 85 11 [1,0,0,4,8,0,7,10,6,3,2] [] [] t105481 = true := by
  decide +kernel
def t105480 : CertTree := (.dual 9998 [(833,p 0xb9683884185922082),(1667,p 0x842048a1082),(833,p 0x842038a1082)] [])
theorem t105480_ok : checkTreeNode 12 85 11 [1,0,0,4,8,10,7,0,6,3,2] [] [] t105480 = true := by
  decide +kernel
def t105479 : CertTree := (.dual 10000 [(556,p 0x2e5a0e44731439881cc3162882),(555,p 0x2e5a0e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t105479_ok : checkTreeNode 12 85 11 [1,0,10,4,8,0,7,0,6,3,2] [] [] t105479 = true := by
  decide +kernel
def t105478 : CertTree := (.conflictDup 0 2 8 11)
theorem t105478_ok : checkTreeNode 12 85 11 [1,10,0,4,8,0,7,0,6,3,2] [] [] t105478 = true := by
  decide +kernel
def t105477 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t105477_ok : checkTreeNode 12 85 11 [1,0,0,4,8,0,7,0,6,3,2] [10] [] t105477 = true := by
  decide +kernel
def t105476 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t105476_ok : checkTreeNode 12 85 11 [1,0,8,4,0,0,7,10,6,3,2] [] [] t105476 = true := by
  decide +kernel
def t105475 : CertTree := (.advance 8 11 t144620)
theorem t105475_ok : checkTreeNode 12 85 11 [1,0,8,4,0,10,7,0,6,3,2] [] [] t105475 = true := by
  dsimp only [t105475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144620_ok]
  decide +kernel
def t105474 : CertTree := (.dual 10000 [(556,p 0x2e5a0e44731439881cc3162882),(555,p 0x2e5a0e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t105474_ok : checkTreeNode 12 85 11 [1,0,8,4,10,0,7,0,6,3,2] [] [] t105474 = true := by
  decide +kernel
def t105473 : CertTree := (.conflictDup 0 2 8 11)
theorem t105473_ok : checkTreeNode 12 85 11 [1,10,8,4,0,0,7,0,6,3,2] [] [] t105473 = true := by
  decide +kernel
def t105472 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t105472_ok : checkTreeNode 12 85 11 [1,0,8,4,0,0,7,0,6,3,2] [10] [] t105472 = true := by
  decide +kernel
def t105471 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t105471_ok : checkTreeNode 12 85 11 [1,0,0,4,0,7,8,10,6,3,2] [] [] t105471 = true := by
  decide +kernel
def t105470 : CertTree := (.dual 8 [(1,p 0x5c841c48a1082),(3,p 0x842048a1082)] [])
theorem t105470_ok : checkTreeNode 12 85 11 [1,0,0,4,10,7,8,0,6,3,2] [] [] t105470 = true := by
  decide +kernel
def t105469 : CertTree := (.advance 8 11 t144619)
theorem t105469_ok : checkTreeNode 12 85 11 [1,0,10,4,0,7,8,0,6,3,2] [] [] t105469 = true := by
  dsimp only [t105469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144619_ok]
  decide +kernel
def t105468 : CertTree := (.conflictDup 0 2 8 11)
theorem t105468_ok : checkTreeNode 12 85 11 [1,10,0,4,0,7,8,0,6,3,2] [] [] t105468 = true := by
  decide +kernel
def t105467 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t105467_ok : checkTreeNode 12 85 11 [1,0,0,4,0,7,8,0,6,3,2] [10] [] t105467 = true := by
  decide +kernel
def t105466 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t105466_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,0,10,6,3,2] [] [] t105466 = true := by
  decide +kernel
def t105465 : CertTree := (.advance 8 11 t144618)
theorem t105465_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,10,0,6,3,2] [] [] t105465 = true := by
  dsimp only [t105465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144618_ok]
  decide +kernel
def t105464 : CertTree := (.dual 10 [(1,p 0xba239cc1ce5122082),(1,p 0xba239cc1ce50e1882),(2,p 0x39ce)] [])
theorem t105464_ok : checkTreeNode 12 85 11 [1,0,8,4,10,7,0,0,6,3,2] [] [] t105464 = true := by
  decide +kernel
def t105463 : CertTree := (.conflictDup 0 2 8 11)
theorem t105463_ok : checkTreeNode 12 85 11 [1,10,8,4,0,7,0,0,6,3,2] [] [] t105463 = true := by
  decide +kernel
def t105462 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t105462_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,0,0,6,3,2] [10] [] t105462 = true := by
  decide +kernel
def t67653 : CertTree := (.branch false t105482 [(1,t105483),(2,t105484),(4,t105485),(7,t105486)])
theorem t67653_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,7,0,6,3,2] [] [] t67653 = true := by
  dsimp only [t67653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105482_ok,t105483_ok,t105484_ok,t105485_ok,t105486_ok]
  decide +kernel
def t67652 : CertTree := (.branch false t105477 [(1,t105478),(2,t105479),(5,t105480),(7,t105481)])
theorem t67652_ok : checkTreeNode 12 85 10 [1,0,0,4,8,0,7,0,6,3,2] [] [] t67652 = true := by
  dsimp only [t67652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105477_ok,t105478_ok,t105479_ok,t105480_ok,t105481_ok]
  decide +kernel
def t67651 : CertTree := (.branch false t105472 [(1,t105473),(4,t105474),(5,t105475),(7,t105476)])
theorem t67651_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,7,0,6,3,2] [] [] t67651 = true := by
  dsimp only [t67651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105472_ok,t105473_ok,t105474_ok,t105475_ok,t105476_ok]
  decide +kernel
def t67650 : CertTree := (.branch false t105467 [(1,t105468),(2,t105469),(4,t105470),(7,t105471)])
theorem t67650_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,8,0,6,3,2] [] [] t67650 = true := by
  dsimp only [t67650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105467_ok,t105468_ok,t105469_ok,t105470_ok,t105471_ok]
  decide +kernel
def t67649 : CertTree := (.branch false t105462 [(1,t105463),(4,t105464),(6,t105465),(7,t105466)])
theorem t67649_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,0,0,6,3,2] [] [] t67649 = true := by
  dsimp only [t67649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105462_ok,t105463_ok,t105464_ok,t105465_ok,t105466_ok]
  decide +kernel
def t36387 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36387_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,7,8,6,3,2] [] [] t36387 = true := by
  decide +kernel
def t36386 : CertTree := (.advance 8 10 t67653)
theorem t36386_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,7,0,6,3,2] [] [] t36386 = true := by
  dsimp only [t36386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67653_ok]
  decide +kernel
def t36385 : CertTree := (.advance 8 10 t67652)
theorem t36385_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,7,0,6,3,2] [] [] t36385 = true := by
  dsimp only [t36385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67652_ok]
  decide +kernel
def t36384 : CertTree := (.advance 8 10 t67651)
theorem t36384_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,7,0,6,3,2] [] [] t36384 = true := by
  dsimp only [t36384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67651_ok]
  decide +kernel
def t36383 : CertTree := (.conflictDup 0 2 8 10)
theorem t36383_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,7,0,6,3,2] [] [] t36383 = true := by
  decide +kernel
def t36382 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36382_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,7,0,6,3,2] [8] [] t36382 = true := by
  decide +kernel
def t36381 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t36381_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,0,8,6,3,2] [] [] t36381 = true := by
  decide +kernel
def t36380 : CertTree := (.advance 8 10 t67650)
theorem t36380_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,8,0,6,3,2] [] [] t36380 = true := by
  dsimp only [t36380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67650_ok]
  decide +kernel
def t36379 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t36379_ok : checkTreeNode 12 85 9 [1,0,0,4,8,7,0,0,6,3,2] [] [] t36379 = true := by
  decide +kernel
def t36378 : CertTree := (.advance 8 10 t67649)
theorem t36378_ok : checkTreeNode 12 85 9 [1,0,8,4,0,7,0,0,6,3,2] [] [] t36378 = true := by
  dsimp only [t36378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67649_ok]
  decide +kernel
def t36377 : CertTree := (.conflictDup 0 2 8 10)
theorem t36377_ok : checkTreeNode 12 85 9 [1,8,0,4,0,7,0,0,6,3,2] [] [] t36377 = true := by
  decide +kernel
def t36376 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36376_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,0,0,6,3,2] [8] [] t36376 = true := by
  decide +kernel
def t18450 : CertTree := (.dual 25 [(1,p 0x5d13c62905922082),(1,p 0x4d13c62905922082),(1,p 0x4d13462905922082),(2,p 0x44f34629048a1082)] [])
theorem t18450_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,7,6,3,2] [] [] t18450 = true := by
  decide +kernel
def t18449 : CertTree := (.branch false t36382 [(1,t36383),(2,t36384),(4,t36385),(5,t36386),(7,t36387)])
theorem t18449_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,7,0,6,3,2] [] [] t18449 = true := by
  dsimp only [t18449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36382_ok,t36383_ok,t36384_ok,t36385_ok,t36386_ok,t36387_ok]
  decide +kernel
def t18448 : CertTree := (.branch false t36376 [(1,t36377),(2,t36378),(4,t36379),(6,t36380),(7,t36381)])
theorem t18448_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,0,0,6,3,2] [] [] t18448 = true := by
  dsimp only [t18448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36376_ok,t36377_ok,t36378_ok,t36379_ok,t36380_ok,t36381_ok]
  decide +kernel
def t18447 : CertTree := (.conflictDup 3 5 8 11)
theorem t18447_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,0,0,6,3,2] [] [] t18447 = true := by
  decide +kernel
def t18446 : CertTree := (.conflictDup 2 4 8 11)
theorem t18446_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,0,0,6,3,2] [] [] t18446 = true := by
  decide +kernel
def t18445 : CertTree := (.dual 10000 [(1111,p 0xba679a314824418820c2),(1111,p 0x113cd2c529020c6),(1111,p 0x44f34529418c6),(1111,p 0x2279a294a),(1112,p 0x79a294a),(1111,p 0x1e318c)] [])
theorem t18445_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,0,0,6,3,2] [] [] t18445 = true := by
  decide +kernel
def t18444 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t18444_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,0,6,3,2] [7] [] t18444 = true := by
  decide +kernel
def t8620 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t8620_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,0,0,3,2] [6] [] t8620 = true := by
  decide +kernel
def t8619 : CertTree := (.branch false t18444 [(1,t18445),(2,t18446),(4,t18447),(5,t18448),(6,t18449),(7,t18450)])
theorem t8619_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,0,6,3,2] [] [] t8619 = true := by
  dsimp only [t8619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18444_ok,t18445_ok,t18446_ok,t18447_ok,t18448_ok,t18449_ok,t18450_ok]
  decide +kernel
end Pure12L85
