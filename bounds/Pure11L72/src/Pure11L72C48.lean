import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228495 : CertTree := (.conflictDup 0 5 6 9)
theorem t228495_ok : checkTreeNode 11 72 17 [1,9,2,15,3,4,16,6,8,5] [] [] t228495 = true := by
  decide +kernel
def t228494 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228494_ok : checkTreeNode 11 72 17 [1,9,2,15,3,4,0,6,8,5] [16] [] t228494 = true := by
  decide +kernel
def t228493 : CertTree := (.conflictDup 1 5 6 9)
theorem t228493_ok : checkTreeNode 11 72 17 [1,9,2,15,3,4,16,5,8,6] [] [] t228493 = true := by
  decide +kernel
def t228492 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228492_ok : checkTreeNode 11 72 17 [1,9,2,15,3,4,0,5,8,6] [16] [] t228492 = true := by
  decide +kernel
def t225893 : CertTree := (.conflictDup 5 7 7 10)
theorem t225893_ok : checkTreeNode 11 72 16 [1,9,2,0,3,4,15,6,8,5] [] [] t225893 = true := by
  decide +kernel
def t225892 : CertTree := (.branch false t228494 [(6,t228495)])
theorem t225892_ok : checkTreeNode 11 72 16 [1,9,2,15,3,4,0,6,8,5] [] [] t225892 = true := by
  dsimp only [t225892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228494_ok,t228495_ok]
  decide +kernel
def t225891 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t225891_ok : checkTreeNode 11 72 16 [1,9,2,0,3,4,0,6,8,5] [15] [] t225891 = true := by
  decide +kernel
def t225890 : CertTree := (.conflictDup 5 7 7 10)
theorem t225890_ok : checkTreeNode 11 72 16 [1,9,2,0,3,4,15,5,8,6] [] [] t225890 = true := by
  decide +kernel
def t225889 : CertTree := (.branch false t228492 [(6,t228493)])
theorem t225889_ok : checkTreeNode 11 72 16 [1,9,2,15,3,4,0,5,8,6] [] [] t225889 = true := by
  dsimp only [t225889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228492_ok,t228493_ok]
  decide +kernel
def t225888 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t225888_ok : checkTreeNode 11 72 16 [1,9,2,0,3,4,0,5,8,6] [15] [] t225888 = true := by
  decide +kernel
def t220497 : CertTree := (.conflictDup 0 4 7 10)
theorem t220497_ok : checkTreeNode 11 72 15 [1,7,2,14,3,12,4,13,5,6] [] [] t220497 = true := by
  decide +kernel
def t220496 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220496_ok : checkTreeNode 11 72 15 [1,7,2,0,3,12,4,13,5,6] [14] [] t220496 = true := by
  decide +kernel
def t220495 : CertTree := (.branch false t225891 [(3,t225892),(6,t225893)])
theorem t220495_ok : checkTreeNode 11 72 15 [1,9,2,0,3,4,0,6,8,5] [] [] t220495 = true := by
  dsimp only [t220495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225891_ok,t225892_ok,t225893_ok]
  decide +kernel
def t220494 : CertTree := (.branch false t225888 [(3,t225889),(6,t225890)])
theorem t220494_ok : checkTreeNode 11 72 15 [1,9,2,0,3,4,0,5,8,6] [] [] t220494 = true := by
  dsimp only [t220494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225888_ok,t225889_ok,t225890_ok]
  decide +kernel
def t208068 : CertTree := (.conflictDup 4 6 6 8)
theorem t208068_ok : checkTreeNode 11 72 14 [1,7,2,0,3,13,4,12,6,5] [] [] t208068 = true := by
  decide +kernel
def t208067 : CertTree := (.conflictDup 0 4 7 10)
theorem t208067_ok : checkTreeNode 11 72 14 [1,7,2,13,3,0,4,12,6,5] [] [] t208067 = true := by
  decide +kernel
def t208066 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208066_ok : checkTreeNode 11 72 14 [1,7,2,0,3,0,4,12,6,5] [13] [] t208066 = true := by
  decide +kernel
def t208065 : CertTree := (.conflictDup 4 7 7 9)
theorem t208065_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,4,13,6,5] [] [] t208065 = true := by
  decide +kernel
def t208064 : CertTree := (.conflictDup 3 5 5 7)
theorem t208064_ok : checkTreeNode 11 72 14 [1,7,2,13,3,12,4,0,6,5] [] [] t208064 = true := by
  decide +kernel
def t208063 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t208063_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,4,0,6,5] [13] [] t208063 = true := by
  decide +kernel
def t208062 : CertTree := (.conflictDup 5 7 7 9)
theorem t208062_ok : checkTreeNode 11 72 14 [1,7,2,0,3,13,4,12,5,6] [] [] t208062 = true := by
  decide +kernel
def t208061 : CertTree := (.conflictDup 0 4 7 10)
theorem t208061_ok : checkTreeNode 11 72 14 [1,7,2,13,3,0,4,12,5,6] [] [] t208061 = true := by
  decide +kernel
def t208060 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208060_ok : checkTreeNode 11 72 14 [1,7,2,0,3,0,4,12,5,6] [13] [] t208060 = true := by
  decide +kernel
def t208059 : CertTree := (.branch false t220496 [(3,t220497)])
theorem t208059_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,4,13,5,6] [] [] t208059 = true := by
  dsimp only [t208059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220496_ok,t220497_ok]
  decide +kernel
def t208058 : CertTree := (.conflictDup 3 5 5 7)
theorem t208058_ok : checkTreeNode 11 72 14 [1,7,2,13,3,12,4,0,5,6] [] [] t208058 = true := by
  decide +kernel
def t208057 : CertTree := (.dual 4 [(1,p 0x2508162906),(2,p 0x4210)] [])
theorem t208057_ok : checkTreeNode 11 72 14 [1,7,2,0,3,12,4,0,5,6] [13] [] t208057 = true := by
  decide +kernel
def t208056 : CertTree := (.advance 7 9 t220495)
theorem t208056_ok : checkTreeNode 11 72 14 [1,9,2,0,3,4,0,6,8,5] [] [] t208056 = true := by
  dsimp only [t208056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220495_ok]
  decide +kernel
def t208055 : CertTree := (.conflictDup 5 7 8 10)
theorem t208055_ok : checkTreeNode 11 72 14 [1,8,2,0,3,4,13,6,12,5] [] [] t208055 = true := by
  decide +kernel
def t208054 : CertTree := (.conflictDup 1 4 7 10)
theorem t208054_ok : checkTreeNode 11 72 14 [1,8,2,13,3,4,0,6,12,5] [] [] t208054 = true := by
  decide +kernel
def t208053 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208053_ok : checkTreeNode 11 72 14 [1,8,2,0,3,4,0,6,12,5] [13] [] t208053 = true := by
  decide +kernel
def t208052 : CertTree := (.advance 8 10 t220494)
theorem t208052_ok : checkTreeNode 11 72 14 [1,9,2,0,3,4,0,5,8,6] [] [] t208052 = true := by
  dsimp only [t208052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220494_ok]
  decide +kernel
def t184609 : CertTree := (.branch false t208066 [(3,t208067),(5,t208068)])
theorem t184609_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,4,12,6,5] [] [] t184609 = true := by
  dsimp only [t184609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208066_ok,t208067_ok,t208068_ok]
  decide +kernel
def t184608 : CertTree := (.branch false t208063 [(3,t208064),(7,t208065)])
theorem t184608_ok : checkTreeNode 11 72 13 [1,7,2,0,3,12,4,0,6,5] [] [] t184608 = true := by
  dsimp only [t184608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208063_ok,t208064_ok,t208065_ok]
  decide +kernel
def t184607 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t184607_ok : checkTreeNode 11 72 13 [1,7,2,12,3,0,4,0,6,5] [] [] t184607 = true := by
  decide +kernel
def t184606 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t184606_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,4,0,6,5] [12] [] t184606 = true := by
  decide +kernel
def t184605 : CertTree := (.conflictDup 5 7 8 10)
theorem t184605_ok : checkTreeNode 11 72 13 [1,6,2,0,3,12,4,10,11,5] [] [] t184605 = true := by
  decide +kernel
def t184604 : CertTree := (.conflictDup 0 4 7 9)
theorem t184604_ok : checkTreeNode 11 72 13 [1,6,2,12,3,0,4,10,11,5] [] [] t184604 = true := by
  decide +kernel
def t184603 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184603_ok : checkTreeNode 11 72 13 [1,6,2,0,3,0,4,10,11,5] [12] [] t184603 = true := by
  decide +kernel
def t184602 : CertTree := (.conflictDup 6 8 8 10)
theorem t184602_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,4,12,11,5] [] [] t184602 = true := by
  decide +kernel
def t184601 : CertTree := (.conflictDup 2 4 5 7)
theorem t184601_ok : checkTreeNode 11 72 13 [1,6,2,12,3,10,4,0,11,5] [] [] t184601 = true := by
  decide +kernel
def t184600 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t184600_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,4,0,11,5] [12] [] t184600 = true := by
  decide +kernel
def t184599 : CertTree := (.conflictDup 4 7 8 10)
theorem t184599_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,4,11,12,5] [] [] t184599 = true := by
  decide +kernel
def t184598 : CertTree := (.conflictDup 3 5 6 8)
theorem t184598_ok : checkTreeNode 11 72 13 [1,6,2,12,3,10,4,11,0,5] [] [] t184598 = true := by
  decide +kernel
def t184597 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184597_ok : checkTreeNode 11 72 13 [1,6,2,0,3,10,4,11,0,5] [12] [] t184597 = true := by
  decide +kernel
def t184596 : CertTree := (.branch false t208060 [(3,t208061),(5,t208062)])
theorem t184596_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,4,12,5,6] [] [] t184596 = true := by
  dsimp only [t184596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208060_ok,t208061_ok,t208062_ok]
  decide +kernel
def t184595 : CertTree := (.branch false t208057 [(3,t208058),(7,t208059)])
theorem t184595_ok : checkTreeNode 11 72 13 [1,7,2,0,3,12,4,0,5,6] [] [] t184595 = true := by
  dsimp only [t184595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208057_ok,t208058_ok,t208059_ok]
  decide +kernel
def t184594 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t184594_ok : checkTreeNode 11 72 13 [1,7,2,12,3,0,4,0,5,6] [] [] t184594 = true := by
  decide +kernel
def t184593 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t184593_ok : checkTreeNode 11 72 13 [1,7,2,0,3,0,4,0,5,6] [12] [] t184593 = true := by
  decide +kernel
def t184592 : CertTree := (.advance 8 10 t208056)
theorem t184592_ok : checkTreeNode 11 72 13 [1,9,2,0,3,4,0,6,8,5] [] [] t184592 = true := by
  dsimp only [t184592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208056_ok]
  decide +kernel
def t184591 : CertTree := (.branch false t208053 [(3,t208054),(6,t208055)])
theorem t184591_ok : checkTreeNode 11 72 13 [1,8,2,0,3,4,0,6,12,5] [] [] t184591 = true := by
  dsimp only [t184591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208053_ok,t208054_ok,t208055_ok]
  decide +kernel
def t184590 : CertTree := (.dual 4999 [(357,p 0x2a5250292712930949478e41862083102),(2143,p 0x4a52)] [])
theorem t184590_ok : checkTreeNode 11 72 13 [1,8,2,0,3,4,12,6,0,5] [] [] t184590 = true := by
  decide +kernel
def t184589 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184589_ok : checkTreeNode 11 72 13 [1,8,2,12,3,4,0,6,0,5] [] [] t184589 = true := by
  decide +kernel
def t184588 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t184588_ok : checkTreeNode 11 72 13 [1,8,2,0,3,4,0,6,0,5] [12] [] t184588 = true := by
  decide +kernel
def t184587 : CertTree := (.advance 7 9 t208052)
theorem t184587_ok : checkTreeNode 11 72 13 [1,9,2,0,3,4,0,5,8,6] [] [] t184587 = true := by
  dsimp only [t184587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208052_ok]
  decide +kernel
def t152564 : CertTree := (.branch false t184606 [(3,t184607),(5,t184608),(7,t184609)])
theorem t152564_ok : checkTreeNode 11 72 12 [1,7,2,0,3,0,4,0,6,5] [] [] t152564 = true := by
  dsimp only [t152564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184606_ok,t184607_ok,t184608_ok,t184609_ok]
  decide +kernel
def t152563 : CertTree := (.conflictDup 6 8 8 10)
theorem t152563_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,4,11,10,5] [] [] t152563 = true := by
  decide +kernel
def t152562 : CertTree := (.conflictDup 5 7 8 10)
theorem t152562_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,4,0,10,5] [] [] t152562 = true := by
  decide +kernel
def t152561 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t152561_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,4,0,10,5] [] [] t152561 = true := by
  decide +kernel
def t152560 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t152560_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,4,0,10,5] [11] [] t152560 = true := by
  decide +kernel
def t152559 : CertTree := (.branch false t184603 [(3,t184604),(5,t184605)])
theorem t152559_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,4,10,11,5] [] [] t152559 = true := by
  dsimp only [t152559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184603_ok,t184604_ok,t184605_ok]
  decide +kernel
def t152558 : CertTree := (.conflictDup 4 6 6 8)
theorem t152558_ok : checkTreeNode 11 72 12 [1,6,2,0,3,11,4,10,0,5] [] [] t152558 = true := by
  decide +kernel
def t152557 : CertTree := (.conflictDup 3 5 6 8)
theorem t152557_ok : checkTreeNode 11 72 12 [1,6,2,11,3,0,4,10,0,5] [] [] t152557 = true := by
  decide +kernel
def t152556 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152556_ok : checkTreeNode 11 72 12 [1,6,2,0,3,0,4,10,0,5] [11] [] t152556 = true := by
  decide +kernel
def t152555 : CertTree := (.branch false t184600 [(3,t184601),(7,t184602)])
theorem t152555_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,4,0,11,5] [] [] t152555 = true := by
  dsimp only [t152555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184600_ok,t184601_ok,t184602_ok]
  decide +kernel
def t152554 : CertTree := (.branch false t184597 [(3,t184598),(8,t184599)])
theorem t152554_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,4,11,0,5] [] [] t152554 = true := by
  dsimp only [t152554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184597_ok,t184598_ok,t184599_ok]
  decide +kernel
def t152553 : CertTree := (.conflictDup 3 5 5 7)
theorem t152553_ok : checkTreeNode 11 72 12 [1,6,2,11,3,10,4,0,0,5] [] [] t152553 = true := by
  decide +kernel
def t152552 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t152552_ok : checkTreeNode 11 72 12 [1,6,2,0,3,10,4,0,0,5] [11] [] t152552 = true := by
  decide +kernel
def t152551 : CertTree := (.branch false t184593 [(3,t184594),(5,t184595),(7,t184596)])
theorem t152551_ok : checkTreeNode 11 72 12 [1,7,2,0,3,0,4,0,5,6] [] [] t152551 = true := by
  dsimp only [t152551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184593_ok,t184594_ok,t184595_ok,t184596_ok]
  decide +kernel
def t152550 : CertTree := (.advance 0 3 t184592)
theorem t152550_ok : checkTreeNode 11 72 12 [1,9,2,0,3,4,0,6,8,5] [] [] t152550 = true := by
  dsimp only [t152550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184592_ok]
  decide +kernel
def t152549 : CertTree := (.branch false t184588 [(3,t184589),(6,t184590),(8,t184591)])
theorem t152549_ok : checkTreeNode 11 72 12 [1,8,2,0,3,4,0,6,0,5] [] [] t152549 = true := by
  dsimp only [t152549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184588_ok,t184589_ok,t184590_ok,t184591_ok]
  decide +kernel
def t152548 : CertTree := (.advance 0 3 t184587)
theorem t152548_ok : checkTreeNode 11 72 12 [1,9,2,0,3,4,0,5,8,6] [] [] t152548 = true := by
  dsimp only [t152548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184587_ok]
  decide +kernel
def t114465 : CertTree := (.advance 8 10 t152564)
theorem t114465_ok : checkTreeNode 11 72 11 [1,7,2,0,3,0,4,0,6,5] [] [] t114465 = true := by
  dsimp only [t114465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152564_ok]
  decide +kernel
def t114464 : CertTree := (.branch false t152560 [(3,t152561),(5,t152562),(7,t152563)])
theorem t114464_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,4,0,10,5] [] [] t114464 = true := by
  dsimp only [t114464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152560_ok,t152561_ok,t152562_ok,t152563_ok]
  decide +kernel
def t114463 : CertTree := (.branch false t152556 [(3,t152557),(5,t152558),(8,t152559)])
theorem t114463_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,4,10,0,5] [] [] t114463 = true := by
  dsimp only [t114463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152556_ok,t152557_ok,t152558_ok,t152559_ok]
  decide +kernel
def t114462 : CertTree := (.branch false t152552 [(3,t152553),(7,t152554),(8,t152555)])
theorem t114462_ok : checkTreeNode 11 72 11 [1,6,2,0,3,10,4,0,0,5] [] [] t114462 = true := by
  dsimp only [t114462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152552_ok,t152553_ok,t152554_ok,t152555_ok]
  decide +kernel
def t114461 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t114461_ok : checkTreeNode 11 72 11 [1,6,2,10,3,0,4,0,0,5] [] [] t114461 = true := by
  decide +kernel
def t114460 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t114460_ok : checkTreeNode 11 72 11 [1,6,2,0,3,0,4,0,0,5] [10] [] t114460 = true := by
  decide +kernel
def t114459 : CertTree := (.advance 8 10 t152551)
theorem t114459_ok : checkTreeNode 11 72 11 [1,7,2,0,3,0,4,0,5,6] [] [] t114459 = true := by
  dsimp only [t114459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152551_ok]
  decide +kernel
def t114458 : CertTree := (.advance 1 3 t152550)
theorem t114458_ok : checkTreeNode 11 72 11 [1,9,2,0,3,4,0,6,8,5] [] [] t114458 = true := by
  dsimp only [t114458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152550_ok]
  decide +kernel
def t114457 : CertTree := (.advance 0 3 t152549)
theorem t114457_ok : checkTreeNode 11 72 11 [1,8,2,0,3,4,0,6,0,5] [] [] t114457 = true := by
  dsimp only [t114457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152549_ok]
  decide +kernel
def t114456 : CertTree := (.advance 1 3 t152548)
theorem t114456_ok : checkTreeNode 11 72 11 [1,9,2,0,3,4,0,5,8,6] [] [] t114456 = true := by
  dsimp only [t114456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152548_ok]
  decide +kernel
def t75609 : CertTree := (.advance 0 3 t114465)
theorem t75609_ok : checkTreeNode 11 72 10 [1,7,2,0,3,0,4,0,6,5] [] [] t75609 = true := by
  dsimp only [t75609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114465_ok]
  decide +kernel
def t75608 : CertTree := (.branch false t114460 [(3,t114461),(5,t114462),(7,t114463),(8,t114464)])
theorem t75608_ok : checkTreeNode 11 72 10 [1,6,2,0,3,0,4,0,0,5] [] [] t75608 = true := by
  dsimp only [t75608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114460_ok,t114461_ok,t114462_ok,t114463_ok,t114464_ok]
  decide +kernel
def t75607 : CertTree := (.advance 0 3 t114459)
theorem t75607_ok : checkTreeNode 11 72 10 [1,7,2,0,3,0,4,0,5,6] [] [] t75607 = true := by
  dsimp only [t75607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114459_ok]
  decide +kernel
def t75606 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(833,p 0xe1882)] [])
theorem t75606_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,9,8,6,5] [] [] t75606 = true := by
  decide +kernel
def t75605 : CertTree := (.conflictDup 2 4 8 10)
theorem t75605_ok : checkTreeNode 11 72 10 [1,0,2,9,3,4,0,8,6,5] [] [] t75605 = true := by
  decide +kernel
def t75604 : CertTree := (.conflictDup 1 3 8 10)
theorem t75604_ok : checkTreeNode 11 72 10 [1,9,2,0,3,4,0,8,6,5] [] [] t75604 = true := by
  decide +kernel
def t75603 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75603_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,0,8,6,5] [9] [] t75603 = true := by
  decide +kernel
def t75602 : CertTree := (.conflictDup 4 7 7 9)
theorem t75602_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,8,9,6,5] [] [] t75602 = true := by
  decide +kernel
def t75601 : CertTree := (.conflictDup 2 4 8 10)
theorem t75601_ok : checkTreeNode 11 72 10 [1,0,2,9,3,4,8,0,6,5] [] [] t75601 = true := by
  decide +kernel
def t75600 : CertTree := (.conflictDup 1 3 8 10)
theorem t75600_ok : checkTreeNode 11 72 10 [1,9,2,0,3,4,8,0,6,5] [] [] t75600 = true := by
  decide +kernel
def t75599 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75599_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,8,0,6,5] [9] [] t75599 = true := by
  decide +kernel
def t75598 : CertTree := (.conflictDup 5 7 8 10)
theorem t75598_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,9,6,8,5] [] [] t75598 = true := by
  decide +kernel
def t75597 : CertTree := (.conflictDup 2 5 7 9)
theorem t75597_ok : checkTreeNode 11 72 10 [1,0,2,9,3,4,0,6,8,5] [] [] t75597 = true := by
  decide +kernel
def t75596 : CertTree := (.advance 0 2 t114458)
theorem t75596_ok : checkTreeNode 11 72 10 [1,9,2,0,3,4,0,6,8,5] [] [] t75596 = true := by
  dsimp only [t75596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114458_ok]
  decide +kernel
def t75595 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75595_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,0,6,8,5] [9] [] t75595 = true := by
  decide +kernel
def t75594 : CertTree := (.advance 1 3 t114457)
theorem t75594_ok : checkTreeNode 11 72 10 [1,8,2,0,3,4,0,6,0,5] [] [] t75594 = true := by
  dsimp only [t75594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114457_ok]
  decide +kernel
def t75593 : CertTree := (.conflictDup 5 7 7 9)
theorem t75593_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,9,8,5,6] [] [] t75593 = true := by
  decide +kernel
def t75592 : CertTree := (.conflictDup 2 4 8 10)
theorem t75592_ok : checkTreeNode 11 72 10 [1,0,2,9,3,4,0,8,5,6] [] [] t75592 = true := by
  decide +kernel
def t75591 : CertTree := (.conflictDup 1 3 8 10)
theorem t75591_ok : checkTreeNode 11 72 10 [1,9,2,0,3,4,0,8,5,6] [] [] t75591 = true := by
  decide +kernel
def t75590 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75590_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,0,8,5,6] [9] [] t75590 = true := by
  decide +kernel
def t75589 : CertTree := (.dual 5 [(1,p 0xd14830e1882)] [])
theorem t75589_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,8,9,5,6] [] [] t75589 = true := by
  decide +kernel
def t75588 : CertTree := (.conflictDup 2 4 8 10)
theorem t75588_ok : checkTreeNode 11 72 10 [1,0,2,9,3,4,8,0,5,6] [] [] t75588 = true := by
  decide +kernel
def t75587 : CertTree := (.conflictDup 1 3 8 10)
theorem t75587_ok : checkTreeNode 11 72 10 [1,9,2,0,3,4,8,0,5,6] [] [] t75587 = true := by
  decide +kernel
def t75586 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75586_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,8,0,5,6] [9] [] t75586 = true := by
  decide +kernel
def t75585 : CertTree := (.conflictDup 5 7 8 10)
theorem t75585_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,9,6,5,8] [] [] t75585 = true := by
  decide +kernel
def t75584 : CertTree := (.conflictDup 2 4 7 9)
theorem t75584_ok : checkTreeNode 11 72 10 [1,0,2,9,3,4,0,6,5,8] [] [] t75584 = true := by
  decide +kernel
def t75583 : CertTree := (.conflictDup 1 3 7 9)
theorem t75583_ok : checkTreeNode 11 72 10 [1,9,2,0,3,4,0,6,5,8] [] [] t75583 = true := by
  decide +kernel
def t75582 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75582_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,0,6,5,8] [9] [] t75582 = true := by
  decide +kernel
def t75581 : CertTree := (.conflictDup 6 8 8 10)
theorem t75581_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,9,5,8,6] [] [] t75581 = true := by
  decide +kernel
def t75580 : CertTree := (.conflictDup 2 5 8 10)
theorem t75580_ok : checkTreeNode 11 72 10 [1,0,2,9,3,4,0,5,8,6] [] [] t75580 = true := by
  decide +kernel
def t75579 : CertTree := (.advance 0 2 t114456)
theorem t75579_ok : checkTreeNode 11 72 10 [1,9,2,0,3,4,0,5,8,6] [] [] t75579 = true := by
  dsimp only [t75579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114456_ok]
  decide +kernel
def t75578 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75578_ok : checkTreeNode 11 72 10 [1,0,2,0,3,4,0,5,8,6] [9] [] t75578 = true := by
  decide +kernel
def t42661 : CertTree := (.advance 1 3 t75609)
theorem t42661_ok : checkTreeNode 11 72 9 [1,7,2,0,3,0,4,0,6,5] [] [] t42661 = true := by
  dsimp only [t42661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75609_ok]
  decide +kernel
def t42660 : CertTree := (.conflictDup 6 8 8 10)
theorem t42660_ok : checkTreeNode 11 72 9 [1,0,2,0,3,6,4,8,7,5] [] [] t42660 = true := by
  decide +kernel
def t42659 : CertTree := (.conflictDup 2 4 5 7)
theorem t42659_ok : checkTreeNode 11 72 9 [1,0,2,8,3,6,4,0,7,5] [] [] t42659 = true := by
  decide +kernel
def t42658 : CertTree := (.conflictDup 1 3 5 7)
theorem t42658_ok : checkTreeNode 11 72 9 [1,8,2,0,3,6,4,0,7,5] [] [] t42658 = true := by
  decide +kernel
def t42657 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42657_ok : checkTreeNode 11 72 9 [1,0,2,0,3,6,4,0,7,5] [8] [] t42657 = true := by
  decide +kernel
def t42656 : CertTree := (.advance 0 3 t75608)
theorem t42656_ok : checkTreeNode 11 72 9 [1,6,2,0,3,0,4,0,0,5] [] [] t42656 = true := by
  dsimp only [t42656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75608_ok]
  decide +kernel
def t42655 : CertTree := (.advance 1 3 t75607)
theorem t42655_ok : checkTreeNode 11 72 9 [1,7,2,0,3,0,4,0,5,6] [] [] t42655 = true := by
  dsimp only [t42655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75607_ok]
  decide +kernel
def t42654 : CertTree := (.branch false t75603 [(1,t75604),(3,t75605),(6,t75606)])
theorem t42654_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,8,6,5] [] [] t42654 = true := by
  dsimp only [t42654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75603_ok,t75604_ok,t75605_ok,t75606_ok]
  decide +kernel
def t42653 : CertTree := (.branch false t75599 [(1,t75600),(3,t75601),(7,t75602)])
theorem t42653_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,8,0,6,5] [] [] t42653 = true := by
  dsimp only [t42653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75599_ok,t75600_ok,t75601_ok,t75602_ok]
  decide +kernel
def t42652 : CertTree := (.conflictDup 3 5 8 10)
theorem t42652_ok : checkTreeNode 11 72 9 [1,0,2,8,3,4,0,0,6,5] [] [] t42652 = true := by
  decide +kernel
def t42651 : CertTree := (.conflictDup 0 3 8 10)
theorem t42651_ok : checkTreeNode 11 72 9 [1,8,2,0,3,4,0,0,6,5] [] [] t42651 = true := by
  decide +kernel
def t42650 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42650_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,0,6,5] [8] [] t42650 = true := by
  decide +kernel
def t42649 : CertTree := (.branch false t75595 [(1,t75596),(3,t75597),(6,t75598)])
theorem t42649_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,6,8,5] [] [] t42649 = true := by
  dsimp only [t42649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75595_ok,t75596_ok,t75597_ok,t75598_ok]
  decide +kernel
def t42648 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t42648_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,8,6,0,5] [] [] t42648 = true := by
  decide +kernel
def t42647 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t42647_ok : checkTreeNode 11 72 9 [1,0,2,8,3,4,0,6,0,5] [] [] t42647 = true := by
  decide +kernel
def t42646 : CertTree := (.advance 0 2 t75594)
theorem t42646_ok : checkTreeNode 11 72 9 [1,8,2,0,3,4,0,6,0,5] [] [] t42646 = true := by
  dsimp only [t42646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75594_ok]
  decide +kernel
def t42645 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t42645_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,6,0,5] [8] [] t42645 = true := by
  decide +kernel
def t42644 : CertTree := (.branch false t75590 [(1,t75591),(3,t75592),(6,t75593)])
theorem t42644_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,8,5,6] [] [] t42644 = true := by
  dsimp only [t42644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75590_ok,t75591_ok,t75592_ok,t75593_ok]
  decide +kernel
def t42643 : CertTree := (.branch false t75586 [(1,t75587),(3,t75588),(7,t75589)])
theorem t42643_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,8,0,5,6] [] [] t42643 = true := by
  dsimp only [t42643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75586_ok,t75587_ok,t75588_ok,t75589_ok]
  decide +kernel
def t42642 : CertTree := (.conflictDup 3 5 8 10)
theorem t42642_ok : checkTreeNode 11 72 9 [1,0,2,8,3,4,0,0,5,6] [] [] t42642 = true := by
  decide +kernel
def t42641 : CertTree := (.conflictDup 0 3 8 10)
theorem t42641_ok : checkTreeNode 11 72 9 [1,8,2,0,3,4,0,0,5,6] [] [] t42641 = true := by
  decide +kernel
def t42640 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42640_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,0,5,6] [8] [] t42640 = true := by
  decide +kernel
def t42639 : CertTree := (.branch false t75582 [(1,t75583),(3,t75584),(6,t75585)])
theorem t42639_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,6,5,8] [] [] t42639 = true := by
  dsimp only [t42639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75582_ok,t75583_ok,t75584_ok,t75585_ok]
  decide +kernel
def t42638 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t42638_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,8,6,5,0] [] [] t42638 = true := by
  decide +kernel
def t42637 : CertTree := (.conflictDup 3 5 7 9)
theorem t42637_ok : checkTreeNode 11 72 9 [1,0,2,8,3,4,0,6,5,0] [] [] t42637 = true := by
  decide +kernel
def t42636 : CertTree := (.conflictDup 0 3 7 9)
theorem t42636_ok : checkTreeNode 11 72 9 [1,8,2,0,3,4,0,6,5,0] [] [] t42636 = true := by
  decide +kernel
def t42635 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t42635_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,6,5,0] [8] [] t42635 = true := by
  decide +kernel
def t42634 : CertTree := (.branch false t75578 [(1,t75579),(3,t75580),(6,t75581)])
theorem t42634_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,5,8,6] [] [] t42634 = true := by
  dsimp only [t42634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75578_ok,t75579_ok,t75580_ok,t75581_ok]
  decide +kernel
def t42633 : CertTree := (.dual 13 [(1,p 0x54a4a0524e292614928f1c831a2882),(1,p 0x29290e1882)] [])
theorem t42633_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,8,5,0,6] [] [] t42633 = true := by
  decide +kernel
def t42632 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t42632_ok : checkTreeNode 11 72 9 [1,0,2,8,3,4,0,5,0,6] [] [] t42632 = true := by
  decide +kernel
def t42631 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t42631_ok : checkTreeNode 11 72 9 [1,8,2,0,3,4,0,5,0,6] [] [] t42631 = true := by
  decide +kernel
def t42630 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t42630_ok : checkTreeNode 11 72 9 [1,0,2,0,3,4,0,5,0,6] [8] [] t42630 = true := by
  decide +kernel
def t20293 : CertTree := (.conflictDup 6 8 8 10)
theorem t20293_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,4,7,6,5] [] [] t20293 = true := by
  decide +kernel
def t20292 : CertTree := (.conflictDup 5 7 8 10)
theorem t20292_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,4,0,6,5] [] [] t20292 = true := by
  decide +kernel
def t20291 : CertTree := (.dual 16 [(1,p 0x2a520e448314398818c3162882),(1,p 0x2a520e3c7314398818c3162882),(1,p 0x22420e)] [])
theorem t20291_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,4,0,6,5] [] [] t20291 = true := by
  decide +kernel
def t20290 : CertTree := (.advance 0 2 t42661)
theorem t20290_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,4,0,6,5] [] [] t20290 = true := by
  dsimp only [t20290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42661_ok]
  decide +kernel
def t20289 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20289_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,4,0,6,5] [7] [] t20289 = true := by
  decide +kernel
def t20288 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t20288_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,4,6,7,5] [] [] t20288 = true := by
  decide +kernel
def t20287 : CertTree := (.conflictDup 4 6 6 8)
theorem t20287_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,4,6,0,5] [] [] t20287 = true := by
  decide +kernel
def t20286 : CertTree := (.conflictDup 3 5 6 8)
theorem t20286_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,4,6,0,5] [] [] t20286 = true := by
  decide +kernel
def t20285 : CertTree := (.conflictDup 0 3 6 8)
theorem t20285_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,4,6,0,5] [] [] t20285 = true := by
  decide +kernel
def t20284 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20284_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,4,6,0,5] [7] [] t20284 = true := by
  decide +kernel
def t20283 : CertTree := (.branch false t42657 [(1,t42658),(3,t42659),(7,t42660)])
theorem t20283_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,4,0,7,5] [] [] t20283 = true := by
  dsimp only [t20283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42657_ok,t42658_ok,t42659_ok,t42660_ok]
  decide +kernel
def t20282 : CertTree := (.dual 9998 [(769,p 0x54a4a0524e292614928f1c831a2882),(769,p 0x29290e1082),(385,p 0x29290a1082)] [])
theorem t20282_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,4,7,0,5] [] [] t20282 = true := by
  decide +kernel
def t20281 : CertTree := (.conflictDup 3 5 5 7)
theorem t20281_ok : checkTreeNode 11 72 8 [1,0,2,7,3,6,4,0,0,5] [] [] t20281 = true := by
  decide +kernel
def t20280 : CertTree := (.conflictDup 0 3 5 7)
theorem t20280_ok : checkTreeNode 11 72 8 [1,7,2,0,3,6,4,0,0,5] [] [] t20280 = true := by
  decide +kernel
def t20279 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20279_ok : checkTreeNode 11 72 8 [1,0,2,0,3,6,4,0,0,5] [7] [] t20279 = true := by
  decide +kernel
def t20278 : CertTree := (.advance 1 3 t42656)
theorem t20278_ok : checkTreeNode 11 72 8 [1,6,2,0,3,0,4,0,0,5] [] [] t20278 = true := by
  dsimp only [t20278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42656_ok]
  decide +kernel
def t20277 : CertTree := (.conflictDup 6 8 8 10)
theorem t20277_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,4,7,5,6] [] [] t20277 = true := by
  decide +kernel
def t20276 : CertTree := (.conflictDup 5 7 8 10)
theorem t20276_ok : checkTreeNode 11 72 8 [1,0,2,0,3,7,4,0,5,6] [] [] t20276 = true := by
  decide +kernel
def t20275 : CertTree := (.dual 16 [(1,p 0x2a520e448314398818c3162882),(1,p 0x2a520e3c7314398818c3162882),(1,p 0x22420e)] [])
theorem t20275_ok : checkTreeNode 11 72 8 [1,0,2,7,3,0,4,0,5,6] [] [] t20275 = true := by
  decide +kernel
def t20274 : CertTree := (.advance 0 2 t42655)
theorem t20274_ok : checkTreeNode 11 72 8 [1,7,2,0,3,0,4,0,5,6] [] [] t20274 = true := by
  dsimp only [t20274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42655_ok]
  decide +kernel
def t20273 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20273_ok : checkTreeNode 11 72 8 [1,0,2,0,3,0,4,0,5,6] [7] [] t20273 = true := by
  decide +kernel
def t20272 : CertTree := (.branch false t42650 [(1,t42651),(3,t42652),(6,t42653),(7,t42654)])
theorem t20272_ok : checkTreeNode 11 72 8 [1,0,2,0,3,4,0,0,6,5] [] [] t20272 = true := by
  dsimp only [t20272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42650_ok,t42651_ok,t42652_ok,t42653_ok,t42654_ok]
  decide +kernel
def t20271 : CertTree := (.branch false t42645 [(1,t42646),(3,t42647),(6,t42648),(8,t42649)])
theorem t20271_ok : checkTreeNode 11 72 8 [1,0,2,0,3,4,0,6,0,5] [] [] t20271 = true := by
  dsimp only [t20271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42645_ok,t42646_ok,t42647_ok,t42648_ok,t42649_ok]
  decide +kernel
def t20270 : CertTree := (.branch false t42640 [(1,t42641),(3,t42642),(6,t42643),(7,t42644)])
theorem t20270_ok : checkTreeNode 11 72 8 [1,0,2,0,3,4,0,0,5,6] [] [] t20270 = true := by
  dsimp only [t20270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42640_ok,t42641_ok,t42642_ok,t42643_ok,t42644_ok]
  decide +kernel
def t20269 : CertTree := (.branch false t42635 [(1,t42636),(3,t42637),(6,t42638),(9,t42639)])
theorem t20269_ok : checkTreeNode 11 72 8 [1,0,2,0,3,4,0,6,5,0] [] [] t20269 = true := by
  dsimp only [t20269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42635_ok,t42636_ok,t42637_ok,t42638_ok,t42639_ok]
  decide +kernel
def t20268 : CertTree := (.branch false t42630 [(1,t42631),(3,t42632),(6,t42633),(8,t42634)])
theorem t20268_ok : checkTreeNode 11 72 8 [1,0,2,0,3,4,0,5,0,6] [] [] t20268 = true := by
  dsimp only [t20268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42630_ok,t42631_ok,t42632_ok,t42633_ok,t42634_ok]
  decide +kernel
def t7249 : CertTree := (.branch false t20289 [(1,t20290),(3,t20291),(5,t20292),(7,t20293)])
theorem t7249_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,4,0,6,5] [] [] t7249 = true := by
  dsimp only [t7249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20289_ok,t20290_ok,t20291_ok,t20292_ok,t20293_ok]
  decide +kernel
def t7248 : CertTree := (.branch false t20284 [(1,t20285),(3,t20286),(5,t20287),(8,t20288)])
theorem t7248_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,4,6,0,5] [] [] t7248 = true := by
  dsimp only [t7248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20284_ok,t20285_ok,t20286_ok,t20287_ok,t20288_ok]
  decide +kernel
def t7247 : CertTree := (.branch false t20279 [(1,t20280),(3,t20281),(7,t20282),(8,t20283)])
theorem t7247_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,4,0,0,5] [] [] t7247 = true := by
  dsimp only [t7247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20279_ok,t20280_ok,t20281_ok,t20282_ok,t20283_ok]
  decide +kernel
def t7246 : CertTree := (.dual 10000 [(312,p 0xaaa520e548314398818c3162882),(938,p 0xaaa520e3c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t7246_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,4,0,0,5] [] [] t7246 = true := by
  decide +kernel
def t7245 : CertTree := (.advance 0 2 t20278)
theorem t7245_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,4,0,0,5] [] [] t7245 = true := by
  dsimp only [t7245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20278_ok]
  decide +kernel
def t7244 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t7244_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,4,0,0,5] [6] [] t7244 = true := by
  decide +kernel
def t7243 : CertTree := (.branch false t20273 [(1,t20274),(3,t20275),(5,t20276),(7,t20277)])
theorem t7243_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,4,0,5,6] [] [] t7243 = true := by
  dsimp only [t7243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20273_ok,t20274_ok,t20275_ok,t20276_ok,t20277_ok]
  decide +kernel
def t7242 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t7242_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,4,6,5,0] [] [] t7242 = true := by
  decide +kernel
def t7241 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t7241_ok : checkTreeNode 11 72 7 [1,0,2,0,3,6,4,0,5,0] [] [] t7241 = true := by
  decide +kernel
def t7240 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7240_ok : checkTreeNode 11 72 7 [1,0,2,6,3,0,4,0,5,0] [] [] t7240 = true := by
  decide +kernel
def t7239 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906),(2,p 0x5294)] [])
theorem t7239_ok : checkTreeNode 11 72 7 [1,6,2,0,3,0,4,0,5,0] [] [] t7239 = true := by
  decide +kernel
def t7238 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t7238_ok : checkTreeNode 11 72 7 [1,0,2,0,3,0,4,0,5,0] [6] [] t7238 = true := by
  decide +kernel
def t7237 : CertTree := (.advance 4 6 t20272)
theorem t7237_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,0,6,5] [] [] t7237 = true := by
  dsimp only [t7237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20272_ok]
  decide +kernel
def t7236 : CertTree := (.advance 4 6 t20271)
theorem t7236_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,6,0,5] [] [] t7236 = true := by
  dsimp only [t7236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20271_ok]
  decide +kernel
def t7235 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t7235_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,6,0,0,5] [] [] t7235 = true := by
  decide +kernel
def t7234 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t7234_ok : checkTreeNode 11 72 7 [1,0,2,6,3,4,0,0,0,5] [] [] t7234 = true := by
  decide +kernel
def t7233 : CertTree := (.conflictDup 0 2 4 6)
theorem t7233_ok : checkTreeNode 11 72 7 [1,6,2,0,3,4,0,0,0,5] [] [] t7233 = true := by
  decide +kernel
def t7232 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t7232_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,0,0,5] [6] [] t7232 = true := by
  decide +kernel
def t7231 : CertTree := (.advance 4 6 t20270)
theorem t7231_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,0,5,6] [] [] t7231 = true := by
  dsimp only [t7231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20270_ok]
  decide +kernel
def t7230 : CertTree := (.advance 4 6 t20269)
theorem t7230_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,6,5,0] [] [] t7230 = true := by
  dsimp only [t7230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20269_ok]
  decide +kernel
def t7229 : CertTree := (.dual 9998 [(714,p 0x1529492a520e290614828f1c831a3082),(1429,p 0x529421080a1082)] [])
theorem t7229_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,6,0,5,0] [] [] t7229 = true := by
  decide +kernel
def t7228 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t7228_ok : checkTreeNode 11 72 7 [1,0,2,6,3,4,0,0,5,0] [] [] t7228 = true := by
  decide +kernel
def t7227 : CertTree := (.conflictDup 0 2 4 6)
theorem t7227_ok : checkTreeNode 11 72 7 [1,6,2,0,3,4,0,0,5,0] [] [] t7227 = true := by
  decide +kernel
def t7226 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t7226_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,0,5,0] [6] [] t7226 = true := by
  decide +kernel
def t7225 : CertTree := (.advance 4 6 t20268)
theorem t7225_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,5,0,6] [] [] t7225 = true := by
  dsimp only [t7225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20268_ok]
  decide +kernel
def t7224 : CertTree := (.dual 10002 [(455,p 0x15294914a41528e612728d18831a3082),(454,p 0x15294914a41524e612728d1883162882),(455,p 0x2a52921ce70e1882),(5000,p 0x5294)] [])
theorem t7224_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,5,6,0] [] [] t7224 = true := by
  decide +kernel
def t7223 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t7223_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,6,5,0,0] [] [] t7223 = true := by
  decide +kernel
def t7222 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t7222_ok : checkTreeNode 11 72 7 [1,0,2,6,3,4,0,5,0,0] [] [] t7222 = true := by
  decide +kernel
def t7221 : CertTree := (.conflictDup 0 2 4 6)
theorem t7221_ok : checkTreeNode 11 72 7 [1,6,2,0,3,4,0,5,0,0] [] [] t7221 = true := by
  decide +kernel
def t7220 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t7220_ok : checkTreeNode 11 72 7 [1,0,2,0,3,4,0,5,0,0] [6] [] t7220 = true := by
  decide +kernel
def t2045 : CertTree := (.branch false t7244 [(1,t7245),(3,t7246),(5,t7247),(7,t7248),(8,t7249)])
theorem t2045_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,4,0,0,5] [] [] t2045 = true := by
  dsimp only [t2045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7244_ok,t7245_ok,t7246_ok,t7247_ok,t7248_ok,t7249_ok]
  decide +kernel
def t2044 : CertTree := (.branch false t7238 [(1,t7239),(3,t7240),(5,t7241),(7,t7242),(9,t7243)])
theorem t2044_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,4,0,5,0] [] [] t2044 = true := by
  dsimp only [t2044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7238_ok,t7239_ok,t7240_ok,t7241_ok,t7242_ok,t7243_ok]
  decide +kernel
def t2043 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t2043_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,4,5,0,0] [] [] t2043 = true := by
  decide +kernel
def t2042 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2042_ok : checkTreeNode 11 72 6 [1,0,2,0,3,5,4,0,0,0] [] [] t2042 = true := by
  decide +kernel
def t2041 : CertTree := (.dual 8 [(1,p 0x2aaaa520e3c7314398818c3162882),(1,p 0xaaa4210)] [])
theorem t2041_ok : checkTreeNode 11 72 6 [1,0,2,5,3,0,4,0,0,0] [] [] t2041 = true := by
  decide +kernel
def t2040 : CertTree := (.dual 10 [(1,p 0x2aaaa4a0e3c731468c41852082902),(4,p 0x154c8420318c),(1,p 0x2a4a52),(2,p 0x5294)] [])
theorem t2040_ok : checkTreeNode 11 72 6 [1,5,2,0,3,0,4,0,0,0] [] [] t2040 = true := by
  decide +kernel
def t2039 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2039_ok : checkTreeNode 11 72 6 [1,0,2,0,3,0,4,0,0,0] [5] [] t2039 = true := by
  decide +kernel
def t2038 : CertTree := (.branch false t7232 [(1,t7233),(3,t7234),(6,t7235),(7,t7236),(8,t7237)])
theorem t2038_ok : checkTreeNode 11 72 6 [1,0,2,0,3,4,0,0,0,5] [] [] t2038 = true := by
  dsimp only [t2038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7232_ok,t7233_ok,t7234_ok,t7235_ok,t7236_ok,t7237_ok]
  decide +kernel
def t2037 : CertTree := (.branch false t7226 [(1,t7227),(3,t7228),(6,t7229),(7,t7230),(9,t7231)])
theorem t2037_ok : checkTreeNode 11 72 6 [1,0,2,0,3,4,0,0,5,0] [] [] t2037 = true := by
  dsimp only [t2037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7226_ok,t7227_ok,t7228_ok,t7229_ok,t7230_ok,t7231_ok]
  decide +kernel
def t2036 : CertTree := (.branch false t7220 [(1,t7221),(3,t7222),(6,t7223),(8,t7224),(9,t7225)])
theorem t2036_ok : checkTreeNode 11 72 6 [1,0,2,0,3,4,0,5,0,0] [] [] t2036 = true := by
  dsimp only [t2036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7220_ok,t7221_ok,t7222_ok,t7223_ok,t7224_ok,t7225_ok]
  decide +kernel
def t2035 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2035_ok : checkTreeNode 11 72 6 [1,0,2,0,3,4,5,0,0,0] [] [] t2035 = true := by
  decide +kernel
def t2034 : CertTree := (.conflictDup 2 4 4 6)
theorem t2034_ok : checkTreeNode 11 72 6 [1,0,2,5,3,4,0,0,0,0] [] [] t2034 = true := by
  decide +kernel
def t2033 : CertTree := (.conflictDup 1 3 4 6)
theorem t2033_ok : checkTreeNode 11 72 6 [1,5,2,0,3,4,0,0,0,0] [] [] t2033 = true := by
  decide +kernel
def t2032 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t2032_ok : checkTreeNode 11 72 6 [1,0,2,0,3,4,0,0,0,0] [5] [] t2032 = true := by
  decide +kernel
def t404 : CertTree := (.branch false t2039 [(1,t2040),(3,t2041),(5,t2042),(7,t2043),(8,t2044),(9,t2045)])
theorem t404_ok : checkTreeNode 11 72 5 [1,0,2,0,3,0,4,0,0,0] [] [] t404 = true := by
  dsimp only [t404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2039_ok,t2040_ok,t2041_ok,t2042_ok,t2043_ok,t2044_ok,t2045_ok]
  decide +kernel
def t403 : CertTree := (.branch false t2032 [(1,t2033),(3,t2034),(6,t2035),(7,t2036),(8,t2037),(9,t2038)])
theorem t403_ok : checkTreeNode 11 72 5 [1,0,2,0,3,4,0,0,0,0] [] [] t403 = true := by
  dsimp only [t403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2032_ok,t2033_ok,t2034_ok,t2035_ok,t2036_ok,t2037_ok,t2038_ok]
  decide +kernel
end Pure11L72
