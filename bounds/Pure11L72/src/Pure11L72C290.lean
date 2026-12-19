import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230597 : CertTree := (.conflictDup 3 6 7 9)
theorem t230597_ok : checkTreeNode 11 72 20 [2,5,10,1,13,8,4,19,3,6] [] [] t230597 = true := by
  decide +kernel
def t230596 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230596_ok : checkTreeNode 11 72 20 [2,5,10,1,13,8,4,0,3,6] [19] [] t230596 = true := by
  decide +kernel
def t230534 : CertTree := (.branch false t230596 [(7,t230597)])
theorem t230534_ok : checkTreeNode 11 72 19 [2,5,10,1,13,8,4,0,3,6] [] [] t230534 = true := by
  dsimp only [t230534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230596_ok,t230597_ok]
  decide +kernel
def t230251 : CertTree := (.advance 0 4 t230534)
theorem t230251_ok : checkTreeNode 11 72 18 [2,5,10,1,13,8,4,0,3,6] [] [] t230251 = true := by
  dsimp only [t230251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230534_ok]
  decide +kernel
def t229644 : CertTree := (.advance 0 3 t230251)
theorem t229644_ok : checkTreeNode 11 72 17 [2,5,10,1,13,8,4,0,3,6] [] [] t229644 = true := by
  dsimp only [t229644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230251_ok]
  decide +kernel
def t228100 : CertTree := (.conflictDup 2 5 6 10)
theorem t228100_ok : checkTreeNode 11 72 16 [2,8,15,1,11,5,14,4,3,6] [] [] t228100 = true := by
  decide +kernel
def t228099 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228099_ok : checkTreeNode 11 72 16 [2,8,0,1,11,5,14,4,3,6] [15] [] t228099 = true := by
  decide +kernel
def t228098 : CertTree := (.advance 1 4 t229644)
theorem t228098_ok : checkTreeNode 11 72 16 [2,5,10,1,13,8,4,0,3,6] [] [] t228098 = true := by
  dsimp only [t228098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229644_ok]
  decide +kernel
def t225061 : CertTree := (.conflictDup 1 4 6 9)
theorem t225061_ok : checkTreeNode 11 72 15 [2,11,9,1,0,6,14,4,3,5] [] [] t225061 = true := by
  decide +kernel
def t225060 : CertTree := (.conflictDup 1 3 4 6)
theorem t225060_ok : checkTreeNode 11 72 15 [2,11,9,1,14,6,0,4,3,5] [] [] t225060 = true := by
  decide +kernel
def t225059 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t225059_ok : checkTreeNode 11 72 15 [2,11,9,1,0,6,0,4,3,5] [14] [] t225059 = true := by
  decide +kernel
def t225058 : CertTree := (.branch false t228099 [(2,t228100)])
theorem t225058_ok : checkTreeNode 11 72 15 [2,8,0,1,11,5,14,4,3,6] [] [] t225058 = true := by
  dsimp only [t225058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228099_ok,t228100_ok]
  decide +kernel
def t225057 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t225057_ok : checkTreeNode 11 72 15 [2,8,14,1,11,5,0,4,3,6] [] [] t225057 = true := by
  decide +kernel
def t225056 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225056_ok : checkTreeNode 11 72 15 [2,8,0,1,11,5,0,4,3,6] [14] [] t225056 = true := by
  decide +kernel
def t225055 : CertTree := (.advance 1 3 t228098)
theorem t225055_ok : checkTreeNode 11 72 15 [2,5,10,1,13,8,4,0,3,6] [] [] t225055 = true := by
  dsimp only [t225055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228098_ok]
  decide +kernel
def t218399 : CertTree := (.branch false t225059 [(4,t225060),(6,t225061)])
theorem t218399_ok : checkTreeNode 11 72 14 [2,11,9,1,0,6,0,4,3,5] [] [] t218399 = true := by
  dsimp only [t218399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225059_ok,t225060_ok,t225061_ok]
  decide +kernel
def t218398 : CertTree := (.branch false t225056 [(2,t225057),(6,t225058)])
theorem t218398_ok : checkTreeNode 11 72 14 [2,8,0,1,11,5,0,4,3,6] [] [] t218398 = true := by
  dsimp only [t218398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225056_ok,t225057_ok,t225058_ok]
  decide +kernel
def t218397 : CertTree := (.conflictDup 4 7 7 10)
theorem t218397_ok : checkTreeNode 11 72 14 [2,7,0,1,11,6,4,13,3,5] [] [] t218397 = true := by
  decide +kernel
def t218396 : CertTree := (.conflictDup 1 4 4 7)
theorem t218396_ok : checkTreeNode 11 72 14 [2,7,13,1,11,6,4,0,3,5] [] [] t218396 = true := by
  decide +kernel
def t218395 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218395_ok : checkTreeNode 11 72 14 [2,7,0,1,11,6,4,0,3,5] [13] [] t218395 = true := by
  decide +kernel
def t218394 : CertTree := (.conflictDup 0 4 7 10)
theorem t218394_ok : checkTreeNode 11 72 14 [2,7,11,1,0,6,4,13,3,5] [] [] t218394 = true := by
  decide +kernel
def t218393 : CertTree := (.conflictDup 1 4 4 6)
theorem t218393_ok : checkTreeNode 11 72 14 [2,7,11,1,13,6,4,0,3,5] [] [] t218393 = true := by
  decide +kernel
def t218392 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218392_ok : checkTreeNode 11 72 14 [2,7,11,1,0,6,4,0,3,5] [13] [] t218392 = true := by
  decide +kernel
def t218391 : CertTree := (.conflictDup 4 7 7 10)
theorem t218391_ok : checkTreeNode 11 72 14 [2,5,0,1,10,8,4,13,3,6] [] [] t218391 = true := by
  decide +kernel
def t218390 : CertTree := (.conflictDup 1 3 4 6)
theorem t218390_ok : checkTreeNode 11 72 14 [2,5,13,1,10,8,4,0,3,6] [] [] t218390 = true := by
  decide +kernel
def t218389 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218389_ok : checkTreeNode 11 72 14 [2,5,0,1,10,8,4,0,3,6] [13] [] t218389 = true := by
  decide +kernel
def t218388 : CertTree := (.conflictDup 1 4 7 9)
theorem t218388_ok : checkTreeNode 11 72 14 [2,5,10,1,0,8,4,13,3,6] [] [] t218388 = true := by
  decide +kernel
def t218387 : CertTree := (.advance 3 5 t225055)
theorem t218387_ok : checkTreeNode 11 72 14 [2,5,10,1,13,8,4,0,3,6] [] [] t218387 = true := by
  dsimp only [t218387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225055_ok]
  decide +kernel
def t218386 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218386_ok : checkTreeNode 11 72 14 [2,5,10,1,0,8,4,0,3,6] [13] [] t218386 = true := by
  decide +kernel
def t204205 : CertTree := (.advance 0 2 t218399)
theorem t204205_ok : checkTreeNode 11 72 13 [2,11,9,1,0,6,0,4,3,5] [] [] t204205 = true := by
  dsimp only [t204205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218399_ok]
  decide +kernel
def t204204 : CertTree := (.advance 7 10 t218398)
theorem t204204_ok : checkTreeNode 11 72 13 [2,8,0,1,11,5,0,4,3,6] [] [] t204204 = true := by
  dsimp only [t204204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218398_ok]
  decide +kernel
def t204203 : CertTree := (.branch false t218395 [(2,t218396),(7,t218397)])
theorem t204203_ok : checkTreeNode 11 72 13 [2,7,0,1,11,6,4,0,3,5] [] [] t204203 = true := by
  dsimp only [t204203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218395_ok,t218396_ok,t218397_ok]
  decide +kernel
def t204202 : CertTree := (.branch false t218392 [(4,t218393),(7,t218394)])
theorem t204202_ok : checkTreeNode 11 72 13 [2,7,11,1,0,6,4,0,3,5] [] [] t204202 = true := by
  dsimp only [t204202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218392_ok,t218393_ok,t218394_ok]
  decide +kernel
def t204201 : CertTree := (.conflictDup 4 6 7 10)
theorem t204201_ok : checkTreeNode 11 72 13 [2,9,0,1,6,12,4,10,3,5] [] [] t204201 = true := by
  decide +kernel
def t204200 : CertTree := (.conflictDup 2 4 7 9)
theorem t204200_ok : checkTreeNode 11 72 13 [2,9,12,1,6,0,4,10,3,5] [] [] t204200 = true := by
  decide +kernel
def t204199 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204199_ok : checkTreeNode 11 72 13 [2,9,0,1,6,0,4,10,3,5] [12] [] t204199 = true := by
  decide +kernel
def t204198 : CertTree := (.conflictDup 4 7 7 10)
theorem t204198_ok : checkTreeNode 11 72 13 [2,9,0,1,6,10,4,12,3,5] [] [] t204198 = true := by
  decide +kernel
def t204197 : CertTree := (.conflictDup 1 3 3 7)
theorem t204197_ok : checkTreeNode 11 72 13 [2,9,12,1,6,10,4,0,3,5] [] [] t204197 = true := by
  decide +kernel
def t204196 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204196_ok : checkTreeNode 11 72 13 [2,9,0,1,6,10,4,0,3,5] [12] [] t204196 = true := by
  decide +kernel
def t204195 : CertTree := (.conflictDup 1 3 7 9)
theorem t204195_ok : checkTreeNode 11 72 13 [2,9,6,1,0,10,4,12,3,5] [] [] t204195 = true := by
  decide +kernel
def t204194 : CertTree := (.dual 10002 [(1667,p 0x2a520e)] [])
theorem t204194_ok : checkTreeNode 11 72 13 [2,9,6,1,12,10,4,0,3,5] [] [] t204194 = true := by
  decide +kernel
def t204193 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204193_ok : checkTreeNode 11 72 13 [2,9,6,1,0,10,4,0,3,5] [12] [] t204193 = true := by
  decide +kernel
def t204192 : CertTree := (.branch false t218389 [(2,t218390),(7,t218391)])
theorem t204192_ok : checkTreeNode 11 72 13 [2,5,0,1,10,8,4,0,3,6] [] [] t204192 = true := by
  dsimp only [t204192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218389_ok,t218390_ok,t218391_ok]
  decide +kernel
def t204191 : CertTree := (.branch false t218386 [(4,t218387),(7,t218388)])
theorem t204191_ok : checkTreeNode 11 72 13 [2,5,10,1,0,8,4,0,3,6] [] [] t204191 = true := by
  dsimp only [t204191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218386_ok,t218387_ok,t218388_ok]
  decide +kernel
def t178602 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t178602_ok : checkTreeNode 11 72 12 [2,0,9,1,0,6,11,4,3,5] [] [] t178602 = true := by
  decide +kernel
def t178601 : CertTree := (.conflictDup 3 5 7 10)
theorem t178601_ok : checkTreeNode 11 72 12 [2,0,9,1,11,6,0,4,3,5] [] [] t178601 = true := by
  decide +kernel
def t178600 : CertTree := (.advance 7 10 t204205)
theorem t178600_ok : checkTreeNode 11 72 12 [2,11,9,1,0,6,0,4,3,5] [] [] t178600 = true := by
  dsimp only [t178600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204205_ok]
  decide +kernel
def t178599 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t178599_ok : checkTreeNode 11 72 12 [2,0,9,1,0,6,0,4,3,5] [11] [] t178599 = true := by
  decide +kernel
def t178598 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178598_ok : checkTreeNode 11 72 12 [2,8,0,1,0,5,11,4,3,6] [] [] t178598 = true := by
  decide +kernel
def t178597 : CertTree := (.advance 3 5 t204204)
theorem t178597_ok : checkTreeNode 11 72 12 [2,8,0,1,11,5,0,4,3,6] [] [] t178597 = true := by
  dsimp only [t178597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204204_ok]
  decide +kernel
def t178596 : CertTree := (.dual 5 [(1,p 0x2641cc3462902946)] [])
theorem t178596_ok : checkTreeNode 11 72 12 [2,8,11,1,0,5,0,4,3,6] [] [] t178596 = true := by
  decide +kernel
def t178595 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t178595_ok : checkTreeNode 11 72 12 [2,8,0,1,0,5,0,4,3,6] [11] [] t178595 = true := by
  decide +kernel
def t178594 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178594_ok : checkTreeNode 11 72 12 [2,7,0,1,0,6,4,11,3,5] [] [] t178594 = true := by
  decide +kernel
def t178593 : CertTree := (.advance 3 5 t204203)
theorem t178593_ok : checkTreeNode 11 72 12 [2,7,0,1,11,6,4,0,3,5] [] [] t178593 = true := by
  dsimp only [t178593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204203_ok]
  decide +kernel
def t178592 : CertTree := (.advance 2 4 t204202)
theorem t178592_ok : checkTreeNode 11 72 12 [2,7,11,1,0,6,4,0,3,5] [] [] t178592 = true := by
  dsimp only [t178592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204202_ok]
  decide +kernel
def t178591 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178591_ok : checkTreeNode 11 72 12 [2,7,0,1,0,6,4,0,3,5] [11] [] t178591 = true := by
  decide +kernel
def t178590 : CertTree := (.branch false t204199 [(2,t204200),(5,t204201)])
theorem t178590_ok : checkTreeNode 11 72 12 [2,9,0,1,6,0,4,10,3,5] [] [] t178590 = true := by
  dsimp only [t178590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204199_ok,t204200_ok,t204201_ok]
  decide +kernel
def t178589 : CertTree := (.branch false t204196 [(2,t204197),(7,t204198)])
theorem t178589_ok : checkTreeNode 11 72 12 [2,9,0,1,6,10,4,0,3,5] [] [] t178589 = true := by
  dsimp only [t178589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204196_ok,t204197_ok,t204198_ok]
  decide +kernel
def t178588 : CertTree := (.conflictDup 0 4 7 10)
theorem t178588_ok : checkTreeNode 11 72 12 [2,10,6,1,0,9,4,11,3,5] [] [] t178588 = true := by
  decide +kernel
def t178587 : CertTree := (.conflictDup 0 2 3 5)
theorem t178587_ok : checkTreeNode 11 72 12 [2,10,6,1,11,9,4,0,3,5] [] [] t178587 = true := by
  decide +kernel
def t178586 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t178586_ok : checkTreeNode 11 72 12 [2,10,6,1,0,9,4,0,3,5] [11] [] t178586 = true := by
  decide +kernel
def t178585 : CertTree := (.branch false t204193 [(4,t204194),(7,t204195)])
theorem t178585_ok : checkTreeNode 11 72 12 [2,9,6,1,0,10,4,0,3,5] [] [] t178585 = true := by
  dsimp only [t178585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204193_ok,t204194_ok,t204195_ok]
  decide +kernel
def t178584 : CertTree := (.advance 5 7 t204192)
theorem t178584_ok : checkTreeNode 11 72 12 [2,5,0,1,10,8,4,0,3,6] [] [] t178584 = true := by
  dsimp only [t178584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204192_ok]
  decide +kernel
def t178583 : CertTree := (.advance 5 7 t204191)
theorem t178583_ok : checkTreeNode 11 72 12 [2,5,10,1,0,8,4,0,3,6] [] [] t178583 = true := by
  dsimp only [t178583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204191_ok]
  decide +kernel
def t144755 : CertTree := (.branch false t178599 [(1,t178600),(4,t178601),(6,t178602)])
theorem t144755_ok : checkTreeNode 11 72 11 [2,0,9,1,0,6,0,4,3,5] [] [] t144755 = true := by
  dsimp only [t144755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178599_ok,t178600_ok,t178601_ok,t178602_ok]
  decide +kernel
def t144754 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144754_ok : checkTreeNode 11 72 11 [2,9,0,1,0,6,10,4,3,5] [] [] t144754 = true := by
  decide +kernel
def t144753 : CertTree := (.conflictDup 0 2 3 5)
theorem t144753_ok : checkTreeNode 11 72 11 [2,9,0,1,10,6,0,4,3,5] [] [] t144753 = true := by
  decide +kernel
def t144752 : CertTree := (.conflictDup 0 2 2 4)
theorem t144752_ok : checkTreeNode 11 72 11 [2,9,10,1,0,6,0,4,3,5] [] [] t144752 = true := by
  decide +kernel
def t144751 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144751_ok : checkTreeNode 11 72 11 [2,9,0,1,0,6,0,4,3,5] [10] [] t144751 = true := by
  decide +kernel
def t144750 : CertTree := (.branch false t178595 [(2,t178596),(4,t178597),(6,t178598)])
theorem t144750_ok : checkTreeNode 11 72 11 [2,8,0,1,0,5,0,4,3,6] [] [] t144750 = true := by
  dsimp only [t144750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178595_ok,t178596_ok,t178597_ok,t178598_ok]
  decide +kernel
def t144749 : CertTree := (.branch false t178591 [(2,t178592),(4,t178593),(7,t178594)])
theorem t144749_ok : checkTreeNode 11 72 11 [2,7,0,1,0,6,4,0,3,5] [] [] t144749 = true := by
  dsimp only [t144749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178591_ok,t178592_ok,t178593_ok,t178594_ok]
  decide +kernel
def t144748 : CertTree := (.conflictDup 3 6 7 10)
theorem t144748_ok : checkTreeNode 11 72 11 [2,0,0,1,6,10,4,9,3,5] [] [] t144748 = true := by
  decide +kernel
def t144747 : CertTree := (.conflictDup 2 5 7 10)
theorem t144747_ok : checkTreeNode 11 72 11 [2,0,10,1,6,0,4,9,3,5] [] [] t144747 = true := by
  decide +kernel
def t144746 : CertTree := (.conflictDup 0 2 7 9)
theorem t144746_ok : checkTreeNode 11 72 11 [2,10,0,1,6,0,4,9,3,5] [] [] t144746 = true := by
  decide +kernel
def t144745 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t144745_ok : checkTreeNode 11 72 11 [2,0,0,1,6,0,4,9,3,5] [10] [] t144745 = true := by
  decide +kernel
def t144744 : CertTree := (.advance 0 2 t178590)
theorem t144744_ok : checkTreeNode 11 72 11 [2,9,0,1,6,0,4,10,3,5] [] [] t144744 = true := by
  dsimp only [t144744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178590_ok]
  decide +kernel
def t144743 : CertTree := (.advance 0 2 t178589)
theorem t144743_ok : checkTreeNode 11 72 11 [2,9,0,1,6,10,4,0,3,5] [] [] t144743 = true := by
  dsimp only [t144743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178589_ok]
  decide +kernel
def t144742 : CertTree := (.conflictDup 0 2 2 4)
theorem t144742_ok : checkTreeNode 11 72 11 [2,9,10,1,6,0,4,0,3,5] [] [] t144742 = true := by
  decide +kernel
def t144741 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144741_ok : checkTreeNode 11 72 11 [2,9,0,1,6,0,4,0,3,5] [10] [] t144741 = true := by
  decide +kernel
def t144740 : CertTree := (.conflictDup 5 7 7 9)
theorem t144740_ok : checkTreeNode 11 72 11 [2,0,6,1,0,9,4,10,3,5] [] [] t144740 = true := by
  decide +kernel
def t144739 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144739_ok : checkTreeNode 11 72 11 [2,0,6,1,10,9,4,0,3,5] [] [] t144739 = true := by
  decide +kernel
def t144738 : CertTree := (.branch false t178586 [(4,t178587),(7,t178588)])
theorem t144738_ok : checkTreeNode 11 72 11 [2,10,6,1,0,9,4,0,3,5] [] [] t144738 = true := by
  dsimp only [t144738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178586_ok,t178587_ok,t178588_ok]
  decide +kernel
def t144737 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144737_ok : checkTreeNode 11 72 11 [2,0,6,1,0,9,4,0,3,5] [10] [] t144737 = true := by
  decide +kernel
def t144736 : CertTree := (.conflictDup 0 4 7 10)
theorem t144736_ok : checkTreeNode 11 72 11 [2,9,6,1,0,0,4,10,3,5] [] [] t144736 = true := by
  decide +kernel
def t144735 : CertTree := (.advance 0 2 t178585)
theorem t144735_ok : checkTreeNode 11 72 11 [2,9,6,1,0,10,4,0,3,5] [] [] t144735 = true := by
  dsimp only [t144735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178585_ok]
  decide +kernel
def t144734 : CertTree := (.conflictDup 0 2 3 5)
theorem t144734_ok : checkTreeNode 11 72 11 [2,9,6,1,10,0,4,0,3,5] [] [] t144734 = true := by
  decide +kernel
def t144733 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t144733_ok : checkTreeNode 11 72 11 [2,9,6,1,0,0,4,0,3,5] [10] [] t144733 = true := by
  decide +kernel
def t144732 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t144732_ok : checkTreeNode 11 72 11 [2,5,0,1,0,10,4,8,3,6] [] [] t144732 = true := by
  decide +kernel
def t144731 : CertTree := (.conflictDup 3 5 7 9)
theorem t144731_ok : checkTreeNode 11 72 11 [2,5,0,1,10,0,4,8,3,6] [] [] t144731 = true := by
  decide +kernel
def t144730 : CertTree := (.conflictDup 0 3 7 10)
theorem t144730_ok : checkTreeNode 11 72 11 [2,5,10,1,0,0,4,8,3,6] [] [] t144730 = true := by
  decide +kernel
def t144729 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144729_ok : checkTreeNode 11 72 11 [2,5,0,1,0,0,4,8,3,6] [10] [] t144729 = true := by
  decide +kernel
def t144728 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t144728_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,4,10,3,6] [] [] t144728 = true := by
  decide +kernel
def t144727 : CertTree := (.advance 3 5 t178584)
theorem t144727_ok : checkTreeNode 11 72 11 [2,5,0,1,10,8,4,0,3,6] [] [] t144727 = true := by
  dsimp only [t144727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178584_ok]
  decide +kernel
def t144726 : CertTree := (.advance 2 4 t178583)
theorem t144726_ok : checkTreeNode 11 72 11 [2,5,10,1,0,8,4,0,3,6] [] [] t144726 = true := by
  dsimp only [t144726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178583_ok]
  decide +kernel
def t144725 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t144725_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,4,0,3,6] [10] [] t144725 = true := by
  decide +kernel
def t105532 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t105532_ok : checkTreeNode 11 72 10 [2,0,0,1,0,6,9,4,3,5] [] [] t105532 = true := by
  decide +kernel
def t105531 : CertTree := (.dual 4 [(1,p 0x4c739848a1082),(1,p 0x48a1082)] [])
theorem t105531_ok : checkTreeNode 11 72 10 [2,0,0,1,9,6,0,4,3,5] [] [] t105531 = true := by
  decide +kernel
def t105530 : CertTree := (.advance 2 4 t144755)
theorem t105530_ok : checkTreeNode 11 72 10 [2,0,9,1,0,6,0,4,3,5] [] [] t105530 = true := by
  dsimp only [t105530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144755_ok]
  decide +kernel
def t105529 : CertTree := (.branch false t144751 [(2,t144752),(4,t144753),(6,t144754)])
theorem t105529_ok : checkTreeNode 11 72 10 [2,9,0,1,0,6,0,4,3,5] [] [] t105529 = true := by
  dsimp only [t105529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144751_ok,t144752_ok,t144753_ok,t144754_ok]
  decide +kernel
def t105528 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105528_ok : checkTreeNode 11 72 10 [2,0,0,1,0,6,0,4,3,5] [9] [] t105528 = true := by
  decide +kernel
def t105527 : CertTree := (.advance 0 2 t144750)
theorem t105527_ok : checkTreeNode 11 72 10 [2,8,0,1,0,5,0,4,3,6] [] [] t105527 = true := by
  dsimp only [t105527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144750_ok]
  decide +kernel
def t105526 : CertTree := (.advance 5 7 t144749)
theorem t105526_ok : checkTreeNode 11 72 10 [2,7,0,1,0,6,4,0,3,5] [] [] t105526 = true := by
  dsimp only [t105526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144749_ok]
  decide +kernel
def t105525 : CertTree := (.branch false t144745 [(1,t144746),(2,t144747),(5,t144748)])
theorem t105525_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,4,9,3,5] [] [] t105525 = true := by
  dsimp only [t105525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144745_ok,t144746_ok,t144747_ok,t144748_ok]
  decide +kernel
def t105524 : CertTree := (.dual 33 [(2,p 0x2a520e29061282894107962882),(1,p 0xa9483884187962882)] [])
theorem t105524_ok : checkTreeNode 11 72 10 [2,0,0,1,6,9,4,0,3,5] [] [] t105524 = true := by
  decide +kernel
def t105523 : CertTree := (.dual 6 [(1,p 0x1529071e398a1cc4122082)] [])
theorem t105523_ok : checkTreeNode 11 72 10 [2,0,9,1,6,0,4,0,3,5] [] [] t105523 = true := by
  decide +kernel
def t105522 : CertTree := (.branch false t144741 [(2,t144742),(5,t144743),(7,t144744)])
theorem t105522_ok : checkTreeNode 11 72 10 [2,9,0,1,6,0,4,0,3,5] [] [] t105522 = true := by
  dsimp only [t105522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144741_ok,t144742_ok,t144743_ok,t144744_ok]
  decide +kernel
def t105521 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105521_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,4,0,3,5] [9] [] t105521 = true := by
  decide +kernel
def t105520 : CertTree := (.dual 10002 [(1000,p 0x99e314818a3122082),(667,p 0x79a294814a3122082)] [])
theorem t105520_ok : checkTreeNode 11 72 10 [2,0,6,1,0,0,4,9,3,5] [] [] t105520 = true := by
  decide +kernel
def t105519 : CertTree := (.branch false t144737 [(1,t144738),(4,t144739),(7,t144740)])
theorem t105519_ok : checkTreeNode 11 72 10 [2,0,6,1,0,9,4,0,3,5] [] [] t105519 = true := by
  dsimp only [t105519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144737_ok,t144738_ok,t144739_ok,t144740_ok]
  decide +kernel
def t105518 : CertTree := (.dual 10003 [(545,p 0x2a520e44731439881cc3162882),(182,p 0x15290722398a18c4162082),(546,p 0x15290722398a18c4122082),(182,p 0x1529071e318a18c4122082)] [])
theorem t105518_ok : checkTreeNode 11 72 10 [2,0,6,1,9,0,4,0,3,5] [] [] t105518 = true := by
  decide +kernel
def t105517 : CertTree := (.branch false t144733 [(4,t144734),(5,t144735),(7,t144736)])
theorem t105517_ok : checkTreeNode 11 72 10 [2,9,6,1,0,0,4,0,3,5] [] [] t105517 = true := by
  dsimp only [t105517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144733_ok,t144734_ok,t144735_ok,t144736_ok]
  decide +kernel
def t105516 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t105516_ok : checkTreeNode 11 72 10 [2,0,6,1,0,0,4,0,3,5] [9] [] t105516 = true := by
  decide +kernel
def t105515 : CertTree := (.branch false t144729 [(2,t144730),(4,t144731),(5,t144732)])
theorem t105515_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,4,8,3,6] [] [] t105515 = true := by
  dsimp only [t105515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144729_ok,t144730_ok,t144731_ok,t144732_ok]
  decide +kernel
def t105514 : CertTree := (.branch false t144725 [(2,t144726),(4,t144727),(7,t144728)])
theorem t105514_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,4,0,3,6] [] [] t105514 = true := by
  dsimp only [t105514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144725_ok,t144726_ok,t144727_ok,t144728_ok]
  decide +kernel
def t66468 : CertTree := (.branch false t105528 [(1,t105529),(2,t105530),(4,t105531),(6,t105532)])
theorem t66468_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,0,4,3,5] [] [] t66468 = true := by
  dsimp only [t66468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105528_ok,t105529_ok,t105530_ok,t105531_ok,t105532_ok]
  decide +kernel
def t66467 : CertTree := (.conflictDup 5 7 7 10)
theorem t66467_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,8,4,3,6] [] [] t66467 = true := by
  decide +kernel
def t66466 : CertTree := (.conflictDup 3 5 8 10)
theorem t66466_ok : checkTreeNode 11 72 9 [2,0,0,1,8,5,0,4,3,6] [] [] t66466 = true := by
  decide +kernel
def t66465 : CertTree := (.conflictDup 2 4 8 10)
theorem t66465_ok : checkTreeNode 11 72 9 [2,0,8,1,0,5,0,4,3,6] [] [] t66465 = true := by
  decide +kernel
def t66464 : CertTree := (.advance 8 10 t105527)
theorem t66464_ok : checkTreeNode 11 72 9 [2,8,0,1,0,5,0,4,3,6] [] [] t66464 = true := by
  dsimp only [t66464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105527_ok]
  decide +kernel
def t66463 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66463_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,0,4,3,6] [8] [] t66463 = true := by
  decide +kernel
def t66462 : CertTree := (.advance 0 2 t105526)
theorem t66462_ok : checkTreeNode 11 72 9 [2,7,0,1,0,6,4,0,3,5] [] [] t66462 = true := by
  dsimp only [t66462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105526_ok]
  decide +kernel
def t66461 : CertTree := (.branch false t105521 [(1,t105522),(2,t105523),(5,t105524),(7,t105525)])
theorem t66461_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,4,0,3,5] [] [] t66461 = true := by
  dsimp only [t66461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105521_ok,t105522_ok,t105523_ok,t105524_ok,t105525_ok]
  decide +kernel
def t66460 : CertTree := (.branch false t105516 [(1,t105517),(4,t105518),(5,t105519),(7,t105520)])
theorem t66460_ok : checkTreeNode 11 72 9 [2,0,6,1,0,0,4,0,3,5] [] [] t66460 = true := by
  dsimp only [t66460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105516_ok,t105517_ok,t105518_ok,t105519_ok,t105520_ok]
  decide +kernel
def t66459 : CertTree := (.advance 8 10 t105515)
theorem t66459_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,4,8,3,6] [] [] t66459 = true := by
  dsimp only [t66459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105515_ok]
  decide +kernel
def t66458 : CertTree := (.advance 8 10 t105514)
theorem t66458_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,4,0,3,6] [] [] t66458 = true := by
  dsimp only [t66458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105514_ok]
  decide +kernel
def t66457 : CertTree := (.conflictDup 3 5 8 10)
theorem t66457_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,4,0,3,6] [] [] t66457 = true := by
  decide +kernel
def t66456 : CertTree := (.conflictDup 2 4 8 10)
theorem t66456_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,4,0,3,6] [] [] t66456 = true := by
  decide +kernel
def t66455 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66455_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,4,0,3,6] [8] [] t66455 = true := by
  decide +kernel
def t35233 : CertTree := (.advance 8 10 t66468)
theorem t35233_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,0,4,3,5] [] [] t35233 = true := by
  dsimp only [t35233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66468_ok]
  decide +kernel
def t35232 : CertTree := (.branch false t66463 [(1,t66464),(2,t66465),(4,t66466),(6,t66467)])
theorem t35232_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,0,4,3,6] [] [] t35232 = true := by
  dsimp only [t35232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66463_ok,t66464_ok,t66465_ok,t66466_ok,t66467_ok]
  decide +kernel
def t35231 : CertTree := (.conflictDup 5 7 7 9)
theorem t35231_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,4,7,3,5] [] [] t35231 = true := by
  decide +kernel
def t35230 : CertTree := (.conflictDup 3 5 8 10)
theorem t35230_ok : checkTreeNode 11 72 8 [2,0,0,1,7,6,4,0,3,5] [] [] t35230 = true := by
  decide +kernel
def t35229 : CertTree := (.conflictDup 2 4 8 10)
theorem t35229_ok : checkTreeNode 11 72 8 [2,0,7,1,0,6,4,0,3,5] [] [] t35229 = true := by
  decide +kernel
def t35228 : CertTree := (.advance 8 10 t66462)
theorem t35228_ok : checkTreeNode 11 72 8 [2,7,0,1,0,6,4,0,3,5] [] [] t35228 = true := by
  dsimp only [t35228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66462_ok]
  decide +kernel
def t35227 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t35227_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,4,0,3,5] [7] [] t35227 = true := by
  decide +kernel
def t35226 : CertTree := (.advance 8 10 t66461)
theorem t35226_ok : checkTreeNode 11 72 8 [2,0,0,1,6,0,4,0,3,5] [] [] t35226 = true := by
  dsimp only [t35226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66461_ok]
  decide +kernel
def t35225 : CertTree := (.advance 8 10 t66460)
theorem t35225_ok : checkTreeNode 11 72 8 [2,0,6,1,0,0,4,0,3,5] [] [] t35225 = true := by
  dsimp only [t35225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66460_ok]
  decide +kernel
def t35224 : CertTree := (.branch false t66455 [(2,t66456),(4,t66457),(5,t66458),(7,t66459)])
theorem t35224_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,4,0,3,6] [] [] t35224 = true := by
  dsimp only [t35224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66455_ok,t66456_ok,t66457_ok,t66458_ok,t66459_ok]
  decide +kernel
def t15813 : CertTree := (.dual 10003 [(323,p 0x154482905922082),(645,p 0x113c62905922082),(1613,p 0xd2c529048a1082),(967,p 0x63181084)] [])
theorem t15813_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,6,4,3,5] [] [] t15813 = true := by
  decide +kernel
def t15812 : CertTree := (.advance 7 9 t35233)
theorem t15812_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,0,4,3,5] [] [] t15812 = true := by
  dsimp only [t15812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35233_ok]
  decide +kernel
def t15811 : CertTree := (.conflictDup 3 5 7 9)
theorem t15811_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,0,4,3,5] [] [] t15811 = true := by
  decide +kernel
def t15810 : CertTree := (.conflictDup 2 4 7 9)
theorem t15810_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,0,4,3,5] [] [] t15810 = true := by
  decide +kernel
def t15809 : CertTree := (.conflictDup 0 2 8 10)
theorem t15809_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,0,4,3,5] [] [] t15809 = true := by
  decide +kernel
def t15808 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15808_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,0,4,3,5] [6] [] t15808 = true := by
  decide +kernel
def t15807 : CertTree := (.advance 7 9 t35232)
theorem t15807_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,4,3,6] [] [] t15807 = true := by
  dsimp only [t15807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35232_ok]
  decide +kernel
def t15806 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15806_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,6,4,3,0] [] [] t15806 = true := by
  decide +kernel
def t15805 : CertTree := (.conflictDup 3 5 7 9)
theorem t15805_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,0,4,3,0] [] [] t15805 = true := by
  decide +kernel
def t15804 : CertTree := (.conflictDup 2 4 7 9)
theorem t15804_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,0,4,3,0] [] [] t15804 = true := by
  decide +kernel
def t15803 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t15803_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,0,4,3,0] [] [] t15803 = true := by
  decide +kernel
def t15802 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t15802_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,4,3,0] [6] [] t15802 = true := by
  decide +kernel
def t15801 : CertTree := (.dual 10003 [(323,p 0x154482905922082),(645,p 0x113c62905922082),(1613,p 0xd2c529048a1082),(967,p 0x63181084)] [])
theorem t15801_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,6,3,5] [] [] t15801 = true := by
  decide +kernel
def t15800 : CertTree := (.branch false t35227 [(1,t35228),(2,t35229),(4,t35230),(7,t35231)])
theorem t15800_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,4,0,3,5] [] [] t15800 = true := by
  dsimp only [t15800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35227_ok,t35228_ok,t35229_ok,t35230_ok,t35231_ok]
  decide +kernel
def t15799 : CertTree := (.advance 3 5 t35226)
theorem t15799_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,4,0,3,5] [] [] t15799 = true := by
  dsimp only [t15799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35226_ok]
  decide +kernel
def t15798 : CertTree := (.advance 2 4 t35225)
theorem t15798_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,4,0,3,5] [] [] t15798 = true := by
  dsimp only [t15798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35225_ok]
  decide +kernel
def t15797 : CertTree := (.conflictDup 0 2 8 10)
theorem t15797_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,4,0,3,5] [] [] t15797 = true := by
  decide +kernel
def t15796 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t15796_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,0,3,5] [6] [] t15796 = true := by
  decide +kernel
def t15795 : CertTree := (.conflictDup 5 7 8 10)
theorem t15795_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,4,0,3,6] [] [] t15795 = true := by
  decide +kernel
def t15794 : CertTree := (.conflictDup 5 7 7 9)
theorem t15794_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,4,6,3,0] [] [] t15794 = true := by
  decide +kernel
def t15793 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t15793_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,4,0,3,0] [] [] t15793 = true := by
  decide +kernel
def t15792 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t15792_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,4,0,3,0] [] [] t15792 = true := by
  decide +kernel
def t15791 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t15791_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,4,0,3,0] [] [] t15791 = true := by
  decide +kernel
def t15790 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15790_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,4,0,3,0] [6] [] t15790 = true := by
  decide +kernel
def t15789 : CertTree := (.advance 0 2 t35224)
theorem t15789_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,4,0,3,6] [] [] t15789 = true := by
  dsimp only [t15789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35224_ok]
  decide +kernel
def t15788 : CertTree := (.dual 10004 [(78,p 0x15294914a40a51caa6494834618828c2),(310,p 0x15294914a40a51c99e31482c418820c2),(620,p 0x15294914a40a51c99a31482c418820c2),(310,p 0x15294914a40a51c89a31482c418820c2),(232,p 0x15294914a40d34629020c6),(698,p 0xa94a48a5206962948),(1861,p 0x5294)] [])
theorem t15788_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,4,6,3,0] [] [] t15788 = true := by
  decide +kernel
def t15787 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e39482c518820c2),(666,p 0x1529492a520e21061e39482c418820c2),(4667,p 0x5294)] [])
theorem t15787_ok : checkTreeNode 11 72 7 [2,5,0,1,0,6,4,0,3,0] [] [] t15787 = true := by
  decide +kernel
def t15786 : CertTree := (.conflictDup 0 2 3 5)
theorem t15786_ok : checkTreeNode 11 72 7 [2,5,0,1,6,0,4,0,3,0] [] [] t15786 = true := by
  decide +kernel
def t15785 : CertTree := (.conflictDup 0 2 2 4)
theorem t15785_ok : checkTreeNode 11 72 7 [2,5,6,1,0,0,4,0,3,0] [] [] t15785 = true := by
  decide +kernel
def t15784 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t15784_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,4,0,3,0] [6] [] t15784 = true := by
  decide +kernel
def t5439 : CertTree := (.branch false t15808 [(1,t15809),(2,t15810),(4,t15811),(5,t15812),(6,t15813)])
theorem t5439_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,4,3,5] [] [] t5439 = true := by
  dsimp only [t5439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15808_ok,t15809_ok,t15810_ok,t15811_ok,t15812_ok,t15813_ok]
  decide +kernel
def t5438 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t5438_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,5,4,3,0] [] [] t5438 = true := by
  decide +kernel
def t5437 : CertTree := (.branch false t15802 [(1,t15803),(2,t15804),(4,t15805),(6,t15806),(9,t15807)])
theorem t5437_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,0,4,3,0] [] [] t5437 = true := by
  dsimp only [t5437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15802_ok,t15803_ok,t15804_ok,t15805_ok,t15806_ok,t15807_ok]
  decide +kernel
def t5436 : CertTree := (.dual 10000 [(357,p 0x2a529229482a99262883106962882),(357,p 0x2a529229482668c628631058e1882),(2322,p 0x15294914a41134631448a1082),(535,p 0x294a0a1082)] [])
theorem t5436_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,0,4,3,0] [] [] t5436 = true := by
  decide +kernel
def t5435 : CertTree := (.dual 10002 [(556,p 0x2a529229482a99e314818a3122082),(555,p 0x2a529229482a89a314818a3122082),(556,p 0x2a529229482679a314814a3122082),(3889,p 0x5294)] [])
theorem t5435_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,0,4,3,0] [] [] t5435 = true := by
  decide +kernel
def t5434 : CertTree := (.conflictDup 0 2 7 9)
theorem t5434_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,0,4,3,0] [] [] t5434 = true := by
  decide +kernel
def t5433 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t5433_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,4,3,0] [5] [] t5433 = true := by
  decide +kernel
def t5432 : CertTree := (.branch false t15796 [(1,t15797),(2,t15798),(4,t15799),(5,t15800),(7,t15801)])
theorem t5432_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,0,3,5] [] [] t5432 = true := by
  dsimp only [t5432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15796_ok,t15797_ok,t15798_ok,t15799_ok,t15800_ok,t15801_ok]
  decide +kernel
def t5431 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t5431_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,5,3,0] [] [] t5431 = true := by
  decide +kernel
def t5430 : CertTree := (.branch false t15790 [(1,t15791),(2,t15792),(4,t15793),(7,t15794),(9,t15795)])
theorem t5430_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,4,0,3,0] [] [] t5430 = true := by
  dsimp only [t5430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15790_ok,t15791_ok,t15792_ok,t15793_ok,t15794_ok,t15795_ok]
  decide +kernel
def t5429 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e62873105962082),(666,p 0x2a529254a41c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t5429_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,4,0,3,0] [] [] t5429 = true := by
  decide +kernel
def t5428 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t5428_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,4,0,3,0] [] [] t5428 = true := by
  decide +kernel
def t5427 : CertTree := (.branch false t15784 [(2,t15785),(4,t15786),(5,t15787),(7,t15788),(9,t15789)])
theorem t5427_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,4,0,3,0] [] [] t5427 = true := by
  dsimp only [t5427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15784_ok,t15785_ok,t15786_ok,t15787_ok,t15788_ok,t15789_ok]
  decide +kernel
def t5426 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t5426_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,0,3,0] [5] [] t5426 = true := by
  decide +kernel
def t1450 : CertTree := (.dual 30 [(1,p 0x5555554472906962882),(2,p 0x5555513c62905922082),(2,p 0x5553cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t1450_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,0,0,0,3] [4] [] t1450 = true := by
  decide +kernel
def t1448 : CertTree := (.branch false t5433 [(1,t5434),(2,t5435),(4,t5436),(5,t5437),(6,t5438),(9,t5439)])
theorem t1448_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,0,4,3,0] [] [] t1448 = true := by
  dsimp only [t1448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5433_ok,t5434_ok,t5435_ok,t5436_ok,t5437_ok,t5438_ok,t5439_ok]
  decide +kernel
def t1447 : CertTree := (.branch false t5426 [(1,t5427),(2,t5428),(4,t5429),(5,t5430),(7,t5431),(9,t5432)])
theorem t1447_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,4,0,3,0] [] [] t1447 = true := by
  dsimp only [t1447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5426_ok,t5427_ok,t5428_ok,t5429_ok,t5430_ok,t5431_ok,t5432_ok]
  decide +kernel
end Pure11L72
