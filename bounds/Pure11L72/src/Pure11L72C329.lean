import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228295 : CertTree := (.conflictDup 1 5 6 10)
theorem t228295_ok : checkTreeNode 11 72 16 [2,4,15,10,1,7,13,3,9,5] [] [] t228295 = true := by
  decide +kernel
def t228294 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228294_ok : checkTreeNode 11 72 16 [2,4,0,10,1,7,13,3,9,5] [15] [] t228294 = true := by
  decide +kernel
def t228293 : CertTree := (.conflictDup 1 4 5 8)
theorem t228293_ok : checkTreeNode 11 72 16 [2,4,15,7,1,10,13,3,9,5] [] [] t228293 = true := by
  decide +kernel
def t228292 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228292_ok : checkTreeNode 11 72 16 [2,4,0,7,1,10,13,3,9,5] [15] [] t228292 = true := by
  decide +kernel
def t225383 : CertTree := (.branch false t228294 [(2,t228295)])
theorem t225383_ok : checkTreeNode 11 72 15 [2,4,0,10,1,7,13,3,9,5] [] [] t225383 = true := by
  dsimp only [t225383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228294_ok,t228295_ok]
  decide +kernel
def t225382 : CertTree := (.branch false t228292 [(2,t228293)])
theorem t225382_ok : checkTreeNode 11 72 15 [2,4,0,7,1,10,13,3,9,5] [] [] t225382 = true := by
  dsimp only [t225382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228292_ok,t228293_ok]
  decide +kernel
def t219346 : CertTree := (.conflictDup 4 6 8 10)
theorem t219346_ok : checkTreeNode 11 72 14 [2,6,0,10,1,13,4,3,9,5] [] [] t219346 = true := by
  decide +kernel
def t219345 : CertTree := (.conflictDup 0 3 6 10)
theorem t219345_ok : checkTreeNode 11 72 14 [2,6,13,10,1,0,4,3,9,5] [] [] t219345 = true := by
  decide +kernel
def t219344 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219344_ok : checkTreeNode 11 72 14 [2,6,0,10,1,0,4,3,9,5] [13] [] t219344 = true := by
  decide +kernel
def t219343 : CertTree := (.conflictDup 4 6 6 8)
theorem t219343_ok : checkTreeNode 11 72 14 [2,4,0,8,1,13,11,3,7,5] [] [] t219343 = true := by
  decide +kernel
def t219342 : CertTree := (.conflictDup 1 5 6 10)
theorem t219342_ok : checkTreeNode 11 72 14 [2,4,13,8,1,0,11,3,7,5] [] [] t219342 = true := by
  decide +kernel
def t219341 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219341_ok : checkTreeNode 11 72 14 [2,4,0,8,1,0,11,3,7,5] [13] [] t219341 = true := by
  decide +kernel
def t219340 : CertTree := (.advance 8 10 t225383)
theorem t219340_ok : checkTreeNode 11 72 14 [2,4,0,10,1,7,13,3,9,5] [] [] t219340 = true := by
  dsimp only [t219340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225383_ok]
  decide +kernel
def t219339 : CertTree := (.conflictDup 1 3 7 10)
theorem t219339_ok : checkTreeNode 11 72 14 [2,4,13,10,1,7,0,3,9,5] [] [] t219339 = true := by
  decide +kernel
def t219338 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t219338_ok : checkTreeNode 11 72 14 [2,4,0,10,1,7,0,3,9,5] [13] [] t219338 = true := by
  decide +kernel
def t219337 : CertTree := (.advance 8 10 t225382)
theorem t219337_ok : checkTreeNode 11 72 14 [2,4,0,7,1,10,13,3,9,5] [] [] t219337 = true := by
  dsimp only [t219337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225382_ok]
  decide +kernel
def t219336 : CertTree := (.conflictDup 1 3 7 10)
theorem t219336_ok : checkTreeNode 11 72 14 [2,4,13,7,1,10,0,3,9,5] [] [] t219336 = true := by
  decide +kernel
def t219335 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t219335_ok : checkTreeNode 11 72 14 [2,4,0,7,1,10,0,3,9,5] [13] [] t219335 = true := by
  decide +kernel
def t205995 : CertTree := (.branch false t219344 [(2,t219345),(5,t219346)])
theorem t205995_ok : checkTreeNode 11 72 13 [2,6,0,10,1,0,4,3,9,5] [] [] t205995 = true := by
  dsimp only [t205995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219344_ok,t219345_ok,t219346_ok]
  decide +kernel
def t205994 : CertTree := (.branch false t219341 [(2,t219342),(5,t219343)])
theorem t205994_ok : checkTreeNode 11 72 13 [2,4,0,8,1,0,11,3,7,5] [] [] t205994 = true := by
  dsimp only [t205994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219341_ok,t219342_ok,t219343_ok]
  decide +kernel
def t205993 : CertTree := (.branch false t219338 [(2,t219339),(6,t219340)])
theorem t205993_ok : checkTreeNode 11 72 13 [2,4,0,10,1,7,0,3,9,5] [] [] t205993 = true := by
  dsimp only [t205993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219338_ok,t219339_ok,t219340_ok]
  decide +kernel
def t205992 : CertTree := (.conflictDup 5 7 7 10)
theorem t205992_ok : checkTreeNode 11 72 13 [2,4,0,9,1,7,12,3,11,5] [] [] t205992 = true := by
  decide +kernel
def t205991 : CertTree := (.conflictDup 1 3 8 10)
theorem t205991_ok : checkTreeNode 11 72 13 [2,4,12,9,1,7,0,3,11,5] [] [] t205991 = true := by
  decide +kernel
def t205990 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205990_ok : checkTreeNode 11 72 13 [2,4,0,9,1,7,0,3,11,5] [12] [] t205990 = true := by
  decide +kernel
def t205989 : CertTree := (.branch false t219335 [(2,t219336),(6,t219337)])
theorem t205989_ok : checkTreeNode 11 72 13 [2,4,0,7,1,10,0,3,9,5] [] [] t205989 = true := by
  dsimp only [t205989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219335_ok,t219336_ok,t219337_ok]
  decide +kernel
def t205988 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t205988_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,12,3,11,5] [] [] t205988 = true := by
  decide +kernel
def t205987 : CertTree := (.conflictDup 1 3 8 10)
theorem t205987_ok : checkTreeNode 11 72 13 [2,4,12,7,1,9,0,3,11,5] [] [] t205987 = true := by
  decide +kernel
def t205986 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205986_ok : checkTreeNode 11 72 13 [2,4,0,7,1,9,0,3,11,5] [12] [] t205986 = true := by
  decide +kernel
def t181192 : CertTree := (.advance 7 9 t205995)
theorem t181192_ok : checkTreeNode 11 72 12 [2,6,0,10,1,0,4,3,9,5] [] [] t181192 = true := by
  dsimp only [t181192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205995_ok]
  decide +kernel
def t181191 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t181191_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,11,3,7,5] [] [] t181191 = true := by
  decide +kernel
def t181190 : CertTree := (.conflictDup 3 5 8 10)
theorem t181190_ok : checkTreeNode 11 72 12 [2,4,0,11,1,8,0,3,7,5] [] [] t181190 = true := by
  decide +kernel
def t181189 : CertTree := (.conflictDup 1 3 7 10)
theorem t181189_ok : checkTreeNode 11 72 12 [2,4,11,0,1,8,0,3,7,5] [] [] t181189 = true := by
  decide +kernel
def t181188 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181188_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,0,3,7,5] [11] [] t181188 = true := by
  decide +kernel
def t181187 : CertTree := (.advance 8 10 t205994)
theorem t181187_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,11,3,7,5] [] [] t181187 = true := by
  dsimp only [t181187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205994_ok]
  decide +kernel
def t181186 : CertTree := (.conflictDup 4 6 8 10)
theorem t181186_ok : checkTreeNode 11 72 12 [2,4,0,8,1,11,0,3,7,5] [] [] t181186 = true := by
  decide +kernel
def t181185 : CertTree := (.conflictDup 1 3 7 10)
theorem t181185_ok : checkTreeNode 11 72 12 [2,4,11,8,1,0,0,3,7,5] [] [] t181185 = true := by
  decide +kernel
def t181184 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t181184_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,0,3,7,5] [11] [] t181184 = true := by
  decide +kernel
def t181183 : CertTree := (.advance 7 9 t205993)
theorem t181183_ok : checkTreeNode 11 72 12 [2,4,0,10,1,7,0,3,9,5] [] [] t181183 = true := by
  dsimp only [t181183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205993_ok]
  decide +kernel
def t181182 : CertTree := (.branch false t205990 [(2,t205991),(6,t205992)])
theorem t181182_ok : checkTreeNode 11 72 12 [2,4,0,9,1,7,0,3,11,5] [] [] t181182 = true := by
  dsimp only [t181182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205990_ok,t205991_ok,t205992_ok]
  decide +kernel
def t181181 : CertTree := (.dual 12 [(1,p 0x1529281493894984a4a34618830c2)] [])
theorem t181181_ok : checkTreeNode 11 72 12 [2,4,0,9,1,7,11,3,0,5] [] [] t181181 = true := by
  decide +kernel
def t181180 : CertTree := (.conflictDup 0 3 3 6)
theorem t181180_ok : checkTreeNode 11 72 12 [2,4,11,9,1,7,0,3,0,5] [] [] t181180 = true := by
  decide +kernel
def t181179 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t181179_ok : checkTreeNode 11 72 12 [2,4,0,9,1,7,0,3,0,5] [11] [] t181179 = true := by
  decide +kernel
def t181178 : CertTree := (.conflictDup 4 6 7 9)
theorem t181178_ok : checkTreeNode 11 72 12 [2,4,0,7,1,11,10,3,9,5] [] [] t181178 = true := by
  decide +kernel
def t181177 : CertTree := (.conflictDup 0 3 7 10)
theorem t181177_ok : checkTreeNode 11 72 12 [2,4,11,7,1,0,10,3,9,5] [] [] t181177 = true := by
  decide +kernel
def t181176 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181176_ok : checkTreeNode 11 72 12 [2,4,0,7,1,0,10,3,9,5] [11] [] t181176 = true := by
  decide +kernel
def t181175 : CertTree := (.advance 7 9 t205989)
theorem t181175_ok : checkTreeNode 11 72 12 [2,4,0,7,1,10,0,3,9,5] [] [] t181175 = true := by
  dsimp only [t181175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205989_ok]
  decide +kernel
def t181174 : CertTree := (.conflictDup 4 6 6 8)
theorem t181174_ok : checkTreeNode 11 72 12 [2,4,0,7,1,11,9,3,10,5] [] [] t181174 = true := by
  decide +kernel
def t181173 : CertTree := (.conflictDup 1 3 8 10)
theorem t181173_ok : checkTreeNode 11 72 12 [2,4,11,7,1,0,9,3,10,5] [] [] t181173 = true := by
  decide +kernel
def t181172 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181172_ok : checkTreeNode 11 72 12 [2,4,0,7,1,0,9,3,10,5] [11] [] t181172 = true := by
  decide +kernel
def t181171 : CertTree := (.branch false t205986 [(2,t205987),(6,t205988)])
theorem t181171_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,0,3,11,5] [] [] t181171 = true := by
  dsimp only [t181171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205986_ok,t205987_ok,t205988_ok]
  decide +kernel
def t181170 : CertTree := (.dual 12 [(1,p 0x1529281493894984a4a34618830c2)] [])
theorem t181170_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,11,3,0,5] [] [] t181170 = true := by
  decide +kernel
def t181169 : CertTree := (.conflictDup 0 3 3 6)
theorem t181169_ok : checkTreeNode 11 72 12 [2,4,11,7,1,9,0,3,0,5] [] [] t181169 = true := by
  decide +kernel
def t181168 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t181168_ok : checkTreeNode 11 72 12 [2,4,0,7,1,9,0,3,0,5] [11] [] t181168 = true := by
  decide +kernel
def t147629 : CertTree := (.conflictDup 5 7 8 10)
theorem t147629_ok : checkTreeNode 11 72 11 [2,6,0,0,1,10,4,3,9,5] [] [] t147629 = true := by
  decide +kernel
def t147628 : CertTree := (.advance 3 5 t181192)
theorem t147628_ok : checkTreeNode 11 72 11 [2,6,0,10,1,0,4,3,9,5] [] [] t147628 = true := by
  dsimp only [t147628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181192_ok]
  decide +kernel
def t147627 : CertTree := (.conflictDup 1 3 6 9)
theorem t147627_ok : checkTreeNode 11 72 11 [2,6,10,0,1,0,4,3,9,5] [] [] t147627 = true := by
  decide +kernel
def t147626 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147626_ok : checkTreeNode 11 72 11 [2,6,0,0,1,0,4,3,9,5] [10] [] t147626 = true := by
  decide +kernel
def t147625 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t147625_ok : checkTreeNode 11 72 11 [2,0,4,0,1,7,10,3,6,5] [] [] t147625 = true := by
  decide +kernel
def t147624 : CertTree := (.conflictDup 3 5 8 10)
theorem t147624_ok : checkTreeNode 11 72 11 [2,0,4,10,1,7,0,3,6,5] [] [] t147624 = true := by
  decide +kernel
def t147623 : CertTree := (.conflictDup 1 3 7 10)
theorem t147623_ok : checkTreeNode 11 72 11 [2,10,4,0,1,7,0,3,6,5] [] [] t147623 = true := by
  decide +kernel
def t147622 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147622_ok : checkTreeNode 11 72 11 [2,0,4,0,1,7,0,3,6,5] [10] [] t147622 = true := by
  decide +kernel
def t147621 : CertTree := (.branch false t181188 [(2,t181189),(3,t181190),(6,t181191)])
theorem t147621_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,0,3,7,5] [] [] t147621 = true := by
  dsimp only [t147621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181188_ok,t181189_ok,t181190_ok,t181191_ok]
  decide +kernel
def t147620 : CertTree := (.branch false t181184 [(2,t181185),(5,t181186),(6,t181187)])
theorem t147620_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,0,3,7,5] [] [] t147620 = true := by
  dsimp only [t147620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181184_ok,t181185_ok,t181186_ok,t181187_ok]
  decide +kernel
def t147619 : CertTree := (.conflictDup 5 7 7 10)
theorem t147619_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,10,3,9,5] [] [] t147619 = true := by
  decide +kernel
def t147618 : CertTree := (.advance 3 5 t181183)
theorem t147618_ok : checkTreeNode 11 72 11 [2,4,0,10,1,7,0,3,9,5] [] [] t147618 = true := by
  dsimp only [t147618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181183_ok]
  decide +kernel
def t147617 : CertTree := (.conflictDup 1 3 8 10)
theorem t147617_ok : checkTreeNode 11 72 11 [2,4,10,0,1,7,0,3,9,5] [] [] t147617 = true := by
  decide +kernel
def t147616 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147616_ok : checkTreeNode 11 72 11 [2,4,0,0,1,7,0,3,9,5] [10] [] t147616 = true := by
  decide +kernel
def t147615 : CertTree := (.branch false t181179 [(2,t181180),(6,t181181),(8,t181182)])
theorem t147615_ok : checkTreeNode 11 72 11 [2,4,0,9,1,7,0,3,0,5] [] [] t147615 = true := by
  dsimp only [t147615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181179_ok,t181180_ok,t181181_ok,t181182_ok]
  decide +kernel
def t147614 : CertTree := (.conflictDup 0 3 8 10)
theorem t147614_ok : checkTreeNode 11 72 11 [2,4,9,0,1,7,0,3,10,5] [] [] t147614 = true := by
  decide +kernel
def t147613 : CertTree := (.conflictDup 1 3 6 8)
theorem t147613_ok : checkTreeNode 11 72 11 [2,4,9,0,1,7,10,3,0,5] [] [] t147613 = true := by
  decide +kernel
def t147612 : CertTree := (.dual 10000 [(769,p 0x2a525044839839ca),(1346,p 0x1529282241cc),(385,p 0x1529281e39cc)] [])
theorem t147612_ok : checkTreeNode 11 72 11 [2,4,9,10,1,7,0,3,0,5] [] [] t147612 = true := by
  decide +kernel
def t147611 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147611_ok : checkTreeNode 11 72 11 [2,4,9,0,1,7,0,3,0,5] [10] [] t147611 = true := by
  decide +kernel
def t147610 : CertTree := (.branch false t181176 [(2,t181177),(5,t181178)])
theorem t147610_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,10,3,9,5] [] [] t147610 = true := by
  dsimp only [t147610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181176_ok,t181177_ok,t181178_ok]
  decide +kernel
def t147609 : CertTree := (.advance 4 6 t181175)
theorem t147609_ok : checkTreeNode 11 72 11 [2,4,0,7,1,10,0,3,9,5] [] [] t147609 = true := by
  dsimp only [t147609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181175_ok]
  decide +kernel
def t147608 : CertTree := (.conflictDup 1 3 8 10)
theorem t147608_ok : checkTreeNode 11 72 11 [2,4,10,7,1,0,0,3,9,5] [] [] t147608 = true := by
  decide +kernel
def t147607 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147607_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,0,3,9,5] [10] [] t147607 = true := by
  decide +kernel
def t147606 : CertTree := (.branch false t181172 [(2,t181173),(5,t181174)])
theorem t147606_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,9,3,10,5] [] [] t147606 = true := by
  dsimp only [t147606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181172_ok,t181173_ok,t181174_ok]
  decide +kernel
def t147605 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t147605_ok : checkTreeNode 11 72 11 [2,4,0,7,1,10,9,3,0,5] [] [] t147605 = true := by
  decide +kernel
def t147604 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t147604_ok : checkTreeNode 11 72 11 [2,4,10,7,1,0,9,3,0,5] [] [] t147604 = true := by
  decide +kernel
def t147603 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147603_ok : checkTreeNode 11 72 11 [2,4,0,7,1,0,9,3,0,5] [10] [] t147603 = true := by
  decide +kernel
def t147602 : CertTree := (.branch false t181168 [(2,t181169),(6,t181170),(8,t181171)])
theorem t147602_ok : checkTreeNode 11 72 11 [2,4,0,7,1,9,0,3,0,5] [] [] t147602 = true := by
  dsimp only [t147602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181168_ok,t181169_ok,t181170_ok,t181171_ok]
  decide +kernel
def t147601 : CertTree := (.conflictDup 0 3 7 9)
theorem t147601_ok : checkTreeNode 11 72 11 [2,4,7,0,1,8,0,3,10,5] [] [] t147601 = true := by
  decide +kernel
def t147600 : CertTree := (.conflictDup 0 3 6 8)
theorem t147600_ok : checkTreeNode 11 72 11 [2,4,7,0,1,8,10,3,0,5] [] [] t147600 = true := by
  decide +kernel
def t147599 : CertTree := (.conflictDup 1 3 3 5)
theorem t147599_ok : checkTreeNode 11 72 11 [2,4,7,10,1,8,0,3,0,5] [] [] t147599 = true := by
  decide +kernel
def t147598 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147598_ok : checkTreeNode 11 72 11 [2,4,7,0,1,8,0,3,0,5] [10] [] t147598 = true := by
  decide +kernel
def t108378 : CertTree := (.branch false t147626 [(2,t147627),(3,t147628),(5,t147629)])
theorem t108378_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,4,3,9,5] [] [] t108378 = true := by
  dsimp only [t108378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147626_ok,t147627_ok,t147628_ok,t147629_ok]
  decide +kernel
def t108377 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t108377_ok : checkTreeNode 11 72 10 [2,6,0,0,1,9,4,3,0,5] [] [] t108377 = true := by
  decide +kernel
def t108376 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t108376_ok : checkTreeNode 11 72 10 [2,6,0,9,1,0,4,3,0,5] [] [] t108376 = true := by
  decide +kernel
def t108375 : CertTree := (.dual 13 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x15292814939120c5162906)] [])
theorem t108375_ok : checkTreeNode 11 72 10 [2,6,9,0,1,0,4,3,0,5] [] [] t108375 = true := by
  decide +kernel
def t108374 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t108374_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,4,3,0,5] [9] [] t108374 = true := by
  decide +kernel
def t108373 : CertTree := (.branch false t147622 [(1,t147623),(3,t147624),(6,t147625)])
theorem t108373_ok : checkTreeNode 11 72 10 [2,0,4,0,1,7,0,3,6,5] [] [] t108373 = true := by
  dsimp only [t108373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147622_ok,t147623_ok,t147624_ok,t147625_ok]
  decide +kernel
def t108372 : CertTree := (.conflictDup 4 7 7 10)
theorem t108372_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,9,3,8,5] [] [] t108372 = true := by
  decide +kernel
def t108371 : CertTree := (.conflictDup 2 4 8 10)
theorem t108371_ok : checkTreeNode 11 72 10 [2,0,4,9,1,6,0,3,8,5] [] [] t108371 = true := by
  decide +kernel
def t108370 : CertTree := (.conflictDup 1 3 8 10)
theorem t108370_ok : checkTreeNode 11 72 10 [2,9,4,0,1,6,0,3,8,5] [] [] t108370 = true := by
  decide +kernel
def t108369 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108369_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,0,3,8,5] [9] [] t108369 = true := by
  decide +kernel
def t108368 : CertTree := (.conflictDup 0 3 8 10)
theorem t108368_ok : checkTreeNode 11 72 10 [2,8,4,0,1,6,0,3,9,5] [] [] t108368 = true := by
  decide +kernel
def t108367 : CertTree := (.conflictDup 1 3 6 8)
theorem t108367_ok : checkTreeNode 11 72 10 [2,8,4,0,1,6,9,3,0,5] [] [] t108367 = true := by
  decide +kernel
def t108366 : CertTree := (.conflictDup 0 2 3 5)
theorem t108366_ok : checkTreeNode 11 72 10 [2,8,4,9,1,6,0,3,0,5] [] [] t108366 = true := by
  decide +kernel
def t108365 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108365_ok : checkTreeNode 11 72 10 [2,8,4,0,1,6,0,3,0,5] [9] [] t108365 = true := by
  decide +kernel
def t108364 : CertTree := (.conflictDup 4 6 7 9)
theorem t108364_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,8,3,7,5] [] [] t108364 = true := by
  decide +kernel
def t108363 : CertTree := (.conflictDup 3 5 7 9)
theorem t108363_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,8,3,7,5] [] [] t108363 = true := by
  decide +kernel
def t108362 : CertTree := (.conflictDup 0 3 7 10)
theorem t108362_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,8,3,7,5] [] [] t108362 = true := by
  decide +kernel
def t108361 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108361_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,8,3,7,5] [9] [] t108361 = true := by
  decide +kernel
def t108360 : CertTree := (.advance 7 9 t147621)
theorem t108360_ok : checkTreeNode 11 72 10 [2,4,0,0,1,8,0,3,7,5] [] [] t108360 = true := by
  dsimp only [t108360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147621_ok]
  decide +kernel
def t108359 : CertTree := (.advance 7 9 t147620)
theorem t108359_ok : checkTreeNode 11 72 10 [2,4,0,8,1,0,0,3,7,5] [] [] t108359 = true := by
  dsimp only [t108359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147620_ok]
  decide +kernel
def t108358 : CertTree := (.conflictDup 5 7 7 10)
theorem t108358_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,7,3,8,5] [] [] t108358 = true := by
  decide +kernel
def t108357 : CertTree := (.conflictDup 3 5 6 8)
theorem t108357_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,7,3,8,5] [] [] t108357 = true := by
  decide +kernel
def t108356 : CertTree := (.conflictDup 1 3 8 10)
theorem t108356_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,7,3,8,5] [] [] t108356 = true := by
  decide +kernel
def t108355 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108355_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,7,3,8,5] [9] [] t108355 = true := by
  decide +kernel
def t108354 : CertTree := (.conflictDup 0 3 8 10)
theorem t108354_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,7,3,9,5] [] [] t108354 = true := by
  decide +kernel
def t108353 : CertTree := (.conflictDup 4 6 6 8)
theorem t108353_ok : checkTreeNode 11 72 10 [2,4,8,0,1,9,7,3,0,5] [] [] t108353 = true := by
  decide +kernel
def t108352 : CertTree := (.conflictDup 3 5 6 8)
theorem t108352_ok : checkTreeNode 11 72 10 [2,4,8,9,1,0,7,3,0,5] [] [] t108352 = true := by
  decide +kernel
def t108351 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108351_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,7,3,0,5] [9] [] t108351 = true := by
  decide +kernel
def t108350 : CertTree := (.branch false t147616 [(2,t147617),(3,t147618),(6,t147619)])
theorem t108350_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,0,3,9,5] [] [] t108350 = true := by
  dsimp only [t108350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147616_ok,t147617_ok,t147618_ok,t147619_ok]
  decide +kernel
def t108349 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f34618830c2),(555,p 0xa94940d1c318818c2),(556,p 0xa94940b1c318818c2)] [])
theorem t108349_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,9,3,0,5] [] [] t108349 = true := by
  decide +kernel
def t108348 : CertTree := (.advance 3 5 t147615)
theorem t108348_ok : checkTreeNode 11 72 10 [2,4,0,9,1,7,0,3,0,5] [] [] t108348 = true := by
  dsimp only [t108348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147615_ok]
  decide +kernel
def t108347 : CertTree := (.branch false t147611 [(3,t147612),(6,t147613),(8,t147614)])
theorem t108347_ok : checkTreeNode 11 72 10 [2,4,9,0,1,7,0,3,0,5] [] [] t108347 = true := by
  dsimp only [t108347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147611_ok,t147612_ok,t147613_ok,t147614_ok]
  decide +kernel
def t108346 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t108346_ok : checkTreeNode 11 72 10 [2,4,0,0,1,7,0,3,0,5] [9] [] t108346 = true := by
  decide +kernel
def t108345 : CertTree := (.branch false t147607 [(2,t147608),(5,t147609),(6,t147610)])
theorem t108345_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,0,3,9,5] [] [] t108345 = true := by
  dsimp only [t108345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147607_ok,t147608_ok,t147609_ok,t147610_ok]
  decide +kernel
def t108344 : CertTree := (.branch false t147603 [(2,t147604),(5,t147605),(8,t147606)])
theorem t108344_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,9,3,0,5] [] [] t108344 = true := by
  dsimp only [t108344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147603_ok,t147604_ok,t147605_ok,t147606_ok]
  decide +kernel
def t108343 : CertTree := (.advance 4 6 t147602)
theorem t108343_ok : checkTreeNode 11 72 10 [2,4,0,7,1,9,0,3,0,5] [] [] t108343 = true := by
  dsimp only [t108343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147602_ok]
  decide +kernel
def t108342 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t108342_ok : checkTreeNode 11 72 10 [2,4,9,7,1,0,0,3,0,5] [] [] t108342 = true := by
  decide +kernel
def t108341 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t108341_ok : checkTreeNode 11 72 10 [2,4,0,7,1,0,0,3,0,5] [9] [] t108341 = true := by
  decide +kernel
def t108340 : CertTree := (.branch false t147598 [(3,t147599),(6,t147600),(8,t147601)])
theorem t108340_ok : checkTreeNode 11 72 10 [2,4,7,0,1,8,0,3,0,5] [] [] t108340 = true := by
  dsimp only [t108340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147598_ok,t147599_ok,t147600_ok,t147601_ok]
  decide +kernel
def t68888 : CertTree := (.branch false t108374 [(2,t108375),(3,t108376),(5,t108377),(8,t108378)])
theorem t68888_ok : checkTreeNode 11 72 9 [2,6,0,0,1,0,4,3,0,5] [] [] t68888 = true := by
  dsimp only [t68888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108374_ok,t108375_ok,t108376_ok,t108377_ok,t108378_ok]
  decide +kernel
def t68887 : CertTree := (.advance 7 9 t108373)
theorem t68887_ok : checkTreeNode 11 72 9 [2,0,4,0,1,7,0,3,6,5] [] [] t68887 = true := by
  dsimp only [t68887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108373_ok]
  decide +kernel
def t68886 : CertTree := (.branch false t108369 [(1,t108370),(3,t108371),(6,t108372)])
theorem t68886_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,0,3,8,5] [] [] t68886 = true := by
  dsimp only [t68886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108369_ok,t108370_ok,t108371_ok,t108372_ok]
  decide +kernel
def t68885 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t68885_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,8,3,0,5] [] [] t68885 = true := by
  decide +kernel
def t68884 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t68884_ok : checkTreeNode 11 72 9 [2,0,4,8,1,6,0,3,0,5] [] [] t68884 = true := by
  decide +kernel
def t68883 : CertTree := (.branch false t108365 [(3,t108366),(6,t108367),(8,t108368)])
theorem t68883_ok : checkTreeNode 11 72 9 [2,8,4,0,1,6,0,3,0,5] [] [] t68883 = true := by
  dsimp only [t68883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108365_ok,t108366_ok,t108367_ok,t108368_ok]
  decide +kernel
def t68882 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t68882_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,0,3,0,5] [8] [] t68882 = true := by
  decide +kernel
def t68881 : CertTree := (.conflictDup 0 3 7 9)
theorem t68881_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,0,3,8,6] [] [] t68881 = true := by
  decide +kernel
def t68880 : CertTree := (.conflictDup 0 3 6 8)
theorem t68880_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,8,3,0,6] [] [] t68880 = true := by
  decide +kernel
def t68879 : CertTree := (.conflictDup 1 3 4 6)
theorem t68879_ok : checkTreeNode 11 72 9 [2,5,4,0,1,8,0,3,0,6] [] [] t68879 = true := by
  decide +kernel
def t68878 : CertTree := (.conflictDup 1 3 3 5)
theorem t68878_ok : checkTreeNode 11 72 9 [2,5,4,8,1,0,0,3,0,6] [] [] t68878 = true := by
  decide +kernel
def t68877 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t68877_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,0,3,0,6] [8] [] t68877 = true := by
  decide +kernel
def t68876 : CertTree := (.branch false t108361 [(2,t108362),(3,t108363),(5,t108364)])
theorem t68876_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,8,3,7,5] [] [] t68876 = true := by
  dsimp only [t68876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108361_ok,t108362_ok,t108363_ok,t108364_ok]
  decide +kernel
def t68875 : CertTree := (.advance 4 6 t108360)
theorem t68875_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,0,3,7,5] [] [] t68875 = true := by
  dsimp only [t68875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108360_ok]
  decide +kernel
def t68874 : CertTree := (.advance 3 5 t108359)
theorem t68874_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,0,3,7,5] [] [] t68874 = true := by
  dsimp only [t68874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108359_ok]
  decide +kernel
def t68873 : CertTree := (.conflictDup 1 3 8 10)
theorem t68873_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,0,3,7,5] [] [] t68873 = true := by
  decide +kernel
def t68872 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68872_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,0,3,7,5] [8] [] t68872 = true := by
  decide +kernel
def t68871 : CertTree := (.branch false t108355 [(2,t108356),(3,t108357),(5,t108358)])
theorem t68871_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,7,3,8,5] [] [] t68871 = true := by
  dsimp only [t68871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108355_ok,t108356_ok,t108357_ok,t108358_ok]
  decide +kernel
def t68870 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f34618830c2),(555,p 0xa94940d1c318818c2),(556,p 0xa94940b1c318818c2)] [])
theorem t68870_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,7,3,0,5] [] [] t68870 = true := by
  decide +kernel
def t68869 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68869_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,7,3,0,5] [] [] t68869 = true := by
  decide +kernel
def t68868 : CertTree := (.branch false t108351 [(3,t108352),(5,t108353),(8,t108354)])
theorem t68868_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,7,3,0,5] [] [] t68868 = true := by
  dsimp only [t68868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108351_ok,t108352_ok,t108353_ok,t108354_ok]
  decide +kernel
def t68867 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68867_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,7,3,0,5] [8] [] t68867 = true := by
  decide +kernel
def t68866 : CertTree := (.branch false t108346 [(2,t108347),(3,t108348),(6,t108349),(8,t108350)])
theorem t68866_ok : checkTreeNode 11 72 9 [2,4,0,0,1,7,0,3,0,5] [] [] t68866 = true := by
  dsimp only [t68866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108346_ok,t108347_ok,t108348_ok,t108349_ok,t108350_ok]
  decide +kernel
def t68865 : CertTree := (.branch false t108341 [(2,t108342),(5,t108343),(6,t108344),(8,t108345)])
theorem t68865_ok : checkTreeNode 11 72 9 [2,4,0,7,1,0,0,3,0,5] [] [] t68865 = true := by
  dsimp only [t68865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108341_ok,t108342_ok,t108343_ok,t108344_ok,t108345_ok]
  decide +kernel
def t68864 : CertTree := (.conflictDup 0 3 8 10)
theorem t68864_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,0,3,8,5] [] [] t68864 = true := by
  decide +kernel
def t68863 : CertTree := (.conflictDup 1 3 6 8)
theorem t68863_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,8,3,0,5] [] [] t68863 = true := by
  decide +kernel
def t68862 : CertTree := (.advance 4 6 t108340)
theorem t68862_ok : checkTreeNode 11 72 9 [2,4,7,0,1,8,0,3,0,5] [] [] t68862 = true := by
  dsimp only [t68862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108340_ok]
  decide +kernel
def t68861 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68861_ok : checkTreeNode 11 72 9 [2,4,7,8,1,0,0,3,0,5] [] [] t68861 = true := by
  decide +kernel
def t68860 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t68860_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,0,3,0,5] [8] [] t68860 = true := by
  decide +kernel
def t37218 : CertTree := (.advance 0 2 t68888)
theorem t37218_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,4,3,0,5] [] [] t37218 = true := by
  dsimp only [t37218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68888_ok]
  decide +kernel
def t37217 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37217_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,7,3,6,5] [] [] t37217 = true := by
  decide +kernel
def t37216 : CertTree := (.advance 4 6 t68887)
theorem t37216_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,0,3,6,5] [] [] t37216 = true := by
  dsimp only [t37216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68887_ok]
  decide +kernel
def t37215 : CertTree := (.conflictDup 2 4 8 10)
theorem t37215_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,0,3,6,5] [] [] t37215 = true := by
  decide +kernel
def t37214 : CertTree := (.conflictDup 1 3 8 10)
theorem t37214_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,0,3,6,5] [] [] t37214 = true := by
  decide +kernel
def t37213 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37213_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,0,3,6,5] [7] [] t37213 = true := by
  decide +kernel
def t37212 : CertTree := (.branch false t68882 [(1,t68883),(3,t68884),(6,t68885),(8,t68886)])
theorem t37212_ok : checkTreeNode 11 72 8 [2,0,4,0,1,6,0,3,0,5] [] [] t37212 = true := by
  dsimp only [t37212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68882_ok,t68883_ok,t68884_ok,t68885_ok,t68886_ok]
  decide +kernel
def t37211 : CertTree := (.conflictDup 0 3 8 10)
theorem t37211_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,0,3,7,5] [] [] t37211 = true := by
  decide +kernel
def t37210 : CertTree := (.conflictDup 1 3 6 8)
theorem t37210_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,7,3,0,5] [] [] t37210 = true := by
  decide +kernel
def t37209 : CertTree := (.conflictDup 0 2 4 6)
theorem t37209_ok : checkTreeNode 11 72 8 [2,6,4,0,1,7,0,3,0,5] [] [] t37209 = true := by
  decide +kernel
def t37208 : CertTree := (.conflictDup 0 2 3 5)
theorem t37208_ok : checkTreeNode 11 72 8 [2,6,4,7,1,0,0,3,0,5] [] [] t37208 = true := by
  decide +kernel
def t37207 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37207_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,0,3,0,5] [7] [] t37207 = true := by
  decide +kernel
def t37206 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37206_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,7,3,5,6] [] [] t37206 = true := by
  decide +kernel
def t37205 : CertTree := (.conflictDup 4 6 7 9)
theorem t37205_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,0,3,5,6] [] [] t37205 = true := by
  decide +kernel
def t37204 : CertTree := (.conflictDup 2 4 8 10)
theorem t37204_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,0,3,5,6] [] [] t37204 = true := by
  decide +kernel
def t37203 : CertTree := (.conflictDup 1 3 8 10)
theorem t37203_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,0,3,5,6] [] [] t37203 = true := by
  decide +kernel
def t37202 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37202_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,0,3,5,6] [7] [] t37202 = true := by
  decide +kernel
def t37201 : CertTree := (.branch false t68877 [(3,t68878),(5,t68879),(6,t68880),(8,t68881)])
theorem t37201_ok : checkTreeNode 11 72 8 [2,5,4,0,1,0,0,3,0,6] [] [] t37201 = true := by
  dsimp only [t37201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68877_ok,t68878_ok,t68879_ok,t68880_ok,t68881_ok]
  decide +kernel
def t37200 : CertTree := (.branch false t68872 [(2,t68873),(3,t68874),(5,t68875),(6,t68876)])
theorem t37200_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,3,7,5] [] [] t37200 = true := by
  dsimp only [t37200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68872_ok,t68873_ok,t68874_ok,t68875_ok,t68876_ok]
  decide +kernel
def t37199 : CertTree := (.branch false t68867 [(2,t68868),(3,t68869),(5,t68870),(8,t68871)])
theorem t37199_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,7,3,0,5] [] [] t37199 = true := by
  dsimp only [t37199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68867_ok,t68868_ok,t68869_ok,t68870_ok,t68871_ok]
  decide +kernel
def t37198 : CertTree := (.advance 4 6 t68866)
theorem t37198_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,0,3,0,5] [] [] t37198 = true := by
  dsimp only [t37198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68866_ok]
  decide +kernel
def t37197 : CertTree := (.advance 3 5 t68865)
theorem t37197_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,0,3,0,5] [] [] t37197 = true := by
  dsimp only [t37197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68865_ok]
  decide +kernel
def t37196 : CertTree := (.branch false t68860 [(3,t68861),(5,t68862),(6,t68863),(8,t68864)])
theorem t37196_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,0,3,0,5] [] [] t37196 = true := by
  dsimp only [t37196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68860_ok,t68861_ok,t68862_ok,t68863_ok,t68864_ok]
  decide +kernel
def t37195 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t37195_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,3,0,5] [7] [] t37195 = true := by
  decide +kernel
def t37194 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t37194_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,3,5,7] [] [] t37194 = true := by
  decide +kernel
def t37193 : CertTree := (.dual 16 [(1,p 0x15294914a40a51c992628d34518828c2),(2,p 0x54a524529034631458e18c4),(1,p 0x15294914a40d18c51618c6),(1,p 0xa52818c6),(2,p 0x5294)] [])
theorem t37193_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,7,3,5,0] [] [] t37193 = true := by
  decide +kernel
def t37192 : CertTree := (.conflictDup 4 6 7 9)
theorem t37192_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,0,3,5,0] [] [] t37192 = true := by
  decide +kernel
def t37191 : CertTree := (.conflictDup 3 5 7 9)
theorem t37191_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,0,3,5,0] [] [] t37191 = true := by
  decide +kernel
def t37190 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t37190_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,0,3,5,0] [] [] t37190 = true := by
  decide +kernel
def t37189 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t37189_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,3,5,0] [7] [] t37189 = true := by
  decide +kernel
def t17395 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17395_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,3,6,5] [] [] t17395 = true := by
  decide +kernel
def t17394 : CertTree := (.conflictDup 4 6 6 8)
theorem t17394_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,4,3,0,5] [] [] t17394 = true := by
  decide +kernel
def t17393 : CertTree := (.conflictDup 3 5 6 8)
theorem t17393_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,4,3,0,5] [] [] t17393 = true := by
  decide +kernel
def t17392 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t17392_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,4,3,0,5] [] [] t17392 = true := by
  decide +kernel
def t17391 : CertTree := (.advance 6 8 t37218)
theorem t17391_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,4,3,0,5] [] [] t17391 = true := by
  dsimp only [t17391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37218_ok]
  decide +kernel
def t17390 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17390_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,3,0,5] [6] [] t17390 = true := by
  decide +kernel
def t17389 : CertTree := (.branch false t37213 [(1,t37214),(3,t37215),(5,t37216),(6,t37217)])
theorem t17389_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,3,6,5] [] [] t17389 = true := by
  dsimp only [t17389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37213_ok,t37214_ok,t37215_ok,t37216_ok,t37217_ok]
  decide +kernel
def t17388 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t17388_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,6,3,0,5] [] [] t17388 = true := by
  decide +kernel
def t17387 : CertTree := (.advance 4 6 t37212)
theorem t17387_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,0,3,0,5] [] [] t17387 = true := by
  dsimp only [t17387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37212_ok]
  decide +kernel
def t17386 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t17386_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,0,3,0,5] [] [] t17386 = true := by
  decide +kernel
def t17385 : CertTree := (.branch false t37207 [(3,t37208),(5,t37209),(6,t37210),(8,t37211)])
theorem t17385_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,0,3,0,5] [] [] t17385 = true := by
  dsimp only [t17385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37207_ok,t37208_ok,t37209_ok,t37210_ok,t37211_ok]
  decide +kernel
def t17384 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17384_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,3,0,5] [6] [] t17384 = true := by
  decide +kernel
def t17383 : CertTree := (.branch false t37202 [(1,t37203),(3,t37204),(5,t37205),(6,t37206)])
theorem t17383_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,3,5,6] [] [] t17383 = true := by
  dsimp only [t17383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37202_ok,t37203_ok,t37204_ok,t37205_ok,t37206_ok]
  decide +kernel
def t17382 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17382_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,6,3,5,0] [] [] t17382 = true := by
  decide +kernel
def t17381 : CertTree := (.dual 10000 [(238,p 0x15294914a41524e612728d18831a3082),(714,p 0x15294914a41524e612728d1883162882),(477,p 0x2a52921ce70e1882),(5238,p 0x5294)] [])
theorem t17381_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,0,3,5,0] [] [] t17381 = true := by
  decide +kernel
def t17380 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t17380_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,0,3,5,0] [] [] t17380 = true := by
  decide +kernel
def t17379 : CertTree := (.conflictDup 0 2 7 9)
theorem t17379_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,0,3,5,0] [] [] t17379 = true := by
  decide +kernel
def t17378 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17378_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,3,5,0] [6] [] t17378 = true := by
  decide +kernel
def t17377 : CertTree := (.advance 0 2 t37201)
theorem t17377_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,3,0,6] [] [] t17377 = true := by
  dsimp only [t17377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37201_ok]
  decide +kernel
def t17376 : CertTree := (.conflictDup 1 3 7 9)
theorem t17376_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,3,6,0] [] [] t17376 = true := by
  decide +kernel
def t17375 : CertTree := (.conflictDup 1 3 6 8)
theorem t17375_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,6,3,0,0] [] [] t17375 = true := by
  decide +kernel
def t17374 : CertTree := (.conflictDup 0 2 4 6)
theorem t17374_ok : checkTreeNode 11 72 7 [2,5,4,0,1,6,0,3,0,0] [] [] t17374 = true := by
  decide +kernel
def t17373 : CertTree := (.conflictDup 0 2 3 5)
theorem t17373_ok : checkTreeNode 11 72 7 [2,5,4,6,1,0,0,3,0,0] [] [] t17373 = true := by
  decide +kernel
def t17372 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t17372_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,3,0,0] [6] [] t17372 = true := by
  decide +kernel
def t17371 : CertTree := (.branch false t37195 [(2,t37196),(3,t37197),(5,t37198),(6,t37199),(8,t37200)])
theorem t17371_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,0,3,0,5] [] [] t17371 = true := by
  dsimp only [t17371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37195_ok,t37196_ok,t37197_ok,t37198_ok,t37199_ok,t37200_ok]
  decide +kernel
def t17370 : CertTree := (.branch false t37189 [(2,t37190),(3,t37191),(5,t37192),(6,t37193),(9,t37194)])
theorem t17370_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,0,3,5,0] [] [] t17370 = true := by
  dsimp only [t17370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37189_ok,t37190_ok,t37191_ok,t37192_ok,t37193_ok,t37194_ok]
  decide +kernel
def t6165 : CertTree := (.branch false t17390 [(1,t17391),(2,t17392),(3,t17393),(5,t17394),(8,t17395)])
theorem t6165_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,3,0,5] [] [] t6165 = true := by
  dsimp only [t6165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17390_ok,t17391_ok,t17392_ok,t17393_ok,t17394_ok,t17395_ok]
  decide +kernel
def t6164 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6164_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,3,5,0] [] [] t6164 = true := by
  decide +kernel
def t6163 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t6163_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,4,3,0,0] [] [] t6163 = true := by
  decide +kernel
def t6162 : CertTree := (.dual 9998 [(816,p 0x2aa94940a49c99062883106962882),(102,p 0x2aa94940a49c88e62873105962882),(102,p 0x1554a4a068c62863105962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t6162_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,4,3,0,0] [] [] t6162 = true := by
  decide +kernel
def t6161 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6161_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,4,3,0,0] [] [] t6161 = true := by
  decide +kernel
def t6160 : CertTree := (.conflictDup 0 2 6 8)
theorem t6160_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,4,3,0,0] [] [] t6160 = true := by
  decide +kernel
def t6159 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e6962882),(2,p 0x55529281493911cc51a5922082),(2,p 0x2aa94940f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6159_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,3,0,0] [5] [] t6159 = true := by
  decide +kernel
def t6158 : CertTree := (.branch false t17384 [(1,t17385),(3,t17386),(5,t17387),(6,t17388),(8,t17389)])
theorem t6158_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,3,0,5] [] [] t6158 = true := by
  dsimp only [t6158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17384_ok,t17385_ok,t17386_ok,t17387_ok,t17388_ok,t17389_ok]
  decide +kernel
def t6157 : CertTree := (.branch false t17378 [(1,t17379),(3,t17380),(5,t17381),(6,t17382),(9,t17383)])
theorem t6157_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,3,5,0] [] [] t6157 = true := by
  dsimp only [t6157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17378_ok,t17379_ok,t17380_ok,t17381_ok,t17382_ok,t17383_ok]
  decide +kernel
def t6156 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6156_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,5,3,0,0] [] [] t6156 = true := by
  decide +kernel
def t6155 : CertTree := (.dual 10005 [(667,p 0x2aa94941528e61472911c831a3082),(3333,p 0x5494a41084),(2667,p 0x5294)] [])
theorem t6155_ok : checkTreeNode 11 72 6 [2,0,4,0,1,5,0,3,0,0] [] [] t6155 = true := by
  decide +kernel
def t6154 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418818c3162882),(102,p 0x1554a4a0aa2398a1cc4162882),(102,p 0x1554a4a089a318a18c4162882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t6154_ok : checkTreeNode 11 72 6 [2,0,4,5,1,0,0,3,0,0] [] [] t6154 = true := by
  decide +kernel
def t6153 : CertTree := (.branch false t17372 [(3,t17373),(5,t17374),(6,t17375),(8,t17376),(9,t17377)])
theorem t6153_ok : checkTreeNode 11 72 6 [2,5,4,0,1,0,0,3,0,0] [] [] t6153 = true := by
  dsimp only [t6153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17372_ok,t17373_ok,t17374_ok,t17375_ok,t17376_ok,t17377_ok]
  decide +kernel
def t6152 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t6152_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,3,0,0] [5] [] t6152 = true := by
  decide +kernel
def t6151 : CertTree := (.advance 0 2 t17371)
theorem t6151_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,3,0,5] [] [] t6151 = true := by
  dsimp only [t6151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17371_ok]
  decide +kernel
def t6150 : CertTree := (.advance 0 2 t17370)
theorem t6150_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,3,5,0] [] [] t6150 = true := by
  dsimp only [t6150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17370_ok]
  decide +kernel
def t6149 : CertTree := (.dual 10000 [(667,p 0x2aa94940a49c992628f2c518828c2),(333,p 0x2aa94940a49c890628b2c518828c2),(333,p 0x2aa94940949c78e628b1c318818c2),(1000,p 0x2a4a52),(4000,p 0x5294)] [])
theorem t6149_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,5,3,0,0] [] [] t6149 = true := by
  decide +kernel
def t6148 : CertTree := (.conflictDup 0 2 4 6)
theorem t6148_ok : checkTreeNode 11 72 6 [2,4,0,0,1,5,0,3,0,0] [] [] t6148 = true := by
  decide +kernel
def t6147 : CertTree := (.conflictDup 0 2 3 5)
theorem t6147_ok : checkTreeNode 11 72 6 [2,4,0,5,1,0,0,3,0,0] [] [] t6147 = true := by
  decide +kernel
def t6146 : CertTree := (.dual 10000 [(909,p 0x2aa94941544831468a41852082902),(909,p 0x2aa9294113463142908),(909,p 0x154c94a079a318a),(3637,p 0x5294)] [])
theorem t6146_ok : checkTreeNode 11 72 6 [2,4,5,0,1,0,0,3,0,0] [] [] t6146 = true := by
  decide +kernel
def t6145 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t6145_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,3,0,0] [5] [] t6145 = true := by
  decide +kernel
def t1714 : CertTree := (.branch false t6159 [(1,t6160),(2,t6161),(3,t6162),(5,t6163),(8,t6164),(9,t6165)])
theorem t1714_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,4,3,0,0] [] [] t1714 = true := by
  dsimp only [t1714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6159_ok,t6160_ok,t6161_ok,t6162_ok,t6163_ok,t6164_ok,t6165_ok]
  decide +kernel
def t1713 : CertTree := (.dual 9999 [(714,p 0x55529282a51cc28e52269a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t1713_ok : checkTreeNode 11 72 5 [2,0,0,0,1,4,0,3,0,0] [] [] t1713 = true := by
  decide +kernel
def t1712 : CertTree := (.dual 10002 [(870,p 0x55529282a99062883106962882),(144,p 0x55529282668c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t1712_ok : checkTreeNode 11 72 5 [2,0,0,4,1,0,0,3,0,0] [] [] t1712 = true := by
  decide +kernel
def t1711 : CertTree := (.branch false t6152 [(1,t6153),(3,t6154),(5,t6155),(6,t6156),(8,t6157),(9,t6158)])
theorem t1711_ok : checkTreeNode 11 72 5 [2,0,4,0,1,0,0,3,0,0] [] [] t1711 = true := by
  dsimp only [t1711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6152_ok,t6153_ok,t6154_ok,t6155_ok,t6156_ok,t6157_ok,t6158_ok]
  decide +kernel
def t1710 : CertTree := (.branch false t6145 [(2,t6146),(3,t6147),(5,t6148),(6,t6149),(8,t6150),(9,t6151)])
theorem t1710_ok : checkTreeNode 11 72 5 [2,4,0,0,1,0,0,3,0,0] [] [] t1710 = true := by
  dsimp only [t1710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6145_ok,t6146_ok,t6147_ok,t6148_ok,t6149_ok,t6150_ok,t6151_ok]
  decide +kernel
end Pure11L72
