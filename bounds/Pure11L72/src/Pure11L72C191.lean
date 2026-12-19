import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224151 : CertTree := (.conflictDup 4 6 7 10)
theorem t224151_ok : checkTreeNode 11 72 15 [5,1,0,8,2,14,7,4,9,3] [] [] t224151 = true := by
  decide +kernel
def t224150 : CertTree := (.conflictDup 1 4 6 10)
theorem t224150_ok : checkTreeNode 11 72 15 [5,1,14,8,2,0,7,4,9,3] [] [] t224150 = true := by
  decide +kernel
def t224149 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224149_ok : checkTreeNode 11 72 15 [5,1,0,8,2,0,7,4,9,3] [14] [] t224149 = true := by
  decide +kernel
def t215988 : CertTree := (.branch false t224149 [(2,t224150),(5,t224151)])
theorem t215988_ok : checkTreeNode 11 72 14 [5,1,0,8,2,0,7,4,9,3] [] [] t215988 = true := by
  dsimp only [t215988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224149_ok,t224150_ok,t224151_ok]
  decide +kernel
def t215987 : CertTree := (.conflictDup 5 7 7 9)
theorem t215987_ok : checkTreeNode 11 72 14 [5,1,8,0,2,10,7,4,13,3] [] [] t215987 = true := by
  decide +kernel
def t215986 : CertTree := (.conflictDup 2 4 5 8)
theorem t215986_ok : checkTreeNode 11 72 14 [5,1,8,13,2,10,7,4,0,3] [] [] t215986 = true := by
  decide +kernel
def t215985 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215985_ok : checkTreeNode 11 72 14 [5,1,8,0,2,10,7,4,0,3] [13] [] t215985 = true := by
  decide +kernel
def t215984 : CertTree := (.conflictDup 4 6 7 10)
theorem t215984_ok : checkTreeNode 11 72 14 [5,1,0,7,2,13,10,4,8,3] [] [] t215984 = true := by
  decide +kernel
def t215983 : CertTree := (.conflictDup 2 5 6 9)
theorem t215983_ok : checkTreeNode 11 72 14 [5,1,13,7,2,0,10,4,8,3] [] [] t215983 = true := by
  decide +kernel
def t215982 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215982_ok : checkTreeNode 11 72 14 [5,1,0,7,2,0,10,4,8,3] [13] [] t215982 = true := by
  decide +kernel
def t215981 : CertTree := (.conflictDup 1 3 8 10)
theorem t215981_ok : checkTreeNode 11 72 14 [5,1,13,7,2,8,12,4,11,3] [] [] t215981 = true := by
  decide +kernel
def t215980 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215980_ok : checkTreeNode 11 72 14 [5,1,0,7,2,8,12,4,11,3] [13] [] t215980 = true := by
  decide +kernel
def t199442 : CertTree := (.advance 7 9 t215988)
theorem t199442_ok : checkTreeNode 11 72 13 [5,1,0,8,2,0,7,4,9,3] [] [] t199442 = true := by
  dsimp only [t199442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215988_ok]
  decide +kernel
def t199441 : CertTree := (.branch false t215985 [(3,t215986),(8,t215987)])
theorem t199441_ok : checkTreeNode 11 72 13 [5,1,8,0,2,10,7,4,0,3] [] [] t199441 = true := by
  dsimp only [t199441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215985_ok,t215986_ok,t215987_ok]
  decide +kernel
def t199440 : CertTree := (.dual 9996 [(833,p 0x34618830c2)] [])
theorem t199440_ok : checkTreeNode 11 72 13 [5,1,0,8,2,7,12,4,11,3] [] [] t199440 = true := by
  decide +kernel
def t199439 : CertTree := (.conflictDup 0 3 7 10)
theorem t199439_ok : checkTreeNode 11 72 13 [5,1,12,8,2,7,0,4,11,3] [] [] t199439 = true := by
  decide +kernel
def t199438 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199438_ok : checkTreeNode 11 72 13 [5,1,0,8,2,7,0,4,11,3] [12] [] t199438 = true := by
  decide +kernel
def t199437 : CertTree := (.branch false t215982 [(2,t215983),(5,t215984)])
theorem t199437_ok : checkTreeNode 11 72 13 [5,1,0,7,2,0,10,4,8,3] [] [] t199437 = true := by
  dsimp only [t199437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215982_ok,t215983_ok,t215984_ok]
  decide +kernel
def t199436 : CertTree := (.branch false t215980 [(2,t215981)])
theorem t199436_ok : checkTreeNode 11 72 13 [5,1,0,7,2,8,12,4,11,3] [] [] t199436 = true := by
  dsimp only [t199436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215980_ok,t215981_ok]
  decide +kernel
def t199435 : CertTree := (.conflictDup 0 3 7 10)
theorem t199435_ok : checkTreeNode 11 72 13 [5,1,12,7,2,8,0,4,11,3] [] [] t199435 = true := by
  decide +kernel
def t199434 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199434_ok : checkTreeNode 11 72 13 [5,1,0,7,2,8,0,4,11,3] [12] [] t199434 = true := by
  decide +kernel
def t199433 : CertTree := (.conflictDup 5 7 7 10)
theorem t199433_ok : checkTreeNode 11 72 13 [5,1,7,0,2,9,10,4,12,3] [] [] t199433 = true := by
  decide +kernel
def t199432 : CertTree := (.conflictDup 3 5 6 8)
theorem t199432_ok : checkTreeNode 11 72 13 [5,1,7,12,2,9,10,4,0,3] [] [] t199432 = true := by
  decide +kernel
def t199431 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t199431_ok : checkTreeNode 11 72 13 [5,1,7,0,2,9,10,4,0,3] [12] [] t199431 = true := by
  decide +kernel
def t172205 : CertTree := (.advance 8 10 t199442)
theorem t172205_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,7,4,9,3] [] [] t172205 = true := by
  dsimp only [t172205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199442_ok]
  decide +kernel
def t172204 : CertTree := (.advance 4 6 t199441)
theorem t172204_ok : checkTreeNode 11 72 12 [5,1,8,0,2,10,7,4,0,3] [] [] t172204 = true := by
  dsimp only [t172204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199441_ok]
  decide +kernel
def t172203 : CertTree := (.branch false t199438 [(2,t199439),(6,t199440)])
theorem t172203_ok : checkTreeNode 11 72 12 [5,1,0,8,2,7,0,4,11,3] [] [] t172203 = true := by
  dsimp only [t172203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199438_ok,t199439_ok,t199440_ok]
  decide +kernel
def t172202 : CertTree := (.dual 11 [(1,p 0x15292814938a4984a4a34618828c2)] [])
theorem t172202_ok : checkTreeNode 11 72 12 [5,1,0,8,2,7,11,4,0,3] [] [] t172202 = true := by
  decide +kernel
def t172201 : CertTree := (.conflictDup 0 3 3 6)
theorem t172201_ok : checkTreeNode 11 72 12 [5,1,11,8,2,7,0,4,0,3] [] [] t172201 = true := by
  decide +kernel
def t172200 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t172200_ok : checkTreeNode 11 72 12 [5,1,0,8,2,7,0,4,0,3] [11] [] t172200 = true := by
  decide +kernel
def t172199 : CertTree := (.advance 7 9 t199437)
theorem t172199_ok : checkTreeNode 11 72 12 [5,1,0,7,2,0,10,4,8,3] [] [] t172199 = true := by
  dsimp only [t172199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199437_ok]
  decide +kernel
def t172198 : CertTree := (.conflictDup 4 6 8 10)
theorem t172198_ok : checkTreeNode 11 72 12 [5,1,0,7,2,11,8,4,10,3] [] [] t172198 = true := by
  decide +kernel
def t172197 : CertTree := (.conflictDup 0 3 7 10)
theorem t172197_ok : checkTreeNode 11 72 12 [5,1,11,7,2,0,8,4,10,3] [] [] t172197 = true := by
  decide +kernel
def t172196 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172196_ok : checkTreeNode 11 72 12 [5,1,0,7,2,0,8,4,10,3] [11] [] t172196 = true := by
  decide +kernel
def t172195 : CertTree := (.branch false t199434 [(2,t199435),(6,t199436)])
theorem t172195_ok : checkTreeNode 11 72 12 [5,1,0,7,2,8,0,4,11,3] [] [] t172195 = true := by
  dsimp only [t172195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199434_ok,t199435_ok,t199436_ok]
  decide +kernel
def t172194 : CertTree := (.dual 11 [(1,p 0x15292814938a4984a4a34618828c2)] [])
theorem t172194_ok : checkTreeNode 11 72 12 [5,1,0,7,2,8,11,4,0,3] [] [] t172194 = true := by
  decide +kernel
def t172193 : CertTree := (.conflictDup 0 3 3 6)
theorem t172193_ok : checkTreeNode 11 72 12 [5,1,11,7,2,8,0,4,0,3] [] [] t172193 = true := by
  decide +kernel
def t172192 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t172192_ok : checkTreeNode 11 72 12 [5,1,0,7,2,8,0,4,0,3] [11] [] t172192 = true := by
  decide +kernel
def t172191 : CertTree := (.branch false t199431 [(3,t199432),(8,t199433)])
theorem t172191_ok : checkTreeNode 11 72 12 [5,1,7,0,2,9,10,4,0,3] [] [] t172191 = true := by
  dsimp only [t172191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199431_ok,t199432_ok,t199433_ok]
  decide +kernel
def t136943 : CertTree := (.conflictDup 0 3 8 10)
theorem t136943_ok : checkTreeNode 11 72 11 [7,1,5,0,2,9,0,4,10,3] [] [] t136943 = true := by
  decide +kernel
def t136942 : CertTree := (.dual 9 [(1,p 0xa94940a49c68a41852082902),(3,p 0x4a52)] [])
theorem t136942_ok : checkTreeNode 11 72 11 [7,1,5,0,2,9,10,4,0,3] [] [] t136942 = true := by
  decide +kernel
def t136941 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t136941_ok : checkTreeNode 11 72 11 [7,1,5,10,2,9,0,4,0,3] [] [] t136941 = true := by
  decide +kernel
def t136940 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t136940_ok : checkTreeNode 11 72 11 [7,1,5,0,2,9,0,4,0,3] [10] [] t136940 = true := by
  decide +kernel
def t136939 : CertTree := (.advance 6 8 t172205)
theorem t136939_ok : checkTreeNode 11 72 11 [5,1,0,8,2,0,7,4,9,3] [] [] t136939 = true := by
  dsimp only [t136939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172205_ok]
  decide +kernel
def t136938 : CertTree := (.conflictDup 0 3 7 9)
theorem t136938_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,7,4,10,3] [] [] t136938 = true := by
  decide +kernel
def t136937 : CertTree := (.advance 6 8 t172204)
theorem t136937_ok : checkTreeNode 11 72 11 [5,1,8,0,2,10,7,4,0,3] [] [] t136937 = true := by
  dsimp only [t136937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172204_ok]
  decide +kernel
def t136936 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136936_ok : checkTreeNode 11 72 11 [5,1,8,10,2,0,7,4,0,3] [] [] t136936 = true := by
  decide +kernel
def t136935 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136935_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,7,4,0,3] [10] [] t136935 = true := by
  decide +kernel
def t136934 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t136934_ok : checkTreeNode 11 72 11 [5,1,0,0,2,7,10,4,8,3] [] [] t136934 = true := by
  decide +kernel
def t136933 : CertTree := (.conflictDup 3 5 7 9)
theorem t136933_ok : checkTreeNode 11 72 11 [5,1,0,10,2,7,0,4,8,3] [] [] t136933 = true := by
  decide +kernel
def t136932 : CertTree := (.conflictDup 1 3 8 10)
theorem t136932_ok : checkTreeNode 11 72 11 [5,1,10,0,2,7,0,4,8,3] [] [] t136932 = true := by
  decide +kernel
def t136931 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136931_ok : checkTreeNode 11 72 11 [5,1,0,0,2,7,0,4,8,3] [10] [] t136931 = true := by
  decide +kernel
def t136930 : CertTree := (.branch false t172200 [(2,t172201),(6,t172202),(8,t172203)])
theorem t136930_ok : checkTreeNode 11 72 11 [5,1,0,8,2,7,0,4,0,3] [] [] t136930 = true := by
  dsimp only [t136930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172200_ok,t172201_ok,t172202_ok,t172203_ok]
  decide +kernel
def t136929 : CertTree := (.advance 8 10 t172199)
theorem t136929_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,10,4,8,3] [] [] t136929 = true := by
  dsimp only [t136929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172199_ok]
  decide +kernel
def t136928 : CertTree := (.conflictDup 4 6 7 9)
theorem t136928_ok : checkTreeNode 11 72 11 [5,1,0,7,2,10,0,4,8,3] [] [] t136928 = true := by
  decide +kernel
def t136927 : CertTree := (.conflictDup 1 3 8 10)
theorem t136927_ok : checkTreeNode 11 72 11 [5,1,10,7,2,0,0,4,8,3] [] [] t136927 = true := by
  decide +kernel
def t136926 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136926_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,0,4,8,3] [10] [] t136926 = true := by
  decide +kernel
def t136925 : CertTree := (.branch false t172196 [(2,t172197),(5,t172198)])
theorem t136925_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,8,4,10,3] [] [] t136925 = true := by
  dsimp only [t136925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172196_ok,t172197_ok,t172198_ok]
  decide +kernel
def t136924 : CertTree := (.conflictDup 4 6 6 8)
theorem t136924_ok : checkTreeNode 11 72 11 [5,1,0,7,2,10,8,4,0,3] [] [] t136924 = true := by
  decide +kernel
def t136923 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136923_ok : checkTreeNode 11 72 11 [5,1,10,7,2,0,8,4,0,3] [] [] t136923 = true := by
  decide +kernel
def t136922 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136922_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,8,4,0,3] [10] [] t136922 = true := by
  decide +kernel
def t136921 : CertTree := (.branch false t172192 [(2,t172193),(6,t172194),(8,t172195)])
theorem t136921_ok : checkTreeNode 11 72 11 [5,1,0,7,2,8,0,4,0,3] [] [] t136921 = true := by
  dsimp only [t136921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172192_ok,t172193_ok,t172194_ok,t172195_ok]
  decide +kernel
def t136920 : CertTree := (.conflictDup 0 3 8 10)
theorem t136920_ok : checkTreeNode 11 72 11 [5,1,7,0,2,9,0,4,10,3] [] [] t136920 = true := by
  decide +kernel
def t136919 : CertTree := (.advance 4 6 t172191)
theorem t136919_ok : checkTreeNode 11 72 11 [5,1,7,0,2,9,10,4,0,3] [] [] t136919 = true := by
  dsimp only [t136919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172191_ok]
  decide +kernel
def t136918 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t136918_ok : checkTreeNode 11 72 11 [5,1,7,10,2,9,0,4,0,3] [] [] t136918 = true := by
  decide +kernel
def t136917 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t136917_ok : checkTreeNode 11 72 11 [5,1,7,0,2,9,0,4,0,3] [10] [] t136917 = true := by
  decide +kernel
def t98015 : CertTree := (.conflictDup 0 3 7 9)
theorem t98015_ok : checkTreeNode 11 72 10 [7,1,5,0,2,0,0,4,9,3] [] [] t98015 = true := by
  decide +kernel
def t98014 : CertTree := (.conflictDup 0 3 6 8)
theorem t98014_ok : checkTreeNode 11 72 10 [7,1,5,0,2,0,9,4,0,3] [] [] t98014 = true := by
  decide +kernel
def t98013 : CertTree := (.branch false t136940 [(3,t136941),(6,t136942),(8,t136943)])
theorem t98013_ok : checkTreeNode 11 72 10 [7,1,5,0,2,9,0,4,0,3] [] [] t98013 = true := by
  dsimp only [t98013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136940_ok,t136941_ok,t136942_ok,t136943_ok]
  decide +kernel
def t98012 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t98012_ok : checkTreeNode 11 72 10 [7,1,5,9,2,0,0,4,0,3] [] [] t98012 = true := by
  decide +kernel
def t98011 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t98011_ok : checkTreeNode 11 72 10 [7,1,5,0,2,0,0,4,0,3] [9] [] t98011 = true := by
  decide +kernel
def t98010 : CertTree := (.advance 3 5 t136939)
theorem t98010_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,7,4,9,3] [] [] t98010 = true := by
  dsimp only [t98010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136939_ok]
  decide +kernel
def t98009 : CertTree := (.conflictDup 4 6 6 8)
theorem t98009_ok : checkTreeNode 11 72 10 [5,1,0,8,2,9,7,4,0,3] [] [] t98009 = true := by
  decide +kernel
def t98008 : CertTree := (.conflictDup 1 3 3 5)
theorem t98008_ok : checkTreeNode 11 72 10 [5,1,9,8,2,0,7,4,0,3] [] [] t98008 = true := by
  decide +kernel
def t98007 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t98007_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,7,4,0,3] [9] [] t98007 = true := by
  decide +kernel
def t98006 : CertTree := (.branch false t136935 [(3,t136936),(5,t136937),(8,t136938)])
theorem t98006_ok : checkTreeNode 11 72 10 [5,1,8,0,2,0,7,4,0,3] [] [] t98006 = true := by
  dsimp only [t98006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136935_ok,t136936_ok,t136937_ok,t136938_ok]
  decide +kernel
def t98005 : CertTree := (.branch false t136931 [(2,t136932),(3,t136933),(6,t136934)])
theorem t98005_ok : checkTreeNode 11 72 10 [5,1,0,0,2,7,0,4,8,3] [] [] t98005 = true := by
  dsimp only [t98005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136931_ok,t136932_ok,t136933_ok,t136934_ok]
  decide +kernel
def t98004 : CertTree := (.advance 3 5 t136930)
theorem t98004_ok : checkTreeNode 11 72 10 [5,1,0,8,2,7,0,4,0,3] [] [] t98004 = true := by
  dsimp only [t98004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136930_ok]
  decide +kernel
def t98003 : CertTree := (.branch false t136926 [(2,t136927),(5,t136928),(6,t136929)])
theorem t98003_ok : checkTreeNode 11 72 10 [5,1,0,7,2,0,0,4,8,3] [] [] t98003 = true := by
  dsimp only [t98003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136926_ok,t136927_ok,t136928_ok,t136929_ok]
  decide +kernel
def t98002 : CertTree := (.branch false t136922 [(2,t136923),(5,t136924),(8,t136925)])
theorem t98002_ok : checkTreeNode 11 72 10 [5,1,0,7,2,0,8,4,0,3] [] [] t98002 = true := by
  dsimp only [t98002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136922_ok,t136923_ok,t136924_ok,t136925_ok]
  decide +kernel
def t98001 : CertTree := (.advance 4 6 t136921)
theorem t98001_ok : checkTreeNode 11 72 10 [5,1,0,7,2,8,0,4,0,3] [] [] t98001 = true := by
  dsimp only [t98001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136921_ok]
  decide +kernel
def t98000 : CertTree := (.conflictDup 0 3 7 9)
theorem t98000_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,0,4,9,3] [] [] t98000 = true := by
  decide +kernel
def t97999 : CertTree := (.conflictDup 0 3 6 8)
theorem t97999_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,9,4,0,3] [] [] t97999 = true := by
  decide +kernel
def t97998 : CertTree := (.branch false t136917 [(3,t136918),(6,t136919),(8,t136920)])
theorem t97998_ok : checkTreeNode 11 72 10 [5,1,7,0,2,9,0,4,0,3] [] [] t97998 = true := by
  dsimp only [t97998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136917_ok,t136918_ok,t136919_ok,t136920_ok]
  decide +kernel
def t97997 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t97997_ok : checkTreeNode 11 72 10 [5,1,7,9,2,0,0,4,0,3] [] [] t97997 = true := by
  decide +kernel
def t97996 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97996_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,0,4,0,3] [9] [] t97996 = true := by
  decide +kernel
def t60145 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t60145_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,5,4,8,3] [] [] t60145 = true := by
  decide +kernel
def t60144 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60144_ok : checkTreeNode 11 72 9 [6,1,0,0,2,8,5,4,0,3] [] [] t60144 = true := by
  decide +kernel
def t60143 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t60143_ok : checkTreeNode 11 72 9 [6,1,0,8,2,0,5,4,0,3] [] [] t60143 = true := by
  decide +kernel
def t60142 : CertTree := (.conflictDup 1 3 6 8)
theorem t60142_ok : checkTreeNode 11 72 9 [6,1,8,0,2,0,5,4,0,3] [] [] t60142 = true := by
  decide +kernel
def t60141 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60141_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,5,4,0,3] [8] [] t60141 = true := by
  decide +kernel
def t60140 : CertTree := (.branch false t98011 [(3,t98012),(5,t98013),(6,t98014),(8,t98015)])
theorem t60140_ok : checkTreeNode 11 72 9 [7,1,5,0,2,0,0,4,0,3] [] [] t60140 = true := by
  dsimp only [t60140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98011_ok,t98012_ok,t98013_ok,t98014_ok,t98015_ok]
  decide +kernel
def t60139 : CertTree := (.conflictDup 6 8 8 10)
theorem t60139_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,7,4,8,3] [] [] t60139 = true := by
  decide +kernel
def t60138 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t60138_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,7,4,0,3] [] [] t60138 = true := by
  decide +kernel
def t60137 : CertTree := (.branch false t98007 [(2,t98008),(5,t98009),(8,t98010)])
theorem t60137_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,7,4,0,3] [] [] t60137 = true := by
  dsimp only [t60137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98007_ok,t98008_ok,t98009_ok,t98010_ok]
  decide +kernel
def t60136 : CertTree := (.advance 1 3 t98006)
theorem t60136_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,7,4,0,3] [] [] t60136 = true := by
  dsimp only [t60136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98006_ok]
  decide +kernel
def t60135 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60135_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,7,4,0,3] [8] [] t60135 = true := by
  decide +kernel
def t60134 : CertTree := (.advance 4 6 t98005)
theorem t60134_ok : checkTreeNode 11 72 9 [5,1,0,0,2,7,0,4,8,3] [] [] t60134 = true := by
  dsimp only [t60134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98005_ok]
  decide +kernel
def t60133 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t60133_ok : checkTreeNode 11 72 9 [5,1,0,0,2,7,8,4,0,3] [] [] t60133 = true := by
  decide +kernel
def t60132 : CertTree := (.advance 4 6 t98004)
theorem t60132_ok : checkTreeNode 11 72 9 [5,1,0,8,2,7,0,4,0,3] [] [] t60132 = true := by
  dsimp only [t60132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98004_ok]
  decide +kernel
def t60131 : CertTree := (.conflictDup 1 3 4 6)
theorem t60131_ok : checkTreeNode 11 72 9 [5,1,8,0,2,7,0,4,0,3] [] [] t60131 = true := by
  decide +kernel
def t60130 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60130_ok : checkTreeNode 11 72 9 [5,1,0,0,2,7,0,4,0,3] [8] [] t60130 = true := by
  decide +kernel
def t60129 : CertTree := (.advance 3 5 t98003)
theorem t60129_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,0,4,8,3] [] [] t60129 = true := by
  dsimp only [t60129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98003_ok]
  decide +kernel
def t60128 : CertTree := (.advance 3 5 t98002)
theorem t60128_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,8,4,0,3] [] [] t60128 = true := by
  dsimp only [t60128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98002_ok]
  decide +kernel
def t60127 : CertTree := (.advance 3 5 t98001)
theorem t60127_ok : checkTreeNode 11 72 9 [5,1,0,7,2,8,0,4,0,3] [] [] t60127 = true := by
  dsimp only [t60127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98001_ok]
  decide +kernel
def t60126 : CertTree := (.conflictDup 1 3 3 5)
theorem t60126_ok : checkTreeNode 11 72 9 [5,1,8,7,2,0,0,4,0,3] [] [] t60126 = true := by
  decide +kernel
def t60125 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t60125_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,0,4,0,3] [8] [] t60125 = true := by
  decide +kernel
def t60124 : CertTree := (.branch false t97996 [(3,t97997),(5,t97998),(6,t97999),(8,t98000)])
theorem t60124_ok : checkTreeNode 11 72 9 [5,1,7,0,2,0,0,4,0,3] [] [] t60124 = true := by
  dsimp only [t60124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97996_ok,t97997_ok,t97998_ok,t97999_ok,t98000_ok]
  decide +kernel
def t30642 : CertTree := (.branch false t60141 [(2,t60142),(3,t60143),(5,t60144),(8,t60145)])
theorem t30642_ok : checkTreeNode 11 72 8 [6,1,0,0,2,0,5,4,0,3] [] [] t30642 = true := by
  dsimp only [t30642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60141_ok,t60142_ok,t60143_ok,t60144_ok,t60145_ok]
  decide +kernel
def t30641 : CertTree := (.dual 10001 [(667,p 0x2a890628d14830a410b),(666,p 0x2678e628b14830a4107),(1334,p 0x1e68c6287),(666,p 0x3)] [])
theorem t30641_ok : checkTreeNode 11 72 8 [0,1,5,0,2,0,0,4,7,3] [] [] t30641 = true := by
  decide +kernel
def t30640 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t30640_ok : checkTreeNode 11 72 8 [0,1,5,0,2,0,7,4,0,3] [] [] t30640 = true := by
  decide +kernel
def t30639 : CertTree := (.dual 10002 [(313,p 0xa94941520e610728d18830c410b),(937,p 0xa94941520e610728d14830a4107),(2500,p 0x129485)] [])
theorem t30639_ok : checkTreeNode 11 72 8 [0,1,5,0,2,7,0,4,0,3] [] [] t30639 = true := by
  decide +kernel
def t30638 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t30638_ok : checkTreeNode 11 72 8 [0,1,5,7,2,0,0,4,0,3] [] [] t30638 = true := by
  decide +kernel
def t30637 : CertTree := (.advance 0 2 t60140)
theorem t30637_ok : checkTreeNode 11 72 8 [7,1,5,0,2,0,0,4,0,3] [] [] t30637 = true := by
  dsimp only [t30637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60140_ok]
  decide +kernel
def t30636 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t30636_ok : checkTreeNode 11 72 8 [0,1,5,0,2,0,0,4,0,3] [7] [] t30636 = true := by
  decide +kernel
def t30635 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t30635_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,0,4,7,3] [] [] t30635 = true := by
  decide +kernel
def t30634 : CertTree := (.branch false t60135 [(2,t60136),(3,t60137),(5,t60138),(8,t60139)])
theorem t30634_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,7,4,0,3] [] [] t30634 = true := by
  dsimp only [t30634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60135_ok,t60136_ok,t60137_ok,t60138_ok,t60139_ok]
  decide +kernel
def t30633 : CertTree := (.branch false t60130 [(2,t60131),(3,t60132),(6,t60133),(8,t60134)])
theorem t30633_ok : checkTreeNode 11 72 8 [5,1,0,0,2,7,0,4,0,3] [] [] t30633 = true := by
  dsimp only [t30633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60130_ok,t60131_ok,t60132_ok,t60133_ok,t60134_ok]
  decide +kernel
def t30632 : CertTree := (.branch false t60125 [(2,t60126),(5,t60127),(6,t60128),(8,t60129)])
theorem t30632_ok : checkTreeNode 11 72 8 [5,1,0,7,2,0,0,4,0,3] [] [] t30632 = true := by
  dsimp only [t30632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60125_ok,t60126_ok,t60127_ok,t60128_ok,t60129_ok]
  decide +kernel
def t30631 : CertTree := (.advance 1 3 t60124)
theorem t30631_ok : checkTreeNode 11 72 8 [5,1,7,0,2,0,0,4,0,3] [] [] t30631 = true := by
  dsimp only [t30631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60124_ok]
  decide +kernel
def t30630 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t30630_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,0,4,0,3] [7] [] t30630 = true := by
  decide +kernel
def t12714 : CertTree := (.conflictDup 6 8 8 10)
theorem t12714_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,5,4,6,3] [] [] t12714 = true := by
  decide +kernel
def t12713 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t12713_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,5,4,0,3] [] [] t12713 = true := by
  decide +kernel
def t12712 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t12712_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,5,4,0,3] [] [] t12712 = true := by
  decide +kernel
def t12711 : CertTree := (.dual 10002 [(1667,p 0xa94940a49c890628b14830a4107),(5000,p 0x3)] [])
theorem t12711_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,5,4,0,3] [] [] t12711 = true := by
  decide +kernel
def t12710 : CertTree := (.advance 0 2 t30642)
theorem t12710_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,5,4,0,3] [] [] t12710 = true := by
  dsimp only [t12710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30642_ok]
  decide +kernel
def t12709 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t12709_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,5,4,0,3] [6] [] t12709 = true := by
  decide +kernel
def t12708 : CertTree := (.dual 16 [(1,p 0x2a51cc28e51e68c310b),(1,p 0xf1ce6163863107),(1,p 0x1ce7163863105),(3,p 0x5)] [])
theorem t12708_ok : checkTreeNode 11 72 7 [0,1,0,0,2,5,0,4,6,3] [] [] t12708 = true := by
  decide +kernel
def t12707 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t12707_ok : checkTreeNode 11 72 7 [0,1,0,0,2,5,6,4,0,3] [] [] t12707 = true := by
  decide +kernel
def t12706 : CertTree := (.dual 9999 [(571,p 0xa94941528e614728739068c310d),(858,p 0x54a4a078e73073943863107),(285,p 0xa4a43863105),(286,p 0x129485),(2857,p 0x3)] [])
theorem t12706_ok : checkTreeNode 11 72 7 [0,1,0,6,2,5,0,4,0,3] [] [] t12706 = true := by
  decide +kernel
def t12705 : CertTree := (.conflictDup 1 3 4 6)
theorem t12705_ok : checkTreeNode 11 72 7 [0,1,6,0,2,5,0,4,0,3] [] [] t12705 = true := by
  decide +kernel
def t12704 : CertTree := (.conflictDup 0 2 4 6)
theorem t12704_ok : checkTreeNode 11 72 7 [6,1,0,0,2,5,0,4,0,3] [] [] t12704 = true := by
  decide +kernel
def t12703 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t12703_ok : checkTreeNode 11 72 7 [0,1,0,0,2,5,0,4,0,3] [6] [] t12703 = true := by
  decide +kernel
def t12702 : CertTree := (.dual 9999 [(234,p 0x2aa90628731068a310b),(547,p 0x2a88e628631058a3109),(547,p 0x2268c62863105883107),(2500,p 0x78c6305)] [])
theorem t12702_ok : checkTreeNode 11 72 7 [0,1,0,5,2,0,0,4,6,3] [] [] t12702 = true := by
  decide +kernel
def t12701 : CertTree := (.dual 9999 [(667,p 0xa94940a49c98e628731058a3109),(666,p 0xa94940a49c88e62873105883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t12701_ok : checkTreeNode 11 72 7 [0,1,0,5,2,0,6,4,0,3] [] [] t12701 = true := by
  decide +kernel
def t12700 : CertTree := (.dual 9999 [(571,p 0xa94941528e614728739068c310d),(858,p 0x54a4a078e73073943863107),(285,p 0xa4a43863105),(286,p 0x129485),(2857,p 0x3)] [])
theorem t12700_ok : checkTreeNode 11 72 7 [0,1,0,5,2,6,0,4,0,3] [] [] t12700 = true := by
  decide +kernel
def t12699 : CertTree := (.conflictDup 1 3 3 5)
theorem t12699_ok : checkTreeNode 11 72 7 [0,1,6,5,2,0,0,4,0,3] [] [] t12699 = true := by
  decide +kernel
def t12698 : CertTree := (.conflictDup 0 2 3 5)
theorem t12698_ok : checkTreeNode 11 72 7 [6,1,0,5,2,0,0,4,0,3] [] [] t12698 = true := by
  decide +kernel
def t12697 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t12697_ok : checkTreeNode 11 72 7 [0,1,0,5,2,0,0,4,0,3] [6] [] t12697 = true := by
  decide +kernel
def t12696 : CertTree := (.branch false t30636 [(0,t30637),(3,t30638),(5,t30639),(6,t30640),(8,t30641)])
theorem t12696_ok : checkTreeNode 11 72 7 [0,1,5,0,2,0,0,4,0,3] [] [] t12696 = true := by
  dsimp only [t12696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30636_ok,t30637_ok,t30638_ok,t30639_ok,t30640_ok,t30641_ok]
  decide +kernel
def t12695 : CertTree := (.branch false t30630 [(2,t30631),(3,t30632),(5,t30633),(6,t30634),(8,t30635)])
theorem t12695_ok : checkTreeNode 11 72 7 [5,1,0,0,2,0,0,4,0,3] [] [] t12695 = true := by
  dsimp only [t12695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30630_ok,t30631_ok,t30632_ok,t30633_ok,t30634_ok,t30635_ok]
  decide +kernel
def t4022 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4022_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,4,5,3] [] [] t4022 = true := by
  decide +kernel
def t4021 : CertTree := (.branch false t12709 [(0,t12710),(2,t12711),(3,t12712),(5,t12713),(8,t12714)])
theorem t4021_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,5,4,0,3] [] [] t4021 = true := by
  dsimp only [t4021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12709_ok,t12710_ok,t12711_ok,t12712_ok,t12713_ok,t12714_ok]
  decide +kernel
def t4020 : CertTree := (.branch false t12703 [(0,t12704),(2,t12705),(3,t12706),(6,t12707),(8,t12708)])
theorem t4020_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,0,4,0,3] [] [] t4020 = true := by
  dsimp only [t4020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12703_ok,t12704_ok,t12705_ok,t12706_ok,t12707_ok,t12708_ok]
  decide +kernel
def t4019 : CertTree := (.branch false t12697 [(0,t12698),(2,t12699),(5,t12700),(6,t12701),(8,t12702)])
theorem t4019_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,0,4,0,3] [] [] t4019 = true := by
  dsimp only [t4019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12697_ok,t12698_ok,t12699_ok,t12700_ok,t12701_ok,t12702_ok]
  decide +kernel
def t4018 : CertTree := (.advance 1 3 t12696)
theorem t4018_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,0,4,0,3] [] [] t4018 = true := by
  dsimp only [t4018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12696_ok]
  decide +kernel
def t4017 : CertTree := (.advance 0 2 t12695)
theorem t4017_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,0,4,0,3] [] [] t4017 = true := by
  dsimp only [t4017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12695_ok]
  decide +kernel
def t4016 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t4016_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,4,0,3] [5] [] t4016 = true := by
  decide +kernel
def t928 : CertTree := (.branch false t4016 [(0,t4017),(2,t4018),(3,t4019),(5,t4020),(6,t4021),(8,t4022)])
theorem t928_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,4,0,3] [] [] t928 = true := by
  dsimp only [t928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4016_ok,t4017_ok,t4018_ok,t4019_ok,t4020_ok,t4021_ok,t4022_ok]
  decide +kernel
end Pure11L72
