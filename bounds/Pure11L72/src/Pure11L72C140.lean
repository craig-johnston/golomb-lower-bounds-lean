import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221645 : CertTree := (.conflictDup 3 6 6 10)
theorem t221645_ok : checkTreeNode 11 72 15 [1,4,0,8,3,14,10,2,7,6] [] [] t221645 = true := by
  decide +kernel
def t221644 : CertTree := (.conflictDup 2 5 6 10)
theorem t221644_ok : checkTreeNode 11 72 15 [1,4,14,8,3,0,10,2,7,6] [] [] t221644 = true := by
  decide +kernel
def t221643 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221643_ok : checkTreeNode 11 72 15 [1,4,0,8,3,0,10,2,7,6] [14] [] t221643 = true := by
  decide +kernel
def t221642 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221642_ok : checkTreeNode 11 72 15 [1,4,8,0,3,7,14,2,9,6] [] [] t221642 = true := by
  decide +kernel
def t221641 : CertTree := (.conflictDup 3 5 7 10)
theorem t221641_ok : checkTreeNode 11 72 15 [1,4,8,14,3,7,0,2,9,6] [] [] t221641 = true := by
  decide +kernel
def t221640 : CertTree := (.dual 1 [(1,p 0x841c2108)] [])
theorem t221640_ok : checkTreeNode 11 72 15 [1,4,8,0,3,7,0,2,9,6] [14] [] t221640 = true := by
  decide +kernel
def t221639 : CertTree := (.conflictDup 5 7 7 9)
theorem t221639_ok : checkTreeNode 11 72 15 [1,4,8,0,3,7,9,2,14,6] [] [] t221639 = true := by
  decide +kernel
def t221638 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t221638_ok : checkTreeNode 11 72 15 [1,4,8,14,3,7,9,2,0,6] [] [] t221638 = true := by
  decide +kernel
def t221637 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221637_ok : checkTreeNode 11 72 15 [1,4,8,0,3,7,9,2,0,6] [14] [] t221637 = true := by
  decide +kernel
def t210614 : CertTree := (.branch false t221643 [(2,t221644),(5,t221645)])
theorem t210614_ok : checkTreeNode 11 72 14 [1,4,0,8,3,0,10,2,7,6] [] [] t210614 = true := by
  dsimp only [t210614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221643_ok,t221644_ok,t221645_ok]
  decide +kernel
def t210613 : CertTree := (.conflictDup 4 6 8 10)
theorem t210613_ok : checkTreeNode 11 72 14 [1,4,0,8,3,13,7,2,10,6] [] [] t210613 = true := by
  decide +kernel
def t210612 : CertTree := (.conflictDup 0 3 7 10)
theorem t210612_ok : checkTreeNode 11 72 14 [1,4,13,8,3,0,7,2,10,6] [] [] t210612 = true := by
  decide +kernel
def t210611 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210611_ok : checkTreeNode 11 72 14 [1,4,0,8,3,0,7,2,10,6] [13] [] t210611 = true := by
  decide +kernel
def t210610 : CertTree := (.branch false t221640 [(3,t221641),(6,t221642)])
theorem t210610_ok : checkTreeNode 11 72 14 [1,4,8,0,3,7,0,2,9,6] [] [] t210610 = true := by
  dsimp only [t210610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221640_ok,t221641_ok,t221642_ok]
  decide +kernel
def t210609 : CertTree := (.branch false t221637 [(3,t221638),(8,t221639)])
theorem t210609_ok : checkTreeNode 11 72 14 [1,4,8,0,3,7,9,2,0,6] [] [] t210609 = true := by
  dsimp only [t210609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221637_ok,t221638_ok,t221639_ok]
  decide +kernel
def t189214 : CertTree := (.conflictDup 4 6 7 10)
theorem t189214_ok : checkTreeNode 11 72 13 [1,4,0,11,3,12,8,2,7,6] [] [] t189214 = true := by
  decide +kernel
def t189213 : CertTree := (.conflictDup 2 4 6 10)
theorem t189213_ok : checkTreeNode 11 72 13 [1,4,12,11,3,0,8,2,7,6] [] [] t189213 = true := by
  decide +kernel
def t189212 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189212_ok : checkTreeNode 11 72 13 [1,4,0,11,3,0,8,2,7,6] [12] [] t189212 = true := by
  decide +kernel
def t189211 : CertTree := (.advance 8 10 t210614)
theorem t189211_ok : checkTreeNode 11 72 13 [1,4,0,8,3,0,10,2,7,6] [] [] t189211 = true := by
  dsimp only [t189211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210614_ok]
  decide +kernel
def t189210 : CertTree := (.branch false t210611 [(2,t210612),(5,t210613)])
theorem t189210_ok : checkTreeNode 11 72 13 [1,4,0,8,3,0,7,2,10,6] [] [] t189210 = true := by
  dsimp only [t189210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210611_ok,t210612_ok,t210613_ok]
  decide +kernel
def t189209 : CertTree := (.advance 0 3 t210610)
theorem t189209_ok : checkTreeNode 11 72 13 [1,4,8,0,3,7,0,2,9,6] [] [] t189209 = true := by
  dsimp only [t189209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210610_ok]
  decide +kernel
def t189208 : CertTree := (.advance 0 3 t210609)
theorem t189208_ok : checkTreeNode 11 72 13 [1,4,8,0,3,7,9,2,0,6] [] [] t189208 = true := by
  dsimp only [t189208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210609_ok]
  decide +kernel
def t189207 : CertTree := (.conflictDup 3 5 6 8)
theorem t189207_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,12,2,6,9] [] [] t189207 = true := by
  decide +kernel
def t189206 : CertTree := (.conflictDup 0 3 7 10)
theorem t189206_ok : checkTreeNode 11 72 13 [1,4,12,11,3,7,0,2,6,9] [] [] t189206 = true := by
  decide +kernel
def t189205 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189205_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,0,2,6,9] [12] [] t189205 = true := by
  decide +kernel
def t189204 : CertTree := (.conflictDup 4 6 8 10)
theorem t189204_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,11,2,6,9] [] [] t189204 = true := by
  decide +kernel
def t189203 : CertTree := (.conflictDup 0 3 7 10)
theorem t189203_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,11,2,6,9] [] [] t189203 = true := by
  decide +kernel
def t189202 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189202_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,11,2,6,9] [12] [] t189202 = true := by
  decide +kernel
def t189201 : CertTree := (.conflictDup 4 6 6 8)
theorem t189201_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,12,2,6,9] [] [] t189201 = true := by
  decide +kernel
def t189200 : CertTree := (.conflictDup 0 3 7 10)
theorem t189200_ok : checkTreeNode 11 72 13 [1,4,12,7,3,11,0,2,6,9] [] [] t189200 = true := by
  decide +kernel
def t189199 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189199_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,0,2,6,9] [12] [] t189199 = true := by
  decide +kernel
def t189198 : CertTree := (.conflictDup 5 7 7 10)
theorem t189198_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,6,2,9,7] [] [] t189198 = true := by
  decide +kernel
def t189197 : CertTree := (.conflictDup 1 3 8 10)
theorem t189197_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,6,2,9,7] [] [] t189197 = true := by
  decide +kernel
def t189196 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189196_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,6,2,9,7] [12] [] t189196 = true := by
  decide +kernel
def t189195 : CertTree := (.conflictDup 5 7 7 10)
theorem t189195_ok : checkTreeNode 11 72 13 [1,4,10,0,3,12,6,2,9,7] [] [] t189195 = true := by
  decide +kernel
def t189194 : CertTree := (.conflictDup 0 3 3 5)
theorem t189194_ok : checkTreeNode 11 72 13 [1,4,10,12,3,0,6,2,9,7] [] [] t189194 = true := by
  decide +kernel
def t189193 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t189193_ok : checkTreeNode 11 72 13 [1,4,10,0,3,0,6,2,9,7] [12] [] t189193 = true := by
  decide +kernel
def t189192 : CertTree := (.conflictDup 3 5 6 8)
theorem t189192_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,12,2,8,7] [] [] t189192 = true := by
  decide +kernel
def t189191 : CertTree := (.conflictDup 0 3 7 10)
theorem t189191_ok : checkTreeNode 11 72 13 [1,4,12,11,3,6,0,2,8,7] [] [] t189191 = true := by
  decide +kernel
def t189190 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189190_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,0,2,8,7] [12] [] t189190 = true := by
  decide +kernel
def t189189 : CertTree := (.conflictDup 4 6 8 10)
theorem t189189_ok : checkTreeNode 11 72 13 [1,4,0,6,3,12,11,2,8,7] [] [] t189189 = true := by
  decide +kernel
def t189188 : CertTree := (.conflictDup 0 3 7 10)
theorem t189188_ok : checkTreeNode 11 72 13 [1,4,12,6,3,0,11,2,8,7] [] [] t189188 = true := by
  decide +kernel
def t189187 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189187_ok : checkTreeNode 11 72 13 [1,4,0,6,3,0,11,2,8,7] [12] [] t189187 = true := by
  decide +kernel
def t189186 : CertTree := (.conflictDup 4 6 6 8)
theorem t189186_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,12,2,8,7] [] [] t189186 = true := by
  decide +kernel
def t189185 : CertTree := (.conflictDup 0 3 7 10)
theorem t189185_ok : checkTreeNode 11 72 13 [1,4,12,6,3,11,0,2,8,7] [] [] t189185 = true := by
  decide +kernel
def t189184 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189184_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,0,2,8,7] [12] [] t189184 = true := by
  decide +kernel
def t159015 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t159015_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,8,2,7,6] [] [] t159015 = true := by
  decide +kernel
def t159014 : CertTree := (.branch false t189212 [(2,t189213),(5,t189214)])
theorem t159014_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,8,2,7,6] [] [] t159014 = true := by
  dsimp only [t159014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189212_ok,t189213_ok,t189214_ok]
  decide +kernel
def t159013 : CertTree := (.conflictDup 1 3 7 10)
theorem t159013_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,8,2,7,6] [] [] t159013 = true := by
  decide +kernel
def t159012 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t159012_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,8,2,7,6] [11] [] t159012 = true := by
  decide +kernel
def t159011 : CertTree := (.advance 6 8 t189211)
theorem t159011_ok : checkTreeNode 11 72 12 [1,4,0,8,3,0,10,2,7,6] [] [] t159011 = true := by
  dsimp only [t159011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189211_ok]
  decide +kernel
def t159010 : CertTree := (.conflictDup 4 6 8 10)
theorem t159010_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,7,2,8,6] [] [] t159010 = true := by
  decide +kernel
def t159009 : CertTree := (.conflictDup 3 5 8 10)
theorem t159009_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,7,2,8,6] [] [] t159009 = true := by
  decide +kernel
def t159008 : CertTree := (.conflictDup 0 3 7 10)
theorem t159008_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,7,2,8,6] [] [] t159008 = true := by
  decide +kernel
def t159007 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t159007_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,7,2,8,6] [11] [] t159007 = true := by
  decide +kernel
def t159006 : CertTree := (.advance 7 9 t189210)
theorem t159006_ok : checkTreeNode 11 72 12 [1,4,0,8,3,0,7,2,10,6] [] [] t159006 = true := by
  dsimp only [t159006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189210_ok]
  decide +kernel
def t159005 : CertTree := (.advance 1 3 t189209)
theorem t159005_ok : checkTreeNode 11 72 12 [1,4,8,0,3,7,0,2,9,6] [] [] t159005 = true := by
  dsimp only [t159005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189209_ok]
  decide +kernel
def t159004 : CertTree := (.advance 1 3 t189208)
theorem t159004_ok : checkTreeNode 11 72 12 [1,4,8,0,3,7,9,2,0,6] [] [] t159004 = true := by
  dsimp only [t159004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189208_ok]
  decide +kernel
def t159003 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t159003_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,11,2,6,9] [] [] t159003 = true := by
  decide +kernel
def t159002 : CertTree := (.branch false t189205 [(2,t189206),(6,t189207)])
theorem t159002_ok : checkTreeNode 11 72 12 [1,4,0,11,3,7,0,2,6,9] [] [] t159002 = true := by
  dsimp only [t159002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189205_ok,t189206_ok,t189207_ok]
  decide +kernel
def t159001 : CertTree := (.conflictDup 1 3 8 10)
theorem t159001_ok : checkTreeNode 11 72 12 [1,4,11,0,3,7,0,2,6,9] [] [] t159001 = true := by
  decide +kernel
def t159000 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t159000_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,0,2,6,9] [11] [] t159000 = true := by
  decide +kernel
def t158999 : CertTree := (.branch false t189202 [(2,t189203),(5,t189204)])
theorem t158999_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,11,2,6,9] [] [] t158999 = true := by
  dsimp only [t158999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189202_ok,t189203_ok,t189204_ok]
  decide +kernel
def t158998 : CertTree := (.branch false t189199 [(2,t189200),(6,t189201)])
theorem t158998_ok : checkTreeNode 11 72 12 [1,4,0,7,3,11,0,2,6,9] [] [] t158998 = true := by
  dsimp only [t158998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189199_ok,t189200_ok,t189201_ok]
  decide +kernel
def t158997 : CertTree := (.conflictDup 1 3 8 10)
theorem t158997_ok : checkTreeNode 11 72 12 [1,4,11,7,3,0,0,2,6,9] [] [] t158997 = true := by
  decide +kernel
def t158996 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t158996_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,0,2,6,9] [11] [] t158996 = true := by
  decide +kernel
def t158995 : CertTree := (.branch false t189196 [(2,t189197),(5,t189198)])
theorem t158995_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,6,2,9,7] [] [] t158995 = true := by
  dsimp only [t158995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189196_ok,t189197_ok,t189198_ok]
  decide +kernel
def t158994 : CertTree := (.branch false t189193 [(3,t189194),(5,t189195)])
theorem t158994_ok : checkTreeNode 11 72 12 [1,4,10,0,3,0,6,2,9,7] [] [] t158994 = true := by
  dsimp only [t158994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189193_ok,t189194_ok,t189195_ok]
  decide +kernel
def t158993 : CertTree := (.conflictDup 5 7 8 10)
theorem t158993_ok : checkTreeNode 11 72 12 [1,4,9,0,3,11,6,2,10,7] [] [] t158993 = true := by
  decide +kernel
def t158992 : CertTree := (.conflictDup 0 4 6 10)
theorem t158992_ok : checkTreeNode 11 72 12 [1,4,9,11,3,0,6,2,10,7] [] [] t158992 = true := by
  decide +kernel
def t158991 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t158991_ok : checkTreeNode 11 72 12 [1,4,9,0,3,0,6,2,10,7] [11] [] t158991 = true := by
  decide +kernel
def t158990 : CertTree := (.conflictDup 5 7 7 10)
theorem t158990_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,11,2,8,7] [] [] t158990 = true := by
  decide +kernel
def t158989 : CertTree := (.branch false t189190 [(2,t189191),(6,t189192)])
theorem t158989_ok : checkTreeNode 11 72 12 [1,4,0,11,3,6,0,2,8,7] [] [] t158989 = true := by
  dsimp only [t158989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189190_ok,t189191_ok,t189192_ok]
  decide +kernel
def t158988 : CertTree := (.conflictDup 1 3 8 10)
theorem t158988_ok : checkTreeNode 11 72 12 [1,4,11,0,3,6,0,2,8,7] [] [] t158988 = true := by
  decide +kernel
def t158987 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t158987_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,0,2,8,7] [11] [] t158987 = true := by
  decide +kernel
def t158986 : CertTree := (.branch false t189187 [(2,t189188),(5,t189189)])
theorem t158986_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,11,2,8,7] [] [] t158986 = true := by
  dsimp only [t158986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189187_ok,t189188_ok,t189189_ok]
  decide +kernel
def t158985 : CertTree := (.branch false t189184 [(2,t189185),(6,t189186)])
theorem t158985_ok : checkTreeNode 11 72 12 [1,4,0,6,3,11,0,2,8,7] [] [] t158985 = true := by
  dsimp only [t158985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189184_ok,t189185_ok,t189186_ok]
  decide +kernel
def t158984 : CertTree := (.conflictDup 1 3 8 10)
theorem t158984_ok : checkTreeNode 11 72 12 [1,4,11,6,3,0,0,2,8,7] [] [] t158984 = true := by
  decide +kernel
def t158983 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t158983_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,0,2,8,7] [11] [] t158983 = true := by
  decide +kernel
def t122340 : CertTree := (.branch false t159012 [(2,t159013),(3,t159014),(5,t159015)])
theorem t122340_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,8,2,7,6] [] [] t122340 = true := by
  dsimp only [t122340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159012_ok,t159013_ok,t159014_ok,t159015_ok]
  decide +kernel
def t122339 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t122339_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,10,2,7,6] [] [] t122339 = true := by
  decide +kernel
def t122338 : CertTree := (.conflictDup 3 5 8 10)
theorem t122338_ok : checkTreeNode 11 72 11 [1,4,0,10,3,8,0,2,7,6] [] [] t122338 = true := by
  decide +kernel
def t122337 : CertTree := (.conflictDup 0 3 7 10)
theorem t122337_ok : checkTreeNode 11 72 11 [1,4,10,0,3,8,0,2,7,6] [] [] t122337 = true := by
  decide +kernel
def t122336 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122336_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,0,2,7,6] [10] [] t122336 = true := by
  decide +kernel
def t122335 : CertTree := (.advance 3 5 t159011)
theorem t122335_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,10,2,7,6] [] [] t122335 = true := by
  dsimp only [t122335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159011_ok]
  decide +kernel
def t122334 : CertTree := (.conflictDup 4 6 8 10)
theorem t122334_ok : checkTreeNode 11 72 11 [1,4,0,8,3,10,0,2,7,6] [] [] t122334 = true := by
  decide +kernel
def t122333 : CertTree := (.conflictDup 0 3 7 10)
theorem t122333_ok : checkTreeNode 11 72 11 [1,4,10,8,3,0,0,2,7,6] [] [] t122333 = true := by
  decide +kernel
def t122332 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122332_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,0,2,7,6] [10] [] t122332 = true := by
  decide +kernel
def t122331 : CertTree := (.branch false t159007 [(2,t159008),(3,t159009),(5,t159010)])
theorem t122331_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,7,2,8,6] [] [] t122331 = true := by
  dsimp only [t122331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159007_ok,t159008_ok,t159009_ok,t159010_ok]
  decide +kernel
def t122330 : CertTree := (.advance 3 5 t159006)
theorem t122330_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,7,2,10,6] [] [] t122330 = true := by
  dsimp only [t122330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159006_ok]
  decide +kernel
def t122329 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t122329_ok : checkTreeNode 11 72 11 [1,4,0,8,3,10,7,2,0,6] [] [] t122329 = true := by
  decide +kernel
def t122328 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122328_ok : checkTreeNode 11 72 11 [1,4,10,8,3,0,7,2,0,6] [] [] t122328 = true := by
  decide +kernel
def t122327 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122327_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,7,2,0,6] [10] [] t122327 = true := by
  decide +kernel
def t122326 : CertTree := (.conflictDup 1 3 7 9)
theorem t122326_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,7,2,10,6] [] [] t122326 = true := by
  decide +kernel
def t122325 : CertTree := (.conflictDup 0 3 4 6)
theorem t122325_ok : checkTreeNode 11 72 11 [1,4,8,0,3,10,7,2,0,6] [] [] t122325 = true := by
  decide +kernel
def t122324 : CertTree := (.conflictDup 0 3 3 5)
theorem t122324_ok : checkTreeNode 11 72 11 [1,4,8,10,3,0,7,2,0,6] [] [] t122324 = true := by
  decide +kernel
def t122323 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122323_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,7,2,0,6] [10] [] t122323 = true := by
  decide +kernel
def t122322 : CertTree := (.advance 7 9 t159005)
theorem t122322_ok : checkTreeNode 11 72 11 [1,4,8,0,3,7,0,2,9,6] [] [] t122322 = true := by
  dsimp only [t122322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159005_ok]
  decide +kernel
def t122321 : CertTree := (.advance 6 8 t159004)
theorem t122321_ok : checkTreeNode 11 72 11 [1,4,8,0,3,7,9,2,0,6] [] [] t122321 = true := by
  dsimp only [t122321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159004_ok]
  decide +kernel
def t122320 : CertTree := (.conflictDup 4 6 6 8)
theorem t122320_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,10,2,6,7] [] [] t122320 = true := by
  decide +kernel
def t122319 : CertTree := (.conflictDup 3 5 8 10)
theorem t122319_ok : checkTreeNode 11 72 11 [1,4,0,10,3,9,0,2,6,7] [] [] t122319 = true := by
  decide +kernel
def t122318 : CertTree := (.conflictDup 0 3 7 10)
theorem t122318_ok : checkTreeNode 11 72 11 [1,4,10,0,3,9,0,2,6,7] [] [] t122318 = true := by
  decide +kernel
def t122317 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122317_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,0,2,6,7] [10] [] t122317 = true := by
  decide +kernel
def t122316 : CertTree := (.conflictDup 3 5 6 8)
theorem t122316_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,10,2,6,7] [] [] t122316 = true := by
  decide +kernel
def t122315 : CertTree := (.conflictDup 4 6 8 10)
theorem t122315_ok : checkTreeNode 11 72 11 [1,4,0,9,3,10,0,2,6,7] [] [] t122315 = true := by
  decide +kernel
def t122314 : CertTree := (.conflictDup 0 3 7 10)
theorem t122314_ok : checkTreeNode 11 72 11 [1,4,10,9,3,0,0,2,6,7] [] [] t122314 = true := by
  decide +kernel
def t122313 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122313_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,0,2,6,7] [10] [] t122313 = true := by
  decide +kernel
def t122312 : CertTree := (.branch false t159000 [(2,t159001),(3,t159002),(6,t159003)])
theorem t122312_ok : checkTreeNode 11 72 11 [1,4,0,0,3,7,0,2,6,9] [] [] t122312 = true := by
  dsimp only [t122312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159000_ok,t159001_ok,t159002_ok,t159003_ok]
  decide +kernel
def t122311 : CertTree := (.branch false t158996 [(2,t158997),(5,t158998),(6,t158999)])
theorem t122311_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,0,2,6,9] [] [] t122311 = true := by
  dsimp only [t122311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158996_ok,t158997_ok,t158998_ok,t158999_ok]
  decide +kernel
def t122310 : CertTree := (.conflictDup 5 7 8 10)
theorem t122310_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,6,2,9,7] [] [] t122310 = true := by
  decide +kernel
def t122309 : CertTree := (.advance 7 9 t158995)
theorem t122309_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,6,2,9,7] [] [] t122309 = true := by
  dsimp only [t122309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158995_ok]
  decide +kernel
def t122308 : CertTree := (.advance 7 9 t158994)
theorem t122308_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,6,2,9,7] [] [] t122308 = true := by
  dsimp only [t122308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158994_ok]
  decide +kernel
def t122307 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122307_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,6,2,9,7] [10] [] t122307 = true := by
  decide +kernel
def t122306 : CertTree := (.branch false t158991 [(3,t158992),(5,t158993)])
theorem t122306_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,6,2,10,7] [] [] t122306 = true := by
  dsimp only [t122306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158991_ok,t158992_ok,t158993_ok]
  decide +kernel
def t122305 : CertTree := (.conflictDup 1 3 4 6)
theorem t122305_ok : checkTreeNode 11 72 11 [1,4,9,0,3,10,6,2,0,7] [] [] t122305 = true := by
  decide +kernel
def t122304 : CertTree := (.conflictDup 1 3 3 5)
theorem t122304_ok : checkTreeNode 11 72 11 [1,4,9,10,3,0,6,2,0,7] [] [] t122304 = true := by
  decide +kernel
def t122303 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122303_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,6,2,0,7] [10] [] t122303 = true := by
  decide +kernel
def t122302 : CertTree := (.branch false t158987 [(2,t158988),(3,t158989),(6,t158990)])
theorem t122302_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,0,2,8,7] [] [] t122302 = true := by
  dsimp only [t122302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158987_ok,t158988_ok,t158989_ok,t158990_ok]
  decide +kernel
def t122301 : CertTree := (.conflictDup 1 3 7 9)
theorem t122301_ok : checkTreeNode 11 72 11 [1,4,8,0,3,6,0,2,10,7] [] [] t122301 = true := by
  decide +kernel
def t122300 : CertTree := (.conflictDup 1 3 6 8)
theorem t122300_ok : checkTreeNode 11 72 11 [1,4,8,0,3,6,10,2,0,7] [] [] t122300 = true := by
  decide +kernel
def t122299 : CertTree := (.conflictDup 0 3 3 5)
theorem t122299_ok : checkTreeNode 11 72 11 [1,4,8,10,3,6,0,2,0,7] [] [] t122299 = true := by
  decide +kernel
def t122298 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122298_ok : checkTreeNode 11 72 11 [1,4,8,0,3,6,0,2,0,7] [10] [] t122298 = true := by
  decide +kernel
def t122297 : CertTree := (.conflictDup 0 3 7 9)
theorem t122297_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,0,2,10,8] [] [] t122297 = true := by
  decide +kernel
def t122296 : CertTree := (.conflictDup 0 3 6 8)
theorem t122296_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,10,2,0,8] [] [] t122296 = true := by
  decide +kernel
def t122295 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122295_ok : checkTreeNode 11 72 11 [1,4,7,10,3,6,0,2,0,8] [] [] t122295 = true := by
  decide +kernel
def t122294 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122294_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,0,2,0,8] [10] [] t122294 = true := by
  decide +kernel
def t122293 : CertTree := (.branch false t158983 [(2,t158984),(5,t158985),(6,t158986)])
theorem t122293_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,0,2,8,7] [] [] t122293 = true := by
  dsimp only [t122293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158983_ok,t158984_ok,t158985_ok,t158986_ok]
  decide +kernel
def t83668 : CertTree := (.advance 6 8 t122340)
theorem t83668_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,8,2,7,6] [] [] t83668 = true := by
  dsimp only [t83668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122340_ok]
  decide +kernel
def t83667 : CertTree := (.branch false t122336 [(2,t122337),(3,t122338),(6,t122339)])
theorem t83667_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,0,2,7,6] [] [] t83667 = true := by
  dsimp only [t83667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122336_ok,t122337_ok,t122338_ok,t122339_ok]
  decide +kernel
def t83666 : CertTree := (.branch false t122332 [(2,t122333),(5,t122334),(6,t122335)])
theorem t83666_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,0,2,7,6] [] [] t83666 = true := by
  dsimp only [t83666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122332_ok,t122333_ok,t122334_ok,t122335_ok]
  decide +kernel
def t83665 : CertTree := (.advance 7 9 t122331)
theorem t83665_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,7,2,8,6] [] [] t83665 = true := by
  dsimp only [t83665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122331_ok]
  decide +kernel
def t83664 : CertTree := (.branch false t122327 [(2,t122328),(5,t122329),(8,t122330)])
theorem t83664_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,7,2,0,6] [] [] t83664 = true := by
  dsimp only [t83664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122327_ok,t122328_ok,t122329_ok,t122330_ok]
  decide +kernel
def t83663 : CertTree := (.branch false t122323 [(3,t122324),(5,t122325),(8,t122326)])
theorem t83663_ok : checkTreeNode 11 72 10 [1,4,8,0,3,0,7,2,0,6] [] [] t83663 = true := by
  dsimp only [t83663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122323_ok,t122324_ok,t122325_ok,t122326_ok]
  decide +kernel
def t83662 : CertTree := (.conflictDup 3 5 7 9)
theorem t83662_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,0,2,9,6] [] [] t83662 = true := by
  decide +kernel
def t83661 : CertTree := (.conflictDup 3 5 6 8)
theorem t83661_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,9,2,0,6] [] [] t83661 = true := by
  decide +kernel
def t83660 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t83660_ok : checkTreeNode 11 72 10 [1,4,9,8,3,7,0,2,0,6] [] [] t83660 = true := by
  decide +kernel
def t83659 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83659_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,0,2,0,6] [9] [] t83659 = true := by
  decide +kernel
def t83658 : CertTree := (.advance 4 6 t122322)
theorem t83658_ok : checkTreeNode 11 72 10 [1,4,8,0,3,7,0,2,9,6] [] [] t83658 = true := by
  dsimp only [t83658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122322_ok]
  decide +kernel
def t83657 : CertTree := (.advance 4 6 t122321)
theorem t83657_ok : checkTreeNode 11 72 10 [1,4,8,0,3,7,9,2,0,6] [] [] t83657 = true := by
  dsimp only [t83657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122321_ok]
  decide +kernel
def t83656 : CertTree := (.conflictDup 1 3 3 5)
theorem t83656_ok : checkTreeNode 11 72 10 [1,4,8,9,3,7,0,2,0,6] [] [] t83656 = true := by
  decide +kernel
def t83655 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83655_ok : checkTreeNode 11 72 10 [1,4,8,0,3,7,0,2,0,6] [9] [] t83655 = true := by
  decide +kernel
def t83654 : CertTree := (.conflictDup 4 6 7 9)
theorem t83654_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,0,2,9,6] [] [] t83654 = true := by
  decide +kernel
def t83653 : CertTree := (.conflictDup 4 6 6 8)
theorem t83653_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,9,2,0,6] [] [] t83653 = true := by
  decide +kernel
def t83652 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t83652_ok : checkTreeNode 11 72 10 [1,4,9,7,3,8,0,2,0,6] [] [] t83652 = true := by
  decide +kernel
def t83651 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83651_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,0,2,0,6] [9] [] t83651 = true := by
  decide +kernel
def t83650 : CertTree := (.conflictDup 1 3 7 9)
theorem t83650_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,8,2,9,6] [] [] t83650 = true := by
  decide +kernel
def t83649 : CertTree := (.conflictDup 0 3 4 6)
theorem t83649_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,8,2,0,6] [] [] t83649 = true := by
  decide +kernel
def t83648 : CertTree := (.conflictDup 0 3 3 5)
theorem t83648_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,8,2,0,6] [] [] t83648 = true := by
  decide +kernel
def t83647 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t83647_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,8,2,0,6] [9] [] t83647 = true := by
  decide +kernel
def t83646 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t83646_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,9,2,6,7] [] [] t83646 = true := by
  decide +kernel
def t83645 : CertTree := (.branch false t122317 [(2,t122318),(3,t122319),(6,t122320)])
theorem t83645_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,0,2,6,7] [] [] t83645 = true := by
  dsimp only [t83645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122317_ok,t122318_ok,t122319_ok,t122320_ok]
  decide +kernel
def t83644 : CertTree := (.branch false t122313 [(2,t122314),(5,t122315),(6,t122316)])
theorem t83644_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,0,2,6,7] [] [] t83644 = true := by
  dsimp only [t83644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122313_ok,t122314_ok,t122315_ok,t122316_ok]
  decide +kernel
def t83643 : CertTree := (.conflictDup 1 3 8 10)
theorem t83643_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,0,2,6,7] [] [] t83643 = true := by
  decide +kernel
def t83642 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t83642_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,0,2,6,7] [9] [] t83642 = true := by
  decide +kernel
def t83641 : CertTree := (.advance 4 6 t122312)
theorem t83641_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,2,6,9] [] [] t83641 = true := by
  dsimp only [t83641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122312_ok]
  decide +kernel
def t83640 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83640_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,9,2,6,0] [] [] t83640 = true := by
  decide +kernel
def t83639 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83639_ok : checkTreeNode 11 72 10 [1,4,0,9,3,7,0,2,6,0] [] [] t83639 = true := by
  decide +kernel
def t83638 : CertTree := (.dual 5000 [(263,p 0xa94a48a520a92730839468a41852082902),(1316,p 0x15294914a40839c2908)] [])
theorem t83638_ok : checkTreeNode 11 72 10 [1,4,9,0,3,7,0,2,6,0] [] [] t83638 = true := by
  decide +kernel
def t83637 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83637_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,2,6,0] [9] [] t83637 = true := by
  decide +kernel
def t83636 : CertTree := (.advance 3 5 t122311)
theorem t83636_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,2,6,9] [] [] t83636 = true := by
  dsimp only [t83636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122311_ok]
  decide +kernel
def t83635 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t83635_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,9,2,6,0] [] [] t83635 = true := by
  decide +kernel
def t83634 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83634_ok : checkTreeNode 11 72 10 [1,4,0,7,3,9,0,2,6,0] [] [] t83634 = true := by
  decide +kernel
def t83633 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83633_ok : checkTreeNode 11 72 10 [1,4,9,7,3,0,0,2,6,0] [] [] t83633 = true := by
  decide +kernel
def t83632 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83632_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,2,6,0] [9] [] t83632 = true := by
  decide +kernel
def t83631 : CertTree := (.branch false t122307 [(2,t122308),(3,t122309),(5,t122310)])
theorem t83631_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,2,9,7] [] [] t83631 = true := by
  dsimp only [t83631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122307_ok,t122308_ok,t122309_ok,t122310_ok]
  decide +kernel
def t83630 : CertTree := (.dual 7 [(1,p 0x2a5250292712930d2c418820c2)] [])
theorem t83630_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,6,2,0,7] [] [] t83630 = true := by
  decide +kernel
def t83629 : CertTree := (.dual 10001 [(556,p 0x54a4a0524e4c931441882c518828c2),(555,p 0x54a4a0524e44831431882c518828c2)] [])
theorem t83629_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,6,2,0,7] [] [] t83629 = true := by
  decide +kernel
def t83628 : CertTree := (.branch false t122303 [(3,t122304),(5,t122305),(8,t122306)])
theorem t83628_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,6,2,0,7] [] [] t83628 = true := by
  dsimp only [t83628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122303_ok,t122304_ok,t122305_ok,t122306_ok]
  decide +kernel
def t83627 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t83627_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,2,0,7] [9] [] t83627 = true := by
  decide +kernel
def t83626 : CertTree := (.advance 7 9 t122302)
theorem t83626_ok : checkTreeNode 11 72 10 [1,4,0,0,3,6,0,2,8,7] [] [] t83626 = true := by
  dsimp only [t83626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122302_ok]
  decide +kernel
def t83625 : CertTree := (.branch false t122298 [(3,t122299),(6,t122300),(8,t122301)])
theorem t83625_ok : checkTreeNode 11 72 10 [1,4,8,0,3,6,0,2,0,7] [] [] t83625 = true := by
  dsimp only [t83625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122298_ok,t122299_ok,t122300_ok,t122301_ok]
  decide +kernel
def t83624 : CertTree := (.branch false t122294 [(3,t122295),(6,t122296),(8,t122297)])
theorem t83624_ok : checkTreeNode 11 72 10 [1,4,7,0,3,6,0,2,0,8] [] [] t83624 = true := by
  dsimp only [t83624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122294_ok,t122295_ok,t122296_ok,t122297_ok]
  decide +kernel
def t83623 : CertTree := (.advance 7 9 t122293)
theorem t83623_ok : checkTreeNode 11 72 10 [1,4,0,6,3,0,0,2,8,7] [] [] t83623 = true := by
  dsimp only [t83623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122293_ok]
  decide +kernel
def t49584 : CertTree := (.advance 7 9 t83668)
theorem t49584_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,8,2,7,6] [] [] t49584 = true := by
  dsimp only [t49584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83668_ok]
  decide +kernel
def t49583 : CertTree := (.advance 7 9 t83667)
theorem t49583_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,0,2,7,6] [] [] t49583 = true := by
  dsimp only [t49583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83667_ok]
  decide +kernel
def t49582 : CertTree := (.advance 7 9 t83666)
theorem t49582_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,0,2,7,6] [] [] t49582 = true := by
  dsimp only [t49582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83666_ok]
  decide +kernel
def t49581 : CertTree := (.conflictDup 0 3 8 10)
theorem t49581_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,0,2,7,6] [] [] t49581 = true := by
  decide +kernel
def t49580 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49580_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,0,2,7,6] [8] [] t49580 = true := by
  decide +kernel
def t49579 : CertTree := (.advance 6 8 t83665)
theorem t49579_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,7,2,8,6] [] [] t49579 = true := by
  dsimp only [t49579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83665_ok]
  decide +kernel
def t49578 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t49578_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,7,2,0,6] [] [] t49578 = true := by
  decide +kernel
def t49577 : CertTree := (.advance 6 8 t83664)
theorem t49577_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,7,2,0,6] [] [] t49577 = true := by
  dsimp only [t49577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83664_ok]
  decide +kernel
def t49576 : CertTree := (.advance 6 8 t83663)
theorem t49576_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,7,2,0,6] [] [] t49576 = true := by
  dsimp only [t49576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83663_ok]
  decide +kernel
def t49575 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t49575_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,7,2,0,6] [8] [] t49575 = true := by
  decide +kernel
def t49574 : CertTree := (.conflictDup 4 6 7 9)
theorem t49574_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,2,8,6] [] [] t49574 = true := by
  decide +kernel
def t49573 : CertTree := (.conflictDup 4 6 6 8)
theorem t49573_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,8,2,0,6] [] [] t49573 = true := by
  decide +kernel
def t49572 : CertTree := (.branch false t83659 [(2,t83660),(6,t83661),(8,t83662)])
theorem t49572_ok : checkTreeNode 11 72 9 [1,4,0,8,3,7,0,2,0,6] [] [] t49572 = true := by
  dsimp only [t49572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83659_ok,t83660_ok,t83661_ok,t83662_ok]
  decide +kernel
def t49571 : CertTree := (.branch false t83655 [(3,t83656),(6,t83657),(8,t83658)])
theorem t49571_ok : checkTreeNode 11 72 9 [1,4,8,0,3,7,0,2,0,6] [] [] t49571 = true := by
  dsimp only [t49571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83655_ok,t83656_ok,t83657_ok,t83658_ok]
  decide +kernel
def t49570 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49570_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,2,0,6] [8] [] t49570 = true := by
  decide +kernel
def t49569 : CertTree := (.conflictDup 3 5 7 9)
theorem t49569_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,2,8,6] [] [] t49569 = true := by
  decide +kernel
def t49568 : CertTree := (.conflictDup 3 5 6 8)
theorem t49568_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,8,2,0,6] [] [] t49568 = true := by
  decide +kernel
def t49567 : CertTree := (.branch false t83651 [(2,t83652),(6,t83653),(8,t83654)])
theorem t49567_ok : checkTreeNode 11 72 9 [1,4,0,7,3,8,0,2,0,6] [] [] t49567 = true := by
  dsimp only [t49567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83651_ok,t83652_ok,t83653_ok,t83654_ok]
  decide +kernel
def t49566 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t49566_ok : checkTreeNode 11 72 9 [1,4,8,7,3,0,0,2,0,6] [] [] t49566 = true := by
  decide +kernel
def t49565 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49565_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,2,0,6] [8] [] t49565 = true := by
  decide +kernel
def t49564 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t49564_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,0,2,8,6] [] [] t49564 = true := by
  decide +kernel
def t49563 : CertTree := (.branch false t83647 [(3,t83648),(5,t83649),(8,t83650)])
theorem t49563_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,8,2,0,6] [] [] t49563 = true := by
  dsimp only [t49563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83647_ok,t83648_ok,t83649_ok,t83650_ok]
  decide +kernel
def t49562 : CertTree := (.conflictDup 1 3 4 6)
theorem t49562_ok : checkTreeNode 11 72 9 [1,4,7,0,3,8,0,2,0,6] [] [] t49562 = true := by
  decide +kernel
def t49561 : CertTree := (.conflictDup 1 3 3 5)
theorem t49561_ok : checkTreeNode 11 72 9 [1,4,7,8,3,0,0,2,0,6] [] [] t49561 = true := by
  decide +kernel
def t49560 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49560_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,0,2,0,6] [8] [] t49560 = true := by
  decide +kernel
def t49559 : CertTree := (.branch false t83642 [(2,t83643),(3,t83644),(5,t83645),(6,t83646)])
theorem t49559_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,0,2,6,7] [] [] t49559 = true := by
  dsimp only [t49559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83642_ok,t83643_ok,t83644_ok,t83645_ok,t83646_ok]
  decide +kernel
def t49558 : CertTree := (.branch false t83637 [(2,t83638),(3,t83639),(6,t83640),(9,t83641)])
theorem t49558_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,2,6,0] [] [] t49558 = true := by
  dsimp only [t49558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83637_ok,t83638_ok,t83639_ok,t83640_ok,t83641_ok]
  decide +kernel
def t49557 : CertTree := (.branch false t83632 [(2,t83633),(5,t83634),(6,t83635),(9,t83636)])
theorem t49557_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,2,6,0] [] [] t49557 = true := by
  dsimp only [t49557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83632_ok,t83633_ok,t83634_ok,t83635_ok,t83636_ok]
  decide +kernel
def t49556 : CertTree := (.branch false t83627 [(2,t83628),(3,t83629),(5,t83630),(8,t83631)])
theorem t49556_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,2,0,7] [] [] t49556 = true := by
  dsimp only [t49556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83627_ok,t83628_ok,t83629_ok,t83630_ok,t83631_ok]
  decide +kernel
def t49555 : CertTree := (.advance 4 6 t83626)
theorem t49555_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,0,2,8,7] [] [] t49555 = true := by
  dsimp only [t49555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83626_ok]
  decide +kernel
def t49554 : CertTree := (.dual 4 [(1,p 0xa94940d24318818c2)] [])
theorem t49554_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,8,2,0,7] [] [] t49554 = true := by
  decide +kernel
def t49553 : CertTree := (.dual 10000 [(556,p 0x54a4a0a94730939441c834618830c2),(277,p 0x54a4a0992730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t49553_ok : checkTreeNode 11 72 9 [1,4,0,8,3,6,0,2,0,7] [] [] t49553 = true := by
  decide +kernel
def t49552 : CertTree := (.advance 4 6 t83625)
theorem t49552_ok : checkTreeNode 11 72 9 [1,4,8,0,3,6,0,2,0,7] [] [] t49552 = true := by
  dsimp only [t49552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83625_ok]
  decide +kernel
def t49551 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49551_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,0,2,0,7] [8] [] t49551 = true := by
  decide +kernel
def t49550 : CertTree := (.advance 4 6 t83624)
theorem t49550_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,0,2,0,8] [] [] t49550 = true := by
  dsimp only [t49550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83624_ok]
  decide +kernel
def t49549 : CertTree := (.dual 9996 [(714,p 0xa94a48a520a94730a39478e41862083102),(715,p 0x2a5292),(3571,p 0x5294)] [])
theorem t49549_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,0,2,8,0] [] [] t49549 = true := by
  decide +kernel
def t49548 : CertTree := (.dual 30 [(1,p 0x555292814938a49878c41852082902),(2,p 0x2aa94940a49c68a41842082102),(2,p 0x1554a4a02908),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t49548_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,8,2,0,0] [] [] t49548 = true := by
  decide +kernel
def t49547 : CertTree := (.conflictDup 1 3 3 5)
theorem t49547_ok : checkTreeNode 11 72 9 [1,4,7,8,3,6,0,2,0,0] [] [] t49547 = true := by
  decide +kernel
def t49546 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839478c41852082902),(2,p 0x1554a4a0a90730739468a41842082102),(2,p 0xaaa52503c73982908),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t49546_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,0,2,0,0] [8] [] t49546 = true := by
  decide +kernel
def t49545 : CertTree := (.advance 3 5 t83623)
theorem t49545_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,0,2,8,7] [] [] t49545 = true := by
  dsimp only [t49545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83623_ok]
  decide +kernel
def t49544 : CertTree := (.dual 10000 [(556,p 0x54a4a0524e4c831441882c518828c2),(555,p 0x54a4a0524e44831439882c518828c2),(2778,p 0x4a52)] [])
theorem t49544_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,8,2,0,7] [] [] t49544 = true := by
  decide +kernel
def t49543 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2),(3636,p 0x4a52)] [])
theorem t49543_ok : checkTreeNode 11 72 9 [1,4,0,6,3,8,0,2,0,7] [] [] t49543 = true := by
  decide +kernel
def t49542 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t49542_ok : checkTreeNode 11 72 9 [1,4,8,6,3,0,0,2,0,7] [] [] t49542 = true := by
  decide +kernel
def t49541 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49541_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,0,2,0,7] [8] [] t49541 = true := by
  decide +kernel
def t49540 : CertTree := (.conflictDup 1 3 7 9)
theorem t49540_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,2,8,7] [] [] t49540 = true := by
  decide +kernel
def t49539 : CertTree := (.conflictDup 1 3 6 8)
theorem t49539_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,8,2,0,7] [] [] t49539 = true := by
  decide +kernel
def t49538 : CertTree := (.conflictDup 0 3 4 6)
theorem t49538_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,0,2,0,7] [] [] t49538 = true := by
  decide +kernel
def t49537 : CertTree := (.conflictDup 0 3 3 5)
theorem t49537_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,0,2,0,7] [] [] t49537 = true := by
  decide +kernel
def t49536 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49536_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,2,0,7] [8] [] t49536 = true := by
  decide +kernel
def t25232 : CertTree := (.branch false t49580 [(2,t49581),(3,t49582),(5,t49583),(6,t49584)])
theorem t25232_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,2,7,6] [] [] t25232 = true := by
  dsimp only [t25232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49580_ok,t49581_ok,t49582_ok,t49583_ok,t49584_ok]
  decide +kernel
def t25231 : CertTree := (.branch false t49575 [(2,t49576),(3,t49577),(5,t49578),(8,t49579)])
theorem t25231_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,7,2,0,6] [] [] t25231 = true := by
  dsimp only [t25231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49575_ok,t49576_ok,t49577_ok,t49578_ok,t49579_ok]
  decide +kernel
def t25230 : CertTree := (.branch false t49570 [(2,t49571),(3,t49572),(6,t49573),(8,t49574)])
theorem t25230_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,0,2,0,6] [] [] t25230 = true := by
  dsimp only [t25230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49570_ok,t49571_ok,t49572_ok,t49573_ok,t49574_ok]
  decide +kernel
def t25229 : CertTree := (.branch false t49565 [(2,t49566),(5,t49567),(6,t49568),(8,t49569)])
theorem t25229_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,0,2,0,6] [] [] t25229 = true := by
  dsimp only [t25229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49565_ok,t49566_ok,t49567_ok,t49568_ok,t49569_ok]
  decide +kernel
def t25228 : CertTree := (.branch false t49560 [(3,t49561),(5,t49562),(6,t49563),(8,t49564)])
theorem t25228_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,0,2,0,6] [] [] t25228 = true := by
  dsimp only [t25228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49560_ok,t49561_ok,t49562_ok,t49563_ok,t49564_ok]
  decide +kernel
def t25227 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t25227_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,2,0,6] [7] [] t25227 = true := by
  decide +kernel
def t25226 : CertTree := (.advance 7 9 t49559)
theorem t25226_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,2,6,7] [] [] t25226 = true := by
  dsimp only [t25226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49559_ok]
  decide +kernel
def t25225 : CertTree := (.dual 3333 [(204,p 0x15294914a40a51c992628f2c518828c2),(136,p 0x15294914a40a51c990628b2c518828c2),(68,p 0x15294914a40a51c88e628b24318818c2),(1701,p 0x5294)] [])
theorem t25225_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,7,2,6,0] [] [] t25225 = true := by
  decide +kernel
def t25224 : CertTree := (.advance 7 9 t49558)
theorem t25224_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,0,2,6,0] [] [] t25224 = true := by
  dsimp only [t25224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49558_ok]
  decide +kernel
def t25223 : CertTree := (.advance 7 9 t49557)
theorem t25223_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,0,2,6,0] [] [] t25223 = true := by
  dsimp only [t25223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49557_ok]
  decide +kernel
def t25222 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t25222_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,0,2,6,0] [] [] t25222 = true := by
  decide +kernel
def t25221 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t25221_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,2,6,0] [7] [] t25221 = true := by
  decide +kernel
def t25220 : CertTree := (.advance 6 8 t49556)
theorem t25220_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,2,0,7] [] [] t25220 = true := by
  dsimp only [t25220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49556_ok]
  decide +kernel
def t25219 : CertTree := (.dual 3333 [(204,p 0x15294914a40a51c992628f2c518828c2),(136,p 0x15294914a40a51c990628b2c518828c2),(68,p 0x15294914a40a51c88e628b24318818c2),(1701,p 0x5294)] [])
theorem t25219_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,2,7,0] [] [] t25219 = true := by
  decide +kernel
def t25218 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t25218_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,6,2,0,0] [] [] t25218 = true := by
  decide +kernel
def t25217 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(1,p 0xaa64a50)] [])
theorem t25217_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,6,2,0,0] [] [] t25217 = true := by
  decide +kernel
def t25216 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t25216_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,6,2,0,0] [] [] t25216 = true := by
  decide +kernel
def t25215 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t25215_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,2,0,0] [7] [] t25215 = true := by
  decide +kernel
def t25214 : CertTree := (.branch false t49551 [(2,t49552),(3,t49553),(6,t49554),(8,t49555)])
theorem t25214_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,2,0,7] [] [] t25214 = true := by
  dsimp only [t25214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49551_ok,t49552_ok,t49553_ok,t49554_ok,t49555_ok]
  decide +kernel
def t25213 : CertTree := (.conflictDup 4 6 7 9)
theorem t25213_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,2,7,0] [] [] t25213 = true := by
  decide +kernel
def t25212 : CertTree := (.conflictDup 4 6 6 8)
theorem t25212_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,7,2,0,0] [] [] t25212 = true := by
  decide +kernel
def t25211 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25211_ok : checkTreeNode 11 72 8 [1,4,0,7,3,6,0,2,0,0] [] [] t25211 = true := by
  decide +kernel
def t25210 : CertTree := (.branch false t49546 [(3,t49547),(6,t49548),(8,t49549),(9,t49550)])
theorem t25210_ok : checkTreeNode 11 72 8 [1,4,7,0,3,6,0,2,0,0] [] [] t25210 = true := by
  dsimp only [t25210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49546_ok,t49547_ok,t49548_ok,t49549_ok,t49550_ok]
  decide +kernel
def t25209 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t25209_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,2,0,0] [7] [] t25209 = true := by
  decide +kernel
def t25208 : CertTree := (.branch false t49541 [(2,t49542),(5,t49543),(6,t49544),(8,t49545)])
theorem t25208_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,2,0,7] [] [] t25208 = true := by
  dsimp only [t25208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49541_ok,t49542_ok,t49543_ok,t49544_ok,t49545_ok]
  decide +kernel
def t25207 : CertTree := (.conflictDup 3 5 7 9)
theorem t25207_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,2,7,0] [] [] t25207 = true := by
  decide +kernel
def t25206 : CertTree := (.conflictDup 3 5 6 8)
theorem t25206_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,7,2,0,0] [] [] t25206 = true := by
  decide +kernel
def t25205 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25205_ok : checkTreeNode 11 72 8 [1,4,0,6,3,7,0,2,0,0] [] [] t25205 = true := by
  decide +kernel
def t25204 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t25204_ok : checkTreeNode 11 72 8 [1,4,7,6,3,0,0,2,0,0] [] [] t25204 = true := by
  decide +kernel
def t25203 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t25203_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,2,0,0] [7] [] t25203 = true := by
  decide +kernel
def t25202 : CertTree := (.branch false t49536 [(3,t49537),(5,t49538),(6,t49539),(8,t49540)])
theorem t25202_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,2,0,7] [] [] t25202 = true := by
  dsimp only [t25202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49536_ok,t49537_ok,t49538_ok,t49539_ok,t49540_ok]
  decide +kernel
def t25201 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t25201_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,2,7,0] [] [] t25201 = true := by
  decide +kernel
def t25200 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t25200_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,7,2,0,0] [] [] t25200 = true := by
  decide +kernel
def t25199 : CertTree := (.conflictDup 1 3 4 6)
theorem t25199_ok : checkTreeNode 11 72 8 [1,4,6,0,3,7,0,2,0,0] [] [] t25199 = true := by
  decide +kernel
def t25198 : CertTree := (.conflictDup 1 3 3 5)
theorem t25198_ok : checkTreeNode 11 72 8 [1,4,6,7,3,0,0,2,0,0] [] [] t25198 = true := by
  decide +kernel
def t25197 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t25197_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,2,0,0] [7] [] t25197 = true := by
  decide +kernel
def t10178 : CertTree := (.branch false t25227 [(2,t25228),(3,t25229),(5,t25230),(6,t25231),(8,t25232)])
theorem t10178_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,2,0,6] [] [] t10178 = true := by
  dsimp only [t10178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25227_ok,t25228_ok,t25229_ok,t25230_ok,t25231_ok,t25232_ok]
  decide +kernel
def t10177 : CertTree := (.branch false t25221 [(2,t25222),(3,t25223),(5,t25224),(6,t25225),(9,t25226)])
theorem t10177_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,2,6,0] [] [] t10177 = true := by
  dsimp only [t10177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25221_ok,t25222_ok,t25223_ok,t25224_ok,t25225_ok,t25226_ok]
  decide +kernel
def t10176 : CertTree := (.branch false t25215 [(2,t25216),(3,t25217),(5,t25218),(8,t25219),(9,t25220)])
theorem t10176_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,6,2,0,0] [] [] t10176 = true := by
  dsimp only [t10176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25215_ok,t25216_ok,t25217_ok,t25218_ok,t25219_ok,t25220_ok]
  decide +kernel
def t10175 : CertTree := (.branch false t25209 [(2,t25210),(3,t25211),(6,t25212),(8,t25213),(9,t25214)])
theorem t10175_ok : checkTreeNode 11 72 7 [1,4,0,0,3,6,0,2,0,0] [] [] t10175 = true := by
  dsimp only [t10175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25209_ok,t25210_ok,t25211_ok,t25212_ok,t25213_ok,t25214_ok]
  decide +kernel
def t10174 : CertTree := (.branch false t25203 [(2,t25204),(5,t25205),(6,t25206),(8,t25207),(9,t25208)])
theorem t10174_ok : checkTreeNode 11 72 7 [1,4,0,6,3,0,0,2,0,0] [] [] t10174 = true := by
  dsimp only [t10174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25203_ok,t25204_ok,t25205_ok,t25206_ok,t25207_ok,t25208_ok]
  decide +kernel
def t10173 : CertTree := (.branch false t25197 [(3,t25198),(5,t25199),(6,t25200),(8,t25201),(9,t25202)])
theorem t10173_ok : checkTreeNode 11 72 7 [1,4,6,0,3,0,0,2,0,0] [] [] t10173 = true := by
  dsimp only [t10173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25197_ok,t25198_ok,t25199_ok,t25200_ok,t25201_ok,t25202_ok]
  decide +kernel
def t10172 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t10172_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,2,0,0] [6] [] t10172 = true := by
  decide +kernel
def t3176 : CertTree := (.branch false t10172 [(2,t10173),(3,t10174),(5,t10175),(6,t10176),(8,t10177),(9,t10178)])
theorem t3176_ok : checkTreeNode 11 72 6 [1,4,0,0,3,0,0,2,0,0] [] [] t3176 = true := by
  dsimp only [t3176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10172_ok,t10173_ok,t10174_ok,t10175_ok,t10176_ok,t10177_ok,t10178_ok]
  decide +kernel
def t694 : CertTree := (.advance 0 2 t3176)
theorem t694_ok : checkTreeNode 11 72 5 [1,4,0,0,3,0,0,2,0,0] [] [] t694 = true := by
  dsimp only [t694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3176_ok]
  decide +kernel
end Pure11L72
