import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228738 : CertTree := (.conflictDup 0 4 7 10)
theorem t228738_ok : checkTreeNode 11 72 17 [1,3,6,16,5,12,2,11,7,8] [] [] t228738 = true := by
  decide +kernel
def t228737 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228737_ok : checkTreeNode 11 72 17 [1,3,6,0,5,12,2,11,7,8] [16] [] t228737 = true := by
  decide +kernel
def t226281 : CertTree := (.branch false t228737 [(3,t228738)])
theorem t226281_ok : checkTreeNode 11 72 16 [1,3,6,0,5,12,2,11,7,8] [] [] t226281 = true := by
  dsimp only [t226281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228737_ok,t228738_ok]
  decide +kernel
def t221370 : CertTree := (.conflictDup 1 4 6 10)
theorem t221370_ok : checkTreeNode 11 72 15 [1,3,8,14,5,13,2,7,10,6] [] [] t221370 = true := by
  decide +kernel
def t221369 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221369_ok : checkTreeNode 11 72 15 [1,3,8,0,5,13,2,7,10,6] [14] [] t221369 = true := by
  decide +kernel
def t221368 : CertTree := (.advance 8 10 t226281)
theorem t221368_ok : checkTreeNode 11 72 15 [1,3,6,0,5,12,2,11,7,8] [] [] t221368 = true := by
  dsimp only [t221368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226281_ok]
  decide +kernel
def t210026 : CertTree := (.branch false t221369 [(3,t221370)])
theorem t210026_ok : checkTreeNode 11 72 14 [1,3,8,0,5,13,2,7,10,6] [] [] t210026 = true := by
  dsimp only [t210026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221369_ok,t221370_ok]
  decide +kernel
def t210025 : CertTree := (.conflictDup 0 4 6 10)
theorem t210025_ok : checkTreeNode 11 72 14 [1,3,8,13,5,0,2,7,10,6] [] [] t210025 = true := by
  decide +kernel
def t210024 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t210024_ok : checkTreeNode 11 72 14 [1,3,8,0,5,0,2,7,10,6] [13] [] t210024 = true := by
  decide +kernel
def t210023 : CertTree := (.advance 5 7 t221368)
theorem t210023_ok : checkTreeNode 11 72 14 [1,3,6,0,5,12,2,11,7,8] [] [] t210023 = true := by
  dsimp only [t210023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221368_ok]
  decide +kernel
def t188013 : CertTree := (.branch false t210024 [(3,t210025),(5,t210026)])
theorem t188013_ok : checkTreeNode 11 72 13 [1,3,8,0,5,0,2,7,10,6] [] [] t188013 = true := by
  dsimp only [t188013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210024_ok,t210025_ok,t210026_ok]
  decide +kernel
def t188012 : CertTree := (.conflictDup 4 7 7 9)
theorem t188012_ok : checkTreeNode 11 72 13 [1,3,6,0,5,12,2,11,8,7] [] [] t188012 = true := by
  decide +kernel
def t188011 : CertTree := (.conflictDup 1 5 7 10)
theorem t188011_ok : checkTreeNode 11 72 13 [1,3,6,12,5,0,2,11,8,7] [] [] t188011 = true := by
  decide +kernel
def t188010 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188010_ok : checkTreeNode 11 72 13 [1,3,6,0,5,0,2,11,8,7] [12] [] t188010 = true := by
  decide +kernel
def t188009 : CertTree := (.dual 10000 [(1667,p 0x122106),(6666,p 0x2108)] [])
theorem t188009_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,2,12,8,7] [] [] t188009 = true := by
  decide +kernel
def t188008 : CertTree := (.conflictDup 2 4 4 7)
theorem t188008_ok : checkTreeNode 11 72 13 [1,3,6,12,5,11,2,0,8,7] [] [] t188008 = true := by
  decide +kernel
def t188007 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t188007_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,2,0,8,7] [12] [] t188007 = true := by
  decide +kernel
def t188006 : CertTree := (.advance 6 8 t210023)
theorem t188006_ok : checkTreeNode 11 72 13 [1,3,6,0,5,12,2,11,7,8] [] [] t188006 = true := by
  dsimp only [t188006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210023_ok]
  decide +kernel
def t188005 : CertTree := (.conflictDup 1 5 7 10)
theorem t188005_ok : checkTreeNode 11 72 13 [1,3,6,12,5,0,2,11,7,8] [] [] t188005 = true := by
  decide +kernel
def t188004 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188004_ok : checkTreeNode 11 72 13 [1,3,6,0,5,0,2,11,7,8] [12] [] t188004 = true := by
  decide +kernel
def t188003 : CertTree := (.dual 10000 [(1667,p 0x122106),(6666,p 0x2108)] [])
theorem t188003_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,2,12,7,8] [] [] t188003 = true := by
  decide +kernel
def t188002 : CertTree := (.conflictDup 2 4 4 7)
theorem t188002_ok : checkTreeNode 11 72 13 [1,3,6,12,5,11,2,0,7,8] [] [] t188002 = true := by
  decide +kernel
def t188001 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t188001_ok : checkTreeNode 11 72 13 [1,3,6,0,5,11,2,0,7,8] [12] [] t188001 = true := by
  decide +kernel
def t157235 : CertTree := (.conflictDup 5 7 8 10)
theorem t157235_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,2,8,7,6] [] [] t157235 = true := by
  decide +kernel
def t157234 : CertTree := (.conflictDup 0 3 7 9)
theorem t157234_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,2,8,7,6] [] [] t157234 = true := by
  decide +kernel
def t157233 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157233_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,2,8,7,6] [11] [] t157233 = true := by
  decide +kernel
def t157232 : CertTree := (.conflictDup 4 6 8 10)
theorem t157232_ok : checkTreeNode 11 72 12 [1,3,0,8,5,11,2,7,10,6] [] [] t157232 = true := by
  decide +kernel
def t157231 : CertTree := (.conflictDup 0 4 7 10)
theorem t157231_ok : checkTreeNode 11 72 12 [1,3,11,8,5,0,2,7,10,6] [] [] t157231 = true := by
  decide +kernel
def t157230 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157230_ok : checkTreeNode 11 72 12 [1,3,0,8,5,0,2,7,10,6] [11] [] t157230 = true := by
  decide +kernel
def t157229 : CertTree := (.advance 0 3 t188013)
theorem t157229_ok : checkTreeNode 11 72 12 [1,3,8,0,5,0,2,7,10,6] [] [] t157229 = true := by
  dsimp only [t157229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188013_ok]
  decide +kernel
def t157228 : CertTree := (.conflictDup 3 6 7 10)
theorem t157228_ok : checkTreeNode 11 72 12 [1,3,0,7,5,11,2,8,9,6] [] [] t157228 = true := by
  decide +kernel
def t157227 : CertTree := (.conflictDup 0 3 8 10)
theorem t157227_ok : checkTreeNode 11 72 12 [1,3,11,7,5,0,2,8,9,6] [] [] t157227 = true := by
  decide +kernel
def t157226 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157226_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,2,8,9,6] [11] [] t157226 = true := by
  decide +kernel
def t157225 : CertTree := (.conflictDup 4 6 8 10)
theorem t157225_ok : checkTreeNode 11 72 12 [1,3,10,0,5,11,2,6,9,7] [] [] t157225 = true := by
  decide +kernel
def t157224 : CertTree := (.conflictDup 3 5 8 10)
theorem t157224_ok : checkTreeNode 11 72 12 [1,3,10,11,5,0,2,6,9,7] [] [] t157224 = true := by
  decide +kernel
def t157223 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t157223_ok : checkTreeNode 11 72 12 [1,3,10,0,5,0,2,6,9,7] [11] [] t157223 = true := by
  decide +kernel
def t157222 : CertTree := (.conflictDup 4 6 7 9)
theorem t157222_ok : checkTreeNode 11 72 12 [1,3,9,0,5,11,2,6,10,7] [] [] t157222 = true := by
  decide +kernel
def t157221 : CertTree := (.conflictDup 1 4 7 10)
theorem t157221_ok : checkTreeNode 11 72 12 [1,3,9,11,5,0,2,6,10,7] [] [] t157221 = true := by
  decide +kernel
def t157220 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t157220_ok : checkTreeNode 11 72 12 [1,3,9,0,5,0,2,6,10,7] [11] [] t157220 = true := by
  decide +kernel
def t157219 : CertTree := (.branch false t188010 [(3,t188011),(5,t188012)])
theorem t157219_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,2,11,8,7] [] [] t157219 = true := by
  dsimp only [t157219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188010_ok,t188011_ok,t188012_ok]
  decide +kernel
def t157218 : CertTree := (.branch false t188007 [(3,t188008),(7,t188009)])
theorem t157218_ok : checkTreeNode 11 72 12 [1,3,6,0,5,11,2,0,8,7] [] [] t157218 = true := by
  dsimp only [t157218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188007_ok,t188008_ok,t188009_ok]
  decide +kernel
def t157217 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t157217_ok : checkTreeNode 11 72 12 [1,3,6,11,5,0,2,0,8,7] [] [] t157217 = true := by
  decide +kernel
def t157216 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157216_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,2,0,8,7] [11] [] t157216 = true := by
  decide +kernel
def t157215 : CertTree := (.branch false t188004 [(3,t188005),(5,t188006)])
theorem t157215_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,2,11,7,8] [] [] t157215 = true := by
  dsimp only [t157215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188004_ok,t188005_ok,t188006_ok]
  decide +kernel
def t157214 : CertTree := (.branch false t188001 [(3,t188002),(7,t188003)])
theorem t157214_ok : checkTreeNode 11 72 12 [1,3,6,0,5,11,2,0,7,8] [] [] t157214 = true := by
  dsimp only [t157214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188001_ok,t188002_ok,t188003_ok]
  decide +kernel
def t157213 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t157213_ok : checkTreeNode 11 72 12 [1,3,6,11,5,0,2,0,7,8] [] [] t157213 = true := by
  decide +kernel
def t157212 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157212_ok : checkTreeNode 11 72 12 [1,3,6,0,5,0,2,0,7,8] [11] [] t157212 = true := by
  decide +kernel
def t120209 : CertTree := (.branch false t157233 [(2,t157234),(5,t157235)])
theorem t120209_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,2,8,7,6] [] [] t120209 = true := by
  dsimp only [t120209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157233_ok,t157234_ok,t157235_ok]
  decide +kernel
def t120208 : CertTree := (.conflictDup 2 4 7 9)
theorem t120208_ok : checkTreeNode 11 72 11 [1,3,8,9,5,0,2,10,7,6] [] [] t120208 = true := by
  decide +kernel
def t120207 : CertTree := (.conflictDup 0 3 5 7)
theorem t120207_ok : checkTreeNode 11 72 11 [1,3,8,9,5,10,2,0,7,6] [] [] t120207 = true := by
  decide +kernel
def t120206 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t120206_ok : checkTreeNode 11 72 11 [1,3,8,9,5,0,2,0,7,6] [10] [] t120206 = true := by
  decide +kernel
def t120205 : CertTree := (.conflictDup 4 6 7 9)
theorem t120205_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,2,7,8,6] [] [] t120205 = true := by
  decide +kernel
def t120204 : CertTree := (.conflictDup 3 5 7 9)
theorem t120204_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,2,7,8,6] [] [] t120204 = true := by
  decide +kernel
def t120203 : CertTree := (.conflictDup 0 3 8 10)
theorem t120203_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,2,7,8,6] [] [] t120203 = true := by
  decide +kernel
def t120202 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120202_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,2,7,8,6] [10] [] t120202 = true := by
  decide +kernel
def t120201 : CertTree := (.branch false t157230 [(2,t157231),(5,t157232)])
theorem t120201_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,2,7,10,6] [] [] t120201 = true := by
  dsimp only [t120201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157230_ok,t157231_ok,t157232_ok]
  decide +kernel
def t120200 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t120200_ok : checkTreeNode 11 72 11 [1,3,0,8,5,10,2,7,0,6] [] [] t120200 = true := by
  decide +kernel
def t120199 : CertTree := (.conflictDup 1 3 3 5)
theorem t120199_ok : checkTreeNode 11 72 11 [1,3,10,8,5,0,2,7,0,6] [] [] t120199 = true := by
  decide +kernel
def t120198 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120198_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,2,7,0,6] [10] [] t120198 = true := by
  decide +kernel
def t120197 : CertTree := (.advance 1 3 t157229)
theorem t120197_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,2,7,10,6] [] [] t120197 = true := by
  dsimp only [t120197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157229_ok]
  decide +kernel
def t120196 : CertTree := (.conflictDup 0 3 5 7)
theorem t120196_ok : checkTreeNode 11 72 11 [1,3,8,0,5,10,2,7,0,6] [] [] t120196 = true := by
  decide +kernel
def t120195 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120195_ok : checkTreeNode 11 72 11 [1,3,8,10,5,0,2,7,0,6] [] [] t120195 = true := by
  decide +kernel
def t120194 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120194_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,2,7,0,6] [10] [] t120194 = true := by
  decide +kernel
def t120193 : CertTree := (.conflictDup 4 7 7 9)
theorem t120193_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,2,9,8,6] [] [] t120193 = true := by
  decide +kernel
def t120192 : CertTree := (.conflictDup 0 3 8 10)
theorem t120192_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,2,9,8,6] [] [] t120192 = true := by
  decide +kernel
def t120191 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t120191_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,2,9,8,6] [10] [] t120191 = true := by
  decide +kernel
def t120190 : CertTree := (.branch false t157226 [(2,t157227),(5,t157228)])
theorem t120190_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,2,8,9,6] [] [] t120190 = true := by
  dsimp only [t120190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157226_ok,t157227_ok,t157228_ok]
  decide +kernel
def t120189 : CertTree := (.conflictDup 4 6 6 9)
theorem t120189_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,2,7,6,8] [] [] t120189 = true := by
  decide +kernel
def t120188 : CertTree := (.conflictDup 3 5 6 9)
theorem t120188_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,2,7,6,8] [] [] t120188 = true := by
  decide +kernel
def t120187 : CertTree := (.conflictDup 0 3 8 10)
theorem t120187_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,2,7,6,8] [] [] t120187 = true := by
  decide +kernel
def t120186 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120186_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,2,7,6,8] [10] [] t120186 = true := by
  decide +kernel
def t120185 : CertTree := (.conflictDup 4 6 7 9)
theorem t120185_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,2,6,9,7] [] [] t120185 = true := by
  decide +kernel
def t120184 : CertTree := (.conflictDup 3 5 7 9)
theorem t120184_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,2,6,9,7] [] [] t120184 = true := by
  decide +kernel
def t120183 : CertTree := (.branch false t157223 [(3,t157224),(5,t157225)])
theorem t120183_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,2,6,9,7] [] [] t120183 = true := by
  dsimp only [t120183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157223_ok,t157224_ok,t157225_ok]
  decide +kernel
def t120182 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120182_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,2,6,9,7] [10] [] t120182 = true := by
  decide +kernel
def t120181 : CertTree := (.branch false t157220 [(3,t157221),(5,t157222)])
theorem t120181_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,2,6,10,7] [] [] t120181 = true := by
  dsimp only [t120181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157220_ok,t157221_ok,t157222_ok]
  decide +kernel
def t120180 : CertTree := (.conflictDup 1 3 5 7)
theorem t120180_ok : checkTreeNode 11 72 11 [1,3,9,0,5,10,2,6,0,7] [] [] t120180 = true := by
  decide +kernel
def t120179 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120179_ok : checkTreeNode 11 72 11 [1,3,9,10,5,0,2,6,0,7] [] [] t120179 = true := by
  decide +kernel
def t120178 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120178_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,2,6,0,7] [10] [] t120178 = true := by
  decide +kernel
def t120177 : CertTree := (.branch false t157216 [(3,t157217),(5,t157218),(7,t157219)])
theorem t120177_ok : checkTreeNode 11 72 11 [1,3,6,0,5,0,2,0,8,7] [] [] t120177 = true := by
  dsimp only [t120177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157216_ok,t157217_ok,t157218_ok,t157219_ok]
  decide +kernel
def t120176 : CertTree := (.branch false t157212 [(3,t157213),(5,t157214),(7,t157215)])
theorem t120176_ok : checkTreeNode 11 72 11 [1,3,6,0,5,0,2,0,7,8] [] [] t120176 = true := by
  dsimp only [t120176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157212_ok,t157213_ok,t157214_ok,t157215_ok]
  decide +kernel
def t81700 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1218c6)] [])
theorem t81700_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,2,8,7,6] [] [] t81700 = true := by
  decide +kernel
def t81699 : CertTree := (.advance 6 8 t120209)
theorem t81699_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,2,8,7,6] [] [] t81699 = true := by
  dsimp only [t81699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120209_ok]
  decide +kernel
def t81698 : CertTree := (.conflictDup 0 3 8 10)
theorem t81698_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,2,8,7,6] [] [] t81698 = true := by
  decide +kernel
def t81697 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81697_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,2,8,7,6] [9] [] t81697 = true := by
  decide +kernel
def t81696 : CertTree := (.conflictDup 1 3 6 8)
theorem t81696_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,2,9,7,6] [] [] t81696 = true := by
  decide +kernel
def t81695 : CertTree := (.conflictDup 1 3 5 7)
theorem t81695_ok : checkTreeNode 11 72 10 [1,3,8,0,5,9,2,0,7,6] [] [] t81695 = true := by
  decide +kernel
def t81694 : CertTree := (.branch false t120206 [(5,t120207),(7,t120208)])
theorem t81694_ok : checkTreeNode 11 72 10 [1,3,8,9,5,0,2,0,7,6] [] [] t81694 = true := by
  dsimp only [t81694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120206_ok,t120207_ok,t120208_ok]
  decide +kernel
def t81693 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t81693_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,2,0,7,6] [9] [] t81693 = true := by
  decide +kernel
def t81692 : CertTree := (.branch false t120202 [(2,t120203),(3,t120204),(5,t120205)])
theorem t81692_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,2,7,8,6] [] [] t81692 = true := by
  dsimp only [t81692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120202_ok,t120203_ok,t120204_ok,t120205_ok]
  decide +kernel
def t81691 : CertTree := (.branch false t120198 [(2,t120199),(5,t120200),(8,t120201)])
theorem t81691_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,2,7,0,6] [] [] t81691 = true := by
  dsimp only [t81691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120198_ok,t120199_ok,t120200_ok,t120201_ok]
  decide +kernel
def t81690 : CertTree := (.branch false t120194 [(3,t120195),(5,t120196),(8,t120197)])
theorem t81690_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,2,7,0,6] [] [] t81690 = true := by
  dsimp only [t81690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120194_ok,t120195_ok,t120196_ok,t120197_ok]
  decide +kernel
def t81689 : CertTree := (.branch false t120191 [(2,t120192),(5,t120193)])
theorem t81689_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,2,9,8,6] [] [] t81689 = true := by
  dsimp only [t81689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120191_ok,t120192_ok,t120193_ok]
  decide +kernel
def t81688 : CertTree := (.conflictDup 4 6 8 10)
theorem t81688_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,2,0,8,6] [] [] t81688 = true := by
  decide +kernel
def t81687 : CertTree := (.conflictDup 1 3 3 5)
theorem t81687_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,2,0,8,6] [] [] t81687 = true := by
  decide +kernel
def t81686 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t81686_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,2,0,8,6] [9] [] t81686 = true := by
  decide +kernel
def t81685 : CertTree := (.advance 6 8 t120190)
theorem t81685_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,2,8,9,6] [] [] t81685 = true := by
  dsimp only [t81685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120190_ok]
  decide +kernel
def t81684 : CertTree := (.dual 13 [(1,p 0xa94940a49c4a4c2c418820c2),(1,p 0x54a4a0524e24418820c2)] [])
theorem t81684_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,2,8,0,6] [] [] t81684 = true := by
  decide +kernel
def t81683 : CertTree := (.conflictDup 1 3 3 5)
theorem t81683_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,2,8,0,6] [] [] t81683 = true := by
  decide +kernel
def t81682 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t81682_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,2,8,0,6] [9] [] t81682 = true := by
  decide +kernel
def t81681 : CertTree := (.conflictDup 4 7 8 10)
theorem t81681_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,2,0,9,6] [] [] t81681 = true := by
  decide +kernel
def t81680 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t81680_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,2,9,0,6] [] [] t81680 = true := by
  decide +kernel
def t81679 : CertTree := (.conflictDup 0 3 4 6)
theorem t81679_ok : checkTreeNode 11 72 10 [1,3,9,7,5,8,2,0,0,6] [] [] t81679 = true := by
  decide +kernel
def t81678 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t81678_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,2,0,0,6] [9] [] t81678 = true := by
  decide +kernel
def t81677 : CertTree := (.conflictDup 0 3 6 8)
theorem t81677_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,2,9,8,6] [] [] t81677 = true := by
  decide +kernel
def t81676 : CertTree := (.conflictDup 4 6 8 10)
theorem t81676_ok : checkTreeNode 11 72 10 [1,3,7,0,5,9,2,0,8,6] [] [] t81676 = true := by
  decide +kernel
def t81675 : CertTree := (.conflictDup 3 5 8 10)
theorem t81675_ok : checkTreeNode 11 72 10 [1,3,7,9,5,0,2,0,8,6] [] [] t81675 = true := by
  decide +kernel
def t81674 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t81674_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,2,0,8,6] [9] [] t81674 = true := by
  decide +kernel
def t81673 : CertTree := (.conflictDup 4 6 7 9)
theorem t81673_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,2,8,6,7] [] [] t81673 = true := by
  decide +kernel
def t81672 : CertTree := (.conflictDup 3 5 7 9)
theorem t81672_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,2,8,6,7] [] [] t81672 = true := by
  decide +kernel
def t81671 : CertTree := (.conflictDup 0 3 8 10)
theorem t81671_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,2,8,6,7] [] [] t81671 = true := by
  decide +kernel
def t81670 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81670_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,2,8,6,7] [9] [] t81670 = true := by
  decide +kernel
def t81669 : CertTree := (.conflictDup 1 3 6 8)
theorem t81669_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,2,9,6,7] [] [] t81669 = true := by
  decide +kernel
def t81668 : CertTree := (.conflictDup 1 3 5 7)
theorem t81668_ok : checkTreeNode 11 72 10 [1,3,8,0,5,9,2,0,6,7] [] [] t81668 = true := by
  decide +kernel
def t81667 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t81667_ok : checkTreeNode 11 72 10 [1,3,8,9,5,0,2,0,6,7] [] [] t81667 = true := by
  decide +kernel
def t81666 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t81666_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,2,0,6,7] [9] [] t81666 = true := by
  decide +kernel
def t81665 : CertTree := (.branch false t120186 [(2,t120187),(3,t120188),(5,t120189)])
theorem t81665_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,2,7,6,8] [] [] t81665 = true := by
  dsimp only [t81665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120186_ok,t120187_ok,t120188_ok,t120189_ok]
  decide +kernel
def t81664 : CertTree := (.conflictDup 0 3 6 8)
theorem t81664_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,2,9,6,8] [] [] t81664 = true := by
  decide +kernel
def t81663 : CertTree := (.conflictDup 4 6 8 10)
theorem t81663_ok : checkTreeNode 11 72 10 [1,3,7,0,5,9,2,0,6,8] [] [] t81663 = true := by
  decide +kernel
def t81662 : CertTree := (.conflictDup 3 5 8 10)
theorem t81662_ok : checkTreeNode 11 72 10 [1,3,7,9,5,0,2,0,6,8] [] [] t81662 = true := by
  decide +kernel
def t81661 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t81661_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,2,0,6,8] [9] [] t81661 = true := by
  decide +kernel
def t81660 : CertTree := (.branch false t120182 [(2,t120183),(3,t120184),(5,t120185)])
theorem t81660_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,2,6,9,7] [] [] t81660 = true := by
  dsimp only [t81660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120182_ok,t120183_ok,t120184_ok,t120185_ok]
  decide +kernel
def t81659 : CertTree := (.dual 9999 [(476,p 0x54a4a0524e292614929134618830c2),(476,p 0x15292812938d1c318818c2),(953,p 0xa92940b1c318818c2)] [])
theorem t81659_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,2,6,0,7] [] [] t81659 = true := by
  decide +kernel
def t81658 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2)] [])
theorem t81658_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,2,6,0,7] [] [] t81658 = true := by
  decide +kernel
def t81657 : CertTree := (.branch false t120178 [(3,t120179),(5,t120180),(8,t120181)])
theorem t81657_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,2,6,0,7] [] [] t81657 = true := by
  dsimp only [t81657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120178_ok,t120179_ok,t120180_ok,t120181_ok]
  decide +kernel
def t81656 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t81656_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,2,6,0,7] [9] [] t81656 = true := by
  decide +kernel
def t81655 : CertTree := (.advance 0 3 t120177)
theorem t81655_ok : checkTreeNode 11 72 10 [1,3,6,0,5,0,2,0,8,7] [] [] t81655 = true := by
  dsimp only [t81655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120177_ok]
  decide +kernel
def t81654 : CertTree := (.advance 0 3 t120176)
theorem t81654_ok : checkTreeNode 11 72 10 [1,3,6,0,5,0,2,0,7,8] [] [] t81654 = true := by
  dsimp only [t81654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120176_ok]
  decide +kernel
def t47835 : CertTree := (.branch false t81697 [(2,t81698),(3,t81699),(5,t81700)])
theorem t47835_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,8,7,6] [] [] t47835 = true := by
  dsimp only [t47835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81697_ok,t81698_ok,t81699_ok,t81700_ok]
  decide +kernel
def t47834 : CertTree := (.conflictDup 4 6 8 10)
theorem t47834_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,2,0,7,6] [] [] t47834 = true := by
  decide +kernel
def t47833 : CertTree := (.conflictDup 3 5 8 10)
theorem t47833_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,2,0,7,6] [] [] t47833 = true := by
  decide +kernel
def t47832 : CertTree := (.branch false t81693 [(3,t81694),(5,t81695),(7,t81696)])
theorem t47832_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,2,0,7,6] [] [] t47832 = true := by
  dsimp only [t47832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81693_ok,t81694_ok,t81695_ok,t81696_ok]
  decide +kernel
def t47831 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47831_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,0,7,6] [8] [] t47831 = true := by
  decide +kernel
def t47830 : CertTree := (.advance 6 8 t81692)
theorem t47830_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,7,8,6] [] [] t47830 = true := by
  dsimp only [t47830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81692_ok]
  decide +kernel
def t47829 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t47829_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,2,7,0,6] [] [] t47829 = true := by
  decide +kernel
def t47828 : CertTree := (.advance 6 8 t81691)
theorem t47828_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,2,7,0,6] [] [] t47828 = true := by
  dsimp only [t47828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81691_ok]
  decide +kernel
def t47827 : CertTree := (.advance 6 8 t81690)
theorem t47827_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,2,7,0,6] [] [] t47827 = true := by
  dsimp only [t47827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81690_ok]
  decide +kernel
def t47826 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t47826_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,7,0,6] [8] [] t47826 = true := by
  decide +kernel
def t47825 : CertTree := (.conflictDup 4 7 8 10)
theorem t47825_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,2,0,8,6] [] [] t47825 = true := by
  decide +kernel
def t47824 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t47824_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,2,8,0,6] [] [] t47824 = true := by
  decide +kernel
def t47823 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(666,p 0x9a2420e),(2667,p 0x4a52)] [])
theorem t47823_ok : checkTreeNode 11 72 9 [1,3,0,8,5,7,2,0,0,6] [] [] t47823 = true := by
  decide +kernel
def t47822 : CertTree := (.conflictDup 0 3 4 6)
theorem t47822_ok : checkTreeNode 11 72 9 [1,3,8,0,5,7,2,0,0,6] [] [] t47822 = true := by
  decide +kernel
def t47821 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t47821_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,2,0,0,6] [8] [] t47821 = true := by
  decide +kernel
def t47820 : CertTree := (.branch false t81686 [(2,t81687),(5,t81688),(7,t81689)])
theorem t47820_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,2,0,8,6] [] [] t47820 = true := by
  dsimp only [t47820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81686_ok,t81687_ok,t81688_ok,t81689_ok]
  decide +kernel
def t47819 : CertTree := (.branch false t81682 [(2,t81683),(5,t81684),(8,t81685)])
theorem t47819_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,2,8,0,6] [] [] t47819 = true := by
  dsimp only [t47819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81682_ok,t81683_ok,t81684_ok,t81685_ok]
  decide +kernel
def t47818 : CertTree := (.branch false t81678 [(2,t81679),(7,t81680),(8,t81681)])
theorem t47818_ok : checkTreeNode 11 72 9 [1,3,0,7,5,8,2,0,0,6] [] [] t47818 = true := by
  dsimp only [t47818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81678_ok,t81679_ok,t81680_ok,t81681_ok]
  decide +kernel
def t47817 : CertTree := (.conflictDup 0 3 3 5)
theorem t47817_ok : checkTreeNode 11 72 9 [1,3,8,7,5,0,2,0,0,6] [] [] t47817 = true := by
  decide +kernel
def t47816 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t47816_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,2,0,0,6] [8] [] t47816 = true := by
  decide +kernel
def t47815 : CertTree := (.branch false t81674 [(3,t81675),(5,t81676),(7,t81677)])
theorem t47815_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,2,0,8,6] [] [] t47815 = true := by
  dsimp only [t47815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81674_ok,t81675_ok,t81676_ok,t81677_ok]
  decide +kernel
def t47814 : CertTree := (.conflictDup 1 3 6 8)
theorem t47814_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,2,8,0,6] [] [] t47814 = true := by
  decide +kernel
def t47813 : CertTree := (.conflictDup 1 3 5 7)
theorem t47813_ok : checkTreeNode 11 72 9 [1,3,7,0,5,8,2,0,0,6] [] [] t47813 = true := by
  decide +kernel
def t47812 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t47812_ok : checkTreeNode 11 72 9 [1,3,7,8,5,0,2,0,0,6] [] [] t47812 = true := by
  decide +kernel
def t47811 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t47811_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,2,0,0,6] [8] [] t47811 = true := by
  decide +kernel
def t47810 : CertTree := (.branch false t81670 [(2,t81671),(3,t81672),(5,t81673)])
theorem t47810_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,8,6,7] [] [] t47810 = true := by
  dsimp only [t47810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81670_ok,t81671_ok,t81672_ok,t81673_ok]
  decide +kernel
def t47809 : CertTree := (.conflictDup 4 6 8 10)
theorem t47809_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,2,0,6,7] [] [] t47809 = true := by
  decide +kernel
def t47808 : CertTree := (.conflictDup 3 5 8 10)
theorem t47808_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,2,0,6,7] [] [] t47808 = true := by
  decide +kernel
def t47807 : CertTree := (.branch false t81666 [(3,t81667),(5,t81668),(7,t81669)])
theorem t47807_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,2,0,6,7] [] [] t47807 = true := by
  dsimp only [t47807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81666_ok,t81667_ok,t81668_ok,t81669_ok]
  decide +kernel
def t47806 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47806_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,0,6,7] [8] [] t47806 = true := by
  decide +kernel
def t47805 : CertTree := (.advance 6 8 t81665)
theorem t47805_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,7,6,8] [] [] t47805 = true := by
  dsimp only [t47805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81665_ok]
  decide +kernel
def t47804 : CertTree := (.conflictDup 4 6 7 9)
theorem t47804_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,2,7,6,0] [] [] t47804 = true := by
  decide +kernel
def t47803 : CertTree := (.conflictDup 3 5 7 9)
theorem t47803_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,2,7,6,0] [] [] t47803 = true := by
  decide +kernel
def t47802 : CertTree := (.dual 9997 [(247,p 0xa94a48a520528e4c831468a41852082902),(185,p 0xa94a48a520528e4c831458a41852082902),(617,p 0xa94a48a520528e4c831458a41842082102),(247,p 0xa94a48a520528e44831458a41842082102),(185,p 0xa94a48a520528e44731458a41842082102),(62,p 0x5294)] [])
theorem t47802_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,2,7,6,0] [] [] t47802 = true := by
  decide +kernel
def t47801 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t47801_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,7,6,0] [8] [] t47801 = true := by
  decide +kernel
def t47800 : CertTree := (.conflictDup 4 7 8 10)
theorem t47800_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,2,0,6,8] [] [] t47800 = true := by
  decide +kernel
def t47799 : CertTree := (.conflictDup 4 7 7 9)
theorem t47799_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,2,8,6,0] [] [] t47799 = true := by
  decide +kernel
def t47798 : CertTree := (.dual 10005 [(556,p 0xa94a495290714830a41442083c718838c2),(555,p 0x2a52924c941c420c1c318818c2)] [])
theorem t47798_ok : checkTreeNode 11 72 9 [1,3,0,8,5,7,2,0,6,0] [] [] t47798 = true := by
  decide +kernel
def t47797 : CertTree := (.conflictDup 0 3 4 6)
theorem t47797_ok : checkTreeNode 11 72 9 [1,3,8,0,5,7,2,0,6,0] [] [] t47797 = true := by
  decide +kernel
def t47796 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t47796_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,2,0,6,0] [8] [] t47796 = true := by
  decide +kernel
def t47795 : CertTree := (.branch false t81661 [(3,t81662),(5,t81663),(7,t81664)])
theorem t47795_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,2,0,6,8] [] [] t47795 = true := by
  dsimp only [t47795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81661_ok,t81662_ok,t81663_ok,t81664_ok]
  decide +kernel
def t47794 : CertTree := (.conflictDup 1 3 6 8)
theorem t47794_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,2,8,6,0] [] [] t47794 = true := by
  decide +kernel
def t47793 : CertTree := (.conflictDup 1 3 5 7)
theorem t47793_ok : checkTreeNode 11 72 9 [1,3,7,0,5,8,2,0,6,0] [] [] t47793 = true := by
  decide +kernel
def t47792 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c98e62873103986),(1153,p 0x1529492a4a0e4463143188),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t47792_ok : checkTreeNode 11 72 9 [1,3,7,8,5,0,2,0,6,0] [] [] t47792 = true := by
  decide +kernel
def t47791 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t47791_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,2,0,6,0] [8] [] t47791 = true := by
  decide +kernel
def t47790 : CertTree := (.branch false t81656 [(2,t81657),(3,t81658),(5,t81659),(8,t81660)])
theorem t47790_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,2,6,0,7] [] [] t47790 = true := by
  dsimp only [t47790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81656_ok,t81657_ok,t81658_ok,t81659_ok,t81660_ok]
  decide +kernel
def t47789 : CertTree := (.advance 1 3 t81655)
theorem t47789_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,2,0,8,7] [] [] t47789 = true := by
  dsimp only [t47789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81655_ok]
  decide +kernel
def t47788 : CertTree := (.conflictDup 0 3 6 8)
theorem t47788_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,2,8,0,7] [] [] t47788 = true := by
  decide +kernel
def t47787 : CertTree := (.conflictDup 0 3 5 7)
theorem t47787_ok : checkTreeNode 11 72 9 [1,3,6,0,5,8,2,0,0,7] [] [] t47787 = true := by
  decide +kernel
def t47786 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t47786_ok : checkTreeNode 11 72 9 [1,3,6,8,5,0,2,0,0,7] [] [] t47786 = true := by
  decide +kernel
def t47785 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t47785_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,2,0,0,7] [8] [] t47785 = true := by
  decide +kernel
def t47784 : CertTree := (.advance 1 3 t81654)
theorem t47784_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,2,0,7,8] [] [] t47784 = true := by
  dsimp only [t47784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81654_ok]
  decide +kernel
def t47783 : CertTree := (.conflictDup 0 3 6 8)
theorem t47783_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,2,8,7,0] [] [] t47783 = true := by
  decide +kernel
def t47782 : CertTree := (.conflictDup 0 3 5 7)
theorem t47782_ok : checkTreeNode 11 72 9 [1,3,6,0,5,8,2,0,7,0] [] [] t47782 = true := by
  decide +kernel
def t47781 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t47781_ok : checkTreeNode 11 72 9 [1,3,6,8,5,0,2,0,7,0] [] [] t47781 = true := by
  decide +kernel
def t47780 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t47780_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,2,0,7,0] [8] [] t47780 = true := by
  decide +kernel
def t24068 : CertTree := (.branch false t47831 [(2,t47832),(3,t47833),(5,t47834),(7,t47835)])
theorem t24068_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,0,7,6] [] [] t24068 = true := by
  dsimp only [t24068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47831_ok,t47832_ok,t47833_ok,t47834_ok,t47835_ok]
  decide +kernel
def t24067 : CertTree := (.branch false t47826 [(2,t47827),(3,t47828),(5,t47829),(8,t47830)])
theorem t24067_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,7,0,6] [] [] t24067 = true := by
  dsimp only [t24067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47826_ok,t47827_ok,t47828_ok,t47829_ok,t47830_ok]
  decide +kernel
def t24066 : CertTree := (.branch false t47821 [(2,t47822),(3,t47823),(7,t47824),(8,t47825)])
theorem t24066_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,2,0,0,6] [] [] t24066 = true := by
  dsimp only [t24066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47821_ok,t47822_ok,t47823_ok,t47824_ok,t47825_ok]
  decide +kernel
def t24065 : CertTree := (.branch false t47816 [(2,t47817),(5,t47818),(7,t47819),(8,t47820)])
theorem t24065_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,2,0,0,6] [] [] t24065 = true := by
  dsimp only [t24065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47816_ok,t47817_ok,t47818_ok,t47819_ok,t47820_ok]
  decide +kernel
def t24064 : CertTree := (.branch false t47811 [(3,t47812),(5,t47813),(7,t47814),(8,t47815)])
theorem t24064_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,2,0,0,6] [] [] t24064 = true := by
  dsimp only [t24064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47811_ok,t47812_ok,t47813_ok,t47814_ok,t47815_ok]
  decide +kernel
def t24063 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t24063_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,0,0,6] [7] [] t24063 = true := by
  decide +kernel
def t24062 : CertTree := (.branch false t47806 [(2,t47807),(3,t47808),(5,t47809),(7,t47810)])
theorem t24062_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,0,6,7] [] [] t24062 = true := by
  dsimp only [t24062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47806_ok,t47807_ok,t47808_ok,t47809_ok,t47810_ok]
  decide +kernel
def t24061 : CertTree := (.branch false t47801 [(2,t47802),(3,t47803),(5,t47804),(9,t47805)])
theorem t24061_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,7,6,0] [] [] t24061 = true := by
  dsimp only [t24061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47801_ok,t47802_ok,t47803_ok,t47804_ok,t47805_ok]
  decide +kernel
def t24060 : CertTree := (.branch false t47796 [(2,t47797),(3,t47798),(7,t47799),(9,t47800)])
theorem t24060_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,2,0,6,0] [] [] t24060 = true := by
  dsimp only [t24060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47796_ok,t47797_ok,t47798_ok,t47799_ok,t47800_ok]
  decide +kernel
def t24059 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t24059_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,2,0,6,0] [] [] t24059 = true := by
  decide +kernel
def t24058 : CertTree := (.branch false t47791 [(3,t47792),(5,t47793),(7,t47794),(9,t47795)])
theorem t24058_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,2,0,6,0] [] [] t24058 = true := by
  dsimp only [t24058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47791_ok,t47792_ok,t47793_ok,t47794_ok,t47795_ok]
  decide +kernel
def t24057 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t24057_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,0,6,0] [7] [] t24057 = true := by
  decide +kernel
def t24056 : CertTree := (.advance 6 8 t47790)
theorem t24056_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,6,0,7] [] [] t24056 = true := by
  dsimp only [t24056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47790_ok]
  decide +kernel
def t24055 : CertTree := (.dual 3333 [(204,p 0x15294914a40a51c992628f2c518828c2),(136,p 0x15294914a40a51c990628b2c518828c2),(68,p 0x15294914a40a51c88e628b24318818c2),(1701,p 0x5294)] [])
theorem t24055_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,6,7,0] [] [] t24055 = true := by
  decide +kernel
def t24054 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t24054_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,2,6,0,0] [] [] t24054 = true := by
  decide +kernel
def t24053 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e4c731439882c518820c2),(666,p 0x1554a4a0524e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t24053_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,2,6,0,0] [] [] t24053 = true := by
  decide +kernel
def t24052 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t24052_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,2,6,0,0] [] [] t24052 = true := by
  decide +kernel
def t24051 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24051_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,2,6,0,0] [7] [] t24051 = true := by
  decide +kernel
def t24050 : CertTree := (.branch false t47785 [(3,t47786),(5,t47787),(7,t47788),(8,t47789)])
theorem t24050_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,2,0,0,7] [] [] t24050 = true := by
  dsimp only [t24050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47785_ok,t47786_ok,t47787_ok,t47788_ok,t47789_ok]
  decide +kernel
def t24049 : CertTree := (.branch false t47780 [(3,t47781),(5,t47782),(7,t47783),(9,t47784)])
theorem t24049_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,2,0,7,0] [] [] t24049 = true := by
  dsimp only [t24049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47780_ok,t47781_ok,t47782_ok,t47783_ok,t47784_ok]
  decide +kernel
def t24048 : CertTree := (.conflictDup 1 3 6 8)
theorem t24048_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,2,7,0,0] [] [] t24048 = true := by
  decide +kernel
def t24047 : CertTree := (.conflictDup 1 3 5 7)
theorem t24047_ok : checkTreeNode 11 72 8 [1,3,6,0,5,7,2,0,0,0] [] [] t24047 = true := by
  decide +kernel
def t24046 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t24046_ok : checkTreeNode 11 72 8 [1,3,6,7,5,0,2,0,0,0] [] [] t24046 = true := by
  decide +kernel
def t24045 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24045_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,2,0,0,0] [7] [] t24045 = true := by
  decide +kernel
def t9488 : CertTree := (.branch false t24063 [(2,t24064),(3,t24065),(5,t24066),(7,t24067),(8,t24068)])
theorem t9488_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,2,0,0,6] [] [] t9488 = true := by
  dsimp only [t9488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24063_ok,t24064_ok,t24065_ok,t24066_ok,t24067_ok,t24068_ok]
  decide +kernel
def t9487 : CertTree := (.branch false t24057 [(2,t24058),(3,t24059),(5,t24060),(7,t24061),(9,t24062)])
theorem t9487_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,2,0,6,0] [] [] t9487 = true := by
  dsimp only [t9487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24057_ok,t24058_ok,t24059_ok,t24060_ok,t24061_ok,t24062_ok]
  decide +kernel
def t9486 : CertTree := (.branch false t24051 [(2,t24052),(3,t24053),(5,t24054),(8,t24055),(9,t24056)])
theorem t9486_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,2,6,0,0] [] [] t9486 = true := by
  dsimp only [t9486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24051_ok,t24052_ok,t24053_ok,t24054_ok,t24055_ok,t24056_ok]
  decide +kernel
def t9485 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t9485_ok : checkTreeNode 11 72 7 [1,3,0,0,5,6,2,0,0,0] [] [] t9485 = true := by
  decide +kernel
def t9484 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t9484_ok : checkTreeNode 11 72 7 [1,3,0,6,5,0,2,0,0,0] [] [] t9484 = true := by
  decide +kernel
def t9483 : CertTree := (.branch false t24045 [(3,t24046),(5,t24047),(7,t24048),(8,t24049),(9,t24050)])
theorem t9483_ok : checkTreeNode 11 72 7 [1,3,6,0,5,0,2,0,0,0] [] [] t9483 = true := by
  dsimp only [t9483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24045_ok,t24046_ok,t24047_ok,t24048_ok,t24049_ok,t24050_ok]
  decide +kernel
def t9482 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t9482_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,2,0,0,0] [6] [] t9482 = true := by
  decide +kernel
def t2902 : CertTree := (.branch false t9482 [(2,t9483),(3,t9484),(5,t9485),(7,t9486),(8,t9487),(9,t9488)])
theorem t2902_ok : checkTreeNode 11 72 6 [1,3,0,0,5,0,2,0,0,0] [] [] t2902 = true := by
  dsimp only [t2902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9482_ok,t9483_ok,t9484_ok,t9485_ok,t9486_ok,t9487_ok,t9488_ok]
  decide +kernel
end Pure11L72
