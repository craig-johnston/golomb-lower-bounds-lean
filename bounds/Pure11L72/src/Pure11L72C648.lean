import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220572 : CertTree := (.conflictDup 0 3 7 10)
theorem t220572_ok : checkTreeNode 11 72 15 [1,3,14,2,8,9,13,7,5,6] [] [] t220572 = true := by
  decide +kernel
def t220571 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220571_ok : checkTreeNode 11 72 15 [1,3,0,2,8,9,13,7,5,6] [14] [] t220571 = true := by
  decide +kernel
def t208284 : CertTree := (.conflictDup 1 4 7 9)
theorem t208284_ok : checkTreeNode 11 72 14 [1,3,13,2,6,9,10,11,7,5] [] [] t208284 = true := by
  decide +kernel
def t208283 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208283_ok : checkTreeNode 11 72 14 [1,3,0,2,6,9,10,11,7,5] [13] [] t208283 = true := by
  decide +kernel
def t208282 : CertTree := (.conflictDup 4 6 6 9)
theorem t208282_ok : checkTreeNode 11 72 14 [1,3,0,2,8,13,9,7,5,6] [] [] t208282 = true := by
  decide +kernel
def t208281 : CertTree := (.conflictDup 1 4 7 10)
theorem t208281_ok : checkTreeNode 11 72 14 [1,3,13,2,8,0,9,7,5,6] [] [] t208281 = true := by
  decide +kernel
def t208280 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208280_ok : checkTreeNode 11 72 14 [1,3,0,2,8,0,9,7,5,6] [13] [] t208280 = true := by
  decide +kernel
def t208279 : CertTree := (.branch false t220571 [(2,t220572)])
theorem t208279_ok : checkTreeNode 11 72 14 [1,3,0,2,8,9,13,7,5,6] [] [] t208279 = true := by
  dsimp only [t208279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220571_ok,t220572_ok]
  decide +kernel
def t208278 : CertTree := (.conflictDup 1 4 7 10)
theorem t208278_ok : checkTreeNode 11 72 14 [1,3,13,2,8,9,0,7,5,6] [] [] t208278 = true := by
  decide +kernel
def t208277 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t208277_ok : checkTreeNode 11 72 14 [1,3,0,2,8,9,0,7,5,6] [13] [] t208277 = true := by
  decide +kernel
def t208276 : CertTree := (.conflictDup 1 5 6 9)
theorem t208276_ok : checkTreeNode 11 72 14 [1,3,13,2,8,7,12,9,5,6] [] [] t208276 = true := by
  decide +kernel
def t208275 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208275_ok : checkTreeNode 11 72 14 [1,3,0,2,8,7,12,9,5,6] [13] [] t208275 = true := by
  decide +kernel
def t185059 : CertTree := (.branch false t208283 [(2,t208284)])
theorem t185059_ok : checkTreeNode 11 72 13 [1,3,0,2,6,9,10,11,7,5] [] [] t185059 = true := by
  dsimp only [t185059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208283_ok,t208284_ok]
  decide +kernel
def t185058 : CertTree := (.branch false t208280 [(2,t208281),(5,t208282)])
theorem t185058_ok : checkTreeNode 11 72 13 [1,3,0,2,8,0,9,7,5,6] [] [] t185058 = true := by
  dsimp only [t185058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208280_ok,t208281_ok,t208282_ok]
  decide +kernel
def t185057 : CertTree := (.branch false t208277 [(2,t208278),(6,t208279)])
theorem t185057_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,0,7,5,6] [] [] t185057 = true := by
  dsimp only [t185057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208277_ok,t208278_ok,t208279_ok]
  decide +kernel
def t185056 : CertTree := (.conflictDup 4 6 7 10)
theorem t185056_ok : checkTreeNode 11 72 13 [1,3,0,2,8,12,7,9,5,6] [] [] t185056 = true := by
  decide +kernel
def t185055 : CertTree := (.conflictDup 2 4 7 9)
theorem t185055_ok : checkTreeNode 11 72 13 [1,3,12,2,8,0,7,9,5,6] [] [] t185055 = true := by
  decide +kernel
def t185054 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185054_ok : checkTreeNode 11 72 13 [1,3,0,2,8,0,7,9,5,6] [12] [] t185054 = true := by
  decide +kernel
def t185053 : CertTree := (.conflictDup 4 6 7 9)
theorem t185053_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,7,12,5,6] [] [] t185053 = true := by
  decide +kernel
def t185052 : CertTree := (.conflictDup 0 3 5 7)
theorem t185052_ok : checkTreeNode 11 72 13 [1,3,12,2,8,9,7,0,5,6] [] [] t185052 = true := by
  decide +kernel
def t185051 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185051_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,7,0,5,6] [12] [] t185051 = true := by
  decide +kernel
def t185050 : CertTree := (.branch false t208275 [(2,t208276)])
theorem t185050_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,12,9,5,6] [] [] t185050 = true := by
  dsimp only [t185050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208275_ok,t208276_ok]
  decide +kernel
def t185049 : CertTree := (.conflictDup 2 4 7 9)
theorem t185049_ok : checkTreeNode 11 72 13 [1,3,12,2,8,7,0,9,5,6] [] [] t185049 = true := by
  decide +kernel
def t185048 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t185048_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,0,9,5,6] [12] [] t185048 = true := by
  decide +kernel
def t185047 : CertTree := (.conflictDup 3 6 7 9)
theorem t185047_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,9,12,5,6] [] [] t185047 = true := by
  decide +kernel
def t185046 : CertTree := (.conflictDup 0 3 5 7)
theorem t185046_ok : checkTreeNode 11 72 13 [1,3,12,2,8,7,9,0,5,6] [] [] t185046 = true := by
  decide +kernel
def t185045 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185045_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,9,0,5,6] [12] [] t185045 = true := by
  decide +kernel
def t185044 : CertTree := (.conflictDup 4 6 7 10)
theorem t185044_ok : checkTreeNode 11 72 13 [1,3,0,2,7,12,10,8,5,6] [] [] t185044 = true := by
  decide +kernel
def t185043 : CertTree := (.conflictDup 0 4 6 8)
theorem t185043_ok : checkTreeNode 11 72 13 [1,3,12,2,7,0,10,8,5,6] [] [] t185043 = true := by
  decide +kernel
def t185042 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185042_ok : checkTreeNode 11 72 13 [1,3,0,2,7,0,10,8,5,6] [12] [] t185042 = true := by
  decide +kernel
def t185041 : CertTree := (.conflictDup 3 6 7 10)
theorem t185041_ok : checkTreeNode 11 72 13 [1,3,0,2,7,12,8,10,5,6] [] [] t185041 = true := by
  decide +kernel
def t185040 : CertTree := (.conflictDup 2 5 7 10)
theorem t185040_ok : checkTreeNode 11 72 13 [1,3,12,2,7,0,8,10,5,6] [] [] t185040 = true := by
  decide +kernel
def t185039 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185039_ok : checkTreeNode 11 72 13 [1,3,0,2,7,0,8,10,5,6] [12] [] t185039 = true := by
  decide +kernel
def t185038 : CertTree := (.conflictDup 4 6 7 9)
theorem t185038_ok : checkTreeNode 11 72 13 [1,3,0,2,7,10,8,12,5,6] [] [] t185038 = true := by
  decide +kernel
def t185037 : CertTree := (.conflictDup 0 4 5 7)
theorem t185037_ok : checkTreeNode 11 72 13 [1,3,12,2,7,10,8,0,5,6] [] [] t185037 = true := by
  decide +kernel
def t185036 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185036_ok : checkTreeNode 11 72 13 [1,3,0,2,7,10,8,0,5,6] [12] [] t185036 = true := by
  decide +kernel
def t185035 : CertTree := (.conflictDup 3 6 7 9)
theorem t185035_ok : checkTreeNode 11 72 13 [1,3,0,2,7,8,10,12,5,6] [] [] t185035 = true := by
  decide +kernel
def t185034 : CertTree := (.conflictDup 0 4 5 7)
theorem t185034_ok : checkTreeNode 11 72 13 [1,3,12,2,7,8,10,0,5,6] [] [] t185034 = true := by
  decide +kernel
def t185033 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185033_ok : checkTreeNode 11 72 13 [1,3,0,2,7,8,10,0,5,6] [12] [] t185033 = true := by
  decide +kernel
def t153189 : CertTree := (.conflictDup 4 7 7 10)
theorem t153189_ok : checkTreeNode 11 72 12 [1,3,0,2,8,6,9,11,7,5] [] [] t153189 = true := by
  decide +kernel
def t153188 : CertTree := (.conflictDup 0 3 5 7)
theorem t153188_ok : checkTreeNode 11 72 12 [1,3,11,2,8,6,9,0,7,5] [] [] t153188 = true := by
  decide +kernel
def t153187 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153187_ok : checkTreeNode 11 72 12 [1,3,0,2,8,6,9,0,7,5] [11] [] t153187 = true := by
  decide +kernel
def t153186 : CertTree := (.conflictDup 1 3 8 10)
theorem t153186_ok : checkTreeNode 11 72 12 [1,3,11,2,10,6,7,8,9,5] [] [] t153186 = true := by
  decide +kernel
def t153185 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t153185_ok : checkTreeNode 11 72 12 [1,3,0,2,10,6,7,8,9,5] [11] [] t153185 = true := by
  decide +kernel
def t153184 : CertTree := (.conflictDup 5 7 8 10)
theorem t153184_ok : checkTreeNode 11 72 12 [1,3,0,2,7,6,10,8,11,5] [] [] t153184 = true := by
  decide +kernel
def t153183 : CertTree := (.conflictDup 0 5 5 8)
theorem t153183_ok : checkTreeNode 11 72 12 [1,3,11,2,7,6,10,8,0,5] [] [] t153183 = true := by
  decide +kernel
def t153182 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153182_ok : checkTreeNode 11 72 12 [1,3,0,2,7,6,10,8,0,5] [11] [] t153182 = true := by
  decide +kernel
def t153181 : CertTree := (.conflictDup 4 7 7 9)
theorem t153181_ok : checkTreeNode 11 72 12 [1,3,0,2,7,6,8,10,11,5] [] [] t153181 = true := by
  decide +kernel
def t153180 : CertTree := (.conflictDup 0 5 5 8)
theorem t153180_ok : checkTreeNode 11 72 12 [1,3,11,2,7,6,8,10,0,5] [] [] t153180 = true := by
  decide +kernel
def t153179 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153179_ok : checkTreeNode 11 72 12 [1,3,0,2,7,6,8,10,0,5] [11] [] t153179 = true := by
  decide +kernel
def t153178 : CertTree := (.conflictDup 5 7 7 10)
theorem t153178_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,10,9,7,5] [] [] t153178 = true := by
  decide +kernel
def t153177 : CertTree := (.conflictDup 1 4 7 9)
theorem t153177_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,10,9,7,5] [] [] t153177 = true := by
  decide +kernel
def t153176 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153176_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,10,9,7,5] [11] [] t153176 = true := by
  decide +kernel
def t153175 : CertTree := (.conflictDup 4 6 7 9)
theorem t153175_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,9,10,7,5] [] [] t153175 = true := by
  decide +kernel
def t153174 : CertTree := (.conflictDup 1 5 7 10)
theorem t153174_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,9,10,7,5] [] [] t153174 = true := by
  decide +kernel
def t153173 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153173_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,9,10,7,5] [11] [] t153173 = true := by
  decide +kernel
def t153172 : CertTree := (.conflictDup 3 6 7 9)
theorem t153172_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,9,11,7,5] [] [] t153172 = true := by
  decide +kernel
def t153171 : CertTree := (.conflictDup 2 5 5 7)
theorem t153171_ok : checkTreeNode 11 72 12 [1,3,11,2,6,10,9,0,7,5] [] [] t153171 = true := by
  decide +kernel
def t153170 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153170_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,9,0,7,5] [11] [] t153170 = true := by
  decide +kernel
def t153169 : CertTree := (.advance 8 10 t185059)
theorem t153169_ok : checkTreeNode 11 72 12 [1,3,0,2,6,9,10,11,7,5] [] [] t153169 = true := by
  dsimp only [t153169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185059_ok]
  decide +kernel
def t153168 : CertTree := (.conflictDup 2 5 5 7)
theorem t153168_ok : checkTreeNode 11 72 12 [1,3,11,2,6,9,10,0,7,5] [] [] t153168 = true := by
  decide +kernel
def t153167 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153167_ok : checkTreeNode 11 72 12 [1,3,0,2,6,9,10,0,7,5] [11] [] t153167 = true := by
  decide +kernel
def t153166 : CertTree := (.conflictDup 5 7 7 10)
theorem t153166_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,10,7,9,5] [] [] t153166 = true := by
  decide +kernel
def t153165 : CertTree := (.conflictDup 1 3 8 10)
theorem t153165_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,10,7,9,5] [] [] t153165 = true := by
  decide +kernel
def t153164 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153164_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,10,7,9,5] [11] [] t153164 = true := by
  decide +kernel
def t153163 : CertTree := (.conflictDup 4 6 7 9)
theorem t153163_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,9,7,10,5] [] [] t153163 = true := by
  decide +kernel
def t153162 : CertTree := (.conflictDup 0 3 8 10)
theorem t153162_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,9,7,10,5] [] [] t153162 = true := by
  decide +kernel
def t153161 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153161_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,9,7,10,5] [11] [] t153161 = true := by
  decide +kernel
def t153160 : CertTree := (.conflictDup 4 7 7 10)
theorem t153160_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,7,10,9,5] [] [] t153160 = true := by
  decide +kernel
def t153159 : CertTree := (.conflictDup 1 3 8 10)
theorem t153159_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,7,10,9,5] [] [] t153159 = true := by
  decide +kernel
def t153158 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153158_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,7,10,9,5] [11] [] t153158 = true := by
  decide +kernel
def t153157 : CertTree := (.conflictDup 3 7 7 10)
theorem t153157_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,7,11,9,5] [] [] t153157 = true := by
  decide +kernel
def t153156 : CertTree := (.conflictDup 1 3 8 10)
theorem t153156_ok : checkTreeNode 11 72 12 [1,3,11,2,6,10,7,0,9,5] [] [] t153156 = true := by
  decide +kernel
def t153155 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153155_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,7,0,9,5] [11] [] t153155 = true := by
  decide +kernel
def t153154 : CertTree := (.conflictDup 4 7 7 10)
theorem t153154_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,7,9,10,5] [] [] t153154 = true := by
  decide +kernel
def t153153 : CertTree := (.conflictDup 0 3 8 10)
theorem t153153_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,7,9,10,5] [] [] t153153 = true := by
  decide +kernel
def t153152 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153152_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,7,9,10,5] [11] [] t153152 = true := by
  decide +kernel
def t153151 : CertTree := (.conflictDup 4 7 7 10)
theorem t153151_ok : checkTreeNode 11 72 12 [1,3,0,2,6,7,11,10,9,5] [] [] t153151 = true := by
  decide +kernel
def t153150 : CertTree := (.conflictDup 1 3 8 10)
theorem t153150_ok : checkTreeNode 11 72 12 [1,3,11,2,6,7,0,10,9,5] [] [] t153150 = true := by
  decide +kernel
def t153149 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153149_ok : checkTreeNode 11 72 12 [1,3,0,2,6,7,0,10,9,5] [11] [] t153149 = true := by
  decide +kernel
def t153148 : CertTree := (.conflictDup 3 7 7 10)
theorem t153148_ok : checkTreeNode 11 72 12 [1,3,0,2,6,7,10,11,9,5] [] [] t153148 = true := by
  decide +kernel
def t153147 : CertTree := (.conflictDup 1 3 8 10)
theorem t153147_ok : checkTreeNode 11 72 12 [1,3,11,2,6,7,10,0,9,5] [] [] t153147 = true := by
  decide +kernel
def t153146 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153146_ok : checkTreeNode 11 72 12 [1,3,0,2,6,7,10,0,9,5] [11] [] t153146 = true := by
  decide +kernel
def t153145 : CertTree := (.advance 7 9 t185058)
theorem t153145_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,9,7,5,6] [] [] t153145 = true := by
  dsimp only [t153145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185058_ok]
  decide +kernel
def t153144 : CertTree := (.advance 7 9 t185057)
theorem t153144_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,0,7,5,6] [] [] t153144 = true := by
  dsimp only [t153144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185057_ok]
  decide +kernel
def t153143 : CertTree := (.branch false t185054 [(2,t185055),(5,t185056)])
theorem t153143_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,7,9,5,6] [] [] t153143 = true := by
  dsimp only [t153143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185054_ok,t185055_ok,t185056_ok]
  decide +kernel
def t153142 : CertTree := (.branch false t185051 [(2,t185052),(7,t185053)])
theorem t153142_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,7,0,5,6] [] [] t153142 = true := by
  dsimp only [t153142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185051_ok,t185052_ok,t185053_ok]
  decide +kernel
def t153141 : CertTree := (.branch false t185048 [(2,t185049),(6,t185050)])
theorem t153141_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,0,9,5,6] [] [] t153141 = true := by
  dsimp only [t153141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185048_ok,t185049_ok,t185050_ok]
  decide +kernel
def t153140 : CertTree := (.branch false t185045 [(2,t185046),(7,t185047)])
theorem t153140_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,9,0,5,6] [] [] t153140 = true := by
  dsimp only [t153140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185045_ok,t185046_ok,t185047_ok]
  decide +kernel
def t153139 : CertTree := (.branch false t185042 [(2,t185043),(5,t185044)])
theorem t153139_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,10,8,5,6] [] [] t153139 = true := by
  dsimp only [t153139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185042_ok,t185043_ok,t185044_ok]
  decide +kernel
def t153138 : CertTree := (.branch false t185039 [(2,t185040),(5,t185041)])
theorem t153138_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,8,10,5,6] [] [] t153138 = true := by
  dsimp only [t153138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185039_ok,t185040_ok,t185041_ok]
  decide +kernel
def t153137 : CertTree := (.branch false t185036 [(2,t185037),(7,t185038)])
theorem t153137_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,8,0,5,6] [] [] t153137 = true := by
  dsimp only [t153137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185036_ok,t185037_ok,t185038_ok]
  decide +kernel
def t153136 : CertTree := (.branch false t185033 [(2,t185034),(7,t185035)])
theorem t153136_ok : checkTreeNode 11 72 12 [1,3,0,2,7,8,10,0,5,6] [] [] t153136 = true := by
  dsimp only [t153136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185033_ok,t185034_ok,t185035_ok]
  decide +kernel
def t115282 : CertTree := (.conflictDup 3 5 8 10)
theorem t115282_ok : checkTreeNode 11 72 11 [1,3,0,2,10,6,8,9,7,5] [] [] t115282 = true := by
  decide +kernel
def t115281 : CertTree := (.conflictDup 2 4 8 10)
theorem t115281_ok : checkTreeNode 11 72 11 [1,3,10,2,0,6,8,9,7,5] [] [] t115281 = true := by
  decide +kernel
def t115280 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x294a)] [])
theorem t115280_ok : checkTreeNode 11 72 11 [1,3,0,2,0,6,8,9,7,5] [10] [] t115280 = true := by
  decide +kernel
def t115279 : CertTree := (.conflictDup 3 6 7 9)
theorem t115279_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,8,10,7,5] [] [] t115279 = true := by
  decide +kernel
def t115278 : CertTree := (.conflictDup 2 4 8 10)
theorem t115278_ok : checkTreeNode 11 72 11 [1,3,10,2,9,6,8,0,7,5] [] [] t115278 = true := by
  decide +kernel
def t115277 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t115277_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,8,0,7,5] [10] [] t115277 = true := by
  decide +kernel
def t115276 : CertTree := (.branch false t153187 [(2,t153188),(7,t153189)])
theorem t115276_ok : checkTreeNode 11 72 11 [1,3,0,2,8,6,9,0,7,5] [] [] t115276 = true := by
  dsimp only [t115276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153187_ok,t153188_ok,t153189_ok]
  decide +kernel
def t115275 : CertTree := (.branch false t153185 [(2,t153186)])
theorem t115275_ok : checkTreeNode 11 72 11 [1,3,0,2,10,6,7,8,9,5] [] [] t115275 = true := by
  dsimp only [t115275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153185_ok,t153186_ok]
  decide +kernel
def t115274 : CertTree := (.conflictDup 0 3 8 10)
theorem t115274_ok : checkTreeNode 11 72 11 [1,3,10,2,0,6,7,8,9,5] [] [] t115274 = true := by
  decide +kernel
def t115273 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115273_ok : checkTreeNode 11 72 11 [1,3,0,2,0,6,7,8,9,5] [10] [] t115273 = true := by
  decide +kernel
def t115272 : CertTree := (.conflictDup 3 6 8 10)
theorem t115272_ok : checkTreeNode 11 72 11 [1,3,0,2,7,6,0,8,10,5] [] [] t115272 = true := by
  decide +kernel
def t115271 : CertTree := (.branch false t153182 [(2,t153183),(8,t153184)])
theorem t115271_ok : checkTreeNode 11 72 11 [1,3,0,2,7,6,10,8,0,5] [] [] t115271 = true := by
  dsimp only [t115271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153182_ok,t153183_ok,t153184_ok]
  decide +kernel
def t115270 : CertTree := (.conflictDup 1 3 4 6)
theorem t115270_ok : checkTreeNode 11 72 11 [1,3,10,2,7,6,0,8,0,5] [] [] t115270 = true := by
  decide +kernel
def t115269 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115269_ok : checkTreeNode 11 72 11 [1,3,0,2,7,6,0,8,0,5] [10] [] t115269 = true := by
  decide +kernel
def t115268 : CertTree := (.conflictDup 3 6 8 10)
theorem t115268_ok : checkTreeNode 11 72 11 [1,3,0,2,7,6,8,0,10,5] [] [] t115268 = true := by
  decide +kernel
def t115267 : CertTree := (.branch false t153179 [(2,t153180),(8,t153181)])
theorem t115267_ok : checkTreeNode 11 72 11 [1,3,0,2,7,6,8,10,0,5] [] [] t115267 = true := by
  dsimp only [t115267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153179_ok,t153180_ok,t153181_ok]
  decide +kernel
def t115266 : CertTree := (.conflictDup 0 3 5 7)
theorem t115266_ok : checkTreeNode 11 72 11 [1,3,10,2,7,6,8,0,0,5] [] [] t115266 = true := by
  decide +kernel
def t115265 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t115265_ok : checkTreeNode 11 72 11 [1,3,0,2,7,6,8,0,0,5] [10] [] t115265 = true := by
  decide +kernel
def t115264 : CertTree := (.branch false t153176 [(2,t153177),(5,t153178)])
theorem t115264_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,10,9,7,5] [] [] t115264 = true := by
  dsimp only [t115264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153176_ok,t153177_ok,t153178_ok]
  decide +kernel
def t115263 : CertTree := (.conflictDup 4 6 7 9)
theorem t115263_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,0,9,7,5] [] [] t115263 = true := by
  decide +kernel
def t115262 : CertTree := (.conflictDup 2 4 8 10)
theorem t115262_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,0,9,7,5] [] [] t115262 = true := by
  decide +kernel
def t115261 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t115261_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,0,9,7,5] [10] [] t115261 = true := by
  decide +kernel
def t115260 : CertTree := (.branch false t153173 [(2,t153174),(5,t153175)])
theorem t115260_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,9,10,7,5] [] [] t115260 = true := by
  dsimp only [t115260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153173_ok,t153174_ok,t153175_ok]
  decide +kernel
def t115259 : CertTree := (.branch false t153170 [(2,t153171),(7,t153172)])
theorem t115259_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,9,0,7,5] [] [] t115259 = true := by
  dsimp only [t115259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153170_ok,t153171_ok,t153172_ok]
  decide +kernel
def t115258 : CertTree := (.conflictDup 2 4 8 10)
theorem t115258_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,9,0,7,5] [] [] t115258 = true := by
  decide +kernel
def t115257 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115257_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,9,0,7,5] [10] [] t115257 = true := by
  decide +kernel
def t115256 : CertTree := (.conflictDup 3 6 7 9)
theorem t115256_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,0,10,7,5] [] [] t115256 = true := by
  decide +kernel
def t115255 : CertTree := (.branch false t153167 [(2,t153168),(7,t153169)])
theorem t115255_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,10,0,7,5] [] [] t115255 = true := by
  dsimp only [t115255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153167_ok,t153168_ok,t153169_ok]
  decide +kernel
def t115254 : CertTree := (.conflictDup 2 4 8 10)
theorem t115254_ok : checkTreeNode 11 72 11 [1,3,10,2,6,9,0,0,7,5] [] [] t115254 = true := by
  decide +kernel
def t115253 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t115253_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,0,0,7,5] [10] [] t115253 = true := by
  decide +kernel
def t115252 : CertTree := (.branch false t153164 [(2,t153165),(5,t153166)])
theorem t115252_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,10,7,9,5] [] [] t115252 = true := by
  dsimp only [t115252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153164_ok,t153165_ok,t153166_ok]
  decide +kernel
def t115251 : CertTree := (.conflictDup 4 6 7 9)
theorem t115251_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,0,7,9,5] [] [] t115251 = true := by
  decide +kernel
def t115250 : CertTree := (.conflictDup 0 3 8 10)
theorem t115250_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,0,7,9,5] [] [] t115250 = true := by
  decide +kernel
def t115249 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t115249_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,0,7,9,5] [10] [] t115249 = true := by
  decide +kernel
def t115248 : CertTree := (.branch false t153161 [(2,t153162),(5,t153163)])
theorem t115248_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,9,7,10,5] [] [] t115248 = true := by
  dsimp only [t115248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153161_ok,t153162_ok,t153163_ok]
  decide +kernel
def t115247 : CertTree := (.conflictDup 4 6 6 8)
theorem t115247_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,9,7,0,5] [] [] t115247 = true := by
  decide +kernel
def t115246 : CertTree := (.conflictDup 0 4 6 8)
theorem t115246_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,9,7,0,5] [] [] t115246 = true := by
  decide +kernel
def t115245 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115245_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,9,7,0,5] [10] [] t115245 = true := by
  decide +kernel
def t115244 : CertTree := (.conflictDup 4 6 8 10)
theorem t115244_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,0,7,10,5] [] [] t115244 = true := by
  decide +kernel
def t115243 : CertTree := (.conflictDup 3 6 6 8)
theorem t115243_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,10,7,0,5] [] [] t115243 = true := by
  decide +kernel
def t115242 : CertTree := (.conflictDup 1 4 4 6)
theorem t115242_ok : checkTreeNode 11 72 11 [1,3,10,2,6,9,0,7,0,5] [] [] t115242 = true := by
  decide +kernel
def t115241 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115241_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,0,7,0,5] [10] [] t115241 = true := by
  decide +kernel
def t115240 : CertTree := (.branch false t153158 [(2,t153159),(5,t153160)])
theorem t115240_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,7,10,9,5] [] [] t115240 = true := by
  dsimp only [t115240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153158_ok,t153159_ok,t153160_ok]
  decide +kernel
def t115239 : CertTree := (.branch false t153155 [(2,t153156),(7,t153157)])
theorem t115239_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,7,0,9,5] [] [] t115239 = true := by
  dsimp only [t115239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153155_ok,t153156_ok,t153157_ok]
  decide +kernel
def t115238 : CertTree := (.conflictDup 0 3 8 10)
theorem t115238_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,7,0,9,5] [] [] t115238 = true := by
  decide +kernel
def t115237 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115237_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,7,0,9,5] [10] [] t115237 = true := by
  decide +kernel
def t115236 : CertTree := (.branch false t153152 [(2,t153153),(5,t153154)])
theorem t115236_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,7,9,10,5] [] [] t115236 = true := by
  dsimp only [t115236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153152_ok,t153153_ok,t153154_ok]
  decide +kernel
def t115235 : CertTree := (.conflictDup 4 6 6 8)
theorem t115235_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,7,9,0,5] [] [] t115235 = true := by
  decide +kernel
def t115234 : CertTree := (.conflictDup 0 4 6 8)
theorem t115234_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,7,9,0,5] [] [] t115234 = true := by
  decide +kernel
def t115233 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115233_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,7,9,0,5] [10] [] t115233 = true := by
  decide +kernel
def t115232 : CertTree := (.conflictDup 4 6 8 10)
theorem t115232_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,7,0,10,5] [] [] t115232 = true := by
  decide +kernel
def t115231 : CertTree := (.conflictDup 3 6 6 8)
theorem t115231_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,7,10,0,5] [] [] t115231 = true := by
  decide +kernel
def t115230 : CertTree := (.conflictDup 0 4 5 7)
theorem t115230_ok : checkTreeNode 11 72 11 [1,3,10,2,6,9,7,0,0,5] [] [] t115230 = true := by
  decide +kernel
def t115229 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t115229_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,7,0,0,5] [10] [] t115229 = true := by
  decide +kernel
def t115228 : CertTree := (.branch false t153149 [(2,t153150),(6,t153151)])
theorem t115228_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,0,10,9,5] [] [] t115228 = true := by
  dsimp only [t115228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153149_ok,t153150_ok,t153151_ok]
  decide +kernel
def t115227 : CertTree := (.branch false t153146 [(2,t153147),(7,t153148)])
theorem t115227_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,10,0,9,5] [] [] t115227 = true := by
  dsimp only [t115227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153146_ok,t153147_ok,t153148_ok]
  decide +kernel
def t115226 : CertTree := (.conflictDup 0 3 8 10)
theorem t115226_ok : checkTreeNode 11 72 11 [1,3,10,2,6,7,0,0,9,5] [] [] t115226 = true := by
  decide +kernel
def t115225 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115225_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,0,0,9,5] [10] [] t115225 = true := by
  decide +kernel
def t115224 : CertTree := (.conflictDup 3 6 8 10)
theorem t115224_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,0,9,10,5] [] [] t115224 = true := by
  decide +kernel
def t115223 : CertTree := (.dual 12 [(1,p 0xa94940a49c4a4c34618830c2)] [])
theorem t115223_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,10,9,0,5] [] [] t115223 = true := by
  decide +kernel
def t115222 : CertTree := (.conflictDup 1 3 4 6)
theorem t115222_ok : checkTreeNode 11 72 11 [1,3,10,2,6,7,0,9,0,5] [] [] t115222 = true := by
  decide +kernel
def t115221 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115221_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,0,9,0,5] [10] [] t115221 = true := by
  decide +kernel
def t115220 : CertTree := (.conflictDup 3 6 8 10)
theorem t115220_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,9,0,10,5] [] [] t115220 = true := by
  decide +kernel
def t115219 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e34618830c2),(5000,p 0x4a52)] [])
theorem t115219_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,9,10,0,5] [] [] t115219 = true := by
  decide +kernel
def t115218 : CertTree := (.conflictDup 0 4 5 7)
theorem t115218_ok : checkTreeNode 11 72 11 [1,3,10,2,6,7,9,0,0,5] [] [] t115218 = true := by
  decide +kernel
def t115217 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t115217_ok : checkTreeNode 11 72 11 [1,3,0,2,6,7,9,0,0,5] [10] [] t115217 = true := by
  decide +kernel
def t115216 : CertTree := (.conflictDup 3 5 7 9)
theorem t115216_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,8,7,5,6] [] [] t115216 = true := by
  decide +kernel
def t115215 : CertTree := (.conflictDup 2 4 7 9)
theorem t115215_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,8,7,5,6] [] [] t115215 = true := by
  decide +kernel
def t115214 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115214_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,8,7,5,6] [10] [] t115214 = true := by
  decide +kernel
def t115213 : CertTree := (.conflictDup 4 6 7 10)
theorem t115213_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,9,7,5,6] [] [] t115213 = true := by
  decide +kernel
def t115212 : CertTree := (.conflictDup 2 4 7 9)
theorem t115212_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,9,7,5,6] [] [] t115212 = true := by
  decide +kernel
def t115211 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115211_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,9,7,5,6] [10] [] t115211 = true := by
  decide +kernel
def t115210 : CertTree := (.advance 8 10 t153145)
theorem t115210_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,9,7,5,6] [] [] t115210 = true := by
  dsimp only [t115210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153145_ok]
  decide +kernel
def t115209 : CertTree := (.advance 8 10 t153144)
theorem t115209_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,0,7,5,6] [] [] t115209 = true := by
  dsimp only [t115209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153144_ok]
  decide +kernel
def t115208 : CertTree := (.conflictDup 4 6 7 10)
theorem t115208_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,7,8,5,6] [] [] t115208 = true := by
  decide +kernel
def t115207 : CertTree := (.conflictDup 1 3 7 9)
theorem t115207_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,7,8,5,6] [] [] t115207 = true := by
  decide +kernel
def t115206 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115206_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,7,8,5,6] [10] [] t115206 = true := by
  decide +kernel
def t115205 : CertTree := (.conflictDup 3 6 7 10)
theorem t115205_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,7,9,5,6] [] [] t115205 = true := by
  decide +kernel
def t115204 : CertTree := (.conflictDup 0 3 7 9)
theorem t115204_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,7,9,5,6] [] [] t115204 = true := by
  decide +kernel
def t115203 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115203_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,7,9,5,6] [10] [] t115203 = true := by
  decide +kernel
def t115202 : CertTree := (.advance 8 10 t153143)
theorem t115202_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,7,9,5,6] [] [] t115202 = true := by
  dsimp only [t115202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153143_ok]
  decide +kernel
def t115201 : CertTree := (.advance 8 10 t153142)
theorem t115201_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,7,0,5,6] [] [] t115201 = true := by
  dsimp only [t115201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153142_ok]
  decide +kernel
def t115200 : CertTree := (.conflictDup 3 6 7 10)
theorem t115200_ok : checkTreeNode 11 72 11 [1,3,0,2,10,7,9,8,5,6] [] [] t115200 = true := by
  decide +kernel
def t115199 : CertTree := (.conflictDup 1 3 7 9)
theorem t115199_ok : checkTreeNode 11 72 11 [1,3,10,2,0,7,9,8,5,6] [] [] t115199 = true := by
  decide +kernel
def t115198 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115198_ok : checkTreeNode 11 72 11 [1,3,0,2,0,7,9,8,5,6] [10] [] t115198 = true := by
  decide +kernel
def t115197 : CertTree := (.conflictDup 4 6 6 8)
theorem t115197_ok : checkTreeNode 11 72 11 [1,3,0,2,10,7,8,9,5,6] [] [] t115197 = true := by
  decide +kernel
def t115196 : CertTree := (.conflictDup 0 3 7 9)
theorem t115196_ok : checkTreeNode 11 72 11 [1,3,10,2,0,7,8,9,5,6] [] [] t115196 = true := by
  decide +kernel
def t115195 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115195_ok : checkTreeNode 11 72 11 [1,3,0,2,0,7,8,9,5,6] [10] [] t115195 = true := by
  decide +kernel
def t115194 : CertTree := (.advance 8 10 t153141)
theorem t115194_ok : checkTreeNode 11 72 11 [1,3,0,2,8,7,0,9,5,6] [] [] t115194 = true := by
  dsimp only [t115194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153141_ok]
  decide +kernel
def t115193 : CertTree := (.advance 8 10 t153140)
theorem t115193_ok : checkTreeNode 11 72 11 [1,3,0,2,8,7,9,0,5,6] [] [] t115193 = true := by
  dsimp only [t115193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153140_ok]
  decide +kernel
def t115192 : CertTree := (.advance 8 10 t153139)
theorem t115192_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,10,8,5,6] [] [] t115192 = true := by
  dsimp only [t115192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153139_ok]
  decide +kernel
def t115191 : CertTree := (.conflictDup 3 6 7 10)
theorem t115191_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,0,8,5,6] [] [] t115191 = true := by
  decide +kernel
def t115190 : CertTree := (.conflictDup 2 5 7 10)
theorem t115190_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,0,8,5,6] [] [] t115190 = true := by
  decide +kernel
def t115189 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115189_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,0,8,5,6] [10] [] t115189 = true := by
  decide +kernel
def t115188 : CertTree := (.advance 8 10 t153138)
theorem t115188_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,10,5,6] [] [] t115188 = true := by
  dsimp only [t115188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153138_ok]
  decide +kernel
def t115187 : CertTree := (.advance 8 10 t153137)
theorem t115187_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,8,0,5,6] [] [] t115187 = true := by
  dsimp only [t115187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153137_ok]
  decide +kernel
def t115186 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t115186_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,8,0,5,6] [] [] t115186 = true := by
  decide +kernel
def t115185 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115185_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,0,5,6] [10] [] t115185 = true := by
  decide +kernel
def t115184 : CertTree := (.conflictDup 4 6 7 9)
theorem t115184_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,10,5,6] [] [] t115184 = true := by
  decide +kernel
def t115183 : CertTree := (.advance 8 10 t153136)
theorem t115183_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,10,0,5,6] [] [] t115183 = true := by
  dsimp only [t115183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153136_ok]
  decide +kernel
def t115182 : CertTree := (.conflictDup 1 4 4 6)
theorem t115182_ok : checkTreeNode 11 72 11 [1,3,10,2,7,8,0,0,5,6] [] [] t115182 = true := by
  decide +kernel
def t115181 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115181_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,0,5,6] [10] [] t115181 = true := by
  decide +kernel
def t76695 : CertTree := (.conflictDup 5 7 7 9)
theorem t76695_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,9,8,7,5] [] [] t76695 = true := by
  decide +kernel
def t76694 : CertTree := (.conflictDup 4 6 7 9)
theorem t76694_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,0,8,7,5] [] [] t76694 = true := by
  decide +kernel
def t76693 : CertTree := (.conflictDup 1 3 8 10)
theorem t76693_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,0,8,7,5] [] [] t76693 = true := by
  decide +kernel
def t76692 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76692_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,0,8,7,5] [9] [] t76692 = true := by
  decide +kernel
def t76691 : CertTree := (.branch false t115280 [(2,t115281),(4,t115282)])
theorem t76691_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,9,7,5] [] [] t76691 = true := by
  dsimp only [t76691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115280_ok,t115281_ok,t115282_ok]
  decide +kernel
def t76690 : CertTree := (.branch false t115277 [(2,t115278),(7,t115279)])
theorem t76690_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,8,0,7,5] [] [] t76690 = true := by
  dsimp only [t76690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115277_ok,t115278_ok,t115279_ok]
  decide +kernel
def t76689 : CertTree := (.conflictDup 1 3 8 10)
theorem t76689_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,8,0,7,5] [] [] t76689 = true := by
  decide +kernel
def t76688 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t76688_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,0,7,5] [9] [] t76688 = true := by
  decide +kernel
def t76687 : CertTree := (.conflictDup 3 6 7 9)
theorem t76687_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,9,7,5] [] [] t76687 = true := by
  decide +kernel
def t76686 : CertTree := (.advance 3 5 t115276)
theorem t76686_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,9,0,7,5] [] [] t76686 = true := by
  dsimp only [t76686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115276_ok]
  decide +kernel
def t76685 : CertTree := (.conflictDup 1 3 8 10)
theorem t76685_ok : checkTreeNode 11 72 10 [1,3,9,2,8,6,0,0,7,5] [] [] t76685 = true := by
  decide +kernel
def t76684 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t76684_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,0,7,5] [9] [] t76684 = true := by
  decide +kernel
def t76683 : CertTree := (.conflictDup 5 7 7 9)
theorem t76683_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,9,7,8,5] [] [] t76683 = true := by
  decide +kernel
def t76682 : CertTree := (.conflictDup 4 6 7 9)
theorem t76682_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,0,7,8,5] [] [] t76682 = true := by
  decide +kernel
def t76681 : CertTree := (.conflictDup 0 3 8 10)
theorem t76681_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,0,7,8,5] [] [] t76681 = true := by
  decide +kernel
def t76680 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76680_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,0,7,8,5] [9] [] t76680 = true := by
  decide +kernel
def t76679 : CertTree := (.conflictDup 5 7 8 10)
theorem t76679_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,7,9,5] [] [] t76679 = true := by
  decide +kernel
def t76678 : CertTree := (.conflictDup 4 6 6 8)
theorem t76678_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,8,7,0,5] [] [] t76678 = true := by
  decide +kernel
def t76677 : CertTree := (.conflictDup 0 4 6 8)
theorem t76677_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,8,7,0,5] [] [] t76677 = true := by
  decide +kernel
def t76676 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76676_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,7,0,5] [9] [] t76676 = true := by
  decide +kernel
def t76675 : CertTree := (.conflictDup 4 6 8 10)
theorem t76675_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,7,9,5] [] [] t76675 = true := by
  decide +kernel
def t76674 : CertTree := (.conflictDup 3 6 6 8)
theorem t76674_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,9,7,0,5] [] [] t76674 = true := by
  decide +kernel
def t76673 : CertTree := (.conflictDup 1 4 4 6)
theorem t76673_ok : checkTreeNode 11 72 10 [1,3,9,2,8,6,0,7,0,5] [] [] t76673 = true := by
  decide +kernel
def t76672 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t76672_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,7,0,5] [9] [] t76672 = true := by
  decide +kernel
def t76671 : CertTree := (.branch false t115273 [(2,t115274),(4,t115275)])
theorem t76671_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,7,8,9,5] [] [] t76671 = true := by
  dsimp only [t76671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115273_ok,t115274_ok,t115275_ok]
  decide +kernel
def t76670 : CertTree := (.conflictDup 4 6 6 8)
theorem t76670_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,7,8,0,5] [] [] t76670 = true := by
  decide +kernel
def t76669 : CertTree := (.conflictDup 0 4 6 8)
theorem t76669_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,7,8,0,5] [] [] t76669 = true := by
  decide +kernel
def t76668 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76668_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,7,8,0,5] [9] [] t76668 = true := by
  decide +kernel
def t76667 : CertTree := (.conflictDup 4 6 8 10)
theorem t76667_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,7,0,9,5] [] [] t76667 = true := by
  decide +kernel
def t76666 : CertTree := (.conflictDup 3 6 6 8)
theorem t76666_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,7,9,0,5] [] [] t76666 = true := by
  decide +kernel
def t76665 : CertTree := (.conflictDup 0 3 5 7)
theorem t76665_ok : checkTreeNode 11 72 10 [1,3,9,2,8,6,7,0,0,5] [] [] t76665 = true := by
  decide +kernel
def t76664 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t76664_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,7,0,0,5] [9] [] t76664 = true := by
  decide +kernel
def t76663 : CertTree := (.branch false t115269 [(2,t115270),(6,t115271),(8,t115272)])
theorem t76663_ok : checkTreeNode 11 72 10 [1,3,0,2,7,6,0,8,0,5] [] [] t76663 = true := by
  dsimp only [t76663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115269_ok,t115270_ok,t115271_ok,t115272_ok]
  decide +kernel
def t76662 : CertTree := (.branch false t115265 [(2,t115266),(7,t115267),(8,t115268)])
theorem t76662_ok : checkTreeNode 11 72 10 [1,3,0,2,7,6,8,0,0,5] [] [] t76662 = true := by
  dsimp only [t76662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115265_ok,t115266_ok,t115267_ok,t115268_ok]
  decide +kernel
def t76661 : CertTree := (.branch false t115261 [(2,t115262),(5,t115263),(6,t115264)])
theorem t76661_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,9,7,5] [] [] t76661 = true := by
  dsimp only [t76661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115261_ok,t115262_ok,t115263_ok,t115264_ok]
  decide +kernel
def t76660 : CertTree := (.branch false t115257 [(2,t115258),(5,t115259),(7,t115260)])
theorem t76660_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,9,0,7,5] [] [] t76660 = true := by
  dsimp only [t76660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115257_ok,t115258_ok,t115259_ok,t115260_ok]
  decide +kernel
def t76659 : CertTree := (.branch false t115253 [(2,t115254),(6,t115255),(7,t115256)])
theorem t76659_ok : checkTreeNode 11 72 10 [1,3,0,2,6,9,0,0,7,5] [] [] t76659 = true := by
  dsimp only [t76659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115253_ok,t115254_ok,t115255_ok,t115256_ok]
  decide +kernel
def t76658 : CertTree := (.conflictDup 1 3 8 10)
theorem t76658_ok : checkTreeNode 11 72 10 [1,3,9,2,6,0,0,0,7,5] [] [] t76658 = true := by
  decide +kernel
def t76657 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t76657_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,0,7,5] [9] [] t76657 = true := by
  decide +kernel
def t76656 : CertTree := (.branch false t115249 [(2,t115250),(5,t115251),(6,t115252)])
theorem t76656_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,7,9,5] [] [] t76656 = true := by
  dsimp only [t76656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115249_ok,t115250_ok,t115251_ok,t115252_ok]
  decide +kernel
def t76655 : CertTree := (.branch false t115245 [(2,t115246),(5,t115247),(8,t115248)])
theorem t76655_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,9,7,0,5] [] [] t76655 = true := by
  dsimp only [t76655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115245_ok,t115246_ok,t115247_ok,t115248_ok]
  decide +kernel
def t76654 : CertTree := (.branch false t115241 [(2,t115242),(6,t115243),(8,t115244)])
theorem t76654_ok : checkTreeNode 11 72 10 [1,3,0,2,6,9,0,7,0,5] [] [] t76654 = true := by
  dsimp only [t76654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115241_ok,t115242_ok,t115243_ok,t115244_ok]
  decide +kernel
def t76653 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t76653_ok : checkTreeNode 11 72 10 [1,3,9,2,6,0,0,7,0,5] [] [] t76653 = true := by
  decide +kernel
def t76652 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t76652_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,7,0,5] [9] [] t76652 = true := by
  decide +kernel
def t76651 : CertTree := (.branch false t115237 [(2,t115238),(5,t115239),(7,t115240)])
theorem t76651_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,7,0,9,5] [] [] t76651 = true := by
  dsimp only [t76651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115237_ok,t115238_ok,t115239_ok,t115240_ok]
  decide +kernel
def t76650 : CertTree := (.branch false t115233 [(2,t115234),(5,t115235),(8,t115236)])
theorem t76650_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,7,9,0,5] [] [] t76650 = true := by
  dsimp only [t76650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115233_ok,t115234_ok,t115235_ok,t115236_ok]
  decide +kernel
def t76649 : CertTree := (.branch false t115229 [(2,t115230),(7,t115231),(8,t115232)])
theorem t76649_ok : checkTreeNode 11 72 10 [1,3,0,2,6,9,7,0,0,5] [] [] t76649 = true := by
  dsimp only [t76649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115229_ok,t115230_ok,t115231_ok,t115232_ok]
  decide +kernel
def t76648 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t76648_ok : checkTreeNode 11 72 10 [1,3,9,2,6,0,7,0,0,5] [] [] t76648 = true := by
  decide +kernel
def t76647 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t76647_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,7,0,0,5] [9] [] t76647 = true := by
  decide +kernel
def t76646 : CertTree := (.branch false t115225 [(2,t115226),(6,t115227),(7,t115228)])
theorem t76646_ok : checkTreeNode 11 72 10 [1,3,0,2,6,7,0,0,9,5] [] [] t76646 = true := by
  dsimp only [t76646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115225_ok,t115226_ok,t115227_ok,t115228_ok]
  decide +kernel
def t76645 : CertTree := (.branch false t115221 [(2,t115222),(6,t115223),(8,t115224)])
theorem t76645_ok : checkTreeNode 11 72 10 [1,3,0,2,6,7,0,9,0,5] [] [] t76645 = true := by
  dsimp only [t76645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115221_ok,t115222_ok,t115223_ok,t115224_ok]
  decide +kernel
def t76644 : CertTree := (.branch false t115217 [(2,t115218),(7,t115219),(8,t115220)])
theorem t76644_ok : checkTreeNode 11 72 10 [1,3,0,2,6,7,9,0,0,5] [] [] t76644 = true := by
  dsimp only [t76644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115217_ok,t115218_ok,t115219_ok,t115220_ok]
  decide +kernel
def t76643 : CertTree := (.conflictDup 0 3 4 6)
theorem t76643_ok : checkTreeNode 11 72 10 [1,3,9,2,6,7,0,0,0,5] [] [] t76643 = true := by
  decide +kernel
def t76642 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t76642_ok : checkTreeNode 11 72 10 [1,3,0,2,6,7,0,0,0,5] [9] [] t76642 = true := by
  decide +kernel
def t76641 : CertTree := (.branch false t115214 [(2,t115215),(4,t115216)])
theorem t76641_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,8,7,5,6] [] [] t76641 = true := by
  dsimp only [t76641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115214_ok,t115215_ok,t115216_ok]
  decide +kernel
def t76640 : CertTree := (.conflictDup 3 5 8 10)
theorem t76640_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,8,7,5,6] [] [] t76640 = true := by
  decide +kernel
def t76639 : CertTree := (.conflictDup 2 4 8 10)
theorem t76639_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,8,7,5,6] [] [] t76639 = true := by
  decide +kernel
def t76638 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76638_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,8,7,5,6] [9] [] t76638 = true := by
  decide +kernel
def t76637 : CertTree := (.branch false t115211 [(2,t115212),(4,t115213)])
theorem t76637_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,9,7,5,6] [] [] t76637 = true := by
  dsimp only [t76637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115211_ok,t115212_ok,t115213_ok]
  decide +kernel
def t76636 : CertTree := (.conflictDup 3 5 8 10)
theorem t76636_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,0,7,5,6] [] [] t76636 = true := by
  decide +kernel
def t76635 : CertTree := (.conflictDup 2 4 8 10)
theorem t76635_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,0,7,5,6] [] [] t76635 = true := by
  decide +kernel
def t76634 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76634_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,0,7,5,6] [9] [] t76634 = true := by
  decide +kernel
def t76633 : CertTree := (.advance 3 5 t115210)
theorem t76633_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,9,7,5,6] [] [] t76633 = true := by
  dsimp only [t76633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115210_ok]
  decide +kernel
def t76632 : CertTree := (.advance 3 5 t115209)
theorem t76632_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,0,7,5,6] [] [] t76632 = true := by
  dsimp only [t76632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115209_ok]
  decide +kernel
def t76631 : CertTree := (.conflictDup 2 4 8 10)
theorem t76631_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,0,7,5,6] [] [] t76631 = true := by
  decide +kernel
def t76630 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t76630_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,0,7,5,6] [9] [] t76630 = true := by
  decide +kernel
def t76629 : CertTree := (.branch false t115206 [(2,t115207),(4,t115208)])
theorem t76629_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,7,8,5,6] [] [] t76629 = true := by
  dsimp only [t76629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115206_ok,t115207_ok,t115208_ok]
  decide +kernel
def t76628 : CertTree := (.conflictDup 3 5 8 10)
theorem t76628_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,7,8,5,6] [] [] t76628 = true := by
  decide +kernel
def t76627 : CertTree := (.conflictDup 2 4 8 10)
theorem t76627_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,7,8,5,6] [] [] t76627 = true := by
  decide +kernel
def t76626 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76626_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,7,8,5,6] [9] [] t76626 = true := by
  decide +kernel
def t76625 : CertTree := (.branch false t115203 [(2,t115204),(4,t115205)])
theorem t76625_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,9,5,6] [] [] t76625 = true := by
  dsimp only [t76625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115203_ok,t115204_ok,t115205_ok]
  decide +kernel
def t76624 : CertTree := (.conflictDup 3 5 8 10)
theorem t76624_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,7,0,5,6] [] [] t76624 = true := by
  decide +kernel
def t76623 : CertTree := (.conflictDup 2 4 8 10)
theorem t76623_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,7,0,5,6] [] [] t76623 = true := by
  decide +kernel
def t76622 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t76622_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,0,5,6] [9] [] t76622 = true := by
  decide +kernel
def t76621 : CertTree := (.advance 3 5 t115202)
theorem t76621_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,9,5,6] [] [] t76621 = true := by
  dsimp only [t76621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115202_ok]
  decide +kernel
def t76620 : CertTree := (.advance 3 5 t115201)
theorem t76620_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,7,0,5,6] [] [] t76620 = true := by
  dsimp only [t76620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115201_ok]
  decide +kernel
def t76619 : CertTree := (.conflictDup 2 4 8 10)
theorem t76619_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,7,0,5,6] [] [] t76619 = true := by
  decide +kernel
def t76618 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t76618_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,0,5,6] [9] [] t76618 = true := by
  decide +kernel
def t76617 : CertTree := (.branch false t115198 [(2,t115199),(4,t115200)])
theorem t76617_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,9,8,5,6] [] [] t76617 = true := by
  dsimp only [t76617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115198_ok,t115199_ok,t115200_ok]
  decide +kernel
def t76616 : CertTree := (.conflictDup 3 5 8 10)
theorem t76616_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,0,8,5,6] [] [] t76616 = true := by
  decide +kernel
def t76615 : CertTree := (.conflictDup 2 4 8 10)
theorem t76615_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,0,8,5,6] [] [] t76615 = true := by
  decide +kernel
def t76614 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76614_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,0,8,5,6] [9] [] t76614 = true := by
  decide +kernel
def t76613 : CertTree := (.branch false t115195 [(2,t115196),(4,t115197)])
theorem t76613_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,9,5,6] [] [] t76613 = true := by
  dsimp only [t76613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115195_ok,t115196_ok,t115197_ok]
  decide +kernel
def t76612 : CertTree := (.conflictDup 3 5 8 10)
theorem t76612_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,8,0,5,6] [] [] t76612 = true := by
  decide +kernel
def t76611 : CertTree := (.conflictDup 2 4 8 10)
theorem t76611_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,8,0,5,6] [] [] t76611 = true := by
  decide +kernel
def t76610 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t76610_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,0,5,6] [9] [] t76610 = true := by
  decide +kernel
def t76609 : CertTree := (.advance 3 5 t115194)
theorem t76609_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,9,5,6] [] [] t76609 = true := by
  dsimp only [t76609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115194_ok]
  decide +kernel
def t76608 : CertTree := (.advance 3 5 t115193)
theorem t76608_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,9,0,5,6] [] [] t76608 = true := by
  dsimp only [t76608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115193_ok]
  decide +kernel
def t76607 : CertTree := (.conflictDup 2 4 8 10)
theorem t76607_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,0,0,5,6] [] [] t76607 = true := by
  decide +kernel
def t76606 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t76606_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,0,5,6] [9] [] t76606 = true := by
  decide +kernel
def t76605 : CertTree := (.branch false t115189 [(2,t115190),(5,t115191),(6,t115192)])
theorem t76605_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,0,8,5,6] [] [] t76605 = true := by
  dsimp only [t76605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115189_ok,t115190_ok,t115191_ok,t115192_ok]
  decide +kernel
def t76604 : CertTree := (.branch false t115185 [(2,t115186),(5,t115187),(7,t115188)])
theorem t76604_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,8,0,5,6] [] [] t76604 = true := by
  dsimp only [t76604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115185_ok,t115186_ok,t115187_ok,t115188_ok]
  decide +kernel
def t76603 : CertTree := (.branch false t115181 [(2,t115182),(6,t115183),(7,t115184)])
theorem t76603_ok : checkTreeNode 11 72 10 [1,3,0,2,7,8,0,0,5,6] [] [] t76603 = true := by
  dsimp only [t76603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115181_ok,t115182_ok,t115183_ok,t115184_ok]
  decide +kernel
def t43631 : CertTree := (.branch false t76692 [(2,t76693),(4,t76694),(6,t76695)])
theorem t43631_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,8,7,5] [] [] t43631 = true := by
  dsimp only [t43631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76692_ok,t76693_ok,t76694_ok,t76695_ok]
  decide +kernel
def t43630 : CertTree := (.branch false t76688 [(2,t76689),(4,t76690),(7,t76691)])
theorem t43630_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,8,0,7,5] [] [] t43630 = true := by
  dsimp only [t43630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76688_ok,t76689_ok,t76690_ok,t76691_ok]
  decide +kernel
def t43629 : CertTree := (.branch false t76684 [(2,t76685),(6,t76686),(7,t76687)])
theorem t43629_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,0,0,7,5] [] [] t43629 = true := by
  dsimp only [t43629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76684_ok,t76685_ok,t76686_ok,t76687_ok]
  decide +kernel
def t43628 : CertTree := (.conflictDup 0 3 8 10)
theorem t43628_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,0,0,7,5] [] [] t43628 = true := by
  decide +kernel
def t43627 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t43627_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,0,7,5] [8] [] t43627 = true := by
  decide +kernel
def t43626 : CertTree := (.branch false t76680 [(2,t76681),(4,t76682),(6,t76683)])
theorem t43626_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,7,8,5] [] [] t43626 = true := by
  dsimp only [t43626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76680_ok,t76681_ok,t76682_ok,t76683_ok]
  decide +kernel
def t43625 : CertTree := (.branch false t76676 [(2,t76677),(4,t76678),(8,t76679)])
theorem t43625_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,8,7,0,5] [] [] t43625 = true := by
  dsimp only [t43625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76676_ok,t76677_ok,t76678_ok,t76679_ok]
  decide +kernel
def t43624 : CertTree := (.branch false t76672 [(2,t76673),(6,t76674),(8,t76675)])
theorem t43624_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,0,7,0,5] [] [] t43624 = true := by
  dsimp only [t43624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76672_ok,t76673_ok,t76674_ok,t76675_ok]
  decide +kernel
def t43623 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43623_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,0,7,0,5] [] [] t43623 = true := by
  decide +kernel
def t43622 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t43622_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,7,0,5] [8] [] t43622 = true := by
  decide +kernel
def t43621 : CertTree := (.conflictDup 5 7 8 10)
theorem t43621_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,7,0,8,5] [] [] t43621 = true := by
  decide +kernel
def t43620 : CertTree := (.branch false t76668 [(2,t76669),(4,t76670),(8,t76671)])
theorem t43620_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,7,8,0,5] [] [] t43620 = true := by
  dsimp only [t43620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76668_ok,t76669_ok,t76670_ok,t76671_ok]
  decide +kernel
def t43619 : CertTree := (.branch false t76664 [(2,t76665),(7,t76666),(8,t76667)])
theorem t43619_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,7,0,0,5] [] [] t43619 = true := by
  dsimp only [t43619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76664_ok,t76665_ok,t76666_ok,t76667_ok]
  decide +kernel
def t43618 : CertTree := (.conflictDup 1 4 5 7)
theorem t43618_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,7,0,0,5] [] [] t43618 = true := by
  decide +kernel
def t43617 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t43617_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,7,0,0,5] [8] [] t43617 = true := by
  decide +kernel
def t43616 : CertTree := (.conflictDup 4 6 8 10)
theorem t43616_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,0,0,8,5] [] [] t43616 = true := by
  decide +kernel
def t43615 : CertTree := (.advance 3 5 t76663)
theorem t43615_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,0,8,0,5] [] [] t43615 = true := by
  dsimp only [t43615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76663_ok]
  decide +kernel
def t43614 : CertTree := (.advance 3 5 t76662)
theorem t43614_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,8,0,0,5] [] [] t43614 = true := by
  dsimp only [t43614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76662_ok]
  decide +kernel
def t43613 : CertTree := (.conflictDup 1 4 4 6)
theorem t43613_ok : checkTreeNode 11 72 9 [1,3,8,2,7,6,0,0,0,5] [] [] t43613 = true := by
  decide +kernel
def t43612 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t43612_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,0,0,0,5] [8] [] t43612 = true := by
  decide +kernel
def t43611 : CertTree := (.branch false t76657 [(2,t76658),(5,t76659),(6,t76660),(7,t76661)])
theorem t43611_ok : checkTreeNode 11 72 9 [1,3,0,2,6,0,0,0,7,5] [] [] t43611 = true := by
  dsimp only [t43611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76657_ok,t76658_ok,t76659_ok,t76660_ok,t76661_ok]
  decide +kernel
def t43610 : CertTree := (.branch false t76652 [(2,t76653),(5,t76654),(6,t76655),(8,t76656)])
theorem t43610_ok : checkTreeNode 11 72 9 [1,3,0,2,6,0,0,7,0,5] [] [] t43610 = true := by
  dsimp only [t43610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76652_ok,t76653_ok,t76654_ok,t76655_ok,t76656_ok]
  decide +kernel
def t43609 : CertTree := (.branch false t76647 [(2,t76648),(5,t76649),(7,t76650),(8,t76651)])
theorem t43609_ok : checkTreeNode 11 72 9 [1,3,0,2,6,0,7,0,0,5] [] [] t43609 = true := by
  dsimp only [t43609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76647_ok,t76648_ok,t76649_ok,t76650_ok,t76651_ok]
  decide +kernel
def t43608 : CertTree := (.branch false t76642 [(2,t76643),(6,t76644),(7,t76645),(8,t76646)])
theorem t43608_ok : checkTreeNode 11 72 9 [1,3,0,2,6,7,0,0,0,5] [] [] t43608 = true := by
  dsimp only [t43608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76642_ok,t76643_ok,t76644_ok,t76645_ok,t76646_ok]
  decide +kernel
def t43607 : CertTree := (.branch false t76638 [(2,t76639),(4,t76640),(5,t76641)])
theorem t43607_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,8,7,5,6] [] [] t43607 = true := by
  dsimp only [t43607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76638_ok,t76639_ok,t76640_ok,t76641_ok]
  decide +kernel
def t43606 : CertTree := (.branch false t76634 [(2,t76635),(4,t76636),(6,t76637)])
theorem t43606_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,0,7,5,6] [] [] t43606 = true := by
  dsimp only [t43606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76634_ok,t76635_ok,t76636_ok,t76637_ok]
  decide +kernel
def t43605 : CertTree := (.branch false t76630 [(2,t76631),(5,t76632),(6,t76633)])
theorem t43605_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,0,7,5,6] [] [] t43605 = true := by
  dsimp only [t43605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76630_ok,t76631_ok,t76632_ok,t76633_ok]
  decide +kernel
def t43604 : CertTree := (.conflictDup 1 3 8 10)
theorem t43604_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,0,7,5,6] [] [] t43604 = true := by
  decide +kernel
def t43603 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43603_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,0,7,5,6] [8] [] t43603 = true := by
  decide +kernel
def t43602 : CertTree := (.branch false t76626 [(2,t76627),(4,t76628),(5,t76629)])
theorem t43602_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,8,5,6] [] [] t43602 = true := by
  dsimp only [t43602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76626_ok,t76627_ok,t76628_ok,t76629_ok]
  decide +kernel
def t43601 : CertTree := (.branch false t76622 [(2,t76623),(4,t76624),(7,t76625)])
theorem t43601_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,7,0,5,6] [] [] t43601 = true := by
  dsimp only [t43601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76622_ok,t76623_ok,t76624_ok,t76625_ok]
  decide +kernel
def t43600 : CertTree := (.branch false t76618 [(2,t76619),(5,t76620),(7,t76621)])
theorem t43600_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,7,0,5,6] [] [] t43600 = true := by
  dsimp only [t43600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76618_ok,t76619_ok,t76620_ok,t76621_ok]
  decide +kernel
def t43599 : CertTree := (.conflictDup 1 3 8 10)
theorem t43599_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,7,0,5,6] [] [] t43599 = true := by
  decide +kernel
def t43598 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43598_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,0,5,6] [8] [] t43598 = true := by
  decide +kernel
def t43597 : CertTree := (.branch false t76614 [(2,t76615),(4,t76616),(6,t76617)])
theorem t43597_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,8,5,6] [] [] t43597 = true := by
  dsimp only [t43597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76614_ok,t76615_ok,t76616_ok,t76617_ok]
  decide +kernel
def t43596 : CertTree := (.branch false t76610 [(2,t76611),(4,t76612),(7,t76613)])
theorem t43596_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,8,0,5,6] [] [] t43596 = true := by
  dsimp only [t43596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76610_ok,t76611_ok,t76612_ok,t76613_ok]
  decide +kernel
def t43595 : CertTree := (.branch false t76606 [(2,t76607),(6,t76608),(7,t76609)])
theorem t43595_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,0,0,5,6] [] [] t43595 = true := by
  dsimp only [t43595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76606_ok,t76607_ok,t76608_ok,t76609_ok]
  decide +kernel
def t43594 : CertTree := (.conflictDup 1 3 8 10)
theorem t43594_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,0,0,5,6] [] [] t43594 = true := by
  decide +kernel
def t43593 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43593_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,0,5,6] [8] [] t43593 = true := by
  decide +kernel
def t43592 : CertTree := (.advance 3 5 t76605)
theorem t43592_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,8,5,6] [] [] t43592 = true := by
  dsimp only [t43592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76605_ok]
  decide +kernel
def t43591 : CertTree := (.advance 3 5 t76604)
theorem t43591_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,8,0,5,6] [] [] t43591 = true := by
  dsimp only [t43591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76604_ok]
  decide +kernel
def t43590 : CertTree := (.advance 3 5 t76603)
theorem t43590_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,0,0,5,6] [] [] t43590 = true := by
  dsimp only [t43590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76603_ok]
  decide +kernel
def t43589 : CertTree := (.conflictDup 1 3 8 10)
theorem t43589_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,0,0,5,6] [] [] t43589 = true := by
  decide +kernel
def t43588 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t43588_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,0,5,6] [8] [] t43588 = true := by
  decide +kernel
def t21273 : CertTree := (.branch false t43627 [(2,t43628),(4,t43629),(6,t43630),(7,t43631)])
theorem t21273_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,0,7,5] [] [] t21273 = true := by
  dsimp only [t21273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43627_ok,t43628_ok,t43629_ok,t43630_ok,t43631_ok]
  decide +kernel
def t21272 : CertTree := (.branch false t43622 [(2,t43623),(4,t43624),(6,t43625),(8,t43626)])
theorem t21272_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,7,0,5] [] [] t21272 = true := by
  dsimp only [t21272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43622_ok,t43623_ok,t43624_ok,t43625_ok,t43626_ok]
  decide +kernel
def t21271 : CertTree := (.branch false t43617 [(2,t43618),(4,t43619),(7,t43620),(8,t43621)])
theorem t21271_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,7,0,0,5] [] [] t21271 = true := by
  dsimp only [t21271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43617_ok,t43618_ok,t43619_ok,t43620_ok,t43621_ok]
  decide +kernel
def t21270 : CertTree := (.branch false t43612 [(2,t43613),(6,t43614),(7,t43615),(8,t43616)])
theorem t21270_ok : checkTreeNode 11 72 8 [1,3,0,2,7,6,0,0,0,5] [] [] t21270 = true := by
  dsimp only [t21270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43612_ok,t43613_ok,t43614_ok,t43615_ok,t43616_ok]
  decide +kernel
def t21269 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t21269_ok : checkTreeNode 11 72 8 [1,3,7,2,0,6,0,0,0,5] [] [] t21269 = true := by
  decide +kernel
def t21268 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t21268_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,0,0,5] [7] [] t21268 = true := by
  decide +kernel
def t21267 : CertTree := (.advance 3 5 t43611)
theorem t21267_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,0,7,5] [] [] t21267 = true := by
  dsimp only [t21267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43611_ok]
  decide +kernel
def t21266 : CertTree := (.advance 3 5 t43610)
theorem t21266_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,7,0,5] [] [] t21266 = true := by
  dsimp only [t21266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43610_ok]
  decide +kernel
def t21265 : CertTree := (.advance 3 5 t43609)
theorem t21265_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,7,0,0,5] [] [] t21265 = true := by
  dsimp only [t21265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43609_ok]
  decide +kernel
def t21264 : CertTree := (.advance 3 5 t43608)
theorem t21264_ok : checkTreeNode 11 72 8 [1,3,0,2,6,7,0,0,0,5] [] [] t21264 = true := by
  dsimp only [t21264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43608_ok]
  decide +kernel
def t21263 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t21263_ok : checkTreeNode 11 72 8 [1,3,7,2,6,0,0,0,0,5] [] [] t21263 = true := by
  decide +kernel
def t21262 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t21262_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,0,0,5] [7] [] t21262 = true := by
  decide +kernel
def t21261 : CertTree := (.branch false t43603 [(2,t43604),(4,t43605),(5,t43606),(6,t43607)])
theorem t21261_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,7,5,6] [] [] t21261 = true := by
  dsimp only [t21261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43603_ok,t43604_ok,t43605_ok,t43606_ok,t43607_ok]
  decide +kernel
def t21260 : CertTree := (.branch false t43598 [(2,t43599),(4,t43600),(5,t43601),(7,t43602)])
theorem t21260_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,7,0,5,6] [] [] t21260 = true := by
  dsimp only [t21260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43598_ok,t43599_ok,t43600_ok,t43601_ok,t43602_ok]
  decide +kernel
def t21259 : CertTree := (.branch false t43593 [(2,t43594),(4,t43595),(6,t43596),(7,t43597)])
theorem t21259_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,0,0,5,6] [] [] t21259 = true := by
  dsimp only [t21259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43593_ok,t43594_ok,t43595_ok,t43596_ok,t43597_ok]
  decide +kernel
def t21258 : CertTree := (.branch false t43588 [(2,t43589),(5,t43590),(6,t43591),(7,t43592)])
theorem t21258_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,0,0,5,6] [] [] t21258 = true := by
  dsimp only [t21258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43588_ok,t43589_ok,t43590_ok,t43591_ok,t43592_ok]
  decide +kernel
def t21257 : CertTree := (.conflictDup 0 3 8 10)
theorem t21257_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,0,0,5,6] [] [] t21257 = true := by
  decide +kernel
def t21256 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t21256_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,0,5,6] [7] [] t21256 = true := by
  decide +kernel
def t7874 : CertTree := (.branch false t21268 [(2,t21269),(4,t21270),(6,t21271),(7,t21272),(8,t21273)])
theorem t7874_ok : checkTreeNode 11 72 7 [1,3,0,2,0,6,0,0,0,5] [] [] t7874 = true := by
  dsimp only [t7874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21268_ok,t21269_ok,t21270_ok,t21271_ok,t21272_ok,t21273_ok]
  decide +kernel
def t7873 : CertTree := (.branch false t21262 [(2,t21263),(5,t21264),(6,t21265),(7,t21266),(8,t21267)])
theorem t7873_ok : checkTreeNode 11 72 7 [1,3,0,2,6,0,0,0,0,5] [] [] t7873 = true := by
  dsimp only [t7873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21262_ok,t21263_ok,t21264_ok,t21265_ok,t21266_ok,t21267_ok]
  decide +kernel
def t7872 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t7872_ok : checkTreeNode 11 72 7 [1,3,6,2,0,0,0,0,0,5] [] [] t7872 = true := by
  decide +kernel
def t7871 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t7871_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,0,0,5] [6] [] t7871 = true := by
  decide +kernel
def t7870 : CertTree := (.branch false t21256 [(2,t21257),(4,t21258),(5,t21259),(6,t21260),(7,t21261)])
theorem t7870_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,0,5,6] [] [] t7870 = true := by
  dsimp only [t7870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21256_ok,t21257_ok,t21258_ok,t21259_ok,t21260_ok,t21261_ok]
  decide +kernel
end Pure11L72
