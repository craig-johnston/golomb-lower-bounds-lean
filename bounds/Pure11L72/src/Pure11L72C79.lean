import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185640 : CertTree := (.conflictDup 3 6 6 8)
theorem t185640_ok : checkTreeNode 11 72 13 [1,0,4,2,7,12,11,10,5,3] [] [] t185640 = true := by
  decide +kernel
def t185639 : CertTree := (.conflictDup 1 4 7 10)
theorem t185639_ok : checkTreeNode 11 72 13 [1,12,4,2,7,0,11,10,5,3] [] [] t185639 = true := by
  decide +kernel
def t185638 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t185638_ok : checkTreeNode 11 72 13 [1,0,4,2,7,0,11,10,5,3] [12] [] t185638 = true := by
  decide +kernel
def t153996 : CertTree := (.conflictDup 4 6 6 9)
theorem t153996_ok : checkTreeNode 11 72 12 [1,0,4,2,11,10,9,7,5,3] [] [] t153996 = true := by
  decide +kernel
def t153995 : CertTree := (.conflictDup 1 3 7 10)
theorem t153995_ok : checkTreeNode 11 72 12 [1,11,4,2,0,10,9,7,5,3] [] [] t153995 = true := by
  decide +kernel
def t153994 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153994_ok : checkTreeNode 11 72 12 [1,0,4,2,0,10,9,7,5,3] [11] [] t153994 = true := by
  decide +kernel
def t153993 : CertTree := (.conflictDup 3 6 6 9)
theorem t153993_ok : checkTreeNode 11 72 12 [1,0,4,2,11,9,10,7,5,3] [] [] t153993 = true := by
  decide +kernel
def t153992 : CertTree := (.conflictDup 1 3 7 10)
theorem t153992_ok : checkTreeNode 11 72 12 [1,11,4,2,0,9,10,7,5,3] [] [] t153992 = true := by
  decide +kernel
def t153991 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153991_ok : checkTreeNode 11 72 12 [1,0,4,2,0,9,10,7,5,3] [11] [] t153991 = true := by
  decide +kernel
def t153990 : CertTree := (.conflictDup 3 6 6 9)
theorem t153990_ok : checkTreeNode 11 72 12 [1,0,4,2,11,9,7,10,5,3] [] [] t153990 = true := by
  decide +kernel
def t153989 : CertTree := (.conflictDup 0 4 7 10)
theorem t153989_ok : checkTreeNode 11 72 12 [1,11,4,2,0,9,7,10,5,3] [] [] t153989 = true := by
  decide +kernel
def t153988 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153988_ok : checkTreeNode 11 72 12 [1,0,4,2,0,9,7,10,5,3] [11] [] t153988 = true := by
  decide +kernel
def t153987 : CertTree := (.conflictDup 4 6 7 10)
theorem t153987_ok : checkTreeNode 11 72 12 [1,0,4,2,11,7,9,10,5,3] [] [] t153987 = true := by
  decide +kernel
def t153986 : CertTree := (.conflictDup 0 4 7 10)
theorem t153986_ok : checkTreeNode 11 72 12 [1,11,4,2,0,7,9,10,5,3] [] [] t153986 = true := by
  decide +kernel
def t153985 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153985_ok : checkTreeNode 11 72 12 [1,0,4,2,0,7,9,10,5,3] [11] [] t153985 = true := by
  decide +kernel
def t153984 : CertTree := (.branch false t185638 [(1,t185639),(5,t185640)])
theorem t153984_ok : checkTreeNode 11 72 12 [1,0,4,2,7,0,11,10,5,3] [] [] t153984 = true := by
  dsimp only [t153984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185638_ok,t185639_ok,t185640_ok]
  decide +kernel
def t153983 : CertTree := (.conflictDup 4 6 7 10)
theorem t153983_ok : checkTreeNode 11 72 12 [1,0,4,2,7,11,0,10,5,3] [] [] t153983 = true := by
  decide +kernel
def t153982 : CertTree := (.conflictDup 0 4 7 10)
theorem t153982_ok : checkTreeNode 11 72 12 [1,11,4,2,7,0,0,10,5,3] [] [] t153982 = true := by
  decide +kernel
def t153981 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t153981_ok : checkTreeNode 11 72 12 [1,0,4,2,7,0,0,10,5,3] [11] [] t153981 = true := by
  decide +kernel
def t153980 : CertTree := (.conflictDup 4 6 6 9)
theorem t153980_ok : checkTreeNode 11 72 12 [1,0,4,2,11,9,5,8,7,3] [] [] t153980 = true := by
  decide +kernel
def t153979 : CertTree := (.conflictDup 0 4 7 10)
theorem t153979_ok : checkTreeNode 11 72 12 [1,11,4,2,0,9,5,8,7,3] [] [] t153979 = true := by
  decide +kernel
def t153978 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153978_ok : checkTreeNode 11 72 12 [1,0,4,2,0,9,5,8,7,3] [11] [] t153978 = true := by
  decide +kernel
def t153977 : CertTree := (.conflictDup 4 6 7 10)
theorem t153977_ok : checkTreeNode 11 72 12 [1,0,4,2,11,8,5,9,7,3] [] [] t153977 = true := by
  decide +kernel
def t153976 : CertTree := (.conflictDup 0 3 7 9)
theorem t153976_ok : checkTreeNode 11 72 12 [1,11,4,2,0,8,5,9,7,3] [] [] t153976 = true := by
  decide +kernel
def t153975 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153975_ok : checkTreeNode 11 72 12 [1,0,4,2,0,8,5,9,7,3] [11] [] t153975 = true := by
  decide +kernel
def t153974 : CertTree := (.conflictDup 3 6 7 10)
theorem t153974_ok : checkTreeNode 11 72 12 [1,0,4,2,11,5,9,8,7,3] [] [] t153974 = true := by
  decide +kernel
def t153973 : CertTree := (.conflictDup 0 4 7 10)
theorem t153973_ok : checkTreeNode 11 72 12 [1,11,4,2,0,5,9,8,7,3] [] [] t153973 = true := by
  decide +kernel
def t153972 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153972_ok : checkTreeNode 11 72 12 [1,0,4,2,0,5,9,8,7,3] [11] [] t153972 = true := by
  decide +kernel
def t153971 : CertTree := (.conflictDup 4 6 7 9)
theorem t153971_ok : checkTreeNode 11 72 12 [1,0,4,2,11,5,8,9,7,3] [] [] t153971 = true := by
  decide +kernel
def t153970 : CertTree := (.conflictDup 0 3 7 9)
theorem t153970_ok : checkTreeNode 11 72 12 [1,11,4,2,0,5,8,9,7,3] [] [] t153970 = true := by
  decide +kernel
def t153969 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153969_ok : checkTreeNode 11 72 12 [1,0,4,2,0,5,8,9,7,3] [11] [] t153969 = true := by
  decide +kernel
def t116277 : CertTree := (.branch false t153994 [(1,t153995),(4,t153996)])
theorem t116277_ok : checkTreeNode 11 72 11 [1,0,4,2,0,10,9,7,5,3] [] [] t116277 = true := by
  dsimp only [t116277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153994_ok,t153995_ok,t153996_ok]
  decide +kernel
def t116276 : CertTree := (.conflictDup 3 5 7 9)
theorem t116276_ok : checkTreeNode 11 72 11 [1,0,4,2,10,0,9,7,5,3] [] [] t116276 = true := by
  decide +kernel
def t116275 : CertTree := (.conflictDup 0 3 7 10)
theorem t116275_ok : checkTreeNode 11 72 11 [1,10,4,2,0,0,9,7,5,3] [] [] t116275 = true := by
  decide +kernel
def t116274 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t116274_ok : checkTreeNode 11 72 11 [1,0,4,2,0,0,9,7,5,3] [10] [] t116274 = true := by
  decide +kernel
def t116273 : CertTree := (.branch false t153991 [(1,t153992),(4,t153993)])
theorem t116273_ok : checkTreeNode 11 72 11 [1,0,4,2,0,9,10,7,5,3] [] [] t116273 = true := by
  dsimp only [t116273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153991_ok,t153992_ok,t153993_ok]
  decide +kernel
def t116272 : CertTree := (.conflictDup 3 5 7 9)
theorem t116272_ok : checkTreeNode 11 72 11 [1,0,4,2,10,9,0,7,5,3] [] [] t116272 = true := by
  decide +kernel
def t116271 : CertTree := (.conflictDup 0 3 7 10)
theorem t116271_ok : checkTreeNode 11 72 11 [1,10,4,2,0,9,0,7,5,3] [] [] t116271 = true := by
  decide +kernel
def t116270 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t116270_ok : checkTreeNode 11 72 11 [1,0,4,2,0,9,0,7,5,3] [10] [] t116270 = true := by
  decide +kernel
def t116269 : CertTree := (.conflictDup 5 7 7 10)
theorem t116269_ok : checkTreeNode 11 72 11 [1,0,4,2,0,10,7,9,5,3] [] [] t116269 = true := by
  decide +kernel
def t116268 : CertTree := (.conflictDup 2 5 6 8)
theorem t116268_ok : checkTreeNode 11 72 11 [1,0,4,2,10,0,7,9,5,3] [] [] t116268 = true := by
  decide +kernel
def t116267 : CertTree := (.conflictDup 0 4 7 10)
theorem t116267_ok : checkTreeNode 11 72 11 [1,10,4,2,0,0,7,9,5,3] [] [] t116267 = true := by
  decide +kernel
def t116266 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t116266_ok : checkTreeNode 11 72 11 [1,0,4,2,0,0,7,9,5,3] [10] [] t116266 = true := by
  decide +kernel
def t116265 : CertTree := (.branch false t153988 [(1,t153989),(4,t153990)])
theorem t116265_ok : checkTreeNode 11 72 11 [1,0,4,2,0,9,7,10,5,3] [] [] t116265 = true := by
  dsimp only [t116265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153988_ok,t153989_ok,t153990_ok]
  decide +kernel
def t116264 : CertTree := (.conflictDup 2 5 5 7)
theorem t116264_ok : checkTreeNode 11 72 11 [1,0,4,2,10,9,7,0,5,3] [] [] t116264 = true := by
  decide +kernel
def t116263 : CertTree := (.conflictDup 1 4 5 7)
theorem t116263_ok : checkTreeNode 11 72 11 [1,10,4,2,0,9,7,0,5,3] [] [] t116263 = true := by
  decide +kernel
def t116262 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116262_ok : checkTreeNode 11 72 11 [1,0,4,2,0,9,7,0,5,3] [10] [] t116262 = true := by
  decide +kernel
def t116261 : CertTree := (.conflictDup 2 5 7 9)
theorem t116261_ok : checkTreeNode 11 72 11 [1,0,4,2,9,0,7,10,5,3] [] [] t116261 = true := by
  decide +kernel
def t116260 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t116260_ok : checkTreeNode 11 72 11 [1,0,4,2,9,10,7,0,5,3] [] [] t116260 = true := by
  decide +kernel
def t116259 : CertTree := (.conflictDup 0 2 3 5)
theorem t116259_ok : checkTreeNode 11 72 11 [1,10,4,2,9,0,7,0,5,3] [] [] t116259 = true := by
  decide +kernel
def t116258 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t116258_ok : checkTreeNode 11 72 11 [1,0,4,2,9,0,7,0,5,3] [10] [] t116258 = true := by
  decide +kernel
def t116257 : CertTree := (.conflictDup 5 7 7 10)
theorem t116257_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,10,9,5,3] [] [] t116257 = true := by
  decide +kernel
def t116256 : CertTree := (.conflictDup 4 6 7 10)
theorem t116256_ok : checkTreeNode 11 72 11 [1,0,4,2,10,7,0,9,5,3] [] [] t116256 = true := by
  decide +kernel
def t116255 : CertTree := (.conflictDup 0 4 7 10)
theorem t116255_ok : checkTreeNode 11 72 11 [1,10,4,2,0,7,0,9,5,3] [] [] t116255 = true := by
  decide +kernel
def t116254 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t116254_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,0,9,5,3] [10] [] t116254 = true := by
  decide +kernel
def t116253 : CertTree := (.branch false t153985 [(1,t153986),(4,t153987)])
theorem t116253_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,9,10,5,3] [] [] t116253 = true := by
  dsimp only [t116253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153985_ok,t153986_ok,t153987_ok]
  decide +kernel
def t116252 : CertTree := (.conflictDup 2 5 5 7)
theorem t116252_ok : checkTreeNode 11 72 11 [1,0,4,2,10,7,9,0,5,3] [] [] t116252 = true := by
  decide +kernel
def t116251 : CertTree := (.conflictDup 1 4 5 7)
theorem t116251_ok : checkTreeNode 11 72 11 [1,10,4,2,0,7,9,0,5,3] [] [] t116251 = true := by
  decide +kernel
def t116250 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116250_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,9,0,5,3] [10] [] t116250 = true := by
  decide +kernel
def t116249 : CertTree := (.conflictDup 3 6 7 10)
theorem t116249_ok : checkTreeNode 11 72 11 [1,0,4,2,9,7,0,10,5,3] [] [] t116249 = true := by
  decide +kernel
def t116248 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t116248_ok : checkTreeNode 11 72 11 [1,0,4,2,9,7,10,0,5,3] [] [] t116248 = true := by
  decide +kernel
def t116247 : CertTree := (.conflictDup 1 4 4 6)
theorem t116247_ok : checkTreeNode 11 72 11 [1,10,4,2,9,7,0,0,5,3] [] [] t116247 = true := by
  decide +kernel
def t116246 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t116246_ok : checkTreeNode 11 72 11 [1,0,4,2,9,7,0,0,5,3] [10] [] t116246 = true := by
  decide +kernel
def t116245 : CertTree := (.branch false t153981 [(1,t153982),(5,t153983),(6,t153984)])
theorem t116245_ok : checkTreeNode 11 72 11 [1,0,4,2,7,0,0,10,5,3] [] [] t116245 = true := by
  dsimp only [t116245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153981_ok,t153982_ok,t153983_ok,t153984_ok]
  decide +kernel
def t116244 : CertTree := (.dual 8 [(1,p 0x2a520e3c7314398818c3162882),(1,p 0x8420318c)] [])
theorem t116244_ok : checkTreeNode 11 72 11 [1,0,4,2,7,0,10,0,5,3] [] [] t116244 = true := by
  decide +kernel
def t116243 : CertTree := (.dual 10002 [(714,p 0x1554839839ca1ce4162882),(715,p 0x5511ce6122082),(2142,p 0x2239ce)] [])
theorem t116243_ok : checkTreeNode 11 72 11 [1,0,4,2,7,10,0,0,5,3] [] [] t116243 = true := by
  decide +kernel
def t116242 : CertTree := (.dual 10000 [(10000,p 0x1e318c)] [])
theorem t116242_ok : checkTreeNode 11 72 11 [1,10,4,2,7,0,0,0,5,3] [] [] t116242 = true := by
  decide +kernel
def t116241 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t116241_ok : checkTreeNode 11 72 11 [1,0,4,2,7,0,0,0,5,3] [10] [] t116241 = true := by
  decide +kernel
def t116240 : CertTree := (.branch false t153978 [(1,t153979),(4,t153980)])
theorem t116240_ok : checkTreeNode 11 72 11 [1,0,4,2,0,9,5,8,7,3] [] [] t116240 = true := by
  dsimp only [t116240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153978_ok,t153979_ok,t153980_ok]
  decide +kernel
def t116239 : CertTree := (.branch false t153975 [(1,t153976),(4,t153977)])
theorem t116239_ok : checkTreeNode 11 72 11 [1,0,4,2,0,8,5,9,7,3] [] [] t116239 = true := by
  dsimp only [t116239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153975_ok,t153976_ok,t153977_ok]
  decide +kernel
def t116238 : CertTree := (.conflictDup 4 6 7 9)
theorem t116238_ok : checkTreeNode 11 72 11 [1,0,4,2,10,7,5,9,8,3] [] [] t116238 = true := by
  decide +kernel
def t116237 : CertTree := (.conflictDup 0 2 8 10)
theorem t116237_ok : checkTreeNode 11 72 11 [1,10,4,2,0,7,5,9,8,3] [] [] t116237 = true := by
  decide +kernel
def t116236 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116236_ok : checkTreeNode 11 72 11 [1,0,4,2,0,7,5,9,8,3] [10] [] t116236 = true := by
  decide +kernel
def t116235 : CertTree := (.branch false t153972 [(1,t153973),(4,t153974)])
theorem t116235_ok : checkTreeNode 11 72 11 [1,0,4,2,0,5,9,8,7,3] [] [] t116235 = true := by
  dsimp only [t116235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153972_ok,t153973_ok,t153974_ok]
  decide +kernel
def t116234 : CertTree := (.branch false t153969 [(1,t153970),(4,t153971)])
theorem t116234_ok : checkTreeNode 11 72 11 [1,0,4,2,0,5,8,9,7,3] [] [] t116234 = true := by
  dsimp only [t116234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153969_ok,t153970_ok,t153971_ok]
  decide +kernel
def t116233 : CertTree := (.conflictDup 4 6 7 9)
theorem t116233_ok : checkTreeNode 11 72 11 [1,0,4,2,10,5,9,7,8,3] [] [] t116233 = true := by
  decide +kernel
def t116232 : CertTree := (.conflictDup 0 2 8 10)
theorem t116232_ok : checkTreeNode 11 72 11 [1,10,4,2,0,5,9,7,8,3] [] [] t116232 = true := by
  decide +kernel
def t116231 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116231_ok : checkTreeNode 11 72 11 [1,0,4,2,0,5,9,7,8,3] [10] [] t116231 = true := by
  decide +kernel
def t116230 : CertTree := (.conflictDup 3 5 8 10)
theorem t116230_ok : checkTreeNode 11 72 11 [1,0,4,2,10,5,8,7,9,3] [] [] t116230 = true := by
  decide +kernel
def t116229 : CertTree := (.conflictDup 1 4 7 9)
theorem t116229_ok : checkTreeNode 11 72 11 [1,10,4,2,0,5,8,7,9,3] [] [] t116229 = true := by
  decide +kernel
def t116228 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116228_ok : checkTreeNode 11 72 11 [1,0,4,2,0,5,8,7,9,3] [10] [] t116228 = true := by
  decide +kernel
def t116227 : CertTree := (.conflictDup 3 6 7 9)
theorem t116227_ok : checkTreeNode 11 72 11 [1,0,4,2,10,5,7,9,8,3] [] [] t116227 = true := by
  decide +kernel
def t116226 : CertTree := (.conflictDup 0 2 8 10)
theorem t116226_ok : checkTreeNode 11 72 11 [1,10,4,2,0,5,7,9,8,3] [] [] t116226 = true := by
  decide +kernel
def t116225 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116225_ok : checkTreeNode 11 72 11 [1,0,4,2,0,5,7,9,8,3] [10] [] t116225 = true := by
  decide +kernel
def t77800 : CertTree := (.branch false t116274 [(1,t116275),(4,t116276),(5,t116277)])
theorem t77800_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,9,7,5,3] [] [] t77800 = true := by
  dsimp only [t77800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116274_ok,t116275_ok,t116276_ok,t116277_ok]
  decide +kernel
def t77799 : CertTree := (.branch false t116270 [(1,t116271),(4,t116272),(6,t116273)])
theorem t77799_ok : checkTreeNode 11 72 10 [1,0,4,2,0,9,0,7,5,3] [] [] t77799 = true := by
  dsimp only [t77799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116270_ok,t116271_ok,t116272_ok,t116273_ok]
  decide +kernel
def t77798 : CertTree := (.conflictDup 2 5 7 10)
theorem t77798_ok : checkTreeNode 11 72 10 [1,0,4,2,9,0,0,7,5,3] [] [] t77798 = true := by
  decide +kernel
def t77797 : CertTree := (.conflictDup 1 4 7 10)
theorem t77797_ok : checkTreeNode 11 72 10 [1,9,4,2,0,0,0,7,5,3] [] [] t77797 = true := by
  decide +kernel
def t77796 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t77796_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,0,7,5,3] [9] [] t77796 = true := by
  decide +kernel
def t77795 : CertTree := (.branch false t116266 [(1,t116267),(4,t116268),(5,t116269)])
theorem t77795_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,7,9,5,3] [] [] t77795 = true := by
  dsimp only [t77795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116266_ok,t116267_ok,t116268_ok,t116269_ok]
  decide +kernel
def t77794 : CertTree := (.branch false t116262 [(1,t116263),(4,t116264),(7,t116265)])
theorem t77794_ok : checkTreeNode 11 72 10 [1,0,4,2,0,9,7,0,5,3] [] [] t77794 = true := by
  dsimp only [t77794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116262_ok,t116263_ok,t116264_ok,t116265_ok]
  decide +kernel
def t77793 : CertTree := (.branch false t116258 [(1,t116259),(5,t116260),(7,t116261)])
theorem t77793_ok : checkTreeNode 11 72 10 [1,0,4,2,9,0,7,0,5,3] [] [] t77793 = true := by
  dsimp only [t77793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116258_ok,t116259_ok,t116260_ok,t116261_ok]
  decide +kernel
def t77792 : CertTree := (.dual 10001 [(1667,p 0xa92838f2c52902946),(1666,p 0x10840f2c52902946),(3334,p 0x318c)] [])
theorem t77792_ok : checkTreeNode 11 72 10 [1,9,4,2,0,0,7,0,5,3] [] [] t77792 = true := by
  decide +kernel
def t77791 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77791_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,7,0,5,3] [9] [] t77791 = true := by
  decide +kernel
def t77790 : CertTree := (.branch false t116254 [(1,t116255),(4,t116256),(6,t116257)])
theorem t77790_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,0,9,5,3] [] [] t77790 = true := by
  dsimp only [t77790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116254_ok,t116255_ok,t116256_ok,t116257_ok]
  decide +kernel
def t77789 : CertTree := (.branch false t116250 [(1,t116251),(4,t116252),(7,t116253)])
theorem t77789_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,9,0,5,3] [] [] t77789 = true := by
  dsimp only [t77789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116250_ok,t116251_ok,t116252_ok,t116253_ok]
  decide +kernel
def t77788 : CertTree := (.branch false t116246 [(1,t116247),(6,t116248),(7,t116249)])
theorem t77788_ok : checkTreeNode 11 72 10 [1,0,4,2,9,7,0,0,5,3] [] [] t77788 = true := by
  dsimp only [t77788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116246_ok,t116247_ok,t116248_ok,t116249_ok]
  decide +kernel
def t77787 : CertTree := (.dual 2 [(1,p 0x4cf1ce6162948)] [])
theorem t77787_ok : checkTreeNode 11 72 10 [1,9,4,2,0,7,0,0,5,3] [] [] t77787 = true := by
  decide +kernel
def t77786 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77786_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,0,0,5,3] [9] [] t77786 = true := by
  decide +kernel
def t77785 : CertTree := (.branch false t116241 [(1,t116242),(5,t116243),(6,t116244),(7,t116245)])
theorem t77785_ok : checkTreeNode 11 72 10 [1,0,4,2,7,0,0,0,5,3] [] [] t77785 = true := by
  dsimp only [t77785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116241_ok,t116242_ok,t116243_ok,t116244_ok,t116245_ok]
  decide +kernel
def t77784 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t77784_ok : checkTreeNode 11 72 10 [1,0,4,2,0,9,8,5,7,3] [] [] t77784 = true := by
  decide +kernel
def t77783 : CertTree := (.conflictDup 2 5 7 10)
theorem t77783_ok : checkTreeNode 11 72 10 [1,0,4,2,9,0,8,5,7,3] [] [] t77783 = true := by
  decide +kernel
def t77782 : CertTree := (.conflictDup 0 2 8 10)
theorem t77782_ok : checkTreeNode 11 72 10 [1,9,4,2,0,0,8,5,7,3] [] [] t77782 = true := by
  decide +kernel
def t77781 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77781_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,8,5,7,3] [9] [] t77781 = true := by
  decide +kernel
def t77780 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t77780_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,9,5,7,3] [] [] t77780 = true := by
  decide +kernel
def t77779 : CertTree := (.conflictDup 2 5 7 10)
theorem t77779_ok : checkTreeNode 11 72 10 [1,0,4,2,9,8,0,5,7,3] [] [] t77779 = true := by
  decide +kernel
def t77778 : CertTree := (.conflictDup 0 2 8 10)
theorem t77778_ok : checkTreeNode 11 72 10 [1,9,4,2,0,8,0,5,7,3] [] [] t77778 = true := by
  decide +kernel
def t77777 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77777_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,0,5,7,3] [9] [] t77777 = true := by
  decide +kernel
def t77776 : CertTree := (.conflictDup 5 7 7 10)
theorem t77776_ok : checkTreeNode 11 72 10 [1,0,4,2,0,9,7,5,8,3] [] [] t77776 = true := by
  decide +kernel
def t77775 : CertTree := (.conflictDup 3 5 8 10)
theorem t77775_ok : checkTreeNode 11 72 10 [1,0,4,2,9,0,7,5,8,3] [] [] t77775 = true := by
  decide +kernel
def t77774 : CertTree := (.conflictDup 0 4 7 10)
theorem t77774_ok : checkTreeNode 11 72 10 [1,9,4,2,0,0,7,5,8,3] [] [] t77774 = true := by
  decide +kernel
def t77773 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77773_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,7,5,8,3] [9] [] t77773 = true := by
  decide +kernel
def t77772 : CertTree := (.conflictDup 6 8 8 10)
theorem t77772_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,7,5,9,3] [] [] t77772 = true := by
  decide +kernel
def t77771 : CertTree := (.conflictDup 2 5 5 7)
theorem t77771_ok : checkTreeNode 11 72 10 [1,0,4,2,9,8,7,5,0,3] [] [] t77771 = true := by
  decide +kernel
def t77770 : CertTree := (.conflictDup 1 4 5 7)
theorem t77770_ok : checkTreeNode 11 72 10 [1,9,4,2,0,8,7,5,0,3] [] [] t77770 = true := by
  decide +kernel
def t77769 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77769_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,7,5,0,3] [9] [] t77769 = true := by
  decide +kernel
def t77768 : CertTree := (.conflictDup 5 7 7 10)
theorem t77768_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,9,5,8,3] [] [] t77768 = true := by
  decide +kernel
def t77767 : CertTree := (.conflictDup 3 5 8 10)
theorem t77767_ok : checkTreeNode 11 72 10 [1,0,4,2,9,7,0,5,8,3] [] [] t77767 = true := by
  decide +kernel
def t77766 : CertTree := (.conflictDup 0 4 7 10)
theorem t77766_ok : checkTreeNode 11 72 10 [1,9,4,2,0,7,0,5,8,3] [] [] t77766 = true := by
  decide +kernel
def t77765 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77765_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,0,5,8,3] [9] [] t77765 = true := by
  decide +kernel
def t77764 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t77764_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,8,5,9,3] [] [] t77764 = true := by
  decide +kernel
def t77763 : CertTree := (.conflictDup 2 5 5 7)
theorem t77763_ok : checkTreeNode 11 72 10 [1,0,4,2,9,7,8,5,0,3] [] [] t77763 = true := by
  decide +kernel
def t77762 : CertTree := (.conflictDup 1 3 6 8)
theorem t77762_ok : checkTreeNode 11 72 10 [1,9,4,2,0,7,8,5,0,3] [] [] t77762 = true := by
  decide +kernel
def t77761 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77761_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,8,5,0,3] [9] [] t77761 = true := by
  decide +kernel
def t77760 : CertTree := (.advance 8 10 t116240)
theorem t77760_ok : checkTreeNode 11 72 10 [1,0,4,2,0,9,5,8,7,3] [] [] t77760 = true := by
  dsimp only [t77760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116240_ok]
  decide +kernel
def t77759 : CertTree := (.conflictDup 2 5 7 9)
theorem t77759_ok : checkTreeNode 11 72 10 [1,0,4,2,9,0,5,8,7,3] [] [] t77759 = true := by
  decide +kernel
def t77758 : CertTree := (.conflictDup 0 2 8 10)
theorem t77758_ok : checkTreeNode 11 72 10 [1,9,4,2,0,0,5,8,7,3] [] [] t77758 = true := by
  decide +kernel
def t77757 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77757_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,5,8,7,3] [9] [] t77757 = true := by
  decide +kernel
def t77756 : CertTree := (.advance 8 10 t116239)
theorem t77756_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,5,9,7,3] [] [] t77756 = true := by
  dsimp only [t77756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116239_ok]
  decide +kernel
def t77755 : CertTree := (.dual 10002 [(714,p 0x2a520e2506162882),(715,p 0x152907122082)] [])
theorem t77755_ok : checkTreeNode 11 72 10 [1,0,4,2,9,8,5,0,7,3] [] [] t77755 = true := by
  decide +kernel
def t77754 : CertTree := (.conflictDup 0 2 8 10)
theorem t77754_ok : checkTreeNode 11 72 10 [1,9,4,2,0,8,5,0,7,3] [] [] t77754 = true := by
  decide +kernel
def t77753 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77753_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,5,0,7,3] [9] [] t77753 = true := by
  decide +kernel
def t77752 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t77752_ok : checkTreeNode 11 72 10 [1,0,4,2,0,9,5,7,8,3] [] [] t77752 = true := by
  decide +kernel
def t77751 : CertTree := (.conflictDup 3 5 8 10)
theorem t77751_ok : checkTreeNode 11 72 10 [1,0,4,2,9,0,5,7,8,3] [] [] t77751 = true := by
  decide +kernel
def t77750 : CertTree := (.conflictDup 1 4 7 9)
theorem t77750_ok : checkTreeNode 11 72 10 [1,9,4,2,0,0,5,7,8,3] [] [] t77750 = true := by
  decide +kernel
def t77749 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77749_ok : checkTreeNode 11 72 10 [1,0,4,2,0,0,5,7,8,3] [9] [] t77749 = true := by
  decide +kernel
def t77748 : CertTree := (.conflictDup 6 8 8 10)
theorem t77748_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,5,7,9,3] [] [] t77748 = true := by
  decide +kernel
def t77747 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t77747_ok : checkTreeNode 11 72 10 [1,0,4,2,9,8,5,7,0,3] [] [] t77747 = true := by
  decide +kernel
def t77746 : CertTree := (.conflictDup 1 3 5 7)
theorem t77746_ok : checkTreeNode 11 72 10 [1,9,4,2,0,8,5,7,0,3] [] [] t77746 = true := by
  decide +kernel
def t77745 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77745_ok : checkTreeNode 11 72 10 [1,0,4,2,0,8,5,7,0,3] [9] [] t77745 = true := by
  decide +kernel
def t77744 : CertTree := (.branch false t116236 [(1,t116237),(4,t116238)])
theorem t77744_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,5,9,8,3] [] [] t77744 = true := by
  dsimp only [t77744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116236_ok,t116237_ok,t116238_ok]
  decide +kernel
def t77743 : CertTree := (.conflictDup 3 5 8 10)
theorem t77743_ok : checkTreeNode 11 72 10 [1,0,4,2,9,7,5,0,8,3] [] [] t77743 = true := by
  decide +kernel
def t77742 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t77742_ok : checkTreeNode 11 72 10 [1,9,4,2,0,7,5,0,8,3] [] [] t77742 = true := by
  decide +kernel
def t77741 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77741_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,5,0,8,3] [9] [] t77741 = true := by
  decide +kernel
def t77740 : CertTree := (.conflictDup 5 7 8 10)
theorem t77740_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,5,8,9,3] [] [] t77740 = true := by
  decide +kernel
def t77739 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t77739_ok : checkTreeNode 11 72 10 [1,0,4,2,9,7,5,8,0,3] [] [] t77739 = true := by
  decide +kernel
def t77738 : CertTree := (.conflictDup 1 3 6 8)
theorem t77738_ok : checkTreeNode 11 72 10 [1,9,4,2,0,7,5,8,0,3] [] [] t77738 = true := by
  decide +kernel
def t77737 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77737_ok : checkTreeNode 11 72 10 [1,0,4,2,0,7,5,8,0,3] [9] [] t77737 = true := by
  decide +kernel
def t77736 : CertTree := (.advance 8 10 t116235)
theorem t77736_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,9,8,7,3] [] [] t77736 = true := by
  dsimp only [t77736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116235_ok]
  decide +kernel
def t77735 : CertTree := (.conflictDup 2 5 7 9)
theorem t77735_ok : checkTreeNode 11 72 10 [1,0,4,2,9,5,0,8,7,3] [] [] t77735 = true := by
  decide +kernel
def t77734 : CertTree := (.conflictDup 0 2 8 10)
theorem t77734_ok : checkTreeNode 11 72 10 [1,9,4,2,0,5,0,8,7,3] [] [] t77734 = true := by
  decide +kernel
def t77733 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77733_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,0,8,7,3] [9] [] t77733 = true := by
  decide +kernel
def t77732 : CertTree := (.advance 8 10 t116234)
theorem t77732_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,8,9,7,3] [] [] t77732 = true := by
  dsimp only [t77732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116234_ok]
  decide +kernel
def t77731 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t77731_ok : checkTreeNode 11 72 10 [1,0,4,2,9,5,8,0,7,3] [] [] t77731 = true := by
  decide +kernel
def t77730 : CertTree := (.conflictDup 0 2 8 10)
theorem t77730_ok : checkTreeNode 11 72 10 [1,9,4,2,0,5,8,0,7,3] [] [] t77730 = true := by
  decide +kernel
def t77729 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77729_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,8,0,7,3] [9] [] t77729 = true := by
  decide +kernel
def t77728 : CertTree := (.branch false t116231 [(1,t116232),(4,t116233)])
theorem t77728_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,9,7,8,3] [] [] t77728 = true := by
  dsimp only [t77728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116231_ok,t116232_ok,t116233_ok]
  decide +kernel
def t77727 : CertTree := (.conflictDup 3 5 8 10)
theorem t77727_ok : checkTreeNode 11 72 10 [1,0,4,2,9,5,0,7,8,3] [] [] t77727 = true := by
  decide +kernel
def t77726 : CertTree := (.conflictDup 1 4 7 9)
theorem t77726_ok : checkTreeNode 11 72 10 [1,9,4,2,0,5,0,7,8,3] [] [] t77726 = true := by
  decide +kernel
def t77725 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77725_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,0,7,8,3] [9] [] t77725 = true := by
  decide +kernel
def t77724 : CertTree := (.branch false t116228 [(1,t116229),(4,t116230)])
theorem t77724_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,8,7,9,3] [] [] t77724 = true := by
  dsimp only [t77724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116228_ok,t116229_ok,t116230_ok]
  decide +kernel
def t77723 : CertTree := (.conflictDup 2 5 6 8)
theorem t77723_ok : checkTreeNode 11 72 10 [1,0,4,2,9,5,8,7,0,3] [] [] t77723 = true := by
  decide +kernel
def t77722 : CertTree := (.conflictDup 1 4 6 8)
theorem t77722_ok : checkTreeNode 11 72 10 [1,9,4,2,0,5,8,7,0,3] [] [] t77722 = true := by
  decide +kernel
def t77721 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77721_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,8,7,0,3] [9] [] t77721 = true := by
  decide +kernel
def t77720 : CertTree := (.branch false t116225 [(1,t116226),(4,t116227)])
theorem t77720_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,7,9,8,3] [] [] t77720 = true := by
  dsimp only [t77720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116225_ok,t116226_ok,t116227_ok]
  decide +kernel
def t77719 : CertTree := (.conflictDup 3 5 8 10)
theorem t77719_ok : checkTreeNode 11 72 10 [1,0,4,2,9,5,7,0,8,3] [] [] t77719 = true := by
  decide +kernel
def t77718 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t77718_ok : checkTreeNode 11 72 10 [1,9,4,2,0,5,7,0,8,3] [] [] t77718 = true := by
  decide +kernel
def t77717 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77717_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,7,0,8,3] [9] [] t77717 = true := by
  decide +kernel
def t77716 : CertTree := (.conflictDup 5 7 8 10)
theorem t77716_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,7,8,9,3] [] [] t77716 = true := by
  decide +kernel
def t77715 : CertTree := (.conflictDup 2 5 6 8)
theorem t77715_ok : checkTreeNode 11 72 10 [1,0,4,2,9,5,7,8,0,3] [] [] t77715 = true := by
  decide +kernel
def t77714 : CertTree := (.conflictDup 1 4 6 8)
theorem t77714_ok : checkTreeNode 11 72 10 [1,9,4,2,0,5,7,8,0,3] [] [] t77714 = true := by
  decide +kernel
def t77713 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77713_ok : checkTreeNode 11 72 10 [1,0,4,2,0,5,7,8,0,3] [9] [] t77713 = true := by
  decide +kernel
def t44539 : CertTree := (.branch false t77796 [(1,t77797),(4,t77798),(5,t77799),(6,t77800)])
theorem t44539_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,0,7,5,3] [] [] t44539 = true := by
  dsimp only [t44539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77796_ok,t77797_ok,t77798_ok,t77799_ok,t77800_ok]
  decide +kernel
def t44538 : CertTree := (.branch false t77791 [(1,t77792),(4,t77793),(5,t77794),(7,t77795)])
theorem t44538_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,7,0,5,3] [] [] t44538 = true := by
  dsimp only [t44538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77791_ok,t77792_ok,t77793_ok,t77794_ok,t77795_ok]
  decide +kernel
def t44537 : CertTree := (.branch false t77786 [(1,t77787),(4,t77788),(6,t77789),(7,t77790)])
theorem t44537_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,0,0,5,3] [] [] t44537 = true := by
  dsimp only [t44537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77786_ok,t77787_ok,t77788_ok,t77789_ok,t77790_ok]
  decide +kernel
def t44536 : CertTree := (.advance 3 5 t77785)
theorem t44536_ok : checkTreeNode 11 72 9 [1,0,4,2,7,0,0,0,5,3] [] [] t44536 = true := by
  dsimp only [t44536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77785_ok]
  decide +kernel
def t44535 : CertTree := (.branch false t77781 [(1,t77782),(4,t77783),(5,t77784)])
theorem t44535_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,8,5,7,3] [] [] t44535 = true := by
  dsimp only [t44535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77781_ok,t77782_ok,t77783_ok,t77784_ok]
  decide +kernel
def t44534 : CertTree := (.branch false t77777 [(1,t77778),(4,t77779),(6,t77780)])
theorem t44534_ok : checkTreeNode 11 72 9 [1,0,4,2,0,8,0,5,7,3] [] [] t44534 = true := by
  dsimp only [t44534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77777_ok,t77778_ok,t77779_ok,t77780_ok]
  decide +kernel
def t44533 : CertTree := (.conflictDup 3 5 8 10)
theorem t44533_ok : checkTreeNode 11 72 9 [1,0,4,2,8,0,0,5,7,3] [] [] t44533 = true := by
  decide +kernel
def t44532 : CertTree := (.conflictDup 0 4 7 10)
theorem t44532_ok : checkTreeNode 11 72 9 [1,8,4,2,0,0,0,5,7,3] [] [] t44532 = true := by
  decide +kernel
def t44531 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t44531_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,0,5,7,3] [8] [] t44531 = true := by
  decide +kernel
def t44530 : CertTree := (.branch false t77773 [(1,t77774),(4,t77775),(5,t77776)])
theorem t44530_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,7,5,8,3] [] [] t44530 = true := by
  dsimp only [t44530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77773_ok,t77774_ok,t77775_ok,t77776_ok]
  decide +kernel
def t44529 : CertTree := (.branch false t77769 [(1,t77770),(4,t77771),(8,t77772)])
theorem t44529_ok : checkTreeNode 11 72 9 [1,0,4,2,0,8,7,5,0,3] [] [] t44529 = true := by
  dsimp only [t44529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77769_ok,t77770_ok,t77771_ok,t77772_ok]
  decide +kernel
def t44528 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t44528_ok : checkTreeNode 11 72 9 [1,0,4,2,8,0,7,5,0,3] [] [] t44528 = true := by
  decide +kernel
def t44527 : CertTree := (.conflictDup 1 3 6 8)
theorem t44527_ok : checkTreeNode 11 72 9 [1,8,4,2,0,0,7,5,0,3] [] [] t44527 = true := by
  decide +kernel
def t44526 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t44526_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,7,5,0,3] [8] [] t44526 = true := by
  decide +kernel
def t44525 : CertTree := (.branch false t77765 [(1,t77766),(4,t77767),(6,t77768)])
theorem t44525_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,0,5,8,3] [] [] t44525 = true := by
  dsimp only [t44525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77765_ok,t77766_ok,t77767_ok,t77768_ok]
  decide +kernel
def t44524 : CertTree := (.branch false t77761 [(1,t77762),(4,t77763),(8,t77764)])
theorem t44524_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,8,5,0,3] [] [] t44524 = true := by
  dsimp only [t44524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77761_ok,t77762_ok,t77763_ok,t77764_ok]
  decide +kernel
def t44523 : CertTree := (.dual 10002 [(1111,p 0x1529282a41cc1ce5122082),(556,p 0xa94941120e6122082)] [])
theorem t44523_ok : checkTreeNode 11 72 9 [1,0,4,2,8,7,0,5,0,3] [] [] t44523 = true := by
  decide +kernel
def t44522 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44522_ok : checkTreeNode 11 72 9 [1,8,4,2,0,7,0,5,0,3] [] [] t44522 = true := by
  decide +kernel
def t44521 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t44521_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,0,5,0,3] [8] [] t44521 = true := by
  decide +kernel
def t44520 : CertTree := (.branch false t77757 [(1,t77758),(4,t77759),(5,t77760)])
theorem t44520_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,5,8,7,3] [] [] t44520 = true := by
  dsimp only [t44520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77757_ok,t77758_ok,t77759_ok,t77760_ok]
  decide +kernel
def t44519 : CertTree := (.branch false t77753 [(1,t77754),(4,t77755),(7,t77756)])
theorem t44519_ok : checkTreeNode 11 72 9 [1,0,4,2,0,8,5,0,7,3] [] [] t44519 = true := by
  dsimp only [t44519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77753_ok,t77754_ok,t77755_ok,t77756_ok]
  decide +kernel
def t44518 : CertTree := (.conflictDup 3 5 8 10)
theorem t44518_ok : checkTreeNode 11 72 9 [1,0,4,2,8,0,5,0,7,3] [] [] t44518 = true := by
  decide +kernel
def t44517 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t44517_ok : checkTreeNode 11 72 9 [1,8,4,2,0,0,5,0,7,3] [] [] t44517 = true := by
  decide +kernel
def t44516 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t44516_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,5,0,7,3] [8] [] t44516 = true := by
  decide +kernel
def t44515 : CertTree := (.branch false t77749 [(1,t77750),(4,t77751),(5,t77752)])
theorem t44515_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,5,7,8,3] [] [] t44515 = true := by
  dsimp only [t44515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77749_ok,t77750_ok,t77751_ok,t77752_ok]
  decide +kernel
def t44514 : CertTree := (.branch false t77745 [(1,t77746),(4,t77747),(8,t77748)])
theorem t44514_ok : checkTreeNode 11 72 9 [1,0,4,2,0,8,5,7,0,3] [] [] t44514 = true := by
  dsimp only [t44514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77745_ok,t77746_ok,t77747_ok,t77748_ok]
  decide +kernel
def t44513 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t44513_ok : checkTreeNode 11 72 9 [1,0,4,2,8,0,5,7,0,3] [] [] t44513 = true := by
  decide +kernel
def t44512 : CertTree := (.conflictDup 1 3 6 8)
theorem t44512_ok : checkTreeNode 11 72 9 [1,8,4,2,0,0,5,7,0,3] [] [] t44512 = true := by
  decide +kernel
def t44511 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t44511_ok : checkTreeNode 11 72 9 [1,0,4,2,0,0,5,7,0,3] [8] [] t44511 = true := by
  decide +kernel
def t44510 : CertTree := (.branch false t77741 [(1,t77742),(4,t77743),(7,t77744)])
theorem t44510_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,5,0,8,3] [] [] t44510 = true := by
  dsimp only [t44510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77741_ok,t77742_ok,t77743_ok,t77744_ok]
  decide +kernel
def t44509 : CertTree := (.branch false t77737 [(1,t77738),(4,t77739),(8,t77740)])
theorem t44509_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,5,8,0,3] [] [] t44509 = true := by
  dsimp only [t44509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77737_ok,t77738_ok,t77739_ok,t77740_ok]
  decide +kernel
def t44508 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t44508_ok : checkTreeNode 11 72 9 [1,0,4,2,8,7,5,0,0,3] [] [] t44508 = true := by
  decide +kernel
def t44507 : CertTree := (.conflictDup 1 3 5 7)
theorem t44507_ok : checkTreeNode 11 72 9 [1,8,4,2,0,7,5,0,0,3] [] [] t44507 = true := by
  decide +kernel
def t44506 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t44506_ok : checkTreeNode 11 72 9 [1,0,4,2,0,7,5,0,0,3] [8] [] t44506 = true := by
  decide +kernel
def t44505 : CertTree := (.branch false t77733 [(1,t77734),(4,t77735),(6,t77736)])
theorem t44505_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,0,8,7,3] [] [] t44505 = true := by
  dsimp only [t44505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77733_ok,t77734_ok,t77735_ok,t77736_ok]
  decide +kernel
def t44504 : CertTree := (.branch false t77729 [(1,t77730),(4,t77731),(7,t77732)])
theorem t44504_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,8,0,7,3] [] [] t44504 = true := by
  dsimp only [t44504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77729_ok,t77730_ok,t77731_ok,t77732_ok]
  decide +kernel
def t44503 : CertTree := (.conflictDup 3 5 8 10)
theorem t44503_ok : checkTreeNode 11 72 9 [1,0,4,2,8,5,0,0,7,3] [] [] t44503 = true := by
  decide +kernel
def t44502 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t44502_ok : checkTreeNode 11 72 9 [1,8,4,2,0,5,0,0,7,3] [] [] t44502 = true := by
  decide +kernel
def t44501 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t44501_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,0,0,7,3] [8] [] t44501 = true := by
  decide +kernel
def t44500 : CertTree := (.branch false t77725 [(1,t77726),(4,t77727),(6,t77728)])
theorem t44500_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,0,7,8,3] [] [] t44500 = true := by
  dsimp only [t44500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77725_ok,t77726_ok,t77727_ok,t77728_ok]
  decide +kernel
def t44499 : CertTree := (.branch false t77721 [(1,t77722),(4,t77723),(8,t77724)])
theorem t44499_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,8,7,0,3] [] [] t44499 = true := by
  dsimp only [t44499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77721_ok,t77722_ok,t77723_ok,t77724_ok]
  decide +kernel
def t44498 : CertTree := (.dual 10002 [(1111,p 0x1529282a41cc1ce5122082),(556,p 0xa94941120e6122082)] [])
theorem t44498_ok : checkTreeNode 11 72 9 [1,0,4,2,8,5,0,7,0,3] [] [] t44498 = true := by
  decide +kernel
def t44497 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44497_ok : checkTreeNode 11 72 9 [1,8,4,2,0,5,0,7,0,3] [] [] t44497 = true := by
  decide +kernel
def t44496 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t44496_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,0,7,0,3] [8] [] t44496 = true := by
  decide +kernel
def t44495 : CertTree := (.branch false t77717 [(1,t77718),(4,t77719),(7,t77720)])
theorem t44495_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,7,0,8,3] [] [] t44495 = true := by
  dsimp only [t44495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77717_ok,t77718_ok,t77719_ok,t77720_ok]
  decide +kernel
def t44494 : CertTree := (.branch false t77713 [(1,t77714),(4,t77715),(8,t77716)])
theorem t44494_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,7,8,0,3] [] [] t44494 = true := by
  dsimp only [t44494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77713_ok,t77714_ok,t77715_ok,t77716_ok]
  decide +kernel
def t44493 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t44493_ok : checkTreeNode 11 72 9 [1,0,4,2,8,5,7,0,0,3] [] [] t44493 = true := by
  decide +kernel
def t44492 : CertTree := (.conflictDup 1 3 5 7)
theorem t44492_ok : checkTreeNode 11 72 9 [1,8,4,2,0,5,7,0,0,3] [] [] t44492 = true := by
  decide +kernel
def t44491 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t44491_ok : checkTreeNode 11 72 9 [1,0,4,2,0,5,7,0,0,3] [8] [] t44491 = true := by
  decide +kernel
def t21814 : CertTree := (.advance 8 10 t44539)
theorem t21814_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,0,7,5,3] [] [] t21814 = true := by
  dsimp only [t21814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44539_ok]
  decide +kernel
def t21813 : CertTree := (.advance 8 10 t44538)
theorem t21813_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,7,0,5,3] [] [] t21813 = true := by
  dsimp only [t21813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44538_ok]
  decide +kernel
def t21812 : CertTree := (.advance 8 10 t44537)
theorem t21812_ok : checkTreeNode 11 72 8 [1,0,4,2,0,7,0,0,5,3] [] [] t21812 = true := by
  dsimp only [t21812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44537_ok]
  decide +kernel
def t21811 : CertTree := (.advance 8 10 t44536)
theorem t21811_ok : checkTreeNode 11 72 8 [1,0,4,2,7,0,0,0,5,3] [] [] t21811 = true := by
  dsimp only [t21811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44536_ok]
  decide +kernel
def t21810 : CertTree := (.conflictDup 0 2 8 10)
theorem t21810_ok : checkTreeNode 11 72 8 [1,7,4,2,0,0,0,0,5,3] [] [] t21810 = true := by
  decide +kernel
def t21809 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t21809_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,0,0,5,3] [7] [] t21809 = true := by
  decide +kernel
def t21808 : CertTree := (.branch false t44531 [(1,t44532),(4,t44533),(5,t44534),(6,t44535)])
theorem t21808_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,0,5,7,3] [] [] t21808 = true := by
  dsimp only [t21808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44531_ok,t44532_ok,t44533_ok,t44534_ok,t44535_ok]
  decide +kernel
def t21807 : CertTree := (.branch false t44526 [(1,t44527),(4,t44528),(5,t44529),(8,t44530)])
theorem t21807_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,7,5,0,3] [] [] t21807 = true := by
  dsimp only [t21807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44526_ok,t44527_ok,t44528_ok,t44529_ok,t44530_ok]
  decide +kernel
def t21806 : CertTree := (.branch false t44521 [(1,t44522),(4,t44523),(6,t44524),(8,t44525)])
theorem t21806_ok : checkTreeNode 11 72 8 [1,0,4,2,0,7,0,5,0,3] [] [] t21806 = true := by
  dsimp only [t21806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44521_ok,t44522_ok,t44523_ok,t44524_ok,t44525_ok]
  decide +kernel
def t21805 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882)] [])
theorem t21805_ok : checkTreeNode 11 72 8 [1,0,4,2,7,0,0,5,0,3] [] [] t21805 = true := by
  decide +kernel
def t21804 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t21804_ok : checkTreeNode 11 72 8 [1,7,4,2,0,0,0,5,0,3] [] [] t21804 = true := by
  decide +kernel
def t21803 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t21803_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,0,5,0,3] [7] [] t21803 = true := by
  decide +kernel
def t21802 : CertTree := (.branch false t44516 [(1,t44517),(4,t44518),(5,t44519),(7,t44520)])
theorem t21802_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,5,0,7,3] [] [] t21802 = true := by
  dsimp only [t21802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44516_ok,t44517_ok,t44518_ok,t44519_ok,t44520_ok]
  decide +kernel
def t21801 : CertTree := (.branch false t44511 [(1,t44512),(4,t44513),(5,t44514),(8,t44515)])
theorem t21801_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,5,7,0,3] [] [] t21801 = true := by
  dsimp only [t21801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44511_ok,t44512_ok,t44513_ok,t44514_ok,t44515_ok]
  decide +kernel
def t21800 : CertTree := (.branch false t44506 [(1,t44507),(4,t44508),(7,t44509),(8,t44510)])
theorem t21800_ok : checkTreeNode 11 72 8 [1,0,4,2,0,7,5,0,0,3] [] [] t21800 = true := by
  dsimp only [t21800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44506_ok,t44507_ok,t44508_ok,t44509_ok,t44510_ok]
  decide +kernel
def t21799 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t21799_ok : checkTreeNode 11 72 8 [1,0,4,2,7,0,5,0,0,3] [] [] t21799 = true := by
  decide +kernel
def t21798 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21798_ok : checkTreeNode 11 72 8 [1,7,4,2,0,0,5,0,0,3] [] [] t21798 = true := by
  decide +kernel
def t21797 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t21797_ok : checkTreeNode 11 72 8 [1,0,4,2,0,0,5,0,0,3] [7] [] t21797 = true := by
  decide +kernel
def t21796 : CertTree := (.branch false t44501 [(1,t44502),(4,t44503),(6,t44504),(7,t44505)])
theorem t21796_ok : checkTreeNode 11 72 8 [1,0,4,2,0,5,0,0,7,3] [] [] t21796 = true := by
  dsimp only [t21796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44501_ok,t44502_ok,t44503_ok,t44504_ok,t44505_ok]
  decide +kernel
def t21795 : CertTree := (.branch false t44496 [(1,t44497),(4,t44498),(6,t44499),(8,t44500)])
theorem t21795_ok : checkTreeNode 11 72 8 [1,0,4,2,0,5,0,7,0,3] [] [] t21795 = true := by
  dsimp only [t21795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44496_ok,t44497_ok,t44498_ok,t44499_ok,t44500_ok]
  decide +kernel
def t21794 : CertTree := (.branch false t44491 [(1,t44492),(4,t44493),(7,t44494),(8,t44495)])
theorem t21794_ok : checkTreeNode 11 72 8 [1,0,4,2,0,5,7,0,0,3] [] [] t21794 = true := by
  dsimp only [t21794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44491_ok,t44492_ok,t44493_ok,t44494_ok,t44495_ok]
  decide +kernel
def t21793 : CertTree := (.dual 10000 [(185,p 0xaaaa90730739439c81ce31a3082),(926,p 0x2aaaa41cc1ce5122082),(185,p 0x2aaa641cc1ce5122082),(371,p 0x1554f1ce60e1882)] [])
theorem t21793_ok : checkTreeNode 11 72 8 [1,0,4,2,7,5,0,0,0,3] [] [] t21793 = true := by
  decide +kernel
def t21792 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t21792_ok : checkTreeNode 11 72 8 [1,7,4,2,0,5,0,0,0,3] [] [] t21792 = true := by
  decide +kernel
def t21791 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21791_ok : checkTreeNode 11 72 8 [1,0,4,2,0,5,0,0,0,3] [7] [] t21791 = true := by
  decide +kernel
def t8241 : CertTree := (.branch false t21809 [(1,t21810),(4,t21811),(5,t21812),(6,t21813),(7,t21814)])
theorem t8241_ok : checkTreeNode 11 72 7 [1,0,4,2,0,0,0,0,5,3] [] [] t8241 = true := by
  dsimp only [t8241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21809_ok,t21810_ok,t21811_ok,t21812_ok,t21813_ok,t21814_ok]
  decide +kernel
def t8240 : CertTree := (.branch false t21803 [(1,t21804),(4,t21805),(5,t21806),(6,t21807),(8,t21808)])
theorem t8240_ok : checkTreeNode 11 72 7 [1,0,4,2,0,0,0,5,0,3] [] [] t8240 = true := by
  dsimp only [t8240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21803_ok,t21804_ok,t21805_ok,t21806_ok,t21807_ok,t21808_ok]
  decide +kernel
def t8239 : CertTree := (.branch false t21797 [(1,t21798),(4,t21799),(5,t21800),(7,t21801),(8,t21802)])
theorem t8239_ok : checkTreeNode 11 72 7 [1,0,4,2,0,0,5,0,0,3] [] [] t8239 = true := by
  dsimp only [t8239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21797_ok,t21798_ok,t21799_ok,t21800_ok,t21801_ok,t21802_ok]
  decide +kernel
def t8238 : CertTree := (.branch false t21791 [(1,t21792),(4,t21793),(6,t21794),(7,t21795),(8,t21796)])
theorem t8238_ok : checkTreeNode 11 72 7 [1,0,4,2,0,5,0,0,0,3] [] [] t8238 = true := by
  dsimp only [t8238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21791_ok,t21792_ok,t21793_ok,t21794_ok,t21795_ok,t21796_ok]
  decide +kernel
def t2433 : CertTree := (.advance 2 4 t8241)
theorem t2433_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,0,0,5,3] [] [] t2433 = true := by
  dsimp only [t2433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8241_ok]
  decide +kernel
def t2432 : CertTree := (.advance 2 4 t8240)
theorem t2432_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,0,5,0,3] [] [] t2432 = true := by
  dsimp only [t2432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8240_ok]
  decide +kernel
def t2431 : CertTree := (.advance 2 4 t8239)
theorem t2431_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,5,0,0,3] [] [] t2431 = true := by
  dsimp only [t2431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8239_ok]
  decide +kernel
def t2430 : CertTree := (.advance 2 4 t8238)
theorem t2430_ok : checkTreeNode 11 72 6 [1,0,4,2,0,5,0,0,0,3] [] [] t2430 = true := by
  dsimp only [t2430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8238_ok]
  decide +kernel
def t2429 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t2429_ok : checkTreeNode 11 72 6 [1,0,4,2,5,0,0,0,0,3] [] [] t2429 = true := by
  decide +kernel
def t2428 : CertTree := (.conflictDup 0 2 2 4)
theorem t2428_ok : checkTreeNode 11 72 6 [1,5,4,2,0,0,0,0,0,3] [] [] t2428 = true := by
  decide +kernel
def t2427 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t2427_ok : checkTreeNode 11 72 6 [1,0,4,2,0,0,0,0,0,3] [5] [] t2427 = true := by
  decide +kernel
def t499 : CertTree := (.branch false t2427 [(1,t2428),(4,t2429),(5,t2430),(6,t2431),(7,t2432),(8,t2433)])
theorem t499_ok : checkTreeNode 11 72 5 [1,0,4,2,0,0,0,0,0,3] [] [] t499 = true := by
  dsimp only [t499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2427_ok,t2428_ok,t2429_ok,t2430_ok,t2431_ok,t2432_ok,t2433_ok]
  decide +kernel
end Pure11L72
